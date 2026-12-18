import ParityNoise.Deterministic.Selection

/-! Compile the selected ballots into noisy gates with fixed connections. -/
noncomputable section
namespace ParityNoise
namespace Fixed

variable {n m w L c k l : ℕ} {r t d : ℝ} {G : Basis} {v : Signal n}

def Valid (G : Basis) := ∀ op a, G op a → |a| ≤ 1

lemma Supply.unit (a : Supply G k v) (b : Valid G) (x : Bits n) :
    |v x| ≤ 1 := (a.single (fun i => .bit i)).full.bound b x

/-- Arbitrary Boolean functions at a common margin, with a finite cost
which may depend on the function and the arity. -/
def Library (G : Basis) (d : ℝ) :=
  ∀ n : ℕ, 0 < n → ∀ f : Bits n → Bool,
    ∃ k v, Supply G k v ∧ Margin (4*d) f v

lemma library (h : Reliable (DAG r t)) :
    ∃ d : ℝ, 0 < d ∧ 4*d ≤ 1 ∧ Library (pair r t) d := by
  obtain ⟨δ,p,u⟩ := h
  let d := min δ 1 / 4
  refine ⟨d,by unfold d; positivity,?_,?_⟩
  · unfold d; linarith [min_le_right δ (1:ℝ)]
  intro n a f
  obtain ⟨v,⟨net,rfl⟩,e⟩ := u n a f
  refine ⟨cost net,_,compile r t net,?_⟩
  intro y
  exact le_trans (by unfold d; linarith [min_le_left δ (1:ℝ)]) (e y)

def pins (p q : Fin m → Pin n) (i : Address m L) : Fin (L+L) → Pin n :=
  stack (p ∘ i.1) (q ∘ i.2)

lemma read_stack (p : Fin w → Pin n) (q : Fin m → Pin n) (x : Bits n) :
    readPins (stack p q) x = stack (readPins p x) (readPins q x) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [readPins,stack,prepend]
    · have e := congrFun (ih (fun i => p i.succ)) j
      simpa [readPins,stack,prepend] using e

lemma read_sample (p q : Fin m → Pin n) (i : Address m L) (x : Bits n) :
    readPins (pins p q i) x = sampleBits (readPins p x) (readPins q x) i :=
  read_stack _ _ _

def Good (d : ℝ) (p : Fin m → Pin n) (x : Bits n) (a : Bool) :=
  d ≤ spin a * meanSpin (readPins p x)

/-- The same w draws work at every input. Cost is per draw and independent
of both widths. Read pins can repeat or be constants. -/
def FixedGate (G : Basis) (d : ℝ) (c : ℕ) (op : Kind) :=
  ∀ {w m n : ℕ}, 0 < w → 0 < m → m ≤ w+1 → ∀ p q : Fin m → Pin n,
    ∃ P : Fin w → Signal n, (∀ i, Supply G c (P i)) ∧
    ∀ x a b, Good d p x a → Good d q x b →
      (∏ i, factor d (spin (op.act a b)*P i x)) ≤ riskBase d^w

theorem fixed_gate (h : Valid G) (p : 0 < d) (q : d ≤ 1)
    (u : Library G d) (op : Kind) : ∃ c, FixedGate G d c op := by
  obtain ⟨K,L,s⟩ := choose_scale p q
  obtain ⟨c,v,g,j⟩ := u (L+L) (Nat.add_pos_left s.2.1 _) (verdict L op)
  have e := g.unit h
  refine ⟨c,?_⟩
  intro w m n hw hm a x y
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨σ,z⟩ := choose_rows (risk_range p q).1 s.1 (test_card hw a)
    (checkable d) (rowFactor d op v) (row_factor_pos p q e op) (moment p q s hm e j)
  refine ⟨fun i X => v (readPins (pins x y (σ i)) X),fun i => g.attach _,?_⟩
  intro X A B i k
  simp only [read_sample]
  exact z ((A,readPins x X),(B,readPins y X)) ⟨i,k⟩

def Gates (G : Basis) (d : ℝ) (c : ℕ) := ∀ op, FixedGate G d c op

lemma FixedGate.grow {op : Kind} (u : FixedGate G d k op) (a : k ≤ l) :
    FixedGate G d l op := by
  intro w m n hw hm b x y
  obtain ⟨P,h,j⟩ := u hw hm b x y
  exact ⟨P,fun i => (h i).grow a,j⟩

lemma all_gates (h : Valid G) (p : 0 < d) (q : d ≤ 1)
    (u : Library G d) : ∃ c, Gates G d c := by
  obtain ⟨a,z⟩ := fixed_gate h p q u .meet
  obtain ⟨b,j⟩ := fixed_gate h p q u .parity
  exact ⟨max a b,fun op => by cases op; exact z.grow (le_max_left _ _); exact j.grow (le_max_right _ _)⟩

end Fixed
end ParityNoise
end

/-! Shrink by one output at a time. This avoids a random final projection with a loss that is summable across the entire readout. -/
noncomputable section
namespace ParityNoise
namespace Fixed

variable {n m l k c w B : ℕ} {d : ℝ} {G : Basis}

def headPins (n m : ℕ) : Fin m → Pin (n+m) := fun i => .bit (lead n m i)

lemma good_head {y : Bits m} {x : Bits n} {b : Bool}
    (h : d ≤ spin b*meanSpin y) :
    Good d (headPins n m) (stack y x) b := by
  have h' : readPins (headPins n m) (stack y x) = y := stack_lead y x
  rwa [Good,h']

def miss (d : ℝ) (b : Bool) (y : Bits w) : ℝ :=
  if d ≤ spin b * meanSpin y then 0 else 1

theorem fixed_step (a : Valid G) (p : 0 < d) (q : d ≤ 1) (u : Gates G d c)
    (op : Kind) (hw : 0 < w) (hm : 0 < m) (i : m ≤ w+1)
    (P Q : Fin m → Pin n) :
    ∃ Z : Fin w → Signal n,
    (∀ l g, Run G l (n+w) g → Run G (c*w+l) n (block Z g)) ∧
    ∀ x b e, Good d P x b → Good d Q x e →
      cube w (fun j => Z j x) (miss d (op.act b e)) ≤ riskBase d^w := by
  obtain ⟨Z,s,h⟩ := u op hw hm i P Q
  refine ⟨Z, fun _ _ z => place s z, ?_⟩
  intro x b e hb he
  have bound := h x b e hb he
  rw [← different_means (op.act b e) d (fun j => Z j x)] at bound
  apply le_trans _ bound
  apply cube_mono (fun j => (s j).unit a x)
  intro y
  unfold miss
  split
  · exact (penalty_pos p q _ _).le
  · rename_i ht
    exact bad_bundle p q hw _ _ (lt_of_not_ge ht)

/-- Reserve enough margin at the narrow end for every subsequent
increase in input width. -/
def tailLoss (d : ℝ) (m : ℕ) := 2*riskBase d^m/(1-riskBase d)

lemma loss_step (p : 0 < d) (q : d ≤ 1) (m : ℕ) :
    tailLoss d (m+1) = tailLoss d m - 2*riskBase d^m := by
  have h := sub_pos.mpr (risk_range p q).2
  unfold tailLoss
  rw [pow_succ]
  field_simp
  ring

def Reads (G : Basis) (d : ℝ) (c k m : ℕ) :=
  ∀ {n : ℕ} (P : Fin m → Pin n),
    ∃ g, Run G (c*m*m+k) n g ∧
      ∀ x b, Good d P x b → d + tailLoss d m ≤ spin b * g x

lemma read_next (a : Valid G) (p : 0 < d) (q : 4*d ≤ 1) (u : Gates G d c)
    (hm : 0 < m) (e : tailLoss d m ≤ d)
    (h : Reads G d c k m) : Reads G d c k (m+1) := by
  intro n P
  have v : d ≤ 1 := by linarith
  obtain ⟨Z,s,j⟩ := u .meet hm (Nat.succ_pos m) le_rfl P P
  obtain ⟨g,b,y⟩ := h (headPins n m)
  refine ⟨block Z g, (place s b).grow ?_,?_⟩
  · rw [show c*(m+1)*(m+1)+k = c*m+(c*m*m+k)+(c*m+c) by ring]
    omega
  intro x z i
  have prod := j x z z i i
  rw [show Kind.act .meet z z = z by cases z <;> rfl] at prod
  have t := block_margin (P:=Z) (g:=g) (x:=x) (u:=d + tailLoss d m) p v hm z z
    (fun i => (s i).unit a x) prod (b.full.bound a) (by linarith)
    (fun t e => y _ z (good_head e))
  rwa [loss_step p v,← add_sub_assoc]

theorem reader (a : Valid G) (p : 0 < d) (q : 4*d ≤ 1) (u : Gates G d c)
    (b : Library G d) :
    ∃ B k, 0 < B ∧ ∀ m ≥ B, Reads G d c k m := by
  have v : d ≤ 1 := by linarith
  obtain ⟨x,y⟩ := risk_range p v
  have h := sub_pos.mpr y
  obtain ⟨s,j⟩ := exists_pow_lt_of_lt_one (show 0 < d*(1-riskBase d)/2 by positivity) y
  let B := s+1
  have reserve (m : ℕ) (l : B ≤ m) : tailLoss d m ≤ d := by
    have w := pow_le_pow_of_le_one x.le y.le (show s ≤ m by omega)
    rw [tailLoss,div_le_iff₀ h]
    linarith
  obtain ⟨k,g,z,l⟩ := b B (Nat.succ_pos _) guess
  refine ⟨B,k,Nat.succ_pos _,?_⟩
  intro m hm
  induction m,hm using Nat.le_induction with
  | base =>
    intro n P
    refine ⟨_, (z.single P).grow (Nat.le_add_left k _),?_⟩
    intro X i t
    have h' := l (readPins P X)
    rw [guess_correct p t] at h'
    linarith [reserve B le_rfl]
  | succ m t ih => exact read_next a p q u (by omega) (reserve m t) ih


abbrev Bundle (n m l : ℕ) := Fin n → Fin m → Pin l

def Encoded (d : ℝ) (P : Bundle n m l) (x : Bits l) (y : Bits n) :=
  ∀ i, Good d (P i) x (y i)

def lookup (P : Bundle n m l) : Pin n → Fin m → Pin l
  | .bit i => P i
  | .lit b => fun _ => .lit b

lemma copies (a : d ≤ 1) (h : 0 < m) (x : Bits l) (p : Pin l) :
    Good d (fun _ : Fin m => p) x (p.get x) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast h
  have j : meanSpin (readPins (fun _ : Fin m => p) x) = spin (p.get x) := by
    simp only [meanSpin,readPins,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hp.ne'
  rw [Good,j]
  cases p.get x <;> norm_num <;> exact a

lemma Encoded.get {P : Bundle n m l} {x : Bits l} {y : Bits n}
    (e : Encoded d P x y) (a : d ≤ 1) (h : 0 < m) (i : Pin n) :
    Good d (lookup P i) x (i.get y) := by
  cases i with
  | bit j => exact e j
  | lit b => exact copies a h x (.lit b)

def shift (P : Bundle n m l) : Bundle (n+1) m (l+m) :=
  prepend (headPins l m) (fun i => move (after l m) ∘ P i)

lemma Encoded.step {P : Bundle n m l} {x : Bits l} {y : Bits n}
    (e : Encoded d P x y) {b : Bool} {u : Bits m} (h : d ≤ spin b*meanSpin u) :
    Encoded d (shift P) (stack u x) (Net.push b y) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [shift,prepend,Fin.cons_zero,Net.push_zero]
    exact good_head h
  · have z : stack u x ∘ after l m = x := stack_after u x
    simpa only [Good,shift,prepend,Fin.cons_succ,Net.push_succ,read_move,z] using e j

theorem simulate (a : Valid G) (p : 0 < d) (q : 4*d ≤ 1) (u : Gates G d c)
    (h : 0 < m) (z : Reads G d c k m)
    (f : Ideal n) (P : Bundle n m l) :
    ∃ v, Run G (c*m*f.size+(c*m*m+k)) l v ∧ ∀ x y, Encoded d P x y →
      d-2*f.size*riskBase d^m ≤ spin (f.eval y)*v x := by
  have dd : d ≤ 1 := by linarith
  obtain ⟨lo,hi⟩ := risk_range p dd
  induction f generalizing l with
  | output i =>
    obtain ⟨v,b,w⟩ := z (lookup P i)
    refine ⟨v,by simpa only [Ideal.size,Nat.mul_zero,Nat.zero_add] using b,?_⟩
    intro x y e
    simp only [Ideal.eval,Ideal.size,Nat.cast_zero,mul_zero,zero_mul,sub_zero]
    apply le_trans _ (w x _ (e.get dd h i))
    exact le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.mpr hi.le))
  | gate op i j rest ih =>
    obtain ⟨Z,b,f⟩ := u op h h (Nat.le_succ _) (lookup P i) (lookup P j)
    obtain ⟨v,g,w⟩ := ih (shift P)
    refine ⟨block Z v,?_,?_⟩
    · rw [Ideal.size,show c*m*(rest.size+1)+(c*m*m+k)=c*m+(c*m*rest.size+(c*m*m+k)) by ring]
      exact place b g
    intro x y e
    have U : d - 2*rest.size*riskBase d^m ≤ 1 :=
      (sub_le_self _ (by positivity)).trans dd
    have J := block_margin p dd h _ (f:= fun t e' => w _ _ (e.step e'))
      (g:=v) (P:=Z) (x:=x) (rest.eval (Net.push (op.act (i.get y) (j.get y)) y))
      (fun i => (b i).unit a x) (f _ _ _ (e.get dd h i) (e.get dd h j)) (g.full.bound a) U
    simp only [Ideal.size,Nat.cast_add,Nat.cast_one,Ideal.eval]
    linarith only [J]

end Fixed
end ParityNoise
end
