import ParityNoise.Simulation.Accounting
import ParityNoise.Banks.Forests
import ParityNoise.Wires.Separation

/-! A slot represents a noiseless input, a literal, or a public draw
of a pin from a bundle. It never computes the threshold of the bundle. -/
noncomputable section
namespace ParityNoise
variable {n m : ℕ} {v : Signal n}

def Slot {n : ℕ} : Signal n → Prop :=
  Hull (fun w => ∃ i : Pin n, w = fun x => spin (i.get x))

def Pin.source : Pin n → Formula n
  | .bit i => .bit i
  | .lit b => .lit b

lemma Pin.source_legal (G : Basis) (i : Pin n) : i.source.Legal G := by cases i <;> trivial
lemma Pin.source_eval (i : Pin n) : i.source.eval = fun x => spin (i.get x) := by cases i <;> rfl
lemma Pin.source_size (i : Pin n) : i.source.size = 0 := by cases i <;> rfl

lemma Slot.constant (n : ℕ) (b : Bool) : Slot (fun _ : Bits n => spin b) :=
  Hull.point ⟨.lit b,rfl⟩

lemma Slot.bit (i : Fin n) : Slot (fun x : Bits n => spin (x i)) :=
  Hull.point ⟨.bit i,rfl⟩

lemma Slot.zero_cost (G : Basis) (h : Slot v) : Full G 0 n v := by
  refine Hull.mono ?_ h
  rintro _ ⟨i,rfl⟩
  exact ⟨.output i.source,i.source_legal G,i.source_size.le,i.source_eval⟩

lemma Slot.bound (h : Slot v) (x : Bits n) : |v x| ≤ 1 :=
  (h.zero_cost (broad 1)).bound (broad_bound le_rfl) x

lemma Slot.pull (h : Slot v) (ρ : Fin n → Fin m) : Slot (fun x => v (x ∘ ρ)) := by
  refine Hull.map (fun f x => f (x ∘ ρ)) (fun _ _ _ => rfl) ?_ h
  rintro _ ⟨i,rfl⟩
  cases i with
  | lit b => exact Slot.constant _ _
  | bit j => exact Slot.bit (ρ j)

def meanSpin (y : Bits m) := (∑ i, spin (y i))/(m:ℝ)

lemma mean_slot (h : 0 < m) : Slot (@meanSpin m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m = 0
    · subst m
      convert Slot.bit (0 : Fin 1) using 1
      funext y
      simp [meanSpin,Fin.sum_univ_succ]
    have g := (ih (by omega)).pull (fun i => i.succ)
    let p : ℝ := 1/((m:ℝ)+1)
    have a : 0 ≤ p := by unfold p; positivity
    have u : p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    have b := Hull.join a u (Slot.bit (0 : Fin (m+1))) g
    convert b using 1
    funext y
    have t : (m:ℝ) ≠ 0 := by exact_mod_cast e
    simp only [mix,p,meanSpin,Fin.sum_univ_succ,Nat.cast_succ,Function.comp_apply]
    field_simp
    ring

def access (P : Fin n → Signal m) : Pin n → Signal m
  | .bit i => P i
  | .lit b => fun _ => spin b

lemma access_ok {P : Fin n → Signal m} (h : ∀ i, Slot (P i)) (s : Pin n) :
    Slot (access P s) := by
  cases s with
  | bit i => exact h i
  | lit b => exact Slot.constant _ b

end ParityNoise

end

/-! Selecting a random input to a gate is a convex combination of
fixed wirings. A fair zero-response source is synthesized the same way. -/
noncomputable section
namespace ParityNoise
variable {n k : ℕ} {v w : Signal n} {r t : ℝ} {G : Basis}

lemma Fresh.constant (n : ℕ) (r t : ℝ) (b : Bool) :
    Fresh (pair r t) 1 (fun _ : Bits n => t*spin b) := by
  let f : Formula n := .node .parity t (.lit b) (.lit false)
  have e : f.eval = fun _ => t*spin b := by funext x; simp [f,Formula.eval,Kind.val]
  rw [← e]
  exact Fresh.from_gate (f:=f) trivial ⟨rfl,trivial,trivial⟩

lemma Fresh.bias (n : ℕ) (r t : ℝ) {d : ℝ} (p : 0 ≤ d) (l : d ≤ 1) :
    Fresh (pair r t) 1 (fun _ : Bits n => t*d) := by
  have h := Fresh.mix (p:=(1+d)/2) (by linarith) (by linarith)
    (Fresh.constant n r t false) (Fresh.constant n r t true)
  convert h using 1
  funext x
  simp only [ParityNoise.mix,spin_false,spin_true]
  ring

lemma Slot.sample (r t : ℝ) (h : Slot v) :
    Fresh (pair r t) 1 (fun x => t*v x) := by
  unfold Slot at h
  induction h with
  | point a =>
    obtain ⟨i,rfl⟩ := a
    let f : Formula n := .node .parity t i.source (.lit false)
    have l : f.Legal (pair r t) := ⟨rfl,i.source_legal _,trivial⟩
    have u : f.size = 1 := by simp [f,Formula.size,i.source_size]
    have e : f.eval = fun x => t*spin (i.get x) := by
      funext x
      simp [f,Formula.eval,Kind.val,i.source_eval]
    rw [← e,← u]
    exact Fresh.from_gate (f:=f) trivial l
  | join a b _ _ ih jh =>
    convert Fresh.mix a b ih jh using 1
    funext x
    simp only [mix]
    ring

lemma Slot.scaled (r t : ℝ) (h : Slot v) {d : ℝ} (p : 0 ≤ d) (l : d ≤ 1) :
    Fresh (pair r t) 1 (fun x => d*(t*v x)) := by
  convert Fresh.mix p l (Slot.sample r t h) (Fresh.bias n r t (le_refl 0) zero_le_one) using 1
  funext x
  simp [mix]

lemma Fresh.three {q : Signal n} (a : Fresh G k v) (b : Fresh G k w) (c : Fresh G k q) :
    Fresh G k (fun x => (v x+w x+q x)/3) := by
  have j := Fresh.mix (p:=1/2) (by norm_num) (by norm_num) a b
  convert Fresh.mix (p:=2/3) (by norm_num) (by norm_num) j c using 1
  funext x
  simp only [ParityNoise.mix]
  ring

end ParityNoise

end

/-! One layer combines two independent blocks. A restoring layer samples
three independent copies and reads the first bit at three separate pins. -/
noncomputable section
namespace ParityNoise
variable {n k : ℕ} {r t b : ℝ} {v w : Signal n}

def twoMeans (v w : Signal n) : Fin 2 → Signal n := fun i => if i = 0 then v else w

def xorTree (t : ℝ) : Formula 2 := .node .parity t (.bit 0) (.bit (Fin.succ 0))

def voteTree (r t : ℝ) : Formula 3 :=
  .node .parity t (.bit 0)
    (.node .meet r (.node .parity t (.bit 0) (.bit (Fin.succ 0)))
      (.node .parity t (.bit 0) (.bit (Fin.succ (Fin.succ 0)))))

lemma Layers.xor (hv : Layers (pair r t) k n v) (hw : Layers (pair r t) k n w) :
    Layers (pair r t) (k+1) n (fun x => t*(v x*w x)) := by
  have h : ∀ i, Layers (pair r t) k n (twoMeans v w i) := by
    intro i
    unfold twoMeans
    split <;> assumption
  have g : (xorTree t).Legal (pair r t) := ⟨rfl,trivial,trivial⟩
  convert Layers.step h g using 1
  funext x
  simp only [integrate,cube,slice,tailMean,xorTree,twoMeans,Formula.eval,Kind.val,
    Net.push_zero,Net.push_succ,spin_true,spin_false]
  norm_num [avg]
  ring

lemma Layers.boost (hv : Layers (pair r t) k n v) :
    Layers (pair r t) (k+1) n (fun x => amp r t (v x)) := by
  have g : (voteTree r t).Legal (pair r t) :=
    ⟨rfl,trivial,rfl,⟨rfl,trivial,trivial⟩,rfl,trivial,trivial⟩
  convert Layers.step (fun _ => hv) g using 1
  funext x
  simp only [integrate,cube,slice,tailMean,voteTree,Formula.eval,Kind.val,
    Net.push_zero,Net.push_succ,spin_true,spin_false]
  unfold both amp linear cubic avg
  ring

lemma Region.valid (h : Region r t) : ∀ op a, pair r t op a → |a| ≤ 1 := by
  intro op a e
  rw [show a = op.coeff r t from e]
  cases op
  · exact (abs_of_nonneg h.r0).le.trans h.r1
  · exact (abs_of_nonneg h.t0).le.trans h.t1

lemma layer_restore (h : Region r t) {f : Bits n → Bool} (p : 0 ≤ b)
    (hv : Layers (pair r t) k n v) (m : Margin b f v) (j : ℕ) :
    ∃ w, Layers (pair r t) (k+j) n w ∧
      Margin (min (bandSize r t) ((1+bandSize r t)^j*b)) f w := by
  induction j with
  | zero =>
    simp only [pow_zero,one_mul]
    exact ⟨v,hv,fun x => (min_le_right _ _).trans (m x)⟩
  | succ j ih =>
    obtain ⟨w,hw,e⟩ := ih
    refine ⟨_,hw.boost,?_⟩
    intro x
    have a : 0 ≤ (1+bandSize r t)^j*b := by have := h.band_pos; positivity
    have u := (abs_le.mp (abs_prod₁ (spin_abs (f x)).le (hw.bounded h.valid x))).2
    rw [amp_spin,pow_succ',mul_assoc]
    exact h.threshold_step a (e x) u

lemma xor_margin {f g : Bits n → Bool} (p : 0 ≤ b) (ht : 0 ≤ t)
    (l : Margin b f v) (q : Margin b g w) :
    Margin (t*(b*b)) (fun x => f x ^^ g x) (fun x => t*(v x*w x)) := by
  intro x
  rw [spin_xor]
  have a := mul_le_mul_of_nonneg_left (mul_le_mul (l x) (q x) p (p.trans (l x))) ht
  exact a.trans_eq (by ring)

end ParityNoise

end
