import ParityNoise.Banks.RoundBounds
import ParityNoise.Wires.Separation

/-! A projection, a uniform draw and a fixed batch have different guarantees. -/
noncomputable section
namespace ParityNoise
namespace Fixed
namespace Witness

def singleError (i : Fin 3) : Bits 3 := fun j => decide (i = j)

/-- The uniform mixture of projections has margin 1/3 on all three
inputs for the target false. Every one-projection choice fails somewhere.
The same fixed triple of projections retains that margin as a bundle. -/
theorem projections :
    (∀ i, meanSpin (singleError i) = 1/3) ∧
    (∀ j, ∃ i, spin (singleError i j) = -1) ∧
    (∃ h : Fin 3 → Fin 3, ∀ i, meanSpin (singleError i ∘ h) = 1/3) := by
  have p (i : Fin 3) : meanSpin (singleError i) = 1/3 := by
    fin_cases i <;> norm_num [meanSpin, Fin.sum_univ_succ, singleError, spin]
    all_goals split <;> first | contradiction | omega | norm_num
  exact ⟨p, fun j => ⟨j, by simp [singleError]⟩, id, p⟩

theorem zero_overlap :
    ∃ x : Bits 2, ∀ b : Bool, 0 ≤ spin b * meanSpin x := by
  refine ⟨fun i => decide (i = 0), ?_⟩
  intro b
  norm_num [meanSpin, Fin.sum_univ_succ, spin]

def twice (r : ℝ) : Program 1 :=
  .store (.node .meet r (.bit 0) (.lit true))
    (.output (.node .parity 1 (.bit 0) (.bit 0)))

theorem charged :
    (twice (3/4)).Legal (pair (3/4) 1) ∧ (twice (3/4)).size = 2 ∧
    (twice (3/4)).shared = 1 ∧ (∀ x, (twice (3/4)).eval x = 1) ∧
    ¬ (Program.store (.bit (0 : Fin 1)) (.output (.bit 0))).Legal (pair (3/4) 1) := by
  refine ⟨by simp [twice, Program.Legal, Formula.Legal, Formula.gated, pair, Kind.coeff],
    rfl, rfl, ?_, fun h => h.1⟩
  intro x
  simp [twice, Program.eval, Formula.eval, expect, avg, Kind.val]
  ring

end Witness

end Fixed
end ParityNoise
end

/-! Costed continuations for deterministic programs. There is no convex closure. -/
noncomputable section
namespace ParityNoise
namespace Fixed

variable {n m k l : ℕ} {G : Basis} {v : Signal n}

def Run (G : Basis) (k n : ℕ) (v : Signal n) :=
  ∃ p : Program n, p.Legal G ∧ p.size ≤ k ∧ p.eval = v

lemma Run.grow (a : Run G k n v) (b : k ≤ l) : Run G l n v := by
  obtain ⟨p,j,h,rfl⟩ := a
  exact ⟨p,j,h.trans b,rfl⟩

lemma Run.full (a : Run G k n v) : Full G k n v := .point a

def readPins (p : Fin n → Pin m) (x : Bits m) : Bits n := fun i => (p i).get x

def move {l : ℕ} (ρ : Fin m → Fin l) : Pin m → Pin l
  | .bit i => .bit (ρ i)
  | .lit b => .lit b

@[simp] lemma get_move (ρ : Fin m → Fin l) (p : Pin m) (x : Bits l) :
    (move ρ p).get x = p.get (x ∘ ρ) := by cases p <;> rfl

@[simp] lemma read_move (ρ : Fin m → Fin l) (p : Fin n → Pin m) (x : Bits l) :
    readPins (move ρ ∘ p) x = readPins p (x ∘ ρ) := by
  funext i
  simp [readPins]

/-- A fixed subprogram usable before any continuation. Returned pins
include constants and projections. These are passed by substitution. -/
def Supply (G : Basis) (k : ℕ) (v : Signal n) : Prop :=
  ∀ (m : ℕ) (p : Fin n → Pin m) (l : ℕ) (h : Bits m → Bool → ℝ),
   (∀ (j : ℕ) (ρ : Fin m → Fin j) (i : Pin j),
      Run G l j (fun x => h (x ∘ ρ) (i.get x))) →
   Run G (k+l) m (fun x => expect (v (readPins p x)) (h x))

lemma Supply.grow (a : Supply G k v) (b : k ≤ l) : Supply G l v :=
  fun m p t h j => (a m p t h j).grow (Nat.add_le_add_right b t)

lemma Supply.pin (G : Basis) (i : Pin n) :
    Supply G 0 (fun x => spin (i.get x)) := by
  intro m p l h b
  simp only [zero_add, expect_point]
  cases i with
  | bit j => exact b m id (p j)
  | lit y => exact b m id (.lit y)

lemma Supply.single (a : Supply G k v) (p : Fin n → Pin m) :
    Run G k m (fun x => v (readPins p x)) := by
  have b := a m p 0 (fun _ y => spin y) (by
    intro j ρ i
    exact ⟨.output i.source,i.source_legal G,i.source_size.le,i.source_eval⟩)
  have e (x : ℝ) : expect x spin = x := by norm_num [expect,avg]; ring
  simpa only [e, Nat.add_zero] using b

lemma Supply.attach (a : Supply G k v) (p : Fin n → Pin m) :
    Supply G k (fun x => v (readPins p x)) := by
  intro u t l h b
  let s : Fin n → Pin u := fun i =>
    match p i with
    | .bit j => t j
    | .lit y => .lit y
  have eq (x : Bits u) : readPins p (readPins t x) = readPins s x := by
    funext i
    simp only [readPins,s]
    cases p i <;> rfl
  simp only [eq]
  exact a u s l h b

lemma deliver {h : Bits m → Bool → ℝ} (f : Formula m)
    (a : f.gated) (b : f.Legal G)
    (c : Run G l (m+1) (fun x => h (x ∘ Fin.succ) (x 0))) :
    Run G (f.size+l) m (fun x => expect (f.eval x) (h x)) := by
  obtain ⟨p,hp,z,e⟩ := c
  refine ⟨.store f p,⟨a,b,hp⟩, Nat.add_le_add_left z _,?_⟩
  funext x
  rw [Program.eval,e]
  have hj (y : Bool) : Net.push y x ∘ Fin.succ = x :=
    funext fun i => Net.push_succ y x i
  simp only [Net.push_zero,hj]

end Fixed
end ParityNoise
end

/-! Turn a circuit with local bindings into a straight-line program without duplicating a sampled bit. -/
noncomputable section
namespace ParityNoise
namespace Fixed

variable {n m k l : ℕ} {r t : ℝ} {v w : Signal n}

lemma gate_value (op : Kind) (p q : Pin m) (x : Bits m) :
    (Formula.node op (op.coeff r t) p.source q.source).eval x =
      op.coeff r t * spin (op.act (p.get x) (q.get x)) := by
  simp only [Formula.eval,Pin.source_eval]
  cases op <;> cases p.get x <;> cases q.get x <;>
    norm_num [Kind.val,Kind.act,Kind.coeff,spin,both]
  all_goals ring

lemma node_law (op : Kind) (x y : ℝ) (h : Bool → ℝ) :
    expect (op.val r t x y) h = expect x (fun b => expect y
      (fun c => expect (op.coeff r t * spin (op.act b c)) h)) := by
  cases op <;> norm_num [Kind.val,Kind.act,Kind.coeff,spin,both,avg,expect] <;> ring

lemma Run.castSignal {G : Basis} (a : Run G k n v) (e : v = w) : Run G k n w := e ▸ a

lemma Supply.node (op : Kind) (a : Supply (pair r t) k v) (b : Supply (pair r t) l w) :
    Supply (pair r t) (k+l+1) (fun x => op.val r t (v x) (w x)) := by
  intro m p i h z
  simp only [node_law]
  rw [show k+l+1+i=k+(l+(1+i)) by omega]
  refine a m p _ (fun x u => expect (w (readPins p x))
    (fun y => expect (op.coeff r t * spin (op.act u y)) (h x))) ?_
  intro s ρ q
  refine b s (move ρ ∘ p) _ (fun x y =>
    expect (op.coeff r t * spin (op.act (q.get x) y)) (h (x ∘ ρ))) ?_ |>.castSignal ?_
  · intro j σ e
    let f := Formula.node op (op.coeff r t) (move σ q).source e.source
    have aa : f.gated := trivial
    have ab : f.Legal (pair r t) := ⟨rfl,Pin.source_legal _ _,Pin.source_legal _ _⟩
    have ac : f.size = 1 := by simp [f,Formula.size,Pin.source_size]
    have L := deliver (h := fun x y => h (x ∘ (σ ∘ ρ)) y) f aa ab
      (z _ (Fin.succ ∘ σ ∘ ρ) (.bit 0))
    simpa only [ac,f,Formula.size,Pin.source_size,zero_add,gate_value,get_move] using L
  · simp only [read_move]

lemma Supply.wire {z : Signal (n+1)} (a : Supply (pair r t) k v)
    (b : Supply (pair r t) l z) :
    Supply (pair r t) (k+l) (fun x => expect (v x) (fun u => z (Net.push u x))) := by
  intro m p i h c
  have e (s : ℕ) (ρ : Fin m → Fin s) (q : Pin s) (x : Bits s) :
      readPins (Fin.cons q (move ρ ∘ p)) x =
        Net.push (q.get x) (readPins p (x ∘ ρ)) := by
    funext j
    refine Fin.cases ?_ (fun y => ?_) j
    · simp [readPins]
    · simp [readPins]
  have d (x : Bits m) :
      expect (expect (v (readPins p x)) (fun u => z (Net.push u (readPins p x)))) (h x) =
      expect (v (readPins p x)) (fun u => expect (z (Net.push u (readPins p x))) (h x)) := by
    simp only [expect,avg]; ring
  simp only [d,Nat.add_assoc]
  apply a m p (l+i) (fun x u => expect (z (Net.push u (readPins p x))) (h x))
  intro s ρ q
  have d' := b s (Fin.cons q (move ρ ∘ p)) i (fun x => h (x ∘ ρ))
    (fun _ σ u => c _ (σ ∘ ρ) u)
  simpa only [e] using d'

def cost : {n : ℕ} → Net n → ℕ
  | _, .bit _ | _, .lit _ => 0
  | _, .node _ f g => cost f + cost g + 1
  | _, .wire f g => cost f + cost g

theorem compile (r t : ℝ) (p : Net n) : Supply (pair r t) (cost p) (p.eval r t) := by
  induction p with
  | bit i => exact Supply.pin _ (.bit i)
  | lit b => exact Supply.pin _ (.lit b)
  | node op _ _ a b => exact Supply.node op a b
  | wire _ _ a b => exact Supply.wire a b

end Fixed
end ParityNoise
end

/-! Substitute pins, compose fixed blocks and account for nonidentical output laws. -/
noncomputable section
namespace ParityNoise
namespace Fixed

variable {n m k l w : ℕ} {G : Basis} {v : Signal n}

lemma plug_formula (p : Fin n → Pin m) (f : Formula n) (a : f.Legal G) :
    ∃ g : Formula m, g.Legal G ∧ (f.gated → g.gated) ∧ g.size = f.size ∧
      ∀ x, g.eval x = f.eval (readPins p x) := by
  induction f with
  | bit i =>
    exact ⟨(p i).source,Pin.source_legal _ _,fun h => False.elim h,Pin.source_size _,
      fun x => congrFun (Pin.source_eval (p i)) x⟩
  | lit b => exact ⟨.lit b,trivial,id,rfl,fun _ => rfl⟩
  | node op c f g ih jh =>
    obtain ⟨F,u,_,e,b⟩ := ih a.2.1
    obtain ⟨J,v,_,i,d⟩ := jh a.2.2
    exact ⟨.node op c F J,⟨a.1,u,v⟩,fun _ => trivial,by rw [Formula.size,e,i]; rfl,
      fun x => by simp only [Formula.eval,b,d]⟩

lemma Run.plug (a : Run G k n v) (p : Fin n → Pin m) :
    Run G k m (fun x => v (readPins p x)) := by
  obtain ⟨s,b,h,rfl⟩ := a
  induction s generalizing m k with
  | output f =>
    obtain ⟨g,j,_,i,d⟩ := plug_formula p f b
    exact ⟨.output g,j,i.le.trans h,funext d⟩
  | store f q ih =>
    obtain ⟨g,j,t,i,d⟩ := plug_formula p f b.2.1
    let ρ := prepend (.bit 0 : Pin (m+1)) (move Fin.succ ∘ p)
    obtain ⟨r,u,l,e⟩ := ih ρ b.2.2 (le_refl q.size)
    have c (x : Bits m) (y : Bool) :
        readPins ρ (Net.push y x) = Net.push y (readPins p x) := by
      have z : Net.push y x ∘ Fin.succ = x := funext (Net.push_succ y x)
      funext k
      refine Fin.cases ?_ (fun a => ?_) k
      · simp [ρ,prepend,readPins,Pin.get]
      · simp [ρ,prepend,readPins,z]
    refine ⟨.store g r,⟨t b.1,j,u⟩,(Nat.add_le_add i.le l).trans h,?_⟩
    funext x
    simp only [Program.eval,e,d,c]

lemma Supply.before (a : Supply G k v) {u : Signal (n+1)} (b : Run G l (n+1) u) :
    Run G (k+l) n (feed v u) := by
  apply a n (fun i => .bit i) l (fun x y => u (Net.push y x))
  intro j ρ i
  let p : Fin (n+1) → Pin j := Fin.cons i (fun y => .bit (ρ y))
  have e (x : Bits j) : readPins p x = Net.push (i.get x) (x ∘ ρ) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [p,readPins,Pin.get]
  simpa only [e] using b.plug p

def block (P : Fin w → Signal n) (g : Signal (n+w)) : Signal n :=
  fun x => cube w (fun i => P i x) (fun y => g (stack y x))

lemma place {P : Fin w → Signal n} (h : ∀ i, Supply G k (P i))
    {g : Signal (n+w)} (a : Run G l (n+w) g) : Run G (k*w+l) n (block P g) := by
  induction w generalizing l with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add] using a
  | succ w ih =>
    let f := feed (fun x => P 0 (x ∘ after n w)) g
    have e : Run G (k+l) (n+w) f :=
      ((h 0).attach (fun i => .bit (after n w i))).before a
    have eq : block P g = block (fun i : Fin w => P i.succ) f := by
      funext x
      have j (y : Bits w) : f (stack y x) = avg (P 0 x)
          (g (Net.push false (stack y x))) (g (Net.push true (stack y x))) := by
        have z : stack y x ∘ after n w = x := stack_after y x
        unfold f feed expect
        dsimp only
        rw [z]
      have t (b : Bool) (y : Bits w) :
          stack (Net.push b y) x = Net.push b (stack y x) := by
        simp only [stack,Net.push_zero,Net.push_succ]
        rfl
      unfold block
      rw [cube]
      unfold slice
      simp only [t,j,cube_avg]
      rfl
    rw [eq,show k*(w+1)+l=k*w+(k+l) by ring]
    exact ih (fun i => h i.succ) e

variable {d u : ℝ}

lemma different_means (b : Bool) (d : ℝ) (μ : Means w) :
    cube w μ (penalty d b) = ∏ i, factor d (spin b*μ i) := by
  induction w with
  | zero => simp [cube,penalty]
  | succ m ih =>
    have j (i : Bool) :
        slice (@penalty (m+1) d b) i = fun y => factor d (spin b*spin i) * penalty d b y := by
      funext y
      simp only [slice,penalty,Fin.prod_univ_succ,Net.push_zero,Net.push_succ]
    rw [cube,j,j,cube_scale,cube_scale,ih,Fin.prod_univ_succ,spin_false,spin_true]
    unfold tailMean avg factor
    ring

/-- Non-identically distributed draws with the same exponential penalty. -/
lemma block_margin (p : 0 < d) (q : d ≤ 1) (l : 0 < m)
    (b c : Bool) {P : Fin m → Signal n} {g : Signal (n+m)} {x : Bits n}
    (h : ∀ i, |P i x| ≤ 1)
    (a : (∏ i, factor d (spin b * P i x)) ≤ riskBase d ^ m)
    (t : ∀ y, |g y| ≤ 1) (e : u ≤ 1)
    (f : ∀ y : Bits m, d ≤ spin b*meanSpin y → u ≤ spin c*g (stack y x)) :
    u - 2*(riskBase d)^m ≤ spin c*block P g x := by
  have j (y : Bits m) : u + (-2)*penalty d b y ≤ spin c*g (stack y x) := by
    rcases lt_or_ge (spin b*meanSpin y) d with w|w
    · have i := (abs_le.mp (abs_prod₁ (spin_abs c).le (t (stack y x)))).1
      linarith only [e,i,bad_bundle p q l b y w]
    · linarith only [f y w,penalty_pos p q b y]
  have i := cube_mono (a:=fun i => P i x) h j
  rw [cube_add _ (fun _ => u) (fun y => (-2)*penalty d b y),cube_const,cube_scale,
    cube_scale,different_means] at i
  unfold block
  linarith only [i,a]

end Fixed
end ParityNoise
end
