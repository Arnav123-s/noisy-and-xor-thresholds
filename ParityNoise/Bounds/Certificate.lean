import ParityNoise.Bounds.Transport
import ParityNoise.Bounds.Splitting
import ParityNoise.Bounds.Reserve
import ParityNoise.Observations.Exposure
import ParityNoise.Banks.RoundCollapse

/-! The local coefficients on both nonlinear children are fixed
before the second assignment is chosen. -/
noncomputable section
namespace ParityNoise
variable {p u K j L : ℝ} {n : ℕ} {x : Bits n} {f g : Formula n} {c d : Means n}

lemma join_meet (h : Setup p u K) (l : f.Legal (broad u)) (q : g.Legal (broad u))
    (F : Interior p K f x c) (G : Interior p K g x d) (s : |j| ≤ R)
    (fc : Fees c L) (gd : Fees d L) :
    ∃ z, Fees z L ∧ Interior p K (.node .meet j f g) x z := by
  let a := share (f.eval x) (g.eval x)
  let b := share (g.eval x) (f.eval x)
  have t : p ≤ 1/100 := by linarith [h.small]
  have ha : p ≤ a := t.trans (share_low (F.core x) (G.core x))
  have hb : p ≤ b := t.trans (share_low (G.core x) (F.core x))
  have ok (y : Bits n) : |both j (f.eval y) (g.eval y)| ≤ R :=
    (both_bound ((F.core y).trans R_lt.le) ((G.core y).trans R_lt.le)).trans s
  have e := fc.split gd (h.pos.le.trans ha) (h.pos.le.trans hb)
    (share_sum (F.core x) (G.core x)).le
  refine ⟨_,e,Discount.branch h.toRates l q (s.trans R_lt.le) (.inl rfl)
    ha hb F.disc G.disc,ok,?_⟩
  intro y
  exact joint_pay h l q F G ha hb y (ok x) (ok y)
    (fun v w => meet_bill (F.core x) (F.core y) (G.core x) (G.core y) v w s)

lemma join_xor (h : Setup p u K) (l : f.Legal (broad u)) (q : g.Legal (broad u))
    (F : Interior p K f x c) (G : Interior p K g x d) (s : |j| ≤ u)
    (a0 : f.flat = false) (b0 : g.flat = false)
    (fc : Fees c L) (gd : Fees d L) :
    ∃ z, Fees z L ∧ Interior p K (.node .parity j f g) x z := by
  let a := slicePay (f.eval x) (g.eval x)
  let b := slicePay (g.eval x) (f.eval x)
  have ha : p ≤ a := h.small.trans (slice_min (F.core x) (G.core x))
  have hb : p ≤ b := h.small.trans (slice_min (G.core x) (F.core x))
  have v := s.trans h.hi.le
  have ok (y : Bits n) : |j*(f.eval y*g.eval y)| ≤ R :=
    abs_prod₁ v (prod_core (F.core y) (G.core y))
  have e := fc.split gd (h.pos.le.trans ha) (h.pos.le.trans hb)
    (slice_total (F.core x) (G.core x))
  refine ⟨_,e,Discount.branch h.toRates l q v (.inr ⟨a0,b0⟩)
    ha hb F.disc G.disc,ok,?_⟩
  intro y
  exact joint_pay h l q F G ha hb y (ok x) (ok y)
    (fun s t => xor_bill (F.core x) (F.core y) (G.core x) (G.core y) s t v)

end ParityNoise

end

/-! A flat branch needs a fixed allowance. The other branch contracts
by at least the reserved fraction, even on a chain of many XORs. -/
noncomputable section
namespace ParityNoise
variable {p u K a b j L : ℝ} {n : ℕ} {x : Bits n} {f g : Formula n} {c d : Means n}

lemma swap_gate (op : Kind) (j p q : ℝ) : op.val j j p q = op.val j j q p := by
  cases op <;> simp only [Kind.val,both] <;> ring

lemma Interior.swap {op : Kind} (h : Interior p K (.node op j f g) x c) :
    Interior p K (.node op j g f) x c := by
  have eq (z : Bits n) :
      (Formula.node op j g f).eval z = (Formula.node op j f g).eval z := swap_gate op _ _ _
  have w (k : ℕ) (z : Bits n) :
      (Formula.node op j g f).cut k 0 z = (Formula.node op j f g).cut k 0 z := by
    cases op with
    | meet =>
      cases k with
      | zero => rw [Formula.cut_meet_zero,Formula.cut_meet_zero,zero_mul,zero_mul]
      | succ k => exact swap_gate .meet j (g.cut k 0 z) (f.cut k 0 z)
    | parity =>
      by_cases u : f.flat = true ∨ g.flat = true
      · rw [Formula.cut_free _ _ _ _ _ _ u.symm,Formula.cut_free _ _ _ _ _ _ u,
          mul_comm (g.cut k 0 z)]
      push_neg at u
      have a := Bool.eq_false_iff.mpr u.1
      have b := Bool.eq_false_iff.mpr u.2
      cases k with
      | zero =>
        rw [Formula.cut_parity_zero _ _ _ _ _ b a,Formula.cut_parity_zero _ _ _ _ _ a b,
          zero_mul,zero_mul]
      | succ k =>
        rw [Formula.cut_parity _ _ _ _ _ _ b a,Formula.cut_parity _ _ _ _ _ _ a b,
          mul_comm (g.cut k 0 z)]
  constructor
  · intro k y
    rw [w,w]
    exact h.disc k y
  · intro z
    rw [eq]
    exact h.core z
  · intro y
    rw [eq,eq]
    exact h.pay y

lemma direct_plus (h : Setup p u K) (F : AtFlat p f x c) (G : Interior p K g x d)
    (y : Bits n) (a b : ℝ) (q : 0 ≤ a)
    (e : b ≤ a*fare (g.eval x) (g.eval y) + surcharge*|f.eval x-f.eval y|) :
    b ≤ K*charge (fun i => p*c i+a*d i) x y := by
  rw [charge_add]
  linarith only [e,mul_le_mul_of_nonneg_left (G.pay y) q,
    mul_le_mul (F.2 y) h.basic surcharge_pos.le (F.1.nn h.pos.le y)]

lemma join_one (h : Setup p u K) (l : f.Legal (broad u)) (q : g.Legal (broad u))
    (e : f.flat = true) (F : AtFlat p f x c) (G : Interior p K g x d)
    (fc : Fees c L) (gd : Fees d L) (op : Kind) (s : broad u op j) :
    ∃ z, Fees z L ∧ Interior p K (.node op j f g) x z := by
  have ok (y : Bits n) : |f.eval y| ≤ 1 := Formula.eval_bound (broad_bound h.hi.le) l y
  cases op with
  | meet =>
    change |j| ≤ R at s
    have a : p ≤ R := by linarith [h.small,R_lo]
    have v := fc.split gd h.pos.le R_pos.le (by linarith [h.small,R_hi])
    refine ⟨_,v,Discount.branch h.toRates l q (s.trans R_lt.le) (.inl rfl)
      le_rfl a F.1 G.disc,?_,?_⟩
    · exact fun y => (both_bound (ok y) ((G.core y).trans R_lt.le)).trans s
    · intro y
      exact direct_plus h F G y R _ R_pos.le
        (flat_meet (ok x) (ok y) (G.core x) (G.core y) s)
  | parity =>
    change |j| ≤ u at s
    have v := fc.split gd h.pos.le h.lo (by linarith [h.reserve])
    refine ⟨_,v,Discount.left h.toRates l q s e le_rfl le_rfl F G.disc,?_,?_⟩
    · exact fun y => abs_prod₁ (s.trans h.hi.le) (abs_prod₁ (ok y) (G.core y))
    · intro y
      exact direct_plus h F G y u _ h.lo
        (flat_xor (ok x) (ok y) (G.core x) (G.core y) s h.hi.le)

lemma join_flat (h : Setup p u K) (l : f.Legal (broad u)) (q : g.Legal (broad u))
    (F : AtFlat p f x c) (G : AtFlat p g x d) (s : |j| ≤ R)
    (fc : Fees c L) (gd : Fees d L) :
    ∃ z, Fees z L ∧ Interior p K (.node .meet j f g) x z := by
  have a := Formula.eval_bound (broad_bound h.hi.le) l
  have b := Formula.eval_bound (broad_bound h.hi.le) q
  have o (y : Bits n) : |both j (f.eval y) (g.eval y)| ≤ R := (both_bound (a y) (b y)).trans s
  have v := fc.split gd h.pos.le h.pos.le (by linarith [h.small])
  refine ⟨_,v,Discount.branch h.toRates l q (s.trans R_lt.le) (.inl rfl)
    le_rfl le_rfl F.1 G.1,o,?_⟩
  intro y
  have w := fare_shift (o x) (o y) (o x)
  have n : fare (both j (f.eval x) (g.eval x)) (both j (f.eval x) (g.eval x)) = 0 := by
    simp [fare,travel,liftCost]
  rw [n,zero_add,abs_sub_comm] at w
  apply w.trans
  rw [charge_add]
  have e := (binary_unit .meet (s.trans R_lt.le) (a x) (b y)).trans (add_le_add (F.2 y) (G.2 y))
  exact (mul_le_mul h.basic e (abs_nonneg _) (surcharge_pos.le.trans h.basic)).trans_eq (by ring)

end ParityNoise

end

/-! The same unit of budget suffices at every tree size, for arbitrary
repetitions of raw labels and at the critical value of the nonlinear gain. -/
noncomputable section
namespace ParityNoise
variable {p u K : ℝ} {n : ℕ}

lemma interior_certificate (h : Setup p u K) {f : Formula n} (l : f.Legal (broad u))
    (core : f.flat = false) (x : Bits n) :
    ∃ c, Fees c (2*allowance u 0) ∧ Interior p K f x c := by
  induction f with
  | bit | lit => contradiction
  | node op j f g ih jh =>
    obtain ⟨s,a,b⟩ := l
    cases r : f.flat <;> cases t : g.flat
    · obtain ⟨c,fc,F⟩ := ih a r
      obtain ⟨d,gd,G⟩ := jh b t
      cases op with
      | meet => exact join_meet h a b F G s fc gd
      | parity => exact join_xor h a b F G s r t fc gd
    · obtain ⟨c,fc,F⟩ := ih a r
      obtain ⟨d,gd,G⟩ := flat_charge h.toRates b t x
      obtain ⟨z,v,w⟩ := join_one h b a t G F gd fc op s
      exact ⟨z,v,w.swap⟩
    · obtain ⟨c,fc,F⟩ := flat_charge h.toRates a r x
      obtain ⟨d,gd,G⟩ := jh b t
      exact join_one h a b r F G fc gd op s
    · obtain ⟨c,fc,F⟩ := flat_charge h.toRates a r x
      obtain ⟨d,gd,G⟩ := flat_charge h.toRates b t x
      cases op with
      | meet => exact join_flat h a b F G s fc gd
      | parity => simp [Formula.flat,r,t] at core

lemma LocalCost.grow {v : Signal n} {x : Bits n} (h : LocalCost p v x)
    (e : p ≤ K) : LocalCost K v x := by
  obtain ⟨c,a,b,q⟩ := h
  exact ⟨c,a,b.trans e,q⟩

lemma single_certificate (h : Setup p u K) {f : Formula n} (l : f.Legal (broad u))
    (x : Bits n) : LocalCost (2*K*(2*allowance u 0)) f.eval x := by
  cases e : f.flat with
  | true =>
    obtain ⟨c,w,v⟩ := flat_charge h.toRates l e x
    refine ⟨c,w.1,w.2.trans ?_,v.2⟩
    exact le_mul_of_one_le_left (by have := allowance_pos h.hi 0; positivity)
      (by linarith [h.scale])
  | false =>
    obtain ⟨c,w,v⟩ := interior_certificate h l e x
    have a : 0 ≤ 2*K := by linarith [h.scale]
    refine ⟨fun i => 2*K*c i,fun i => mul_nonneg a (w.1 i),?_,?_⟩
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left w.2 a
    · intro y
      rw [charge_mul]
      linarith only [(fare_bounds (v.core x) (v.core y)).1,v.pay y]

theorem tree_local_bound (l : 0 ≤ u) (q : u < 1) :
    ∃ L : ℝ, 2 ≤ L ∧ ∀ n (f : Formula n), f.Legal (broad u) →
      ∀ x, LocalCost L f.eval x := by
  obtain ⟨p,K,h⟩ := setup_exists l q
  exact ⟨max 2 (2*K*(2*allowance u 0)),le_max_left _ _,
    fun _ _ a x => (single_certificate h a x).grow (le_max_right _ _)⟩

end ParityNoise

end

/-! A gate is exposed to the adaptive experiment precisely when it has
at least two readers. No topological or width condition is imposed. -/
noncomputable section
namespace ParityNoise
variable {n m s : ℕ} {u B : ℝ} {v : Signal n} {x : Bits n}

lemma local_variation (w : LocalCost B v x) : variation v x ≤ B := by
  obtain ⟨c,_,l,k⟩ := w
  apply le_trans _ l
  apply Finset.sum_le_sum
  intro i _
  apply (k (neighbor i x)).trans
  rw [charge,Finset.sum_eq_single i]
  · cases h : x i <;> simp [neighbor,h,gapBit]
  · intro j _ h
    simp [neighbor,h,gapBit]
  · simp

lemma half_smooth (h : smoothAt B v) : smoothAt B (fun x => (1+v x)/2) := by
  intro x
  apply le_trans _ (h x)
  unfold variation
  apply Finset.sum_le_sum
  intro i _
  dsimp only
  rw [show (1+v x)/2-(1+v (neighbor i x))/2=(v x-v (neighbor i x))/2 by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_nonneg (v x-v (neighbor i x))]

lemma root_atoms (r : u < 1) {f : Formula n} (h : f.Legal (broad u)) (g : f.gated) :
    atoms ((1-max R u)/2) (fun x => (1+f.eval x)/2) := by
  intro x
  have j : |f.eval x| ≤ max R u := by
    cases f with
    | lit | bit => contradiction
    | node op a f q =>
      obtain ⟨d,l,v⟩ := h
      have w := broad_bound r.le
      have m := Formula.eval_bound w l x
      have k := Formula.eval_bound w v x
      cases op with
      | meet => exact (both_bound m k).trans ((show |a| ≤ R from d).trans (le_max_left _ _))
      | parity =>
        change |a*(f.eval x*q.eval x)| ≤ _
        rw [mul_comm]
        exact abs_prod₁ (abs_prod₁ m k) ((show |a| ≤ u from d).trans (le_max_right _ _))
  dsimp only
  constructor <;> linarith [abs_le.mp j]

lemma program_experiment (r : u < 1)
    (e : ∀ n (f : Formula n), f.Legal (broad u) → smoothAt B f.eval)
    (p : Program m) (l : p.Legal (broad u)) (S : Fin m → Formula n)
    (a : ∀ i, (S i).Legal (broad u)) (k : Frontier S p) (c : p.shared ≤ s) :
    Experiment ((1-max R u)/2) B n s (gather S p.eval) := by
  induction p generalizing s with
  | output f =>
    have eq : gather S (Program.output f).eval = (f.inject S).eval := by
      funext x
      apply Formula.conditional (S:=S) _ f _ x (fun _ => rfl)
      exact fun i => (k i).imp_left (fun v => v x)
    rw [eq]
    have g := Formula.inject_legal a (show f.Legal (broad u) from l)
    exact .finish (Formula.eval_bound (broad_bound r.le) g) (e _ _ g)
  | store f q ih =>
    obtain ⟨b,j,w⟩ := l
    have g := Formula.inject_legal a j
    have t (f : Formula n) (v : f.Legal (broad u)) :
        ∀ i, (prepend f S i).Legal (broad u) := by
      intro i
      cases i using Fin.cases with
      | zero => rw [pre_zero]; exact v
      | succ i => rw [pre_succ]; exact a i
    rw [Program.shared] at c
    by_cases h : 2 ≤ q.uses 0
    · rw [if_pos h] at c
      cases s with
      | zero => omega
      | succ s =>
        rw [branch_law k]
        have y (d : Bool) : Experiment ((1-max R u)/2) B n s
            (gather (prepend (.lit d) S) q.eval) :=
          ih w _ (t (.lit d) trivial) (k.push (Or.inl (fun _ => spin_abs d))) (by omega)
        exact .ask (root_atoms r g (Formula.inject_gated S b)) (half_smooth (e _ _ g))
          (y false) (y true)
    · rw [if_neg h] at c
      rw [delay k]
      exact ih w _ (t _ g) (k.push (.inr (by omega))) (by omega)

theorem expose_shared (l : 0 ≤ u) (h : u < 1) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ n (p : Program n) (s : ℕ), p.Legal (broad u) → p.shared ≤ s →
      Experiment ((1-max R u)/2) B n s p.eval := by
  obtain ⟨b,v,e⟩ := tree_local_bound l h
  refine ⟨b,v,?_⟩
  intro n p s a c
  let S : Fin n → Formula n := Formula.bit
  have i : Frontier S p := fun j => .inl (fun x => spin_abs (x j))
  have g := program_experiment h (B:=b) (fun _ _ w x => local_variation (e _ _ w x))
    p a S (fun _ => trivial) i c
  have eq : gather S p.eval = p.eval := funext fun x => cube_point x p.eval
  rwa [eq] at g

end ParityNoise

end
