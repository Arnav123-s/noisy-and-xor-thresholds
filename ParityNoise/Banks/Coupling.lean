import ParityNoise.Simulation.Concentration
import ParityNoise.Bounds.Reserve
import ParityNoise.Bounds.Certificate

/-! Push a certificate through one bank by averaging its coefficients
at the base law only. Uniformity in the comparison law is essential. -/
noncomputable section
namespace ParityNoise
variable {m n : ℕ} {a b : Means m} {z K L : ℝ} {v : Signal m}

def taxes (a : Means m) (c : Bits m → Means m) (z : ℝ) (i : Fin m) :=
  cube m a (fun x => c x i) * (1/z)

lemma taxes_total (hz : 0 < z) (ha : ∀ i, |a i| ≤ 1)
    {c : Bits m → Means m} (h : ∀ x, Fees (c x) K) :
    Fees (taxes a c z) (K*(1/z)) := by
  constructor
  · intro i
    exact mul_nonneg (cube_positive ha (fun y => (h y).1 i)) (by positivity)
  · unfold taxes
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have t := cube_mono (f:=fun x => ∑ i, c x i) (g:=fun _ => K) ha (fun x => (h x).2)
    rw [cube_const,cube_sum a _ (fun i x => c x i)] at t
    exact t

lemma charge_expect (a b : Means m) (c : Means m) (x : Bits m) :
    cube m (shiftBits a b x) (charge c x) =
      ∑ i, c i * jump (a i) (b i) (x i) := by
  unfold charge
  rw [cube_sum _ _ (fun i y => c i * gapBit (x i) (y i))]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [cube_scale,cube_pin _ i (gapBit (x i)),shiftBits,moved_jump]

lemma pay_one (hz : 0 < z) (hu : z ≤ 1) (ha : ∀ i, Separated z (a i))
    (hb : ∀ i, |b i| ≤ 1) {c : Means m} (hc : ∀ i, 0 ≤ c i)
    (x : Bits m) (h : ∀ y, |v x - v y| ≤ charge c x y) :
    |v x - cube m (shiftBits a b x) v| ≤
      ∑ i, c i * (1/z) * |a i - b i| := by
  have s (i : Fin m) : |shiftBits a b x i| ≤ 1 :=
    moved_bound (ha i).1 (hb i) _
  have e := cube_error (f:=fun _ => v x) (g:=v) (d:=charge c x) s h
  rw [cube_const,charge_expect] at e
  apply e.trans
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (jump_charge hz hu (ha i) (hb i) _) (hc i)

lemma cube_bill (hz : 0 < z) (hu : z ≤ 1) (ha : ∀ i, Separated z (a i))
    (hb : ∀ i, |b i| ≤ 1) {c : Bits m → Means m} (hc : ∀ x i, 0 ≤ c x i)
    (h : ∀ x y, |v x - v y| ≤ charge (c x) x y) :
    |cube m a v - cube m b v| ≤ ∑ i, taxes a c z i * |a i-b i| := by
  have p := fun i => (ha i).1
  have e := cube_error (f:=v) (g:=fun x => cube m (shiftBits a b x) v)
    (d:=fun x => ∑ i, c x i * (1/z) * |a i-b i|) p
    (fun x => pay_one hz hu ha hb (hc x) x (h x))
  rw [cube_coupling p hb,cube_sum a _ (fun i x => c x i * (1/z) * |a i-b i|)] at e
  apply e.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [taxes]
  have eq (x : Bits m) :
      c x i * (1/z) * |a i-b i| = (1/z * |a i-b i|)*c x i := by ring
  simp only [eq,cube_scale]
  ring

lemma LocalCost.compose (hz : 0 < z) (hu : z ≤ 1) {P : Fin m → Signal n} (x : Bits n)
    (a : ∀ i y, Separated z (P i y)) (b : ∀ y, LocalCost K v y)
    (f : ∀ i, LocalCost L (P i) x) (l : 0 ≤ L) :
    LocalCost (K*(1/z)*L) (integrate P v) x := by
  classical
  unfold LocalCost at b f
  choose c hc cc vc using b
  choose e he ee pe using f
  let t := taxes (fun i => P i x) c z
  have g : Fees t (K*(1/z)) := taxes_total hz (fun i => (a i x).1) (fun y => ⟨hc y,cc y⟩)
  refine ⟨fun j => ∑ i, t i * e i j,?_,?_,?_⟩
  · exact fun j => Finset.sum_nonneg (fun i _ => mul_nonneg (g.1 i) (he i j))
  · rw [Finset.sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right g.2 l)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ee i) (g.1 i)
  · intro y
    apply (cube_bill (a:=fun i => P i x) (b:=fun i => P i y) hz hu
      (fun i => a i x) (fun i => (a i y).1) hc vc).trans
    unfold charge
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (pe i y) (g.1 i)

end ParityNoise

end

/-! Arbitrarily many gates and arbitrarily wide banks. Only a new
round can multiply the upper bound on fractional certificate cost. -/
noncomputable section
namespace ParityNoise
variable {u z K L : ℝ} {n : ℕ}

lemma tree_separated (h : u < 1) {f : Formula n} (hf : f.Legal (broad u)) (x : Bits n) :
    Separated (1-max R u) (f.eval x) := by
  have w := broad_bound h.le
  refine ⟨Formula.eval_bound w hf x,?_⟩
  cases f with
  | bit | lit => exact Or.inl (spin_abs _)
  | node op a p q =>
    right
    rw [sub_sub_cancel]
    obtain ⟨s,l,r⟩ := hf
    have f := Formula.eval_bound w l x
    have g := Formula.eval_bound w r x
    cases op with
    | meet => exact (both_bound f g).trans ((show |a| ≤ R from s).trans (le_max_left _ _))
    | parity =>
      change |a*(p.eval x*q.eval x)| ≤ _
      rw [mul_comm a]
      exact abs_prod₁ (abs_prod₁ f g) ((show |a| ≤ u from s).trans (le_max_right _ _))

theorem round_local_bound (l : 0 ≤ u) (h : u < 1) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ d n (v : Signal n), Rounds (broad u) d n v →
      ∀ x, LocalCost (K^(d+1)) v x := by
  obtain ⟨L,j,c⟩ := tree_local_bound l h
  let z := 1-max R u
  have a : 0 < z := sub_pos.mpr (max_lt R_lt h)
  have b : z ≤ 1 := sub_le_self _ (R_pos.le.trans (le_max_left _ _))
  have lp : 0 ≤ L := by linarith
  have g : L ≤ 1/z*L := le_mul_of_one_le_left lp ((one_le_div a).mpr b)
  refine ⟨1/z*L,j.trans g,?_⟩
  intro d
  induction d with
  | zero =>
    intro n v hv x
    rw [pow_one]
    rw [Rounds,Mixed] at hv
    apply Hull.localize hv
    rintro _ ⟨f,hf,rfl⟩
    exact (c n f hf x).grow g
  | succ d ih =>
    intro n v hv x
    rw [Rounds] at hv
    apply Hull.localize hv
    rintro _ ⟨m,P,f,hP,hf,rfl⟩
    have e := LocalCost.compose (P:=fun i => (P i).eval) a b x
      (fun i y => tree_separated h (hP i) y) (ih m f hf) (fun i => c n (P i) (hP i) x) lp
    rw [mul_assoc ((1/z*L)^(d+1))] at e
    rw [pow_succ]
    exact e

theorem local_fractional {δ : ℝ} {f : Bits n → Bool} {v : Signal n} {x : Bits n}
    (h : Margin δ f v) (k : LocalCost K v x) :
    ∃ c : Means n, Fees c K ∧ ∀ y, f x ≠ f y → 2*δ ≤ charge c x y := by
  obtain ⟨c,hc,cc,vc⟩ := k
  refine ⟨c,⟨hc,cc⟩,?_⟩
  intro y e
  have a := h x
  have b := h y
  have t := abs_le.mp (vc y)
  cases l : f x <;> cases r : f y <;> simp only [l,r,spin_false,spin_true] at a b e <;>
    first | contradiction | linarith

end ParityNoise

end
