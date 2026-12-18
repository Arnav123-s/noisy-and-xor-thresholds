import ParityNoise.Observations.Exposure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Unnormalized masses of reaching a transcript. All losses are
evaluated on edges of the input cube. No independence of posterior
coordinates is required. -/
noncomputable section
namespace ParityNoise

variable {n : ℕ}

def edges (v : Signal n) : ℝ := ∑ x, variation v x

def vertices (n : ℕ) : ℝ := ∑ _ : Bits n, (1:ℝ)

def mass (μ : Signal n) : ℝ := ∑ x, μ x

def positiveMass (μ : Signal n) := ∀ x, 0 < μ x

def follow (μ p : Signal n) : Signal n := fun x => μ x*p x

def other (p : Signal n) : Signal n := fun x => 1-p x

abbrev Signs (n : ℕ) := Bits n → Fin n → ℝ

def light (w : Signs n) := ∀ x i, |w x i| ≤ 1

def flux (w : Signs n) (μ v : Signal n) : ℝ :=
  ∑ x, ∑ i, w x i * (μ x*v x - μ (neighbor i x)*v (neighbor i x))

namespace Risk

def capped (T r : ℝ) := min T r

def miss (T : ℝ) (μ : Signal n) (x : Bits n) (i : Fin n) :=
  1 - capped T (μ (neighbor i x) / μ x)

def error (T : ℝ) (w : Signs n) (μ : Signal n) (x : Bits n) :=
  ∑ i, w x i * miss T μ x i

def drift (T : ℝ) (μ : Signal n) (x : Bits n) := ∑ i, miss T μ x i

def envelope (z r : ℝ) := Real.sqrt (z^2 + r^2)

def energy (T z : ℝ) (w : Signs n) (μ : Signal n) (x : Bits n) :=
  envelope z (error T w μ x) - drift T μ x

def toll (μ : Signal n) (x : Bits n) (i : Fin n) :=
  |Real.log (μ (neighbor i x)) - Real.log (μ x)|

def potential (T z : ℝ) (w : Signs n) (μ : Signal n) :=
  ∑ x, μ x * (energy T z w μ x + (2/Real.log T) * ∑ i, toll μ x i)

def increment (T z C : ℝ) := (C*T)^2/(2*z) + 2*C/Real.log T

end Risk
end ParityNoise

end

/-! Edge reversal and the finite mass identities used in the count. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {μ p v : Signal n} {η B : ℝ}

lemma vertex_positive (n : ℕ) : 0 < vertices n := by
  unfold vertices
  exact Finset.sum_pos (fun _ _ => by norm_num) Finset.univ_nonempty

lemma flip_sum (i : Fin n) (f : Signal n) :
    (∑ x, f (neighbor i x)) = ∑ x, f x := by
  let e : Bits n ≃ Bits n := ⟨neighbor i,neighbor i,neighbor_twice i,neighbor_twice i⟩
  exact Equiv.sum_comp e f

lemma reverse_edges (f : Signs n) :
    (∑ x, ∑ i, f (neighbor i x) i) = ∑ x, ∑ i, f x i := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => flip_sum i (fun z => f z i))

lemma other_smooth (a : smoothAt B p) : smoothAt B (other p) := by
  intro x
  have h (i : Fin n) : |other p x - other p (neighbor i x)| = |p x-p (neighbor i x)| := by
    unfold other
    rw [show 1-p x-(1-p (neighbor i x))= -(p x-p (neighbor i x)) by ring,abs_neg]
  simpa only [variation,h] using a x

lemma follow_pos (i : positiveMass μ) (a : 0 < η) (j : ∀ x, η ≤ p x) :
    positiveMass (follow μ p) := fun x => mul_pos (i x) (a.trans_le (j x))

lemma mass_split (μ p : Signal n) :
    mass (follow μ p) + mass (follow μ (other p)) = mass μ := by
  rw [mass,mass,← Finset.sum_add_distrib,mass]
  apply Finset.sum_congr rfl
  intro x _
  unfold follow other
  ring

lemma flux_split (w : Signs n) (μ p v r : Signal n) :
    flux w μ (selectLaw p v r) =
    flux w (follow μ p) v + flux w (follow μ (other p)) r := by
  unfold flux
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold selectLaw follow other
  ring

lemma flux_signs (v : Signal n) :
    ∃ w : Signs n, light w ∧ flux w (fun _ => 1) v = edges v := by
  let w : Signs n := fun x i => if v (neighbor i x) ≤ v x then 1 else -1
  refine ⟨w,?_,?_⟩
  · intro x i
    unfold w
    split <;> norm_num
  · unfold flux edges variation
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro i _
    simp only [one_mul,w]
    split
    · next h => rw [one_mul,abs_of_nonneg (sub_nonneg.mpr h)]
    · next h => rw [neg_one_mul,abs_of_nonpos (sub_nonpos.mpr (not_le.mp h).le)]

end ParityNoise

end

/-! Passing an average-variation estimate to public mixtures and to
Boolean targets. Both orientations of each cube edge are counted. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {v w : Signal n} {p δ : ℝ} {f : Bits n → Bool}

def sensitivity (f : Bits n → Bool) (x : Bits n) : ℝ :=
  ∑ i, gapBit (f x) (f (neighbor i x))

def DenseEdges (α : ℝ) (f : Bits n → Bool) : Prop :=
  vertices n * (α*n) ≤ ∑ x, sensitivity f x

lemma parity_dense (n : ℕ) : DenseEdges 1 (fullParity n) := by
  have e (x : Bits n) (i : Fin n) :
      gapBit (fullParity n x) (fullParity n (neighbor i x)) = 1 := by
    apply if_neg
    intro h
    have a := full_flip i x
    rw [← h] at a
    cases w : fullParity n x <;> norm_num [w] at a
  have a (x : Bits n) : sensitivity (fullParity n) x = (n:ℝ) := by
    simp [sensitivity,e]
  unfold DenseEdges vertices
  simp only [Finset.sum_mul,one_mul,a,le_refl]

lemma margin_edge (m : Margin δ f v) (x : Bits n) (i : Fin n) :
    2*δ * gapBit (f x) (f (neighbor i x)) ≤ |v x-v (neighbor i x)| := by
  unfold gapBit
  split
  · simp
  next j =>
    have a := m x
    have b := m (neighbor i x)
    have t := le_abs_self (v x - v (neighbor i x))
    have r := neg_le_abs (v x - v (neighbor i x))
    cases l : f x <;> cases s : f (neighbor i x) <;>
      simp only [l,s,spin_false,spin_true] at a b j <;> first | contradiction | linarith

lemma dense_margin {α : ℝ} (a : 0 < δ) (m : Margin δ f v) (b : DenseEdges α f) :
    vertices n * (2*(δ*α*n)) ≤ edges v := by
  rw [show vertices n * (2*(δ*α*n))=2*δ*(vertices n*(α*n)) by ring]
  apply (mul_le_mul_of_nonneg_left b (show 0 ≤ 2*δ by positivity)).trans
  unfold sensitivity edges variation
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => margin_edge m x i

lemma edges_mix (a : 0 ≤ p) (b : p ≤ 1) (v w : Signal n) :
    edges (mix p v w) ≤ p*edges v+(1-p)*edges w := by
  unfold edges variation
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let y := neighbor i x
  rw [show mix p v w x - mix p v w (neighbor i x) =
      p*(v x-v y)+(1-p)*(w x-w y) by unfold mix y; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg (sub_nonneg.mpr b)]

lemma hull_edges {S : Signal n → Prop} {K : ℝ} (h : Hull S v)
    (e : ∀ w, S w → edges w ≤ K) : edges v ≤ K := by
  induction h with
  | point j => exact e _ j
  | join a b _ _ ih jh =>
    apply (edges_mix a b _ _).trans
    exact (add_le_add (mul_le_mul_of_nonneg_left ih a)
      (mul_le_mul_of_nonneg_left jh (sub_nonneg.mpr b))).trans_eq (by ring)

end ParityNoise

end

/-! A smooth majorant of absolute value with slope bounded by one.
The proof uses an exact difference of squares, without calculus. -/
noncomputable section
namespace ParityNoise.Risk
variable {z x y p u v a b c M : ℝ}

lemma env_sq (z x : ℝ) : envelope z x ^ 2 = z^2+x^2 :=
  Real.sq_sqrt (by positivity)

lemma env_z (z x : ℝ) : z ≤ envelope z x := by
  have h : 0 ≤ envelope z x := Real.sqrt_nonneg _
  nlinarith only [h,env_sq z x,sq_nonneg x]

lemma env_abs (z x : ℝ) : |x| ≤ envelope z x := by
  have h : 0 ≤ envelope z x := Real.sqrt_nonneg _
  nlinarith only [h,env_sq z x,sq_nonneg z,sq_abs x]

lemma env_linear (h : 0 < z) (x y : ℝ) (m : |y-x| ≤ M) :
    envelope z y ≤ envelope z x + (x/envelope z x)*(y-x) + M^2/(2*z) := by
  have j := h.trans_le (env_z z x)
  have b : (y-x)^2 ≤ M^2 := sq_of_abs m
  have e : envelope z y ≤ envelope z x + (x/envelope z x)*(y-x)
      + M^2/(2*envelope z x) := by
    apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) j)
    rw [mul_add,mul_add,mul_div_cancel₀ _ (by positivity)]
    have t : 2*envelope z x * (x/envelope z x*(y-x)) = 2*x*(y-x) := by field_simp; ring
    rw [t]
    linarith only [env_sq z x,env_sq z y,b,sq_nonneg (envelope z y-envelope z x)]
  exact e.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [env_z z x])))

lemma env_step (h : 0 < z) (l : 0 ≤ p) (r : p ≤ 1)
    (i : |u-x| ≤ M) (j : |v-x| ≤ M)
    (w : |p*(u-x)+(1-p)*(v-x)| ≤ p*a+(1-p)*b-c) :
    p*(envelope z u-a)+(1-p)*(envelope z v-b) ≤ envelope z x-c+M^2/(2*z) := by
  have s : |x/envelope z x| ≤ 1 := by
    rw [abs_div,abs_of_pos (h.trans_le (env_z z x))]
    exact (div_le_one (h.trans_le (env_z z x))).mpr (env_abs z x)
  have f := (le_abs_self _).trans (abs_prod₁ s w)
  linarith only [mul_le_mul_of_nonneg_left (env_linear h x u i) l,
    mul_le_mul_of_nonneg_left (env_linear h x v j) (sub_nonneg.mpr r),f]

end ParityNoise.Risk

end
