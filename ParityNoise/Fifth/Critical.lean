import ParityNoise.Model.Basis
import Mathlib.Topology.Order.IntermediateValue
import ParityNoise.Windows.Coding
import ParityNoise.Banks.Forests
import ParityNoise.Simulation.Accounting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Critical data for parity noise when AND may be noiseless. -/
noncomputable section
namespace ParityNoise.Five

def point (t : ℝ) := 5*(1+t)/12
def slope (t : ℝ) := 5*t*(point t)^4

structure Critical (t : ℝ) : Prop where
  lo : 0 ≤ t
  hi : t ≤ 1
  eq : slope t = 1

variable {s t : ℝ}

lemma slope_strict (a : 0 ≤ s) (b : s < t) : slope s < slope t := by
  have h : 0 < point s := by unfold point; linarith
  have e : point s ≤ point t := by unfold point; linarith
  unfold slope
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : 5*s < 5*t) (pow_pos h 4))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le e 4) (by linarith))

lemma Critical.unique (h : Critical s) (j : Critical t) : s = t := by
  rcases lt_trichotomy s t with e|e|e
  · linarith [slope_strict h.lo e,h.eq,j.eq]
  · exact e
  · linarith [slope_strict j.lo e,h.eq,j.eq]

theorem critical_exists : ∃! t, Critical t := by
  have c : Continuous slope := by unfold slope point; fun_prop
  obtain ⟨t,⟨a,b⟩,e⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    c.continuousOn (show (1:ℝ) ∈ Set.Icc (slope 0) (slope 1) by
      constructor <;> norm_num [slope,point])
  have h : Critical t := ⟨a,b,e⟩
  exact ⟨t,h,fun _ j => j.unique h⟩

namespace Critical
variable (h : Critical t)
include h

lemma bounds : 733989/1000000 < t ∧ t < 733990/1000000 := by
  have a : slope (733989/1000000) < 1 := by norm_num [slope,point]
  have b : 1 < slope (733990/1000000) := by norm_num [slope,point]
  constructor
  · by_contra! e
    rcases e.eq_or_lt with rfl|r
    · exact a.ne h.eq
    · linarith [h.eq,slope_strict h.lo r]
  · by_contra! e
    rcases e.eq_or_lt with rfl|r
    · exact b.ne' h.eq
    · linarith [h.eq,slope_strict (by norm_num) r]

lemma pos : 0 < t := by linarith [h.bounds.1]
lemma unit : t ≤ 734/1000 := by linarith [h.bounds.2]
lemma point_bounds : 72249/100000 ≤ point t ∧ point t ≤ 72250/100000 := by
  unfold point
  constructor <;> linarith [h.bounds.1,h.bounds.2]

lemma point_pos : 0 < point t := by linarith [h.point_bounds.1]

lemma mass : t*(point t)^5 = point t/5 := by
  have e := h.eq
  unfold slope at e
  linear_combination point t / 5 * e

lemma fixed : (1+t)/2-t*(point t)^5 = point t := by
  rw [h.mass]
  unfold point
  ring

end Critical
end ParityNoise.Five

end

/-! Probabilities in the AND-perfect model. A parity gate with true
realizes the reflected affine map, never a protected inversion. -/
noncomputable section
namespace ParityNoise.Five
variable {n : ℕ} {t : ℝ}

def invp (t x : ℝ) := (1+t)/2-t*x
def gate (t x y : ℝ) := (1-t)/2+t*(x+y-2*x*y)
def T (t x : ℝ) := invp t (x^5)
def scale (v : ℝ) := (1-v)/2

lemma prob_and (f g : Formula n) (x : Bits n) :
    (Formula.node .meet 1 f g).prob x = f.prob x*g.prob x := by
  simp only [Formula.prob,Formula.eval,Kind.val,both]
  ring

lemma prob_xor (t : ℝ) (f g : Formula n) (x : Bits n) :
    (Formula.node .parity t f g).prob x = gate t (f.prob x) (g.prob x) := by
  simp only [Formula.prob,Formula.eval,Kind.val,gate]
  ring

lemma prob_flip (t : ℝ) (f : Formula n) (x : Bits n) :
    (f.flipPaid t).prob x = invp t (f.prob x) := by
  simp only [Formula.prob,Formula.eval_flipPaid,invp]
  ring

def copies (f : Formula n) : ℕ → Formula n
  | 0 => .lit true
  | j+1 => .node .meet 1 (copies f j) f

lemma copies_ok {f : Formula n} (a : f.Legal (pair 1 t)) (j : ℕ) :
    (copies f j).Legal (pair 1 t) := by
  induction j with
  | zero => trivial
  | succ _ h => exact ⟨rfl,h,a⟩

lemma copies_prob (f : Formula n) (x : Bits n) (j : ℕ) :
    (copies f j).prob x = (f.prob x)^j := by
  induction j with
  | zero => norm_num [copies,Formula.prob,Formula.eval]
  | succ j h => rw [copies,prob_and,h,pow_succ]

theorem five_response {f : Formula n} (a : f.Legal (pair 1 t)) :
    ((copies f 5).flipPaid t).Legal (pair 1 t) ∧
    ∀ x, ((copies f 5).flipPaid t).prob x = T t (f.prob x) := by
  refine ⟨(copies_ok a 5).flipPaid,?_⟩
  intro x
  rw [prob_flip,copies_prob,T]

namespace Witness
def conjunction : (n : ℕ) → Formula n
  | 0 => .lit true
  | m+1 => .node .meet 1 (.bit 0) ((conjunction m).pull Fin.succ)

lemma conj_ok (n : ℕ) (t : ℝ) : (conjunction n).Legal (pair 1 t) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨rfl,trivial,ih.pull Fin.succ⟩

lemma conj_prob (n : ℕ) (x : Bits n) :
    (conjunction n).prob x = if ∀ i, x i = true then 1 else 0 := by
  classical
  induction n with
  | zero => norm_num [conjunction,Formula.prob,Formula.eval]
  | succ n ih =>
    have e : (Formula.pull Fin.succ (conjunction n)).prob x =
        (conjunction n).prob (x ∘ Fin.succ) := by
      rw [Formula.prob,Formula.eval_pull]; rfl
    rw [conjunction,prob_and,e,ih]
    simp only [Fin.forall_fin_succ]
    cases b : x 0 <;> simp [Formula.prob,Formula.eval,b,Function.comp_def]

theorem opposed_sensitivity (n : ℕ) (t : ℝ) :
    let c := conjunction (n+2)
    c.Legal (pair 1 t) ∧ c.prob (fun _ => true) = 1 ∧ c.prob (fun _ => false) = 0 ∧
      ∀ i, c.prob (fun j => decide (j ≠ i)) = 0 ∧
        c.prob (fun j => decide (j = i)) = 0 := by
  refine ⟨conj_ok _ _,?_,?_,?_⟩
  · simp [conj_prob]
  · simp [conj_prob]
  intro i
  obtain ⟨k,h⟩ := exists_ne i
  constructor
  · rw [conj_prob,if_neg]
    exact fun g => by simpa using g i
  · rw [conj_prob,if_neg]
    exact fun g => by simpa [h] using g k

end Witness
end ParityNoise.Five

end

/-! Certified natural logarithm bounds and a control for the scalar
entropy tangent. All displayed decimal constants are rational. -/
noncomputable section
namespace ParityNoise.Five
open Real
variable {t x : ℝ}

def ell (t : ℝ) := -log (point t)
def ent (x : ℝ) := -x*log x
def phi (x : ℝ) := x*log x-x+1

set_option maxHeartbeats 1200000 in
lemma ln_two : (6931:ℝ)/10000 ≤ log 2 ∧ log 2 ≤ 6932/10000 :=
  by
    have h := Real.abs_log_sub_add_sum_range_le
      (show |(1:ℝ)/2|<1 by norm_num [abs_lt]) 16
    rw [show (1:ℝ)-1/2 = 2⁻¹ by norm_num,Real.log_inv,abs_le] at h
    norm_num [Finset.sum_range_succ,abs_div] at h
    constructor <;> linarith

set_option maxHeartbeats 800000 in
lemma Critical.log_box (h : Critical t) :
    3249/10000 ≤ ell t ∧ ell t ≤ 3252/10000 := by
  have b := Real.abs_log_sub_add_sum_range_le
    (show |(1:ℝ)-72249/100000|<1 by norm_num [abs_lt]) 7
  have a := Real.abs_log_sub_add_sum_range_le
    (show |(1:ℝ)-72250/100000|<1 by norm_num [abs_lt]) 7
  rw [sub_sub_cancel,abs_le] at a b
  norm_num [Finset.sum_range_succ,abs_div] at a b
  unfold ell
  exact ⟨by linarith [log_le_log h.point_pos h.point_bounds.2],
    by linarith [log_le_log (by norm_num) h.point_bounds.1]⟩

lemma ln_six : log (6/5) ≤ 183/1000 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(1:ℝ)-6/5|<1 by norm_num [abs_lt]) 5
  rw [sub_sub_cancel,abs_le] at h
  norm_num [Finset.sum_range_succ,abs_div] at h
  linarith

lemma ln_five : log (5/4) ≤ 224/1000 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(1:ℝ)-5/4|<1 by norm_num [abs_lt]) 5
  rw [sub_sub_cancel,abs_le] at h
  norm_num [Finset.sum_range_succ,abs_div] at h
  linarith

lemma phi_nonneg (a : 0 < x) : 0 ≤ phi x := by
  have j := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos a) a.le
  rw [mul_sub,mul_inv_cancel₀ a.ne'] at j
  unfold phi
  linarith

lemma phi_upper (a : 0 < x) : phi x ≤ (x-1)^2 := by
  unfold phi
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos a) a.le]

lemma entropy_pow {p z : ℝ} (a : 0 < p) (b : 0 < z) (k : ℕ) :
    ent (p^k*z) = p^k*((-(k:ℝ)*log p)*z-z*log z) := by
  unfold ent
  rw [log_mul (pow_pos a k).ne' b.ne',log_pow]
  ring

end ParityNoise.Five

end
