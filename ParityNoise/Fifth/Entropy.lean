import ParityNoise.Fifth.Critical
import Mathlib.Analysis.Calculus.MeanValue

/-! A correction indexed by an integer count of critical factors.
Each plane is additive under the product rule. Taking the minimum
and then the supremum preserves the required one-sided inequality. -/
noncomputable section
namespace ParityNoise.Five
open Real

def A (t : ℝ) := 1/40 + 2 - 6*ell t
def plane (t c : ℝ) (k : ℕ) (x : ℝ) :=
  (1-c)*ent x + c*k*ell t*x
def tile (t : ℝ) (k : ℕ) (x : ℝ) :=
  min (plane t (A t) k x) (plane t (-1/40) k x)
def H (t x : ℝ) := ⨆ k : ℕ, tile t k x

variable {x y t : ℝ}

lemma ent_product (a : 0 ≤ x) (b : 0 ≤ y) : ent (x*y) = y*ent x + x*ent y := by
  rcases a.eq_or_lt with rfl|a
  · simp [ent]
  rcases b.eq_or_lt with rfl|b
  · simp [ent]
  unfold ent
  rw [log_mul a.ne' b.ne']
  ring

lemma plane_product (a : 0 ≤ x) (b : 0 ≤ y) (t c : ℝ) (i j : ℕ) :
    plane t c (i+j) (x*y) = y*plane t c i x + x*plane t c j y := by
  unfold plane
  rw [ent_product a b,Nat.cast_add]
  ring

lemma tile_product (a : 0 ≤ x) (b : 0 ≤ y) (t : ℝ) (i j : ℕ) :
    y*tile t i x + x*tile t j y ≤ tile t (i+j) (x*y) := by
  unfold tile
  rw [plane_product a b,plane_product a b]
  exact le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) b)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) a))
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) b)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) a))

lemma ent_nonneg (l : 0 ≤ x) (u : x ≤ 1) : 0 ≤ ent x :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr l) (log_nonpos l u)

namespace Critical
variable (h : Critical t)
include h

lemma coeff : 73/1000 ≤ A t ∧ A t ≤ 76/1000 := by
  unfold A
  constructor <;> linarith [h.log_box.1,h.log_box.2]

lemma tile_le (k : ℕ) (x : ℝ) : tile t k x ≤ ent x := by
  rcases le_total (k*ell t*x) (ent x) with q|q
  · apply (min_le_left _ _).trans
    unfold plane
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ A t by linarith [h.coeff.1])]
  · apply (min_le_right _ _).trans
    unfold plane
    linarith only [q]

lemma above (k : ℕ) (x : ℝ) : tile t k x ≤ H t x :=
  le_ciSup (f:=fun i => tile t i x) ⟨ent x,by
    rintro _ ⟨i,rfl⟩
    exact h.tile_le i x⟩ k

lemma ceiling (x : ℝ) : H t x ≤ ent x := ciSup_le (fun i => h.tile_le i x)

lemma floor (l : 0 ≤ x) (u : x ≤ 1) : 9/10*ent x ≤ H t x := by
  apply le_trans _ (h.above 0 x)
  unfold tile plane
  rw [Nat.cast_zero]
  apply le_min
  · linarith only [mul_le_mul_of_nonneg_right h.coeff.2 (ent_nonneg l u),ent_nonneg l u]
  · linarith only [ent_nonneg l u]

lemma nonneg (l : 0 ≤ x) (u : x ≤ 1) : 0 ≤ H t x :=
  (mul_nonneg (by norm_num) (ent_nonneg l u)).trans (h.floor l u)

lemma zero : H t 0 = 0 := le_antisymm
  (by simpa [ent] using h.ceiling 0) (h.nonneg le_rfl zero_le_one)

lemma one : H t 1 = 0 := le_antisymm
  (by simpa [ent] using h.ceiling 1) (h.nonneg zero_le_one le_rfl)

end Critical
end ParityNoise.Five

end

noncomputable section
namespace ParityNoise.Five
open Real
variable {x y t : ℝ}

lemma ent_above (x : ℝ) (a : 0 < x) : x*(1-x) ≤ ent x := by
  unfold ent
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos a) a.le]

lemma tangent_at (a : 0 ≤ x) (b : 0 < y) : ent x ≤ y+(-log y-1)*x := by
  rcases a.eq_or_lt with rfl|a
  · simpa [ent] using b.le
  have q := one_sub_inv_le_log_of_pos (div_pos a b)
  rw [log_div a.ne' b.ne',inv_div] at q
  have u := mul_le_mul_of_nonneg_right q a.le
  rw [sub_mul,div_mul_cancel₀ _ a.ne'] at u
  unfold ent
  linarith only [u]

lemma ent_mixture {p : ℝ} (l : 0 ≤ x) (u : 0 ≤ y) (i : 0 ≤ p) (j : p ≤ 1)
    (z : 0 < p*x+(1-p)*y) :
    p*ent x + (1-p)*ent y ≤ ent (p*x+(1-p)*y) := by
  have a := mul_le_mul_of_nonneg_left (tangent_at l z) i
  have b := mul_le_mul_of_nonneg_left (tangent_at u z) (sub_nonneg.mpr j)
  unfold ent at *
  linarith only [a,b]

namespace Critical
variable (h : Critical t)

private lemma lift {a b : ℝ} (p : 0 ≤ a) (e : ∀ i, a*tile t i x ≤ b) :
    a*H t x ≤ b := by
  rcases p.eq_or_lt with rfl|p
  · simpa using e 0
  apply (le_div_iff₀' p).mp
  exact ciSup_le fun i => (le_div_iff₀' p).mpr (e i)

include h

lemma product (a : 0 ≤ x) (b : 0 ≤ y) :
    y*H t x+x*H t y ≤ H t (x*y) := by
  apply le_sub_iff_add_le.mp
  apply lift b
  intro i
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  apply le_sub_iff_add_le.mp
  apply lift a
  intro j
  rw [le_sub_iff_add_le,add_comm]
  exact (tile_product a b t i j).trans (h.above (i+j) _)

lemma near (a : 0 < x) (b : x ≤ 1) : ent x - 82/10000*x ≤ H t x := by
  have p : 0 < ell t := by linarith [h.log_box.1]
  have e := ent_nonneg a.le b
  obtain ⟨k,g⟩ := exists_nat_gt (ent x/(ell t*x))
  rw [div_lt_iff₀ (mul_pos p a),←mul_assoc] at g
  have s : ∃ i : ℕ, ent x ≤ i*ell t*x ∧ i*ell t*x ≤ ent x+ell t*x := by
    clear b
    induction k with
    | zero => simp at g; linarith
    | succ k ih =>
      by_cases l : ent x < k*ell t*x
      · exact ih l
      refine ⟨k+1,g.le,?_⟩
      rw [Nat.cast_succ]
      linarith
  obtain ⟨i,d,u⟩ := s
  apply le_trans _ (h.above i x)
  unfold tile plane
  apply le_min
  · linarith only [mul_le_mul_of_nonneg_left d (show 0 ≤ A t by linarith [h.coeff.1]),a]
  · linarith only [u,mul_le_mul_of_nonneg_right h.log_box.2 a.le,a]

lemma H_unit (x : ℝ) (a : 0 ≤ x) : H t x ≤ 1 := by
  apply (h.ceiling _).trans
  apply (tangent_at a zero_lt_one).trans
  rw [log_one]
  linarith

lemma interior (a : 1/8 ≤ x) (b : x ≤ 7/8) : 1/12 ≤ H t x := by
  have p : 0 < x := by linarith
  apply le_trans _ (h.floor p.le (by linarith))
  nlinarith only [ent_above _ p,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

end Critical
end ParityNoise.Five

end

/-! Paths compare two fixed input assignments. The speed constraint
uses a value at a point. It does not differentiate the weight. -/
noncomputable section
namespace ParityNoise.Five
open Set
variable {x y u v t M e : ℝ}

abbrev Inside (x : ℝ) := x ∈ Icc (0:ℝ) 1

structure Curve (x y : ℝ) where
  f : ℝ → ℝ
  d : ℝ → ℝ
  start : f 0 = x
  stop : f 1 = y
  diff : ∀ z, Inside z → HasDerivAt f (d z) z
  ok : ∀ z, Inside z → Inside (f z)

def Speed (p : Curve x y) (t M e : ℝ) :=
  ∀ z, Inside z → |p.d z| ≤ M * H t (p.f z) + e

def Arc (t M x y : ℝ) := ∃ p : Curve x y, Speed p t M 0
def CompactPair (t M e x y : ℝ) := Arc t M x y ∨ (x ≤ e ∧ y ≤ e)

lemma shrink_mix (a : Inside x) (b : Inside y) (i : Inside u) :
    Inside ((1-u)*x+u*y) := by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr i.2) a.1) (mul_nonneg i.1 b.1)
  · linarith only [mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr i.2),
      mul_le_mul_of_nonneg_left b.2 i.1]

namespace Curve

def line (a : Inside x) (b : Inside y) : Curve x y where
  f z := (1-z)*x+z*y
  d _ := y-x
  start := by ring
  stop := by ring
  diff z _ := by
    convert (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id' z)).mul_const x).add
      ((hasDerivAt_id' z).mul_const y) using 1
    ring
  ok _ hz := shrink_mix a b hz

def rev (p : Curve x y) : Curve y x where
  f z := p.f (1-z)
  d z := p.d (1-z)*(-1)
  start := by rw [sub_zero,p.stop]
  stop := by rw [sub_self,p.start]
  diff z hz := by
    have i : Inside (1-z) := ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩
    exact (p.diff _ i).comp z ((hasDerivAt_id' z).const_sub 1)
  ok z hz := p.ok (1-z) ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩

def thenPath (p : Curve x y) (q : Curve 0 1) : Curve x y where
  f z := p.f (q.f z)
  d z := p.d (q.f z)*q.d z
  start := by rw [q.start,p.start]
  stop := by rw [q.stop,p.stop]
  diff z hz := (p.diff _ (q.ok z hz)).comp z (q.diff z hz)
  ok z hz := p.ok _ (q.ok z hz)

def prod (p : Curve x y) (q : Curve u v) : Curve (x*u) (y*v) where
  f z := p.f z*q.f z
  d z := p.d z*q.f z + p.f z*q.d z
  start := by rw [p.start,q.start]
  stop := by rw [p.stop,q.stop]
  diff z hz := (p.diff _ hz).mul (q.diff _ hz)
  ok z hz := ⟨mul_nonneg (p.ok _ hz).1 (q.ok _ hz).1,
    mul_le_one₀ (p.ok _ hz).2 (q.ok _ hz).1 (q.ok _ hz).2⟩

lemma travel (p : Curve x y) {C z : ℝ} (a : ∀ u, Inside u → |p.d u| ≤ C) (b : Inside z) :
    |p.f z-x| ≤ C*z := by
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f:=p.f) (f':=p.d) (a:=0) (b:=1) (C:=C)
    (fun t g => (p.diff t g).continuousAt.continuousWithinAt)
    (fun t g => (p.diff t ⟨g.1,g.2.le⟩).hasDerivWithinAt)
    (fun t g => by rw [Real.norm_eq_abs]; exact a t ⟨g.1,g.2.le⟩) z b
  simpa only [p.start,Real.norm_eq_abs,sub_zero] using h

end Curve

lemma Arc.reverse (a : Arc t M x y) : Arc t M y x := by
  obtain ⟨p,b⟩ := a
  refine ⟨p.rev,?_⟩
  intro z i
  simpa only [Curve.rev,mul_neg_one,abs_neg] using
    b (1-z) ⟨sub_nonneg.mpr i.2,sub_le_self _ i.1⟩

lemma Arc.distance (h : Critical t) (l : 0 ≤ M) (a : Arc t M x y) : |y-x| ≤ M := by
  obtain ⟨p,b⟩ := a
  have j : ∀ z, Inside z → |p.d z| ≤ M := fun z i =>
    (b z i).trans (by rw [add_zero]; exact mul_le_of_le_one_right l (h.H_unit _ (p.ok _ i).1))
  simpa only [p.stop,mul_one] using p.travel j (show Inside 1 from ⟨zero_le_one,le_rfl⟩)

end ParityNoise.Five

end
