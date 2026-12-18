import ParityNoise.Fifth.Paths
import ParityNoise.Fifth.Gap

/-! A noisy inverter contracts the corrected tangent strictly except
at the distinguished input. The square deficit is uniform. -/
noncomputable section
namespace ParityNoise.Five
open Real
variable {t z x c d : ℝ}
namespace Critical
variable (h : Critical t)
include h

lemma identity (p : 0 < z) (q : 0 < reflect z) (c d : ℝ) (k : ℕ) :
    plane t d 1 (point t*reflect z) - t*plane t c k (point t^5*z) =
      point t/5 * surplus t c d k z := by
  have e : plane t c k (point t^5*z) =
      point t^5*((1-c)*(5*ell t*z-z*log z)+c*k*ell t*z) := by
    unfold plane
    rw [entropy_pow h.point_pos p 5]
    unfold ell
    norm_num
    ring
  rw [e,← mul_assoc,h.mass]
  unfold plane surplus phi ent ell
  rw [Nat.cast_one,log_mul h.point_pos.ne' q.ne']
  generalize log (reflect z) = f
  unfold reflect
  ring

lemma from_surplus (p : 0 < z) (q : 0 < reflect z) (k : ℕ)
    (a : tile t k (point t^5*z) ≤ plane t c k (point t^5*z))
    (b : tile t 1 (point t*reflect z) = plane t d 1 (point t*reflect z))
    (e : (z-1)^2/1000 ≤ surplus t c d k z) :
    t * tile t k (point t^5*z) ≤ tile t 1 (point t*reflect z) -
      (point t*reflect z-point t)^2/10000 := by
  have r := h.point_pos
  have l : point t^2 ≤ point t := by nlinarith [h.point_bounds.2]
  have f := mul_le_mul_of_nonneg_right l (sq_nonneg (z-1))
  have i := mul_le_mul_of_nonneg_left e (show 0 ≤ point t/5 by positivity)
  have j := h.identity p q c d k
  rw [b,show point t*reflect z-point t = -point t*(z-1)/5 by unfold reflect; ring]
  linarith only [j,i,f,mul_le_mul_of_nonneg_left a h.pos.le,
    mul_nonneg r.le (sq_nonneg (z-1))]

lemma tile_inverse (p : 0 < z) (q : z ≤ 255/100) (k : ℕ) :
    t * tile t k (point t^5*z) ≤ tile t 1 (point t*reflect z) -
      (point t*reflect z-point t)^2/10000 := by
  have b : 0 < reflect z := by unfold reflect; linarith
  have a := h.point_pos
  rcases le_total z 1 with r|r
  · have y : point t ≤ point t*reflect z := le_mul_of_one_le_right a.le
      (by unfold reflect; linarith)
    by_cases w : k ≤ 5
    · exact h.from_surplus p b k (min_le_left _ _) (h.low_face y)
        (h.left_near p r (by exact_mod_cast w))
    · have m : 6 ≤ k := by omega
      exact h.from_surplus p b k (min_le_right _ _) (h.low_face y)
        (h.left_next p r (by exact_mod_cast m))
  · have y := h.high_face (mul_pos a b)
      (mul_le_of_le_one_right a.le (show reflect z ≤ 1 by unfold reflect; linarith))
    rcases le_total z (3/2) with s|s
    · by_cases w : 5 ≤ k
      · exact h.from_surplus p b k (min_le_right _ _) y (h.right_near r s (by exact_mod_cast w))
      · have m : k ≤ 4 := by omega
        exact h.from_surplus p b k (min_le_left _ _) y (h.right_prev r s (by exact_mod_cast m))
    · have j : tile t k (point t^5*z) ≤ plane t 0 k (point t^5*z) := by
        simpa only [plane,sub_zero,one_mul,zero_mul,add_zero] using h.tile_le k (point t^5*z)
      apply h.from_surplus p b k j y
      simpa only [surplus,zero_mul] using h.right_far s q

lemma invert_small (p : 0 < x) (q : x ≤ 1/2) :
    t*H t x + (invp t x-point t)^2/10000 ≤ tile t 1 (invp t x) := by
  let v := x/point t^5
  have a : 0 < point t^5 := pow_pos h.point_pos _
  have b : 0 < v := div_pos p a
  have f := pow_le_pow_left₀ (by norm_num) h.point_bounds.1 5
  have e : v ≤ 255/100 := (div_le_iff₀ a).mpr (by linarith only [f,q])
  apply le_sub_iff_add_le.mp
  apply (le_div_iff₀' h.pos).mp
  apply ciSup_le
  intro k
  apply (le_div_iff₀' h.pos).mpr
  have j : point t^5*v = x := mul_div_cancel₀ _ a.ne'
  conv_lhs => rw [← j]
  conv_rhs => rw [← j,inverse_at h]
  exact h.tile_inverse b e k

end Critical
end ParityNoise.Five

end

/-! An opposite pair is a mixture between a critical noisy inverter
and the middle of the probability interval. -/
noncomputable section
namespace ParityNoise.Five
variable {t x y : ℝ}

namespace Critical
variable (h : Critical t)
include h

lemma tiny_inverse (p : 0 ≤ x) (q : x ≤ 1/20) :
    t*H t x + 8/1000 ≤ tile t 1 (invp t x) := by
  have a : invp t x = (1-2*x)*((1+t)/2)+(1-(1-2*x))*(1/2) := by
    unfold invp
    ring
  have b : 0 ≤ 1-2*x := by linarith
  have c : 1-2*x ≤ 1 := by linarith
  have z : 0 ≤ (1+t)/2 := by linarith [h.pos]
  rw [a]
  apply le_trans _ (h.tile_mix z (by norm_num) b c
    (by linarith [mul_nonneg b z,mul_nonneg b h.pos.le]) 1)
  have i := (mul_le_mul_of_nonneg_left
    ((h.ceiling x).trans (tiny_line p q)) h.pos.le).trans
    (mul_le_mul_of_nonneg_right h.unit (by norm_num))
  linarith only [i,mul_le_mul_of_nonneg_left h.edge_face b,
    mul_le_mul_of_nonneg_left h.middle_face (sub_nonneg.mpr c),p]

lemma opposite (p : 0 ≤ x) (q : x ≤ 1/2) (a : 1/2 ≤ y) (b : y ≤ 1) :
    Contracts t x y := by
  have l : 0 ≤ (1-y) := sub_nonneg.mpr b
  have u : (1-y) ≤ 1/2 := by linarith
  have i : 0 ≤ (1-2*(1-y)) := by linarith
  have j : (1-2*(1-y)) ≤ 1 := by linarith
  have k : 0 ≤ 1-2*x := by linarith
  have d : 0 ≤ invp t x := by
    unfold invp
    linarith only [mul_le_mul_of_nonneg_left q h.pos.le]
  have e : gate t x y = (1-2*(1-y))*invp t x + (1-(1-2*(1-y)))*(1/2) := by
    unfold gate invp
    ring
  have f : |1-2*y| = (1-2*(1-y)) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  obtain ⟨m,n⟩ := gate_limits h.pos.le h.unit p (by linarith : x ≤ 1)
    (by linarith : 0 ≤ y) b
  have z := (h.tile_mix d (show (0:ℝ) ≤ 1/2 by norm_num) i j
    (by rw [← e]; linarith) 1).trans (h.above 1 _)
  rw [← e] at z
  have w := mul_le_mul_of_nonneg_left h.middle_face (sub_nonneg.mpr j)
  have u₀ := h.nonneg (show 0 ≤ y by linarith) b
  have p₀ : 0 ≤ (1-y)-(1-y)^2/2 := by nlinarith [sq_nonneg (1-y)]
  have r₀ : t*H t y ≤ 734/1000*((1-y)-(1-y)^2/2) :=
    (mul_le_mul_of_nonneg_left (h.curve a b) h.pos.le).trans
      (mul_le_mul_of_nonneg_right h.unit p₀)
  unfold Contracts Rate
  rw [f,abs_of_nonneg k]
  rcases le_total x (1/20) with g|g
  · have c := mul_le_mul_of_nonneg_left (h.tiny_inverse p g) i
    have d₀ : (gate t x y-point t)^2 ≤ 1 :=
      (sq_of_abs (show |gate t x y-point t| ≤ 1 by
        rw [abs_le]; constructor <;> linarith [h.point_bounds.1,h.point_bounds.2])).trans (by norm_num)
    have a₀ := mul_nonneg (mul_nonneg h.pos.le p) u₀
    linarith only [z,w,c,r₀,d₀,a₀,sq_nonneg (734*(1-y)-86)]
  · have c := mul_le_mul_of_nonneg_left (h.invert_small (by linarith) q) i
    have y₀ : t*(1-2*x)*H t y ≤ 9/10*(734/1000*(1-y)) := by
      rw [mul_right_comm]
      rw [mul_comm (9/10:ℝ)]
      have j₀ : t*H t y ≤ 734/1000*(1-y) := r₀.trans (by nlinarith [sq_nonneg (1-y)])
      exact mul_le_mul j₀ (by linarith) k (by positivity)
    have w₀ : (gate t x y-point t)^2 ≤ (1-2*(1-y))*(invp t x-point t)^2+(1-(1-2*(1-y)))*(1/2-point t)^2 := by
      rw [e]
      linarith only [mul_nonneg (mul_nonneg i (sub_nonneg.mpr j)) (sq_nonneg (invp t x-1/2))]
    have w₁ : (1/2-point t)^2 ≤ 1 :=
      (sq_of_abs (show |1/2-point t| ≤ 1 by
        rw [abs_le]; constructor <;> linarith [h.point_bounds.1,h.point_bounds.2])).trans (by norm_num)
    have w₂ := mul_le_mul_of_nonneg_left w₁ (sub_nonneg.mpr j)
    have w₃ := mul_nonneg i (sq_nonneg (invp t x-point t))
    linarith only [w₀,w₂,w₃,z,w,c,y₀,l]

theorem xor_tangent (p : 0 ≤ x) (q : x ≤ 1) (a : 0 ≤ y) (b : y ≤ 1) :
    Contracts t x y := by
  rcases le_total x (1/2) with i|i <;> rcases le_total y (1/2) with j|j
  · exact h.low_low p i a j
  · exact h.opposite p i j b
  · unfold Contracts
    rw [show gate t x y = gate t y x by unfold gate; ring,
        show Rate t x y = Rate t y x by unfold Rate; rw [add_comm]]
    exact h.opposite a j i q
  · exact h.high_high i q j b

end Critical
end ParityNoise.Five

end

/-! A quadratic speed deficit at a noisy parity output. -/
noncomputable section
namespace ParityNoise.Five
variable {x y u v t M e z : ℝ}

structure Reduced (p : Curve x y) (t M e : ℝ) : Prop where
  core : ∀ z, Inside z → Core (p.f z)
  speed : ∀ z, Inside z → |p.d z| ≤
    M * (H t (p.f z) - (p.f z-point t)^2/1000000) + 2*e

lemma Reduced.rev {p : Curve x y} (a : Reduced p t M e) :
    Reduced p.rev t M e := by
  constructor
  · exact fun z i => a.core _ ⟨sub_nonneg.mpr i.2,sub_le_self _ i.1⟩
  · intro z i
    simpa only [Curve.rev,mul_neg_one,abs_neg] using
      a.speed (1-z) ⟨sub_nonneg.mpr i.2,sub_le_self _ i.1⟩

lemma Reduced.start {p : Curve x y} (a : Reduced p t M e) : Core x := by
  simpa only [p.start] using a.core 0 ⟨le_rfl,zero_le_one⟩

lemma slope_limit (a : Inside x) : |1-2*x| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [a.1,a.2]

namespace Critical
variable (h : Critical t)

def xorCurve (h : Critical t) (p : Curve x y) (q : Curve u v) :
    Curve (gate t x u) (gate t y v) where
  f z := gate t (p.f z) (q.f z)
  d z := t*((1-2*q.f z)*p.d z+(1-2*p.f z)*q.d z)
  start := by rw [p.start,q.start]
  stop := by rw [p.stop,q.stop]
  ok z i := (show Core _ from gate_limits h.lo h.unit
    (p.ok z i).1 (p.ok z i).2 (q.ok z i).1 (q.ok z i).2).inside
  diff z i := by
    have a := p.diff _ i
    have b := q.diff _ i
    have c := (((a.add b).sub ((a.const_mul 2).mul b)).const_mul t).const_add ((1-t)/2)
    convert c using 1
    ring

include h in
lemma gate_drop {p : Curve x y} {q : Curve u v} (a : Speed p t M e) (b : Speed q t M e)
    (m : 0 ≤ M) (r : 0 ≤ e) : Reduced (h.xorCurve p q) t M e := by
  constructor
  · intro z i
    exact gate_limits h.lo h.unit (p.ok z i).1 (p.ok z i).2 (q.ok z i).1 (q.ok z i).2
  intro z i
  have j := p.ok z i
  have k := q.ok z i
  have g := h.xor_tangent j.1 j.2 k.1 k.2
  unfold Contracts Rate at g
  have f {s w D : ℝ} (l : Inside s) (a : |D| ≤ M*H t w + e) :
      |(1-2*s)*D| ≤ |1-2*s| * (M*H t w) + e := by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left a (abs_nonneg (1-2*s)),
      mul_le_mul_of_nonneg_right (slope_limit l) r]
  simp only [xorCurve]
  rw [abs_mul,abs_of_pos h.pos]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) h.lo).trans
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (f k (a _ i)) (f j (b _ i))) h.lo,
    mul_le_mul_of_nonneg_left g m,mul_le_mul_of_nonneg_right h.hi r]

end Critical
end ParityNoise.Five

end
