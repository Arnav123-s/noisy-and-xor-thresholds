import ParityNoise.Bounds.Contact

/-! Measure a finite change at its midpoint. A convex correction will
pay for changing the derivative weights from the midpoint to the base. -/
noncomputable section
namespace ParityNoise

def travel (p q : ℝ) := |(p-q)/2| / W ((p+q)/2)
def curvature : ℝ := 1000000000000000000000000000000000000
def tiny : ℝ := 1/1000000000000000000000000000000000000000000000
def liftCost (a : ℝ) := a + curvature * a^2
def fare (p q : ℝ) := liftCost (travel p q)

structure Motion (x d A : ℝ) : Prop where
  base : |x+d| ≤ R
  last : |x-d| ≤ R
  width : |d| = A * W x

variable {x y z p q d e A B h u v : ℝ}

lemma tiny_pos : 0 < tiny := by norm_num [tiny]
lemma tiny_small : tiny ≤ 1/100000000000 := by norm_num [tiny]
lemma curvature_pos : 0 < curvature := by norm_num [curvature]

lemma Motion.core (m : Motion x d A) : |x| ≤ R := by
  rw [abs_le]
  have a := abs_le.mp m.base
  have b := abs_le.mp m.last
  constructor <;> linarith

lemma Motion.wall (m : Motion x d A) : |x| ≤ 1 := m.core.trans R_lt.le
lemma Motion.wp (m : Motion x d A) : 0 < W x := by linarith [W_lower m.core]
lemma Motion.nn (m : Motion x d A) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left (m.width ▸ abs_nonneg d : 0 ≤ A * W x) m.wp
lemma Motion.size (m : Motion x d A) : |d| ≤ A :=
  m.width.le.trans (mul_le_of_le_one_right m.nn (W_ceiling _))

lemma Motion.clip (m : Motion x d A) (e : A ≤ h) : Band h x d :=
  ⟨m.core,m.width.le.trans (mul_le_mul_of_nonneg_right e m.wp.le)⟩

lemma motion_of (hp : |p| ≤ R) (hq : |q| ≤ R) :
    Motion ((p+q)/2) ((p-q)/2) (travel p q) := by
  have h := half_bound hp hq
  refine ⟨by convert hp using 2; ring,by convert hq using 2; ring,?_⟩
  exact (div_mul_cancel₀ _ (show W ((p+q)/2) ≠ 0 by linarith [W_lower h])).symm

lemma travel_eq {u v : ℝ} (a : (u+v)/2 = x) (b : (u-v)/2 = d) :
    travel u v = |d|/W x := by rw [travel,a,b]

lemma travel_small (hp : |p| ≤ R) (hq : |q| ≤ R) (h : |p-q| ≤ tiny/2) :
    travel p q ≤ tiny := by
  have m := motion_of hp hq
  rw [travel,div_le_iff₀ m.wp,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith only [h,mul_le_mul_of_nonneg_left (W_lower m.core) tiny_pos.le]

lemma travel_shrink (hp : |p| ≤ R) (hq : |q| ≤ R) (a : |z| ≤ 1) :
    travel (z*p) (z*q) ≤ |z| *travel p q := by
  have m := motion_of hp hq
  rw [travel,← mul_add,← mul_sub,mul_div_assoc,mul_div_assoc z (p+q),abs_mul,
    travel,← mul_div_assoc |z| |(p-q)/2| (W ((p+q)/2))]
  exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) m.wp (W_shrink a)

lemma travel_max (hp : |p| ≤ R) (hq : |q| ≤ R) : travel p q ≤ 4 := by
  have a := motion_of hp hq
  have b := (abs_sub p q).trans (add_le_add (hp.trans R_lt.le) (hq.trans R_lt.le))
  rw [travel,div_le_iff₀ a.wp,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith [W_lower a.core]

lemma lift_up (_a : 0 ≤ A) : A ≤ liftCost A := by
  unfold liftCost
  linarith [mul_nonneg curvature_pos.le (sq_nonneg A)]

lemma lift_mono (a : 0 ≤ A) (b : A ≤ B) : liftCost A ≤ liftCost B :=
  add_le_add b (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b 2) curvature_pos.le)

lemma lift_mix (_a : 0 ≤ A) (_b : 0 ≤ B) (p0 : 0 ≤ p) (q0 : 0 ≤ q) (s : p+q ≤ 1) :
    liftCost (p*A+q*B) ≤ p*liftCost A+q*liftCost B := by
  have z := add_nonneg (mul_nonneg p0 (sq_nonneg A)) (mul_nonneg q0 (sq_nonneg B))
  have e : (p*A+q*B)^2 ≤ p*A^2+q*B^2 := by
    nlinarith only [mul_le_of_le_one_left z s,mul_nonneg (mul_nonneg p0 q0) (sq_nonneg (A-B))]
  unfold liftCost
  linarith only [mul_le_mul_of_nonneg_left e curvature_pos.le]

lemma fare_bounds (hp : |p| ≤ R) (hq : |q| ≤ R) :
    |p-q| ≤ 2*fare p q ∧ fare p q ≤ liftCost 4 := by
  have m := motion_of hp hq
  have f := m.size
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)] at f
  exact ⟨by unfold fare; linarith [lift_up m.nn],lift_mono m.nn (travel_max hp hq)⟩

end ParityNoise

end

/-! A fixed curvature uniformly absorbs a quadratic bill change.
The elementary variance identity makes the two-child split quantitative. -/
noncomputable section
namespace ParityNoise
variable {p q A B z : ℝ}

lemma bill_adjust (a : 0 ≤ A) (b : 0 ≤ B) (p0 : 1/100 ≤ p)
    (q0 : 1/100 ≤ q) (s : p+q=1) (z0 : 0 ≤ z) (w : z ≤ tiny)
    (e : z ≤ p*A + q*B + 1000000000000000000*(A-B)^2) :
    liftCost z ≤ p*liftCost A + q*liftCost B := by
  have j : 1/10000 ≤ p*q := by
    linarith only [mul_le_mul p0 q0 (by norm_num) (by linarith)]
  have g : p*liftCost A + q*liftCost B =
      liftCost (p*A+q*B)+curvature*(p*q*(A-B)^2) := by
    unfold liftCost
    linear_combination -curvature*(p*A^2+q*B^2)*s
  have k := mul_le_mul_of_nonneg_right j (sq_nonneg (A-B))
  have n : 0 ≤ p*A+q*B :=
    add_nonneg (mul_nonneg (by linarith) a) (mul_nonneg (by linarith) b)
  rw [g]
  by_cases h : z ≤ p*A+q*B
  · apply (lift_mono z0 h).trans
    exact le_add_of_nonneg_right (mul_nonneg curvature_pos.le
      (mul_nonneg (by linarith) (sq_nonneg _)))
  have r : curvature*(z+(p*A+q*B)) ≤ 1 := by
    have t : z+(p*A+q*B) ≤ 2*tiny := by linarith
    exact (mul_le_mul_of_nonneg_left t curvature_pos.le).trans (by norm_num [curvature,tiny])
  have v := mul_le_mul_of_nonneg_right r (sub_nonneg.mpr (not_le.mp h).le)
  unfold liftCost
  unfold curvature at v ⊢
  linarith only [v,k,e,sq_nonneg (A-B)]

lemma lift_scale (a : 0 ≤ A) (p0 : 0 ≤ p) (s : p ≤ 1) :
    liftCost (p*A) ≤ p*liftCost A := by
  have t := lift_mix a (le_refl (0:ℝ)) p0 (le_refl (0:ℝ)) (by simpa using s)
  simpa only [zero_mul,add_zero] using t

lemma fare_shrink (a : |A| ≤ R) (b : |B| ≤ R) (q0 : |q| ≤ 1) :
    fare (q*A) (q*B) ≤ |q| * fare A B := by
  have s := (motion_of (abs_prod₁ q0 a) (abs_prod₁ q0 b)).nn
  apply (lift_mono s (travel_shrink a b q0)).trans
  exact lift_scale (motion_of a b).nn (abs_nonneg _) q0

lemma fare_le (a : |A| ≤ R) (b : |B| ≤ R) (q0 : |q| ≤ 1) :
    fare (q*A) (q*B) ≤ fare A B :=
  (fare_shrink a b q0).trans (mul_le_of_le_one_left
    ((motion_of a b).nn.trans (lift_up (motion_of a b).nn)) q0)

end ParityNoise

end

/-! For XOR on two interior means there is uniform room to spare.
Reserve a small positive share for each branch, even at mean zero. -/
noncomputable section
namespace ParityNoise
variable {p q r s x y d e A B : ℝ}

def slicePay (x y : ℝ) := |y| * W x / W (x*y) + 1/1000

lemma prod_core (a : |x| ≤ R) (b : |y| ≤ R) : |x*y| ≤ R :=
  abs_prod₁ (a.trans R_lt.le) b

lemma slice_min (a : |x| ≤ R) (b : |y| ≤ R) : 1/1000 ≤ slicePay x y := by
  have l : 0 < W x := by linarith [W_lower a]
  have r : 0 < W (x*y) := by linarith [W_lower (prod_core a b)]
  unfold slicePay
  exact le_add_of_nonneg_left (by positivity)

lemma slice_total (a : |x| ≤ R) (b : |y| ≤ R) : slicePay x y + slicePay y x ≤ 1 := by
  rw [slicePay,slicePay,mul_comm y x]
  have z : 0 < W (x*y) := by linarith [W_lower (prod_core a b)]
  have h : (|y| * W x+|x| * W y)/W (x*y) ≤ 99/100 := by
    rw [div_le_iff₀ z]
    linarith only [parity_gap a b,W_ceiling (x*y)]
  rw [add_div] at h
  linarith only [h]

lemma slice_paid (a : Motion x d A) (b : Motion y e B) (l : A ≤ tiny) (k : B ≤ tiny) :
    |y| * W x ≤ slicePay (x+d) (y+e) * W (x*y+d*e) := by
  have i := a.clip l
  have j := b.clip k
  have u := i.parity_mid j ⟨tiny_pos.le,by linarith [tiny_small]⟩
  have v := prod_core a.base b.base
  have t := W_lip (u.trans R_lt.le) (v.trans R_lt.le)
  have r : |x*y+d*e-(x+d)*(y+e)| ≤ 2*tiny := by
    rw [show x*y+d*e-(x+d)*(y+e) = -(x*e+y*d) by ring,abs_neg]
    exact (abs_add_le _ _).trans (by linarith only [abs_prod₁ a.wall (b.size.trans k),abs_prod₁ b.wall (a.size.trans l)])
  have c := W_lip a.wall (a.base.trans R_lt.le)
  rw [show x-(x+d)= -d by ring,abs_neg] at c
  have h := abs_add_le (y+e) (-e)
  rw [add_neg_cancel_right,abs_neg] at h
  have g : |y| * W x ≤ |y+e| * W (x+d)+4*tiny := by
    have m : |y|-|y+e| ≤ tiny := by linarith [b.size]
    have w : W x-W (x+d) ≤ 3*tiny := by linarith [abs_le.mp c,a.size]
    linarith only [mul_le_mul_of_nonneg_right m a.wp.le,
      mul_le_mul_of_nonneg_left w (abs_nonneg (y+e)),
      mul_le_mul_of_nonneg_left (W_ceiling x) tiny_pos.le,
      mul_le_mul_of_nonneg_left (b.base.trans R_lt.le) tiny_pos.le]
  have lo : 0 ≤ slicePay (x+d) (y+e) := by linarith [slice_min a.base b.base]
  have hi : slicePay (x+d) (y+e) ≤ 1 := by
    linarith [slice_total a.base b.base,slice_min b.base a.base]
  have w : W ((x+d)*(y+e))-W (x*y+d*e) ≤ 6*tiny := by linarith [abs_le.mp t]
  have e0 : slicePay (x+d) (y+e) * W ((x+d)*(y+e)) =
      |y+e| * W (x+d) + 1/1000*W ((x+d)*(y+e)) := by
    rw [slicePay,add_mul,div_mul_cancel₀ _ (by linarith [W_lower v])]
  linarith only [mul_le_mul_of_nonneg_left w lo,mul_le_mul_of_nonneg_right hi tiny_pos.le,
    e0,g,tiny_small,W_lower v]

lemma xor_trip (a : Motion x d A) (b : Motion y e B) (l : A ≤ tiny) (k : B ≤ tiny) :
    travel ((x+d)*(y+e)) ((x-d)*(y-e)) ≤
      slicePay (x+d) (y+e)*A+slicePay (y+e) (x+d)*B := by
  have i := a.clip l
  have j := b.clip k
  have u := i.parity_mid j ⟨tiny_pos.le,by linarith [tiny_small]⟩
  rw [travel_eq (x:=x*y+d*e) (d:=y*d+x*e) (by ring) (by ring),
    div_le_iff₀ (by linarith [W_lower u])]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,a.width,b.width]
  have w := slice_paid b a k l
  rw [mul_comm y x,mul_comm e d] at w
  linarith only [mul_le_mul_of_nonneg_right (slice_paid a b l k) a.nn,
    mul_le_mul_of_nonneg_right w b.nn]

lemma xor_bill (a : |p| ≤ R) (b : |q| ≤ R) (c : |r| ≤ R) (f : |s| ≤ R)
    (l : travel p q ≤ tiny) (k : travel r s ≤ tiny) {j : ℝ} (u : |j| ≤ 1) :
    fare (j*(p*r)) (j*(q*s)) ≤ slicePay p r*fare p q + slicePay r p*fare r s := by
  have m := motion_of a b
  have n := motion_of c f
  have t := xor_trip m n l k
  have e (x y : ℝ) : (x+y)/2+(x-y)/2 = x := by ring
  have h (x y : ℝ) : (x+y)/2-(x-y)/2 = y := by ring
  rw [e,e,h,h] at t
  have w := prod_core a c
  have v := prod_core b f
  apply (fare_le w v u).trans
  apply (lift_mono (motion_of w v).nn t).trans
  exact lift_mix m.nn n.nn (by linarith [slice_min a c])
    (by linarith [slice_min c a]) (slice_total a c)

end ParityNoise

end

/-! The calibrated split on an AND gate. Its deviation from one half is
the difference of the inputs times a bounded Lipschitz function. -/
noncomputable section
namespace ParityNoise

def arm (x y : ℝ) := (1-y)*W x
def arms (x y : ℝ) := arm x y + arm y x
def share (x y : ℝ) := arm x y / arms x y
def cal (x y : ℝ) := alpha + (x^2+y^2)/5
def skew (x y : ℝ) := W y - (1-y)*((x+y)*cal x y)

variable {x y u v h : ℝ}

lemma arm_bounds (a : |x| ≤ R) (b : |y| ≤ R) : 1/25 ≤ arm x y ∧ arm x y ≤ 2 := by
  unfold arm
  have l : 17/100 ≤ 1-y := by linarith [(abs_le.mp b).2,R_hi]
  have r : 1-y ≤ 2 := by linarith [(abs_le.mp b).1,R_hi]
  constructor
  · linarith only [mul_le_mul l (W_lower a) (by norm_num) (by linarith)]
  · exact (mul_le_of_le_one_right (by linarith : 0 ≤ 1-y) (W_ceiling x)).trans r

lemma arms_floor (a : |x| ≤ R) (b : |y| ≤ R) : 1/20 ≤ arms x y := by
  unfold arms
  linarith [(arm_bounds a b).1,(arm_bounds b a).1]

lemma arms_pos (a : |x| ≤ R) (b : |y| ≤ R) : 0 < arms x y := by
  linarith [arms_floor a b]

lemma share_low (a : |x| ≤ R) (b : |y| ≤ R) : 1/100 ≤ share x y := by
  rw [share,le_div_iff₀ (arms_pos a b),arms]
  linarith [(arm_bounds a b).1,(arm_bounds a b).2,(arm_bounds b a).2]

lemma share_sum (a : |x| ≤ R) (b : |y| ≤ R) : share x y + share y x = 1 := by
  rw [share,share,show arms y x = arms x y by unfold arms; ring,← add_div]
  exact div_self (arms_pos a b).ne'

lemma share_cancel (a : |x| ≤ R) (b : |y| ≤ R) :
    arms x y * share x y = arm x y := mul_div_cancel₀ _ (arms_pos a b).ne'

lemma share_formula (a : |x| ≤ R) (b : |y| ≤ R) :
    2*share x y = 1 + (x-y)*(skew x y/arms x y) := by
  have h := (arms_pos a b).ne'
  unfold share
  field_simp
  unfold arms arm skew cal W
  ring

lemma abs_two (a : |y| ≤ 1) : |1-y| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [abs_one (α:=ℝ)])

lemma cal_size (a : |x| ≤ 1) (b : |y| ≤ 1) : |cal x y| ≤ 2 := by
  unfold cal
  rw [abs_le]
  constructor <;> linarith [alpha_bounds.1,alpha_bounds.2,sq_nonneg x,sq_nonneg y,
    sq_of_abs a,sq_of_abs b]

lemma skew_size (a : |x| ≤ R) (b : |y| ≤ R) : |skew x y| ≤ 9 := by
  have i := a.trans R_lt.le
  have j := b.trans R_lt.le
  have w : |W y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [W_lower b,W_ceiling y]
  unfold skew
  have e := abs_prod (abs_two j)
    (abs_prod ((abs_add_le _ _).trans (add_le_add i j)) (cal_size i j))
  exact (abs_sub _ _).trans (by linarith)

lemma product_move {A B : ℝ} (a : |x| ≤ A) (b : |v| ≤ B)
    {e d : ℝ} (p : |x-u| ≤ e) (q : |y-v| ≤ d) :
    |x*y-u*v| ≤ A*d+B*e := by
  rw [show x*y-u*v = x*(y-v)+v*(x-u) by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_prod a q) (abs_prod b p))

lemma arm_move (a : |x| ≤ R) (b : |y| ≤ R) (i : |u| ≤ R)
    (p : |x-u| ≤ h) (q : |y-v| ≤ h) : |arm x y-arm u v| ≤ 7*h := by
  have e : |1-y-(1-v)| ≤ h := by rw [show 1-y-(1-v) = -(y-v) by ring,abs_neg]; exact q
  have w : |W u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [W_lower i,W_ceiling u]
  have f := W_lip (a.trans R_lt.le) (i.trans R_lt.le)
  exact (product_move (abs_two (b.trans R_lt.le)) w e f).trans (by linarith)

end ParityNoise

end

/-! Oppositely oriented displacements cannot add efficiently. Track the
lost amount explicitly, including the effect on the output midpoint. -/
noncomputable section
namespace ParityNoise

def lost (d e : ℝ) := |d|+|e|-|d+e|

variable {x y d e A B : ℝ}

lemma lost_nn (d e : ℝ) : 0 ≤ lost d e := sub_nonneg.mpr (abs_add_le _ _)

lemma lost_split (d e : ℝ) :
    |d-e| ≤ abs (|d| - |e|) + lost d e := by
  unfold lost
  rw [abs_le]
  have l := le_abs_self (|d|-|e|)
  have r := neg_le_abs (|d|-|e|)
  have u : |d+e| = d+e ∨ |d+e| = -(d+e) := abs_choice _
  constructor <;> rcases u with h|h <;>
    linarith only [l,r,h,le_abs_self d,neg_le_abs d,le_abs_self e,neg_le_abs e]

lemma conflict {d e : ℝ} (a : |d| ≤ 1) (b : |e| ≤ 1) (p : d*e < 0) :
    |d*e| ≤ lost d e := by
  have l := mul_le_of_le_one_left (abs_nonneg e) a
  have r := mul_le_of_le_one_right (abs_nonneg d) b
  rw [abs_mul]
  unfold lost
  apply le_sub_comm.mpr
  rw [abs_le]
  rcases mul_neg_iff.mp p with ⟨i,j⟩ | ⟨i,j⟩
  · have w := abs_of_pos i
    have z := abs_of_neg j
    constructor <;> linarith
  · have w := abs_of_neg i
    have z := abs_of_pos j
    constructor <;> linarith

lemma motion_offset (a : Motion x d A) (b : Motion y e B) :
    |d-e| ≤ |A-B| + 3*|x-y| *(A+B) + lost d e := by
  apply (lost_split _ _).trans
  refine add_le_add ?_ le_rfl
  rw [a.width,b.width]
  have m : |W x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [W_lower a.core,W_ceiling x]
  have k : |B| ≤ A+B := by rw [abs_of_nonneg b.nn]; linarith [a.nn]
  rw [show A*W x-B*W y=W x*(A-B)+B*(W x-W y) by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_prod₁ m le_rfl)
    ((abs_prod k (W_lip a.wall b.wall)).trans_eq (mul_comm _ _)))

lemma cancel_step (hx : |x| ≤ R) (hy : |y| ≤ R) (d e : ℝ) :
    |tangent x y d e| + lost d e / 25 ≤
      R/2*((1-y)*|d| + (1-x)*|e|) := by
  have a : 0 ≤ (1-y)-1/10 := by linarith [(abs_le.mp hy).2,R_hi]
  have b : 0 ≤ (1-x)-1/10 := by linarith [(abs_le.mp hx).2,R_hi]
  have r : |(1-y)*d+(1-x)*e| + lost d e/10 ≤ (1-y)*|d|+(1-x)*|e| := by
    rw [show (1-y)*d+(1-x)*e = ((1-y-1/10)*d+(1-x-1/10)*e)+1/10*(d+e) by ring]
    have t := (abs_add_le ((1-y-1/10)*d+(1-x-1/10)*e) (1/10*(d+e))).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg b,
      abs_of_pos (show (0:ℝ)<1/10 by norm_num)] at t
    unfold lost
    linarith only [t]
  rw [tangent,abs_mul,abs_of_pos (half_pos R_pos)]
  linarith only [mul_le_mul_of_nonneg_left r R_pos.le,
    mul_le_mul_of_nonneg_right R_lo (lost_nn d e),lost_nn d e]

end ParityNoise

end
