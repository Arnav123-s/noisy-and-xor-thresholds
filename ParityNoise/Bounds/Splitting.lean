import ParityNoise.Bounds.Transport

/-! A quantitative reserve at the midpoint of a nonlinear gate. It
pays both for unequal means and for cancellation of the changes. -/
noncomputable section
namespace ParityNoise
variable {x y d e A B : ℝ}

def halfway (x y d e : ℝ) := both R x y - R*d*e/2

lemma halfway_bound (a : Motion x d A) (b : Motion y e B)
    (p : A ≤ tiny) (q : B ≤ tiny) : |halfway x y d e| ≤ R :=
  (a.clip p).meet_mid (b.clip q) ⟨tiny_pos.le,by linarith [tiny_small]⟩

lemma weight_reserve (a : Motion x d A) (b : Motion y e B) (p : A ≤ tiny) (q : B ≤ tiny) :
    R/2 * arms x y + |x-y|^2/1600 ≤ W (halfway x y d e) + 3*lost d e := by
  let z := both R x y
  let w := halfway x y d e
  have hz : |z| ≤ R := by
    simpa only [abs_of_pos R_pos] using (both_bound (r:=R) a.wall b.wall)
  have ww : |w| ≤ R := halfway_bound a b p q
  have t := abs_le.mp (W_lip (ww.trans R_lt.le) (hz.trans R_lt.le))
  have s : Small tiny := ⟨tiny_pos.le,by linarith [tiny_small]⟩
  have h : |w-z| ≤ tiny^2 := meet_drift s (a.clip p) (b.clip q)
  have m : R/2 * arms x y + ((x+center)^2+(y+center)^2)/400 ≤ W z :=
    meet_gap a.wall b.wall
  have l : |x-y|^2 ≤ 2*((x+center)^2+(y+center)^2) := by
    rw [sq_abs]
    linarith only [sq_nonneg (x+y+2*center)]
  change _ ≤ W w + _
  by_cases f : 1/400 ≤ (x+center)^2+(y+center)^2
  · linarith only [m,t,h,l,f,s.square,lost_nn d e]
  have hx : |x+center| ≤ 1/20 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (y+center)]
  have hy : |y+center| ≤ 1/20 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x+center)]
  have zl : 15/100 ≤ z := (near_range hx hy).1
  by_cases u : d*e < 0
  · have j : |w-z| ≤ lost d e := by
      rw [show w-z=-(R/2)*(d*e) by unfold w z halfway; ring]
      have k : |-(R/2)| ≤ 1 := by rw [abs_neg,abs_le]; constructor <;> linarith [R_lo,R_hi]
      exact abs_prod₁ k (conflict ((a.size.trans p).trans s.unit)
        ((b.size.trans q).trans s.unit) u)
    linarith only [m,t,j,l,sq_nonneg (x+center),sq_nonneg (y+center)]
  · have j : |w| ≤ |z| := by
      have r : w ≤ z := by
        unfold w z halfway
        linarith only [mul_nonneg R_pos.le (not_lt.mp u)]
      rw [abs_of_pos (by linarith : 0 < z),abs_le]
      constructor <;> linarith [abs_le.mp h,s.square]
    linarith only [W_mono j,m,l,lost_nn d e,sq_nonneg (x+center),sq_nonneg (y+center)]

def bill (x y A B : ℝ) := share x y*A+share y x*B

lemma bill_bounds (a : Motion x d A) (b : Motion y e B) (p : A ≤ tiny) (q : B ≤ tiny) :
    (A+B)/100 ≤ bill x y A B ∧ bill x y A B ≤ tiny := by
  have l := share_low a.core b.core
  have r := share_low b.core a.core
  unfold bill
  constructor
  · linarith only [mul_le_mul_of_nonneg_right l a.nn,mul_le_mul_of_nonneg_right r b.nn]
  · linarith only [mul_le_mul_of_nonneg_left p (by linarith : 0 ≤ share x y),
      mul_le_mul_of_nonneg_left q (by linarith : 0 ≤ share y x),
      congrArg (fun z => z*tiny) (share_sum a.core b.core)]

lemma bill_cancel (a : Motion x d A) (b : Motion y e B) :
    arms x y * bill x y A B = (1-y)*|d| + (1-x)*|e| := by
  unfold bill
  have l := share_cancel a.core b.core
  have r := share_cancel b.core a.core
  rw [show arms y x = arms x y by unfold arms; ring] at r
  rw [mul_add,← mul_assoc,← mul_assoc (arms x y),l,r,a.width,b.width,arm,arm]
  ring

end ParityNoise

end

/-! A common shift of two equal inputs has zero first-order effect on
the split. Losing this symmetry would give the wrong order at contact. -/
noncomputable section
namespace ParityNoise
variable {x y d e u v A B h : ℝ}

lemma sq_move (a : |x| ≤ 1) (b : |u| ≤ 1) (p : |x-u| ≤ h) :
    |x^2-u^2| ≤ 2*h := by
  rw [show x^2-u^2 = (x+u)*(x-u) by ring]
  exact abs_prod ((abs_add_le _ _).trans (by linarith)) p

lemma skew_move (a : |x| ≤ R) (b : |y| ≤ R) (i : |u| ≤ R) (j : |v| ≤ R)
    (p : |x-u| ≤ h) (q : |y-v| ≤ h) : |skew x y-skew u v| ≤ 20*h := by
  have ax := a.trans R_lt.le
  have by' := b.trans R_lt.le
  have iu := i.trans R_lt.le
  have jv := j.trans R_lt.le
  have hp := (abs_nonneg _).trans p
  have k : |cal x y - cal u v| ≤ h := by
    rw [cal,cal,abs_le]
    have l := abs_le.mp (sq_move ax iu p)
    have r := abs_le.mp (sq_move by' jv q)
    constructor <;> linarith
  have s : |x+y-(u+v)| ≤ 2*h := by
    rw [show x+y-(u+v)=x-u+(y-v) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have f : |1-y-(1-v)| ≤ h := by rw [show 1-y-(1-v) = -(y-v) by ring,abs_neg]; exact q
  have z := product_move ((abs_add_le _ _).trans (add_le_add ax by')) (cal_size iu jv) s k
  have w := product_move (abs_two by')
    (abs_prod ((abs_add_le _ _).trans (add_le_add iu jv)) (cal_size iu jv)) f z
  unfold skew
  rw [show W y - (1-y)*((x+y)*cal x y) - (W v - (1-v)*((u+v)*cal u v)) =
    (W y - W v)-((1-y)*((x+y)*cal x y) - (1-v)*((u+v)*cal u v)) by ring]
  exact (abs_sub _ _).trans (by linarith only [W_lip by' jv,q,w,hp])

lemma ratio_size (a : |x| ≤ R) (b : |y| ≤ R) : |skew x y/arms x y| ≤ 180 := by
  rw [abs_div,abs_of_pos (arms_pos a b),div_le_iff₀ (arms_pos a b)]
  linarith [arms_floor a b,skew_size a b]

lemma ratio_move (a : |x| ≤ R) (b : |y| ≤ R) (i : |u| ≤ R) (j : |v| ≤ R)
    (p : |x-u| ≤ h) (q : |y-v| ≤ h) :
    |skew x y/arms x y - skew u v/arms u v| ≤ 60000*h := by
  have hp := (abs_nonneg _).trans p
  have l : |arms x y-arms u v| ≤ 14*h := by
    rw [arms,arms,show arm x y + arm y x - (arm u v + arm v u) =
      (arm x y-arm u v)+(arm y x-arm v u) by ring]
    exact (abs_add_le _ _).trans (by linarith only [arm_move a b i p q,arm_move b a j q p])
  have r := abs_prod (ratio_size i j) l
  have e : (skew x y/arms x y-skew u v/arms u v)*arms x y =
      (skew x y - skew u v) - skew u v/arms u v*(arms x y-arms u v) := by
    rw [sub_mul,div_mul_cancel₀ _ (arms_pos a b).ne',mul_sub,div_mul_cancel₀ _ (arms_pos i j).ne']
    ring
  have w := (abs_sub (skew x y - skew u v) (skew u v/arms u v*(arms x y-arms u v))).trans
    (add_le_add (skew_move a b i j p q) r)
  rw [← e,abs_mul,abs_of_pos (arms_pos a b)] at w
  have t := mul_le_mul_of_nonneg_right (arms_floor a b)
    (abs_nonneg (skew x y/arms x y-skew u v/arms u v))
  linarith only [w,t,hp]

lemma share_move (a : Motion x d A) (b : Motion y e B) :
    |share x y - share (x+d) (y+e)| ≤ 100000*(|d-e| + |x-y| *(A+B)) := by
  have p : |x-(x+d)| ≤ A+B := by rw [show x-(x+d)= -d by ring,abs_neg]; linarith [a.size,b.nn]
  have q : |y-(y+e)| ≤ A+B := by rw [show y-(y+e)= -e by ring,abs_neg]; linarith [b.size,a.nn]
  have m : |x-y-(x+d-(y+e))| ≤ |d-e| := by
    rw [show x-y-(x+d-(y+e))= -(d-e) by ring,abs_neg]
  have t := product_move (le_refl |x-y|) (ratio_size a.base b.base) m
    (ratio_move a.core b.core a.base b.base p q)
  have s := abs_le.mp t
  have f := share_formula a.core b.core
  have g := share_formula a.base b.base
  rw [abs_le]
  constructor <;> linarith only [s,f,g,abs_nonneg (d-e),
    mul_nonneg (abs_nonneg (x-y)) (add_nonneg a.nn b.nn)]

end ParityNoise

end

/-! Moving from the midpoint split to the one at the old input loses
at most a constant times the square of the discrepancy in travel. -/
noncomputable section
namespace ParityNoise
variable {x y d e A B : ℝ}

def newTravel (x y d e : ℝ) := |tangent x y d e| / W (halfway x y d e)

lemma mid_paid (a : Motion x d A) (b : Motion y e B) (p : A ≤ tiny) (q : B ≤ tiny) :
    newTravel x y d e + (A+B)*|x-y|^2/160000 + lost d e /100 ≤ bill x y A B := by
  have w := W_lower (halfway_bound a b p q)
  have n := lost_nn d e
  have f := weight_reserve a b p q
  obtain ⟨r,s⟩ := bill_bounds a b p q
  have z : 0 ≤ bill x y A B := by linarith [a.nn,b.nn]
  have k := mul_le_mul_of_nonneg_right f z
  have c := cancel_step a.core b.core d e
  rw [← bill_cancel a b] at c
  have u := mul_le_mul_of_nonneg_right r (sq_nonneg |x-y|)
  have v := mul_le_mul_of_nonneg_right (s.trans tiny_small) n
  have t : 0 ≤ (A+B)*|x-y|^2/160000 + lost d e/100 := by
    have := a.nn
    have := b.nn
    positivity
  rw [add_assoc,← le_sub_iff_add_le,newTravel,div_le_iff₀ (by linarith)]
  linarith only [k,c,u,v,n,
    mul_le_mul_of_nonneg_left (W_ceiling (halfway x y d e)) t]

lemma split_loss (a : Motion x d A) (b : Motion y e B) (p : A ≤ tiny) (q : B ≤ tiny) :
    bill x y A B - bill (x+d) (y+e) A B ≤
      (A+B)*|x-y|^2/160000 + lost d e /100 + 1000000000000000000*(A-B)^2 := by
  have gap : |A-B| ≤ tiny := by rw [abs_le]; constructor <;> linarith [a.nn,b.nn]
  have t := share_move a b
  have m : |share x y - share (x+d) (y+e)| ≤
      100000*(|A-B| + 4*|x-y| *(A+B) + lost d e) := by
    linarith only [t,motion_offset a b]
  have l := abs_prod m (le_refl |A-B|)
  have e0 : bill x y A B - bill (x+d) (y+e) A B =
      (share x y - share (x+d) (y+e))*(A-B) := by
    unfold bill
    have r := share_sum a.core b.core
    have s := share_sum a.base b.base
    linear_combination B*r - B*s
  rw [e0]
  apply (le_abs_self _).trans
  apply l.trans
  have n := lost_nn d e
  have g := mul_le_mul_of_nonneg_right (gap.trans tiny_small) n
  have nn := add_nonneg a.nn b.nn
  have o : A+B ≤ 1 := by linarith [tiny_small]
  have h := mul_nonneg nn (sq_nonneg (|x-y|-32000000000*|A-B|))
  have b0 := mul_le_of_le_one_left (sq_nonneg |A-B|) o
  have w := sq_nonneg |A-B|
  rw [← sq_abs (A-B)]
  linarith only [g,n,h,b0,w]

lemma new_to_old (a : Motion x d A) (b : Motion y e B) (p : A ≤ tiny) (q : B ≤ tiny) :
    newTravel x y d e ≤ bill (x+d) (y+e) A B + 1000000000000000000*(A-B)^2 := by
  linarith only [mid_paid a b p q,split_loss a b p q]

end ParityNoise

end

/-! With one flat branch the other branch contracts even without
midpoint symmetrization. A change in that flat multiplier is paid directly. -/
noncomputable section
namespace ParityNoise
variable {p q r s a u v : ℝ}

def surcharge : ℝ := 1000*(1+curvature)

lemma travel_shift (x : |p| ≤ R) (y : |q| ≤ R) (z : |r| ≤ R) :
    travel p q - travel p r ≤ 60*|q-r| := by
  have l := motion_of x y
  have j := motion_of x z
  have h := W_lip l.wall j.wall
  rw [show (p+q)/2-(p+r)/2 = (q-r)/2 by ring,abs_div,
    abs_of_pos (show (0:ℝ)<2 by norm_num)] at h
  have d : W ((p+r)/2) - W ((p+q)/2) ≤ 3*|q-r| := by
    linarith [abs_le.mp h,abs_nonneg (q-r)]
  have b := abs_add_le ((p-r)/2) ((r-q)/2)
  rw [show (p-r)/2+(r-q)/2=(p-q)/2 by ring,l.width,j.width,abs_div,
    abs_of_pos (show (0:ℝ)<2 by norm_num),abs_sub_comm r q] at b
  have e : (travel p q-travel p r)*W ((p+q)/2) ≤ 13*|q-r| := by
    linarith only [b,mul_le_mul_of_nonneg_left d j.nn,
      mul_le_mul_of_nonneg_right (travel_max x z) (abs_nonneg (q-r)),abs_nonneg (q-r)]
  apply le_of_mul_le_mul_right _ l.wp
  linarith only [e,mul_le_mul_of_nonneg_right (W_lower l.core) (abs_nonneg (q-r)),
    abs_nonneg (q-r)]

lemma surcharge_pos : 0 < surcharge := by unfold surcharge; have := curvature_pos; positivity

lemma fare_shift (x : |p| ≤ R) (y : |q| ≤ R) (z : |r| ≤ R) :
    fare p q ≤ fare p r + surcharge*|q-r| := by
  have a := travel_shift x y z
  have b := mul_le_mul_of_nonneg_right a (add_nonneg (motion_of x y).nn (motion_of x z).nn)
  have g : (travel p q)^2-(travel p r)^2 ≤ 480*|q-r| := by
    linarith only [b,mul_le_mul_of_nonneg_right (travel_max x y) (abs_nonneg (q-r)),
      mul_le_mul_of_nonneg_right (travel_max x z) (abs_nonneg (q-r))]
  unfold fare liftCost surcharge
  linarith only [a,mul_le_mul_of_nonneg_left g curvature_pos.le,abs_nonneg (q-r),
    mul_nonneg curvature_pos.le (abs_nonneg (q-r))]

lemma r_core (x : |p| ≤ 1) (y : |q| ≤ 1) :
    |both R p q| ≤ R := (both_bound x y).trans (abs_of_pos R_pos).le

lemma r_fixed (x : |p| ≤ 1) (y : |r| ≤ R) (z : |s| ≤ R) :
    fare (both R p r) (both R p s) ≤ R*fare r s := by
  have m := motion_of y z
  let k := (1-p)/2
  have a : 0 ≤ k := by unfold k; linarith [(abs_le.mp x).2]
  have b : k ≤ 1 := by unfold k; linarith [(abs_le.mp x).1]
  have e := W_concave a b (R*((r+s)/2)) R
  have h := W_shrink (x:=(r+s)/2) (show |R| ≤ 1 by rw [abs_of_pos R_pos]; exact R_lt.le)
  have j := W_lower (show |R| ≤ R from (abs_of_pos R_pos).le)
  have t : k*W ((r+s)/2) ≤ W ((both R p r + both R p s)/2) := by
    rw [show (both R p r + both R p s)/2 = k*(R*((r+s)/2))+(1-k)*R by unfold k both; ring]
    linarith only [e,mul_le_mul_of_nonneg_left h a,
      mul_nonneg (sub_nonneg.mpr b) (by linarith : 0 ≤ W R)]
  have n := motion_of (r_core x (y.trans R_lt.le)) (r_core x (z.trans R_lt.le))
  apply le_trans _ (lift_scale m.nn R_pos.le R_lt.le)
  apply lift_mono n.nn
  rw [travel,div_le_iff₀ n.wp,show (both R p r-both R p s)/2 = R*k*((r-s)/2) by
    unfold k both; ring,abs_mul,abs_of_nonneg (mul_nonneg R_pos.le a),m.width]
  linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg R_pos.le m.nn)]

lemma r_scale (a p q : ℝ) : both a p q = a/R*both R p q := by
  unfold both
  have l := div_mul_cancel₀ a R_pos.ne'
  linear_combination -((1+p+q-p*q)/2)*l

lemma flat_meet (x : |p| ≤ 1) (w : |q| ≤ 1) (y : |r| ≤ R) (z : |s| ≤ R) (j : |a| ≤ R) :
    fare (both a p r) (both a q s) ≤ R*fare r s + surcharge*|p-q| := by
  rw [r_scale a p r,r_scale a q s]
  have l := r_core x (y.trans R_lt.le)
  have k := r_core w (z.trans R_lt.le)
  have t := r_core x (z.trans R_lt.le)
  apply (fare_le l k (shrink_of_gain j)).trans
  apply (fare_shift l k t).trans
  apply add_le_add (r_fixed x y z)
  apply mul_le_mul_of_nonneg_left _ surcharge_pos.le
  have m : |both R q s-both R p s| ≤ |q-p|+|s-s| :=
    by
      have h : |(1-s)/2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp z).1,(abs_le.mp z).2,R_hi]
      rw [show both R q s-both R p s=R*((1-s)/2*(q-p)) by unfold both; ring]
      simpa using abs_prod₁ (show |R| ≤ 1 by rw [abs_of_pos R_pos]; exact R_lt.le)
        (abs_prod₁ h (le_refl |q-p|))
  simpa only [abs_sub_comm q p,sub_self,abs_zero,add_zero] using m

lemma flat_xor (x : |p| ≤ 1) (w : |q| ≤ 1) (y : |r| ≤ R) (z : |s| ≤ R)
    (j : |a| ≤ u) (k : u ≤ 1) :
    fare (a*(p*r)) (a*(q*s)) ≤ u*fare r s + surcharge*|p-q| := by
  have h : |a*p| ≤ u := by rw [mul_comm]; exact abs_prod₁ x j
  have l := h.trans k
  have v := abs_prod₁ l y
  have b := abs_prod₁ (j.trans k) (abs_prod₁ w z)
  have t := abs_prod₁ l z
  rw [← mul_assoc]
  apply (fare_shift v b t).trans
  have m := ((motion_of y z).nn.trans (lift_up (motion_of y z).nn))
  apply add_le_add ((fare_shrink y z l).trans (mul_le_mul_of_nonneg_right h m))
  apply mul_le_mul_of_nonneg_left _ surcharge_pos.le
  rw [show a*(q*s)-a*p*s = a*(s*(q-p)) by ring,abs_sub_comm p q]
  exact abs_prod₁ (j.trans k) (abs_prod₁ (z.trans R_lt.le) le_rfl)

end ParityNoise

end

/-! Endpoint cost of the noisy nonlinear gate. The weights depend on
the original pair p,r. The other pair q,s is arbitrary within range. -/
noncomputable section
namespace ParityNoise
variable {p q r s x y d e A B : ℝ}

lemma meet_bill_center (a : Motion x d A) (b : Motion y e B)
    (l : A ≤ tiny) (k : B ≤ tiny) :
    fare (both R (x+d) (y+e)) (both R (x-d) (y-e)) ≤
      share (x+d) (y+e)*liftCost A + share (y+e) (x+d)*liftCost B := by
  have u := r_core (a.base.trans R_lt.le) (b.base.trans R_lt.le)
  have v := r_core (a.last.trans R_lt.le) (b.last.trans R_lt.le)
  have h := (motion_of u v).nn
  have e0 : travel (both R (x+d) (y+e)) (both R (x-d) (y-e)) = newTravel x y d e := by
    exact travel_eq (x:=halfway x y d e) (d:=tangent x y d e)
      (by unfold halfway both; ring) (by unfold tangent both; ring)
  rw [e0] at h
  rw [fare,e0]
  have w : newTravel x y d e ≤ tiny := by
    linarith only [mid_paid a b l k,(bill_bounds a b l k).2,lost_nn d e,
      mul_nonneg (add_nonneg a.nn b.nn) (sq_nonneg |x-y|)]
  exact bill_adjust a.nn b.nn (share_low a.base b.base) (share_low b.base a.base)
    (share_sum a.base b.base) h w (new_to_old a b l k)

lemma meet_bill (a : |p| ≤ R) (b : |q| ≤ R) (c : |r| ≤ R) (f : |s| ≤ R)
    (l : travel p q ≤ tiny) (k : travel r s ≤ tiny) {j : ℝ} (u : |j| ≤ R) :
    fare (both j p r) (both j q s) ≤ share p r*fare p q + share r p*fare r s := by
  have t := meet_bill_center (motion_of a b) (motion_of c f) l k
  have e (x y : ℝ) : (x+y)/2+(x-y)/2 = x := by ring
  have h (x y : ℝ) : (x+y)/2-(x-y)/2 = y := by ring
  rw [e,e,h,h] at t
  rw [r_scale j p r,r_scale j q s]
  exact (fare_le (r_core (a.trans R_lt.le) (c.trans R_lt.le))
    (r_core (b.trans R_lt.le) (f.trans R_lt.le)) (shrink_of_gain u)).trans t

end ParityNoise

end
