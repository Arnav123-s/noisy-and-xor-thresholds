import ParityNoise.Model.Profile
import ParityNoise.Bounds.Budget

/-! A degree-six quotient certifies uniform slack off the critical diagonal point.
The coordinates are spin means, so the diagonal input is negative. -/
noncomputable section
namespace ParityNoise

private def Q (s x : ℝ) :=
  1061/1216 - 259*s/1520 + x*(159/304 - 897*s/3040) +
  x^2*(3133/6080 - 23*s/190) + x^3*(17*s/80 - 5/8) +
  x^4*(3*s/80 - 15/64) + x^5*(29/80 - 19*s/160) + x^6*(s/40 - 23/320)

-- The residue multiplier in the quotient ring s^2 = 7.
private def residue (s x : ℝ) :=
  -s^2/1280 + 13*s/2880 - 34451/218880 +
  x*(-s^2/160 - 113*s/9120 - 503/9120) +
  x^2*(-s^2/64 + 559*s/13680 + 1009/13680) +
  x^3*(-s^2/160 + 979*s/13680 - 431/5472) +
  x^4*(13*s^2/640 - 313*s/3040 + 2317/12160) +
  x^5*(s^2/160 - 17*s/1440 - 53/1440) +
  x^6*(-s^2/64 + 43*s/720 - 151/1440) +
  x^7*(s^2/160 - s/40 + 31/480) +
  x^8*(-s^2/1280 + s/320 - 13/1280)

set_option maxHeartbeats 1600000 in
private lemma factor (x : ℝ) :
    W (both R x x) - R*(1-x)*W x = (x+center)^2 * Q (Real.sqrt 7) x := by
  unfold W both R alpha center Q
  have h := congrArg (fun y : ℝ => residue (Real.sqrt 7) x * y) sq_seven
  dsimp only [residue] at h
  linear_combination h

private lemma neg_mul {a b x y : ℝ} (ha : -b ≤ a) (ht : a ≤ 0)
    (hx : x ≤ y) (hy : 0 ≤ y) : -b*y ≤ x*a := by
  exact (mul_le_mul_of_nonneg_right ha hy).trans (by
    rw [mul_comm x a]
    exact mul_le_mul_of_nonpos_left hx ht)

private lemma q_bound {x : ℝ} (hx : |x| ≤ 1) : 1/10 ≤ Q (Real.sqrt 7) x := by
  obtain ⟨sl,su⟩ := root_bounds
  let s := Real.sqrt 7
  have xn := sq_nonneg x
  have xb := sq_of_abs hx
  rw [one_pow] at xb
  have b1 := (abs_le.mp hx).2
  have b3 : x^3 ≤ x^2 := by nlinarith only [mul_le_mul_of_nonneg_left b1 xn]
  have b4 : x^4 ≤ x^2 := by nlinarith only [mul_le_mul_of_nonneg_left xb xn]
  have b5 : -1 ≤ x^5 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 5
    rw [← abs_pow, one_pow, abs_le] at h
    exact h.1
  have b6 : x^6 ≤ x^2 := by
    nlinarith only [b4,mul_le_mul_of_nonneg_left b4 xn]
  have c0 : (421:ℝ)/1000 ≤ 1061/1216 - 259*s/1520 := by unfold s; linarith
  have c1 : -(258/1000)*1 ≤ x*(159/304-897*s/3040) := by
    apply neg_mul _ _ b1 (by norm_num) <;> unfold s <;> linarith
  have c2 := mul_le_mul_of_nonneg_left
    (show 195/1000 ≤ 3133/6080-23*s/190 by unfold s; linarith) xn
  have c3 : -(63/1000)*x^2 ≤ x^3*(17*s/80-5/8) := by
    apply neg_mul _ _ b3 xn <;> unfold s <;> linarith
  have c4 : -(136/1000)*x^2 ≤ x^4*(3*s/80-15/64) := by
    apply neg_mul _ _ b4 xn <;> unfold s <;> linarith
  have c5 : -(49/1000) ≤ x^5*(29/80-19*s/160) := by
    have h := mul_le_mul_of_nonneg_right b5
      (show 0 ≤ 29/80-19*s/160 by unfold s; linarith)
    unfold s at *
    linarith
  have c6 : -(6/1000)*x^2 ≤ x^6*(s/40-23/320) := by
    apply neg_mul _ _ b6 xn <;> unfold s <;> linarith
  change 1/10 ≤ Q s x
  unfold Q
  linarith only [c0,c1,c2,c3,c4,c5,c6,xb]

lemma diagonal {x : ℝ} (hx : |x| ≤ 1) :
    R*(1-x)*W x + (x+center)^2/10 ≤ W (both R x x) := by
  have h := mul_le_mul_of_nonneg_left (q_bound hx) (sq_nonneg (x+center))
  linarith only [factor x,h]

end ParityNoise

end

/-! Compare unequal input means to the symmetric pair with the same product
of one-probabilities. This loses a controlled amount even off the diagonal. -/
noncomputable section
namespace ParityNoise

private def correction (s g : ℝ) :=
  alpha - 4/5 + g^2 * (alpha + 6/5 - 4*(s+2*g)/5 + (s+g)^2/5)

private lemma correction_lower {s g : ℝ} (h : 2*g ≤ s) : 9/100 ≤ correction s g := by
  have h0 : 0 ≤ alpha + 6/5 - 4*(s+2*g)/5 + (s+g)^2/5 := by
    nlinarith only [sq_nonneg (s+g-8/3),h,alpha_bounds.1]
  unfold correction
  linarith only [alpha_bounds.1,mul_nonneg (sq_nonneg g) h0]

set_option maxHeartbeats 800000 in
private lemma gap_identity {u v g : ℝ} (hg : g^2 = u*v) :
    2*g*W (1-g) - v*W (1-u) - u*W (1-v) =
      (u+v-2*g)*correction (u+v) g := by
  unfold W correction
  linear_combination
    (-alpha*u-alpha*v+4*alpha+3*g^2*u/5+3*g^2*v/5-8*g^2/5 -
     u^3/5+4*u^2/5-6*u/5-v^3/5+4*v^2/5-6*v/5+8/5)*hg

private lemma spread {u v g : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hg : g^2 = u*v) (_gp : 0 ≤ g) : 2*g ≤ u+v := by
  by_contra! h
  have h' := mul_pos (show 0 < 2*g-(u+v) by linarith)
    (show 0 < 2*g+(u+v) by linarith)
  nlinarith [sq_nonneg (u-v)]

private lemma distance_to_contact {u v g : ℝ} (hg : g^2 = u*v)
    (h : 2*g ≤ u+v) (ub : u+v ≤ 4) :
    (1-u+center)^2 + (1-v+center)^2 ≤ 4*(1-g+center)^2 + 8*(u+v-2*g) := by
  have d : (g-u)^2 + (g-v)^2 = (u+v)*(u+v-2*g) := by nlinarith only [hg]
  have e : (u+v)*(u+v-2*g) ≤ 4*(u+v-2*g) :=
    mul_le_mul_of_nonneg_right ub (by linarith)
  nlinarith only [d,e,sq_nonneg (1-g+center-(g-u)),sq_nonneg (1-g+center-(g-v))]

private lemma balance {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ub : u ≤ 2) (vb : v ≤ 2) :
    R/2*(v*W (1-u)+u*W (1-v)) + ((1-u+center)^2 + (1-v+center)^2)/400 ≤
    W (both R (1-u) (1-v)) := by
  let g := Real.sqrt (u*v)
  have gp : 0 ≤ g := Real.sqrt_nonneg _
  have hg : g^2 = u*v := Real.sq_sqrt (mul_nonneg hu hv)
  have g2 : g ≤ 2 := by nlinarith [mul_le_mul ub vb hv (by norm_num)]
  have diag := diagonal (show |1-g| ≤ 1 by rw [abs_le]; constructor <;> linarith)
  have h := spread hu hv hg gp
  have hc := distance_to_contact hg h (by linarith)
  have hcost := mul_le_mul_of_nonneg_left (correction_lower h)
      (show 0 ≤ u+v-2*g by linarith)
  rw [← gap_identity hg] at hcost
  have hz : both R (1-u) (1-v) = both R (1-g) (1-g) := by
    unfold both
    linear_combination (R/2)*hg
  rw [hz]
  have hc' := mul_le_mul (show (4:ℝ)/5 ≤ R by linarith [R_lo]) hcost
    (by have : 0 ≤ u+v-2*g := by linarith
        positivity) R_pos.le
  linarith only [diag,hc,hc',h,sq_nonneg (1-g+center)]

lemma meet_gap {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    R/2*((1-y)*W x + (1-x)*W y) + ((x+center)^2 + (y+center)^2)/400 ≤
    W (both R x y) := by
  rw [abs_le] at hx hy
  have h := balance (u := 1-x) (v := 1-y) (by linarith) (by linarith)
    (by linarith) (by linarith)
  simpa only [sub_sub_cancel] using h

end ParityNoise

end

/-! Finite differences at the contact point. With equal orientation the
product of the differences moves the output midpoint into a region with
larger weight. Otherwise the signed differences cannot add efficiently. -/
noncomputable section
namespace ParityNoise
variable {h x y d e : ℝ}

def tangent (x y d e : ℝ) := R/2*((1-y)*d+(1-x)*e)

lemma tangent_upper (_s : Small h) (c : Band h x d) (f : Band h y e) :
    |tangent x y d e| ≤
      h*(R/2*((1-y)*W x+(1-x)*W y)) := by
  have px := sub_nonneg.mpr (abs_le.mp c.bound).2
  have py := sub_nonneg.mpr (abs_le.mp f.bound).2
  have h1 := mul_le_mul_of_nonneg_left c.width py
  have h2 := mul_le_mul_of_nonneg_left f.width px
  have hp : 0 ≤ R/2 := by linarith [R_pos]
  unfold tangent
  rw [abs_mul, abs_of_nonneg hp]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp).trans
  rw [abs_mul, abs_mul, abs_of_nonneg px, abs_of_nonneg py]
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp]

lemma meet_drift (s : Small h) (c : Band h x d) (f : Band h y e) :
    |both R x y - R*d*e/2 - both R x y| ≤ h^2 := by
  rw [show both R x y - R*d*e/2 - both R x y = -(R/2)*(d*e) by ring, sq]
  exact abs_prod₁ (by rw [abs_neg, abs_le]; constructor <;> linarith [R_pos,R_hi])
    (abs_prod (c.narrow s) (f.narrow s))

lemma near_range (hx : |x+center| ≤ 1/20) (hy : |y+center| ≤ 1/20) :
    15/100 ≤ both R x y ∧ both R x y ≤ 29/100 := by
  rw [abs_le] at hx hy
  obtain ⟨a,b⟩ := center_bounds
  have lx : -(27:ℝ)/100 ≤ x := by linarith
  have ux : x ≤ -(16:ℝ)/100 := by linarith
  have ly : -(27:ℝ)/100 ≤ y := by linarith
  have uy : y ≤ -(16:ℝ)/100 := by linarith
  have l : 38/100 ≤ 1+x+y-x*y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lx) (show 0 ≤ -y by linarith)]
  have u : 1+x+y-x*y ≤ 68/100 := by
    nlinarith [mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ -y by linarith)]
  unfold both
  constructor
  · linarith only [mul_le_mul R_lo l (by norm_num) R_pos.le]
  · linarith only [mul_le_mul R_hi u (by linarith : 0 ≤ 1+x+y-x*y) (by norm_num)]

private lemma aligned {z : ℝ} (hz : 15/100 ≤ z) (hz' : 14/100 ≤ z-R*d*e/2)
    (he : h^2/16 ≤ d*e) :
    W z + h^2/1000 ≤ W (z-R*d*e/2) := by
  have a : h^2/40 ≤ R*d*e/2 := by
    nlinarith only [mul_le_mul R_lo he (by positivity) R_pos.le,sq_nonneg h]
  have b : h^2/200 ≤ z^2-(z-R*d*e/2)^2 := by
    have hz2 : 1/5 ≤ z+(z-R*d*e/2) := by linarith
    nlinarith only [mul_le_mul a hz2 (by norm_num)
      (by linarith [sq_nonneg h] : 0 ≤ R*d*e/2)]
  have hp : 1/2 ≤ alpha + ((z-R*d*e/2)^2+z^2)/5 := by
    nlinarith [alpha_bounds.1]
  rw [add_comm, ← le_sub_iff_add_le, W_diff]
  nlinarith only [mul_le_mul b hp (by norm_num) (by linarith [sq_nonneg h]), sq_nonneg h]

private lemma misaligned (s : Small h) (c : Band h x d) (f : Band h y e)
    (hx : |x+center| ≤ 1/20) (hy : |y+center| ≤ 1/20) (he : d*e ≤ h^2/16) :
    |tangent x y d e| ≤ h*(85/100) := by
  have q : |d+e| ≤ 3/2*h := by
    have l : |d+e|^2 ≤ (3/2*h)^2 := by
      rw [sq_abs]
      nlinarith only [he, sq_of_abs (c.narrow s),sq_of_abs (f.narrow s),sq_nonneg h]
    nlinarith [abs_nonneg (d+e), s.lo]
  have xx : |x| ≤ 27/100 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith [center_bounds.1,center_bounds.2]
  have yy : |y| ≤ 27/100 := by
    rw [abs_le] at hy ⊢
    constructor <;> linarith [center_bounds.1,center_bounds.2]
  have est : |d+e-(y*d+x*e)| ≤ 204/100*h := by
    refine (abs_sub _ _).trans ?_
    linarith only [q,abs_add_le (y*d) (x*e),abs_prod yy (c.narrow s),abs_prod xx (f.narrow s)]
  rw [tangent, show (1-y)*d+(1-x)*e = d+e-(y*d+x*e) by ring]
  have ha : |R/2| ≤ 83/200 := by rw [abs_le]; constructor <;> linarith [R_hi,R_pos]
  exact (abs_prod ha est).trans (by linarith [s.lo])

lemma contact (s : Small h) (c : Band h x d) (f : Band h y e)
    (hx : |x+center| ≤ 1/20) (hy : |y+center| ≤ 1/20) :
    |tangent x y d e| ≤ h*(W (both R x y-R*d*e/2)-h^2/1000) := by
  obtain ⟨l,u⟩ := near_range hx hy
  have m := abs_le.mp (meet_drift s c f)
  have zl : 14/100 ≤ both R x y-R*d*e/2 := by linarith [s.square]
  rcases le_total (h^2/16) (d*e) with he | he
  · apply (tangent_upper s c f).trans
    apply mul_le_mul_of_nonneg_left _ s.lo
    linarith only [aligned l zl he,meet_gap c.bound f.bound,
      sq_nonneg (x+center),sq_nonneg (y+center)]
  · apply (misaligned s c f hx hy he).trans
    apply mul_le_mul_of_nonneg_left _ s.lo
    have z : |both R x y-R*d*e/2| ≤ |(3:ℝ)/10| := by
      rw [abs_of_pos (show (0:ℝ)<3/10 by norm_num),abs_le]
      constructor <;> linarith [s.square]
    have w : 9/10 ≤ W (3/10) := by unfold W; linarith [alpha_bounds.2]
    linarith only [w, W_mono z, s.square]

end ParityNoise

end

/-! Multiplication of two interior spin means has a uniform strict gap.
A single fixed multiplier, even a perfect sign, needs only nonexpansion. -/
noncomputable section
namespace ParityNoise

private lemma scalar_min {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (1:ℝ)/100 ≤ 97/1000*z^2 + (1-27/10*z^2)*(1-z)^2 := by
  let u := z-7/10
  have c : 0 ≤ 1799/1000-216/100*u-27/10*u^2 := by
    unfold u
    nlinarith only [mul_nonneg hz (sub_nonneg.mpr hz'), hz']
  have h := mul_nonneg (sq_nonneg u) c
  unfold u at h
  nlinarith only [h,hz']

private lemma auxiliary {x y : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) (hx : x ≤ R) (hy : y ≤ R) :
    (1:ℝ)/100 ≤ 97/1000*(x*y) + (1-27/10*(x*y))*((1-x)*(1-y)) := by
  have p := mul_nonneg xp yp
  have xr := hx.trans R_hi
  have yr := hy.trans R_hi
  by_cases h : 0 ≤ 1-27/10*(x*y)
  · have q : (17:ℝ)/100 * (17/100) ≤ (1-x)*(1-y) := by
      exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    nlinarith only [p,mul_le_mul_of_nonneg_left q h]
  · let z := Real.sqrt (x*y)
    have hz : 0 ≤ z := Real.sqrt_nonneg _
    have he : z^2 = x*y := Real.sq_sqrt p
    have h1 : z ≤ 1 := by nlinarith [mul_le_mul xr yr yp (by norm_num)]
    have q : (1-x)*(1-y) ≤ (1-z)^2 := by
      have hs : 2*z ≤ x+y := by
        by_contra! hn
        nlinarith only [sq_nonneg (x-y),he,
          mul_pos (sub_pos.mpr hn) (show 0 < 2*z+(x+y) by linarith)]
      nlinarith only [he,hs]
    have m := scalar_min hz h1
    rw [he] at m
    linarith only [m,mul_le_mul_of_nonpos_left q (le_of_not_ge h)]

private lemma poly_step {x : ℝ} (xp : 0 ≤ x) (hx : x ≤ 1) :
    0 ≤ 1+x+x^2 ∧ 1+x+x^2 ≤ 3 := by
  constructor
  · positivity
  · nlinarith

private lemma parity_nonneg {x y : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) (hx : x ≤ R) (hy : y ≤ R) :
    y*W x + x*W y + 1/100 ≤ W (x*y) := by
  have x1 := hx.trans R_lt.le
  have y1 := hy.trans R_lt.le
  obtain ⟨xp',xe⟩ := poly_step xp x1
  obtain ⟨yp',ye⟩ := poly_step yp y1
  have h : alpha+(1+x+x^2)*(1+y+y^2)/5 ≤ 27/10 := by
    linarith only [alpha_bounds.2,mul_le_mul xe ye yp' (by norm_num)]
  have p := mul_nonneg xp yp
  have q := mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr y1)
  have i : 97/1000*(x*y) ≤ (alpha-4/5)*(x*y) :=
    mul_le_mul_of_nonneg_right (by linarith [alpha_bounds.1]) p
  have j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h p) q
  have a := auxiliary xp yp hx hy
  unfold W
  linear_combination a + i + j

lemma parity_gap {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |y| * W x + |x| * W y + 1/100 ≤ W (x*y) := by
  have w (u : ℝ) : W |u| = W u := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, W_neg]
  have h := parity_nonneg (abs_nonneg _) (abs_nonneg _) hx hy
  rw [← abs_mul, w, w, w] at h
  exact h

end ParityNoise

end

/-! Two noisy inputs allow a strict improvement. Multiplying by a common
scalar in [-1,1] uses only Band.scale and costs no level. -/
noncomputable section
namespace ParityNoise
variable {h x y d e a : ℝ}

lemma parity_transfer (s : Small h) (c : Band h x d) (f : Band h y e) :
    Band (step h) (x*y+d*e) (y*d+x*e) := by
  have new := c.parity_mid f s
  have drift : |(x*y+d*e)-x*y| ≤ h^2 := by
    rw [add_sub_cancel_left, sq]
    exact abs_prod (c.narrow s) (f.narrow s)
  have w := W_lip (new.trans R_lt.le) (abs_prod₁ c.bound f.bound)
  have w' : W (x*y) - W (x*y+d*e) ≤ 3*h^2 := by
    linarith only [(abs_le.mp w).1,drift]
  refine ⟨new, (abs_add_le _ _).trans ?_⟩
  rw [abs_mul,abs_mul]
  apply le_trans _ (s.finish _)
  have gap := parity_gap c.core f.core
  have slack : |y| * W x + |x| * W y ≤ W (x*y+d*e)-h^2/1000 := by
    linarith only [gap,w',s.square]
  nlinarith only [mul_le_mul_of_nonneg_left slack s.lo,
    mul_le_mul_of_nonneg_left c.width (abs_nonneg y),
    mul_le_mul_of_nonneg_left f.width (abs_nonneg x)]

private lemma one_fixed_est {k : ℝ} (p : 0 ≤ k) (q : k ≤ 1) (c : Band h y e) :
    R*k*W y + 1/25 ≤ W (k*(R*y)+(1-k)*R) := by
  have conc := W_concave p q (R*y) R
  have shr := W_shrink (x:=y) (show |R| ≤ 1 by rw [abs_of_pos R_pos]; exact R_lt.le)
  have l := W_lower (show |R| ≤ R by rw [abs_of_pos R_pos])
  have f := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr q)
  have d : 1/25 ≤ (1-R)*W y := by
    have g := mul_le_mul (show 17/100 ≤ 1-R by linarith [R_hi])
      (W_lower c.core) (by norm_num) (by linarith [R_lt])
    linarith only [g]
  nlinarith only [conc,mul_le_mul_of_nonneg_left shr p,f,
    mul_le_mul_of_nonneg_left d p,q]

lemma meet_fixed (s : Small h) (c : Band h y e) (hx : |x| ≤ 1) (ha : |a| ≤ R) :
    Band (step h) (both a x y) (a/2*((1-x)*e)) := by
  let k := (1-x)/2
  have p : 0 ≤ k := by unfold k; linarith [(abs_le.mp hx).2]
  have q : k ≤ 1 := by unfold k; linarith [(abs_le.mp hx).1]
  have hR : |both R x y| ≤ R := by
    simpa only [abs_of_pos R_pos] using (both_bound (r:=R) hx c.bound)
  have hr : Band (step h) (both R x y) (R*k*e) := by
    refine ⟨hR,?_⟩
    have g := one_fixed_est p q c
    rw [show k*(R*y)+(1-k)*R=both R x y by unfold k both; ring] at g
    have rk := mul_nonneg R_pos.le p
    rw [abs_mul,abs_of_nonneg rk]
    apply (mul_le_mul_of_nonneg_left c.width rk).trans
    apply le_trans _ (s.finish _)
    have wh : R*k*W y ≤ W (both R x y)-h^2/1000 := by linarith only [g,s.square]
    nlinarith only [mul_le_mul_of_nonneg_left wh s.lo]
  have t := hr.scale s.next (shrink_of_gain ha)
  have ar : a / R * R = a := div_mul_cancel₀ _ R_pos.ne'
  rw [show a/R * both R x y = both a x y by
        unfold both
        linear_combination (1+x+y-x*y)/2 * ar,
      show a/R*(R*k*e)=a/2*((1-x)*e) by
        unfold k
        linear_combination ((1-x)*e/2) * ar] at t
  exact t

end ParityNoise

end

/-! Uniform finite-difference bounds for both binary operations. -/
noncomputable section
namespace ParityNoise
variable {h x y d e a : ℝ}

private lemma away (s : Small h) (c : Band h x d) (f : Band h y e)
    (p : 1/400 ≤ (x+center)^2 + (y+center)^2) :
    |tangent x y d e| ≤ h*(W (both R x y-R*d*e/2)-h^2/1000) := by
  apply (tangent_upper s c f).trans
  apply mul_le_mul_of_nonneg_left _ s.lo
  have hb : |both R x y| ≤ R := by
    simpa only [abs_of_pos R_pos] using (both_bound (r:=R) c.bound f.bound)
  have wl := W_lip ((c.meet_mid f s).trans R_lt.le) (hb.trans R_lt.le)
  linarith only [meet_gap c.bound f.bound,(abs_le.mp wl).1,meet_drift s c f,p,s.square]

private lemma block (s : Small h) (c : Band h x d) (f : Band h y e) :
    Band (step h) (both R x y-R*d*e/2) (tangent x y d e) := by
  refine ⟨c.meet_mid f s, le_trans ?_ (s.finish _)⟩
  by_cases p : 1/400 ≤ (x+center)^2 + (y+center)^2
  · exact away s c f p
  have xl : |x+center| ≤ 1/20 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (y+center)]
  have yl : |y+center| ≤ 1/20 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x+center)]
  exact contact s c f xl yl

lemma meet_transfer (s : Small h) (c : Band h x d) (f : Band h y e) (ha : |a| ≤ R) :
    Band (step h) (both a x y-a*d*e/2) (a/2*((1-y)*d+(1-x)*e)) := by
  have t := (block s c f).scale s.next (shrink_of_gain ha)
  have ar : a / R * R = a := div_mul_cancel₀ _ R_pos.ne'
  rw [show a/R * (both R x y-R*d*e/2) = both a x y-a*d*e/2 by
        unfold both
        linear_combination ((1+x+y-x*y-d*e)/2) * ar,
      show a/R*tangent x y d e=a/2*((1-y)*d+(1-x)*e) by
        unfold tangent
        linear_combination (((1-y)*d+(1-x)*e)/2) * ar] at t
  exact t

/-- The midpoint and half-difference, written in endpoint coordinates. -/
def Close (h u v : ℝ) := Band h ((u+v)/2) ((u-v)/2)

namespace Close
variable {u v w z : ℝ}

lemma scale (s : Small h) (c : Close h u v) (ha : |a| ≤ 1) :
    Close h (a*u) (a*v) := by
  unfold Close at *
  convert c.scale s ha using 1 <;> ring

lemma mul (s : Small h) (c : Close h u v) (f : Close h w z) (ha : |a| ≤ 1) :
    Close (step h) (a*(u*w)) (a*(v*z)) := by
  apply scale s.next _ ha
  unfold Close at *
  convert parity_transfer s c f using 1 <;> ring

lemma meet (s : Small h) (c : Close h u v) (f : Close h w z) (ha : |a| ≤ R) :
    Close (step h) (both a u w) (both a v z) := by
  unfold Close at *
  convert meet_transfer s c f ha using 1 <;> unfold both <;> ring

lemma meet_left (s : Small h) (p : |x| ≤ 1) (c : Close h w z) (ha : |a| ≤ R) :
    Close (step h) (both a x w) (both a x z) := by
  unfold Close at *
  convert meet_fixed s c p ha using 1 <;> unfold both <;> ring

lemma meet_right (s : Small h) (c : Close h u v) (p : |x| ≤ 1) (ha : |a| ≤ R) :
    Close (step h) (both a u x) (both a v x) := by
  have sw (q : ℝ) : both a q x = both a x q := by unfold both; ring
  rw [sw,sw v]
  exact meet_left s p c ha

lemma eq (s : Small h) (p : |x| ≤ R) : Close h x x := by
  unfold Close
  rw [show (x+x)/2=x by ring, sub_self, zero_div]
  exact Band.fixed s.lo p

lemma bound (s : Small h) (c : Close h u v) : |u-v| ≤ 2*h := by
  have a := Band.narrow c s
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at a
  linarith

end Close
end ParityNoise

end
