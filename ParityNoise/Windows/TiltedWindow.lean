import ParityNoise.Model.Profile
import ParityNoise.Windows.Coding
import ParityNoise.Bounds.Budget

/-! Rational envelopes. A quartic in each coordinate is certified by
nonnegative coefficients in products of distances to the box faces. -/
noncomputable section
namespace ParityNoise.Box

def rho (x y : ℝ) := 1+x+y-x*y
def low (x : ℝ) := 1-898/1000*x^2-x^4/5
def high (x : ℝ) := 1-897/1000*x^2-x^4/5
def raised (x : ℝ) := high (63/64*x)/(63/64)
def residual (a x y X Y : ℝ) := low (a*rho x y/2)-a/2*((1-y)*X+(1-x)*Y)

def chart (x X a b c d e : ℝ) :=
  a*X^4+b*x*X^3+c*x^2*X^2+d*x^3*X+e*x^4

lemma chart_nn {x X a b c d e : ℝ} (u : 0 ≤ x) (v : 0 ≤ X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ chart x X a b c d e := by unfold chart; positivity

end ParityNoise.Box

end

/-! Uniform scalar estimates for the strip. The rational envelopes are
outward bounds on the fixed algebraic potential. -/
noncomputable section
namespace ParityNoise
variable {u a x y : ℝ}
namespace Window

lemma pos (w : Window u) : 0 < u := by linarith [w.lo]
lemma unit (w : Window u) : |u| ≤ 1 := by rw [abs_of_pos w.pos]; exact w.hi

lemma cap (w : Window u) (e : tilted u .meet a) : a ≤ 837/1000 := by
  obtain ⟨p,_,h⟩ := e
  unfold R at h
  linarith [root_bounds.2,mul_le_mul_of_nonneg_right w.lo p]

lemma limit (w : Window u) (e : tilted u .meet a) : |a| ≤ 21/25 := by
  rw [abs_of_nonneg e.1]
  linarith [w.cap e]

lemma valid (w : Window u) : ∀ k a, tilted u k a → |a| ≤ 1 := by
  rintro (_|_) b e
  · exact (w.limit e).trans (by norm_num)
  · exact (show |b| ≤ u from e).trans w.hi

end Window

namespace Box

lemma top (x : ℝ) : W x ≤ high x := by
  unfold W high
  linarith only [mul_le_mul_of_nonneg_right alpha_bounds.1 (sq_nonneg x)]

lemma bottom (x : ℝ) : low x ≤ W x := by
  unfold low W
  linarith only [mul_le_mul_of_nonneg_right alpha_bounds.2 (sq_nonneg x)]

lemma floor (hx : |x| ≤ 21/25) : 1/4 ≤ W x := by
  have a := W_mono (hx.trans (le_abs_self _))
  apply le_trans _ (le_trans (bottom _) a)
  norm_num [low]

lemma nonneg (hx : |x| ≤ 21/25) : 0 ≤ W x := by linarith [floor hx]

lemma high_mono (h : |x| ≤ |y|) : high y ≤ high x := by
  have e := sq_of_abs h
  rw [sq_abs] at e
  have f := pow_le_pow_left₀ (sq_nonneg x) e 2
  unfold high
  linarith only [e,f]

lemma high_abs (x : ℝ) : high |x| = high x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; unfold high; ring

lemma high_pos (hx : |x| ≤ 21/25) : 0 ≤ high x := (nonneg hx).trans (top _)
lemma raised_pos (hx : |x| ≤ 21/25) : 0 ≤ raised x :=
  div_nonneg (high_pos (abs_prod₁ (by norm_num [abs_le]) hx)) (by norm_num)

lemma fixed (hx : |x| ≤ 21/25) : 837/1000*raised x + 1/100 ≤ W x := by
  apply le_trans _ (bottom x)
  have a := sq_of_abs hx
  have b := pow_le_pow_left₀ (sq_nonneg x) a 2
  unfold raised low high
  linarith only [a,b]

lemma paid (w : Window u) (x : ℝ) : W (u*x) ≤ high (63/64*x) := by
  apply (top _).trans (high_mono _)
  rw [abs_mul,abs_mul,abs_of_pos w.pos,abs_of_pos (by norm_num : (0:ℝ) < 63/64)]
  exact mul_le_mul_of_nonneg_right w.lo (abs_nonneg _)

end Box
end ParityNoise

end

/-! On the nonpositive side the original bound is mandatory.
On the positive side the bound is tested after one parity loss. -/
noncomputable section
namespace ParityNoise

structure Phase (u h x d : ℝ) : Prop where
  core : |x| ≤ 21/25
  paid : |u*d| ≤ h*W (u*x)
  neg : x ≤ 0 → |d| ≤ h*W x

namespace Phase
variable {u h x y d e a : ℝ}

lemma unit (c : Phase u h x d) : |x| ≤ 1 := c.core.trans (by norm_num)

lemma tight (w : Window u) (s : Small h) (hx : |x| ≤ 21/25) (p : |d| ≤ h*W x) :
    Phase u h x d := by
  refine ⟨hx,?_,fun _ => p⟩
  exact (abs_prod₁ w.unit p).trans (mul_le_mul_of_nonneg_left (W_shrink w.unit) s.lo)

lemma eq (w : Window u) (s : Small h) (hx : |x| ≤ 21/25) : Phase u h x 0 := by
  apply tight w s hx
  rw [abs_zero]
  exact mul_nonneg s.lo (Box.nonneg hx)

lemma fixed (w : Window u) (s : Small h) (c : Phase u h x d) (ha : |a| ≤ u) :
    Phase u h (a*x) (a*d) := by
  apply tight w s (abs_prod₁ (ha.trans w.hi) c.core)
  have j (v : ℝ) : |a*v| ≤ |u*v| := by
    rw [abs_mul,abs_mul,abs_of_pos w.pos]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  exact ((j d).trans c.paid).trans (mul_le_mul_of_nonneg_left (W_mono (j x)) s.lo)

lemma narrow (w : Window u) (s : Small h) (c : Phase u h x d) : |d| ≤ 2*h := by
  have l := c.paid.trans (mul_le_of_le_one_right s.lo (W_ceiling _))
  rw [abs_mul,abs_of_pos w.pos] at l
  linarith only [mul_le_mul_of_nonneg_right w.lo (abs_nonneg d),l,s.lo]

lemma raised (w : Window u) (s : Small h) (c : Phase u h x d) :
    |d| ≤ h*Box.raised x := by
  unfold Box.raised
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 63/64),mul_comm |d|]
  have j := c.paid
  rw [abs_mul,abs_of_pos w.pos] at j
  exact ((mul_le_mul_of_nonneg_right w.lo (abs_nonneg d)).trans j).trans
    (mul_le_mul_of_nonneg_left (Box.paid w x) s.lo)

lemma high (s : Small h) (c : Phase u h x d) (p : x ≤ 0) :
    |d| ≤ h*Box.high (-x) := by
  have g : Box.high (-x) = Box.high x := by unfold Box.high; ring
  rw [g]
  exact (c.neg p).trans (mul_le_mul_of_nonneg_left (Box.top x) s.lo)

lemma bounded (w : Window u) (s : Small h) (c : Phase u h x d) : |x|+|d| ≤ 1 := by
  linarith only [c.core,c.narrow w s,s.hi]

lemma drift (w : Window u) (s : Small h) (c : Phase u h x d) (f : Phase u h y e) :
    |d*e| ≤ 1/250000 := by
  exact (abs_prod (c.narrow w s) (f.narrow w s)).trans (by linarith only [s.square])

end Phase
end ParityNoise

end

/-! One argument of an AND may be an arbitrary fixed spin response,
including either perfect sign. -/
noncomputable section
namespace ParityNoise
variable {u h x y d a : ℝ}

lemma Phase.raw (w : Window u) (s : Small h) (p : |x| ≤ 1) (c : Phase u h y d)
    (ha : tilted u .meet a) :
    Phase u (step h) (both a x y) (a/2*((1-x)*d)) := by
  have pa : 0 ≤ a := ha.1
  have k₀ := w.limit ha
  apply tight w s.next ((both_bound p c.unit).trans k₀)
  let k := (1-x)/2
  have l : 0 ≤ k := by unfold k; linarith [(abs_le.mp p).2]
  have b : k ≤ 1 := by unfold k; linarith [(abs_le.mp p).1]
  have a₀ := Box.raised_pos c.core
  have a₁ := mul_le_mul_of_nonneg_right (w.cap ha) a₀
  have a₂ := Box.fixed c.core
  have a₃ := W_shrink (x:=y) (k₀.trans (by norm_num))
  have a₄ := W_concave l b (a*y) a
  rw [show k*(a*y)+(1-k)*a = both a x y by unfold k both; ring] at a₄
  have a₅ := Box.floor k₀
  have i : a*k*Box.raised y ≤ W (both a x y)-h^2/1000 := by
    linarith only [mul_le_mul_of_nonneg_left a₁ l, mul_le_mul_of_nonneg_left a₂ l,
      mul_le_mul_of_nonneg_left a₃ l,a₄,
      mul_le_mul_of_nonneg_left a₅ (sub_nonneg.mpr b),b,s.square]
  rw [show a/2*((1-x)*d) = a*k*d by unfold k; ring,abs_mul,abs_of_nonneg (mul_nonneg pa l)]
  apply (mul_le_mul_of_nonneg_left (c.raised w s) (mul_nonneg pa l)).trans
  rw [show a*k*(h*Box.raised y) = h*(a*k*Box.raised y) by ring]
  exact (mul_le_mul_of_nonneg_left i s.lo).trans (s.finish _)

end ParityNoise

end

/-! Exact polynomial certificate on a closed rational box. -/
noncomputable section
namespace ParityNoise.Box
set_option maxHeartbeats 5000000 in
lemma mixed {x y : ℝ}
    (hx : 0 ≤ x) (kx : x ≤ 21/25) (hy : 0 ≤ y) (ky : y ≤ 21/25) :
    1/10000 ≤ residual (823/1000) x (-y) (raised x) (high y) := by
  have e :
      residual (823/1000) x (-y) (raised x) (high y) - 1/10000 =
        chart x (21/25-x)
          (chart y (21/25-y) 124140086941572265625000000 348868221798856250000000000 46405257519850500000000000 211938232206650720000000000 2266464056036666028800000000)
          (chart y (21/25-y) 5966439973733721875000000000 10414483140582369125000000000 18921186592230787500000000000 32017162778378927350400000000 23826946504728039468032000000)
          (chart y (21/25-y) 20329101452064681750000000000 65257179919252415625000000000 104127574706809453544400000000 94442420617525727445000000000 42239556741573588343831680000)
          (chart y (21/25-y) 24565061920897257530000000000 90326873646304885840400000000 139194820152844533930000000000 105766570017599235992485760000 35316018239316525633497139200)
          (chart y (21/25-y) 11366700873811648491876171875 45046224694295997104056671875 68750737904435835223448664375 47834648529954607293273741425 13086019002608328492430032218)
        /12200141515484160000000000000 + 19/100*(y-23/100)^2*(1-x/(21/25))^4 := by
    unfold residual rho low raised high chart
    ring
  rw [← sub_nonneg,e]
  refine add_nonneg ?_ (by positivity)
  refine div_nonneg ?_ (by norm_num)
  apply chart_nn hx (sub_nonneg.mpr kx) <;>
    apply chart_nn hy (sub_nonneg.mpr ky) <;> norm_num


set_option maxHeartbeats 5000000 in
lemma positive {x y : ℝ}
    (hx : 0 ≤ x) (kx : x ≤ 21/25) (hy : 0 ≤ y) (ky : y ≤ 21/25) :
    1/10000 ≤ residual (823/1000) x y (raised x) (raised y) := by
  have e :
      residual (823/1000) x y (raised x) (raised y) - 1/10000 =
        chart x (21/25-x)
          (chart y (21/25-y) 297353368191572265625000000 4950549348733721875000000000 19210335827064681750000000000 24089265045897257530000000000 11315263373811648491876171875)
          (chart y (21/25-y) 4950549348733721875000000000 33253474149287405875000000000 92900569197265038375000000000 104290434220873174399600000000 45681632296197190830952703125)
          (chart y (21/25-y) 19210335827064681750000000000 92900569197265038375000000000 193073307520163337419400000000 183643845603384946482600000000 70933538410337853904136758125)
          (chart y (21/25-y) 24089265045897257530000000000 104290434220873174399600000000 183643845603384946482600000000 150676145760503604352714240000 50078190118606395091878353575)
          (chart y (21/25-y) 11315263373811648491876171875 45681632296197190830952703125 70933538410337853904136758125 50078190118606395091878353575 13818714823730385941734769368)
        /12200141515484160000000000000 := by
    unfold residual rho low raised high chart
    ring
  rw [← sub_nonneg,e]
  refine div_nonneg ?_ (by norm_num)
  apply chart_nn hx (sub_nonneg.mpr kx) <;>
    apply chart_nn hy (sub_nonneg.mpr ky) <;> norm_num


set_option maxHeartbeats 5000000 in
lemma parity {x y : ℝ}
    (hx : 0 ≤ x) (kx : x ≤ 21/25) (hy : 0 ≤ y) (ky : y ≤ 21/25) :
    1/10000 ≤ low (x*y) - y*high (63/64*x) - x*high (63/64*y) := by
  have e :
      low (x*y) - y*high (63/64*x) - x*high (63/64*y) - 1/10000 =
        chart x (21/25-x)
          (chart y (21/25-y) 4266240000000000000 13480960000000000000 14845440000000000000 6312960000000000000 682240000000000000)
          (chart y (21/25-y) 13480960000000000000 39587840000000000000 40075823158200000000 15311966316400000000 1678110052851359375)
          (chart y (21/25-y) 14845440000000000000 40075823158200000000 35841441429072000000 10837173383544000000 1231375796626078125)
          (chart y (21/25-y) 6312960000000000000 15311966316400000000 10837173383544000000 990287817888000000 157381434698078125)
          (chart y (21/25-y) 682240000000000000 1678110052851359375 1231375796626078125 157381434698078125 45441825162345758)
        /1057603802061864960 := by
    unfold low high chart
    ring
  rw [← sub_nonneg,e]
  refine div_nonneg ?_ (by norm_num)
  apply chart_nn hx (sub_nonneg.mpr kx) <;>
    apply chart_nn hy (sub_nonneg.mpr ky) <;> norm_num

end ParityNoise.Box

end

/-! Multiplication of two nonlinear responses has extra room even at the
edge of the strip. A flat factor was already handled by Phase.fixed. -/
noncomputable section
namespace ParityNoise
variable {u h x y d e a b z D : ℝ}

lemma box_drift (s : Small h) (p : |x| ≤ 1) (q : |z| ≤ 1)
    (a : |z-x| ≤ 1/250000) (r : |D| ≤ h*(W x-1/20000)) :
    |D| ≤ step h*W z := by
  apply r.trans (le_trans _ (s.finish z))
  apply mul_le_mul_of_nonneg_left _ s.lo
  linarith only [(abs_le.mp (W_lip q p)).1,a,s.square]

lemma Phase.scaled (w : Window u) (s : Small h) (c : Phase u h x d) (p : |a| ≤ u) :
    |a*d| ≤ h*Box.high (63/64*|x|) := by
  have e : |a*d| ≤ |u*d| := by
    rw [abs_mul,abs_mul,abs_of_pos w.pos]
    exact mul_le_mul_of_nonneg_right p (abs_nonneg _)
  have j : |63/64*x| = 63/64*|x| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<63/64)]
  rw [← j,Box.high_abs]
  exact (e.trans c.paid).trans (mul_le_mul_of_nonneg_left (Box.paid w x) s.lo)

lemma Phase.parity (w : Window u) (s : Small h) (c : Phase u h x d) (f : Phase u h y e)
    (p : |a| ≤ u) : Phase u (step h) (a*(x*y+d*e)) (a*(x*e+y*d)) := by
  have e₀ := c.drift w s f
  have l : |x*y| ≤ 1 := abs_prod₁ c.unit f.unit
  have k : |x*y+d*e| ≤ 21/25 :=
    (abs_add_le _ _).trans (by linarith only [e₀,abs_prod c.core f.core])
  have a₀ := p.trans w.hi
  apply tight w s.next (abs_prod₁ a₀ k)
  apply le_trans _ (mul_le_mul_of_nonneg_left (W_shrink a₀) s.next.lo)
  apply box_drift s l (k.trans (by norm_num)) (by simpa only [add_sub_cancel_left] using e₀)
  have g := Box.parity (abs_nonneg x) c.core (abs_nonneg y) f.core
  have b : Box.low (|x| * |y|) ≤ W (x*y) := by
    rw [← abs_mul]
    exact (Box.bottom _).trans (W_mono (by rw [abs_abs]))
  rw [show a*(x*e+y*d) = x*(a*e)+y*(a*d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul y]
  have i := mul_le_mul_of_nonneg_left (f.scaled w s p) (abs_nonneg x)
  have j := mul_le_mul_of_nonneg_left (c.scaled w s p) (abs_nonneg y)
  linarith only [i,j,mul_le_mul_of_nonneg_left g s.lo,mul_le_mul_of_nonneg_left b s.lo,s.lo]

end ParityNoise

end
