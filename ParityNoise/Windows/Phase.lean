import ParityNoise.Windows.TiltedWindow
import ParityNoise.Bounds.Contact
import ParityNoise.Bounds.Collapse

/-! Away from the unique contact, a common first-order surplus pays
for the drift of both endpoints. -/
noncomputable section
namespace ParityNoise
variable {u h x y d e a b X Y : ℝ}

def meetMid (a x y d e : ℝ) := both a x y - a*d*e/2
def meetChange (a x y d e : ℝ) := a/2*((1-y)*d + (1-x)*e)
def EnoughGap (b x y X Y : ℝ) :=
  b/2*((1-y)*X+(1-x)*Y) + 1/20000 ≤ W (both b x y)

lemma Box.gives (g : 1/10000 ≤ residual b x y X Y) : EnoughGap b x y X Y := by
  unfold residual rho at g
  unfold EnoughGap both
  linarith only [g,bottom (b*(1+x+y-x*y)/2)]

lemma meetMid_bound (w : Window u) (s : Small h) (c : Phase u h x d) (f : Phase u h y e)
    (a : ℝ) : |meetMid a x y d e| ≤ |a| := by
  have l := c.bounded w s
  have r := f.bounded w s
  have j := both_bound (r:=a) ((abs_add_le _ _).trans l) ((abs_add_le _ _).trans r)
  have k := both_bound (r:=a) ((abs_sub _ _).trans l) ((abs_sub _ _).trans r)
  rw [show meetMid a x y d e = (both a (x+d) (y+e)+both a (x-d) (y-e))/2 by
    unfold meetMid both; ring]
  exact half_bound j k

lemma slack (w : Window u) (s : Small h) (c : Phase u h x d) (f : Phase u h y e)
    (pa : 0 ≤ a) (ra : a ≤ b) (rb : b ≤ 1)
    (d₀ : |d| ≤ h*X) (e₀ : |e| ≤ h*Y) (g : EnoughGap b x y X Y) :
    |meetChange a x y d e| ≤ step h*W (meetMid a x y d e) := by
  have p : |a| ≤ 1 := by rw [abs_of_nonneg pa]; exact ra.trans rb
  have r : |meetMid a x y d e - both a x y| ≤ 1/250000 := by
    rw [meetMid,sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      mul_assoc]
    linarith only [abs_prod₁ p (c.drift w s f)]
  apply box_drift s ((both_bound c.unit f.unit).trans p)
    ((meetMid_bound w s c f a).trans p) r
  have i : W (both b x y) ≤ W (both a x y) := by
    apply W_mono
    unfold both
    rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_nonneg pa,abs_of_nonneg (pa.trans ra)]
    gcongr
  have j : 0 ≤ 1-y := sub_nonneg.mpr (abs_le.mp f.unit).2
  have k : 0 ≤ 1-x := sub_nonneg.mpr (abs_le.mp c.unit).2
  unfold meetChange
  rw [abs_mul,abs_of_nonneg (show 0 ≤ a/2 by linarith)]
  apply (mul_le_mul (show a/2 ≤ b/2 by linarith) (abs_add_le _ _) (abs_nonneg _)
    (show 0 ≤ b/2 by linarith)).trans
  rw [abs_mul,abs_mul (1-x),abs_of_nonneg j,abs_of_nonneg k]
  have v := add_le_add (mul_le_mul_of_nonneg_left d₀ j) (mul_le_mul_of_nonneg_left e₀ k)
  unfold EnoughGap at g
  linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ b/2 by linarith),
    mul_le_mul_of_nonneg_left g s.lo,mul_le_mul_of_nonneg_left i s.lo]

end ParityNoise

end

/-! Exact polynomial certificate on a closed rational box. -/
noncomputable section
namespace ParityNoise.Box
set_option maxHeartbeats 5000000 in
lemma lower {x y : ℝ}
    (hx : 0 ≤ x) (kx : x ≤ 21/50) (hy : 0 ≤ y) (ky : y ≤ 21/50) :
    1/10000 ≤ residual (837/1000) (-x) (-y) (high x) (high y) + 9/100*rho (-x) (-y) := by
  have e :
      residual (837/1000) (-x) (-y) (high x) (high y) + 9/100*rho (-x) (-y) - 1/10000 =
        chart x (21/50-x)
          (chart y (21/50-y) 31071978455898437500000000 99583065705184375000000000 123422379531010406250000000 73014763313249023750000000 18941522489489858443750000)
          (chart y (21/50-y) 99583065705184375000000000 290994239189063875000000000 321469619703252000000000000 171344216369077792450000000 44906438251948216010500000)
          (chart y (21/50-y) 123422379531010406250000000 321469619703252000000000000 294296267077290108675000000 123251763036824077200000000 32766275443462989458865000)
          (chart y (21/50-y) 73014763313249023750000000 171344216369077792450000000 123251763036824077200000000 28552383337994570619820000 7627709756276693187212200)
          (chart y (21/50-y) 18941522489489858443750000 44906438251948216010500000 32766275443462989458865000 7627709756276693187212200 1841001213470549324021431)
        /336203194320000000000000 := by
    unfold residual rho low high chart
    ring
  rw [← sub_nonneg,e]
  refine div_nonneg ?_ (by norm_num)
  apply chart_nn hx (sub_nonneg.mpr kx) <;>
    apply chart_nn hy (sub_nonneg.mpr ky) <;> norm_num


set_option maxHeartbeats 5000000 in
lemma cross {x y : ℝ}
    (hx : 0 ≤ x) (kx : x ≤ 21/50) (hy : 21/50 ≤ y) (ky : y ≤ 21/25) :
    1/10000 ≤ residual (837/1000) (-x) (-y) (high x) (high y) + 9/100*rho (-x) (-y) := by
  have e :
      residual (837/1000) (-x) (-y) (high x) (high y) + 9/100*rho (-x) (-y) - 1/10000 =
        chart x (21/50-x)
          (chart (y-21/50) (21/25-y) 18941522489489858443750000 78517416602669843800000000 139930339399272866400000000 124058012323544435200000000 44541618495416857600000000)
          (chart (y-21/50) (21/25-y) 44906438251948216010500000 187907289646507935634000000 371158839535542429552000000 375759667257353527936000000 151222347218613741568000000)
          (chart (y-21/50) (21/25-y) 32766275443462989458865000 138878440510879838470920000 341176299499457392487760000 425215106354835170983680000 195914511234482054691840000)
          (chart (y-21/50) (21/25-y) 7627709756276693187212200 32469294712218974877877600 135002497159497289974172800 223120947923137850902950400 116957672118860273686835200)
          (chart (y-21/50) (21/25-y) 1841001213470549324021431 7100299951487701404959248 31184046029096014112106144 53538185277641001947099392 28628089124760627944855296)
        /336203194320000000000000 := by
    unfold residual rho low high chart
    ring
  rw [← sub_nonneg,e]
  refine div_nonneg ?_ (by norm_num)
  apply chart_nn hx (sub_nonneg.mpr kx) <;>
    apply chart_nn (sub_nonneg.mpr hy) (sub_nonneg.mpr ky) <;> norm_num


set_option maxHeartbeats 5000000 in
lemma upper {x y : ℝ}
    (hx : 21/50 ≤ x) (kx : x ≤ 21/25) (hy : 21/50 ≤ y) (ky : y ≤ 21/25) :
    1/10000 ≤ residual (837/1000) (-x) (-y) (high x) (high y) + 9/100*rho (-x) (-y) := by
  have e :
      residual (837/1000) (-x) (-y) (high x) (high y) + 9/100*rho (-x) (-y) - 1/10000 =
        chart (x-21/50) (21/25-x)
          (chart (y-21/50) (21/25-y) 1841001213470549324021431 7100299951487701404959248 31184046029096014112106144 53538185277641001947099392 28628089124760627944855296)
          (chart (y-21/50) (21/25-y) 7100299951487701404959248 24333104899682636361796384 114469871073270822922676352 205184534297990164673844736 112067040879224749872007168)
          (chart (y-21/50) (21/25-y) 31184046029096014112106144 114469871073270822922676352 279578421240777991333270656 371405865479392112296363008 181242617515575483247355904)
          (chart (y-21/50) (21/25-y) 53538185277641001947099392 205184534297990164673844736 371405865479392112296363008 360871311968845007470495744 145042484285331287192707072)
          (chart (y-21/50) (21/25-y) 28628089124760627944855296 112067040879224749872007168 181242617515575483247355904 145042484285331287192707072 48143018041405450854363136)
        /336203194320000000000000 := by
    unfold residual rho low high chart
    ring
  rw [← sub_nonneg,e]
  refine div_nonneg ?_ (by norm_num)
  apply chart_nn (sub_nonneg.mpr hx) (sub_nonneg.mpr kx) <;>
    apply chart_nn (sub_nonneg.mpr hy) (sub_nonneg.mpr ky) <;> norm_num

end ParityNoise.Box

end

/-! The sign-dependent estimates. On the negative output side a linear
multiple of the noiseless gate vanishes at the dividing curve. -/
noncomputable section
namespace ParityNoise
variable {u h x y d e a : ℝ}

private lemma boxes (p : 0 ≤ x) (b : x ≤ 21/25) (q : 0 ≤ y) (c : y ≤ 21/25) :
    1/10000 ≤ Box.residual (837/1000) (-x) (-y) (Box.high x) (Box.high y) +
      9/100*Box.rho (-x) (-y) := by
  rcases le_total x (21/50) with i|i <;> rcases le_total y (21/50) with j|j
  · exact Box.lower p i q j
  · exact Box.cross p i j c
  · have r := Box.cross q j i b
    unfold Box.residual Box.rho at *
    convert r using 1
    ring
  · exact Box.upper i b j c

private lemma sign_left (_p : |x| ≤ 21/25) (q : |y| ≤ 21/25)
    (r : Box.rho x y ≤ 1/250000) : x ≤ 0 := by
  by_contra! h
  unfold Box.rho at r
  linarith only [r,(abs_le.mp q).1,mul_nonneg h.le (show 0 ≤ 1-y by linarith [(abs_le.mp q).2])]

lemma negative_gap (p : |x| ≤ 21/25) (q : |y| ≤ 21/25)
    (r : Box.rho x y ≤ 1/250000) :
    x ≤ 0 ∧ y ≤ 0 ∧ EnoughGap (837/1000) x y (Box.high (-x)) (Box.high (-y)) := by
  have i := sign_left p q r
  have j := sign_left q p (by unfold Box.rho at *; linarith only [r])
  refine ⟨i,j,?_⟩
  have g := boxes (neg_nonneg.mpr i) (by linarith [(abs_le.mp p).1])
    (neg_nonneg.mpr j) (by linarith [(abs_le.mp q).1])
  rw [neg_neg,neg_neg] at g
  unfold Box.residual Box.rho at g
  unfold Box.rho at r
  unfold EnoughGap both
  linarith only [r,g,Box.bottom (837/1000*(1+x+y-x*y)/2)]

lemma Phase.nonpositive (w : Window u) (s : Small h) (c : Phase u h x d)
    (f : Phase u h y e) (pa : 0 < a) (z : a ≤ 837/1000)
    (l : meetMid a x y d e ≤ 0) :
    |meetChange a x y d e| ≤ step h*W (meetMid a x y d e) := by
  have p : Box.rho x y ≤ d*e := by
    apply le_of_mul_le_mul_left _ pa
    unfold meetMid both at l
    unfold Box.rho
    linarith only [l]
  obtain ⟨i,j,k⟩ := negative_gap c.core f.core (p.trans
    ((le_abs_self _).trans (c.drift w s f)))
  exact slack w s c f pa.le z (by norm_num) (c.high s i) (f.high s j) k

private lemma one_side (w : Window u) (s : Small h) (c : Phase u h x d)
    (f : Phase u h y e) (pa : 0 ≤ a) (z : a ≤ R) (p : 0 ≤ x) :
    |meetChange a x y d e| ≤ step h*W (meetMid a x y d e) := by
  have u₀ : a ≤ 823/1000 := by unfold R at z; linarith [root_bounds.2]
  have k := (abs_le.mp c.core).2
  rcases le_total 0 y with i|i
  · exact slack w s c f pa u₀ (by norm_num) (c.raised w s) (f.raised w s)
      (Box.gives (Box.positive p k i (abs_le.mp f.core).2))
  · have b := Box.mixed p k (neg_nonneg.mpr i) (by linarith [(abs_le.mp f.core).1])
    rw [neg_neg] at b
    exact slack w s c f pa u₀ (by norm_num) (c.raised w s) (f.high s i) (Box.gives b)

lemma Phase.ordinary (w : Window u) (s : Small h) (c : Phase u h x d)
    (f : Phase u h y e) (pa : 0 ≤ a) (z : a ≤ R) :
    |meetChange a x y d e| ≤ step h*W (meetMid a x y d e) := by
  rcases le_total 0 x with i|i
  · exact one_side w s c f pa z i
  rcases le_total 0 y with j|j
  · rw [show meetChange a x y d e = meetChange a y x e d by unfold meetChange; ring,
        show meetMid a x y d e = meetMid a y x e d by unfold meetMid both; ring]
    exact one_side w s f c pa z j
  by_cases k : |x| ≤ R ∧ |y| ≤ R
  · exact (meet_transfer s ⟨k.1,c.neg i⟩ ⟨k.2,f.neg j⟩
      (show |a| ≤ R by rwa [abs_of_nonneg pa])).width
  apply slack w s c f pa z R_lt.le (c.neg i) (f.neg j)
  have g : 1/10 ≤ (x+center)^2 + (y+center)^2 := by
    rw [abs_of_nonpos i,abs_of_nonpos j] at k
    by_cases k₀ : -x ≤ R
    · have l : y+center ≤ -1/2 := by
        have : ¬ -y ≤ R := fun hy => k ⟨k₀,hy⟩
        linarith [center_bounds.2,R_lo]
      nlinarith only [l,sq_nonneg (y+center+1/2),sq_nonneg (x+center)]
    · have l : x+center ≤ -1/2 := by linarith [center_bounds.2,R_lo]
      nlinarith only [l,sq_nonneg (x+center+1/2),sq_nonneg (y+center)]
  unfold EnoughGap
  linarith only [meet_gap c.unit f.unit,g]

lemma Phase.meet (w : Window u) (s : Small h) (c : Phase u h x d)
    (f : Phase u h y e) (p : tilted u .meet a) :
    Phase u (step h) (meetMid a x y d e) (meetChange a x y d e) := by
  have j := c.ordinary w s f (mul_nonneg w.pos.le p.1) p.2.2
  have core := (meetMid_bound w s c f a).trans (w.limit p)
  refine ⟨core,?_,?_⟩
  · rw [show u*meetChange a x y d e = meetChange (u*a) x y d e by unfold meetChange; ring,
        show u*meetMid a x y d e = meetMid (u*a) x y d e by unfold meetMid both; ring]
    exact j
  intro l
  rcases (show 0 ≤ a from p.1).eq_or_lt with a₀|a₀
  · rw [show meetChange a x y d e = 0 by rw [← a₀]; unfold meetChange; ring,abs_zero]
    exact mul_nonneg s.next.lo (Box.nonneg core)
  exact c.nonpositive w s f a₀ (w.cap p) l

end ParityNoise

end

/-! Charged and uncharged operations in endpoint coordinates. -/
noncomputable section
namespace ParityNoise
def Paired (u h x y : ℝ) := Phase u h ((x+y)/2) ((x-y)/2)
namespace Paired
variable {u h x y z v a : ℝ}

lemma eq (w : Window u) (s : Small h) (p : |x| ≤ 21/25) : Paired u h x x := by
  unfold Paired
  rw [show (x+x)/2=x by ring,sub_self,zero_div]
  exact Phase.eq w s p

lemma bound (w : Window u) (s : Small h) (c : Paired u h x y) : |x-y| ≤ 4*h := by
  have j := Phase.narrow w s c
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at j
  linarith only [j]

lemma flat (w : Window u) (s : Small h) (c : Paired u h x y)
    (b : |z| ≤ 1) (e : |a| ≤ u) : Paired u h (a*(z*x)) (a*(z*y)) := by
  have l : |a*z| ≤ u := by rw [mul_comm]; exact abs_prod₁ b e
  unfold Paired at *
  convert Phase.fixed w s c l using 1 <;> ring

lemma mul (w : Window u) (s : Small h) (c : Paired u h x y) (j : Paired u h z v)
    (e : |a| ≤ u) : Paired u (step h) (a*(x*z)) (a*(y*v)) := by
  unfold Paired at *
  convert Phase.parity w s c j e using 1 <;> ring

lemma meet (w : Window u) (s : Small h) (c : Paired u h x y) (j : Paired u h z v)
    (e : tilted u .meet a) : Paired u (step h) (both a x z) (both a y v) := by
  unfold Paired at *
  convert Phase.meet w s c j e using 1 <;> simp only [meetMid,meetChange,both] <;> ring

lemma left (w : Window u) (s : Small h) (p : |x| ≤ 1) (c : Paired u h z v)
    (e : tilted u .meet a) : Paired u (step h) (both a x z) (both a x v) := by
  unfold Paired at *
  convert Phase.raw w s p c e using 1 <;> unfold both <;> ring

lemma right (w : Window u) (s : Small h) (c : Paired u h z v) (p : |x| ≤ 1)
    (e : tilted u .meet a) : Paired u (step h) (both a z x) (both a v x) := by
  rw [show both a z x = both a x z by unfold both; ring,
      show both a v x = both a x v by unfold both; ring]
  exact left w s p c e

end Paired
end ParityNoise

end

/-! Interpolate only across nonlinear subtrees, charging a level when
there is an AND or when both arguments of XOR are nonlinear. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {s t u : ℝ}

private lemma pair_start (w : Window u) {b : ℝ} (hb : |b| ≤ 21/25)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (d : |s-t| ≤ 1/2000) :
    Paired u (radius 0) (s*b) (t*b) := by
  have r := half_bound (abs_prod₁ hs hb) (abs_prod₁ ht hb)
  apply Phase.tight w (radius_small 0) r
  rw [← sub_mul, abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num),radius]
  linarith only [abs_prod d hb,Box.floor r]

namespace Formula
variable {p : Formula n}

lemma core_tilt (w : Window u) {f : Formula n} (hf : f.Legal (tilted u)) (h : f.flat = false)
    (x : Bits n) : |f.eval x| ≤ 21/25 := by
  induction f with
  | bit | lit => contradiction
  | node k a f g ih jh =>
    obtain ⟨ha,hf,hg⟩ := hf
    have b := w.valid
    have u := eval_bound b hf x
    have v := eval_bound b hg x
    cases k with
    | meet => exact (both_bound u v).trans (w.limit ha)
    | parity =>
      apply abs_prod₁ (show |a| ≤ 1 from w.valid _ _ ha)
      by_cases p : g.flat = false
      · exact abs_prod₁ u (jh hg p)
      have q : f.flat = false := by
        simpa [flat, Bool.eq_true_of_not_eq_false p] using h
      rw [mul_comm]
      exact abs_prod₁ v (ih hf q)

lemma tilt_close (w : Window u) (hp : p.Legal (tilted u)) (core : p.flat = false)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (d : |s-t| ≤ 1/2000)
    (x : Bits n) (k : ℕ) : Paired u (radius k) (p.cut k s x) (p.cut k t x) := by
  have H := w.valid
  induction p generalizing k with
  | bit | lit => contradiction
  | node op a f g ih jh =>
    have base := pair_start w (core_tilt w hp core x) hs ht d
    obtain ⟨ha,hf,hg⟩ := hp
    have F := eval_bound H hf x
    have G := eval_bound H hg x
    cases op with
    | meet =>
      cases k with
      | zero => rw [cut_meet_zero,cut_meet_zero]; exact base
      | succ i =>
        rw [cut_meet,cut_meet,radius]
        have h := radius_small i
        cases l : f.flat <;> cases r : g.flat
        · exact Paired.meet w h (ih hf l i) (jh hg r i) ha
        · rw [cut_flat r,cut_flat r]
          exact Paired.right w h (ih hf l i) G ha
        · rw [cut_flat l,cut_flat l]
          exact Paired.left w h F (jh hg r i) ha
        · rw [cut_flat r,cut_flat r,cut_flat l,cut_flat l]
          exact Paired.eq w h.next ((both_bound F G).trans (w.limit ha))
    | parity =>
      change |a| ≤ u at ha
      cases l : f.flat <;> cases r : g.flat
      · cases k with
        | zero =>
          rw [cut_parity_zero _ _ _ _ _ l r,cut_parity_zero _ _ _ _ _ l r]
          exact base
        | succ i =>
          rw [cut_parity _ _ _ _ _ _ l r,cut_parity _ _ _ _ _ _ l r,radius]
          exact Paired.mul w (radius_small i) (ih hf l i) (jh hg r i) ha
      · rw [cut_free _ _ _ _ _ _ (.inr r),cut_free _ _ _ _ _ _ (.inr r),
          cut_flat r,cut_flat r,mul_comm (f.cut k s x),mul_comm (f.cut k t x)]
        exact Paired.flat w (radius_small k) (ih hf l k) G ha
      · rw [cut_free _ _ _ _ _ _ (.inl l),cut_free _ _ _ _ _ _ (.inl l),
          cut_flat l,cut_flat l]
        exact Paired.flat w (radius_small k) (jh hg r k) F ha
      · simp [flat,l,r] at core

theorem tilt_error (w : Window u) (hp : p.Legal (tilted u)) (k : ℕ) (x : Bits n) :
    |p.eval x - p.cut k 0 x| ≤ 2*errorAt k := by
  cases c : p.flat with
  | true =>
    rw [cut_flat c,sub_self,abs_zero]
    linarith [error_nonneg k]
  | false =>
    have h := accumulate (fun s => p.cut k s x) (4*radius k)
      (fun _ _ hs ht d => Paired.bound w (radius_small k) (tilt_close w hp c hs ht d x k))
      2000 le_rfl
    norm_num [cut_full] at h
    unfold errorAt
    linarith only [h]

end Formula
end ParityNoise

end
