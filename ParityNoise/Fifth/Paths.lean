import ParityNoise.Fifth.Existence
import ParityNoise.Fifth.Critical
import ParityNoise.Fifth.Entropy
import Mathlib.Analysis.Calculus.MeanValue

/-! Simulate less informative gates by a public choice between using
the stronger gate and returning a fresh fair literal. -/
noncomputable section
namespace ParityNoise.Five
variable {n : ℕ} {t a : ℝ} {v w : Signal n}

def upTo (t : ℝ) : Basis
  | .meet, s => 0 ≤ s ∧ s ≤ 1
  | .parity, s => 0 ≤ s ∧ s ≤ t

lemma Law.fade (j : Inside a) (z : Law t n v) :
    Law t n (fun x => (1-a)/2+a*v x) := by
  convert z.combine (Law.constant t n (p:=1/2) (by constructor <;> norm_num)) j using 1
  funext x
  ring

lemma Law.zoom (a₀ : 0 ≤ a) (a₁ : a ≤ t) (p : 0 < t)
    (f : Law t n v) (g : Law t n w) : Law t n (fun x => gate a (v x) (w x)) := by
  have i : Inside (a/t) := ⟨div_nonneg a₀ p.le,(div_le_one p).mpr a₁⟩
  convert Law.fade i (f.parity g) using 1
  funext x
  unfold gate
  field_simp
  ring

lemma simulate_tree (p : 0 < t) {f : Formula n} (a : f.Legal (upTo t)) :
    Law t n f.prob := by
  induction f with
  | bit | lit => exact Law.single trivial
  | node op s f g ih jh =>
    obtain ⟨i,j,k⟩ := a
    cases op
    · convert Law.fade (show Inside s from i) ((ih j).product (jh k)) using 1
      funext x
      simp only [Formula.prob,Formula.eval,Kind.val,both]
      ring
    · convert (ih j).zoom i.1 i.2 p (jh k) using 1
      funext x
      exact prob_xor _ _ _ _

lemma simulate_mixed (p : 0 < t) (j : Mixed (upTo t) n v) :
    Law t n (fun x => scale (v x)) := by
  induction j with
  | point e =>
    obtain ⟨f,h,rfl⟩ := e
    exact simulate_tree p h
  | join a b _ _ i k =>
    convert i.combine k ⟨a,b⟩ using 1
    funext x
    unfold scale mix
    ring

lemma into_ceiling {r u : ℝ} (l : 0 ≤ r) (b : r ≤ 1) (q : 0 ≤ u) (p : u ≤ t) :
    ∀ k s, pair r u k s → upTo t k s := by
  intro k s i
  rw [show s = k.coeff r u from i]
  cases k
  · exact ⟨l,b⟩
  · exact ⟨q,p⟩

end ParityNoise.Five

end

/-! Product closure, straight paths, and small pairs. -/
noncomputable section
namespace ParityNoise.Five
variable {x y u v t M e : ℝ}

def Core (z : ℝ) := 1/8 ≤ z ∧ z ≤ 7/8
lemma Core.inside (a : Core x) : Inside x :=
  ⟨by linarith [a.1],by linarith [a.2]⟩

lemma Core.line (a : Core x) (b : Core y) (i : Inside u) :
    Core ((1-u)*x+u*y) := by
  have p := sub_nonneg.mpr i.2
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left a.1 p,mul_le_mul_of_nonneg_left b.1 i.1],
    by linarith only [mul_le_mul_of_nonneg_left a.2 p,mul_le_mul_of_nonneg_left b.2 i.1]⟩

lemma Arc.short (h : Critical t) (m : 0 ≤ M) (a : Core x) (b : Core y)
    (s : |y-x| ≤ M/12) : Arc t M x y := by
  refine ⟨Curve.line a.inside b.inside,?_⟩
  intro z i
  have v := a.line b i
  have u := mul_le_mul_of_nonneg_left (h.interior v.1 v.2) m
  simp only [Curve.line]
  linarith only [u,s]

lemma Arc.grow (h : Critical t) (a : Arc t M x y) (l : M ≤ v) : Arc t v x y := by
  obtain ⟨p,b⟩ := a
  refine ⟨p,?_⟩
  intro z i
  have g := p.ok z i
  exact (b _ i).trans (add_le_add (mul_le_mul_of_nonneg_right l (h.nonneg g.1 g.2)) le_rfl)

lemma Arc.constant (h : Critical t) (m : 0 ≤ M) (a : Inside x) : Arc t M x x := by
  refine ⟨Curve.line a a,?_⟩
  intro z i
  have b := shrink_mix a a i
  simpa only [Curve.line,sub_self,abs_zero,add_zero] using mul_nonneg m (h.nonneg b.1 b.2)

lemma Arc.product (h : Critical t) (m : 0 ≤ M) (a : Arc t M x y) (b : Arc t M u v) :
    Arc t M (x*u) (y*v) := by
  obtain ⟨p,c⟩ := a
  obtain ⟨q,d⟩ := b
  refine ⟨p.prod q,?_⟩
  intro z i
  have l := (p.ok z i).1
  have r := (q.ok z i).1
  simp only [Curve.prod]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (p.f z),abs_of_nonneg l,abs_of_nonneg r]
  linarith only [mul_le_mul_of_nonneg_right (c z i) r,mul_le_mul_of_nonneg_left (d z i) l,
    mul_le_mul_of_nonneg_left (h.product l r) m]

lemma CompactPair.product (h : Critical t) (m : 0 ≤ M)
    (X : Inside x) (Y : Inside y) (U : Inside u) (V : Inside v)
    (a : CompactPair t M e x y) (b : CompactPair t M e u v) :
    CompactPair t M e (x*u) (y*v) := by
  rcases a with i|i
  · rcases b with j|j
    · exact .inl (Arc.product h m i j)
    · exact .inr ⟨(mul_le_of_le_one_left U.1 X.2).trans j.1,
        (mul_le_of_le_one_left V.1 Y.2).trans j.2⟩
  exact .inr ⟨(mul_le_of_le_one_right X.1 U.2).trans i.1,
    (mul_le_of_le_one_right Y.1 V.2).trans i.2⟩

lemma CompactPair.path (h : Critical t) (m : 0 ≤ M) (g : 0 ≤ e)
    (X : Inside x) (Y : Inside y) (a : CompactPair t M e x y) :
    ∃ p : Curve x y, Speed p t M e := by
  rcases a with ⟨p,c⟩|i
  · exact ⟨p,fun z j => (c z j).trans (add_le_add le_rfl g)⟩
  refine ⟨Curve.line X Y,?_⟩
  intro z j
  have f := shrink_mix X Y j
  have b : |y-x| ≤ e := by
    rw [abs_le]
    constructor <;> linarith [X.1,Y.1,i.1,i.2]
  exact b.trans (le_add_of_nonneg_left (mul_nonneg m (h.nonneg f.1 f.2)))

end ParityNoise.Five

end

/-! Two affine supporting expressions and concavity on the positive
axis. No differentiability at the change of face is needed. -/
noncomputable section
namespace ParityNoise.Five
open Real
variable {t x y p c : ℝ}

lemma plane_mix (hc : c ≤ 1) (l : 0 ≤ x) (u : 0 ≤ y)
    (i : 0 ≤ p) (j : p ≤ 1) (z : 0 < p*x+(1-p)*y) (t : ℝ) (k : ℕ) :
    p*plane t c k x + (1-p)*plane t c k y ≤ plane t c k (p*x+(1-p)*y) := by
  unfold plane
  linarith only [mul_le_mul_of_nonneg_left (ent_mixture l u i j z) (sub_nonneg.mpr hc)]

namespace Critical
variable (h : Critical t)
include h

lemma tile_mix (l : 0 ≤ x) (u : 0 ≤ y) (i : 0 ≤ p) (j : p ≤ 1)
    (z : 0 < p*x+(1-p)*y) (k : ℕ) :
    p*tile t k x + (1-p)*tile t k y ≤ tile t k (p*x+(1-p)*y) := by
  unfold tile
  apply le_min
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) i)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr j))).trans
      (plane_mix (by linarith [h.coeff.2]) l u i j z _ _)
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) i)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr j))).trans
      (plane_mix (by norm_num) l u i j z _ _)

lemma high_face (p : 0 < x) (q : x ≤ point t) :
    tile t 1 x = plane t (A t) 1 x := by
  have l := log_le_log p q
  have f : ell t*x ≤ ent x := by unfold ell ent; linarith only [mul_le_mul_of_nonneg_right l p.le]
  apply min_eq_left
  unfold plane
  rw [Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ A t by linarith [h.coeff.1]),f]

lemma low_face (q : point t ≤ x) :
    tile t 1 x = plane t (-1/40) 1 x := by
  have l := log_le_log h.point_pos q
  have f : ent x ≤ ell t*x := by
    unfold ell ent
    linarith only [mul_le_mul_of_nonneg_right l (h.point_pos.le.trans q)]
  apply min_eq_right
  unfold plane
  rw [Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ A t by linarith [h.coeff.1]),f]

lemma middle_face : 332/1000 ≤ tile t 1 (1/2) := by
  rw [h.high_face (by norm_num) (by linarith [h.point_bounds.1])]
  have l : 6931/10000/2 ≤ ent (1/2) := by
    unfold ent
    rw [one_div,log_inv]
    linarith only [ln_two.1]
  have a := mul_le_mul_of_nonneg_left l (show 0 ≤ 1-A t by linarith [h.coeff.2])
  have b := mul_le_mul_of_nonneg_left h.log_box.1 (show 0 ≤ A t by linarith [h.coeff.1])
  unfold plane
  rw [Nat.cast_one]
  linarith only [a,b,h.coeff.2]

lemma edge_face : 119/1000 ≤ tile t 1 ((1+t)/2) := by
  have p := h.point_pos
  have e : (1+t)/2 = point t*(6/5) := by unfold point; ring
  rw [e,h.low_face (by linarith only [p])]
  have b := mul_le_mul_of_nonneg_left ln_six p.le
  have d := mul_le_mul_of_nonneg_left h.log_box.1 p.le
  unfold plane ent
  rw [Nat.cast_one,log_mul p.ne' (by norm_num : (6:ℝ)/5 ≠ 0)]
  unfold ell at *
  linarith only [b,d,h.point_bounds.1]

end Critical
end ParityNoise.Five

end

/-! Two one-sided second-order estimates, with exact tangency at one. -/
noncomputable section
namespace ParityNoise.Five
open Set Real

private lemma diff {x : ℝ} (a : 0 < x) : HasDerivAt phi (log x) x := by
  have h := (((hasDerivAt_id' x).mul (Real.hasDerivAt_log a.ne')).sub
    (hasDerivAt_id' x)).add_const 1
  convert h using 1
  simp [a.ne']

private lemma decreasing :
    AntitoneOn (fun x : ℝ => phi x - (x-1)^2/2) (Ioi 0) := by
  have f (x : ℝ) (h : 0 < x) : HasDerivAt (fun z => phi z - (z-1)^2/2)
      (log x-(x-1)) x := by
    convert (diff h).sub ((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 2) using 1
    norm_num
  intro a ha b _ l
  change 0 < a at ha
  exact image_le_of_deriv_right_le_deriv_boundary
    (f:=fun z => phi z - (z-1)^2/2) (f':=fun z => log z-(z-1))
    (B:=fun _ => phi a-(a-1)^2/2) (B':=fun _ => 0) (a:=a) (b:=b)
    (fun x hx => (f x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (f x (ha.trans_le hx.1)).hasDerivWithinAt) le_rfl continuousOn_const
    (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt)
    (fun x hx => sub_nonpos.mpr (log_le_sub_one_of_pos (ha.trans_le hx.1))) ⟨l,le_rfl⟩

private lemma increasing :
    MonotoneOn (fun x : ℝ => x*phi x - (x-1)^2/2) (Ioi 0) := by
  have f (x : ℝ) (h : 0 < x) : HasDerivAt (fun z => z*phi z - (z-1)^2/2)
      (2*phi x) x := by
    convert ((hasDerivAt_id' x).mul (diff h)).sub
      ((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 2) using 1
    norm_num [phi]
    ring
  intro a ha b _ l
  change 0 < a at ha
  exact image_le_of_deriv_right_le_deriv_boundary
    (B:=fun z => z*phi z - (z-1)^2/2) (B':=fun z => 2*phi z)
    (f:=fun _ => a*phi a-(a-1)^2/2) (f':=fun _ => 0) (a:=a) (b:=b)
    continuousOn_const (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt) le_rfl
    (fun x hx => (f x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (f x (ha.trans_le hx.1)).hasDerivWithinAt)
    (fun x hx => mul_nonneg (by norm_num) (phi_nonneg (ha.trans_le hx.1))) ⟨l,le_rfl⟩

lemma phi_left {x : ℝ} (h : 0 < x) (l : x ≤ 1) :
    (x-1)^2/2 ≤ phi x ∧ x*phi x ≤ (x-1)^2/2 := by
  have p := decreasing h (show (0:ℝ) < 1 by norm_num) l
  have q := increasing h (show (0:ℝ) < 1 by norm_num) l
  norm_num [show phi 1 = 0 by norm_num [phi]] at p q
  constructor <;> linarith

lemma phi_right {x : ℝ} (l : 1 ≤ x) :
    phi x ≤ (x-1)^2/2 ∧ (x-1)^2/2 ≤ x*phi x := by
  have p := decreasing (show (0:ℝ) < 1 by norm_num) (show 0 < x by linarith) l
  have q := increasing (show (0:ℝ) < 1 by norm_num) (show 0 < x by linarith) l
  norm_num [show phi 1 = 0 by norm_num [phi]] at p q
  constructor <;> linarith

end ParityNoise.Five

end

/-! Entropy envelopes used away from the pivotal inverter. -/
noncomputable section
namespace ParityNoise.Five
open Real
variable {x y a b : ℝ}

lemma entropy_chord (p : 0 ≤ a) (l : a ≤ x) (u : x ≤ b) (_e : a < b) (g : 0 < x) :
    (b-x)*ent a + (x-a)*ent b ≤ (b-a)*ent x := by
  have i := mul_le_mul_of_nonneg_left (tangent_at p g) (sub_nonneg.mpr u)
  have j := mul_le_mul_of_nonneg_left (tangent_at (p.trans (l.trans u)) g) (sub_nonneg.mpr l)
  unfold ent at *
  linarith only [i,j]

lemma half_lower (l : 1/4 ≤ x) (u : x ≤ 1/2) : 6931/20000 ≤ ent x := by
  have a := entropy_chord (by norm_num) l u (by norm_num) (by linarith)
  have b : ent (1/2) = log 2/2 := by unfold ent; rw [one_div,log_inv]; ring
  have c : ent (1/4) = log 2/2 := by
    unfold ent
    rw [show (1:ℝ)/4 = (2^2)⁻¹ by norm_num,log_inv,log_pow]
    norm_num
    ring
  rw [c,b] at a
  linarith only [a,ln_two.1]

lemma eighth_lower (l : 1/8 ≤ x) (u : x ≤ 1/4) :
    17/100 + 69/100*x ≤ ent x := by
  have a := entropy_chord (by norm_num) l u (by norm_num) (by linarith)
  have b : 3*6931/80000 ≤ ent (1/8) := by
    unfold ent
    rw [show (1:ℝ)/8 = (2^3)⁻¹ by norm_num,log_inv,log_pow]
    norm_num
    linarith [ln_two.1]
  have c := half_lower (x:=1/4) le_rfl (by norm_num)
  linarith only [a,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr u),
    mul_le_mul_of_nonneg_left c (sub_nonneg.mpr l),l]

lemma top_line (l : 0 ≤ x) : ent x ≤ 232/1000+464/1000*x := by
  have a : -log (232/1000)-1 ≤ 464/1000 := by
    rw [show (232:ℝ)/1000 = (928/1000)/(2^2) by norm_num,
      log_div (by norm_num) (by norm_num),log_pow]
    have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 928/1000 by norm_num)
    norm_num at h ⊢
    linarith [ln_two.2]
  exact (tangent_at l (by norm_num)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right a l))

lemma low_line (l : 0 ≤ x) : ent x ≤ 1/10+131/100*x := by
  have a : -log (1/10)-1 ≤ 131/100 := by
    rw [show (1:ℝ)/10 = ((5/4)*2^3)⁻¹ by norm_num,
      log_inv,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
    linarith [ln_two.2,ln_five]
  exact (tangent_at l (by norm_num)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right a l))

lemma tiny_line (l : 0 ≤ x) (u : x ≤ 1/20) : ent x ≤ 15/100 := by
  have a : -log (1/20)-1 ≤ 2 := by
    rw [show (1:ℝ)/20 = ((5/4)*2^4)⁻¹ by norm_num,
      log_inv,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
    linarith [ln_two.2,ln_five]
  have c := tangent_at l (show (0:ℝ) < 1/20 by norm_num)
  linarith only [c,mul_le_mul_of_nonneg_right a l,u]

def Enclosed (t x v : ℝ) :=
  H t x ≤ 232/1000+464/1000*v ∧ H t x ≤ 1/10+131/100*v

namespace Critical
variable {t : ℝ} (h : Critical t)
include h

lemma lower_side (l : 0 ≤ x) : Enclosed t x x :=
  ⟨(h.ceiling x).trans (top_line l),(h.ceiling x).trans (low_line l)⟩

lemma upper_side (l : 1/2 ≤ x) (u : x ≤ 1) : Enclosed t x (1-x) := by
  have p : 0 ≤ x := by linarith
  have i := tangent_at p (show (0:ℝ) < 1/2 by norm_num)
  rw [one_div,log_inv] at i
  constructor
  · linarith only [i,h.ceiling x,u,mul_le_mul_of_nonneg_right ln_two.2 p]
  · have a := phi_nonneg (show 0 < x by linarith)
    apply (h.ceiling _).trans
    unfold ent phi at *
    linarith only [a,u]

lemma curve (l : 1/2 ≤ x) (u : x ≤ 1) :
    H t x ≤ (1-x)-(1-x)^2/2 := by
  have a := (phi_left (by linarith) u).1
  apply (h.ceiling _).trans
  unfold phi ent at *
  linarith only [a]

end Critical
end ParityNoise.Five

end
