import ParityNoise.Fifth.Entropy
import ParityNoise.Fifth.Tangency

/-! A rational change of parameter. An initial interval with submaximal
speed can be spent to slow down the rest of a comparison path. -/
noncomputable section
namespace ParityNoise.Five
variable {a b m z g : ℝ}

def bend (b m z : ℝ) := (1-m)*z+m*((1+b)*z/(z+b))
def pace (b m z : ℝ) := (1-m)+m*((1+b)*b/(z+b)^2)

structure Schedule (a b m g : ℝ) : Prop where
  a0 : 0 < a
  b0 : 0 < b
  b1 : b ≤ 1
  m0 : 0 < m
  m1 : m ≤ 1
  left : m ≤ a/4
  late : 100*b ≤ a^2
  early : 8*m ≤ b*g

namespace Schedule
variable (s : Schedule a b m g)
include s

lemma value (i : Inside z) : (1+b)*z/(z+b) ≤ 1 := by
  apply (div_le_iff₀ (add_pos_of_nonneg_of_pos i.1 s.b0)).mpr
  linarith only [mul_le_mul_of_nonneg_left i.2 s.b0.le]

lemma scale (i : Inside z) : Inside (bend b m z) := by
  have e : Inside ((1+b)*z/(z+b)) := by
    have := i.1
    have := s.b0
    exact ⟨by positivity,s.value i⟩
  exact shrink_mix i e ⟨s.m0.le,s.m1⟩

lemma initial (i : Inside z) (k : z ≤ a/2) : bend b m z ≤ a := by
  unfold bend
  linarith only [k,s.left,s.a0,mul_le_mul_of_nonneg_left (s.value i) s.m0.le,
    mul_nonneg s.m0.le i.1]

lemma deriv (i : Inside z) : HasDerivAt (bend b m) (pace b m z) z := by
  have r := add_pos_of_nonneg_of_pos i.1 s.b0
  have d := ((((hasDerivAt_id' z).const_mul (1+b)).div
    ((hasDerivAt_id' z).add_const b) r.ne').const_mul m)
  convert ((hasDerivAt_id' z).const_mul (1-m)).add d using 1
  unfold pace
  ring

lemma slow (i : Inside z) (l : a/2 ≤ z) : pace b m z ≤ 1-m/2 := by
  have j : 0 < z+b := add_pos_of_nonneg_of_pos i.1 s.b0
  have u : (1+b)*b/(z+b)^2 ≤ 1/2 := by
    apply (div_le_iff₀ (pow_pos j _)).mpr
    have p := pow_le_pow_left₀ (half_pos s.a0).le
      (l.trans (le_add_of_nonneg_right s.b0.le)) 2
    linarith only [p,s.late,s.b0,mul_le_mul_of_nonneg_right s.b1 s.b0.le]
  unfold pace
  linarith only [mul_le_mul_of_nonneg_left u s.m0.le]

lemma speed (i : Inside z) : 0 ≤ pace b m z ∧ pace b m z ≤ 1+g/4 := by
  have p := s.b0
  have q := i.1
  have e : (1+b)*b/(z+b)^2 ≤ 2/b := by
    apply (div_le_div_iff₀ (by positivity) p).mpr
    have j := pow_le_pow_left₀ p.le (le_add_of_nonneg_left q) 2
    linarith only [mul_le_mul_of_nonneg_right s.b1 (sq_nonneg b),j]
  have j : 2*m/b ≤ g/4 := (div_le_iff₀ p).mpr (by linarith only [s.early])
  rw [show 2*m/b = m*(2/b) by ring] at j
  unfold pace
  exact ⟨add_nonneg (sub_nonneg.mpr s.m1) (mul_nonneg s.m0.le (by positivity)),
    by linarith only [j,s.m0,mul_le_mul_of_nonneg_left e s.m0.le]⟩

def path (h : Schedule a b m g) : Curve 0 1 where
  f := bend b m
  d := pace b m
  start := by simp [bend]
  stop := by
    have r : 0 < 1+b := by linarith [h.b0]
    unfold bend
    rw [mul_one,mul_one,div_self r.ne']
    ring
  diff _ i := h.deriv i
  ok _ i := h.scale i

end Schedule
end ParityNoise.Five

end

/-! Constants for one uniform improvement of a bound on speed. -/
noncomputable section
namespace ParityNoise.Five
variable {δ e m M : ℝ}

def tax (δ : ℝ) := (δ/48)^2/1000000
def aim (δ m M : ℝ) := max δ ((1-m/4)*M)

structure Choice (δ e m : ℝ) : Prop where
  pos : 0 < δ
  hi : δ ≤ 1
  e0 : 0 < e
  e1 : 1000*e ≤ m*δ
  m0 : 0 < m
  m1 : m ≤ 1
  small : m ≤ tax δ
  run : ∃ b, Schedule (δ/2400) b m (tax δ)

lemma select_constants (p : 0 < δ) (u : δ ≤ 1) : ∃ e m, Choice δ e m := by
  let a := δ/2400
  let b := a^2/100
  let m := b*tax δ/10
  have v : 0 < a := by unfold a; positivity
  have w : a ≤ 1 := by unfold a; linarith
  have i : 0 < b := by unfold b; positivity
  have j : b ≤ a := by unfold b; nlinarith
  have t : 0 < tax δ := by unfold tax; positivity
  have r : tax δ ≤ 1 := by unfold tax; nlinarith
  have g : 0 < m := by unfold m; positivity
  have l : m ≤ a/4 := by
    unfold m
    linarith only [j,i,mul_le_mul_of_nonneg_left r i.le]
  have k : m ≤ 1 := by linarith
  refine ⟨m*δ/1000,m,p,u,by positivity,by linarith,g,k,?_,b,v,i,j.trans w,g,k,l,?_,?_⟩
  · unfold m
    linarith only [mul_le_mul_of_nonneg_right (j.trans w) t.le,t]
  · change 100*b ≤ a^2
    unfold b
    linarith
  · unfold m
    linarith only [mul_pos i t]

namespace Choice
variable (c : Choice δ e m)
include c

lemma err (p : δ ≤ M) : 1000*e ≤ m*M :=
  c.e1.trans (mul_le_mul_of_nonneg_left p c.m0.le)

lemma below : e ≤ δ := by
  linarith only [c.e1,c.e0,mul_le_mul_of_nonneg_right c.m1 c.pos.le]

lemma early {u D v : ℝ} (p : δ ≤ M) (h : 1/12 ≤ u) (k : u ≤ 1)
    (a : 0 ≤ D) (b : D ≤ M*(u-tax δ)+2*e)
    (q : v ≤ 1+tax δ/4) : D*v ≤ aim δ m M*u := by
  have z := c.pos.trans_le p
  have s : m*M ≤ tax δ*M := mul_le_mul_of_nonneg_right c.small z.le
  have i := c.err p
  have j := mul_le_mul_of_nonneg_left k z.le
  have l := mul_le_mul_of_nonneg_right c.m1 z.le
  have r : D ≤ 2*M := by linarith only [z,s,l,i,j,b,c.e0]
  have g := mul_le_mul_of_nonneg_left q a
  have f := mul_le_mul_of_nonneg_right r (c.m0.le.trans c.small)
  have d := mul_le_mul_of_nonneg_left k (mul_nonneg c.m0.le z.le)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  linarith only [s,i,b,g,f,d,c.e0]

lemma late {u D v : ℝ} (p : δ ≤ M) (h : 1/12 ≤ u)
    (a : 0 ≤ D) (b : D ≤ M*u+2*e)
    (q : v ≤ 1-m/2) : D*v ≤ aim δ m M*u := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have j := mul_le_mul_of_nonneg_left h (mul_nonneg c.m0.le (c.pos.le.trans p))
  have r := mul_le_mul_of_nonneg_right b (show 0 ≤ 1-m/2 by linarith [c.m1])
  linarith only [c.err p,mul_le_mul_of_nonneg_left q a,r,j,c.e0,mul_pos c.m0 c.e0]

end Choice
end ParityNoise.Five

end

/-! Convert infinitesimal loss into a uniform strict improvement for
finite changes. Each path is free to choose its own parameterization. -/
noncomputable section
namespace ParityNoise.Five
variable {δ e m x y u v t M : ℝ} {p : Curve x y}
namespace Reduced
variable (g : Reduced p t M e)
include g

lemma coarse (_h : Critical t) (a : 0 ≤ M) {z : ℝ} (i : Inside z) :
    |p.d z| ≤ M*H t (p.f z)+2*e := by
  exact (g.speed z i).trans (add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) a) le_rfl)

lemma away (h : Critical t) (c : Choice δ e m) (l : δ ≤ M) (r : M ≤ 20)
    (a : δ/24 ≤ |x-point t|) {z : ℝ} (i : Inside z) (b : z ≤ δ/2400) :
    tax δ ≤ (p.f z-point t)^2/1000000 := by
  have q : ∀ v, Inside v → |p.d v| ≤ 22 := by
    intro v j
    have k := h.H_unit _ (p.ok v j).1
    have d := mul_le_of_le_one_right (c.pos.le.trans l) k
    linarith only [g.coarse h (c.pos.le.trans l) j,d,c.below,c.hi,r]
  have w := p.travel q i
  have u : δ/48 ≤ |p.f z-point t| := by
    have f := abs_add_le (x-p.f z) (p.f z-point t)
    rw [sub_add_sub_cancel,abs_sub_comm x (p.f z)] at f
    linarith only [a,f,w,b,c.pos]
  have j := pow_le_pow_left₀ (show 0 ≤ δ/48 by linarith [c.pos]) u 2
  rw [sq_abs] at j
  exact div_le_div_of_nonneg_right j (by norm_num)

lemma forward (h : Critical t) (c : Choice δ e m) (l : δ ≤ M) (r : M ≤ 20)
    (a : δ/24 ≤ |x-point t|) : Arc t (aim δ m M) x y := by
  obtain ⟨b,s⟩ := c.run
  refine ⟨p.thenPath s.path,?_⟩
  intro z i
  have j := s.scale i
  have k := g.core _ j
  have u := h.interior k.1 k.2
  have v := s.speed i
  simp only [Curve.thenPath,Schedule.path,abs_mul,abs_of_nonneg v.1,add_zero]
  rcases le_total z (δ/2400/2) with q|q
  · have f := g.away h c l r a j (s.initial i q)
    have w := h.H_unit _ (p.ok _ j).1
    apply c.early l u w (abs_nonneg _) _ v.2
    exact (g.speed _ j).trans (add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub_left f _) (c.pos.le.trans l)) le_rfl)
  exact c.late l u (abs_nonneg _) (g.coarse h (c.pos.le.trans l) j) (s.slow i q)

lemma improve (h : Critical t) (c : Choice δ e m) (l : δ ≤ M) (r : M ≤ 20) :
    Arc t (aim δ m M) x y := by
  rcases le_total (δ/24) |x-point t| with i|i
  · exact g.forward h c l r i
  rcases le_total (δ/24) |y-point t| with j|j
  · exact (g.rev.forward h c l r j).reverse
  have q : δ ≤ aim δ m M := le_max_left _ _
  apply Arc.short h (c.pos.le.trans q) g.start g.rev.start
  have f := abs_sub (y-point t) (x-point t)
  rw [sub_sub_sub_cancel_right] at f
  linarith only [i,j,f,q]

end Reduced

theorem gate_arc (h : Critical t) (c : Choice δ e m) (l : δ ≤ M) (r : M ≤ 20)
    (X : Inside x) (Y : Inside y) (U : Inside u) (V : Inside v)
    (a : CompactPair t M e x y) (b : CompactPair t M e u v) :
    Arc t (aim δ m M) (gate t x u) (gate t y v) := by
  have j := c.pos.le.trans l
  obtain ⟨p,g⟩ := CompactPair.path h j c.e0.le X Y a
  obtain ⟨q,f⟩ := CompactPair.path h j c.e0.le U V b
  exact (h.gate_drop g f j c.e0.le).improve h c l r

end ParityNoise.Five

end
