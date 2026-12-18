import ParityNoise.Fifth.Critical
import ParityNoise.Fifth.Entropy
import ParityNoise.Wires.Separation
import ParityNoise.Model.Profile

/-! A finite pattern with two holes. Substitution creates disjoint
subtrees, even at repeated occurrences of the same hole. -/
noncomputable section
namespace ParityNoise.Five

inductive Pattern where
  | left
  | right
  | lit (b : Bool)
  | joint (p q : Pattern)
  | neg (p : Pattern)

namespace Pattern
variable {n : ℕ} {r t x y : ℝ} {f g : Formula n}

def plant (r t : ℝ) (f g : Formula n) : Pattern → Formula n
  | .left => f
  | .right => g
  | .lit b => .lit b
  | .joint p q => .node .meet r (p.plant r t f g) (q.plant r t f g)
  | .neg p => (p.plant r t f g).flipPaid t

def value (r t x y : ℝ) : Pattern → ℝ
  | .left => x
  | .right => y
  | .lit b => if b then 1 else 0
  | .joint p q => (1-r)/2+r*(p.value r t x y*q.value r t x y)
  | .neg p => invp t (p.value r t x y)

def cost : Pattern → ℕ
  | .left | .right | .lit _ => 0
  | .joint p q => p.cost+q.cost+1
  | .neg p => p.cost

lemma legal (p : Pattern) (a : f.Legal (pair r t)) (b : g.Legal (pair r t)) :
    (p.plant r t f g).Legal (pair r t) := by
  induction p with
  | left => exact a
  | right => exact b
  | lit => trivial
  | joint _ _ i j => exact ⟨rfl,i,j⟩
  | neg _ i => exact i.flipPaid

theorem response (p : Pattern) (r t : ℝ) (f g : Formula n) (z : Bits n) :
    (p.plant r t f g).prob z = p.value r t (f.prob z) (g.prob z) := by
  induction p with
  | left | right => rfl
  | lit b => cases b <;> norm_num [plant,value,Formula.prob,Formula.eval]
  | joint p q i j =>
    rw [plant,value,← i,← j]
    simp only [Formula.prob,Formula.eval,Kind.val,both]
    ring
  | neg p i => rw [plant,value,prob_flip,i]

lemma invp_inside (a : Inside t) (b : Inside x) : Inside (invp t x) := by
  have p := mul_nonneg a.1 b.1
  have q := mul_le_of_le_one_right a.1 b.2
  unfold invp
  constructor <;> linarith [a.2]

lemma inside (p : Pattern) (a : Inside r) (b : Inside t) (c : Inside x) (d : Inside y) :
    Inside (p.value r t x y) := by
  induction p with
  | left => exact c
  | right => exact d
  | lit k => cases k <;> norm_num [value,Inside]
  | joint _ _ i j =>
    rw [value]
    have u := mul_nonneg a.1 (mul_nonneg i.1 j.1)
    have v := mul_le_of_le_one_right a.1 (mul_le_one₀ i.2 j.1 j.2)
    constructor <;> linarith [a.2]
  | neg _ i => exact invp_inside b i

theorem repeat_hole (t : ℝ) (f : Formula n) (z : Bits n) :
    ((joint left left).plant 1 t f f).prob z = (f.prob z)^2 := by
  rw [response,value,value]
  ring

theorem repeat_nontrivial :
    let f : Formula 1 := .node .meet (1/2) (.lit true) (.lit true)
    f.Legal (pair (1/2) (1/2)) ∧ ∀ z, f.prob z = 3/4 ∧
      ((joint left left).plant (1/2) (1/2) f f).prob z = 17/32 ∧
      (1:ℝ)/4+1/2*f.prob z = 5/8 := by
  refine ⟨⟨rfl,trivial,trivial⟩,?_⟩
  intro z
  rw [response]
  norm_num [value,Formula.prob,Formula.eval,Kind.val,both]

end Pattern
end ParityNoise.Five

end

/-! The balanced operating point of the fivefold map has moved strictly
past its value at threshold. The displacement supplies a growth interval. -/
noncomputable section
namespace ParityNoise.Five

def cap (t : ℝ) := (1+t)/2
structure Lift (t y h : ℝ) : Prop where
  strong : 733/1000 < t
  lossy : t < 1
  high : 72/100 < y
  below : y < 1
  pos : 0 < h
  left : 0 < y-2*h
  right : y+2*h ≤ 1
  fixed : T t y = y
  growth : 1 < 5*t*(y-2*h)^4

variable {s t y h : ℝ}

lemma movable (a : Critical s) (p : s < t) (q : t < 1) :
    ∃ y h, Lift t y h := by
  have b : 733/1000 < t := by linarith [a.bounds.1]
  have i : 0 < t := by linarith
  have j := a.point_pos
  have k : point s < 1 := by linarith [a.point_bounds.2]
  have w : point s^5 < 1/2 :=
    lt_of_le_of_lt (pow_le_pow_left₀ j.le a.point_bounds.2 5) (by norm_num)
  have d : point s < T t (point s) := by
    unfold T invp
    linarith only [a.fixed,mul_pos (sub_pos.mpr p) (sub_pos.mpr w)]
  have e : T t 1 < 1 := by unfold T invp; norm_num; linarith
  have z : Continuous (fun x => x-T t x) := by unfold T invp; fun_prop
  obtain ⟨x,⟨l,u⟩,f⟩ := intermediate_value_Icc k.le z.continuousOn (show
    (0:ℝ) ∈ Set.Icc (point s - T t (point s)) (1-T t 1) from
    ⟨sub_nonpos.mpr d.le,sub_nonneg.mpr e.le⟩)
  have r : T t x = x := (sub_eq_zero.mp f).symm
  have r₀ : point s < x := l.lt_of_ne (by rintro rfl; exact d.ne r.symm)
  have r₁ : x < 1 := u.lt_of_ne (by rintro rfl; exact e.ne r)
  let z₀ := min ((x-point s)/3) ((1-x)/3)
  have v : 0 < z₀ := lt_min (by linarith) (by linarith)
  have v₁ : z₀ ≤ (x-point s)/3 := min_le_left _ _
  have v₂ : z₀ ≤ (1-x)/3 := min_le_right _ _
  have m : point s ≤ x-2*z₀ := by linarith only [v,v₁]
  refine ⟨x,z₀,b,q,by linarith [a.point_bounds.1],r₁,v,j.trans_le m,by linarith,r,?_⟩
  have g := a.eq
  unfold slope at g
  conv_lhs => rw [← g]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (show 5*s < 5*t by linarith)
    (pow_pos j 4)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j.le m 4) (by positivity))

namespace Lift
variable (g : Lift t y h)
include g

lemma posT : 0 < t := by linarith [g.strong]
lemma goodT : Inside t := ⟨g.posT.le,g.lossy.le⟩
lemma posY : 0 < y := by linarith [g.high]
lemma goodY : Inside y := ⟨g.posY.le,g.below.le⟩
lemma cap_gt : 86/100 < cap t := by unfold cap; linarith [g.strong]
lemma cap_lt : cap t < 1 := by unfold cap; linarith [g.lossy]
lemma cap_pos : 0 < cap t := by linarith [g.cap_gt]
lemma cap_ok : Inside (cap t) := ⟨g.cap_pos.le,g.cap_lt.le⟩
lemma target : cap t - t*y^5 = y := g.fixed

lemma small : y^5 < 2/5 := by
  by_contra! e
  linarith only [g.cap_lt,g.target,g.high,mul_le_mul g.strong.le e (by norm_num) g.posT.le]

end Lift
end ParityNoise.Five

end

/-! Uniform perturbation cost. Each AND occurrence contributes at
most one unit, and a paid inversion is nonexpanding. -/
noncomputable section
namespace ParityNoise.Five
namespace Pattern
variable {r t x y : ℝ}

private lemma one (x : ℝ) (a : Inside x) : |x| ≤ 1 := (abs_of_nonneg a.1).le.trans a.2

theorem cost_bound (p : Pattern) (a : Inside r) (b : Inside t) (c : Inside x) (d : Inside y) :
    |p.value r t x y - p.value 1 t x y| ≤ p.cost*(1-r) := by
  have q₀ : Inside 1 := ⟨zero_le_one,le_rfl⟩
  induction p with
  | left | right | lit => simp [value,cost]
  | neg p i =>
    rw [value,value,cost,invp,invp,show (1+t)/2-t*p.value r t x y -
      ((1+t)/2-t*p.value 1 t x y) = -(t*(p.value r t x y - p.value 1 t x y)) by ring,abs_neg]
    exact abs_prod₁ (one t b) i
  | joint p q i j =>
    have h := p.inside a b c d
    have k := q.inside q₀ b c d
    have l := q.inside a b c d
    have u : |(1:ℝ)/2-p.value r t x y*q.value r t x y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [mul_nonneg h.1 l.1,mul_le_one₀ h.2 l.1 l.2]
    have w := abs_prod₁ (one _ h) j
    have v := abs_prod₁ (one _ k) i
    have g := abs_prod u (abs_of_nonneg (sub_nonneg.mpr a.2)).le
    rw [value,value,cost,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    convert (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add v w)) g)
      using 1 <;> ring_nf

def power (p : Pattern) : ℕ → Pattern
  | 0 => .lit true
  | j+1 => .joint (p.power j) p

def iterate (p : Pattern) : ℕ → Pattern
  | 0 => p
  | j+1 => ((p.iterate j).power 5).neg

lemma ideal_joint (p q : Pattern) (t x y : ℝ) :
    (joint p q).value 1 t x y = p.value 1 t x y*q.value 1 t x y := by
  rw [value]
  ring

lemma ideal_power (p : Pattern) (t x y : ℝ) (j : ℕ) :
    (p.power j).value 1 t x y = (p.value 1 t x y)^j := by
  induction j with
  | zero => simp [power,value]
  | succ j ih => rw [power,ideal_joint,ih,pow_succ]

lemma ideal_step (p : Pattern) (t x y : ℝ) (j : ℕ) :
    (p.iterate (j+1)).value 1 t x y = T t ((p.iterate j).value 1 t x y) := by
  rw [iterate,value,ideal_power,T]

end Pattern
end ParityNoise.Five

end

/-! Uniform restoration on either side of the displaced fixed point. -/
noncomputable section
namespace ParityNoise.Five
variable {x y z t h d : ℝ} {b : Bool}

def Mark (y d : ℝ) (b : Bool) (x : ℝ) : Prop :=
  if b then y+d ≤ x else x ≤ y-d

lemma Mark.weaken {w : ℝ} (i : w ≤ d) (j : Mark y d b x) : Mark y w b x := by
  cases b <;> simp [Mark] at * <;> linarith

lemma Mark.perturb (g : Mark y (2*h) b x) (p : |z-x| ≤ h) : Mark y h b z := by
  rw [abs_le] at p
  cases b <;> simp [Mark] at * <;> linarith

lemma fifth {a v : ℝ} (l : 0 ≤ a) (p : a ≤ v) (q : v ≤ x) :
    5*a^4*(x-v) ≤ x^5-v^5 := by
  have e : 0 ≤ v := l.trans p
  have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l p 4) (sub_nonneg.mpr q)
  have k : 0 ≤ x-v := sub_nonneg.mpr q
  have w : 0 ≤ (x-v)^5+5*v*(x-v)^4+10*v^2*(x-v)^3+10*v^3*(x-v)^2 := by positivity
  linarith only [j,w]

namespace Lift
variable (g : Lift t y h)
include g

lemma grow (l : 0 ≤ d) (m : d ≤ 2*h) (q : Inside x) (z : Mark y d b x) :
    Mark y (5*t*(y-2*h)^4*d) (!b) (T t x) := by
  have i := g.target
  unfold cap at i
  cases b <;> simp only [Mark,T,invp,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_true,if_false] at z ⊢
  · have e := fifth g.left.le (show y-2*h ≤ y-d by linarith)
      (show y-d ≤ y by linarith)
    have j := pow_le_pow_left₀ q.1 z 5
    linarith only [i,mul_le_mul_of_nonneg_left e g.posT.le,
      mul_le_mul_of_nonneg_left j g.posT.le]
  · have e := fifth g.left.le (show y-2*h ≤ y by linarith [g.pos])
      (show y ≤ x by linarith)
    have j := mul_le_mul_of_nonneg_left (show d ≤ x-y by linarith)
      (show 0 ≤ 5*t*(y-2*h)^4 from mul_nonneg (by linarith [g.posT]) (by positivity))
    linarith only [i,mul_le_mul_of_nonneg_left e g.posT.le,j]

lemma two (p : Pattern) (a : Inside x) (e : Inside z) (l : 0 < d) (m : d ≤ 2*h)
    (q : Mark y d b (p.value 1 t x z)) (j : ℕ) :
    Mark y (min (2*h) ((5*t*(y-2*h)^4)^j*d)) b ((p.iterate (2*j)).value 1 t x z) := by
  let L := 5*t*(y-2*h)^4
  have w : 1 < L := g.growth
  have hp := g.pos
  have v : 0 < L := by linarith
  have u (q : Pattern) := q.inside (r:=1) ⟨zero_le_one,le_rfl⟩ g.goodT a e
  have i (r : ℝ) (_s : 0 < r) :
      min (2*h) (L*r) ≤ L*min (2*h) r := by
    rcases le_total (2*h) r with j|j
    · rw [min_eq_left j]
      exact (min_le_left _ _).trans (le_mul_of_one_le_left (by positivity) w.le)
    · rw [min_eq_right j]
      exact min_le_right _ _
  change Mark y (min (2*h) (L^j*d)) _ _
  induction j with
  | zero => simpa only [pow_zero,one_mul,min_eq_right m,Nat.mul_zero,Pattern.iterate] using q
  | succ j ih =>
    have r := min_le_left (2*h) (L^j*d)
    have s : 0 < min (2*h) (L^j*d) := lt_min (by positivity) (by positivity)
    have f := g.grow s.le r (u _) ih
    have k := i (L^j*d) (by positivity)
    have q₀ := Mark.weaken k f
    rw [← Pattern.ideal_step] at q₀
    have j₁ := g.grow (le_min (by positivity) (by positivity)) (min_le_left _ _) (u _) q₀
    have j₂ := Mark.weaken (le_mul_of_one_le_left
      (show 0 ≤ min (2*h) (L*(L^j*d)) from le_min (by positivity) (by positivity)) w.le) j₁
    rw [Bool.not_not,← Pattern.ideal_step] at j₂
    rw [show 2*(j+1)=2*j+1+1 by omega,pow_succ',mul_assoc]
    exact j₂

lemma restore (l : 0 < d) (m : d ≤ 2*h) :
    ∃ j : ℕ, ∀ (p : Pattern) (x z : ℝ) (b : Bool),
      Inside x → Inside z → Mark y d b (p.value 1 t x z) →
      Mark y (2*h) b ((p.iterate j).value 1 t x z) := by
  obtain ⟨j,e⟩ := geometric g.growth l (2*h)
  refine ⟨2*j,?_⟩
  intro p x z b a i q
  simpa only [min_eq_left e] using g.two p a i l m q j

end Lift
end ParityNoise.Five

end
