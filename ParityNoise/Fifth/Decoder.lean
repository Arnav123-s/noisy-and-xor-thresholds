import ParityNoise.Fifth.Contexts

/-! Binary trees with constants alone can approximate every bias
from zero through the largest inverter output. The inverse branches
overlap. This step never supplies an external coin. -/
noncomputable section
namespace ParityNoise.Five

def Uniform (t c e : ℝ) (p : Pattern) :=
  ∀ x z : ℝ, |p.value 1 t x z-c| ≤ e

variable {t y h c η : ℝ}

namespace Lift
variable (g : Lift t y h)
include g

lemma below_cap : t ≤ cap t := by unfold cap; linarith [g.lossy]

lemma synth (j : ℕ) : ∀ c, 0 ≤ c → c ≤ cap t →
    ∃ p : Pattern, Uniform t c (cap t^j) p := by
  have l := g.cap_pos
  have r := g.cap_lt
  induction j with
  | zero =>
    intro c a b
    refine ⟨.lit false,?_⟩
    intro x z
    simp only [Pattern.value,Bool.false_eq_true,if_false,pow_zero,zero_sub,abs_neg,abs_of_nonneg a]
    exact b.trans r.le
  | succ j ih =>
    intro c a b
    rcases le_total c (cap t^2) with e|e
    · have k : c/cap t ≤ cap t := (div_le_iff₀ l).mpr (by linarith)
      obtain ⟨p,kp⟩ := ih _ (div_nonneg a l.le) k
      refine ⟨.joint (.neg (.lit false)) p,?_⟩
      intro x z
      have i : (Pattern.neg (.lit false)).value 1 t x z = cap t := by
        simp [Pattern.value,invp,cap]
      rw [Pattern.ideal_joint,i,pow_succ',
        show cap t*p.value 1 t x z-c=cap t*(p.value 1 t x z-c/cap t) by
          rw [mul_sub,mul_div_cancel₀ _ l.ne'],abs_mul,abs_of_pos l]
      exact mul_le_mul_of_nonneg_left (kp x z) l.le
    have f : (cap t-c)/t ≤ cap t := by
      apply (div_le_iff₀ g.posT).mpr
      have j : 1-cap t ≤ t := by unfold cap; linarith [g.strong]
      linarith only [e,mul_le_mul_of_nonneg_left j l.le]
    obtain ⟨p,kp⟩ := ih _ (div_nonneg (sub_nonneg.mpr b) g.posT.le) f
    refine ⟨p.neg,?_⟩
    intro x z
    rw [Pattern.value,pow_succ',
      show invp t (p.value 1 t x z)-c = -(t*(p.value 1 t x z-(cap t-c)/t)) by
        rw [mul_sub,mul_div_cancel₀ _ g.posT.ne']
        unfold invp cap
        ring,abs_neg]
    exact abs_prod ((abs_of_pos g.posT).le.trans g.below_cap) (kp x z)

lemma source (a : 0 ≤ c) (b : c ≤ cap t) (l : 0 < η) :
    ∃ p : Pattern, Uniform t c η p := by
  obtain ⟨j,s⟩ := exists_pow_lt_of_lt_one l g.cap_lt
  obtain ⟨p,f⟩ := g.synth j c a b
  exact ⟨p,fun x y => (f x y).trans s.le⟩

lemma source_between {d : ℝ} (a : 0 ≤ c) (b : c < cap t) (l : c < d) :
    ∃ p : Pattern, ∀ x z, c < p.value 1 t x z ∧ p.value 1 t x z < d := by
  let w := min d (cap t)
  have k : c < w := lt_min l b
  have u : w ≤ cap t := min_le_right _ _
  have m : w ≤ d := min_le_left _ _
  obtain ⟨p,f⟩ := g.source (c:=(c+w)/2) (by linarith) (by linarith)
    (η:=(w-c)/4) (by linarith)
  refine ⟨p,?_⟩
  intro x z
  obtain ⟨i,j⟩ := abs_le.mp (f x z)
  constructor <;> linarith

end Lift
end ParityNoise.Five

end

/-! A deterministic decoder with enough slack to perturb every internal
AND gate. The same error tolerance is used at every logical gate. -/
noncomputable section
namespace ParityNoise.Five

def Decodes (t y h : ℝ) (p : Pattern) :=
  ∀ x : ℝ, ∀ b : Bool, Inside x → Mark y h b x →
    Mark (1/2) (h/4) b (p.value 1 t x x)

def Stable (η d : ℝ) (p : Pattern) :=
  ∀ r : ℝ, 1-η ≤ r → r ≤ 1 → p.cost*(1-r) ≤ d

lemma tolerates (p : Pattern) {d : ℝ} (z : 0 < d) :
    ∃ η, 0 < η ∧ η ≤ 1 ∧ Stable η d p := by
  have l : 0 < (p.cost:ℝ)+1 := by positivity
  refine ⟨min 1 (d/(p.cost+1)),lt_min zero_lt_one (div_pos z l),min_le_left _ _,?_⟩
  intro r a b
  have i : 1-r ≤ d/(p.cost+1) :=
    (show 1-r ≤ min 1 (d/(p.cost+1)) by linarith only [a]).trans (min_le_right _ _)
  linarith only [(le_div_iff₀ l).mp i,b]

variable {t y h : ℝ}
namespace Lift
variable (g : Lift t y h)
include g

lemma raw (b : Bool) : Mark y h b (if b then 1 else 0) := by
  cases b <;> norm_num [Mark] <;> linarith [g.right,g.left,g.pos]

lemma decoder : ∃ p, Decodes t y h p := by
  have j : 0 < 2*y := by linarith [g.posY]
  have e : 1/(2*y) ≤ cap t := by
    apply (div_le_iff₀ j).mpr
    linarith only [mul_le_mul g.cap_gt.le g.high.le (by norm_num) g.cap_pos.le]
  have a : 1/2 ≤ 1/(2*y) := (le_div_iff₀ j).mpr (by linarith [g.below])
  have k : 1/(2*y)*y = 1/2 := by
    have l := g.posY
    field_simp
    ring
  obtain ⟨p,z⟩ := g.source (by positivity) e (show 0 < h/8 by linarith [g.pos])
  refine ⟨p.joint .left,?_⟩
  intro x b u i
  rw [Pattern.ideal_joint,Pattern.value]
  have c := abs_prod₁ ((abs_of_nonneg u.1).le.trans u.2) (z x x)
  have v := mul_le_mul_of_nonneg_right a g.pos.le
  have m : 0 ≤ 1/(2*y) := by positivity
  rw [abs_le] at c
  cases b <;> simp only [Mark,Bool.false_eq_true,if_false,if_true] at i ⊢
  · linarith only [mul_le_mul_of_nonneg_left i m,c.2,k,v,g.pos]
  · linarith only [mul_le_mul_of_nonneg_left i m,c.1,k,v,g.pos]

end Lift
end ParityNoise.Five

end

/-! A deterministic substitute for the averaging of two tests.
After saturation, one false input keeps the product below the
minimum possible value on a pair of true inputs. -/
noncomputable section
namespace ParityNoise.Five
variable {t y h x z : ℝ} {j : ℕ} {b c : Bool}

def sat (t : ℝ) (j : ℕ) (x : ℝ) := invp t ((invp t x)^j)
def combined (t : ℝ) (j : ℕ) (x z : ℝ) := sat t j x*sat t j z

structure Split (t y h : ℝ) (j : ℕ) : Prop where
  low : (invp t (y+h))^j ≤ 1/20
  gap : 2*(invp t (y+h))^j < (invp t (y-h))^j

def I (t y h : ℝ) (j : ℕ) := cap t*sat t j (y-h)
def J (t y h : ℝ) (j : ℕ) := (sat t j (y+h))^2

namespace Lift
variable (g : Lift t y h)
include g

lemma inv_range (a : Inside x) : 0 < invp t x ∧ invp t x ≤ cap t := by
  unfold invp cap
  constructor <;> linarith only [g.lossy,mul_nonneg g.posT.le a.1,
    mul_le_of_le_one_right g.posT.le a.2]

lemma left_in : Inside (y-h) := by
  constructor <;> linarith [g.left,g.pos,g.below]
lemma right_in : Inside (y+h) := by
  constructor <;> linarith [g.right,g.pos,g.high]

lemma split : ∃ j, Split t y h j := by
  obtain ⟨a,b⟩ := g.inv_range g.right_in
  have c := (g.inv_range g.left_in).1
  have r : invp t (y+h)/invp t (y-h) < 1 := by
    apply (div_lt_one c).mpr
    unfold invp
    linarith only [mul_pos g.posT g.pos]
  obtain ⟨l,e⟩ := exists_pow_lt_of_lt_one (show (0:ℝ)<1/2 by norm_num) r
  obtain ⟨k,f⟩ := exists_pow_lt_of_lt_one (show (0:ℝ)<1/20 by norm_num)
    (b.trans_lt g.cap_lt)
  refine ⟨max k l,⟨?_,?_⟩⟩
  · exact (pow_le_pow_of_le_one a.le (b.trans g.cap_lt.le) (le_max_left _ _)).trans f.le
  have p := (pow_le_pow_of_le_one (div_pos a c).le r.le (le_max_right k l)).trans_lt e
  rw [div_pow,div_lt_iff₀ (pow_pos c _)] at p
  linarith only [p]

lemma sat_range (a : Inside x) (j : ℕ) : 0 < sat t j x ∧ sat t j x ≤ cap t := by
  have b := Pattern.invp_inside g.goodT a
  exact g.inv_range ⟨pow_nonneg b.1 _,pow_le_one₀ b.1 b.2⟩

lemma sat_mono (_a : Inside x) (d : Inside z) (p : x ≤ z) (j : ℕ) :
    sat t j x ≤ sat t j z := by
  have k : invp t z ≤ invp t x := by
    unfold invp
    linarith only [mul_le_mul_of_nonneg_left p g.posT.le]
  have q := pow_le_pow_left₀ (g.inv_range d).1.le k j
  unfold sat invp
  unfold invp at q
  linarith only [mul_le_mul_of_nonneg_left q g.posT.le]

lemma split_gap (s : Split t y h j) : 0 < I t y h j ∧ I t y h j < J t y h j ∧
    y^5 < cap t*J t y h j := by
  have a := g.sat_range g.left_in j
  have e : 4/5 ≤ sat t j (y+h) := by
    unfold sat
    change 4/5 ≤ cap t - t*invp t (y+h)^j
    linarith only [mul_le_mul_of_nonneg_left s.low g.posT.le,g.cap_gt,g.lossy]
  refine ⟨mul_pos g.cap_pos a.1,?_,?_⟩
  · unfold I J sat
    change cap t*(cap t-t*invp t (y-h)^j) < (cap t-t*invp t (y+h)^j)^2
    linarith only [mul_lt_mul_of_pos_left s.gap (mul_pos g.cap_pos g.posT),
      sq_nonneg (t*invp t (y+h)^j)]
  · have k := mul_le_mul g.cap_gt.le (pow_le_pow_left₀ (by norm_num) e 2)
      (by norm_num) g.cap_pos.le
    unfold J
    linarith only [k,g.small]

lemma test (a : Inside x) (d : Inside z) (p : Mark y h b x) (q : Mark y h c z) (j : ℕ) :
    if b && c then J t y h j ≤ combined t j x z else combined t j x z ≤ I t y h j := by
  have l := g.sat_range a j
  have i (x z : ℝ) (v : Inside x) (w : Inside z) (m : x ≤ y-h) :
      sat t j x * sat t j z ≤ I t y h j := by
    rw [mul_comm]
    exact mul_le_mul (g.sat_range w j).2 (g.sat_mono v g.left_in m j)
      (g.sat_range v j).1.le g.cap_pos.le
  unfold combined
  cases b <;> cases c <;> simp only [Mark,Bool.false_and,Bool.true_and,
    Bool.false_eq_true,if_false,if_true] at p q ⊢
  · exact i x z a d p
  · exact i x z a d p
  · rw [mul_comm]; exact i z x d a q
  · rw [J,pow_two]
    exact mul_le_mul (g.sat_mono g.right_in a p j) (g.sat_mono g.right_in d q j)
      (g.sat_range g.right_in j).1.le l.1.le

end Lift
end ParityNoise.Five

end

/-! Turn a product separation into one uniform logical margin. -/
noncomputable section
namespace ParityNoise.Five
variable {t y h i j : ℝ}

def nandTest (p : Pattern) (k : ℕ) :=
  (p.joint (Pattern.joint ((Pattern.left.neg.power k).neg)
    ((Pattern.right.neg.power k).neg))).neg

lemma test_value (p : Pattern) (k : ℕ) (x z : ℝ) :
    (nandTest p k).value 1 t x z = cap t - t*(p.value 1 t x z*combined t k x z) := by
  rw [nandTest,Pattern.value,Pattern.ideal_joint,Pattern.ideal_joint,Pattern.value,
    Pattern.value,Pattern.ideal_power,Pattern.ideal_power]
  rfl

def Implements (t y h d : ℝ) (p : Pattern) :=
  ∀ x z : ℝ, ∀ b c : Bool, Inside x → Inside z → Mark y h b x → Mark y h c z →
    Mark y d (!(b && c)) (p.value 1 t x z)

namespace Lift
variable (g : Lift t y h)
include g

lemma scaled_source (p : 0 < i) (q : i < j) (v : y^5 < cap t*j) :
    ∃ (w : Pattern) (l u : ℝ), 0 < l ∧ y^5 < l*j ∧ u*i < y^5 ∧
      ∀ x z : ℝ, l ≤ w.value 1 t x z ∧ w.value 1 t x z ≤ u := by
  have a := p.trans q
  have b := pow_pos g.posY 5
  have e : y^5/j < y^5/i := div_lt_div_of_pos_left b p q
  have f : y^5/j < cap t := (div_lt_iff₀ a).mpr v
  have k : y^5/j < min (cap t) (y^5/i) := lt_min f e
  obtain ⟨l,r,m⟩ := exists_between k
  obtain ⟨u,g₀,n⟩ := exists_between m
  obtain ⟨w,z⟩ := g.source_between ((div_pos b a).le.trans r.le)
    (m.trans_le (min_le_left _ _)) g₀
  refine ⟨w,l,u,(div_pos b a).trans r,(div_lt_iff₀ a).mp r,
    (lt_div_iff₀ p).mp (n.trans_le (min_le_right _ _)),?_⟩
  exact fun x y => ⟨(z x y).1.le,(z x y).2.le⟩

lemma weak : ∃ (p : Pattern) (d : ℝ), 0 < d ∧ d ≤ 2*h ∧ Implements t y h d p := by
  obtain ⟨k,s⟩ := g.split
  obtain ⟨p,q,i⟩ := g.split_gap s
  obtain ⟨w,l,u,a,b,c,r⟩ := g.scaled_source p q i
  let d := min (2*h) (min (t*(l*J t y h k-y^5)) (t*(y^5-u*I t y h k)))
  have v : 0 < d := lt_min (by linarith [g.pos])
    (lt_min (mul_pos g.posT (sub_pos.mpr b)) (mul_pos g.posT (sub_pos.mpr c)))
  have e : d ≤ t*(l*J t y h k-y^5) := (min_le_right _ _).trans (min_le_left _ _)
  have f : d ≤ t*(y^5-u*I t y h k) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨nandTest w k,d,v,min_le_left _ _,?_⟩
  intro x z b₀ c₀ h₁ h₂ e₁ e₂
  rw [test_value]
  have j := g.test h₁ h₂ e₁ e₂ k
  have w₀ := a.le.trans (r x z).1
  cases m : b₀ && c₀ <;> simp only [m,Mark,Bool.false_eq_true,Bool.not_false,
    Bool.not_true,if_true,if_false] at j ⊢
  · have a₀ := mul_le_mul_of_nonneg_left j w₀
    have a₁ := mul_le_mul_of_nonneg_right (r x z).2 p.le
    linarith only [mul_le_mul_of_nonneg_left (a₀.trans a₁) g.posT.le,f,g.target]
  · have a₀ := mul_le_mul (r x z).1 j (p.trans q).le w₀
    linarith only [mul_le_mul_of_nonneg_left a₀ g.posT.le,e,g.target]

lemma strong_gate : ∃ p, Implements t y h (2*h) p := by
  obtain ⟨p,d,l,m,j⟩ := g.weak
  obtain ⟨k,e⟩ := g.restore l m
  exact ⟨p.iterate k,fun x z b c i f a u => e _ _ _ _ i f (j x z b c i f a u)⟩

end Lift
end ParityNoise.Five

end
