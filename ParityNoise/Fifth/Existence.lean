import ParityNoise.Fifth.Critical
import ParityNoise.Fifth.Entropy
import ParityNoise.Fifth.Decoder
import ParityNoise.Windows.SharpStrips

/-! Finite mixtures of complete formulas, in probability coordinates.
The product and parity constructions mix independently over both trees.
Consequently all gate constants and wire choices are fixed before the
raw assignment is observed. -/
noncomputable section
namespace ParityNoise.Five
variable {t p : ℝ} {n : ℕ} {v w : Signal n}

def Law (t : ℝ) (n : ℕ) : Signal n → Prop :=
  Hull fun z => ∃ f : Formula n, f.Legal (pair 1 t) ∧ f.prob = z

lemma raw_valid (a : Inside t) : ∀ op b, pair 1 t op b → |b| ≤ 1 := by
  intro op b e
  rw [show b = op.coeff 1 t from e]
  cases op
  · exact abs_one.le
  · exact (abs_of_nonneg a.1).le.trans a.2

lemma raw_prob (a : Inside t) {f : Formula n} (h : f.Legal (pair 1 t)) (x : Bits n) :
    Inside (f.prob x) := by
  have e := abs_le.mp (Formula.eval_bound (raw_valid a) h x)
  unfold Formula.prob
  constructor <;> linarith

namespace Law

lemma single {f : Formula n} (h : f.Legal (pair 1 t)) : Law t n f.prob :=
  Hull.point ⟨f,h,rfl⟩

lemma combine (a : Law t n v) (b : Law t n w) (k : Inside p) :
    Law t n (fun x => p*v x+(1-p)*w x) :=
  Hull.join k.1 k.2 a b

lemma range (a : Law t n v) (k : Inside t) (x : Bits n) : Inside (v x) := by
  induction a with
  | point e =>
    obtain ⟨f,h,rfl⟩ := e
    exact raw_prob k h x
  | @join q u z i j _ _ g f =>
    unfold mix
    rw [add_comm]
    exact shrink_mix f g ⟨i,j⟩

lemma constant (t : ℝ) (n : ℕ) (k : Inside p) : Law t n (fun _ => p) := by
  have a := single (t:=t) (f:=Formula.lit (n:=n) true) trivial
  have b := single (t:=t) (f:=Formula.lit (n:=n) false) trivial
  convert a.combine b k using 1
  funext x
  norm_num [Formula.prob,Formula.eval]

lemma bilinear (op : ℝ → ℝ → ℝ)
    (make : ∀ f g : Formula n, f.Legal (pair 1 t) → g.Legal (pair 1 t) →
      Law t n (fun x => op (f.prob x) (g.prob x)))
    (left : ∀ a b c p, op (p*a+(1-p)*b) c = p*op a c+(1-p)*op b c)
    (right : ∀ a b c p, op a (p*b+(1-p)*c) = p*op a b+(1-p)*op a c)
    (a : Law t n v) (b : Law t n w) : Law t n (fun x => op (v x) (w x)) := by
  induction a with
  | point e =>
    obtain ⟨f,h,rfl⟩ := e
    induction b with
    | point e =>
      obtain ⟨g,j,rfl⟩ := e
      exact make f g h j
    | join i j _ _ g u =>
      convert g.combine u ⟨i,j⟩ using 1
      funext x
      exact right _ _ _ _
  | join i j _ _ g u =>
    convert g.combine u ⟨i,j⟩ using 1
    funext x
    exact left _ _ _ _

lemma product (a : Law t n v) (b : Law t n w) : Law t n (fun x => v x*w x) := by
  refine bilinear (· * ·) ?_ (by intros; ring) (by intros; ring) a b
  intro f g j k
  convert single (f:=Formula.node .meet 1 f g) (t:=t) ⟨rfl,j,k⟩ using 1
  funext x
  exact (prob_and f g x).symm

lemma parity (a : Law t n v) (b : Law t n w) :
    Law t n (fun x => gate t (v x) (w x)) := by
  refine bilinear (gate t) ?_ (by intros; unfold gate; ring)
    (by intros; unfold gate; ring) a b
  intro f g j k
  convert single (f:=Formula.node .parity t f g) (t:=t) ⟨rfl,j,k⟩ using 1
  funext x
  exact (prob_xor t f g x).symm

lemma negate (a : Law t n v) : Law t n (fun x => invp t (v x)) := by
  convert a.parity (constant t n (p:=1) ⟨zero_le_one,le_rfl⟩) using 1
  funext x
  unfold invp gate
  ring

lemma power (a : Law t n v) (j : ℕ) : Law t n (fun x => (v x)^j) := by
  induction j with
  | zero => simpa only [pow_zero] using constant t n (p:=1) ⟨zero_le_one,le_rfl⟩
  | succ j ih => simpa only [pow_succ] using ih.product a

lemma spin_law (h : Law t n v) : Mixed (pair 1 t) n (fun x => 1-2*v x) := by
  induction h with
  | point e =>
    obtain ⟨f,h,rfl⟩ := e
    refine Hull.point ⟨f,h,?_⟩
    funext x
    unfold Formula.prob
    ring
  | join i j _ _ g u =>
    convert Hull.join i j g u using 1
    funext x
    unfold mix
    ring

end Law
end ParityNoise.Five

end

/-! Fix a single restoring gate and decoder. Error accounting is local
to the current pattern. Substituted subformulas have already established
their own interval guarantees, regardless of their size. -/
noncomputable section
namespace ParityNoise.Five
variable {n : ℕ} {r t y h : ℝ} {f j : Bits n → Bool} {p q : Pattern}

def Coded (r t y h : ℝ) (f : Bits n → Bool) :=
  ∃ w : Formula n, w.Legal (pair r t) ∧ ∀ x, Mark y h (f x) (w.prob x)

def Robust (t : ℝ) :=
  ∃ η δ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧
    ∀ r : ℝ, 1-η ≤ r → r ≤ 1 → ∀ n : ℕ, 0 < n → ∀ f : Bits n → Bool,
      ∃ v, Trees (pair r t) n v ∧ Margin δ f v

namespace Lift
variable (g : Lift t y h)
include g

lemma holds {w : Formula n} (a : Inside r) (e : w.Legal (pair r t)) (x : Bits n) :
    Inside (w.prob x) := by
  have l : ∀ k b, pair r t k b → |b| ≤ 1 := by
    intro k b i
    rw [show b = k.coeff r t from i]
    cases k
    · exact (abs_of_nonneg a.1).le.trans a.2
    · exact (abs_of_pos g.posT).le.trans g.lossy.le
  have i := abs_le.mp (Formula.eval_bound l e x)
  unfold Formula.prob
  constructor <;> linarith

lemma apply_gate (a : Inside r) (e : Implements t y h (2*h) p)
    (k : p.cost*(1-r) ≤ h) (i : Coded r t y h f) (u : Coded r t y h j) :
    Coded r t y h (fun x => !(f x && j x)) := by
  obtain ⟨w,b,l⟩ := i
  obtain ⟨z,d,m⟩ := u
  refine ⟨_,p.legal b d,?_⟩
  intro x
  rw [Pattern.response]
  have v := g.holds a b x
  have s := g.holds a d x
  exact (e _ _ _ _ v s (l x) (m x)).perturb ((p.cost_bound a g.goodT v s).trans k)

lemma coded_all (a : Inside r) (e : Implements t y h (2*h) p)
    (k : p.cost*(1-r) ≤ h) (f : Bits n → Bool) : Coded r t y h f := by
  apply all_bits (Coded r t y h) _ _ f
  · intro b
    refine ⟨.lit b,trivial,?_⟩
    intro x
    cases b <;> norm_num [Formula.prob,Formula.eval,Mark] <;> linarith [g.left,g.right,g.pos]
  intro i u v b d
  have c : Coded r t y h (fun x => x i) := by
    refine ⟨.bit i,trivial,?_⟩
    intro x
    cases m : x i <;> norm_num [Formula.prob,Formula.eval,m,Mark] <;>
      linarith [g.left,g.right,g.pos]
  have z := g.apply_gate a e k (g.apply_gate a e k c d)
    (g.apply_gate a e k (g.apply_gate a e k c c) b)
  convert z using 1
  funext x
  unfold chooseBit
  cases x i <;> cases u x <;> cases v x <;> rfl

lemma readout (a : Inside r) (m : Decodes t y h q) (l : q.cost*(1-r) ≤ h/8)
    (b : Coded r t y h f) :
    ∃ v, Trees (pair r t) n v ∧ Margin (h/4) f v := by
  obtain ⟨p,e,i⟩ := b
  refine ⟨_,⟨_,q.legal e e,rfl⟩,?_⟩
  intro x
  have k := g.holds a e x
  have s := (q.cost_bound a g.goodT k k).trans l
  have d := m _ _ k (i x)
  rw [← Pattern.response] at s
  rw [abs_le] at s
  unfold Formula.prob at s d
  cases u : f x <;> simp only [u,Mark,spin_false,spin_true,Bool.false_eq_true,
    if_true,if_false] at d ⊢ <;> linarith only [s.1,s.2,d]

theorem robust : Robust t := by
  obtain ⟨p,e⟩ := g.strong_gate
  obtain ⟨q,m⟩ := g.decoder
  obtain ⟨η,a,b,c⟩ := tolerates p g.pos
  obtain ⟨ε,i,_,d⟩ := tolerates q (show 0 < h/8 by linarith [g.pos])
  refine ⟨min η ε,h/4,lt_min a i,(min_le_left _ _).trans b,by linarith [g.pos],?_⟩
  intro r l u n _ f
  have s : 1-η ≤ r := by linarith only [l,min_le_left η ε]
  have j : 1-ε ≤ r := by linarith only [l,min_le_right η ε]
  have v : Inside r := ⟨by linarith,u⟩
  exact g.readout v m (d r j u) (g.coded_all v e (c r s u) f)

end Lift

lemma perfect_robust : Robust 1 := by
  refine ⟨1/10,1/5,by norm_num,by norm_num,by norm_num,?_⟩
  intro r l u n _ f
  have a : Strong r := ⟨by linarith [R_hi],u⟩
  have b : 1/2 ≤ level r := by
    have e := a.level_sq
    unfold discr at e
    nlinarith [a.level_pos]
  obtain ⟨p,h,m⟩ := tree_construction a f
  refine ⟨_,⟨p,h,rfl⟩,?_⟩
  intro x
  exact le_trans (by nlinarith [a.level_pos]) (m x)

theorem robust_converse {s : ℝ} (a : Critical s) (p : s < t) (u : t ≤ 1) : Robust t := by
  rcases u.eq_or_lt with rfl|q
  · exact perfect_robust
  obtain ⟨y,h,g⟩ := movable a p q
  exact g.robust

end ParityNoise.Five

end
