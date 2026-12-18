import ParityNoise.Model.Basis

/-! The differential weight is used only inside the interval [-R,R].
Unattenuated signs are handled separately. -/
noncomputable section
namespace ParityNoise

lemma sq_seven : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)

lemma root_bounds :
    264575/100000 < Real.sqrt 7 ∧ Real.sqrt 7 < 264576/100000 := by
  have h := Real.sqrt_nonneg (7:ℝ)
  constructor <;> nlinarith [sq_seven]

lemma R_lo : (82:ℝ)/100 ≤ R := by unfold R; linarith [root_bounds.1]
lemma R_hi : R ≤ (83:ℝ)/100 := by unfold R; linarith [root_bounds.2]
lemma R_pos : 0 < R := by linarith [R_lo]
lemma R_lt : R < 1 := by linarith [R_hi]
lemma R_ch : 2 * R^2 + 2 * R = 3 := by unfold R; nlinarith [sq_seven]
lemma gain_beta : gain beta = R := by unfold beta gain; ring

lemma gain_range {e : ℝ} (a : 0 ≤ e) (b : e ≤ 1/2) :
    0 ≤ gain e ∧ gain e ≤ 1 := by unfold gain; constructor <;> linarith

lemma abs_prod {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

lemma abs_prod₁ {x y a : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ a) : |x*y| ≤ a := by
  simpa using abs_prod hx hy

lemma sq_of_abs {x a : ℝ} (h : |x| ≤ a) : x^2 ≤ a^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

def center : ℝ := (Real.sqrt 7 - 2) / 3
def alpha : ℝ := 44/285 + 16*Real.sqrt 7/57

lemma center_bounds : 21/100 ≤ center ∧ center ≤ 22/100 := by
  unfold center
  constructor <;> linarith [root_bounds.1,root_bounds.2]

lemma alpha_bounds : 897/1000 ≤ alpha ∧ alpha ≤ 898/1000 := by
  unfold alpha
  constructor <;> linarith [root_bounds.1,root_bounds.2]

lemma alpha_pos : 0 < alpha := by linarith [alpha_bounds.1]

def W (x : ℝ) := 1 - alpha*x^2 - x^4/5

lemma W_ceiling (x : ℝ) : W x ≤ 1 := by
  unfold W
  nlinarith [mul_nonneg alpha_pos.le (sq_nonneg x), show 0 ≤ x^4 by positivity]

lemma W_diff (x y : ℝ) :
    W x - W y = (y^2-x^2)*(alpha+(x^2+y^2)/5) := by unfold W; ring

lemma W_mono {x y : ℝ} (h : |x| ≤ |y|) : W y ≤ W x := by
  rw [← sub_nonneg, W_diff]
  have h2 := sq_of_abs h
  rw [sq_abs] at h2
  have := alpha_pos
  exact mul_nonneg (sub_nonneg.mpr h2) (by positivity)

lemma W_neg (x : ℝ) : W (-x) = W x := by unfold W; ring

lemma W_lower {x : ℝ} (hx : |x| ≤ R) : 1/4 ≤ W x := by
  have h : |x| ≤ |(83:ℝ)/100| := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 83/100)]
    exact hx.trans R_hi
  apply le_trans _ (W_mono h)
  unfold W
  linarith [alpha_bounds.2]

lemma W_lip {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |W x - W y| ≤ 3*|x-y| := by
  have hx' := sq_of_abs hx
  have hy' := sq_of_abs hy
  have h1 : |x+y| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have h2 : |alpha+(x^2+y^2)/5| ≤ 3/2 := by
    rw [abs_le]
    constructor <;> nlinarith [alpha_bounds.1,alpha_bounds.2]
  have h := abs_prod h1 h2
  rw [W_diff, show y^2-x^2 = -(x-y)*(x+y) by ring, mul_assoc, abs_mul, abs_neg]
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (x-y))]

lemma W_shrink {x c : ℝ} (hc : |c| ≤ 1) : W x ≤ W (c*x) :=
  W_mono (abs_prod₁ hc le_rfl)

lemma W_concave {u : ℝ} (p : 0 ≤ u) (q : u ≤ 1) (x y : ℝ) :
    u*W x + (1-u)*W y ≤ W (u*x + (1-u)*y) := by
  let z := u*x + (1-u)*y
  have h2 : z^2 ≤ u*x^2 + (1-u)*y^2 := by
    unfold z
    nlinarith only [mul_nonneg (mul_nonneg p (sub_nonneg.mpr q)) (sq_nonneg (x-y))]
  have h4 : z^4 ≤ u*x^4 + (1-u)*y^4 := by
    have h := pow_le_pow_left₀ (sq_nonneg z) h2 2
    nlinarith only [h, mul_nonneg (mul_nonneg p (sub_nonneg.mpr q)) (sq_nonneg (x^2-y^2))]
  change u*W x + (1-u)*W y ≤ W z
  unfold W
  have h3 := mul_le_mul_of_nonneg_left h2 alpha_pos.le
  linear_combination h3 + h4 / 5

end ParityNoise

end

/-! A charged level is an AND or an XOR combining two non-affine subtrees.
A chain of multiplications by attenuated parities is processed without
spending a level. At the boundary interpolate from zero to the full response. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {r t u : ℝ}

lemma embed_pair (hr : |r| ≤ R) (ht : |t| ≤ u) :
    ∀ k a, pair r t k a → broad u k a := by
  intro k a h
  rw [show a = k.coeff r t from h]
  cases k
  · exact hr
  · exact ht

lemma broad_bound (hu : u ≤ 1) : ∀ k a, broad u k a → |a| ≤ 1 := by
  rintro (_|_) a ha
  · exact (show |a| ≤ R from ha).trans R_lt.le
  · exact (show |a| ≤ u from ha).trans hu

lemma broad_one (hu : u ≤ 1) : ∀ k a, broad u k a → broad 1 k a := by
  rintro (_|_) a ha
  · exact ha
  · exact (show |a| ≤ u from ha).trans hu

namespace Formula

def flat : Formula n → Bool
  | .bit _ | .lit _ => true
  | .node .meet _ _ _ => false
  | .node .parity _ f g => f.flat && g.flat

def go (v : Signal n) (k : ℕ) (s : ℝ) (sub : ℕ → Signal n) : Signal n :=
  match k with
  | 0 => fun x => s * v x
  | i+1 => sub i

def cut : Formula n → ℕ → ℝ → Signal n
  | .bit i, _, _ => fun x => spin (x i)
  | .lit b, _, _ => fun _ => spin b
  | .node .meet a f g, k, s =>
    go (node .meet a f g).eval k s
      (fun j x => both a (f.cut j s x) (g.cut j s x))
  | .node .parity a f g, k, s =>
    if f.flat || g.flat then fun x => a * (f.cut k s x * g.cut k s x)
    else go (node .parity a f g).eval k s
      (fun j x => a * (f.cut j s x * g.cut j s x))

lemma cut_meet_zero (f g : Formula n) (a s : ℝ) (x : Bits n) :
    (node .meet a f g).cut 0 s x = s * (node .meet a f g).eval x := rfl

lemma cut_meet (f g : Formula n) (a s : ℝ) (i : ℕ) (x : Bits n) :
    (node .meet a f g).cut (i+1) s x = both a (f.cut i s x) (g.cut i s x) := rfl

lemma cut_free (f g : Formula n) (a s : ℝ) (i : ℕ) (x : Bits n)
    (h : f.flat = true ∨ g.flat = true) :
    (node .parity a f g).cut i s x = a * (f.cut i s x * g.cut i s x) := by
  simp only [cut, Bool.or_eq_true, h, if_true]

lemma cut_parity_zero (f g : Formula n) (a s : ℝ) (x : Bits n)
    (hf : f.flat = false) (hg : g.flat = false) :
    (node .parity a f g).cut 0 s x = s * (node .parity a f g).eval x := by
  simp only [cut,hf,hg,Bool.or_self, Bool.false_eq_true,if_false]
  rfl

lemma cut_parity (f g : Formula n) (a s : ℝ) (i : ℕ) (x : Bits n)
    (hf : f.flat = false) (hg : g.flat = false) :
    (node .parity a f g).cut (i+1) s x = a * (f.cut i s x * g.cut i s x) := by
  simp only [cut,hf,hg,Bool.or_self, Bool.false_eq_true,if_false]
  rfl

lemma cut_flat {f : Formula n} (hf : f.flat = true) (i : ℕ) (s : ℝ) (x : Bits n) :
    f.cut i s x = f.eval x := by
  induction f with
  | bit | lit => rfl
  | node k a f g ih jh =>
    cases k with
    | meet => contradiction
    | parity =>
      simp only [flat,Bool.and_eq_true] at hf
      rw [cut_free _ _ _ _ _ _ (.inl hf.1), ih hf.1,jh hf.2]
      rfl

lemma cut_full (f : Formula n) (i : ℕ) (x : Bits n) : f.cut i 1 x = f.eval x := by
  induction f generalizing i with
  | bit | lit => rfl
  | node k a f g ih jh =>
    cases k with
    | meet =>
      cases i with
      | zero => rw [cut_meet_zero, one_mul]
      | succ i => rw [cut_meet, ih, jh]; rfl
    | parity =>
      by_cases h : f.flat = true ∨ g.flat = true
      · rw [cut_free _ _ _ _ _ _ h, ih, jh]
        rfl
      push_neg at h
      have hf := Bool.eq_false_iff.mpr h.1
      have hg := Bool.eq_false_iff.mpr h.2
      cases i with
      | zero => rw [cut_parity_zero _ _ _ _ _ hf hg, one_mul]
      | succ i => rw [cut_parity _ _ _ _ _ _ hf hg, ih, jh]; rfl

lemma core_eval {f : Formula n} (hf : f.Legal (broad 1)) (h : f.flat = false)
    (x : Bits n) : |f.eval x| ≤ R := by
  induction f with
  | bit | lit => contradiction
  | node k a f g ih jh =>
    obtain ⟨ha,hf,hg⟩ := hf
    have b := broad_bound (u:=1) le_rfl
    have u := eval_bound b hf x
    have v := eval_bound b hg x
    cases k with
    | meet => exact (both_bound u v).trans ha
    | parity =>
      apply abs_prod₁ (show |a| ≤ 1 from ha)
      by_cases p : g.flat = false
      · exact abs_prod₁ u (jh hg p)
      have q : f.flat = false := by
        simpa [flat, Bool.eq_true_of_not_eq_false p] using h
      rw [mul_comm]
      exact abs_prod₁ v (ih hf q)

end Formula
end ParityNoise

end

/-! Group characters with either sign, and their finite convex hull. We use
only multiplication and convexity, so no enumeration of truth tables is needed. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {v w : Signal n} {r t p : ℝ}

lemma Hull.map {X Y : Type} {S : (X → ℝ) → Prop} {T : (Y → ℝ) → Prop}
    (L : (X → ℝ) → Y → ℝ) (lin : ∀ p f g, L (mix p f g) = mix p (L f) (L g))
    (leaf : ∀ f, S f → Hull T (L f)) {f} (h : Hull S f) : Hull T (L f) := by
  induction h with
  | point e => exact leaf _ e
  | join a b _ _ ih jh => rw [lin]; exact .join a b ih jh

lemma Hull.mono {X : Type} {S T : (X → ℝ) → Prop} (w : ∀ v, S v → T v)
    {v} (h : Hull S v) : Hull T v := by
  induction h with
  | point e => exact .point (w _ e)
  | join a b _ _ ih jh => exact .join a b ih jh

lemma mixed_widen {G H : Basis} (w : ∀ k a, G k a → H k a)
    (hv : Mixed G n v) : Mixed H n v :=
  Hull.mono (fun _ ⟨f,h,e⟩ => ⟨f,h.widen w,e⟩) hv

lemma constant_mix (G : Basis) (n : ℕ) (b : Bool) :
    Mixed G n (fun _ => spin b) :=
  Hull.point ⟨Formula.lit b,trivial,rfl⟩

lemma average_four {X : Type} {S : (X → ℝ) → Prop} {a b c d : X → ℝ}
    (ha : Hull S a) (hb : Hull S b) (hc : Hull S c) (hd : Hull S d) :
    Hull S (fun x => (a x + b x + c x + d x)/4) := by
  have half {u v} (h : Hull S u) (g : Hull S v) :=
    Hull.join (p := (1:ℝ)/2) (by norm_num) (by norm_num) h g
  convert half (half ha hb) (half hc hd) using 1
  funext x
  unfold mix
  ring

inductive Character (n : ℕ) : Signal n → Prop where
  | sign (b : Bool) : Character n (fun _ => spin b)
  | var (i : Fin n) : Character n (fun x => spin (x i))
  | prod {f g} (hf : Character n f) (hg : Character n g) :
      Character n (fun x => f x * g x)

def AffineHull (n : ℕ) := Hull (Character n)

lemma Character.tree (hv : Character n v) (r : ℝ) : Trees (pair r 1) n v := by
  induction hv with
  | sign b => exact ⟨.lit b,trivial,rfl⟩
  | var i => exact ⟨.bit i,trivial,rfl⟩
  | prod _ _ ih jh =>
    obtain ⟨f,hf,rfl⟩ := ih
    obtain ⟨g,hg,rfl⟩ := jh
    refine ⟨.node .parity 1 f g, ⟨rfl,hf,hg⟩,?_⟩
    funext x
    simp [Formula.eval,Kind.val]

lemma AffineHull.tree (hv : AffineHull n v) (r : ℝ) :
    Mixed (pair r 1) n v := Hull.mono (fun _ h => Character.tree h r) hv

lemma AffineHull.one (n : ℕ) : AffineHull n (fun _ => 1) :=
  Hull.point (Character.sign false)

lemma AffineHull.prod (hv : AffineHull n v) (hw : AffineHull n w) :
    AffineHull n (fun x => v x * w x) := by
  refine Hull.map (fun f x => f x * w x) ?_ ?_ hv
  · intro u f g
    funext x
    unfold mix
    ring
  · intro f hf
    refine Hull.map (fun g x => f x * g x) ?_ (fun _ hg => .point (.prod hf hg)) hw
    intro u g j
    funext x
    unfold mix
    ring

lemma AffineHull.scale (hv : AffineHull n v) (hp : |p| ≤ 1) :
    AffineHull n (fun x => p * v x) := by
  have minus : AffineHull n (fun _ => -1) := Hull.point (Character.sign true)
  rw [abs_le] at hp
  convert Hull.join (p:=(1+p)/2) (by linarith) (by linarith) hv (minus.prod hv) using 1
  funext x
  unfold mix
  ring

lemma AffineHull.const (n : ℕ) (hp : |p| ≤ 1) : AffineHull n (fun _ => p) := by
  simpa only [mul_one] using (AffineHull.one n).scale hp

lemma Formula.flat_affine_any {G : Basis} (z : ∀ k a, G k a → |a| ≤ 1)
    {f : Formula n} (hf : f.Legal G) (h : f.flat = true) :
    AffineHull n f.eval := by
  induction f with
  | bit i => exact Hull.point (.var i)
  | lit b => exact Hull.point (.sign b)
  | node k a f g ih jh =>
    cases k with
    | meet => contradiction
    | parity =>
      simp only [flat,Bool.and_eq_true] at h
      exact ((ih hf.2.1 h.1).prod (jh hf.2.2 h.2)).scale (z _ _ hf.1)

lemma Formula.flat_affine {f : Formula n} (hf : f.Legal (broad 1)) (h : f.flat = true) :
    AffineHull n f.eval := flat_affine_any (broad_bound le_rfl) hf h

end ParityNoise

end

/-! Pointwise approximation is preserved by taking a random formula.
The uniform bias is the minimum over assignments, with no input prior. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {v w u z : Signal n} {b p δ A : ℝ}

def Within (b : ℝ) (v w : Signal n) := ∀ x, |v x - w x| ≤ b

lemma Within.join (p0 : 0 ≤ p) (p1 : p ≤ 1) (h : Within b v w)
    (g : Within b u z) : Within b (mix p v u) (mix p w z) := by
  intro x
  unfold mix
  rw [abs_le]
  have h' := abs_le.mp (h x)
  have g' := abs_le.mp (g x)
  have q := sub_nonneg.mpr p1
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h'.1 p0, mul_le_mul_of_nonneg_left g'.1 q]
  · nlinarith only [mul_le_mul_of_nonneg_left h'.2 p0, mul_le_mul_of_nonneg_left g'.2 q]

lemma Within.transfer {f : Bits n → Bool} (h : Within b v w) (m : Margin δ f v) :
    Margin (δ-b) f w := by
  intro x
  have t := (abs_le.mp (h x))
  specialize m x
  rcases hf : f x with _ | _ <;> rw [hf] at m <;>
    simp only [spin_true,spin_false] at * <;> linarith

lemma Margin.unscale {f : Bits n → Bool} (ha : 0 < A)
    (m : Margin δ f (fun x => A*w x)) : Margin (δ/A) f w := by
  intro x
  rw [div_le_iff₀ ha]
  specialize m x
  dsimp only at m
  linarith only [m]

lemma Margin.weaken {f : Bits n → Bool} (h : Margin δ f v) (e : b ≤ δ) :
    Margin b f v := fun x => e.trans (h x)

lemma hull_approx {C P : Signal n → Prop}
    (leaves : ∀ v, C v → ∃ w, P w ∧ Within b v w)
    (convex : ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ v w, P v → P w → P (mix p v w))
    (h : Hull C v) : ∃ w, P w ∧ Within b v w := by
  induction h with
  | point hv => exact leaves _ hv
  | join p0 p1 _ _ ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    exact ⟨_, convex _ p0 p1 a b ha hb, Within.join p0 p1 ea eb⟩

lemma every_target (G : (n : ℕ) → Signal n → Prop) :
    Reliable G ↔ Supports G (fun _ _ => True) := by
  constructor
  · rintro ⟨d,p,h⟩
    exact ⟨d,p,fun n hn f _ => h n hn f⟩
  · rintro ⟨d,p,h⟩
    exact ⟨d,p,fun n hn f => h n hn f trivial⟩

end ParityNoise

end

/-! Randomized noisy parities already realize every bounded-arity family
when the parity channel is informative. The sign of its gain is immaterial. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {r t : ℝ}

private lemma attach {v : Signal n} (p : Formula n) (hp : p.Legal (pair r t))
    (h : Mixed (pair r t) n v) :
    Mixed (pair r t) n (fun x => t*(p.eval x*v x)) := by
  refine Hull.map (fun w x => t*(p.eval x*w x)) ?_ ?_ h
  · intro q x y
    funext z
    unfold mix
    ring
  · rintro _ ⟨f,hf,rfl⟩
    exact .point ⟨.node .parity t p f,⟨rfl,hp,hf⟩,rfl⟩

lemma encode_inputs (r t : ℝ) (S : Finset (Fin n)) (f : Bits n → Bool) (h : OnInputs S f) :
    ∀ b : Bool, Mixed (pair r t) n
      (fun x => (t/2)^S.card * spin b * spin (f x)) := by
  let P (k : ℕ) (g : Bits n → Bool) := ∀ b : Bool, Mixed (pair r t) n
      (fun x => (t/2)^k * spin b * spin (g x))
  apply decompose P _ _ S f h
  · intro c b
    simpa only [pow_zero, one_mul, spin_xor] using constant_mix (pair r t) n (b ^^ c)
  · intro k i g j hg hj b
    have u := attach (.lit false) (by trivial) (hg b)
    have v := attach (.lit false) (by trivial) (hj b)
    have s := attach (.bit i) (by trivial) (hg b)
    have z := attach (.bit i) (by trivial) (hj (!b))
    unfold Mixed
    convert average_four u v s z using 1
    funext x
    cases e : x i <;> simp [chooseBit,e,Formula.eval,pow_succ] <;> ring

lemma junta_realize {N : ℕ} (r : ℝ) (ht : 0 < |t|) (hu : |t| ≤ 1)
    {f : Bits n → Bool} (h : Junta N f) :
    ∃ v, Mixed (pair r t) n v ∧ Margin ((|t|/2)^N) f v := by
  obtain ⟨S,s,hs⟩ := h
  have e := encode_inputs r t S f (onInputs_of_essential hs)
  have l : (|t|/2)^N ≤ |(t/2)^S.card| := by
    rw [abs_pow,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact pow_le_pow_of_le_one (by positivity) (by linarith) s
  obtain ⟨b,hb⟩ : ∃ b : Bool, (t/2)^S.card * spin b = |(t/2)^S.card| := by
    rcases le_total 0 ((t/2)^S.card) with u|u
    · exact ⟨false,by rw [spin_false,mul_one,abs_of_nonneg u]⟩
    · exact ⟨true,by rw [spin_true,mul_neg_one,abs_of_nonpos u]⟩
  refine ⟨_,e b,?_⟩
  intro x
  dsimp only
  rw [hb,← mul_assoc,mul_comm (spin _),mul_assoc,spin_sq,mul_one]
  exact l

def Bounded (F : Class) : Prop :=
  ∃ N, ∀ n : ℕ, 0 < n → ∀ f, F n f → Junta N f

lemma bounded_supports (F : Class) (r : ℝ) (ht : 0 < |t|) (hu : |t| ≤ 1)
    (h : Bounded F) : Supports (Mixed (pair r t)) F := by
  obtain ⟨N,e⟩ := h
  exact ⟨(|t|/2)^N,by positivity,fun n hn f hf => junta_realize r ht hu (e n hn f hf)⟩

/-- Dropping uniformity of the margin makes every finite truth table
possible, including tables on an arbitrarily large number of inputs. -/
theorem size_dependent_margin (r : ℝ) (ht : 0 < |t|) (hu : |t| ≤ 1)
    (f : Bits n → Bool) :
    0 < (|t|/2)^n ∧ ∃ v, Mixed (pair r t) n v ∧ Margin ((|t|/2)^n) f v :=
  ⟨by positivity, junta_realize r ht hu ⟨Finset.univ, by simp, fun i _ => Finset.mem_univ i⟩⟩

end ParityNoise

end
