import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! Independent two-input gate noise and a worst-input signed margin. -/
noncomputable section
namespace ParityNoise

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Signal (n : ℕ) := Bits n → ℝ

def spin (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma spin_false : spin false = 1 := rfl
@[simp] lemma spin_true : spin true = -1 := rfl
@[simp] lemma spin_abs (b : Bool) : |spin b| = 1 := by cases b <;> norm_num
@[simp] lemma spin_flip (b : Bool) : spin (!b) = - spin b := by cases b <;> norm_num
@[simp] lemma spin_sq (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num
lemma spin_xor (b c : Bool) : spin (b ^^ c) = spin b * spin c := by
  cases b <;> cases c <;> norm_num [spin]

def gain (e : ℝ) := 1 - 2 * e

def avg (x u v : ℝ) := (1 + x) / 2 * u + (1 - x) / 2 * v

def ticket (x : ℝ) (b : Bool) := (1 + spin b * x) / 2

def expect (x : ℝ) (f : Bool → ℝ) := avg x (f false) (f true)

def both (r x y : ℝ) := r * (1 + x + y - x*y) / 2

inductive Kind where
  | meet
  | parity

def Kind.act : Kind → Bool → Bool → Bool
  | .meet => (· && ·)
  | .parity => (· ^^ ·)

def Kind.val (r t : ℝ) : Kind → ℝ → ℝ → ℝ
  | .meet => both r
  | .parity => fun x y => t * (x*y)

def Kind.coeff (r t : ℝ) : Kind → ℝ
  | .meet => r
  | .parity => t

lemma ticket_prob (x : ℝ) (hx : |x| ≤ 1) (b : Bool) :
    0 ≤ ticket x b ∧ ticket x b ≤ 1 := by
  rw [abs_le] at hx
  cases b <;> simp only [ticket, spin_true, spin_false] <;> constructor <;> linarith

lemma ticket_sum (x : ℝ) : ticket x false + ticket x true = 1 := by
  simp only [ticket, spin_true, spin_false]
  ring

lemma expect_eq (x : ℝ) (f : Bool → ℝ) :
    expect x f = ticket x false * f false + ticket x true * f true := by
  simp only [expect, avg, ticket, spin_true, spin_false]
  ring

@[simp] lemma expect_spin (x : ℝ) : expect x spin = x := by
  simp only [expect, avg, spin_true, spin_false]
  ring

lemma expect_const (x a : ℝ) : expect x (fun _ => a) = a := by
  simp only [expect, avg]
  ring

lemma expect_point (b : Bool) (f : Bool → ℝ) : expect (spin b) f = f b := by
  cases b <;> simp only [expect, avg, spin_true, spin_false] <;> ring

lemma expect_flip (e : ℝ) (b : Bool) (f : Bool → ℝ) :
    expect (gain e * spin b) f = (1-e) * f b + e * f (!b) := by
  cases b <;> simp only [expect, avg, gain, spin_true, spin_false, Bool.not_true,
    Bool.not_false] <;> ring

lemma both_bound {r x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |both r x y| ≤ |r| := by
  have h : |(1 + x + y - x*y) / 2| ≤ 1 := by
    rw [abs_le] at hx hy ⊢
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2),
        mul_nonneg (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ 1+y),
        mul_nonneg (by linarith : 0 ≤ 1+x) (sub_nonneg.mpr hy.2),
        mul_nonneg (sub_nonneg.mpr hx.2) (by linarith : 0 ≤ 1+y)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]
  rw [both, mul_div_assoc, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h

lemma independent_gate (op : Kind) (r t x y : ℝ) :
    expect x (fun b => expect y (fun c =>
      op.coeff r t * spin (op.act b c))) = op.val r t x y := by
  cases op <;> norm_num [expect, avg, Kind.act, Kind.val, Kind.coeff, both, spin] <;> ring

def Margin {n : ℕ} (δ : ℝ) (f : Bits n → Bool) (v : Signal n) : Prop :=
  ∀ x, δ ≤ spin (f x) * v x

lemma margin_iff {n : ℕ} (δ : ℝ) (f : Bits n → Bool) (v : Signal n) :
    Margin δ f v ↔ ∀ x, (1 + δ) / 2 ≤ ticket (v x) (f x) := by
  simp only [Margin, ticket]
  constructor <;> intro h x <;> linarith [h x]

def Reliable (C : (n : ℕ) → Signal n → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ f : Bits n → Bool,
    ∃ v, C n v ∧ Margin δ f v

end ParityNoise

end

/-! A tree has separate children, even if the two trees have identical syntax.
A finite convex hull models the random choice of a complete tree before evaluation. -/
noncomputable section
namespace ParityNoise

def R : ℝ := (Real.sqrt 7 - 1) / 2
def beta : ℝ := (1-R)/2

abbrev Basis := Kind → ℝ → Prop

def pair (r t : ℝ) : Basis := fun op a => a = op.coeff r t

def broad (u : ℝ) : Basis
  | .meet, a => |a| ≤ R
  | .parity, a => |a| ≤ u

inductive Formula (n : ℕ) where
  | bit (i : Fin n)
  | lit (b : Bool)
  | node (op : Kind) (a : ℝ) (left right : Formula n)

namespace Formula
variable {n : ℕ}

def Legal (G : Basis) : Formula n → Prop
  | .bit _ | .lit _ => True
  | .node op a l j => G op a ∧ l.Legal G ∧ j.Legal G

lemma Legal.widen {G H : Basis} (w : ∀ k a, G k a → H k a)
    {f : Formula n} (ok : f.Legal G) : f.Legal H := by
  induction f with
  | bit | lit => trivial
  | node k a f g ih jh =>
    exact ⟨w _ _ ok.1, ih ok.2.1, jh ok.2.2⟩

def eval : Formula n → Signal n
  | .bit i => fun x => spin (x i)
  | .lit b => fun _ => spin b
  | .node op a f g => fun x => op.val a a (f.eval x) (g.eval x)

/-- Independent averaging, first over the entire left occurrence, then over
the entire right occurrence, then over this gate's own output flip. -/
def sample : Formula n → Bits n → (Bool → ℝ) → ℝ
  | .bit i, x, h => h (x i)
  | .lit b, _, h => h b
  | .node op a f g, x, h =>
    f.sample x (fun b => g.sample x (fun c => expect (a * spin (op.act b c)) h))

lemma sample_eq (f : Formula n) (x : Bits n) (h : Bool → ℝ) :
    f.sample x h = expect (f.eval x) h := by
  induction f generalizing h with
  | bit | lit => simp only [eval, sample, expect_point]
  | node op a f g ih jh =>
    simp only [sample, eval, ih, jh]
    cases op <;> norm_num [expect, avg, Kind.act, Kind.val, both, spin] <;> ring

lemma sample_spin (f : Formula n) (x : Bits n) : f.sample x spin = f.eval x := by
  rw [sample_eq, expect_spin]

lemma sample_correct (f : Formula n) (x : Bits n) (b : Bool) :
    f.sample x (fun y => if y = b then 1 else 0) = ticket (f.eval x) b := by
  rw [sample_eq]
  cases b <;> norm_num [expect, avg, ticket]; ring

lemma eval_bound {G : Basis} (hb : ∀ k a, G k a → |a| ≤ 1)
    {f : Formula n} (hf : f.Legal G) (x : Bits n) : |f.eval x| ≤ 1 := by
  induction f with
  | bit | lit => simp [eval]
  | node k a f g ih jh =>
    obtain ⟨ok, fl, gl⟩ := hf
    have ha := hb k a ok
    specialize ih fl
    specialize jh gl
    cases k with
    | meet => exact (both_bound ih jh).trans ha
    | parity =>
      simp only [eval, Kind.val, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg a)
        ((mul_le_of_le_one_right (abs_nonneg _) jh).trans ih)).trans ha

end Formula

def Trees (G : Basis) (n : ℕ) (v : Signal n) :=
  ∃ f : Formula n, f.Legal G ∧ f.eval = v

def mix {X : Type} (p : ℝ) (u v : X → ℝ) := fun x => p*u x + (1-p)*v x

inductive Hull {X : Type} (S : (X → ℝ) → Prop) : (X → ℝ) → Prop where
  | point {v} (h : S v) : Hull S v
  | join {p : ℝ} {u v} (hp : 0 ≤ p) (hp' : p ≤ 1)
      (hu : Hull S u) (hv : Hull S v) : Hull S (mix p u v)

def Mixed (G : Basis) (n : ℕ) := Hull (Trees G n)

abbrev Class := (n : ℕ) → (Bits n → Bool) → Prop

def Supports (C : (n : ℕ) → Signal n → Prop) (F : Class) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ f : Bits n → Bool, F n f →
    ∃ v, C n v ∧ Margin δ f v

def Essential {n : ℕ} (f : Bits n → Bool) (i : Fin n) :=
  ∃ x y : Bits n, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

def Junta {n : ℕ} (k : ℕ) (f : Bits n → Bool) :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ i, Essential f i → i ∈ S

end ParityNoise

end

/-! Finite input decomposition, with the number of relevant bits explicit. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ}

def chooseBit (i : Fin n) (g h : Bits n → Bool) (x : Bits n) :=
  if x i then h x else g x

def OnInputs (S : Finset (Fin n)) (f : Bits n → Bool) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

lemma onInputs_of_essential {S : Finset (Fin n)} {f : Bits n → Bool}
    (hs : ∀ i, Essential f i → i ∈ S) : OnInputs S f := by
  intro x y hag
  suffices step : ∀ D : Finset (Fin n), ∀ w : Bits n,
      (∀ j ∈ S, w j = y j) → (∀ j ∉ D, w j = y j) → f w = f y from
    step Finset.univ x hag (by simp)
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro w _ h
    rw [show w = y from funext fun i => h i (by simp)]
  | @insert i D _ ih =>
    intro w a b
    let u : Bits n := fun j => if j = i then y i else w j
    have eq : f w = f u := by
      by_contra he
      have hi : i ∈ S := hs i ⟨w,u,fun j hj => by simp [u, hj],he⟩
      have wu : w = u := by
        funext j
        by_cases hj : j = i
        · subst j
          simpa [u] using a i hi
        · simp [u, hj]
      exact he (congrArg f wu)
    rw [eq]
    apply ih
    · intro j hj
      by_cases h : j = i
      · subst j
        simp [u]
      · simpa [u, h] using a j hj
    · intro j hj
      by_cases h : j = i
      · subst j
        simp [u]
      · simpa [u,h] using b j (by simp [h,hj])

theorem decompose (P : ℕ → (Bits n → Bool) → Prop)
    (base : ∀ b, P 0 (fun _ => b))
    (step : ∀ k (i : Fin n) g h, P k g → P k h → P (k+1) (chooseBit i g h))
    (S : Finset (Fin n)) (f : Bits n → Bool) (hs : OnInputs S f) : P S.card f := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    let b := f (fun _ => false)
    have he : f = fun _ => b := by funext x; exact hs _ _ (by simp)
    rw [he, Finset.card_empty]
    exact base b
  | @insert i S hi ih =>
    let fix (b : Bool) (x : Bits n) := f (fun j => if j = i then b else x j)
    have ok (b : Bool) : OnInputs S (fix b) := by
      intro x y a
      apply hs
      intro j hj
      by_cases h : j = i
      · simp [h]
      · simp [h, a j ((Finset.mem_insert.mp hj).resolve_left h)]
    have he : f = chooseBit i (fix false) (fix true) := by
      funext x
      have heq : (fun j => if j = i then x i else x j) = x := by
        funext j
        by_cases h : j = i <;> simp [h]
      cases hx : x i <;> rw [hx] at heq <;> unfold chooseBit <;>
        rw [hx] <;> exact congrArg f heq.symm
    rw [he, Finset.card_insert_of_not_mem hi]
    exact step _ i _ _ (ih _ (ok false)) (ih _ (ok true))

lemma all_bits (P : (Bits n → Bool) → Prop)
    (base : ∀ b, P (fun _ => b))
    (step : ∀ (i : Fin n) g h, P g → P h → P (chooseBit i g h))
    (f : Bits n → Bool) : P f :=
  decompose (fun _ => P) base (fun _ => step) Finset.univ f
    (fun _ _ a => congrArg f (funext fun i => a i (Finset.mem_univ _)))

end ParityNoise

end
