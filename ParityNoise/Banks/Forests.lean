import ParityNoise.Model.Wires
import ParityNoise.Model.Profile
import ParityNoise.Bounds.Collapse
import Mathlib.Algebra.BigOperators.Fin

/-! One round supplies an arbitrary finite bank of independent tree
evaluations to the remaining computation. Any output can be read any number
of times there. A repeated read refers to the same bit, never a new draw. -/
noncomputable section
namespace ParityNoise

abbrev Means (m : ℕ) := Fin m → ℝ

def tailMean {m : ℕ} (a : Means (m+1)) : Means m := fun i => a i.succ

def slice {m : ℕ} (f : Signal (m+1)) (b : Bool) : Signal m :=
  fun y => f (Net.push b y)

def cube : (m : ℕ) → Means m → Signal m → ℝ
  | 0, _, f => f (fun _ => false)
  | m+1, a, f => avg (a 0) (cube m (tailMean a) (slice f false))
      (cube m (tailMean a) (slice f true))

def gather {n m : ℕ} (bank : Fin m → Formula n) (f : Signal m) : Signal n :=
  fun x => cube m (fun i => (bank i).eval x) f

def Rounds (G : Basis) : ℕ → (n : ℕ) → Signal n → Prop
  | 0, n => Mixed G n
  | d+1, n => Hull (fun v => ∃ (m : ℕ) (bank : Fin m → Formula n) (f : Signal m),
      (∀ i, (bank i).Legal G) ∧ Rounds G d m f ∧ v = gather bank f)

variable {n m : ℕ}
lemma cube_const (a : Means m) (b : ℝ) : cube m a (fun _ => b) = b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [cube]
    change avg _ (cube m _ (fun _ => b)) (cube m _ (fun _ => b)) = b
    rw [ih]
    unfold avg
    ring

namespace Witness

def bankCopy (m : ℕ) : Fin (m+2) → Formula 2 := fun _ => coinTree

def samePin (m : ℕ) : Formula (m+2) := .node .parity 1 (.bit 0) (.bit 0)
def nextPin (m : ℕ) : Formula (m+2) := .node .parity 1 (.bit 0) (.bit (Fin.succ 0))

lemma coin_legal : coinTree.Legal (broad 1) := by
  refine ⟨?_,trivial,trivial⟩
  change |(3:ℝ)/4| ≤ R
  rw [abs_of_pos (show (0:ℝ)<3/4 by norm_num)]
  linarith [R_lo]

theorem bank_witness (m : ℕ) :
    Rounds (broad 1) 1 2 (gather (bankCopy m) (samePin m).eval) ∧
    Rounds (broad 1) 1 2 (gather (bankCopy m) (nextPin m).eval) ∧
    ∀ x, gather (bankCopy m) (samePin m).eval x = 1 ∧
      gather (bankCopy m) (nextPin m).eval x = 9/16 := by
  have L : broad 1 .parity 1 := abs_one.le
  constructor
  · exact Hull.point ⟨m+2,bankCopy m,_,fun _ => coin_legal,
      Hull.point ⟨samePin m,⟨L,trivial,trivial⟩,rfl⟩,rfl⟩
  constructor
  · exact Hull.point ⟨m+2,bankCopy m,_,fun _ => coin_legal,
      Hull.point ⟨nextPin m,⟨L,trivial,trivial⟩,rfl⟩,rfl⟩
  intro x
  have es : (samePin m).eval = fun _ => 1 := by
    funext y
    simp [samePin,Formula.eval,Kind.val]
  constructor
  · rw [es,gather,cube_const]
  · unfold gather
    rw [cube,cube,cube]
    have hs (b c : Bool) :
        slice (slice (nextPin m).eval b) c = fun _ => spin b * spin c := by
      funext y
      simp only [slice,nextPin,Formula.eval,Kind.val,Net.push_zero,Net.push_succ,one_mul]
    simp only [hs,cube_const]
    norm_num [tailMean,bankCopy,coinTree,Formula.eval,Kind.val,both,avg]

end Witness
end ParityNoise

end

/-! An actual parity, full sensitivity at a single assignment, and the
cost of relaxing the uniform-margin or positive-noise condition. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ}

def gapBit (x y : Bool) : ℝ := if x = y then 0 else 1

def charge (c : Fin n → ℝ) (x y : Bits n) : ℝ :=
  ∑ i, c i * gapBit (x i) (y i)

def LocalCost (K : ℝ) (v : Signal n) (x : Bits n) : Prop :=
  ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≤ K ∧
    ∀ y, |v x - v y| ≤ charge c x y

def parityOf (S : Finset (Fin n)) (x : Bits n) : Bool :=
  decide ((∏ i ∈ S, spin (x i)) = -1)

def fullParity (n : ℕ) : Bits n → Bool := parityOf Finset.univ

lemma parity_spin (S : Finset (Fin n)) (x : Bits n) :
    spin (parityOf S x) = ∏ i ∈ S, spin (x i) := by
  have e : (∏ i ∈ S, spin (x i)) = 1 ∨ (∏ i ∈ S, spin (x i)) = -1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi]
      rcases ih with e|e <;> rw [e] <;> cases x i <;> norm_num
  unfold parityOf
  rcases e with e|e <;> simp [e]; norm_num

namespace Witness

theorem sensitivity (i : Fin n) : fullParity n (fun _ => false) = false ∧
    fullParity n (token i) = true ∧
    ∀ c : Fin n → ℝ, charge c (fun _ => false) (token i) = c i := by
  have ht : (∏ j, spin (token i j)) = -1 := by
    rw [Finset.prod_eq_single i]
    · simp [token]
    · intro j _ hj
      simp [token,hj]
    · simp
  refine ⟨by norm_num [fullParity,parityOf],by simp [fullParity,parityOf,ht],?_⟩
  intro c
  rw [charge,Finset.sum_eq_single i]
  · simp [token,gapBit]
  · intro j _ hj
    simp [token,gapBit,hj]
  · simp

lemma raw_parity (r t : ℝ) (S : Finset (Fin n)) :
    ∃ p : Formula n, p.Legal (pair r t) ∧
      ∀ x, p.eval x = t^S.card * ∏ i ∈ S, spin (x i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.lit false,trivial, by simp [Formula.eval]⟩
  | @insert i S hi ih =>
    obtain ⟨p,hp,ep⟩ := ih
    refine ⟨.node .parity t (.bit i) p,⟨rfl,trivial,hp⟩,?_⟩
    intro x
    simp only [Formula.eval,Kind.val,ep,Finset.prod_insert hi,
      Finset.card_insert_of_not_mem hi,pow_succ]
    ring

theorem zero_round_bias (r t : ℝ) (n : ℕ) :
    ∃ v, Rounds (pair r t) 0 n v ∧
      ∀ x, spin (fullParity n x) * v x = t^n := by
  obtain ⟨p,hp,ep⟩ := raw_parity r t (Finset.univ : Finset (Fin n))
  refine ⟨p.eval,Hull.point ⟨p,hp,rfl⟩,?_⟩
  intro x
  rw [ep,Finset.card_univ,Fintype.card_fin,← parity_spin]
  unfold fullParity
  rw [mul_left_comm,spin_sq,mul_one]

theorem zero_round_perfect (r : ℝ) (n : ℕ) :
    ∃ v, Rounds (pair r 1) 0 n v ∧ Margin 1 (fullParity n) v := by
  obtain ⟨v,hv,h⟩ := zero_round_bias r 1 n
  exact ⟨v,hv,fun x => by rw [h,one_pow]⟩

theorem nonuniform_bias (r t : ℝ) (p : 0 < t) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ v, Rounds (pair r t) 0 n v ∧ Margin δ (fullParity n) v := by
  obtain ⟨v,hv,h⟩ := zero_round_bias r t n
  exact ⟨t^n,by positivity,v,hv,fun x => (h x).ge⟩

end Witness
end ParityNoise

end

/-! If the nonlinear gain cap is removed, even a basis with no
parity gates can have unbounded one-point sensitivity at round zero. -/
noncomputable section
namespace ParityNoise.Witness
open Formula
variable {n : ℕ}

def pureNand : Basis
  | .meet, a => a = -1
  | .parity, _ => False

def nd (p q : Formula n) := node .meet (-1) p q

lemma nd_legal {p q : Formula n} (a : p.Legal pureNand) (b : q.Legal pureNand) :
    (nd p q).Legal pureNand := ⟨rfl,a,b⟩

def rawXor (p q : Formula n) :=
  nd (nd p (nd p q)) (nd q (nd p q))

lemma rawXor_eval {x : Bits n} {p q : Formula n} {b c : Bool}
    (hp : p.eval x = spin b) (hq : q.eval x = spin c) :
    (rawXor p q).eval x = spin (b ^^ c) := by
  cases b <;> cases c <;>
    norm_num [rawXor,nd,eval,Kind.val,both,hp,hq]

theorem cap_removed (S : Finset (Fin n)) :
    ∃ p : Formula n, p.Legal pureNand ∧ ∀ x, p.eval x = spin (parityOf S x) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨lit false,trivial,by simp [parity_spin,eval]⟩
  | @insert i S hi ih =>
    obtain ⟨p,hp,ep⟩ := ih
    have b : (bit i).Legal pureNand := trivial
    have d := nd_legal b hp
    refine ⟨rawXor (bit i) p,nd_legal (nd_legal b d) (nd_legal hp d),?_⟩
    intro x
    rw [rawXor_eval (b:=x i) (p:=bit i) rfl (ep x),spin_xor,parity_spin,
      parity_spin,Finset.prod_insert hi]

end ParityNoise.Witness

end
