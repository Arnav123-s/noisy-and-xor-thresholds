import ParityNoise.Banks.Forests
import ParityNoise.Bounds.Collapse
import ParityNoise.Model.Profile

/-! A topologically ordered program. A binding can be a single gate or
a whole fresh tree. The continuation may read any old slot, bypass any
number of later gates, and use a slot on both pins of a gate. -/
noncomputable section
namespace ParityNoise

namespace Formula
variable {n : ℕ}

def reads : Formula n → Fin n → ℕ
  | .bit i, j => if i = j then 1 else 0
  | .lit _, _ => 0
  | .node _ _ p q, j => p.reads j + q.reads j

def gated : Formula n → Prop
  | .bit _ | .lit _ => False
  | .node _ _ _ _ => True

end Formula

inductive Program : ℕ → Type where
  | output {n : ℕ} (f : Formula n) : Program n
  | store {n : ℕ} (f : Formula n) (rest : Program (n+1)) : Program n

namespace Program
variable {n : ℕ}

def Legal (G : Basis) : {n : ℕ} → Program n → Prop
  | _, .output f => f.Legal G
  | _, .store f q => f.gated ∧ f.Legal G ∧ q.Legal G

def uses : {n : ℕ} → Program n → Fin n → ℕ
  | _, .output f, j => f.reads j
  | _, .store f p, j => f.reads j + p.uses j.succ

def shared : {n : ℕ} → Program n → ℕ
  | _, .output _ => 0
  | _, .store _ q => q.shared + if 2 ≤ q.uses 0 then 1 else 0

def eval : {n : ℕ} → Program n → Signal n
  | _, .output f => f.eval
  | _, .store f q => fun x => expect (f.eval x) (fun b => q.eval (Net.push b x))

def sample : {n : ℕ} → Program n → Bits n → (Bool → ℝ) → ℝ
  | _, .output f, x, h => f.sample x h
  | _, .store f q, x, h => f.sample x (fun b => q.sample (Net.push b x) h)

lemma sample_eq (p : Program n) (x : Bits n) (h : Bool → ℝ) :
    p.sample x h = expect (p.eval x) h := by
  induction p with
  | output f => exact Formula.sample_eq f x h
  | store f q ih =>
    simp only [sample,eval,Formula.sample_eq,ih,expect,avg]
    ring

lemma sample_correct (p : Program n) (x : Bits n) (b : Bool) :
    p.sample x (fun z => if z = b then 1 else 0) = ticket (p.eval x) b := by
  rw [sample_eq]
  cases b <;> norm_num [expect,avg,ticket]; ring

end Program

def Shared (G : Basis) (s n : ℕ) : Signal n → Prop :=
  Hull fun v => ∃ p : Program n, p.Legal G ∧ p.shared ≤ s ∧ p.eval = v

end ParityNoise

end

/-! A sampled AND feeds a first XOR and also skips it to feed the
output XOR. Only the AND is charged. Recomputing it changes the answer. -/
noncomputable section
namespace ParityNoise.Witness
open Formula

def jumpAnd : Formula 2 := node .meet (3/4) (.bit 0) (.bit (Fin.succ 0))
def crossed (m : ℕ) : Formula (m+2) := node .parity (63/64) (.bit 0) (.bit (Fin.succ 0))

def skipWire : Program 2 := .store jumpAnd (.store (crossed 1) (.output (crossed 2)))
def recompute : Program 2 := .output
  (node .parity (63/64) (node .parity (63/64) jumpAnd (.bit 0)) jumpAnd)

theorem skip_counts :
    skipWire.Legal (broad (63/64)) ∧ skipWire.shared = 1 ∧ skipWire.uses 0 = 2 ∧
    recompute.Legal (broad (63/64)) ∧ recompute.shared = 0 ∧ recompute.uses 0 = 3 := by
  have l : jumpAnd.Legal (broad (63/64)) := by
    refine ⟨?_,trivial,trivial⟩
    change |(3:ℝ)/4| ≤ R
    rw [abs_le]
    constructor <;> linarith [R_lo]
  have w : broad (63/64) .parity (63/64) := (abs_of_pos (by norm_num : (0:ℝ)<63/64)).le
  exact ⟨⟨trivial,l,trivial,⟨w,trivial,trivial⟩,w,trivial,trivial⟩,by decide,by decide,
    ⟨w,⟨w,l,trivial⟩,l⟩,rfl,by decide⟩

theorem skip_effect (x : Bits 2) :
    skipWire.eval x = (63/64)^2 * spin (x 0) ∧
    recompute.eval x = (63/64)^2 * (3/4)^2 * spin (x 0) := by
  simp only [skipWire,recompute,jumpAnd,crossed,Program.eval,expect,avg,Formula.eval,
    Kind.val,Net.push_zero,Net.push_succ,spin_true,spin_false]
  cases x 0 <;> cases x (Fin.succ 0) <;> norm_num [both]

theorem skip_conditioning :
    ticket (jumpAnd.eval (fun _ => false)) false = 7/8 ∧
    ticket (jumpAnd.eval (fun _ => true)) false = 1/8 ∧
    skipWire.eval (fun _ => false) > recompute.eval (fun _ => false) := by
  rw [(skip_effect _).1,(skip_effect _).2]
  norm_num [jumpAnd,Formula.eval,Kind.val,both,ticket]

end ParityNoise.Witness

end

/-! Count each primitive gate, including every gate inside a formula
stored as a block. The ideal source language is an ordinary topological
listing with two-input gates, constants and unrestricted references. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ}

def Formula.size : Formula n → ℕ
  | .bit _ | .lit _ => 0
  | .node _ _ p q => p.size + q.size + 1

def Program.size : {n : ℕ} → Program n → ℕ
  | _, .output f => f.size
  | _, .store f q => f.size + q.size

def Full (G : Basis) (k n : ℕ) : Signal n → Prop :=
  Hull fun v => ∃ p : Program n, p.Legal G ∧ p.size ≤ k ∧ p.eval = v

inductive Pin (n : ℕ) where
  | bit (i : Fin n)
  | lit (b : Bool)

def Pin.get : Pin n → Bits n → Bool
  | .bit i, x => x i
  | .lit b, _ => b

inductive Ideal : ℕ → Type where
  | output {n : ℕ} (i : Pin n) : Ideal n
  | gate {n : ℕ} (op : Kind) (i j : Pin n) (rest : Ideal (n+1)) : Ideal n

def Ideal.size : {n : ℕ} → Ideal n → ℕ
  | _, .output _ => 0
  | _, .gate _ _ _ q => q.size + 1

def Ideal.eval : {n : ℕ} → Ideal n → Bits n → Bool
  | _, .output i, x => i.get x
  | _, .gate op i j q, x => q.eval (Net.push (op.act (i.get x) (j.get x)) x)

namespace Witness

def cleanSkip : Ideal 2 :=
  .gate .meet (.bit 0) (.bit (Fin.succ 0))
    (.gate .parity (.bit 0) (.bit (Fin.succ 0))
      (.gate .parity (.bit 0) (.bit (Fin.succ 0)) (.output (.bit 0))))

theorem cost_witness :
    cleanSkip.size = 3 ∧ (∀ x, cleanSkip.eval x = x 0) ∧
    skipWire.size = 3 ∧ skipWire.shared = 1 ∧
    recompute.size = 4 ∧ recompute.shared = 0 := by
  refine ⟨rfl,?_,rfl,skip_counts.2.1,rfl,rfl⟩
  intro x
  simp only [cleanSkip,Ideal.eval,Pin.get,Kind.act,Net.push_zero,Net.push_succ]
  cases x 0 <;> cases x (Fin.succ 0) <;> rfl

theorem weak_and_wrong :
    spin (true && true) * both (3/4) (-1/10) (-1/10) < 0 := by norm_num [both]

theorem same_draw_not_fresh :
    expect (1/2) (fun b => spin b * spin b) = 1 ∧
    expect (1/2) (fun b => expect (1/2) (fun c => spin b * spin c)) = 1/4 := by
  norm_num [expect,avg]

end Witness
end ParityNoise

end

/-! A linear ideal parity implementation. Resource comparisons below
use the very same primitive gate basis for both inequalities. -/
noncomputable section
namespace ParityNoise
variable {n m s : ℕ} {G H : Basis} {v : Signal n}

lemma parity_program (S : Finset (Fin m)) (ρ : Fin m → Fin n) (pin : Pin n) :
    ∃ p : Ideal n, p.size = S.card ∧
      ∀ x, spin (p.eval x) = spin (pin.get x) * ∏ i ∈ S, spin (x (ρ i)) := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    refine ⟨.output pin,rfl,?_⟩
    simp [Ideal.eval]
  | @insert i S a ih =>
    obtain ⟨p,e,b⟩ := ih (n:=n+1) (fun j => (ρ j).succ) (.bit 0)
    refine ⟨.gate .parity pin (.bit (ρ i)) p,?_,?_⟩
    · rw [Ideal.size,e,Finset.card_insert_of_not_mem a]
    · intro x
      rw [Ideal.eval,b,Finset.prod_insert a]
      simp only [Pin.get,Net.push_zero,Net.push_succ,Kind.act,spin_xor,mul_assoc]

theorem ideal_parity (n : ℕ) : ∃ p : Ideal n, p.size = n ∧ p.eval = fullParity n := by
  obtain ⟨p,e,b⟩ := parity_program (Finset.univ : Finset (Fin n)) id (.lit false)
  refine ⟨p,by simpa using e,?_⟩
  funext x
  have h : spin (p.eval x) = spin (fullParity n x) := by
    simpa only [Pin.get,spin_false,one_mul,id_eq,fullParity,parity_spin] using b x
  cases u : p.eval x <;> cases w : fullParity n x <;>
    first | rfl | norm_num [u,w] at h

lemma Program.Legal.widen {p : Program n} (a : ∀ op x, G op x → H op x)
    (h : p.Legal G) : p.Legal H := by
  induction p with
  | output f => exact Formula.Legal.widen a (f:=f) h
  | store f p ih => exact ⟨h.1,Formula.Legal.widen a (f:=f) h.2.1,ih h.2.2⟩

lemma Shared.widen (a : ∀ op x, G op x → H op x) (h : Shared G s n v) :
    Shared H s n v := by
  refine Hull.mono ?_ h
  rintro _ ⟨p,hp,e,rfl⟩
  exact ⟨p,hp.widen a,e,rfl⟩

end ParityNoise

end
