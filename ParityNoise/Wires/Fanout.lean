import ParityNoise.Model.Wires
import ParityNoise.Wires.Separation

/-! A syntactic gate-use certificate. A bound source must end in a gate
or a literal. It cannot just rename another wire. Each occurrence of the
bound index in the body counts, including reads under subsequent bindings. -/
noncomputable section
namespace ParityNoise
namespace Net
variable {n m : ℕ}

def uses : {n : ℕ} → Net n → Fin n → ℕ
  | _, .bit i, j => if i = j then 1 else 0
  | _, .lit _, _ => 0
  | _, .node _ p q, j => p.uses j + q.uses j
  | _, .wire p q, j => p.uses j + q.uses j.succ

def emitted : {n : ℕ} → Net n → Prop
  | _, .bit _ => False
  | _, .lit _ | _, .node _ _ _ => True
  | _, .wire _ q => q.emitted

def safe : {n : ℕ} → Net n → Prop
  | _, .bit _ | _, .lit _ => True
  | _, .node _ p q => p.safe ∧ q.safe
  | _, .wire p q => p.safe ∧ p.emitted ∧ q.safe ∧ q.uses 0 ≤ 2

def ready (p : Net n) := p.safe ∧ p.emitted

lemma rename_miss (p : Net n) (ρ : Fin n → Fin m) (j : Fin m)
    (h : ∀ i, ρ i ≠ j) : (p.rename ρ).uses j = 0 := by
  induction p generalizing m with
  | bit i => simp [uses,rename,h]
  | lit => rfl
  | node op f g ih jh => simp [rename,uses,ih _ _ h,jh _ _ h]
  | wire f g ih jh =>
    have z : ∀ i, liftIndex ρ i ≠ j.succ := by
      intro i
      cases i using Fin.cases <;> simp [liftIndex,h,Ne.symm (Fin.succ_ne_zero j)]
    simp [rename,uses,ih _ _ h,jh _ _ z]

lemma rename_uses (p : Net n) (ρ : Fin n → Fin m) (j : Fin m) (i : Fin n)
    (h : ∀ u, ρ u = j ↔ u = i) : (p.rename ρ).uses j = p.uses i := by
  induction p generalizing m with
  | bit k => simp [uses,rename,h]
  | lit => rfl
  | node op f g ih jh => simp only [rename,uses,ih _ _ _ h,jh _ _ _ h]
  | wire f g ih jh =>
    have z : ∀ k, liftIndex ρ k = j.succ ↔ k = i.succ := by
      intro k
      cases k using Fin.cases <;> simp [liftIndex,h,Ne.symm (Fin.succ_ne_zero j),Ne.symm (Fin.succ_ne_zero i)]
    simp only [rename,uses,ih _ _ _ h,jh _ _ _ z]

lemma rename_emitted (p : Net n) (ρ : Fin n → Fin m) :
    (p.rename ρ).emitted ↔ p.emitted := by
  induction p generalizing m with
  | bit | lit | node => rfl
  | wire f g _ ih => exact ih _

lemma rename_safe (p : Net n) (ρ : Fin n → Fin m) (a : p.safe) :
    (p.rename ρ).safe := by
  induction p generalizing m with
  | bit | lit => trivial
  | node op f g ih jh => exact ⟨ih _ a.1,jh _ a.2⟩
  | wire f g ih jh =>
    obtain ⟨b,c,d,e⟩ := a
    have z : ∀ i, liftIndex ρ i = 0 ↔ i = 0 := by
      intro i
      cases i using Fin.cases <;> simp [liftIndex]
    refine ⟨ih _ b,(rename_emitted _ _).mpr c,jh _ d,?_⟩
    exact le_trans (rename_uses _ _ _ _ z).le e

lemma up_safe (p : Net n) (h : p.safe) : p.up.safe := rename_safe _ _ h

@[simp] lemma up_unused (p : Net n) : p.up.uses 0 = 0 :=
  rename_miss _ _ _ (fun _ => Fin.succ_ne_zero _)

lemma lift_twice_unused (p : Net n) : p.up.up.uses (Fin.succ 0) = 0 := by
  exact (rename_uses p.up Fin.succ (Fin.succ 0) 0 (fun _ => Fin.succ_inj)).trans (up_unused p)

/-- The first sample is sent once to the buffer and once to the output.
Its buffered version is sent to the two comparisons. -/
def forkVote (f : Net n) : Net n :=
  .wire f (.wire (.node .parity (.bit 0) (.lit false))
    (.node .parity (.bit (Fin.succ 0)) (.node .meet
      (.node .parity (.bit 0) f.up.up) (.node .parity (.bit 0) f.up.up))))

lemma select_ready {i : Fin n} {z y : Net n} (hz : z.ready) (hy : y.ready) :
    (select i z y).ready := by
  refine ⟨⟨hz.1,hz.2,⟨trivial,trivial,up_safe _ hy.1,trivial⟩,?_⟩,trivial⟩
  change uses (.node .parity (.bit 0)
    (.node .meet (.bit i.succ) (.node .parity y.up (.bit 0)))) 0 ≤ 2
  simp [uses]

lemma fork_ready {p : Net n} (h : p.ready) : p.forkVote.ready := by
  have g := up_safe _ (up_safe p h.1)
  refine ⟨⟨h.1,h.2,⟨⟨trivial,trivial⟩,trivial,
    ⟨trivial,⟨trivial,g⟩,⟨trivial,g⟩⟩,?_⟩,?_⟩,trivial⟩
  · simp [uses]
  · simp only [uses,lift_twice_unused]
    simp

theorem fork_witness :
    ((lit false : Net 1).forkVote).ready ∧
    ¬ ((lit false : Net 1).vote).safe ∧
    ¬ (wire (.bit 0 : Net 1) (.node .parity (.bit 0) (.bit 0))).safe := by
  refine ⟨fork_ready ⟨trivial,trivial⟩,?_,?_⟩
  · simp [vote,safe,uses]
  · simp [safe,emitted]

end Net
end ParityNoise

end

/-! An XOR with false is a real noisy buffer, not a cost-free copy.
Conditioning on its sample before the two comparisons preserves the cubic
coefficient but changes the linear coefficient. -/
noncomputable section
namespace ParityNoise

def forkSlope (r t : ℝ) := r*t*(1+2*t^2)/2
def forkAmp (r t x : ℝ) := forkSlope r t*x - cubic r t*x^3
def forkSize (r t : ℝ) := (forkSlope r t-1)/2

structure ForkRegion (r t : ℝ) : Prop where
  r0 : 0 ≤ r
  r1 : r ≤ 1
  t0 : 0 ≤ t
  t1 : t ≤ 1
  gainful : 2 < r*t*(1+2*t^2)

variable {r t : ℝ} {n : ℕ}

set_option maxHeartbeats 1000000 in
lemma Net.buffered_response (p : Net n) (x : Bits n) (r t : ℝ) :
    p.forkVote.eval r t x = forkAmp r t (p.eval r t x) := by
  simp only [forkVote,eval,Kind.val,expect,avg,push_zero,push_succ,eval_up,
    spin_true,spin_false]
  unfold both forkAmp forkSlope cubic
  ring

lemma fork_signed (r t x : ℝ) (b : Bool) :
    spin b*forkAmp r t x = forkAmp r t (spin b*x) := by
  cases b <;> simp only [spin_true,spin_false,forkAmp] <;> ring

namespace ForkRegion
variable (h : ForkRegion r t)
include h

lemma compare : forkSlope r t ≤ linear r t := by
  have d : 1+2*t^2 ≤ 1+2*t := by nlinarith [h.t0,h.t1]
  unfold forkSlope linear
  linarith only [mul_le_mul_of_nonneg_left d (mul_nonneg h.r0 h.t0)]

lemma region : Region r t := by
  refine ⟨h.r0,h.r1,h.t0,h.t1,?_⟩
  have k := h.compare
  unfold linear forkSlope at k
  linarith [h.gainful]

lemma size_pos : 0 < forkSize r t := by unfold forkSize forkSlope; linarith [h.gainful]
lemma size_le : forkSize r t ≤ 1 := by
  unfold forkSize
  linarith [h.compare,h.region.gain_bound.2]

lemma mono {x y : ℝ} (hx : 0 ≤ x) (e : x ≤ y) (hy : y ≤ 1) :
    forkAmp r t x ≤ forkAmp r t y := by
  have p := mul_nonneg h.r0 h.t0
  have z : 3*cubic r t ≤ forkSlope r t := by
    unfold cubic forkSlope
    have a : t^2 ≤ 1 := by nlinarith [h.t0,h.t1]
    linarith only [mul_le_mul_of_nonneg_left a p]
  have g : y^2+y*x+x^2 ≤ 3 := by nlinarith
  have b : cubic r t*(y^2+y*x+x^2) ≤ forkSlope r t := by
    linarith only [z,mul_le_mul_of_nonneg_left g h.region.cubic_bounds.1]
  unfold forkAmp
  nlinarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr e)]

lemma improve {x : ℝ} (l : 0 ≤ x) (u : x ≤ forkSize r t) :
    (1+forkSize r t)*x ≤ forkAmp r t x := by
  have e : x^2 ≤ forkSize r t := by nlinarith [h.size_le]
  have p := mul_le_of_le_one_left (sq_nonneg x) h.region.cubic_bounds.2.1
  have q : 1+forkSize r t ≤ forkSlope r t-cubic r t*x^2 := by
    have j : 1+2*forkSize r t = forkSlope r t := by unfold forkSize; ring
    linarith only [e,p,j]
  unfold forkAmp
  nlinarith only [mul_le_mul_of_nonneg_right q l]

lemma restore_step {x b : ℝ} (hb : 0 ≤ b)
    (l : min (forkSize r t) b ≤ x) (u : x ≤ 1) :
    min (forkSize r t) ((1+forkSize r t)*b) ≤ forkAmp r t x := by
  by_cases e : b ≤ forkSize r t
  · rw [min_eq_right e] at l
    exact (min_le_right _ _).trans ((h.improve hb e).trans (h.mono hb l u))
  · rw [min_eq_left (le_of_not_ge e)] at l
    have p := h.size_pos.le
    exact (min_le_left _ _).trans ((show forkSize r t ≤ (1+forkSize r t)*forkSize r t
      by nlinarith).trans ((h.improve p le_rfl).trans (h.mono p l u)))

end ForkRegion
end ParityNoise

end
