import ParityNoise.Wires.Separation
import ParityNoise.Simulation.Accounting
import ParityNoise.Simulation.Sampling

/-! Uniform calibration to a nonzero fixed magnitude. Every signal
enters from below that magnitude. This avoids trying to apply ordinary
AND directly to two weak encodings, which can give the wrong sign. -/
noncomputable section
namespace ParityNoise

def plateau (r t : ℝ) := Real.sqrt ((linear r t-1)/cubic r t)
def floorBias (r t : ℝ) := plateau r t/4
def weakBias (r t : ℝ) := (plateau r t)^2/12
def pace (r t : ℝ) := 1+(linear r t-1)/4

def raiseMean (r t : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | k+1, x => amp r t (raiseMean r t k x)

def Calibrated (d : ℝ) (b : Bool) (x : ℝ) := 3*d/4 ≤ spin b*x ∧ spin b*x ≤ d

namespace Region
variable {r t : ℝ} (h : Region r t)
include h

lemma t_min : 2/3 < t := by
  have w := mul_le_of_le_one_left h.t0 h.r1
  have a : r*t*(1+2*t) ≤ t*3 := mul_le_mul w (by linarith [h.t1])
    (by linarith [h.t0]) h.t0
  linarith only [a,h.gainful]

lemma cubic_pos : 0 < cubic r t := by
  unfold cubic
  have rt := h.rp
  have tp := h.tp
  positivity

lemma mass_one : linear r t - 1 ≤ cubic r t := by
  have a : 1+2*t-t^2 ≤ 2 := by nlinarith [sq_nonneg (1-t)]
  have j := mul_le_mul_of_nonneg_left a (mul_nonneg h.r0 h.t0)
  unfold linear cubic
  linarith only [j,h.rt_bound]

lemma plateau_pos : 0 < plateau r t :=
  Real.sqrt_pos_of_pos (div_pos (sub_pos.mpr h.gain_bound.1) h.cubic_pos)

lemma plateau_sq : cubic r t * plateau r t ^ 2 = linear r t-1 := by
  rw [plateau,Real.sq_sqrt (div_pos (sub_pos.mpr h.gain_bound.1) h.cubic_pos).le,
    mul_div_cancel₀ _ h.cubic_pos.ne']

lemma plateau_le : plateau r t ≤ 1 := by
  have n : plateau r t ^ 2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ h.cubic_pos
    rw [h.plateau_sq,mul_one]
    exact h.mass_one
  nlinarith

lemma floor_pos : 0 < floorBias r t := div_pos h.plateau_pos (by norm_num)
lemma floor_le : floorBias r t ≤ 1 := by unfold floorBias; linarith [h.plateau_le]
lemma weak_pos : 0 < weakBias r t := div_pos (pow_pos h.plateau_pos _) (by norm_num)
lemma pace_gt : 1 < pace r t := by unfold pace; linarith [h.gain_bound.1]

lemma at_plateau : amp r t (plateau r t) = plateau r t := by
  unfold amp
  linarith only [congrArg (fun q => q*plateau r t) h.plateau_sq]

lemma below_plateau {x : ℝ} (a : 0 ≤ x) (s : x ≤ 3*plateau r t/4) :
    pace r t*x ≤ amp r t x := by
  have u : x^2 ≤ 9/16*plateau r t^2 := by
    linarith only [pow_le_pow_left₀ a s 2]
  have m : pace r t ≤ linear r t - cubic r t*x^2 := by
    unfold pace
    linarith only [h.plateau_sq,mul_le_mul_of_nonneg_left u h.cubic_pos.le,h.gain_bound.1]
  unfold amp
  linarith only [mul_le_mul_of_nonneg_right m a]

lemma rise {x : ℝ} (b : Bool) (a : weakBias r t ≤ spin b*x)
    (f : spin b*x ≤ plateau r t) (j : ℕ) :
    min (3*plateau r t/4) ((pace r t)^j*weakBias r t) ≤ spin b*raiseMean r t j x ∧
    spin b*raiseMean r t j x ≤ plateau r t := by
  have y := h.plateau_pos
  have v := h.weak_pos
  have l : 0 < pace r t := by linarith [h.pace_gt]
  induction j with
  | zero =>
    rw [raiseMean,pow_zero,one_mul]
    exact ⟨(min_le_right _ _).trans a,f⟩
  | succ j ih =>
    let m := min (3*plateau r t/4) ((pace r t)^j*weakBias r t)
    have p : 0 ≤ m := le_min (by positivity) (by positivity)
    have u := ih.2.trans h.plateau_le
    rw [raiseMean,amp_spin]
    constructor
    · apply le_trans _ ((h.below_plateau p (min_le_left _ _)).trans (h.mono p ih.1 u))
      unfold m
      rw [pow_succ',mul_assoc,mul_min_of_nonneg _ _ l.le]
      exact min_le_min (by nlinarith [h.pace_gt]) le_rfl
    · exact (h.mono (p.trans ih.1) ih.2 h.plateau_le).trans h.at_plateau.le

lemma calibration :
    ∃ j : ℕ, ∀ b x, weakBias r t ≤ spin b*x → spin b*x ≤ plateau r t →
      Calibrated (plateau r t) b (raiseMean r t j x) := by
  obtain ⟨j,k⟩ := geometric h.pace_gt h.weak_pos (3*plateau r t/4)
  refine ⟨j,?_⟩
  intro b x a f
  have t := h.rise b a f j
  rw [min_eq_left k] at t
  exact t

end Region
end ParityNoise

end

/-! Independent subroutines with exactly counted primitive costs. -/
noncomputable section
namespace ParityNoise
variable {m n k l : ℕ} {r t : ℝ} {v w : Signal n}

lemma Fresh.product (a : Fresh (pair r t) k v) (b : Fresh (pair r t) l w) :
    Fresh (pair r t) (k+l+1) (fun x => t*(v x*w x)) := by
  intro m ρ j g e
  let f : Formula (m+2) := .node .parity t (.bit 0) (.bit (Fin.succ 0))
  let drop : Fin m → Fin (m+2) := fun i => i.succ.succ
  let H := fun y => g (y ∘ Net.liftIndex drop)
  have u : Full (pair r t) (1+j) (m+2) (feed f.eval H) :=
    (e.pull (Net.liftIndex drop)).store (f:=f) trivial ⟨rfl,trivial,trivial⟩
  have c := a m ρ _ _ (b (m+1) (fun i => (ρ i).succ) _ _ u)
  rw [show k+l+1+j = k+(l+(1+j)) by omega]
  convert c using 1
  funext x
  have h (d b : Bool) : Net.push b (Net.push d x) ∘ drop = x := by
    funext i
    simp [drop]
  have q (d : Bool) : Net.push d x ∘ (fun i => (ρ i).succ) = x ∘ ρ := by
    funext i
    simp
  simp only [feed,H,Net.liftIndex_push,h,q,expect,avg,f,Formula.eval,Kind.val,Net.push_zero,
    Net.push_succ,spin_true,spin_false]
  ring

lemma vote_average (r t z : ℝ) :
    cube 3 (fun _ => z) (voteTree r t).eval = amp r t z := by
  simp only [cube,slice,tailMean,voteTree,Formula.eval,Kind.val,Net.push_zero,Net.push_succ,
    spin_true,spin_false]
  unfold both amp linear cubic avg
  ring

lemma Fresh.vote (a : Fresh (pair r t) k v) :
    Fresh (pair r t) (k*3+4) (fun x => amp r t (v x)) := by
  intro m ρ j g e
  let V := voteTree r t
  have h : V.Legal (pair r t) :=
    ⟨rfl,trivial,rfl,⟨rfl,trivial,trivial⟩,rfl,trivial,trivial⟩
  let f := V.pull (lead m 3)
  let H := fun y => g (y ∘ Net.liftIndex (after m 3))
  have b : Full (pair r t) (4+j) (m+3) (feed f.eval H) :=
    (e.pull (Net.liftIndex (after m 3))).store
      (Formula.pull_gated (f:=V) trivial (lead m 3)) (h.pull (lead m 3))
  have u := (a.pull ρ).draws 3 b
  rw [show k*3+4+j = k*3+(4+j) by omega]
  convert u using 1
  funext x
  have z (y : Bits 3) :
      feed f.eval H (stack y x) =
        avg (V.eval y) (g (Net.push false x)) (g (Net.push true x)) := by
    have p : stack y x ∘ after m 3 = x := stack_after y x
    unfold feed f H expect
    simp only [Formula.eval_pull,stack_lead,Net.liftIndex_push,p]
  unfold batch
  simp only [z,cube_avg_base,V,vote_average]
  rfl

def boostCost (k : ℕ) : ℕ → ℕ
  | 0 => k
  | j+1 => boostCost k j*3+4

lemma Fresh.raise (h : Fresh (pair r t) k v) (j : ℕ) :
    Fresh (pair r t) (boostCost k j) (fun x => raiseMean r t j (v x)) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.vote

end ParityNoise

end

/-! A calibrated signal represents the sign of a bit. The AND
preparation is a three-way public mixture. It spends no free inversion. -/
noncomputable section
namespace ParityNoise

def combine (r t : ℝ) : Kind → ℝ → ℝ → ℝ
  | .meet, x, y => (t*plateau r t+x+y)/3
  | .parity, x, y => t*(x*y)

variable {r t x y : ℝ} {b c : Bool}

lemma Region.seed (h : Region r t) (l : floorBias r t ≤ spin b*x) (u : |x| ≤ 1) :
    weakBias r t ≤ spin b*(plateau r t*(t*x)) ∧
    spin b*(plateau r t*(t*x)) ≤ plateau r t := by
  have j := h.plateau_pos
  have e := mul_le_mul_of_nonneg_left l (mul_nonneg j.le h.t0)
  unfold floorBias at e
  unfold weakBias
  constructor
  · linarith only [e,mul_le_mul_of_nonneg_right h.t_min.le (sq_nonneg (plateau r t)),
      sq_nonneg (plateau r t)]
  · have w := (abs_le.mp (abs_prod₁ (spin_abs b).le u)).2
    have a := mul_le_mul_of_nonneg_left w h.t0
    linarith only [mul_le_mul_of_nonneg_left (a.trans (by linarith [h.t1] : t*1 ≤ 1)) j.le]

lemma Region.combine_ok (h : Region r t) (op : Kind)
    (l : Calibrated (plateau r t) b x) (u : Calibrated (plateau r t) c y) :
    weakBias r t ≤ spin (op.act b c)*combine r t op x y ∧
    spin (op.act b c)*combine r t op x y ≤ plateau r t := by
  have a := h.plateau_pos
  have e : plateau r t ^ 2 ≤ plateau r t := by
    rw [sq]; exact mul_le_of_le_one_right a.le h.plateau_le
  unfold weakBias
  cases op with
  | meet =>
    have j := mul_le_mul_of_nonneg_right h.t_min.le a.le
    have k := mul_le_mul_of_nonneg_right h.t1 a.le
    cases b <;> cases c <;>
      norm_num [Calibrated,Kind.act,combine] at l u ⊢ <;>
      constructor <;> linarith
  | parity =>
    have s := (show 0 ≤ 3*plateau r t/4 by positivity)
    have lo := mul_le_mul l.1 u.1 s (s.trans l.1)
    have hi := mul_le_mul l.2 u.2 (s.trans u.1) a.le
    have w := mul_le_mul h.t_min.le lo (by positivity) h.t0
    have g := mul_le_mul h.t1 hi (mul_nonneg (s.trans l.1) (s.trans u.1)) zero_le_one
    rw [Kind.act,spin_xor,combine]
    constructor <;> linarith only [w,g,e,sq_nonneg (plateau r t)]

lemma raise_spin (r t x : ℝ) (b : Bool) (j : ℕ) :
    spin b*raiseMean r t j x = raiseMean r t j (spin b*x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [raiseMean,amp_spin,ih,raiseMean]

end ParityNoise

end

/-! Uniform cost for one fresh bit of an encoded gate, conditional on all
previous bundles. Public random choices are made over entire programs. -/
noncomputable section
namespace ParityNoise

def Prepared (r t : ℝ) (k : ℕ) : Prop :=
  ∀ {n : ℕ} {v w : Signal n}, Slot v → Slot w → ∀ op : Kind,
    ∃ z : Signal n, Fresh (pair r t) k z ∧
      ∀ x b c, floorBias r t ≤ spin b * v x → floorBias r t ≤ spin c * w x →
        3*floorBias r t ≤ spin (op.act b c) * z x

lemma Region.prepare {r t : ℝ} (h : Region r t) : ∃ k : ℕ, Prepared r t k := by
  obtain ⟨j,ij⟩ := h.calibration
  let M := boostCost 1 j
  let L := M+M+1
  let a := fun y => raiseMean r t j (plateau r t*(t*y))
  have init {n : ℕ} {v : Signal n} (e : Slot v) :
      Fresh (pair r t) M (fun x => a (v x)) :=
    (Slot.scaled r t e h.plateau_pos.le h.plateau_le).raise j
  have ok {x : ℝ} {b : Bool} (l : floorBias r t ≤ spin b*x) (u : |x| ≤ 1) :
      Calibrated (plateau r t) b (a x) :=
    ij _ _ (h.seed l u).1 (h.seed l u).2
  refine ⟨boostCost L j, ?_⟩
  intro n v w e f op
  have z : Fresh (pair r t) L (fun x => combine r t op (a (v x)) (a (w x))) := by
    cases op with
    | meet =>
      have c := Fresh.bias n r t h.plateau_pos.le h.plateau_le
      exact Fresh.three (c.grow (show 1 ≤ L by unfold L; omega))
        ((init e).grow (by unfold L; omega)) ((init f).grow (by unfold L; omega))
    | parity => exact (init e).product (init f)
  refine ⟨_,z.raise j,?_⟩
  intro x b c l u
  have a₀ := h.combine_ok op (ok l (e.bound x)) (ok u (f.bound x))
  have g := (ij _ _ a₀.1 a₀.2).1
  unfold floorBias
  linarith only [g]

end ParityNoise

end

/-! A deterministic invariant on the wires currently held by a program.
There is no threshold gate and no operation that tests the invariant. -/
noncomputable section
namespace ParityNoise
variable {n l m : ℕ} {d : ℝ} {x : Bits l} {y : Bits n} {P : Fin n → Signal l}

def Encodes (d : ℝ) (P : Fin n → Signal l) (x : Bits l) (y : Bits n) :=
  ∀ i, d ≤ spin (y i)*P i x

lemma Encodes.access (e : Encodes d P x y) (a : d ≤ 1) (i : Pin n) :
    d ≤ spin (i.get y)*ParityNoise.access P i x := by
  cases i with
  | bit i => exact e i
  | lit b => simpa only [Pin.get,ParityNoise.access,spin_sq] using a

def enlarge (m : ℕ) (P : Fin n → Signal l) : Fin (n+1) → Signal (l+m) :=
  prepend (fun x => meanSpin (x ∘ lead l m)) (fun i x => P i (x ∘ after l m))

lemma enlarge_slots (hm : 0 < m) (a : ∀ i, Slot (P i)) :
    ∀ i, Slot (enlarge m P i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [enlarge,pre_zero]
    exact (mean_slot hm).pull (lead l m)
  · rw [enlarge,pre_succ]
    exact (a j).pull (after l m)

lemma Encodes.push (e : Encodes d P x y) {b : Bool} {z : Bits m}
    (a : d ≤ spin b*meanSpin z) :
    Encodes d (enlarge m P) (stack z x) (Net.push b y) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have f : stack z x ∘ lead l m = z := stack_lead z x
    simpa only [enlarge,pre_zero,Net.push_zero,f] using a
  · have f : stack z x ∘ after l m = x := stack_after z x
    simpa only [enlarge,pre_succ,Net.push_succ,f] using e j

end ParityNoise

end
