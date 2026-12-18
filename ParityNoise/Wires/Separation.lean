import ParityNoise.Model.Profile
import ParityNoise.Model.Wires
import ParityNoise.Model.Basis
import ParityNoise.Bounds.Collapse

/-! A scalar amplification lemma for the shared-wire construction. -/
noncomputable section
namespace ParityNoise

structure Region (r t : ℝ) : Prop where
  r0 : 0 ≤ r
  r1 : r ≤ 1
  t0 : 0 ≤ t
  t1 : t ≤ 1
  gainful : 2 < r*t*(1+2*t)

def linear (r t : ℝ) := r*t*(1+2*t)/2
def cubic (r t : ℝ) := r*t*t^2/2
def amp (r t x : ℝ) := linear r t*x - cubic r t*x^3
def bandSize (r t : ℝ) := (linear r t-1)/2
def loss (r t : ℝ) := r*t*t

namespace Region
variable {r t : ℝ} (h : Region r t)
include h

lemma rp : 0 < r := by
  obtain ⟨a,b,c,d,e⟩ := h
  by_contra! l
  rw [le_antisymm l a] at e
  norm_num at e

lemma tp : 0 < t := by
  obtain ⟨a,b,c,d,e⟩ := h
  by_contra! l
  rw [le_antisymm l c] at e
  norm_num at e

lemma rt_bound : r*t ≤ 1 := mul_le_one₀ h.r1 h.t0 h.t1

lemma loss_pos : 0 < loss r t := mul_pos (mul_pos h.rp h.tp) h.tp

lemma gain_bound : 1 < linear r t ∧ linear r t ≤ 3/2 := by
  unfold linear
  constructor
  · linarith [h.gainful]
  · have w := mul_le_mul h.rt_bound (show 1+2*t ≤ 3 by linarith [h.t1])
      (by linarith [h.t0]) zero_le_one
    linarith only [w]

lemma band_pos : 0 < bandSize r t := by unfold bandSize; linarith [h.gain_bound.1]

lemma band_le : bandSize r t ≤ 1 := by unfold bandSize; linarith [h.gain_bound.2]

lemma cubic_bounds :
    0 ≤ cubic r t ∧ cubic r t ≤ 1 ∧ 3*cubic r t ≤ linear r t := by
  have p := mul_nonneg h.r0 h.t0
  have q : t^2 ≤ 1 := by nlinarith [h.t0,h.t1]
  have g : 3*t^2 ≤ 1+2*t := by nlinarith [h.t0,h.t1]
  unfold cubic linear
  refine ⟨by positivity,?_,?_⟩
  · linarith only [mul_le_one₀ h.rt_bound (sq_nonneg t) q]
  · linarith only [mul_le_mul_of_nonneg_left g p]

lemma mono {x y : ℝ} (hx : 0 ≤ x) (he : x ≤ y) (hy : y ≤ 1) :
    amp r t x ≤ amp r t y := by
  have g : y^2+y*x+x^2 ≤ 3 := by nlinarith
  have w : cubic r t*(y^2+y*x+x^2) ≤ linear r t := by
    linarith only [mul_le_mul_of_nonneg_left g h.cubic_bounds.1,h.cubic_bounds.2.2]
  unfold amp
  nlinarith only [mul_le_mul_of_nonneg_left w (sub_nonneg.mpr he)]

lemma boost {x : ℝ} (l : 0 ≤ x) (u : x ≤ bandSize r t) :
    (1+bandSize r t)*x ≤ amp r t x := by
  have e : x^2 ≤ bandSize r t := by nlinarith [h.band_le]
  have c := mul_le_of_le_one_left (sq_nonneg x) h.cubic_bounds.2.1
  have k : 1+bandSize r t ≤ linear r t-cubic r t*x^2 := by
    have d : 1+2*bandSize r t = linear r t := by unfold bandSize; ring
    linarith only [e,c,d]
  unfold amp
  nlinarith only [mul_le_mul_of_nonneg_right k l]

lemma threshold_step {x b : ℝ} (hb : 0 ≤ b)
    (l : min (bandSize r t) b ≤ x) (u : x ≤ 1) :
    min (bandSize r t) ((1+bandSize r t)*b) ≤ amp r t x := by
  by_cases e : b ≤ bandSize r t
  · rw [min_eq_right e] at l
    exact (min_le_right _ _).trans ((h.boost hb e).trans (h.mono hb l u))
  · rw [min_eq_left (le_of_not_ge e)] at l
    have p := h.band_pos.le
    exact (min_le_left _ _).trans ((show bandSize r t ≤ (1+bandSize r t)*bandSize r t
      by nlinarith).trans ((h.boost p le_rfl).trans (h.mono p l u)))

end Region

lemma geometric {q x : ℝ} (hq : 1 < q) (hx : 0 < x) (b : ℝ) :
    ∃ k : ℕ, b ≤ q^k*x := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (b/x) hq
  exact ⟨k, ((div_lt_iff₀ hx).mp hk).le⟩

lemma amp_spin (r t x : ℝ) (b : Bool) : spin b*amp r t x = amp r t (spin b*x) := by
  cases b <;> simp only [spin_true,spin_false,amp] <;> ring

end ParityNoise

end

/-! Exact laws of the two shared-wire gadgets. The selector always receives
a raw input. The other copies of a vote source are fresh circuits. -/
noncomputable section
namespace ParityNoise
namespace Net
variable {r t : ℝ} {n : ℕ}

lemma bounded (h : Region r t) (f : Net n) (x : Bits n) : |f.eval r t x| ≤ 1 := by
  have br : |r| ≤ 1 := by rw [abs_of_nonneg h.r0]; exact h.r1
  have bt : |t| ≤ 1 := by rw [abs_of_nonneg h.t0]; exact h.t1
  induction f with
  | bit | lit => simp [eval]
  | node op f g ih jh =>
    cases op with
    | meet => exact (both_bound (ih x) (jh x)).trans br
    | parity => exact abs_prod₁ bt (abs_prod₁ (ih x) (jh x))
  | wire f g ih jh =>
    have p := abs_le.mp (ih x)
    have a := abs_le.mp (jh (push false x))
    have b := abs_le.mp (jh (push true x))
    have l : 0 ≤ 1+f.eval r t x := by linarith
    have u : 0 ≤ 1-f.eval r t x := by linarith
    rw [eval,abs_le]
    unfold expect avg
    dsimp only
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left a.1 l,mul_le_mul_of_nonneg_left b.1 u]
    · nlinarith only [mul_le_mul_of_nonneg_left a.2 l,mul_le_mul_of_nonneg_left b.2 u]

lemma vote_response (f : Net n) (x : Bits n) (r t : ℝ) :
    f.vote.eval r t x = amp r t (f.eval r t x) := by
  simp only [vote,eval,Kind.val,expect,avg,push_zero,eval_up,spin_true,spin_false]
  unfold both amp linear cubic
  ring

lemma select_response (i : Fin n) (z y : Net n) (x : Bits n) (r t : ℝ) :
    (select i z y).eval r t x =
      if x i then loss r t * y.eval r t x else r*t * z.eval r t x := by
  simp only [select,eval,Kind.val,expect,avg,push_zero,push_succ,eval_up,spin_true,spin_false]
  cases x i <;> simp [spin,both,loss] <;> ring

lemma select_margin (h : Region r t) (i : Fin n) {z y : Net n}
    {g j : Bits n → Bool} {b : ℝ} (p : 0 ≤ b)
    (hz : Margin b g (z.eval r t)) (hy : Margin b j (y.eval r t)) :
    Margin (loss r t * b) (chooseBit i g j) ((select i z y).eval r t) := by
  intro x
  rw [select_response,chooseBit]
  have l := h.loss_pos.le
  cases x i with
  | true =>
    simp only [if_true]
    nlinarith only [mul_le_mul_of_nonneg_left (hy x) l]
  | false =>
    simp only [Bool.false_eq_true,if_false]
    have u := mul_nonneg h.r0 h.t0
    have q : loss r t ≤ r*t := mul_le_of_le_one_right u h.t1
    nlinarith only [mul_le_mul_of_nonneg_right q p,mul_le_mul_of_nonneg_left (hz x) u]

def rounds (f : Net n) : ℕ → Net n
  | 0 => f
  | k+1 => (f.rounds k).vote

lemma round_margin (h : Region r t) {f : Net n} {g : Bits n → Bool} {b : ℝ}
    (p : 0 ≤ b) (e : Margin b g (f.eval r t)) (k : ℕ) :
    Margin (min (bandSize r t) ((1+bandSize r t)^k*b)) g ((f.rounds k).eval r t) := by
  intro x
  induction k with
  | zero =>
    rw [pow_zero,one_mul, rounds]
    exact (min_le_right _ _).trans (e x)
  | succ k ih =>
    have a : 0 ≤ (1+bandSize r t)^k*b := by have := h.band_pos; positivity
    have u : spin (g x)*(f.rounds k).eval r t x ≤ 1 :=
      (abs_le.mp (abs_prod₁ (spin_abs _).le (bounded h (f.rounds k) x))).2
    rw [rounds,vote_response,amp_spin,pow_succ',mul_assoc]
    exact h.threshold_step a ih u

lemma restore (h : Region r t) {f : Net n} {g : Bits n → Bool} {b : ℝ}
    (p : 0 < b) (e : Margin b g (f.eval r t)) :
    ∃ c : Net n, Margin (bandSize r t) g (c.eval r t) := by
  obtain ⟨k,hk⟩ := geometric (show 1 < 1+bandSize r t by linarith [h.band_pos])
    p (bandSize r t)
  have m := round_margin h p.le e k
  rw [min_eq_left hk] at m
  exact ⟨_,m⟩

end Net
end ParityNoise

end

/-! A normalized Walsh test for the mod-two inner product. Adjacent bits
form a pair. Each new pair doubles the required score at fixed margin
but leaves a signed character's absolute score equal to one. -/
noncomputable section
namespace ParityNoise
open Net (push)
variable {m : ℕ}

/-- Inputs in the order a₁,b₁,a₂,b₂,... -/
def dotBit : (m : ℕ) → Bits (2*m) → Bool
  | 0, _ => false
  | k+1, x => (x 0 && x (Fin.succ 0)) ^^ dotBit k (fun j => x j.succ.succ)

lemma dot_push (b c : Bool) (x : Bits (2*m)) :
    dotBit (m+1) (push b (push c x)) = ((b && c) ^^ dotBit m x) := by
  rw [dotBit,Net.push_zero,Net.push_succ,Net.push_zero]
  have e : (fun i : Fin (2*m) => push b (push c x) i.succ.succ) = x := by
    funext i
    rw [Net.push_succ,Net.push_succ]
  rw [e]

def blockVal (f : Signal (2*(m+1))) (b c : Bool) : Signal (2*m) :=
  fun x => f (push b (push c x))

def score : (m : ℕ) → Signal (2*m) → ℝ
  | 0, v => v (fun _ => false)
  | k+1, v =>
    (score k (blockVal v false false) + score k (blockVal v false true) +
     score k (blockVal v true false) - score k (blockVal v true true))/2

lemma score_scale (c : ℝ) (v : Signal (2*m)) :
    score m (fun x => c*v x) = c*score m v := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hh (i j : Bool) :
        blockVal (fun x => c*v x) i j = fun x => c*blockVal v i j x := rfl
    simp only [score,hh,ih]
    ring

lemma score_mix (p : ℝ) (u v : Signal (2*m)) :
    score m (mix p u v) = p*score m u+(1-p)*score m v := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hh (b c : Bool) :
        blockVal (mix p u v) b c = mix p (blockVal u b c) (blockVal v b c) := rfl
    simp only [score,hh,ih]
    ring

def phase (a b : Bool) := spin (a && b)

lemma phase_mul (a b c : Bool) : phase (a ^^ b) c = phase a c * phase b c := by
  cases a <;> cases b <;> cases c <;> norm_num [phase,spin]

lemma split_character {k : ℕ} {v : Signal (k+1)} (h : Character (k+1) v) :
    ∃ (a : Bool) (u : Signal k), Character k u ∧
      ∀ b x, v (push b x) = phase a b * u x := by
  induction h with
  | sign b =>
    refine ⟨false,_,.sign b,?_⟩
    intro i x
    simp [phase]
  | var i =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨true,_,.sign false,?_⟩
      intro b x
      simp [phase]
    | succ i =>
      refine ⟨false,_,.var i,?_⟩
      intro b x
      simp [phase]
  | prod _ _ ih jh =>
    obtain ⟨a,u,hu,fu⟩ := ih
    obtain ⟨b,w,hw,fw⟩ := jh
    refine ⟨a ^^ b,_,.prod hu hw,?_⟩
    intro c x
    simp only [fu,fw,phase_mul]
    ring

lemma character_abs {n : ℕ} {v : Signal n} (h : Character n v) (x : Bits n) :
    |v x| = 1 := by induction h <;> simp_all [abs_mul]

lemma character_score {v : Signal (2*m)} (h : Character (2*m) v) : |score m v| = 1 := by
  induction m with
  | zero => exact character_abs h _
  | succ m ih =>
    obtain ⟨a,u,hu,eu⟩ := split_character (k:=2*m+1) h
    obtain ⟨b,w,hw,ew⟩ := split_character (k:=2*m) hu
    have d (i j : Bool) :
        blockVal v i j = fun x => (phase a i*phase b j)*w x := by
      funext x
      simp only [blockVal,eu,ew,mul_assoc]
    specialize ih hw
    rw [score]
    simp only [d, score_scale]
    cases a <;> cases b <;> norm_num [phase,spin] <;> ring_nf <;> simpa using ih

lemma hull_score {v : Signal (2*m)} (h : AffineHull (2*m) v) : |score m v| ≤ 1 := by
  unfold AffineHull at h
  induction h with
  | point h => exact (character_score h).le
  | @join p f g hp hq _ _ ih jh =>
    rw [score_mix]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hq)]
    nlinarith only [mul_le_mul_of_nonneg_left ih hp,mul_le_mul_of_nonneg_left jh
      (sub_nonneg.mpr hq)]

end ParityNoise

end

/-! A family that no fixed-margin parity mixture computes. Quantitative
consequences for the original two-gate formula problem include equality. -/
noncomputable section
namespace ParityNoise
variable {m n : ℕ} {δ r t ε τ : ℝ}

lemma score_lower {v : Signal (2*m)} (h : Margin δ (dotBit m) v) :
    (2:ℝ)^m * δ ≤ score m v := by
  induction m with
  | zero =>
    simpa only [dotBit,score,spin_false,pow_zero,one_mul] using h (fun _ => false)
  | succ m ih =>
    have e (b c : Bool) :
        (2:ℝ)^m * δ ≤ spin (b && c) * score m (blockVal v b c) := by
      rw [← score_scale]
      apply ih
      intro x
      have t := h (Net.push b (Net.push c x))
      rw [dot_push,spin_xor] at t
      dsimp only [blockVal]
      linarith only [t]
    rw [score,pow_succ]
    have a := e false false
    have b := e false true
    have c := e true false
    have d := e true true
    norm_num [spin] at a b c d
    linarith only [a,b,c,d]

theorem inner_product_bound {v : Signal (2*m)} (h : Mixed (broad 1) (2*m) v)
    (p : Margin δ (dotBit m) v) (k : ℕ) :
    (2:ℝ)^m * (δ-errorAt k) ≤ scaleAt k := by
  obtain ⟨z,hz,g⟩ := uniform_approximation h k
  have a := score_lower (g.transfer p)
  rw [score_scale] at a
  exact a.trans (mul_le_of_le_one_right (scale_pos k).le (abs_le.mp (hull_score hz)).2)

private lemma growth (m : ℕ) : (m:ℝ)+1 ≤ (2:ℝ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem affine_impossible : ¬ Reliable AffineHull := by
  rintro ⟨δ,p,h⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  rw [div_lt_iff₀ p] at hm
  obtain ⟨v,hv,g⟩ := h (2*(m+1)) (by positivity) (dotBit (m+1))
  have a := (score_lower g).trans (abs_le.mp (hull_score hv)).2
  have u := growth (m+1)
  rw [Nat.cast_succ] at u
  have k := mul_le_mul_of_nonneg_right u p.le
  linarith only [a,hm,k,p]

theorem broad_impossible : ¬ Reliable (Mixed (broad 1)) := by
  rw [every_target]
  intro h
  exact affine_impossible ((every_target _).mpr (affine_collapse _ h))

theorem formula_impossible (hr : |r| ≤ R) (ht : |t| ≤ 1) :
    ¬ Reliable (Mixed (pair r t)) := by
  rw [every_target]
  intro h
  exact broad_impossible ((every_target _).mpr (supports_pair hr ht h))

lemma gain_broad (lo : beta ≤ ε) (hi : ε ≤ 1-beta) : |gain ε| ≤ R := by
  unfold gain
  unfold beta at *
  rw [abs_le]
  constructor <;> linarith

lemma gain_valid (lo : 0 ≤ τ) (hi : τ ≤ 1) : |gain τ| ≤ 1 := by
  rw [gain,abs_le]
  constructor <;> linarith

theorem asymmetric_obstruction (lo : beta ≤ ε) (hi : ε ≤ 1-beta)
    (tl : 0 ≤ τ) (th : τ ≤ 1) :
    ¬ Reliable (Mixed (pair (gain ε) (gain τ))) :=
  formula_impossible (gain_broad lo hi) (gain_valid tl th)

theorem open_rectangle (lo : beta < ε) (hi : ε < 1/6) (tl : 0 < τ) (th : τ < beta) :
    ¬ Reliable (Mixed (pair (gain ε) (gain τ))) := by
  refine asymmetric_obstruction lo.le ?_ tl.le ?_
  · unfold beta
    linarith [R_pos]
  · unfold beta at th
    linarith [R_pos]

end ParityNoise

end

/-! Same primitive gates and same rates, different availability of fan-out. -/
noncomputable section
namespace ParityNoise
variable {r t ε τ : ℝ}

theorem dag_construction (h : Region r t) (n : ℕ) (f : Bits n → Bool) :
    ∃ c : Net n, Margin (bandSize r t) f (c.eval r t) := by
  apply all_bits (fun g => ∃ c : Net n, Margin (bandSize r t) g (c.eval r t)) _ _ f
  · intro b
    refine ⟨.lit b,?_⟩
    intro x
    simpa only [Net.eval,spin_sq] using h.band_le
  · rintro i g j ⟨z,hz⟩ ⟨y,hy⟩
    exact Net.restore h (mul_pos h.loss_pos h.band_pos)
      (Net.select_margin h i h.band_pos.le hz hy)

theorem dag_reliable (h : Region r t) : Reliable (DAG r t) := by
  refine ⟨bandSize r t,h.band_pos,?_⟩
  intro n _ f
  obtain ⟨c,e⟩ := dag_construction h n f
  exact ⟨_, ⟨c,rfl⟩, e⟩

theorem separation (lo : beta ≤ ε) (hi : ε ≤ 1/2)
    (tl : 0 ≤ τ) (th : τ ≤ 1/2)
    (s : 2 < gain ε * gain τ * (1+2*gain τ)) :
    Reliable (DAG (gain ε) (gain τ)) ∧
    ¬ Reliable (Mixed (pair (gain ε) (gain τ))) := by
  have u : 0 ≤ ε := by unfold beta at lo; linarith [R_lt]
  obtain ⟨a,b⟩ := gain_range u hi
  obtain ⟨c,d⟩ := gain_range tl th
  exact ⟨dag_reliable ⟨a,b,c,d,s⟩,
    asymmetric_obstruction lo (by linarith) tl (by linarith)⟩

theorem noisy_separation :
    Reliable (DAG (gain (1/8)) (gain (1/128))) ∧
    ¬ Reliable (Mixed (pair (gain (1/8)) (gain (1/128)))) :=
  separation Witness.strict_parameters.1.le (by norm_num)
    (by norm_num) (by norm_num) Witness.strict_parameters.2.2

theorem perfect_separation (lo : beta ≤ ε) (hi : ε < 1/6) :
    Reliable (DAG (gain ε) 1) ∧ ¬ Reliable (Mixed (pair (gain ε) 1)) := by
  have h := separation (τ:=0) lo (by linarith) le_rfl (by norm_num)
    (by unfold gain; linarith)
  simpa only [show gain 0 = 1 by unfold gain; ring] using h

end ParityNoise

end
