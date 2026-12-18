import ParityNoise.Fifth.Paths
import ParityNoise.Fifth.Existence
import ParityNoise.Fifth.Entropy
import ParityNoise.Fifth.Critical

/-! Both inputs on the same side of the balanced bit. Here there
is uniform slack, even without locating the active entropy face. -/
noncomputable section
namespace ParityNoise.Five

def Rate (t x y : ℝ) := t*(|1-2*y| * H t x + |1-2*x| * H t y)
def Contracts (t x y : ℝ) :=
  Rate t x y + (gate t x y-point t)^2/1000000 ≤ H t (gate t x y)

variable {t x y u v : ℝ}

lemma gate_limits (a : 0 ≤ t) (b : t ≤ 734/1000)
    (p : 0 ≤ x) (q : x ≤ 1) (r : 0 ≤ y) (s : y ≤ 1) :
    1/8 ≤ gate t x y ∧ gate t x y ≤ 7/8 := by
  have l : 0 ≤ x+y-2*x*y := by
    linarith only [mul_nonneg p (sub_nonneg.mpr s),mul_nonneg r (sub_nonneg.mpr q)]
  have i : x+y-2*x*y ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr s),mul_nonneg p r]
  unfold gate
  constructor <;> linarith only [b,mul_nonneg a l,mul_le_mul_of_nonneg_left i a]

namespace Critical
variable (h : Critical t)
include h

lemma same (a : 0 ≤ u) (b : u ≤ 1/2) (c : 0 ≤ v) (d : v ≤ 1/2)
    (i : Enclosed t x u) (j : Enclosed t y v)
    (e : |1-2*x| = 1-2*u) (f : |1-2*y| = 1-2*v)
    (r : gate t x y = gate t u v) : Contracts t x y := by
  have s : 0 ≤ (u+v-2*u*v) := by
    linarith only [a,c,mul_nonneg a (show 0 ≤ 1-2*v by linarith)]
  have z : (u+v-2*u*v) ≤ 1/2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d)]
  have l : 0 ≤ 1-2*u := by linarith
  have m : 0 ≤ 1-2*v := by linarith
  have top : Rate t x y ≤ (734/1000)*(464/1000) := by
    unfold Rate
    rw [e,f]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.unit (by norm_num))
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    linarith only [mul_le_mul_of_nonneg_left i.1 m,mul_le_mul_of_nonneg_left j.1 l,mul_nonneg a c]
  have low : Rate t x y ≤ (734/1000)*(2/10+111/100*(u+v-2*u*v)) := by
    unfold Rate
    rw [e,f]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.unit (by positivity))
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    linarith only [mul_le_mul_of_nonneg_left i.2 m,mul_le_mul_of_nonneg_left j.2 l,mul_nonneg a c]
  have p : 0 < gate t u v := by
    change 0 < (1-t)/2+t*(u+v-2*u*v)
    linarith only [mul_nonneg h.pos.le s,h.unit]
  have g : 1/8 + 73/100*(u+v-2*u*v) ≤ gate t u v := by
    change 1/8 + 73/100*(u+v-2*u*v) ≤ (1-t)/2+t*(u+v-2*u*v)
    linarith only [h.unit,mul_le_mul_of_nonneg_right h.bounds.1.le s,s]
  have k : gate t u v ≤ 1/2 := by
    change (1-t)/2+t*(u+v-2*u*v) ≤ 1/2
    linarith only [mul_le_mul_of_nonneg_left z h.pos.le]
  have y₀ := h.near p (show gate t u v ≤ 1 by linarith)
  have b₀ : (gate t u v-point t)^2 ≤ 1 :=
    (sq_of_abs (show |gate t u v-point t| ≤ 1 by
      rw [abs_le]; constructor <;> linarith [h.point_bounds.1,h.point_bounds.2])).trans (by norm_num)
  unfold Contracts
  rw [r]
  rcases le_total (1/4) (gate t u v) with q|q
  · linarith only [b₀,y₀,top,half_lower q k,k]
  · have a₀ : 1/8 ≤ gate t u v := by linarith only [s,g]
    linarith only [b₀,y₀,low,eighth_lower a₀ q,g,q]

lemma low_low (p : 0 ≤ x) (q : x ≤ 1/2) (r : 0 ≤ y) (s : y ≤ 1/2) :
    Contracts t x y :=
  h.same p q r s (h.lower_side p) (h.lower_side r)
    (abs_of_nonneg (by linarith)) (abs_of_nonneg (by linarith)) rfl

lemma high_high (p : 1/2 ≤ x) (q : x ≤ 1) (r : 1/2 ≤ y) (s : y ≤ 1) :
    Contracts t x y := by
  refine h.same (sub_nonneg.mpr q) (by linarith) (sub_nonneg.mpr s) (by linarith)
    (h.upper_side p q) (h.upper_side r s) ?_ ?_ ?_
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith)]
    ring
  · unfold gate
    ring

end Critical
end ParityNoise.Five

end

/-! An arbitrary run of exact AND may have any width. At the all-zero
assignment, a zero run can be kept at zero by protecting one source.
A positive run is small if it has many noisy factors. -/
noncomputable section
namespace ParityNoise.Five
variable {n : ℕ} {t : ℝ} {f : Formula n}

def base (n : ℕ) : Bits n := fun _ => false
def spike (i : Fin n) : Bits n := ParityNoise.Witness.token i

def width : Formula n → ℕ
  | .bit _ | .lit _ => 0
  | .node .parity _ _ _ => 1
  | .node .meet _ f g => width f+width g

namespace Critical
variable (h : Critical t)
include h

lemma interval : Inside t := ⟨h.lo,h.hi⟩

lemma prob (a : f.Legal (pair 1 t)) (x : Bits n) : Inside (f.prob x) :=
  raw_prob h.interval a x

lemma internal {g : Formula n} (a : f.Legal (pair 1 t)) (b : g.Legal (pair 1 t))
    (x : Bits n) : Core (gate t (f.prob x) (g.prob x)) :=
  gate_limits h.lo h.unit (h.prob a x).1 (h.prob a x).2 (h.prob b x).1 (h.prob b x).2

lemma width_bound (a : f.Legal (pair 1 t)) (x : Bits n) :
    f.prob x ≤ (7/8)^width f := by
  induction f with
  | bit | lit => simpa only [width,pow_zero] using (h.prob a x).2
  | node op s f g ih jh =>
    obtain ⟨l,q,r⟩ := a
    cases op
    · obtain rfl : s = 1 := l
      rw [width,prob_and,pow_add]
      exact mul_le_mul (ih q) (jh r) (h.prob r x).1 (by positivity)
    · obtain rfl : s = t := l
      rw [width,prob_xor,pow_one]
      exact (h.internal q r x).2

lemma zero_exception (a : f.Legal (pair 1 t)) (e : f.prob (base n) = 0) :
    ∃ S : Finset (Fin n), S.card ≤ 1 ∧ ∀ i ∉ S, f.prob (spike i) = 0 := by
  induction f with
  | bit k =>
    refine ⟨{k},by simp,?_⟩
    intro i j
    have p : k ≠ i := Ne.symm (by simpa using j)
    norm_num [spike,ParityNoise.Witness.token,Formula.prob,Formula.eval,p]
  | lit b => exact ⟨∅,by simp,fun _ _ => e⟩
  | node op s f g ih jh =>
    obtain ⟨l,q,r⟩ := a
    cases op
    · obtain rfl : s = 1 := l
      rw [prob_and] at e
      rcases mul_eq_zero.mp e with i|j
      · obtain ⟨S,b,c⟩ := ih q i
        exact ⟨S,b,fun k d => by rw [prob_and,c k d,zero_mul]⟩
      obtain ⟨S,b,c⟩ := jh r j
      exact ⟨S,b,fun k d => by rw [prob_and,c k d,mul_zero]⟩
    · obtain rfl : s = t := l
      rw [prob_xor] at e
      linarith only [(h.internal q r (base n)).1,e]

end Critical
end ParityNoise.Five

end

/-! Work in units of the pivotal probabilities. At the contact z=1
all linear terms cancel when the two active faces are opposite. -/
noncomputable section
namespace ParityNoise.Five
def reflect (z : ℝ) := 1-(z-1)/5

def surplus (t c d k z : ℝ) :=
  (1-c)*phi z - 5*(1-d)*phi (reflect z) +
    (2-c-d-6*ell t)*(z-1) - c*(k-5)*ell t*z

variable {t k z : ℝ}

lemma reflect_sq (z : ℝ) : (reflect z-1)^2 = (z-1)^2/25 := by
  unfold reflect
  ring

namespace Critical
variable (h : Critical t)
include h

lemma left_near (p : 0 < z) (q : z ≤ 1) (u : k ≤ 5) :
    (z-1)^2/1000 ≤ surplus t (A t) (-1/40) k z := by
  have a := (phi_left p q).1
  have b := (phi_right (show 1 ≤ reflect z by unfold reflect; linarith)).1
  rw [reflect_sq] at b
  have c : 2-A t- -1/40-6*ell t = 0 := by unfold A; ring
  have l : 0 ≤ A t := by linarith [h.coeff.1]
  have f : 0 ≤ ell t := by linarith [h.log_box.1]
  have e := mul_nonneg (mul_nonneg (mul_nonneg l (sub_nonneg.mpr u)) f) p.le
  unfold surplus
  rw [c]
  linarith only [e,a,b,mul_le_mul_of_nonneg_right h.coeff.2 (phi_nonneg p),sq_nonneg (z-1)]

lemma left_next (p : 0 < z) (q : z ≤ 1) (u : 6 ≤ k) :
    (z-1)^2/1000 ≤ surplus t (-1/40) (-1/40) k z := by
  have a := (phi_left p q).1
  have b := (phi_right (show 1 ≤ reflect z by unfold reflect; linarith)).1
  rw [reflect_sq] at b
  have c : 2- -1/40- -1/40-6*ell t ≤ 101/1000 := by linarith [h.log_box.1]
  have l : 1* (32/100) ≤ (k-5)*ell t :=
    mul_le_mul (by linarith) (by linarith [h.log_box.1]) (by norm_num) (by linarith)
  unfold surplus
  linarith only [a,b,mul_le_mul_of_nonneg_right l p.le,
    mul_le_mul_of_nonpos_right c (sub_nonpos.mpr q),sq_nonneg (818*(z-1)+109)]

private lemma right_main (p : 1 ≤ z) (q : z ≤ 3/2) {c : ℝ} (r : c ≤ 76/1000) :
    (z-1)^2/5 ≤ (1-c)*phi z - 5*(1-A t)*phi (reflect z) := by
  have i : 9/10 ≤ reflect z := by unfold reflect; linarith
  have j : reflect z ≤ 1 := by unfold reflect; linarith
  have a := (phi_right p).2
  have b := (phi_left (by linarith) j).2
  rw [reflect_sq] at b
  have d := phi_nonneg (show 0 < z by linarith)
  have e := phi_nonneg (show 0 < reflect z by linarith)
  linarith only [a,b,mul_le_mul_of_nonneg_right i e,mul_le_mul_of_nonneg_right q d,
    mul_le_mul_of_nonneg_right r d,mul_le_mul_of_nonneg_right h.coeff.1 e,sq_nonneg (z-1)]

lemma right_near (p : 1 ≤ z) (q : z ≤ 3/2) (u : 5 ≤ k) :
    (z-1)^2/1000 ≤ surplus t (-1/40) (A t) k z := by
  have a := h.right_main p q (show (-1:ℝ)/40 ≤ 76/1000 by norm_num)
  have c : 2- -1/40-A t-6*ell t = 0 := by unfold A; ring
  have f : 0 ≤ ell t := by linarith [h.log_box.1]
  have e := mul_nonneg (mul_nonneg (sub_nonneg.mpr u) f) (show 0 ≤ z by linarith)
  unfold surplus
  rw [c]
  linarith only [a,e,sq_nonneg (z-1)]

lemma right_prev (p : 1 ≤ z) (q : z ≤ 3/2) (u : k ≤ 4) :
    (z-1)^2/1000 ≤ surplus t (A t) (A t) k z := by
  have a := h.right_main p q h.coeff.2
  have c : -101/1000 ≤ 2-A t-A t-6*ell t := by unfold A; linarith [h.log_box.1]
  have l : 73/1000*1 ≤ A t*(5-k) :=
    mul_le_mul h.coeff.1 (by linarith) (by norm_num) (by linarith [h.coeff.1])
  have d := mul_le_mul l h.log_box.1 (by norm_num) (by linarith)
  unfold surplus
  linarith only [a,mul_le_mul_of_nonneg_right d (show 0 ≤ z by linarith),
    mul_le_mul_of_nonneg_right c (sub_nonneg.mpr p),sq_nonneg (z-1-1/5),p]

lemma right_far (p : 3/2 ≤ z) (q : z ≤ 255/100) :
    (z-1)^2/1000 ≤ surplus t 0 (A t) 5 z := by
  have i : 69/100 ≤ reflect z := by unfold reflect; linarith
  have j : reflect z ≤ 1 := by unfold reflect; linarith
  have a := (phi_right (show 1 ≤ z by linarith)).2
  have b := (phi_left (by linarith) j).2
  rw [reflect_sq] at b
  have c : 2-0-A t-6*ell t = -1/40 := by unfold A; ring
  have d := phi_nonneg (show 0 < z by linarith)
  have e := phi_nonneg (show 0 < reflect z by linarith)
  unfold surplus
  rw [c]
  linarith only [a,b,mul_le_mul_of_nonneg_right i e,mul_le_mul_of_nonneg_right q d,
    mul_le_mul_of_nonneg_right h.coeff.1 e,mul_nonneg (sub_nonneg.mpr p)
      (show 0 ≤ z-1 by linarith),sq_nonneg (z-1)]

end Critical
end ParityNoise.Five

end

/-! The plain entropy tangent fails at the fivefold threshold.
This is a strict witness in the real numbers. -/
noncomputable section
namespace ParityNoise.Five
open Real
variable {t : ℝ}

lemma inverse_at (h : Critical t) (z : ℝ) :
    invp t (point t^5*z) = point t*(1-(z-1)/5) := by
  unfold invp
  linear_combination h.fixed + (1-z)*h.mass

theorem bare_entropy_fails (h : Critical t) :
    let x := point t^5*(99/100)
    0 < x ∧ x < 1 ∧ ent (invp t x) < t*ent x := by
  have a := h.point_pos
  have b := pow_le_one₀ a.le (show point t ≤ 1 by linarith [h.point_bounds.2]) (n:=5)
  dsimp only
  refine ⟨by positivity,by linarith,?_⟩
  rw [inverse_at h,show (1:ℝ)-(99/100-1)/5 = 501/500 by norm_num]
  have k : (0:ℝ) < (2-6*ell t)/100 - phi (99/100)+5*phi (501/500) := by
    linarith only [phi_upper (x:=99/100) (by norm_num),
      phi_nonneg (x:=501/500) (by norm_num),h.log_box.2]
  have i := entropy_pow a (show (0:ℝ) < 99/100 by norm_num) 5
  have j := entropy_pow a (show (0:ℝ) < 501/500 by norm_num) 1
  norm_num only [Nat.cast_ofNat,Nat.cast_one,pow_one] at i j
  rw [i,j,← mul_assoc,h.mass]
  unfold ell phi at k
  linarith only [mul_pos a k]

end ParityNoise.Five

end
