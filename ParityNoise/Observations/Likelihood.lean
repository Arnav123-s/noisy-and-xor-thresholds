import ParityNoise.Observations.Edges

/-! Capping likelihood ratios curbs the change in one observation.
The expected deficit only increases, and large discarded ratios will
be charged on the reverse edge at termination. -/
noncomputable section
namespace ParityNoise.Risk
variable {T r p q η x y z : ℝ}

lemma cap_scale (t : 0 ≤ T) (a : 0 ≤ r) (g : 0 < p) (b : 0 < q) :
    capped T r - capped T (r*q/p) ≤ T * |p-q| / p := by
  by_cases h : T ≤ r*q/p
  · rw [capped,capped,min_eq_left h]
    exact (sub_nonpos.mpr (min_le_left _ _)).trans (by positivity)
  have v := min_le_left T r
  have w := min_le_right T r
  rw [capped,capped,min_eq_right (not_le.mp h).le,le_div_iff₀ g,sub_mul,div_mul_cancel₀ _ g.ne']
  have k := mul_le_mul_of_nonneg_right (le_abs_self (p-q)) (le_min t a)
  linarith only [k,mul_le_mul_of_nonneg_right v (abs_nonneg (p-q)),
    mul_le_mul_of_nonneg_right w b.le]

lemma cap_step (t : 0 ≤ T) (a : 0 ≤ r) (e : 0 < η) (g : η ≤ p) (b : η ≤ q) :
    |(1-capped T (r*q/p)) - (1-capped T r)| ≤ (T/η)*|p-q| := by
  have i := e.trans_le g
  have j := e.trans_le b
  have l := (cap_scale t a i j).trans (div_le_div_of_nonneg_left
    (mul_nonneg t (abs_nonneg _)) e g)
  have w := (cap_scale t (div_nonneg (mul_nonneg a j.le) i.le) j i).trans
    (div_le_div_of_nonneg_left (mul_nonneg t (abs_nonneg _)) e b)
  rw [div_mul_cancel₀ _ i.ne',mul_div_cancel_right₀ _ j.ne',abs_sub_comm q p] at w
  rw [div_mul_eq_mul_div,abs_le]
  constructor <;> linarith only [l,w]

lemma cap_mean (r T : ℝ) (g : 0 < p) (b : 0 < 1-p) (q : ℝ) :
    1-capped T r ≤ p*(1-capped T (r*q/p))+(1-p)*(1-capped T (r*(1-q)/(1-p))) := by
  have le (a c : ℝ) (d : 0 < a) :
      a*capped T (r*c/a) ≤ a*T ∧ a*capped T (r*c/a) ≤ r*c := by
    exact ⟨mul_le_mul_of_nonneg_left (min_le_left _ _) d.le,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) d.le).trans_eq (mul_div_cancel₀ _ d.ne')⟩
  obtain ⟨i,j⟩ := le p q g
  obtain ⟨l,k⟩ := le _ (1-q) b
  by_cases h : T ≤ r
  · rw [show capped T r=T from min_eq_left h]
    linarith only [i,l]
  · rw [show capped T r=r from min_eq_right (not_le.mp h).le]
    linarith only [j,k]

lemma ratio_update (x y q : ℝ) (g : 0 < p) (l : 0 < x) :
    y*q/(x*p) = (y/x)*q/p := by field_simp

lemma log_step (e : 0 < η) (g : η ≤ p) (b : η ≤ q) :
    |Real.log q-Real.log p| ≤ (1/η)*|p-q| := by
  have i := e.trans_le g
  have j := e.trans_le b
  have u {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (f : η ≤ p) :
      Real.log q-Real.log p ≤ |p-q|/η := by
    rw [← Real.log_div hq.ne' hp.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans
    rw [show q/p-1=(q-p)/p by field_simp]
    exact (div_le_div_of_nonneg_right ((le_abs_self _).trans_eq (abs_sub_comm _ _))
      hp.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) e f)
  have r := u j i b
  rw [abs_sub_comm q p] at r
  rw [one_div,inv_mul_eq_div,abs_le]
  exact ⟨by linarith only [r],u i j g⟩

lemma spill (t : 1 < T) (l : 0 < x) (i : 0 < y) :
    y-x*capped T (y/x) ≤ y * (|Real.log y-Real.log x| / Real.log T) := by
  have f := Real.log_pos t
  rcases le_total T (y/x) with h|h
  · have a : 0 < T := by linarith
    have w := Real.log_le_log a h
    rw [Real.log_div i.ne' l.ne'] at w
    rw [capped,min_eq_left h]
    exact (sub_le_self _ (mul_nonneg l.le a.le)).trans
      (le_mul_of_one_le_right i.le ((one_le_div f).mpr (w.trans (le_abs_self _))))
  · rw [capped,min_eq_right h,mul_div_cancel₀ _ l.ne',sub_self]
    positivity

end ParityNoise.Risk

end

/-! A capped signed score has small increments. Its expected change
can have either sign, but the unsigned capping deficit pays for it. -/
noncomputable section
namespace ParityNoise.Risk
variable {n : ℕ} {w : Signs n} {μ p : Signal n} {η B T : ℝ}

lemma miss_step (t : 0 ≤ T) (l : positiveMass μ)
    (h : 0 < η) (a : ∀ x, η ≤ p x) (x : Bits n) (i : Fin n) :
    |miss T (follow μ p) x i - miss T μ x i| ≤ (T/η)*|p x-p (neighbor i x)| := by
  simp only [miss,follow]
  rw [ratio_update _ _ _ (h.trans_le (a x)) (l x)]
  exact cap_step t (div_nonneg (l _).le (l _).le) h (a x) (a _)

lemma error_step (t : 0 ≤ T) (l : positiveMass μ) (b : light w)
    (h : 0 < η) (a : ∀ x, η ≤ p x) (q : smoothAt B p) (x : Bits n) :
    |error T w (follow μ p) x - error T w μ x| ≤ B/η*T := by
  unfold error
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have m := mul_le_mul_of_nonneg_left (q x) (div_nonneg t h.le)
  rw [show B/η*T = T/η*B by ring]
  apply le_trans _ m
  rw [variation,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub]
  exact abs_prod₁ (b x i) (miss_step t l h a x i)

lemma mean_miss (T : ℝ) (l : positiveMass μ) (h : 0 < η)
    (a : atoms η p) (x : Bits n) (i : Fin n) :
    miss T μ x i ≤ p x*miss T (follow μ p) x i +
      (1-p x)*miss T (follow μ (other p)) x i := by
  have g := h.trans_le (a x).1
  have j := h.trans_le (a x).2
  simp only [miss,follow,other]
  rw [ratio_update _ _ _ g (l x),ratio_update _ _ _ j (l x)]
  exact cap_mean _ T g j _

lemma error_drift (T : ℝ) (l : positiveMass μ) (b : light w) (h : 0 < η)
    (a : atoms η p) (x : Bits n) :
    |p x*(error T w (follow μ p) x - error T w μ x) +
      (1-p x)*(error T w (follow μ (other p)) x - error T w μ x)| ≤
    p x*drift T (follow μ p) x + (1-p x)*drift T (follow μ (other p)) x - drift T μ x := by
  simp only [error,drift,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have e := sub_nonneg.mpr (mean_miss T l h a x i)
  rw [show p x*(w x i*miss T (follow μ p) x i-w x i*miss T μ x i) +
        (1-p x)*(w x i*miss T (follow μ (other p)) x i-w x i*miss T μ x i) =
      w x i*(p x*miss T (follow μ p) x i+(1-p x)*miss T (follow μ (other p)) x i-
        miss T μ x i) by ring]
  exact abs_prod₁ (b x i) (abs_of_nonneg e).le

lemma toll_follow (l : positiveMass μ) (h : 0 < η) (a : ∀ x, η ≤ p x)
    (q : smoothAt B p) (x : Bits n) :
    (∑ i, toll (follow μ p) x i) ≤ (∑ i, toll μ x i) + B/η := by
  have r := mul_le_mul_of_nonneg_left (q x) (by positivity : 0 ≤ 1/η)
  rw [one_div] at r
  rw [div_eq_inv_mul]
  apply le_trans _ (add_le_add le_rfl r)
  rw [variation,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [toll,follow,Real.log_mul (l _).ne' (h.trans_le (a _)).ne']
  rw [show Real.log (μ (neighbor i x)) + Real.log (p (neighbor i x)) -
      (Real.log (μ x)+Real.log (p x)) =
      (Real.log (μ (neighbor i x))-Real.log (μ x))+
      (Real.log (p (neighbor i x))-Real.log (p x)) by ring]
  have w := log_step h (a x) (a (neighbor i x))
  rw [one_div] at w
  exact (abs_add_le _ _).trans (add_le_add le_rfl w)

end ParityNoise.Risk

end

/-! The aggregate potential pays for one more observation. -/
noncomputable section
namespace ParityNoise.Risk
variable {n : ℕ} {w : Signs n} {μ p : Signal n} {η B T z : ℝ}

lemma energy_step (t : 1 < T) (g : 0 < z) (l : positiveMass μ) (b : light w)
    (h : 0 < η) (a : atoms η p) (q : smoothAt B p) (x : Bits n) :
    p x * energy T z w (follow μ p) x + (1-p x)*energy T z w (follow μ (other p)) x ≤
      energy T z w μ x + ((B/η)*T)^2/(2*z) := by
  have r : 0 ≤ T := by linarith
  have u := a x
  exact env_step g (h.le.trans u.1) (by linarith)
    (error_step r l b h (fun y => (a y).1) q x)
    (error_step r l b h (fun y => (a y).2) (other_smooth q) x)
    (error_drift T l b h a x)

lemma potential_step (t : 1 < T) (g : 0 < z) (l : positiveMass μ)
    (b : light w) (h : 0 < η) (a : atoms η p) (q : smoothAt B p) :
    potential T z w (follow μ p) + potential T z w (follow μ (other p)) ≤
      potential T z w μ + mass μ * increment T z (B/η) := by
  have f := Real.log_pos t
  let H := 2/Real.log T
  have hn : 0 ≤ H := by unfold H; positivity
  unfold potential mass
  rw [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have v := toll_follow l h (fun y => (a y).1) q x
  have u := toll_follow (p:=other p) l h (fun y => (a y).2) (other_smooth q) x
  have e := energy_step t g l b h a q x
  have y := mul_le_mul_of_nonneg_left v (mul_nonneg (h.le.trans (a x).1) hn)
  have r := mul_le_mul_of_nonneg_left u (mul_nonneg (h.le.trans (a x).2) hn)
  rw [show increment T z (B/η) = (B/η*T)^2/(2*z)+H*(B/η) by unfold increment H; ring]
  change μ x * p x * (_ + H * _) + μ x * (1-p x) * (_ + H * _) ≤
    μ x * (_ + H * _) + _
  linarith only [mul_le_mul_of_nonneg_left e (l x).le,mul_le_mul_of_nonneg_left y (l x).le,
    mul_le_mul_of_nonneg_left r (l x).le]

lemma initial_potential (t : 1 < T) (g : 0 < z) (w : Signs n) :
    potential T z w (fun _ => 1) = vertices n * z := by
  unfold potential vertices
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp [energy,error,miss,capped,min_eq_right t.le,drift,toll,envelope,
    Real.sqrt_sq g.le]

end ParityNoise.Risk

end

/-! At the terminal statistic, put the variation and the discarded
likelihood back on the opposite orientation of each edge. -/
noncomputable section
namespace ParityNoise.Risk
variable {n : ℕ} {w : Signs n} {μ v : Signal n} {B T z : ℝ}

lemma terminal_edge (t : 1 < T) {a b w v u : ℝ} (i : 0 < a) (j : 0 < b) (l : |w| ≤ 1)
    (p : |v| ≤ 1) :
    w*(a*v-b*u) ≤
      a*(w*(1-capped T (b/a)))*v - a*(1-capped T (b/a)) + a +
        b*(|u-v| + (2/Real.log T)*|Real.log a-Real.log b| - 1) := by
  have k : 0 ≤ b-a*capped T (b/a) :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (min_le_right _ _) i.le).trans_eq
      (mul_div_cancel₀ _ i.ne'))
  have s := abs_prod₁ (abs_prod₁ l p) (abs_of_nonneg k).le
  have d := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (abs_prod₁ l (le_refl |v-u|))) j.le
  have g := spill t i j
  rw [abs_sub_comm u v,abs_sub_comm (Real.log a) (Real.log b),
    show 2/Real.log T * |Real.log b-Real.log a| =
      2*(|Real.log b-Real.log a| / Real.log T) by ring]
  linarith only [d,g,(abs_le.mp s).1]

def back (T : ℝ) (μ v : Signal n) (x : Bits n) (i : Fin n) :=
  μ x * (|v x-v (neighbor i x)| + (2/Real.log T)*toll μ x i - 1)

lemma terminal_one (t : 1 < T) (z : ℝ) (l : positiveMass μ) (b : light w)
    (h : ∀ x, |v x| ≤ 1) (x : Bits n) :
    (∑ i, w x i*(μ x*v x-μ (neighbor i x)*v (neighbor i x))) ≤
      μ x*energy T z w μ x + (∑ _ : Fin n, μ x) + ∑ i, back T μ v (neighbor i x) i := by
  have e : error T w μ x * v x ≤ envelope z (error T w μ x) := by
    rw [mul_comm]
    exact (le_abs_self _).trans (abs_prod₁ (h x) (env_abs _ _))
  have r := mul_le_mul_of_nonneg_left e (l x).le
  have g (i : Fin n) : w x i*(μ x*v x-μ (neighbor i x)*v (neighbor i x)) ≤
      μ x*(w x i*miss T μ x i)*v x - μ x*miss T μ x i +
        μ x + back T μ v (neighbor i x) i := by
    rw [back,toll,neighbor_twice]
    exact terminal_edge t (l x) (l _) (b x i) (h x)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => g i)).trans
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum]
  unfold energy drift
  unfold error at *
  linarith only [r]

lemma terminal (t : 1 < T) (z : ℝ) (l : positiveMass μ) (b : light w)
    (h : ∀ x, |v x| ≤ 1) (j : smoothAt B v) :
    flux w μ v ≤ potential T z w μ + mass μ * B := by
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => terminal_one t z l b h x)).trans
  rw [Finset.sum_add_distrib,reverse_edges (back T μ v),← Finset.sum_add_distrib]
  unfold potential mass
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have e : (∑ i, back T μ v x i) = μ x*variation v x +
      μ x*((2/Real.log T)*∑ i, toll μ x i) - ∑ _ : Fin n, μ x := by
    simp only [back,variation,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (j x) (l x).le]

end ParityNoise.Risk

end
