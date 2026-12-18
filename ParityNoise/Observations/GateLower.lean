import ParityNoise.Observations.Likelihood
import ParityNoise.Bounds.Certificate
import ParityNoise.Observations.Edges

/-! The observation theorem is about the response, not the variation
of a typical deterministic realization of the random bits. -/
noncomputable section
namespace ParityNoise
open Risk
variable {n s : ℕ} {μ v : Signal n} {w : Signs n} {η B T z : ℝ}

lemma Experiment.weighted (h : Experiment η B n s v) (a : 0 < η) (t : 1 < T)
    (g : 0 < z) (b : 0 ≤ B) (e : light w) (p : positiveMass μ) :
    flux w μ v ≤ potential T z w μ + mass μ * (B+s*increment T z (B/η)) := by
  induction h generalizing μ with
  | @finish v s u q =>
    have r : 0 ≤ increment T z (B/η) := by
      have k := Real.log_pos t
      unfold increment
      positivity
    have l : 0 ≤ mass μ := Finset.sum_nonneg fun x _ => (p x).le
    apply (terminal t z p e u q).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) r)) l)
  | @ask law v f s i q _ _ ih jh =>
    have u := ih (follow_pos p a (fun x => (i x).1))
    have r := jh (μ:=follow μ (other law)) (follow_pos p a (fun x => (i x).2))
    rw [flux_split,Nat.cast_succ]
    apply (add_le_add u r).trans
    have l := potential_step t g p e a i q
    linarith only [l,congrArg (fun y => y*(B+s*increment T z (B/η))) (mass_split μ law)]

theorem observation_bound (h : Experiment η B n s v) (a : 0 < η) (b : 0 ≤ B)
    (t : 1 < T) (g : 0 < z) :
    edges v ≤ vertices n * (B+z+s*((B/η*T)^2/(2*z)+2*(B/η)/Real.log T)) := by
  obtain ⟨w,u,q⟩ := flux_signs v
  have e := h.weighted a t g b u (μ:=fun _ => 1) (fun _ => zero_lt_one)
  rw [q,initial_potential t g,show mass (fun _ : Bits n => 1)=vertices n from rfl] at e
  unfold increment at e
  linarith only [e]

end ParityNoise

end

/-! Explicit constants for the logarithmic factor. The eighth root
keeps all scale comparisons elementary. -/
noncomputable section
namespace ParityNoise
open Risk
variable {n B C T b s δ : ℝ}

lemma pick_scale (h : 1 < n) :
    ∃ T : ℝ, 1 < T ∧ T^8 = n ∧ Real.log n = 8*Real.log T := by
  let y := Real.log n/8
  have p : 0 < n := by linarith
  have t : 1 < Real.exp y := Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos h) (by norm_num))
  refine ⟨Real.exp y,t,?_,?_⟩
  · rw [← Real.exp_nat_mul,show (↑(8:ℕ) : ℝ)*y=Real.log n by unfold y; norm_num; ring,
      Real.exp_log p]
  · rw [Real.log_exp]
    unfold y
    ring

lemma extract_scale (c : 0 < C) (t : 1 < T) (p : 0 < b) (a : B ≤ b/2)
    (w : C*T^2 * Real.log T ≤ b) (l : 0 ≤ s)
    (h : 2*b ≤ B+b/2+s*increment T (b/2) C) : b*Real.log T ≤ 3*C*s := by
  have g := Real.log_pos t
  have k : (C*T)^2/(2*(b/2)) ≤ C/Real.log T := by
    rw [div_le_div_iff₀ (by positivity) g]
    linarith only [mul_le_mul_of_nonneg_left w c.le]
  have d : increment T (b/2) C ≤ 3*C/Real.log T := by
    unfold increment
    rw [show 3*C/Real.log T=C/Real.log T+2*C/Real.log T by ring]
    exact add_le_add k le_rfl
  have r : b ≤ s*(3*C/Real.log T) := by
    linarith only [h,a,mul_le_mul_of_nonneg_left d l]
  rw [← mul_div_assoc] at r
  linarith only [(le_div_iff₀ g).mp r]

lemma scale_threshold (h : 1 < n) (p : 0 < δ) (c : 0 < C)
    (g : 2*B ≤ δ*n) (f : C^2 ≤ δ^2*n) (l : 0 ≤ s)
    (w : ∀ T z : ℝ, 1 < T → 0 < z → 2*(δ*n) ≤ B+z+s*increment T z C) :
    δ*n*Real.log n ≤ 24*C*s := by
  obtain ⟨T,t,a,e⟩ := pick_scale h
  have r : 0 < T := by linarith
  have m : C ≤ δ*T^4 := by
    have b : C^2 ≤ (δ*T^4)^2 := by rw [← a] at f; linarith only [f]
    nlinarith only [b,show 0 ≤ δ*T^4 by positivity]
  have z : Real.log T ≤ T^2 := by nlinarith [Real.log_le_sub_one_of_pos r]
  have d : C*T^2 * Real.log T ≤ δ*n := by
    have y := mul_le_mul_of_nonneg_left z (mul_nonneg c.le (sq_nonneg T))
    rw [← a]
    linarith only [y,mul_le_mul_of_nonneg_right m (show 0 ≤ T^4 by positivity)]
  have j : 0 < δ*n := mul_pos p (by linarith)
  have u := extract_scale (B:=B) c t j (by linarith only [g]) d l (w T (δ*n/2) t (by positivity))
  rw [e]
  linarith only [u]

lemma eventual_inputs (B C : ℝ) (p : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      1 < (n:ℝ) ∧ 2*B ≤ δ*n ∧ C^2 ≤ δ^2*n := by
  obtain ⟨N,h⟩ := exists_nat_gt (max 1 (max (2*B/δ) (C^2/δ^2)))
  refine ⟨N,?_⟩
  intro n e
  have j := h.trans_le (show (N:ℝ) ≤ n from by exact_mod_cast e)
  rw [max_lt_iff,max_lt_iff,div_lt_iff₀ p,div_lt_iff₀ (by positivity)] at j
  exact ⟨j.1,by linarith [j.2.1],by linarith [j.2.2]⟩

end ParityNoise

end

/-! A lower bound on the number of reused gate outputs, even when the
number and the depth of all other gates are unrestricted. -/
noncomputable section
namespace ParityNoise
variable {u : ℝ}

def CountBound (u B C : ℝ) : Prop :=
  ∀ n s (v : Signal n), Shared (broad u) s n v → ∀ T z : ℝ, 1 < T → 0 < z →
    edges v ≤ vertices n * (B+z+s*Risk.increment T z C)

theorem shared_variation (l : 0 ≤ u) (h : u < 1) :
    ∃ B C : ℝ, 2 ≤ B ∧ 0 < C ∧ C = B/((1-max R u)/2) ∧ CountBound u B C := by
  obtain ⟨B,g,a⟩ := expose_shared l h
  have d : 0 < (1-max R u)/2 := half_pos (sub_pos.mpr (max_lt R_lt h))
  refine ⟨B,B/((1-max R u)/2),g,div_pos (by linarith) d,rfl,?_⟩
  intro n s v b T z t j
  apply hull_edges b
  rintro _ ⟨p,hp,e,rfl⟩
  exact observation_bound (a n p s hp e) d (by linarith) t j

theorem shared_dense_lower (l : 0 ≤ u) (h : u < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ α : ℝ, 0 < δ → 0 < α → ∃ N : ℕ,
      ∀ n s (f : Bits n → Bool) (v : Signal n), N ≤ n → DenseEdges α f →
        Shared (broad u) s n v → Margin δ f v → δ*α*n*Real.log n ≤ K*s := by
  obtain ⟨B,C,_,c,_,w⟩ := shared_variation l h
  refine ⟨24*C,by positivity,?_⟩
  intro δ α p q
  have a := mul_pos p q
  obtain ⟨N,j⟩ := eventual_inputs B C a
  refine ⟨N,?_⟩
  intro n s f v hn t b m
  obtain ⟨i,g,r⟩ := j n hn
  apply scale_threshold i a c g r (Nat.cast_nonneg s)
  intro T z k y
  exact le_of_mul_le_mul_left ((dense_margin p m t).trans (w n s v b T z k y))
    (vertex_positive n)

theorem shared_parity_lower (l : 0 ≤ u) (h : u < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
      ∀ n s (v : Signal n), N ≤ n → Shared (broad u) s n v →
        Margin δ (fullParity n) v → δ*n*Real.log n ≤ K*s := by
  obtain ⟨K,k,e⟩ := shared_dense_lower l h
  refine ⟨K,k,?_⟩
  intro δ p
  obtain ⟨N,j⟩ := e δ 1 p zero_lt_one
  refine ⟨N,?_⟩
  intro n s v hn b m
  simpa only [mul_one] using j n s _ v hn (parity_dense n) b m

end ParityNoise

end
