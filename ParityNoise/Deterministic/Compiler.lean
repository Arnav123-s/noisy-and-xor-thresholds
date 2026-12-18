import ParityNoise.Deterministic.Readout

/-! Deterministic simulation at logarithmic overhead and the matching order for parity. -/
noncomputable section
namespace ParityNoise
namespace Fixed

variable {n m l k c B : ℕ} {G : Basis} {d r t : ℝ}

lemma less_width (N : ℕ) : N ≤ 2^N := by
  have h : N < 2^N := by
    induction N with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  exact h.le

/-- The quadratic final readout is incurred only once. Never choose
a width proportional to an artificially large bound on log size. -/
lemma bill (M c l k N m : ℕ) (j : 0 < N) (h : m = M * (min k N + 1)) :
    c*m*N+(c*m*m+l) ≤ (c*M+2*c*M*M+l+1)*N*(k+1) := by
  have e : m ≤ M*(k+1) := by rw [h]; gcongr; omega
  have f : m ≤ M*(2*N) := by rw [h]; gcongr; omega
  calc
    _ ≤ c*(M*(k+1))*N + (c*(M*(k+1))*(M*(2*N)) + l*N*(k+1)) := by
      have hl : l ≤ l*N*(k+1) :=
        (Nat.le_mul_of_pos_right l j).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      exact Nat.add_le_add
        (Nat.mul_le_mul_right N (Nat.mul_le_mul_left c e))
        (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left c e) f) hl)
    _ = (c*M+2*c*M*M+l)*N*(k+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul_right N (Nat.le_succ _))

def Compiler (G : Basis) :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ A : ℕ, 0 < A ∧
  ∀ k n : ℕ, ∀ f : Ideal n, f.size ≤ 2^k →
    ∃ p : Program n, p.Legal G ∧ p.size ≤ A*f.size*(k+1) ∧ Margin δ f.eval p.eval

theorem compile_library (a : Valid G) (p : 0 < d) (q : 4*d ≤ 1) (u : Library G d) :
    Compiler G := by
  have j : d ≤ 1 := by linarith
  obtain ⟨c,g⟩ := all_gates a p j u
  obtain ⟨B,l,hB,z⟩ := reader a p q g u
  obtain ⟨b,hb,s⟩ := bundle_width p j
  obtain ⟨lo,hi⟩ := risk_range p j
  let M := max b B
  let A := c*M+2*c*M*M+l+1
  refine ⟨d/2,by positivity,A,Nat.succ_pos _,?_⟩
  intro k n f hf
  rcases Nat.eq_zero_or_pos f.size with h|h
  · cases f with
    | output i =>
      refine ⟨.output i.source,i.source_legal G,?_,?_⟩
      · change i.source.size ≤ _
        rw [Pin.source_size]
        omega
      intro x
      simp only [Program.eval,Pin.source_eval,Ideal.eval]
      cases i.get x <;> simp <;> linarith
    | gate => simp [Ideal.size] at h
  let w := min k f.size
  have lower : f.size ≤ 2^w := by
    unfold w
    rcases le_total k f.size with e|e
    · rwa [min_eq_left e]
    · rw [min_eq_right e]
      exact less_width _
  let m := M*(w+1)
  have hm : B ≤ m := (le_max_right b B).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hw : 0 < m := hB.trans_le hm
  have e : b*(w+1) ≤ m := Nat.mul_le_mul_right _ (le_max_left _ _)
  have e' : 2*(f.size:ℝ)*riskBase d^m ≤ d/2 := by
    apply le_trans _ (s w f.size lower)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one lo.le hi.le e) (by positivity)
  let P : Bundle n m n := fun i _ => .bit i
  obtain ⟨v,⟨machine,jmachine,emachine,rfl⟩,V⟩ := simulate a p q g hw (z m hm) f P
  refine ⟨machine,jmachine,emachine.trans (bill M c l k f.size m h rfl),?_⟩
  intro x
  have E : Encoded d P x x := fun i => copies j hw x (.bit i)
  linarith only [V x x E,e']

/-- In this deterministic circuit model any uniform positive margin,
without any bound on the original gate count, suffices for simulation
with logarithmic overhead and no external coins. -/
theorem reliable_compiler (a : 0 ≤ r) (b : r ≤ 1) (i : 0 ≤ t) (j : t ≤ 1)
    (h : Reliable (DAG r t)) : Compiler (pair r t) := by
  obtain ⟨d,p,q,u⟩ := library h
  apply compile_library _ p q u
  intro op v e
  change v = op.coeff r t at e
  subst v
  cases op
  · simpa only [Kind.coeff,abs_of_nonneg a] using b
  · simpa only [Kind.coeff,abs_of_nonneg i] using j

theorem deterministic_simulation (h : Region r t) : Compiler (pair r t) :=
  reliable_compiler h.r0 h.r1 h.t0 h.t1 (dag_reliable h)

theorem parity_deterministic (h : Region r t) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A : ℕ, 0 < A ∧ ∀ k n : ℕ, n ≤ 2^k →
    ∃ p : Program n, p.Legal (pair r t) ∧ p.shared ≤ p.size ∧
       p.size ≤ A*n*(k+1) ∧ Margin δ (fullParity n) p.eval := by
  obtain ⟨δ,e,A,f,z⟩ := deterministic_simulation h
  refine ⟨δ,e,A,f,?_⟩
  intro k n hn
  obtain ⟨v,m,u⟩ := ideal_parity n
  obtain ⟨p,b,i,j⟩ := z k n v (m.le.trans hn)
  rw [m] at i
  rw [u] at j
  exact ⟨p,b,Program.size_bounds b,i,j⟩

theorem sharp_deterministic_count (h : Region r t) (l : |r| ≤ R) (q : t < 1) :
    (∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n s (v : Signal n), N ≤ n →
      Shared (pair r t) s n v → Margin δ (fullParity n) v → δ*n*Real.log n ≤ K*s) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∃ A : ℕ, 0 < A ∧ ∀ k n : ℕ, n ≤ 2^k →
       ∃ p : Program n, p.Legal (pair r t) ∧ p.shared ≤ p.size ∧
         p.size ≤ A*n*(k+1) ∧ Margin δ (fullParity n) p.eval) :=
  ⟨(optimal_count h l q).1,parity_deterministic h⟩

end Fixed
end ParityNoise
end
