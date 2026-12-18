import ParityNoise.Deterministic.Physical

/-! A finite averaging lemma for selecting a batch from its row library. -/
noncomputable section
namespace ParityNoise
namespace Fixed

variable {α β : Type} [Fintype α] [Fintype β]

def uniform (f : α → ℝ) : ℝ := (∑ i, f i) / Fintype.card α

lemma uniform_mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) :
    uniform f ≤ uniform g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

lemma uniform_scale (a : ℝ) (f : α → ℝ) :
    uniform (fun x => a * f x) = a * uniform f := by
  rw [uniform,← Finset.mul_sum,uniform,mul_div_assoc]

lemma uniform_add (f g : α → ℝ) :
    uniform (fun x => f x + g x) = uniform f + uniform g := by
  simp only [uniform,Finset.sum_add_distrib,add_div]

lemma uniform_sum (f : α → β → ℝ) :
    uniform (fun i => ∑ j, f i j) = ∑ j, uniform (fun i => f i j) := by
  simp only [uniform,div_eq_mul_inv,Finset.sum_mul]
  rw [Finset.sum_comm]

lemma uniform_const [Nonempty α] (r : ℝ) : uniform (fun _ : α => r) = r := by
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma uniform_pick [Nonempty α] (f : α → ℝ) :
    ∃ a, f a ≤ uniform f := by
  obtain ⟨a,_,h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨a, (uniform_const (α:=α) (f a)).ge.trans
    (uniform_mono (fun i => h i (Finset.mem_univ _)))⟩

lemma uniform_tuple (m : ℕ) (f : α → ℝ) :
    uniform (fun p : Fin m → α => ∏ i, f (p i)) = (uniform f)^m := by
  classical
  have j := Fintype.prod_sum (κ:=fun _ : Fin m => α) (fun _ : Fin m => f)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at j
  simp only [uniform,← j,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow]

lemma uniform_pair (g : α × β → ℝ) :
    uniform g = uniform (fun i => uniform (fun j => g (i,j))) := by
  simp only [uniform, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev,← Finset.sum_mul,mul_assoc]

lemma uniform_left [Nonempty β] (f : α → ℝ) :
    uniform (fun p : α × β => f p.1) = uniform f := by
  rw [uniform_pair]
  simp only [uniform_const]

lemma uniform_right [Nonempty α] (f : β → ℝ) :
    uniform (fun p : α × β => f p.2) = uniform f := by
  rw [uniform_pair]
  simp only [uniform_const]

end Fixed
end ParityNoise
end

/-! Concentrate a fixed-size sample. Choose the moment and then the sample size independently of the bundle width. -/
noncomputable section
namespace ParityNoise
namespace Fixed

variable {d : ℝ} {m L : ℕ}

def guess (x : Bits m) : Bool := decide (meanSpin x < 0)

lemma guess_correct {b : Bool} {x : Bits m} (p : 0 < d) (a : d ≤ spin b*meanSpin x) :
    guess x = b := by
  cases b <;> simp only [spin_true,spin_false] at a
  · simp [guess,show ¬ meanSpin x < 0 by linarith]
  · simp [guess,show meanSpin x < 0 by linarith]

lemma legal_mean (x : Bits m) (h : 0 < m) : |meanSpin x| ≤ 1 :=
  (mean_slot h).bound x

lemma mean_factor (h : 0 < m) (d : ℝ) (b : Bool) (x : Bits m) :
    uniform (fun i => factor d (spin b*spin (x i))) = factor d (spin b*meanSpin x) := by
  simp only [uniform, factor, meanSpin, Fintype.card_fin, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  have hm : (0:ℝ) < m := by exact_mod_cast h
  field_simp
  ring

lemma sample_mean (a : 0 < d) (p : d ≤ 1) (h : 0 < m) (b : Bool) (x : Bits m)
    (j : d ≤ spin b*meanSpin x) (L : ℕ) :
    uniform (fun σ : Fin L → Fin m => penalty (d/3) b (x ∘ σ)) ≤ riskBase (d/3)^L := by
  change uniform (fun σ : Fin L → Fin m => ∏ i,
    (fun u => factor (d/3) (spin b*spin (x u))) (σ i)) ≤ _
  rw [uniform_tuple L (fun u => factor (d/3) (spin b*spin (x u))),mean_factor h]
  have pos := factor_pos (show 0 < d/3 by positivity) (by linarith)
    (abs_prod₁ (spin_abs b).le (legal_mean x h))
  apply pow_le_pow_left₀ pos.le
  unfold factor riskBase
  nlinarith [mul_le_mul_of_nonneg_left j a.le]

def Scale (d : ℝ) (K L : ℕ) :=
  0 < K ∧ 0 < L ∧
  factor d (4*d)^K + 2^K*(riskBase (d/3)^L + riskBase (d/3)^L) ≤ riskBase d^K / 64

lemma good_factor (p : 0 < d) (q : d ≤ 1) :
    0 < factor d (4*d) ∧ factor d (4*d) < riskBase d := by
  unfold factor riskBase
  constructor <;> nlinarith

theorem choose_scale (p : 0 < d) (q : d ≤ 1) : ∃ K L, Scale d K L := by
  obtain ⟨a,b⟩ := good_factor p q
  have c := (risk_range p q).1
  obtain ⟨K,h⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/128 by norm_num)
    ((div_lt_one c).mpr b)
  have hk : 0 < K := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, pow_zero] at h
    norm_num at h
  rw [div_pow,div_lt_iff₀ (pow_pos c K)] at h
  obtain ⟨u,v⟩ := risk_range (show 0 < d/3 by positivity) (by linarith)
  obtain ⟨L,t⟩ := exists_pow_lt_of_lt_one
    (show 0 < (riskBase d ^ K / 256) / (2:ℝ)^K by positivity) v
  have j : riskBase (d/3)^(L+1) < (riskBase d ^ K / 256) / (2:ℝ)^K := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_pos u L).le v.le).trans_lt t
  rw [lt_div_iff₀ (by positivity)] at j
  refine ⟨K,L+1,hk,by omega,?_⟩
  linarith

end Fixed
end ParityNoise
end

/-! A single wiring for an entire exponential set of tests. -/
noncomputable section
namespace ParityNoise
namespace Fixed

variable {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    {w K : ℕ} {c : ℝ}

/-- Take a high moment on a single row, then select *one* tuple of rows
simultaneously for every admissible test. -/
theorem choose_rows (p : 0 < c) (k : 0 < K)
    (card : Fintype.card β ≤ 64^w) (ok : β → Prop) (a : α → β → ℝ)
    (pos : ∀ i y, 0 ≤ a i y)
    (moment : ∀ y, ok y → uniform (fun i => (a i y)^K) ≤ c^K/64) :
    ∃ σ : Fin w → α, ∀ y, ok y → ∏ i, a (σ i) y ≤ c^w := by
  classical
  let f (y : β) (i : α) := if ok y then (a i y)^K else 0
  have fp (y : β) (i : α) : 0 ≤ f y i := by
    dsimp only [f]; split
    · exact pow_nonneg (pos _ _) _
    · exact le_rfl
  have fu (y : β) : uniform (f y) ≤ c^K/64 := by
    by_cases h : ok y
    · simpa only [f,if_pos h] using moment y h
    · simp only [f,if_neg h,uniform_const]
      positivity
  let cost (σ : Fin w → α) := ∑ y, ∏ i, f y (σ i)
  have z : uniform cost ≤ (c^w)^K := by
    unfold cost
    rw [uniform_sum]
    calc
      _ ≤ ∑ _y : β, (c^K/64)^w := by
        apply Finset.sum_le_sum
        intro y _
        rw [uniform_tuple]
        exact pow_le_pow_left₀ ((uniform_const (α:=α) 0).ge.trans
          (uniform_mono (fp y))) (fu y) _
      _ = (Fintype.card β : ℝ) * (c^K/64)^w := by
        simp [nsmul_eq_mul]
      _ ≤ (64:ℝ)^w * (c^K/64)^w :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
      _ = _ := by
        rw [← mul_pow, show (64:ℝ)*(c^K/64)=c^K by ring, ← pow_mul, ← pow_mul, Nat.mul_comm K w]
  obtain ⟨σ,t⟩ := uniform_pick cost
  refine ⟨σ,?_⟩
  intro y h
  have step : ∏ i, f y (σ i) ≤ cost σ :=
    Finset.single_le_sum (f:=fun x => ∏ i, f x (σ i))
      (fun x _ => Finset.prod_nonneg fun _ _ => fp _ _) (Finset.mem_univ y)
  have v := step.trans (t.trans z)
  simp only [f,if_pos h] at v
  have h0 : 0 ≤ ∏ i, a (σ i) y := Finset.prod_nonneg fun _ _ => pos _ _
  apply (pow_le_pow_iff_left₀ h0 (pow_pos p w).le k.ne').mp
  rw [← Finset.prod_pow]
  exact v


variable {d : ℝ} {m L K : ℕ}

abbrev Address (m L : ℕ) := (Fin L → Fin m) × (Fin L → Fin m)
abbrev Test (m : ℕ) := (Bool × Bits m) × (Bool × Bits m)

def checkable (d : ℝ) (z : Test m) :=
  d ≤ spin z.1.1 * meanSpin z.1.2 ∧ d ≤ spin z.2.1 * meanSpin z.2.2

def sampleBits (x y : Bits m) (i : Address m L) : Bits (L+L) :=
  stack (x ∘ i.1) (y ∘ i.2)

def verdict (L : ℕ) (op : Kind) (x : Bits (L+L)) : Bool :=
  op.act (guess (x ∘ lead L L)) (guess (x ∘ after L L))

lemma verdict_stack (x y : Bits L) (op : Kind) :
    verdict L op (stack x y) = op.act (guess x) (guess y) := by
  have a : stack x y ∘ lead L L = x := stack_lead x y
  have b : stack x y ∘ after L L = y := stack_after x y
  rw [verdict,a,b]

def rowFactor (d : ℝ) (op : Kind) (v : Signal (L+L)) (i : Address m L) (z : Test m) :=
  factor d (spin (op.act z.1.1 z.2.1) * v (sampleBits z.1.2 z.2.2 i))

lemma row_factor_pos (p : 0 < d) (q : d ≤ 1) {v : Signal (L+L)}
    (g : ∀ y, |v y| ≤ 1) (op : Kind) (i : Address m L) (z : Test m) :
    0 ≤ rowFactor d op v i z :=
  (factor_pos p q (abs_prod₁ (spin_abs _).le (g _))).le

lemma row_bound (p : 0 < d) (q : d ≤ 1) (u : 0 < L) {op : Kind}
    {v : Signal (L+L)} (g : ∀ y, |v y| ≤ 1) (j : Margin (4*d) (verdict L op) v)
    (K : ℕ) (z : Test m) (i : Address m L) :
    rowFactor d op v i z ^ K ≤ factor d (4*d)^K + (2:ℝ)^K *
      (penalty (d/3) z.1.1 (z.1.2 ∘ i.1) + penalty (d/3) z.2.1 (z.2.2 ∘ i.2)) := by
  have l : 0 < d/3 := by positivity
  have w : d/3 ≤ 1 := by linarith
  have a := penalty_pos l w z.1.1 (z.1.2 ∘ i.1)
  have b := penalty_pos l w z.2.1 (z.2.2 ∘ i.2)
  have pos := row_factor_pos p q g op i z
  by_cases h : d/3 ≤ spin z.1.1 * meanSpin (z.1.2 ∘ i.1) ∧
               d/3 ≤ spin z.2.1 * meanSpin (z.2.2 ∘ i.2)
  · have e := j (sampleBits z.1.2 z.2.2 i)
    have rel : verdict L op (sampleBits z.1.2 z.2.2 i) = op.act z.1.1 z.2.1 := by
      rw [sampleBits,verdict_stack,guess_correct l h.1,guess_correct l h.2]
    rw [rel] at e
    have t : rowFactor d op v i z ≤ factor d (4*d) := by
      unfold rowFactor factor
      nlinarith [mul_le_mul_of_nonneg_left e p.le]
    exact (pow_le_pow_left₀ pos t K).trans (le_add_of_nonneg_right (by positivity))
  · have s : 1 ≤ penalty (d/3) z.1.1 (z.1.2 ∘ i.1) + penalty (d/3) z.2.1 (z.2.2 ∘ i.2) := by
      by_cases z₁ : d/3 ≤ spin z.1.1 * meanSpin (z.1.2 ∘ i.1)
      · have h' := lt_of_not_ge (fun z₂ => h ⟨z₁,z₂⟩)
        exact (bad_bundle l w u _ _ h').trans (le_add_of_nonneg_left a.le)
      · exact (bad_bundle l w u _ _ (lt_of_not_ge z₁)).trans (le_add_of_nonneg_right b.le)
    have t : rowFactor d op v i z ≤ 2 := by
      have e := (abs_le.mp (abs_prod₁ (spin_abs (op.act z.1.1 z.2.1)).le
        (g (sampleBits z.1.2 z.2.2 i)))).1
      unfold rowFactor factor
      nlinarith [mul_le_mul_of_nonneg_left e p.le]
    exact (pow_le_pow_left₀ pos t K).trans
      ((le_mul_of_one_le_right (by positivity) s).trans
       (le_add_of_nonneg_left (pow_nonneg (good_factor p q).1.le _)))

theorem moment (p : 0 < d) (q : d ≤ 1) (u : Scale d K L) (h : 0 < m)
    {op : Kind} {v : Signal (L+L)} (g : ∀ y, |v y| ≤ 1)
    (j : Margin (4*d) (verdict L op) v) (z : Test m) (a : checkable d z) :
    uniform (fun i : Address m L => rowFactor d op v i z ^ K) ≤ riskBase d ^ K / 64 := by
  letI : NeZero m := ⟨h.ne'⟩
  apply (uniform_mono (row_bound p q u.2.1 g j K z)).trans
  rw [uniform_add,uniform_const,uniform_scale,uniform_add]
  rw [uniform_left (β:= Fin L → Fin m) (fun i => penalty (d/3) z.1.1 (z.1.2 ∘ i)),
    uniform_right (α:= Fin L → Fin m) (fun i => penalty (d/3) z.2.1 (z.2.2 ∘ i))]
  apply le_trans _ u.2.2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (sample_mean p q h _ _ a.1 _) (sample_mean p q h _ _ a.2 _)) (by positivity))

lemma test_card {w m : ℕ} (h : 0 < w) (a : m ≤ w+1) :
    Fintype.card (Test m) ≤ 64^w := by
  classical
  simp only [Test,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [show (64:ℕ)=2^6 by decide,← pow_mul,← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Fixed
end ParityNoise
end
