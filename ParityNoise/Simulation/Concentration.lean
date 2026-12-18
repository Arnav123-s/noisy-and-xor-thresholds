import ParityNoise.Simulation.Sampling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ParityNoise.Banks.Forests
import ParityNoise.Simulation.Accounting
import ParityNoise.Wires.Separation
import ParityNoise.Simulation.Gates

/-! A one-sided product bound for a bundle of conditionally independent
samples. The product is used only in the proof, never as a gate. -/
noncomputable section
namespace ParityNoise
variable {m : ℕ} {d x : ℝ}

def factor (d x : ℝ) := 1+d/6*(2*d-x)
def penalty (d : ℝ) (b : Bool) (y : Bits m) :=
  ∏ i, factor d (spin b*spin (y i))
def riskBase (d : ℝ) := 1-d*d/6

lemma factor_pos (p : 0 < d) (q : d ≤ 1) (a : |x| ≤ 1) : 0 < factor d x := by
  unfold factor
  nlinarith only [sq_nonneg d,mul_le_mul_of_nonneg_left (abs_le.mp a).2 p.le,q]

lemma factor_log (p : 0 < d) (q : d ≤ 1) (a : |x| ≤ 1) :
    d/6*(d-x) ≤ Real.log (factor d x) := by
  have g := factor_pos p q a
  have l : |d-x| ≤ 2 := (abs_sub _ _).trans (by linarith [abs_of_pos p])
  have u : |2*d-x| ≤ 3 := (abs_sub _ _).trans (by linarith [abs_of_pos (show 0 < 2*d by linarith)])
  have j := (le_abs_self _).trans (abs_prod l u)
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos g)
  apply le_of_mul_le_mul_right _ g
  rw [sub_mul,inv_mul_cancel₀ g.ne']
  unfold factor
  linarith only [mul_le_mul_of_nonneg_left j (sq_nonneg d)]

lemma penalty_pos (p : 0 < d) (q : d ≤ 1) (b : Bool) (y : Bits m) :
    0 < penalty d b y := Finset.prod_pos fun i _ =>
  factor_pos p q (abs_prod₁ (spin_abs b).le (spin_abs (y i)).le)

lemma bad_bundle (p : 0 < d) (q : d ≤ 1) (l : 0 < m) (b : Bool) (y : Bits m)
    (h : spin b * meanSpin y < d) : 1 ≤ penalty d b y := by
  apply (Real.log_le_log_iff zero_lt_one (penalty_pos p q b y)).mp
  have a (i : Fin m) : |spin b * spin (y i)| ≤ 1 :=
    abs_prod₁ (spin_abs b).le (spin_abs _).le
  rw [Real.log_one,penalty,Real.log_prod _ _ (fun i _ => (factor_pos p q (a i)).ne')]
  apply le_trans _ (Finset.sum_le_sum (fun i _ => factor_log p q (a i)))
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [meanSpin,← mul_div_assoc,div_lt_iff₀ (by exact_mod_cast l : 0 < (m:ℝ))] at h
  exact mul_nonneg (by positivity) (by linarith)

lemma product_average (b : Bool) (x d : ℝ) (m : ℕ) :
    cube m (fun _ => x) (penalty d b) = (factor d (spin b*x))^m := by
  induction m with
  | zero => simp [cube,penalty]
  | succ m ih =>
    have j (i : Bool) :
        slice (@penalty (m+1) d b) i = fun y => factor d (spin b*spin i) * penalty d b y := by
      funext y
      simp only [slice,penalty,Fin.prod_univ_succ,Net.push_zero,Net.push_succ]
    rw [cube,j,j,cube_scale,cube_scale]
    have z : tailMean (fun _ : Fin (m+1) => x) = fun _ => x := rfl
    rw [z,ih,pow_succ,spin_false,spin_true]
    unfold avg factor
    ring

lemma risk_range (p : 0 < d) (q : d ≤ 1) : 0 < riskBase d ∧ riskBase d < 1 := by
  unfold riskBase
  constructor <;> nlinarith [sq_pos_of_pos p]

lemma product_bound (p : 0 < d) (q : d ≤ 1) (b : Bool) (l : |x| ≤ 1)
    (e : 3*d ≤ spin b*x) (m : ℕ) :
    cube m (fun _ => x) (penalty d b) ≤ (riskBase d)^m := by
  rw [product_average]
  apply pow_le_pow_left₀ (factor_pos p q (abs_prod₁ (spin_abs b).le l)).le _ m
  unfold factor riskBase
  linarith only [mul_le_mul_of_nonneg_left e p.le]

end ParityNoise

end

/-! A bit already sampled from mean p can be coupled to mean q by
flipping in just one direction. A deterministic source is allowed. -/
noncomputable section
namespace ParityNoise
variable {p q z : ℝ}

def Separated (z p : ℝ) := |p| ≤ 1 ∧ (|p| = 1 ∨ |p| ≤ 1-z)

def jump (p q : ℝ) (b : Bool) : ℝ :=
  if b then (if p < q then (q-p)/(1-p) else 0)
  else (if q < p then (p-q)/(1+p) else 0)

def moved (p q : ℝ) (b : Bool) := spin b * (1 - 2*jump p q b)

lemma jump_range (_a : |p| ≤ 1) (b : |q| ≤ 1) (i : Bool) :
    0 ≤ jump p q i ∧ jump p q i ≤ 1 := by
  rw [abs_le] at b
  cases i
  · by_cases h : q < p
    · have d : 0 < 1+p := by linarith
      simp only [jump,Bool.false_eq_true,ite_false,if_pos h]
      exact ⟨div_nonneg (sub_nonneg.mpr h.le) d.le,(div_le_one d).mpr (by linarith)⟩
    · simp [jump,h]
  · by_cases h : p < q
    · have d : 0 < 1-p := by linarith
      simp only [jump,ite_true,if_pos h]
      exact ⟨div_nonneg (sub_nonneg.mpr h.le) d.le,(div_le_one d).mpr (by linarith)⟩
    · simp [jump,h]

lemma moved_bound (a : |p| ≤ 1) (b : |q| ≤ 1) (i : Bool) : |moved p q i| ≤ 1 := by
  obtain ⟨e,f⟩ := jump_range a b i
  rw [moved,abs_mul,spin_abs,one_mul,abs_le]
  constructor <;> linarith

lemma moved_mean (a : |p| ≤ 1) (b : |q| ≤ 1) :
    avg p (moved p q false) (moved p q true) = q := by
  rw [abs_le] at a b
  rcases lt_trichotomy p q with h|h|h
  · have d : 1-p ≠ 0 := by linarith
    simp only [avg,moved,jump,spin_false,spin_true,Bool.false_eq_true,ite_false,ite_true,
      if_pos h,if_neg (not_lt.mpr h.le)]
    field_simp
    ring
  · subst p
    simp [avg,moved,jump]
    ring
  · have d : 1+p ≠ 0 := by linarith
    simp only [avg,moved,jump,spin_false,spin_true,Bool.false_eq_true,ite_false,ite_true,
      if_pos h,if_neg (not_lt.mpr h.le)]
    field_simp
    ring

lemma jump_charge (hz : 0 < z) (hu : z ≤ 1) (a : Separated z p) (b : |q| ≤ 1)
    (i : Bool) : jump p q i ≤ (1/z)*|p-q| := by
  rw [abs_le] at b
  have n : 0 ≤ 1/z*|p-q| := by positivity
  cases i
  · by_cases h : q < p
    · have d : z ≤ 1+p := by
        rcases a.2 with e|e
        · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e with l|l <;> linarith
        · linarith [(abs_le.mp e).1]
      simp only [jump,Bool.false_eq_true,ite_false,if_pos h,abs_of_pos (sub_pos.mpr h)]
      rw [one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (by linarith) hz d
    · simpa only [jump,Bool.false_eq_true,ite_false,if_neg h] using n
  · by_cases h : p < q
    · have d : z ≤ 1-p := by
        rcases a.2 with e|e
        · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e with l|l <;> linarith
        · linarith [(abs_le.mp e).2]
      simp only [jump,ite_true,if_pos h,abs_sub_comm p q,abs_of_pos (sub_pos.mpr h)]
      rw [one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (by linarith) hz d
    · simpa only [jump,ite_true,if_neg h] using n

lemma moved_jump (p q : ℝ) (i : Bool) :
    avg (moved p q i) (gapBit i false) (gapBit i true) = jump p q i := by
  cases i <;> simp [avg,moved,gapBit]

end ParityNoise

end

/-! Resample every bank coordinate with the one-bit conditional law.
Taking the conditional product then averaging the old bank gives exactly
the new product law. No conditional independence of reused outputs is assumed. -/
noncomputable section
namespace ParityNoise
variable {m : ℕ} {a b : Means m} {f g : Signal m}

lemma cube_add (a : Means m) (f g : Signal m) :
    cube m a (fun z => f z + g z) = cube m a f + cube m a g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have t (i : Bool) : slice (fun z => f z + g z) i =
        fun y => slice f i y + slice g i y := rfl
    simp only [cube,t,ih]
    unfold avg
    ring

lemma cube_sum {ι : Type} (a : Means m) (S : Finset ι) (v : ι → Signal m) :
    cube m a (fun z => ∑ i ∈ S, v i z) = ∑ i ∈ S, cube m a (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cube_const]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,cube_add,ih]

lemma cube_mono (ha : ∀ i, |a i| ≤ 1) (e : ∀ z, f z ≤ g z) :
    cube m a f ≤ cube m a g := by
  induction m with
  | zero => exact e _
  | succ m ih =>
    have l := abs_le.mp (ha 0)
    have h : ∀ i, |tailMean a i| ≤ 1 := fun i => ha i.succ
    rw [cube,cube,avg,avg]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih h (fun y => e (Net.push false y))) (by linarith))
      (mul_le_mul_of_nonneg_left (ih h (fun y => e (Net.push true y))) (by linarith))

lemma cube_positive (ha : ∀ i, |a i| ≤ 1) (e : ∀ z, 0 ≤ f z) :
    0 ≤ cube m a f := by
  simpa only [cube_const] using cube_mono (f:=fun _ => 0) ha e

lemma cube_error (ha : ∀ i, |a i| ≤ 1) {d : Signal m} (e : ∀ z, |f z - g z| ≤ d z) :
    |cube m a f - cube m a g| ≤ cube m a d := by
  have l := cube_mono (g:=fun z => g z + d z) ha (fun z =>
    show f z ≤ g z + d z by linarith [(abs_le.mp (e z)).2])
  have r := cube_mono (g:=fun z => f z + d z) ha (fun z =>
    show g z ≤ f z + d z by linarith [(abs_le.mp (e z)).1])
  rw [cube_add] at l r
  rw [abs_le]
  constructor <;> linarith

lemma cube_pin (a : Means m) (i : Fin m) (w : Bool → ℝ) :
    cube m a (fun y => w (y i)) = avg (a i) (w false) (w true) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => rw [cube]; unfold slice; simp only [Net.push_zero,cube_const]
    | succ i =>
      rw [cube]
      have s (b : Bool) : slice (fun y => w (y i.succ)) b = fun z => w (z i) := by
        funext z
        rw [slice,Net.push_succ]
      rw [s,s,ih]
      unfold avg tailMean
      ring

def shiftBits (a b : Means m) (x : Bits m) : Means m := fun i => moved (a i) (b i) (x i)

lemma cube_coupling (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) (V : Signal m) :
    cube m a (fun x => cube m (shiftBits a b x) V) = cube m b V := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let q (i : Bool) (x : Bits m) :=
      cube m (shiftBits (tailMean a) (tailMean b) x) (slice V i)
    have s (i : Bool) :
        slice (fun x => cube (m+1) (shiftBits a b x) V) i =
          fun y => avg (moved (a 0) (b 0) i) (q false y) (q true y) := by
      funext y
      rw [slice,cube]
      have l : tailMean (shiftBits a b (Net.push i y)) =
          shiftBits (tailMean a) (tailMean b) y := by
        funext j
        simp only [tailMean,shiftBits,Net.push_succ]
      rw [l]
      simp only [shiftBits,Net.push_zero,q,tailMean]
    have u (i : Bool) : cube m (tailMean a) (q i) = cube m (tailMean b) (slice V i) :=
      ih (fun j => ha j.succ) (fun j => hb j.succ) _
    rw [cube,s,s,cube_avg,cube_avg,u,u,cube]
    conv_rhs => rw [← moved_mean (ha 0) (hb 0)]
    unfold avg
    ring

end ParityNoise

end

/-! A bad bundle loses at most two units of signed response. Good bundles
can be arbitrarily correlated with earlier wires. -/
noncomputable section
namespace ParityNoise
variable {m n : ℕ} {d u : ℝ}

lemma batch_margin (p : 0 < d) (q : d ≤ 1) (l : 0 < m)
    (b c : Bool) {v : Signal n} {g : Signal (n+m)} {x : Bits n}
    (h : |v x| ≤ 1) (a : 3*d ≤ spin b*v x) (t : ∀ y, |g y| ≤ 1) (e : u ≤ 1)
    (f : ∀ y : Bits m, d ≤ spin b*meanSpin y → u ≤ spin c*g (stack y x)) :
    u - 2*(riskBase d)^m ≤ spin c*batch m v g x := by
  have j (y : Bits m) : u + (-2)*penalty d b y ≤ spin c*g (stack y x) := by
    rcases lt_or_ge (spin b*meanSpin y) d with w|w
    · have i := (abs_le.mp (abs_prod₁ (spin_abs c).le (t (stack y x)))).1
      linarith only [e,i,bad_bundle p q l b y w]
    · linarith only [f y w,penalty_pos p q b y]
  have i := cube_mono (a:=fun _ => v x) (fun _ => h) j
  rw [cube_add _ (fun _ => u) (fun y => (-2)*penalty d b y),cube_const,cube_scale,
    cube_scale] at i
  unfold batch
  linarith only [i,product_bound p q b h a m]

lemma bundle_width (p : 0 < d) (q : d ≤ 1) :
    ∃ M : ℕ, 0 < M ∧ ∀ k N : ℕ, N ≤ 2^k →
      2*(N:ℝ)*(riskBase d)^(M*(k+1)) ≤ d/2 := by
  obtain ⟨a,b⟩ := risk_range p q
  obtain ⟨M,j⟩ := geometric (one_lt_inv₀ a |>.mpr b) (show 0 < d/4 by positivity) 1
  rw [inv_pow,inv_mul_eq_div,le_div_iff₀ (pow_pos a M),one_mul] at j
  have l : 0 < M := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at j
    linarith
  refine ⟨M,l,?_⟩
  intro k N hk
  have v : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hk
  have w : (2*riskBase d^M)^k ≤ 1 :=
    pow_le_one₀ (by positivity) (by linarith)
  calc
    _ ≤ 2*2^k*(riskBase d)^(M*(k+1)) := by
      gcongr
    _ = 2*(2*riskBase d^M)^k*riskBase d^M := by
      rw [pow_mul,pow_succ,mul_pow]
      ring
    _ ≤ 2*1*(d/4) := by gcongr
    _ = _ := by ring

end ParityNoise

end

/-! Simulate an arbitrary ideal topological program. The continuation
receives one bundle for the next gate and all of its earlier wires.
The cost counts *all* primitive gates of every deterministic realization. -/
noncomputable section
namespace ParityNoise
variable {r t : ℝ} {c m n l : ℕ}

lemma simulate (h : Region r t) (hc : Prepared r t c) (hm : 0 < m)
    (p : Ideal n) (P : Fin n → Signal l) (a : ∀ i, Slot (P i)) :
    ∃ v, Full (pair r t) (c*m*p.size) l v ∧ ∀ x y, Encodes (floorBias r t) P x y →
      floorBias r t - 2*p.size*(riskBase (floorBias r t))^m ≤ spin (p.eval y)*v x := by
  induction p generalizing l with
  | output i =>
    refine ⟨access P i,?_,?_⟩
    · simpa only [Ideal.size,mul_zero] using Slot.zero_cost (pair r t) (access_ok a i)
    · intro x y e
      simpa only [Ideal.eval,Ideal.size,Nat.cast_zero,mul_zero,zero_mul,sub_zero]
        using e.access h.floor_le i
  | gate op i j q ih =>
    obtain ⟨z,f,g⟩ := hc (access_ok a i) (access_ok a j) op
    obtain ⟨v,b,k⟩ := ih (enlarge m P) (enlarge_slots hm a)
    refine ⟨batch m z v,?_,?_⟩
    · rw [Ideal.size,show c*m*(q.size+1) = c*m+c*m*q.size by ring]
      exact f.draws m b
    · intro x y e
      have l := g x _ _ (e.access h.floor_le i) (e.access h.floor_le j)
      have d := (risk_range h.floor_pos h.floor_le).1
      let bit := op.act (i.get y) (j.get y)
      have t₀ := batch_margin h.floor_pos h.floor_le hm bit (q.eval (Net.push bit y))
        (f.single.bound h.valid x) l (b.bound h.valid)
        (show floorBias r t - 2*q.size*(riskBase (floorBias r t))^m ≤ 1 from
          (sub_le_self _ (by positivity)).trans h.floor_le)
        (fun _ u => k _ _ (e.push u))
      rw [Ideal.eval,Ideal.size,Nat.cast_succ]
      unfold bit at t₀
      linarith only [t₀]

theorem ideal_simulation (h : Region r t) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A : ℕ, 0 < A ∧ ∀ k n : ℕ, ∀ p : Ideal n, p.size ≤ 2^k →
      ∃ v, Full (pair r t) (A*p.size*(k+1)) n v ∧ Margin δ p.eval v := by
  obtain ⟨M,hM,b⟩ := bundle_width h.floor_pos h.floor_le
  obtain ⟨c,g⟩ := h.prepare
  refine ⟨floorBias r t/2,half_pos h.floor_pos,c*M+1,Nat.succ_pos _,?_⟩
  intro k n p hp
  have a : 0 < M*(k+1) := Nat.mul_pos hM (Nat.succ_pos _)
  obtain ⟨v,f,j⟩ := simulate h g a p (fun i x => spin (x i)) Slot.bit
  refine ⟨v,f.grow ?_,?_⟩
  · calc
      _ = c*M*p.size*(k+1) := by ring
      _ ≤ _ := by gcongr; omega
  · intro x
    have e : Encodes (floorBias r t) (fun i x => spin (x i)) x x :=
      fun i => by simpa only [spin_sq] using h.floor_le
    linarith only [j x x e,b k p.size hp]

end ParityNoise

end
