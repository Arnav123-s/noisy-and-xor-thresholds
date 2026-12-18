import ParityNoise.Simulation.Accounting
import ParityNoise.Simulation.Sampling
import Mathlib.Data.Finset.Card
import ParityNoise.Banks.Coupling
import ParityNoise.Programs.Syntax
import ParityNoise.Simulation.Concentration
import ParityNoise.Observations.GateLower
import ParityNoise.Observations.Exposure

/-! A single common bank can implement all independently drawn children
of a layer. The equality holds for every statistic of the resulting vector. -/
noncomputable section
namespace ParityNoise
variable {m n k l : ℕ} {G : Basis}

def beside (f : Formula k) (g : Fin m → Formula l) : Fin (m+1) → Formula (l+k) :=
  prepend (f.pull (lead l k)) (fun i => (g i).pull (after l k))

lemma beside_ok {f : Formula k} {g : Fin m → Formula l} (hf : f.Legal G)
    (hg : ∀ i, (g i).Legal G) : ∀ i, (beside f g i).Legal G := by
  intro i
  cases i using Fin.cases with
  | zero => rw [beside,pre_zero]; exact hf.pull _
  | succ j => rw [beside,pre_succ]; exact (hg j).pull _

lemma beside_eval (f : Formula k) (g : Fin m → Formula l) (V : Signal (m+1))
    (x : Bits k) (y : Bits l) :
    gather (beside f g) V (stack x y) =
      avg (f.eval x) (gather g (slice V false) y) (gather g (slice V true) y) := by
  have e : tailMean (fun i => (beside f g i).eval (stack x y)) =
      fun i => (g i).eval y := by
    funext i
    simp only [tailMean,beside,pre_succ,Formula.eval_pull,stack_after]
  unfold gather
  rw [cube,e]
  simp only [beside,pre_zero,Formula.eval_pull,stack_lead]

lemma block_law (a : Means k) (b : Means l)
    (f : Formula k) (g : Fin m → Formula l) (V : Signal (m+1)) :
    cube (l+k) (stack a b) (gather (beside f g) V) =
      avg (cube k a f.eval) (cube l b (gather g (slice V false)))
        (cube l b (gather g (slice V true))) := by
  rw [cube_stack]
  simp only [beside_eval,cube_avg,cube_avg_base]

lemma parallel_bank {P : Fin m → Signal n} (hp : ∀ i, Layers G (k+1) n (P i)) :
    ∃ (l : ℕ) (Q : Fin l → Signal n) (g : Fin m → Formula l),
      (∀ i, Layers G k n (Q i)) ∧ (∀ i, (g i).Legal G) ∧
      ∀ V : Signal m, integrate P V = integrate Q (gather g V) := by
  induction m with
  | zero =>
    refine ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    intro V
    rfl
  | succ m ih =>
    obtain ⟨i,A,f,hA,hf,e⟩ := hp 0
    obtain ⟨l,B,g,hB,hg,u⟩ := ih (P:=fun j => P j.succ) (fun j => hp j.succ)
    refine ⟨l+i,stack A B,beside f g,stack_ok A B _ hA hB,beside_ok hf hg,?_⟩
    intro V
    funext x
    have s (b : Bool) := congrFun (u (slice V b)) x
    unfold integrate at s ⊢
    rw [stack_apply,block_law,cube,e]
    exact congrArg₂ (avg _) (s false) (s true)

lemma push_layers {P : Fin m → Signal n} (hp : ∀ i, Layers G k n (P i))
    {V : Signal m} {j : ℕ} (hV : Rounds G j m V) :
    Rounds G (j+k+1) n (integrate P V) := by
  classical
  induction k generalizing m j with
  | zero =>
    have e (i : Fin m) : Trees G n (P i) := hp i
    unfold Trees at e
    choose f hf eq using e
    exact Hull.point ⟨m,f,V,hf,hV,by funext x; simp only [integrate,gather,eq]⟩
  | succ k ih =>
    obtain ⟨l,Q,g,hQ,hg,eq⟩ := parallel_bank hp
    have b : Rounds G (j+1) l (gather g V) := Hull.point ⟨m,g,V,hg,hV,rfl⟩
    rw [eq V,show j+(k+1)+1 = (j+1)+k+1 by omega]
    exact ih hQ b

theorem Layers.toRounds {v : Signal n} (h : Layers G k n v) : Rounds G k n v := by
  cases k with
  | zero => exact Hull.point h
  | succ k =>
    obtain ⟨m,P,f,hp,hf,rfl⟩ := h
    have z : Rounds G 0 m f.eval := Hull.point ⟨f,hf,rfl⟩
    simpa only [Nat.zero_add] using push_layers hp z

end ParityNoise

end

/-! Balanced products of parity characters, with a uniform number of
restoring layers between consecutive sizes of blocks. -/
noncomputable section
namespace ParityNoise
variable {n j : ℕ} {r t : ℝ}

def Enough (r t : ℝ) (j : ℕ) :=
  bandSize r t ≤ (1+bandSize r t)^j * (t*(bandSize r t*bandSize r t))

lemma enough_layers (h : Region r t) : ∃ j, Enough r t j := by
  exact geometric (q:=1+bandSize r t) (by linarith [h.band_pos])
    (mul_pos h.tp (mul_pos h.band_pos h.band_pos)) (bandSize r t)

lemma leaf_layer (h : Region r t) (S : Finset (Fin n)) (b : S.card ≤ 1) :
    ∃ v, Layers (pair r t) 0 n v ∧ Margin (bandSize r t) (parityOf S) v := by
  by_cases e : S.card = 0
  · rw [Finset.card_eq_zero.mp e]
    refine ⟨_,⟨Formula.lit false,trivial,rfl⟩,?_⟩
    intro x
    simpa only [parity_spin,Finset.prod_empty,Formula.eval,spin_false,one_mul] using h.band_le
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    refine ⟨_,⟨Formula.bit i,trivial,rfl⟩,?_⟩
    intro x
    simpa only [parity_spin,Finset.prod_singleton,Formula.eval,spin_sq] using h.band_le

theorem parity_layers (h : Region r t) (e : Enough r t j)
    (k : ℕ) (S : Finset (Fin n)) (b : S.card ≤ 2^k) :
    ∃ v, Layers (pair r t) ((j+1)*k) n v ∧ Margin (bandSize r t) (parityOf S) v := by
  induction k generalizing S with
  | zero =>
    rw [Nat.mul_zero]
    exact leaf_layer h S (by simpa using b)
  | succ k ih =>
    obtain ⟨U,hu,hc⟩ := Finset.exists_subset_card_eq (min_le_left S.card (2^k))
    have l : (S \ U).card ≤ 2^k := by
      rw [Finset.card_sdiff hu,hc]
      rw [pow_succ] at b
      omega
    obtain ⟨v,hv,mv⟩ := ih _ l
    obtain ⟨w,hw,mw⟩ := ih U (hc.le.trans (min_le_right _ _))
    have m : Margin (t*(bandSize r t*bandSize r t)) (parityOf S) (fun x => t*(v x*w x)) := by
      intro x
      have a := xor_margin h.band_pos.le h.t0 mv mw x
      simp only [spin_xor,parity_spin,Finset.prod_sdiff hu] at a
      rw [parity_spin]
      exact a
    have z := mul_pos h.tp (mul_pos h.band_pos h.band_pos)
    obtain ⟨g,hg,u⟩ := layer_restore h z.le (hv.xor hw) m j
    rw [min_eq_left (show _ ≤ _ from e)] at u
    rw [show (j+1)*(k+1) = (j+1)*k+1+j by ring]
    exact ⟨g,hg,u⟩

theorem parity_round_upper (h : Region r t) :
    ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 1 ≤ c ∧ ∀ k n : ℕ, n ≤ 2^k →
      ∃ v, Rounds (pair r t) (c*k) n v ∧ Margin δ (fullParity n) v := by
  obtain ⟨j,e⟩ := enough_layers h
  refine ⟨bandSize r t,j+1,h.band_pos,by omega,?_⟩
  intro k n b
  obtain ⟨v,p,m⟩ := parity_layers h e k (Finset.univ : Finset (Fin n)) (by simpa)
  exact ⟨v,p.toRounds,m⟩

theorem concrete_upper (k n : ℕ) (b : n ≤ 2^k) :
    ∃ v, Rounds (pair (gain (1/8)) (gain (1/128))) (67*k) n v ∧
      Margin (1571/32768) (fullParity n) v := by
  have h : Region (gain (1/8)) (gain (1/128)) := by constructor <;> norm_num [gain]
  have e : Enough (gain (1/8)) (gain (1/128)) 66 := by
    norm_num [Enough,bandSize,linear,gain]
  obtain ⟨v,p,m⟩ := parity_layers h e k (Finset.univ : Finset (Fin n)) (by simpa)
  rw [show (1571:ℝ)/32768 = bandSize (gain (1/8)) (gain (1/128)) by
    norm_num [bandSize,linear,gain]]
  exact ⟨v,p.toRounds,m⟩

end ParityNoise

end

/-! Matching order of growth for the number of sharing rounds.
The statements use integer inequalities to avoid logarithm conventions. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {r t u δ K : ℝ}

lemma parity_cost {v : Signal n} (h : Margin δ (fullParity n) v)
    (p : LocalCost K v (fun _ => false)) : 2*δ*n ≤ K := by
  obtain ⟨c,k,w⟩ := local_fractional h p
  have e (i : Fin n) : 2*δ ≤ c i := by
    obtain ⟨a,b,t⟩ := Witness.sensitivity i
    rw [← t c]
    exact w _ (by rw [a,b]; decide)
  have g := (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => e i)).trans k.2
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_comm (n:ℝ)] using g

theorem parity_round_lower (l : 0 ≤ u) (h : u < 1) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ d n (v : Signal n) (δ : ℝ), Rounds (broad u) d n v →
      Margin δ (fullParity n) v → 2*δ*n ≤ K^(d+1) := by
  obtain ⟨K,g,e⟩ := round_local_bound l h
  exact ⟨K,g,fun d n v _ hv m => parity_cost m (e d n v hv _)⟩

def LogSharing (r t : ℝ) : Prop :=
  (∃ K : ℝ, 2 ≤ K ∧ ∀ d n (v : Signal n) (δ : ℝ), Rounds (pair r t) d n v →
    Margin δ (fullParity n) v → 2*δ*n ≤ K^(d+1)) ∧
  (∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 1 ≤ c ∧ ∀ k n : ℕ, n ≤ 2^k →
    ∃ v, Rounds (pair r t) (c*k) n v ∧ Margin δ (fullParity n) v)

theorem logarithmic_sharing (h : Region r t) (l : |r| ≤ R) (q : t < 1) :
    LogSharing r t := by
  obtain ⟨K,a,b⟩ := parity_round_lower h.t0 q
  refine ⟨⟨K,a,?_⟩,parity_round_upper h⟩
  intro d n v δ hv m
  exact b d n v δ (Rounds.widen (embed_pair l (abs_of_nonneg h.t0).le) hv) m

theorem two_noise_logarithmic : LogSharing (gain (1/8)) (gain (1/128)) := by
  apply logarithmic_sharing
  · constructor <;> norm_num [gain]
  · rw [abs_le]; constructor <;> unfold gain <;> linarith [R_lo]
  · norm_num [gain]

end ParityNoise

end

/-! Sharp order for the number of shared gates. The upper bound even
charges all gates. The same basis is used on the two sides. -/
noncomputable section
namespace ParityNoise
variable {r t : ℝ}

theorem parity_size_upper (h : Region r t) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A : ℕ, 0 < A ∧ ∀ k n : ℕ, n ≤ 2^k →
      ∃ v, Full (pair r t) (A*n*(k+1)) n v ∧ Margin δ (fullParity n) v := by
  obtain ⟨δ,e,A,g,b⟩ := ideal_simulation h
  refine ⟨δ,e,A,g,?_⟩
  intro k n hn
  obtain ⟨p,u,v⟩ := ideal_parity n
  simpa only [u,v] using b k n p (by rwa [u])

def OptimalCount (r t : ℝ) : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
      ∀ n s (v : Signal n), N ≤ n → Shared (pair r t) s n v →
        Margin δ (fullParity n) v → δ*n*Real.log n ≤ K*s) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∃ A : ℕ, 0 < A ∧ ∀ k n : ℕ, n ≤ 2^k →
      ∃ v, Shared (pair r t) (A*n*(k+1)) n v ∧ Margin δ (fullParity n) v)

theorem optimal_count (h : Region r t) (l : |r| ≤ R) (q : t < 1) : OptimalCount r t := by
  obtain ⟨K,a,b⟩ := shared_parity_lower h.t0 q
  obtain ⟨δ,e,A,g,f⟩ := parity_size_upper h
  refine ⟨⟨K,a,?_⟩,δ,e,A,g,?_⟩
  · intro d hd
    obtain ⟨N,c⟩ := b d hd
    refine ⟨N,?_⟩
    intro n s v hn p m
    exact c n s v hn (Shared.widen (embed_pair l (abs_of_nonneg h.t0).le) p) m
  · intro k n hn
    obtain ⟨v,hv,m⟩ := f k n hn
    exact ⟨v,hv.shared,m⟩

theorem two_noise_optimal : OptimalCount (gain (1/8)) (gain (1/128)) := by
  apply optimal_count
  · constructor <;> norm_num [gain]
  · rw [abs_le]; constructor <;> unfold gain <;> linarith [R_lo]
  · norm_num [gain]

end ParityNoise

end

/-! Witnesses at the observation level. The per-query restrictions on
raw-input variation and on minimum atom are logically different. -/
noncomputable section
namespace ParityNoise.Witness
variable {n : ℕ} {t : ℝ}

lemma parity_probes (S : Finset (Fin n)) (l : 0 ≤ t) (u : t ≤ 1) :
    Experiment ((1-t)/2) 1 n S.card
      (fun x => t^S.card * ∏ i ∈ S, spin (x i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Finset.prod_empty,pow_zero,mul_one]
    exact .finish (by simp) (smooth_constant zero_le_one _)
  | @insert i S hi ih =>
    let p : Signal n := fun x => (1+t*spin (x i))/2
    have a : atoms ((1-t)/2) p := by
      intro x
      unfold p
      cases x i <;> simp only [spin_false,spin_true] <;> constructor <;> linarith
    have d : smoothAt 1 p := by
      intro x
      rw [variation,Finset.sum_eq_single i]
      · unfold p
        rw [neighbor_self,spin_flip,abs_le]
        cases x i <;> simp only [spin_false,spin_true] <;> constructor <;> linarith
      · intro j _ hj
        simp [p,neighbor,Ne.symm hj]
      · simp
    rw [Finset.card_insert_of_not_mem hi]
    convert Experiment.ask a d ih ih.reverse using 1
    funext x
    rw [Finset.prod_insert hi,pow_succ]
    unfold selectLaw p
    ring

theorem vanishing_atom (n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η = 1/(4*((n:ℝ)+1)) ∧
    ∃ v, Experiment η 1 n n v ∧ Margin (1/2) (fullParity n) v := by
  let d : ℝ := 1/(2*((n:ℝ)+1))
  have e : 0 < d := by unfold d; positivity
  have h : d*(2*((n:ℝ)+1)) = 1 := div_mul_cancel₀ 1 (by positivity)
  have w : d ≤ 1/2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have g := parity_probes (Finset.univ : Finset (Fin n)) (t:=1-d) (by linarith) (by linarith)
  rw [Finset.card_univ,Fintype.card_fin] at g
  refine ⟨(1-(1-d))/2,by linarith,by unfold d; field_simp; ring,_,g,?_⟩
  intro x
  simp only [fullParity,← parity_spin,mul_left_comm (spin _),spin_sq,mul_one]
  exact (show 1/2 ≤ 1-n*d by linarith).trans (small_loss d (by linarith) n)

theorem unrestricted_probe (n : ℕ) :
    ∃ p : Signal n, atoms (1/4) p ∧
    (∀ x, variation p x = n/2) ∧
    Margin (1/2) (fullParity n) (selectLaw p (fun _ => 1) (fun _ => -1)) := by
  let p : Signal n := fun x => (2+spin (fullParity n x))/4
  refine ⟨p,?_,?_,?_⟩
  · intro x
    unfold p
    cases fullParity n x <;> norm_num
  · intro x
    have l (i : Fin n) : |p x-p (neighbor i x)| = 1/2 := by
      unfold p
      rw [full_flip]
      cases fullParity n x <;> norm_num
    simp only [variation,l,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  · intro x
    unfold selectLaw p
    cases fullParity n x <;> norm_num

end ParityNoise.Witness

end
