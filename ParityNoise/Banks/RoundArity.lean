import ParityNoise.Banks.RoundCollapse
import ParityNoise.Bounds.Collapse
import Mathlib.Algebra.BigOperators.Fin
import ParityNoise.Model.Profile

/-! A coordinate coupling for product bits. Each term compares two
laws differing only at one entry. The sum is independent of bank width
once the upper coordinate costs have bounded total mass. -/
noncomputable section
namespace ParityNoise
variable {n m : ℕ} {c : Fin m → ℝ} {f : Signal m} {K L : ℝ}

lemma Controls.restrict {c : Fin (m+1) → ℝ} {v : Signal (m+1)} (h : Controls c v)
    (b : Bool) : Controls (tailMean c) (slice v b) := by
  refine ⟨fun i => h.1 i.succ,?_⟩
  intro i s t e
  apply h.2 i.succ
  intro j hj
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    rw [Net.push_succ,Net.push_succ]
    exact e j (fun a => hj (congrArg Fin.succ a))

lemma Controls.slices {c : Fin (m+1) → ℝ} {v : Signal (m+1)} (h : Controls c v) :
    Within (c 0) (slice v false) (slice v true) := by
  intro y
  apply h.2 0
  intro j hj
  cases j using Fin.cases with
  | zero => contradiction
  | succ j => simp

private lemma shift_avg {x y a b u : ℝ} (h : |a-b| ≤ u) :
    |avg x a b-avg y a b| ≤ u*|x-y| := by
  rw [show avg x a b-avg y a b = (a-b)/2*(x-y) by unfold avg; ring]
  have e : |(a-b)/2| ≤ u := by
    rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith [abs_nonneg (a-b)]
  exact abs_prod e le_rfl

lemma cube_change (h : Controls c f) {a b : Means m}
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    |cube m a f-cube m b f| ≤ ∑ i, c i * |a i-b i| := by
  induction m with
  | zero => simp [cube]
  | succ m ih =>
    have ra : ∀ i, |tailMean a i| ≤ 1 := fun i => ha i.succ
    have rb : ∀ i, |tailMean b i| ≤ 1 := fun i => hb i.succ
    have p := cube_diff rb h.slices
    have t := avg_diff (ha 0) (ih (h.restrict false) ra rb) (ih (h.restrict true) ra rb)
    have w := shift_avg (x:=a 0) (y:=b 0) p
    rw [cube,cube,Fin.sum_univ_succ]
    apply le_trans _ (add_le_add w t)
    rw [add_comm (|_|) (|_|)]
    exact abs_sub_le _ _ _

def integrate {m n : ℕ} (v : Fin m → Signal n) (f : Signal m) : Signal n :=
  fun x => cube m (fun i => v i x) f

lemma Cost.compose {v : Fin m → Signal n} (p : Cost K f)
    (q : ∀ i, Cost L (v i)) (h : ∀ i x, |v i x| ≤ 1) (l : 0 ≤ L) :
    Cost (K*L) (integrate v f) := by
  classical
  obtain ⟨c,hc,k⟩ := p
  choose a e g using q
  refine ⟨fun j => ∑ i, c i * a i j, ⟨?_,?_⟩,?_⟩
  · intro j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hc.1 i) ((e i).1 j))
  · intro j x y d
    apply (cube_change hc (fun i => h i x) (fun i => h i y)).trans
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((e i).2 j x y d) (hc.1 i))
  · rw [Finset.sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right k l)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (g i) (hc.1 i)

lemma Cost.shift {v w : Fin m → Signal n} {δ : ℝ} (p : Cost K f)
    (d : 0 ≤ δ) (e : ∀ i, Within δ (v i) (w i))
    (a : ∀ i x, |v i x| ≤ 1) (b : ∀ i x, |w i x| ≤ 1) :
    Within (K*δ) (integrate v f) (integrate w f) := by
  obtain ⟨c,hc,k⟩ := p
  intro x
  apply (cube_change hc (fun i => a i x) (fun i => b i x)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right k d)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (e i x) (hc.1 i))

end ParityNoise

end

/-! Fixed positive parity noise strengthens the fixed-round conclusion
to bounded essential arity, with no bound on bank width. -/
noncomputable section
namespace ParityNoise
variable {u r t ε δ : ℝ}

theorem round_cost (d : ℕ) (l : 0 ≤ u) (h : u < 1) (e : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n (v : Signal n), Rounds (broad u) d n v →
      ∃ w, Cost K w ∧ Within ε v w := by
  induction d generalizing ε with
  | zero =>
    obtain ⟨k,p⟩ := error_small e
    refine ⟨max 1 (allowance u k),le_max_left _ _,?_⟩
    intro n v a
    obtain ⟨w,c,b⟩ := cost_approx l h a k
    exact ⟨w,c.grow (le_max_right _ _),fun x => (b x).trans p.le⟩
  | succ d ih =>
    obtain ⟨K,a,g⟩ := ih (show 0 < ε/2 by positivity)
    have kp : 0 < K := by linarith
    obtain ⟨k,p⟩ := error_small (show 0 < ε/2/K by positivity)
    rw [lt_div_iff₀ kp] at p
    refine ⟨max 1 (K*allowance u k),le_max_left _ _,?_⟩
    intro n v hv
    rw [Rounds] at hv
    apply hull_approx _ (fun _ a b _ _ => Cost.join a b) hv
    rintro _ ⟨m,P,f,hP,hf,rfl⟩
    obtain ⟨w,c,b⟩ := g m f hf
    let Q : Fin m → Signal n := fun i => (P i).cut k 0
    have B (i : Fin m) : (∀ x, |Q i x| ≤ 1) ∧ Cost (allowance u k) (Q i) :=
      (Formula.cut_budget l h (hP i) k).forget l (allowance_pos h k).le
    have T (i : Fin m) : Within (errorAt k) (P i).eval (Q i) :=
      Formula.cut_error ((hP i).widen (broad_one h.le)) k
    have b0 (i : Fin m) (x : Bits n) : |(P i).eval x| ≤ 1 :=
      Formula.eval_bound (broad_bound h.le) (hP i) x
    have b1 := fun i => (B i).1
    have r := c.shift (error_nonneg k) T b0 b1
    refine ⟨_,(c.compose (fun i => (B i).2) b1 (allowance_pos h k).le).grow
      (le_max_right _ _),?_⟩
    intro x
    have t : |gather P f x - gather P w x| ≤ ε/2 :=
      cube_diff (a:=fun i => (P i).eval x) (fun i => b0 i x) b
    have j : |gather P w x - integrate Q w x| ≤ K*errorAt k := r x
    exact (abs_sub_le _ (gather P w x) _).trans (by linarith only [t,j,p])

theorem round_essential_limit (d : ℕ) (lo : 0 ≤ u) (hi : u < 1) (p : 0 < δ) :
    ∃ N : ℕ, ∀ n (f : Bits n → Bool) (v : Signal n),
    Rounds (broad u) d n v → Margin δ f v → Junta N f := by
  obtain ⟨K,_,k⟩ := round_cost d lo hi (show 0 < δ/2 by positivity)
  have e : 0 < δ-δ/2 := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (K/(2*(δ-δ/2)))
  rw [div_lt_iff₀ (by positivity)] at hN
  refine ⟨N,?_⟩
  intro n f v hv m
  obtain ⟨w,c,b⟩ := k n v hv
  exact c.junta (b.transfer m) e hN.le

theorem fixed_round_noisy (d : ℕ) (F : Class)
    (hr : |r| ≤ R) (hp : 0 < |t|) (ht : |t| < 1) :
    Supports (Rounds (pair r t) d) F ↔ Bounded F := by
  constructor
  · rintro ⟨δ,p,h⟩
    obtain ⟨N,b⟩ := round_essential_limit d (abs_nonneg t) ht p
    refine ⟨N,?_⟩
    intro n hn f hf
    obtain ⟨v,g,m⟩ := h n hn f hf
    exact b n f v (Rounds.widen (embed_pair hr le_rfl) g) m
  · intro h
    obtain ⟨δ,p,g⟩ := bounded_supports F r hp ht.le h
    refine ⟨δ,p,?_⟩
    intro n hn f hf
    obtain ⟨v,hv,m⟩ := g n hn f hf
    exact ⟨v,Rounds.pad d hv,m⟩

end ParityNoise

end
