import ParityNoise.Fifth.Gap
import ParityNoise.Fifth.Flow
import ParityNoise.Windows.SharpStrips
import ParityNoise.Fifth.Paths
import ParityNoise.Model.Profile
import ParityNoise.Fifth.Existence

/-! Propagate the exceptional singleton flips through a forest. Only
the first parity operations consume the induction budget. -/
noncomputable section
namespace ParityNoise.Five
variable {n D E K : ℕ} {t M δ e m : ℝ} {f : Formula n}

def Covered (t M e : ℝ) (D : ℕ) (f : Formula n) :=
  ∃ S : Finset (Fin n), S.card ≤ D ∧
    ∀ i ∉ S, CompactPair t M e (f.prob (base n)) (f.prob (spike i))

def Tops (t M e : ℝ) (D : ℕ) :=
  ∀ {n} {f g : Formula n}, f.Legal (pair 1 t) → g.Legal (pair 1 t) →
    Covered t M e D (.node .parity t f g)

def Ceiling (t M e : ℝ) (D : ℕ) :=
  ∀ {n} {f : Formula n}, f.Legal (pair 1 t) → Covered t M e D f

lemma Covered.grow (a : Covered t M e D f) (b : D ≤ E) : Covered t M e E f := by
  obtain ⟨S,i,j⟩ := a
  exact ⟨S,i.trans b,j⟩

namespace Critical
variable (h : Critical t)
include h

lemma positive_run (l : 0 ≤ M) (z : Tops t M e D)
    (a : f.Legal (pair 1 t)) (p : f.prob (base n) ≠ 0) :
    Covered t M e (width f*D) f := by
  induction f with
  | bit i => norm_num [Formula.prob,Formula.eval,base] at p
  | lit b => exact ⟨∅,by simp,fun _ _ => .inl (Arc.constant h l (h.prob a (base _)))⟩
  | node op s f g ih jh =>
    obtain ⟨i,b,d⟩ := a
    cases op
    · obtain rfl : s = 1 := i
      rw [prob_and,mul_ne_zero_iff] at p
      obtain ⟨S,hS,c⟩ := ih b p.1
      obtain ⟨U,hU,j⟩ := jh d p.2
      refine ⟨S ∪ U,?_,?_⟩
      · rw [width,add_mul]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hS hU)
      intro k m
      rw [prob_and,prob_and]
      have v := not_or.mp (mt Finset.mem_union.mpr m)
      exact CompactPair.product h l (h.prob b _) (h.prob b _) (h.prob d _) (h.prob d _)
        (c _ v.1) (j _ v.2)
    · obtain rfl : s = t := i
      rw [width,one_mul]
      exact z b d

lemma finite_run (l : 0 ≤ M) (z : Tops t M e D) (k : (7/8:ℝ)^K ≤ e) :
    Ceiling t M e (K*D+1) := by
  intro n f a
  rcases le_total K (width f) with i|i
  · have b (x : Bits n) : f.prob x ≤ e :=
      (h.width_bound a x).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) i).trans k)
    exact ⟨∅,by simp,fun j _ => .inr ⟨b _,b _⟩⟩
  by_cases p : f.prob (base n) = 0
  · obtain ⟨S,j,v⟩ := h.zero_exception a p
    refine ⟨S,by omega,?_⟩
    intro k b
    rw [p,v k b]
    exact .inl (Arc.constant h l ⟨le_rfl,zero_le_one⟩)
  exact (h.positive_run l z a p).grow ((Nat.mul_le_mul_right D i).trans (by omega))

lemma initial (e : ℝ) : Tops t 20 e 0 := by
  intro n f g a b
  refine ⟨∅,by simp,?_⟩
  intro i _
  rw [prob_xor,prob_xor]
  have x := h.internal a b (base n)
  have y := h.internal a b (spike i)
  refine .inl (Arc.short h (by norm_num) x y ?_)
  rw [abs_le]
  constructor <;> linarith [x.1,x.2,y.1,y.2]

lemma advance (c : Choice δ e m) (l : δ ≤ M) (r : M ≤ 20)
    (d : Ceiling t M e D) : Tops t (aim δ m M) e (D+D) := by
  intro n f g a b
  obtain ⟨S,hS,j⟩ := d a
  obtain ⟨U,hU,v⟩ := d b
  refine ⟨S ∪ U,(Finset.card_union_le _ _).trans (Nat.add_le_add hS hU),?_⟩
  intro k p
  rw [prob_xor,prob_xor]
  have q := not_or.mp (mt Finset.mem_union.mpr p)
  exact .inl (gate_arc h c l r (h.prob a _) (h.prob a _) (h.prob b _) (h.prob b _)
    (j _ q.1) (v _ q.2))

end Critical
end ParityNoise.Five

end

/-! Iteration down to any tolerance. The number of exceptions can
depend on the tolerance and never on the formula or the input count. -/
noncomputable section
namespace ParityNoise.Five
variable {δ e m t : ℝ}

def budget (δ m : ℝ) : ℕ → ℝ
  | 0 => 20
  | j+1 => aim δ m (budget δ m j)

namespace Choice
variable (c : Choice δ e m)
include c

lemma ratio : 0 ≤ 1-m/4 ∧ 1-m/4 < 1 := ⟨by linarith [c.m1],by linarith [c.m0]⟩

lemma budget_range (j : ℕ) : δ ≤ budget δ m j ∧ budget δ m j ≤ 20 ∧
    budget δ m j ≤ δ + 20*(1-m/4)^j := by
  induction j with
  | zero =>
    rw [budget,pow_zero]
    exact ⟨by linarith [c.hi],le_rfl,by linarith [c.pos]⟩
  | succ j a =>
    rw [budget,aim]
    refine ⟨le_max_left _ _,max_le (by linarith [c.hi]) ?_,max_le ?_ ?_⟩
    · exact (mul_le_of_le_one_left (c.pos.le.trans a.1) c.ratio.2.le).trans a.2.1
    · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (pow_nonneg c.ratio.1 _))
    · rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left a.2.2 c.ratio.1,mul_pos c.m0 c.pos]

lemma finite (h : Critical t) (j : ℕ) : ∃ D, Ceiling t (budget δ m j) e D := by
  obtain ⟨K,p⟩ := exists_pow_lt_of_lt_one c.e0 (show (7:ℝ)/8 < 1 by norm_num)
  induction j with
  | zero =>
    rw [budget]
    exact ⟨_,h.finite_run (by norm_num) (h.initial e) p.le⟩
  | succ j a =>
    obtain ⟨D,d⟩ := a
    obtain ⟨l,r,_⟩ := c.budget_range j
    exact ⟨_,h.finite_run (c.pos.le.trans (c.budget_range (j+1)).1) (h.advance c l r d) p.le⟩

end Choice

namespace Critical
variable (h : Critical t)
include h

theorem finite_exceptions (p : 0 < δ) (q : δ ≤ 1) :
    ∃ D : ℕ, ∀ n, ∀ f : Formula n, f.Legal (pair 1 t) →
      ∃ S : Finset (Fin n), S.card ≤ D ∧
        ∀ i ∉ S, |f.prob (spike i)-f.prob (base n)| ≤ 2*δ := by
  obtain ⟨e,m,c⟩ := select_constants p q
  obtain ⟨j,s⟩ := exists_pow_lt_of_lt_one (show 0 < δ/20 by positivity) c.ratio.2
  obtain ⟨D,d⟩ := c.finite h j
  refine ⟨D,?_⟩
  intro n f hf
  obtain ⟨S,a,b⟩ := d hf
  refine ⟨S,a,?_⟩
  intro i g
  obtain ⟨l,_,u⟩ := c.budget_range j
  rcases b i g with z|z
  · exact (Arc.distance h (p.le.trans l) z).trans (by linarith only [s,u])
  · rw [abs_le]
    constructor <;> linarith only [p,c.below,z.1,z.2,(h.prob hf (base n)).1,
      (h.prob hf (spike i)).1]

end Critical
end ParityNoise.Five

end

/-! The average variation on singleton edges out of zero goes to zero
uniformly over all input-independent mixtures, even at equality. -/
noncomputable section
namespace ParityNoise.Five
variable {n D : ℕ} {t δ : ℝ} {v w : Signal n}

def singletonSum (v : Signal n) := ∑ i : Fin n, |v (spike i)-v (base n)|

lemma pay {S : Finset (Fin n)} (a : S.card ≤ D) (p : 0 ≤ δ)
    (q : ∀ x, Inside (v x)) (e : ∀ i ∉ S, |v (spike i)-v (base n)| ≤ 2*δ) :
    singletonSum v ≤ D+n*(2*δ) := by
  have j (i : Fin n) :
      |v (spike i)-v (base n)| ≤ (if i ∈ S then (1:ℝ) else 0)+2*δ := by
    split
    · rw [abs_le]
      obtain ⟨l,u⟩ := q (spike i)
      obtain ⟨m,g⟩ := q (base n)
      constructor <;> linarith
    · rw [zero_add]
      exact e i (by assumption)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => j i)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact add_le_add (Nat.cast_le.mpr a) le_rfl

lemma sum_convex {p B : ℝ} (l : 0 ≤ p) (u : p ≤ 1)
    (a : singletonSum v ≤ B) (b : singletonSum w ≤ B) :
    singletonSum (mix p v w) ≤ B := by
  have i := sub_nonneg.mpr u
  have j (k : Fin n) : |mix p v w (spike k)-mix p v w (base n)| ≤
      p*|v (spike k)-v (base n)|+(1-p)*|w (spike k)-w (base n)| := by
    have f := abs_add_le (p*(v (spike k)-v (base n))) ((1-p)*(w (spike k)-w (base n)))
    rw [abs_mul,abs_mul (1-p),abs_of_nonneg l,abs_of_nonneg i] at f
    unfold mix
    convert f using 2
    ring
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => j k)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  unfold singletonSum at *
  linarith only [mul_le_mul_of_nonneg_left a l,mul_le_mul_of_nonneg_left b i]

theorem Critical.singleton_bound (h : Critical t) (p : 0 < δ) (q : δ ≤ 1) :
    ∃ D : ℕ, ∀ n (v : Signal n), Mixed (upTo t) n v →
      singletonSum (fun x => scale (v x)) ≤ D+n*(2*δ) := by
  obtain ⟨k,g⟩ := h.finite_exceptions p q
  have a {m : ℕ} {u : Signal m} (j : Law t m u) : singletonSum u ≤ k+m*(2*δ) := by
    induction j with
    | point e =>
      obtain ⟨f,hf,rfl⟩ := e
      obtain ⟨S,b,c⟩ := g m f hf
      exact pay b p.le (h.prob hf) c
    | join i l _ _ c d => exact sum_convex i l c d
  exact ⟨k,fun _ _ j => a (simulate_mixed h.pos j)⟩

lemma singleton_lower (h : Margin δ (fullParity n) v) :
    n*δ ≤ singletonSum (fun x => scale (v x)) := by
  have e (i : Fin n) : δ ≤ |scale (v (spike i))-scale (v (base n))| := by
    obtain ⟨p,q,_⟩ := ParityNoise.Witness.sensitivity i
    have a := h (base _)
    have b := h (spike i)
    rw [show fullParity n (base n) = false from p,spin_false] at a
    rw [show fullParity n (spike i) = true from q,spin_true] at b
    apply le_trans _ (le_abs_self _)
    unfold scale
    linarith only [a,b]
  simpa only [singletonSum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => e i))

theorem Critical.large_parity (h : Critical t) (p : 0 < δ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ v : Signal n,
      Mixed (upTo t) n v → ¬ Margin δ (fullParity n) v := by
  let u := min (δ/4) 1
  have a : 0 < u := lt_min (by positivity) zero_lt_one
  obtain ⟨k,b⟩ := h.singleton_bound a (min_le_right _ _)
  obtain ⟨N,j⟩ := exists_nat_gt ((k:ℝ)/(δ/2))
  rw [div_lt_iff₀ (half_pos p)] at j
  refine ⟨N,?_⟩
  intro m g w hw hm
  have i := b m w hw
  have z := singleton_lower hm
  have y := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr g) (half_pos p).le
  have c : u ≤ δ/4 := min_le_left _ _
  linarith only [i,z,y,j,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg m)]

theorem Critical.obstruction (h : Critical t) : ¬ Reliable (Mixed (upTo t)) := by
  rintro ⟨δ,p,g⟩
  obtain ⟨N,a⟩ := h.large_parity p
  obtain ⟨v,i,b⟩ := g (N+1) (Nat.succ_pos _) (fullParity _)
  exact a (N+1) (Nat.le_succ _) v i b

end ParityNoise.Five

end

/-! Sharp XOR noise ceiling over the entire AND coordinate.
The limit is unchanged if the AND gate must have strictly positive
error and unchanged when public randomization is disallowed. -/
noncomputable section
namespace ParityNoise.Five
variable {s t r : ℝ}

lemma Robust.pure (h : Robust t) :
    Reliable (Trees (pair 1 t)) ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Reliable (Trees (pair r t)) := by
  obtain ⟨η,δ,p,q,i,z⟩ := h
  exact ⟨⟨δ,i,z 1 (by linarith) le_rfl⟩,1-η/2,by linarith,by linarith,
    δ,i,z _ (by linarith) (by linarith)⟩

lemma Critical.necessary (a : Critical s) (i : Inside t) (j : Inside r)
    (h : Reliable (Mixed (pair r t))) : s < t := by
  by_contra! l
  apply a.obstruction
  obtain ⟨δ,p,g⟩ := h
  refine ⟨δ,p,?_⟩
  intro n m f
  obtain ⟨v,b,e⟩ := g n m f
  exact ⟨v,mixed_widen (into_ceiling j.1 j.2 i.1 l) b,e⟩

theorem sharp_fifth (a : Critical s) (i : Inside t) :
    (Reliable (Trees (pair 1 t)) ↔ s < t) ∧
    (Reliable (Mixed (pair 1 t)) ↔ s < t) ∧
    ((∃ r : ℝ, 0 < r ∧ r < 1 ∧ Reliable (Trees (pair r t))) ↔ s < t) ∧
    ((∃ r : ℝ, 0 < r ∧ r < 1 ∧ Reliable (Mixed (pair r t))) ↔ s < t) ∧
    (Robust t ↔ s < t) := by
  have g : s < t → Robust t := fun p => robust_converse a p i.2
  have z := a.necessary i (r:=1) ⟨zero_le_one,le_rfl⟩
  refine ⟨⟨fun e => z (tree_to_mixture e),fun p => (g p).pure.1⟩,
    ⟨z,fun p => tree_to_mixture (g p).pure.1⟩,⟨?_,fun p => (g p).pure.2⟩,
    ⟨?_,?_⟩,⟨fun e => z (tree_to_mixture e.pure.1),g⟩⟩
  · rintro ⟨r,l,u,h⟩
    exact a.necessary i ⟨l.le,u.le⟩ (tree_to_mixture h)
  · rintro ⟨r,l,u,h⟩
    exact a.necessary i ⟨l.le,u.le⟩ h
  · intro p
    obtain ⟨r,l,u,h⟩ := (g p).pure.2
    exact ⟨r,l,u,tree_to_mixture h⟩

end ParityNoise.Five

end
