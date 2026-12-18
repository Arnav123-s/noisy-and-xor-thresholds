import ParityNoise.Simulation.Accounting
import ParityNoise.Simulation.Concentration
import ParityNoise.Programs.Syntax
import ParityNoise.Banks.Forests
import Mathlib.Data.Fintype.Pi

/-! Product averages factor whenever no stochastic coordinate is read
by both factors. Common deterministic coordinates are harmless. -/
noncomputable section
namespace ParityNoise
variable {m : ℕ}

def Ignores (f : Signal m) (i : Fin m) : Prop :=
  ∀ x y : Bits m, (∀ j, j ≠ i → x j = y j) → f x = f y

lemma Formula.ignores {f : Formula m} {i : Fin m} (h : f.reads i = 0) : Ignores f.eval i := by
  intro x y a
  induction f with
  | bit j =>
    have w : j ≠ i := by intro e; simp [reads,e] at h
    simp only [eval,a j w]
  | lit => rfl
  | node op p f g ih jh =>
    rw [reads,Nat.add_eq_zero] at h
    simp only [eval,ih h.1,jh h.2]

lemma raise_equal {x y : Bits m} {i : Fin m} (b : Bool)
    (h : ∀ j, j ≠ i → x j = y j) :
    ∀ j, j ≠ i.succ → Net.push b x j = Net.push b y j := by
  intro j hne
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    rw [Net.push_succ,Net.push_succ]
    exact h j (fun e => hne (congrArg Fin.succ e))

lemma Program.ignores {f : Program m} {i : Fin m} (h : f.uses i = 0) : Ignores f.eval i := by
  induction f with
  | output g => exact Formula.ignores h
  | store f q ih =>
    rw [uses,Nat.add_eq_zero] at h
    intro x y e
    have a : f.eval x = f.eval y := Formula.ignores h.1 x y e
    have b (j : Bool) : q.eval (Net.push j x) = q.eval (Net.push j y) :=
      ih h.2 _ _ (raise_equal j e)
    simp only [eval,a,b]

lemma Ignores.restricted {f : Signal (m+1)} {i : Fin m} (h : Ignores f i.succ) (b : Bool) :
    Ignores (ParityNoise.slice f b) i := fun _ _ e => h _ _ (raise_equal b e)

lemma Ignores.top {f : Signal (m+1)} (h : Ignores f 0) : slice f false = slice f true := by
  funext x
  apply h
  intro j hj
  cases j using Fin.cases with
  | zero => contradiction
  | succ j => simp

lemma separate_avg (u v r s p : ℝ) (h : |p| = 1 ∨ u = v ∨ r = s) :
    avg p (u*r) (v*s) = avg p u v * avg p r s := by
  unfold avg
  rcases h with t|t|t
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp t with e|e <;> rw [e] <;> ring
  · rw [t]; ring
  · rw [t]; ring

lemma cube_separate {f g : Signal m} {a : Means m}
    (w : ∀ i, |a i| = 1 ∨ Ignores f i ∨ Ignores g i) :
    cube m a (fun x => f x * g x) = cube m a f * cube m a g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have t (b : Bool) : ∀ i, |tailMean a i| = 1 ∨ Ignores (slice f b) i ∨ Ignores (slice g b) i := by
      intro i
      rcases w i.succ with e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl (e.restricted b))
      · exact Or.inr (Or.inr (e.restricted b))
    have s (b : Bool) : slice (fun x => f x*g x) b = fun y => slice f b y * slice g b y := rfl
    rw [cube,s,s,ih (t false),ih (t true),cube,cube]
    apply separate_avg
    rcases w 0 with e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl (congrArg (cube _ _) e.top))
    · exact Or.inr (Or.inr (congrArg (cube _ _) e.top))

end ParityNoise

end

/-! Delay every single-use gate. Each unresolved slot has the law of a
tree on the raw input. An unresolved stochastic slot may occur only once. -/
noncomputable section
namespace ParityNoise
variable {m n : ℕ} {G : Basis} {S : Fin m → Formula n} {a : Means m} {f g : Signal m}

lemma cube_gate (op : Kind) (j : ℝ)
    (w : ∀ i, |a i| = 1 ∨ Ignores f i ∨ Ignores g i) :
    cube m a (fun x => op.val j j (f x) (g x)) =
      op.val j j (cube m a f) (cube m a g) := by
  cases op with
  | meet =>
    have e (x y : ℝ) : both j x y = (j/2)*((1+x)+(y+(-1)*(x*y))) := by
      unfold both
      ring
    simp only [Kind.val,e,cube_scale,cube_add,cube_const,cube_separate w]
  | parity => simp only [Kind.val,cube_scale,cube_separate w]

lemma cube_fresh (a : Means m) (f g u : Signal m)
    (l : ∀ i, |a i| = 1 ∨ Ignores f i ∨ Ignores g i)
    (r : ∀ i, |a i| = 1 ∨ Ignores f i ∨ Ignores u i) :
    cube m a (fun y => avg (f y) (g y) (u y)) =
      avg (cube m a f) (cube m a g) (cube m a u) := by
  have e (x z w : ℝ) :
      avg x z w = (1/2)*((z+w)+(x*z+(-1)*(x*w))) := by unfold avg; ring
  simp only [e,cube_scale,cube_add,cube_separate l,cube_separate r]

namespace Formula

def inject (S : Fin m → Formula n) : Formula m → Formula n
  | .bit i => S i
  | .lit b => .lit b
  | .node op j f g => .node op j (f.inject S) (g.inject S)

lemma inject_legal (h : ∀ i, (S i).Legal G) {p : Formula m} (l : p.Legal G) :
    (p.inject S).Legal G := by
  induction p with
  | bit i => exact h i
  | lit => trivial
  | node op j f g ih jh => exact ⟨l.1,ih l.2.1,jh l.2.2⟩

lemma inject_gated (S : Fin m → Formula n) {p : Formula m} (l : p.gated) :
    (p.inject S).gated := by cases p <;> trivial

lemma conditional (a : Means m) (p : Formula m)
    (l : ∀ i, |a i| = 1 ∨ p.reads i ≤ 1)
    (x : Bits n) (e : ∀ i, (S i).eval x = a i) :
    cube m a p.eval = (p.inject S).eval x := by
  induction p with
  | bit i =>
    rw [eval,inject,cube_pin _ i spin,e,avg,spin_false,spin_true]
    ring
  | lit b => rw [eval,inject,cube_const]; rfl
  | node op j f g ih jh =>
    have ok (i : Fin m) : |a i| = 1 ∨ f.reads i + g.reads i ≤ 1 := l i
    have w (i : Fin m) : |a i| = 1 ∨ Ignores f.eval i ∨ Ignores g.eval i := by
      rcases ok i with t|t
      · exact .inl t
      by_cases z : f.reads i = 0
      · exact .inr (.inl (ignores z))
      exact .inr (.inr (ignores (by omega)))
    have u := ih (fun i => (ok i).imp_right (by omega))
    have v := jh (fun i => (ok i).imp_right (by omega))
    rw [eval,cube_gate op j w,u,v]
    rfl

end Formula
end ParityNoise

end

/-! Adaptive binary observations. The probability of the left branch
may be a function of the entire input, with a bound on total change at
each vertex separately. The two subtrees can be completely different. -/
noncomputable section
namespace ParityNoise
variable {n s : ℕ}

def neighbor (i : Fin n) (x : Bits n) : Bits n :=
  fun j => if j = i then !(x j) else x j

@[simp] lemma neighbor_self (i : Fin n) (x : Bits n) : neighbor i x i = !(x i) := by
  simp [neighbor]

@[simp] lemma neighbor_twice (i : Fin n) (x : Bits n) : neighbor i (neighbor i x) = x := by
  funext j
  by_cases h : j = i <;> simp [neighbor,h]

def variation (v : Signal n) (x : Bits n) : ℝ :=
  ∑ i, |v x-v (neighbor i x)|

def smoothAt (B : ℝ) (v : Signal n) := ∀ x, variation v x ≤ B

def atoms (η : ℝ) (p : Signal n) := ∀ x, η ≤ p x ∧ η ≤ 1-p x

def selectLaw (p v w : Signal n) : Signal n :=
  fun x => p x*v x + (1-p x)*w x

inductive Experiment (η B : ℝ) (n : ℕ) : ℕ → Signal n → Prop where
  | finish {v s} (bound : ∀ x, |v x| ≤ 1) (osc : smoothAt B v) : Experiment η B n s v
  | ask {p v w s} (positive : atoms η p) (osc : smoothAt B p)
      (left : Experiment η B n s v) (right : Experiment η B n s w) :
      Experiment η B n (s+1) (selectLaw p v w)

lemma Experiment.reverse {η B : ℝ} {v : Signal n} (h : Experiment η B n s v) :
    Experiment η B n s (fun x => -v x) := by
  induction h with
  | @finish v s e b =>
    refine .finish (fun x => by simpa using e x) ?_
    intro x
    have w (i : Fin n) : |-v x - -v (neighbor i x)| = |v x - v (neighbor i x)| := by
      rw [show -v x - -v (neighbor i x) = -(v x - v (neighbor i x)) by ring,abs_neg]
    simpa only [variation,w] using b x
  | ask p q _ _ ih jh =>
    convert Experiment.ask p q ih jh using 1
    funext x
    unfold selectLaw
    ring

lemma smooth_constant {B : ℝ} (b : 0 ≤ B) (a : ℝ) : smoothAt B (fun _ : Bits n => a) := by
  intro x
  simpa [variation] using b

lemma full_flip (i : Fin n) (x : Bits n) :
    spin (fullParity n (neighbor i x)) = -spin (fullParity n x) := by
  unfold fullParity
  rw [parity_spin,parity_spin,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => spin (x j)) (Finset.mem_univ i)]
  have e : ∏ j ∈ Finset.univ.erase i, spin (neighbor i x j) =
      ∏ j ∈ Finset.univ.erase i, spin (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [neighbor,(Finset.mem_erase.mp hj).1]
  rw [e,neighbor_self,spin_flip,neg_mul]

end ParityNoise

end

/-! The current frontier consists of independent delayed values. Every
one that still has multiple readers is deterministic once the earlier
shared outcomes and the input are fixed. -/
noncomputable section
namespace ParityNoise
variable {n m : ℕ} {S : Fin m → Formula n} {f : Formula m} {q : Program (m+1)}

def Frontier (S : Fin m → Formula n) (p : Program m) :=
  ∀ i, (∀ x, |(S i).eval x| = 1) ∨ p.uses i ≤ 1

lemma Frontier.push (a : Frontier S (.store f q)) {g : Formula n}
    (b : (∀ x, |g.eval x| = 1) ∨ q.uses 0 ≤ 1) :
    Frontier (prepend g S) q := by
  intro i
  cases i using Fin.cases with
  | zero => rw [pre_zero]; exact b
  | succ i =>
    rw [pre_succ]
    have j := a i
    rw [Program.uses] at j
    exact j.imp_right (by omega)

lemma on_frontier (h : Frontier S (.store f q)) (x : Bits n) :
    gather S (Program.store f q).eval x =
      avg ((f.inject S).eval x)
        (gather S (slice q.eval false) x) (gather S (slice q.eval true) x) := by
  let v : Means m := fun i => (S i).eval x
  have e (i : Fin m) : |v i| = 1 ∨ f.reads i + q.uses i.succ ≤ 1 := by
    rcases h i with l|l
    · exact .inl (l x)
    · exact .inr l
  have j (b : Bool) (i : Fin m) : |v i| = 1 ∨ Ignores f.eval i ∨ Ignores (slice q.eval b) i := by
    rcases e i with t|t
    · exact .inl t
    by_cases r : f.reads i = 0
    · exact .inr (.inl (Formula.ignores r))
    have z : q.uses i.succ = 0 := by omega
    exact .inr (.inr ((Program.ignores z).restricted b))
  have l := Formula.conditional (S:=S) v f
    (fun i => (e i).imp_right (by omega)) x (fun _ => rfl)
  change cube m v (fun y => avg (f.eval y) (slice q.eval false y) (slice q.eval true y)) = _
  rw [cube_fresh v _ _ _ (j false) (j true),l]
  rfl

lemma delay (h : Frontier S (.store f q)) :
    gather S (Program.store f q).eval = gather (prepend (f.inject S) S) q.eval := by
  funext x
  rw [on_frontier h]
  have l (g : Formula n) : tailMean (fun i => (prepend g S i).eval x) =
      fun i => (S i).eval x := by
    funext i
    simp [tailMean]
  unfold gather
  rw [cube,l,pre_zero]

lemma pin_branch (S : Fin m → Formula n) (v : Signal (m+1)) (b : Bool) :
    gather (prepend (.lit b) S) v = gather S (slice v b) := by
  funext x
  have l : tailMean (fun i => (prepend (.lit b) S i).eval x) =
      fun i => (S i).eval x := by
    funext i
    simp [tailMean]
  unfold gather
  rw [cube,l,pre_zero,Formula.eval]
  cases b <;> rw [avg] <;> simp

lemma branch_law (h : Frontier S (.store f q)) :
    gather S (Program.store f q).eval =
      selectLaw (fun x => (1+(f.inject S).eval x)/2)
        (gather (prepend (.lit false) S) q.eval)
        (gather (prepend (.lit true) S) q.eval) := by
  rw [pin_branch,pin_branch]
  funext x
  rw [on_frontier h,selectLaw,avg]
  ring

end ParityNoise

end
