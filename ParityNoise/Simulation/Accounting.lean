import ParityNoise.Banks.RoundArity
import ParityNoise.Programs.Syntax
import ParityNoise.Model.Profile

/-! A constructive language for a level of fresh independent subcomputations,
followed by one tree on their sampled bits. The embedding into Rounds is
proved by disjoint concatenation, not taken as a closure hypothesis. -/
noncomputable section
namespace ParityNoise
variable {m n k : ℕ} {G : Basis}

def Formula.pull (w : Fin n → Fin m) : Formula n → Formula m
  | .bit i => .bit (w i)
  | .lit b => .lit b
  | .node op a p q => .node op a (p.pull w) (q.pull w)

lemma Formula.Legal.pull (w : Fin n → Fin m) {p : Formula n} (h : p.Legal G) :
    (p.pull w).Legal G := by
  induction p with
  | bit | lit => trivial
  | node op a p q ih jh => exact ⟨h.1,ih h.2.1,jh h.2.2⟩

lemma Formula.eval_pull (w : Fin n → Fin m) (p : Formula n) (x : Bits m) :
    (p.pull w).eval x = p.eval (fun i => x (w i)) := by
  induction p with
  | bit | lit => rfl
  | node op a p q ih jh => simp only [pull,eval,ih,jh]

def Layers (G : Basis) : ℕ → (n : ℕ) → Signal n → Prop
  | 0 => Trees G
  | k+1 => fun n v => ∃ (m : ℕ) (P : Fin m → Signal n) (f : Formula m),
      (∀ i, Layers G k n (P i)) ∧ f.Legal G ∧ v = integrate P f.eval

lemma Layers.step {P : Fin m → Signal n} {f : Formula m}
    (hp : ∀ i, Layers G k n (P i)) (hf : f.Legal G) :
    Layers G (k+1) n (integrate P f.eval) := ⟨m,P,f,hp,hf,rfl⟩

lemma cube_unit {v : Signal m} {a : Means m} (p : ∀ i, |a i| ≤ 1)
    (q : ∀ x, |v x| ≤ 1) : |cube m a v| ≤ 1 := by
  have h := cube_diff (f:=v) (g:=fun _ => 0) (d:=1) p (fun x => by simpa using q x)
  rwa [cube_const,sub_zero] at h

lemma Layers.bounded (bg : ∀ op a, G op a → |a| ≤ 1) {v : Signal n} (h : Layers G k n v)
    (x : Bits n) : |v x| ≤ 1 := by
  induction k generalizing v with
  | zero =>
    obtain ⟨p,hp,rfl⟩ := h
    exact Formula.eval_bound bg hp x
  | succ k ih =>
    obtain ⟨m,P,f,hp,hf,rfl⟩ := h
    exact cube_unit (a:=fun i => P i x) (fun i => ih (hp i)) (Formula.eval_bound bg hf)

end ParityNoise

end

/-! Basic accounting for a public distribution over actual programs.
All members must obey the limit. Relabeling is free, gate copies are not. -/
noncomputable section
namespace ParityNoise
variable {m n k l : ℕ} {G : Basis} {v w : Signal n}

lemma Formula.size_pos {f : Formula n} (g : f.gated) : 0 < f.size := by
  cases f with
  | bit | lit => contradiction
  | node => exact Nat.succ_pos _

lemma Formula.pull_size (f : Formula n) (ρ : Fin n → Fin m) :
    (f.pull ρ).size = f.size := by
  induction f with
  | bit | lit => rfl
  | node op a p q ih jh => simp only [pull,size,ih,jh]

lemma Formula.pull_gated {f : Formula n} (g : f.gated) (ρ : Fin n → Fin m) :
    (f.pull ρ).gated := by cases f <;> trivial

namespace Program
def pull : {n m : ℕ} → Program n → (Fin n → Fin m) → Program m
  | _, _, .output p, ρ => .output (p.pull ρ)
  | _, _, .store p q, ρ => .store (p.pull ρ) (q.pull (Net.liftIndex ρ))

lemma pull_eval (p : Program n) (ρ : Fin n → Fin m) (x : Bits m) :
    (p.pull ρ).eval x = p.eval (x ∘ ρ) := by
  induction p generalizing m with
  | output f => exact Formula.eval_pull ρ f x
  | store f q ih =>
    simp only [pull,eval,Formula.eval_pull,ih,Net.liftIndex_push]
    rfl

lemma pull_size (p : Program n) (ρ : Fin n → Fin m) : (p.pull ρ).size = p.size := by
  induction p generalizing m with
  | output p => exact Formula.pull_size p ρ
  | store f q ih => rw [pull,size,Formula.pull_size,ih]; rfl

lemma pull_legal {p : Program n} (h : p.Legal G) (ρ : Fin n → Fin m) :
    (p.pull ρ).Legal G := by
  induction p generalizing m with
  | output p => exact Formula.Legal.pull ρ h
  | store f q ih =>
    exact ⟨Formula.pull_gated h.1 ρ,Formula.Legal.pull ρ h.2.1,ih h.2.2 _⟩

lemma size_bounds {p : Program n} (h : p.Legal G) : p.shared ≤ p.size := by
  induction p with
  | output => exact Nat.zero_le _
  | store f q ih =>
    have a := Formula.size_pos h.1
    have b := ih h.2.2
    rw [shared,size]
    split <;> omega

lemma bounded (a : ∀ op r, G op r → |r| ≤ 1) {p : Program n}
    (h : p.Legal G) (x : Bits n) : |p.eval x| ≤ 1 := by
  induction p with
  | output f => exact Formula.eval_bound a h x
  | store f q ih =>
    have r := Formula.eval_bound a h.2.1 x
    have e := avg_diff (x:=f.eval x) (v:=0) (b:=0) r
      (show |q.eval (Net.push false x)-0| ≤ 1 by simpa using ih h.2.2 (Net.push false x))
      (show |q.eval (Net.push true x)-0| ≤ 1 by simpa using ih h.2.2 (Net.push true x))
    simpa [eval,expect,avg] using e

end Program

lemma Full.grow (h : Full G k n v) (e : k ≤ l) : Full G l n v :=
  Hull.mono (fun _ ⟨p,hp,b,g⟩ => ⟨p,hp,b.trans e,g⟩) h

lemma Full.shared (h : Full G k n v) : Shared G k n v :=
  Hull.mono (fun _ ⟨p,hp,b,g⟩ => ⟨p,hp,(Program.size_bounds hp).trans b,g⟩) h

lemma Full.pull (h : Full G k n v) (ρ : Fin n → Fin m) :
    Full G k m (fun x => v (x ∘ ρ)) := by
  refine Hull.map (fun f x => f (x ∘ ρ)) (fun _ _ _ => rfl) ?_ h
  rintro _ ⟨p,hp,b,rfl⟩
  exact Hull.point ⟨p.pull ρ,Program.pull_legal hp ρ,(p.pull_size ρ).le.trans b,
    funext (p.pull_eval ρ)⟩

lemma Full.bound (a : ∀ op r, G op r → |r| ≤ 1) (h : Full G k n v) (x : Bits n) :
    |v x| ≤ 1 := by
  unfold Full at h
  induction h with
  | point e =>
    obtain ⟨p,hp,_,rfl⟩ := e
    exact Program.bounded a hp x
  | @join p v w e g _ _ ih jh =>
    rw [mix]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg e,abs_of_nonneg (sub_nonneg.mpr g)]
    linarith only [mul_le_mul_of_nonneg_left ih e,
      mul_le_mul_of_nonneg_left jh (sub_nonneg.mpr g)]

end ParityNoise

end

/-! Concatenate two finite banks with disjoint indices. Conditioning on
the two blocks in that order really gives the product law. -/
noncomputable section
namespace ParityNoise
variable {m n k : ℕ} {X : Type}

def prepend (x : X) (a : Fin n → X) : Fin (n+1) → X := Fin.cons x a

@[simp] lemma pre_zero (x : X) (a : Fin n → X) : prepend x a 0 = x := by simp [prepend]
@[simp] lemma pre_succ (x : X) (a : Fin n → X) (i : Fin n) :
    prepend x a i.succ = a i := by simp [prepend]

def stack : {n : ℕ} → (Fin n → X) → (Fin m → X) → (Fin (m+n) → X)
  | 0, _, b => b
  | n+1, a, b => prepend (a 0) (stack (fun i : Fin n => a i.succ) b)

def lead (m : ℕ) : (n : ℕ) → Fin n → Fin (m+n)
  | 0 => Fin.elim0
  | n+1 => prepend 0 (fun i => (lead m n i).succ)

def after (m : ℕ) : (n : ℕ) → Fin m → Fin (m+n)
  | 0 => id
  | n+1 => fun i => (after m n i).succ

lemma stack_ok (a : Fin n → X) (b : Fin m → X) (P : X → Prop)
    (ha : ∀ i, P (a i)) (hb : ∀ i, P (b i)) : ∀ i, P (stack a b i) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero => simpa only [stack,pre_zero] using ha 0
    | succ i =>
      rw [stack,pre_succ]
      exact ih (fun j => a j.succ) (fun j => ha j.succ) i

lemma stack_apply (a : Fin n → Signal k) (b : Fin m → Signal k) (x : Bits k) :
    (fun i => stack a b i x) = stack (fun i => a i x) (fun i => b i x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero => simp [stack]
    | succ i =>
      simp only [stack,pre_succ]
      exact congrFun (ih (fun j => a j.succ)) i

@[simp] lemma stack_lead (a : Fin n → X) (b : Fin m → X) :
    (fun i => stack a b (lead m n i)) = a := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero => simp [stack,lead]
    | succ i =>
      simp only [stack,lead,pre_succ]
      exact congrFun (ih (fun j => a j.succ)) i

@[simp] lemma stack_after (a : Fin n → X) (b : Fin m → X) :
    (fun i => stack a b (after m n i)) = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [stack,after,pre_succ]
    exact congrFun (ih (fun j => a j.succ)) i

lemma cube_stack (a : Means n) (b : Means m) (V : Signal (m+n)) :
    cube (m+n) (stack a b) V =
      cube n a (fun x => cube m b (fun y => V (stack x y))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : tailMean (m:=m+n) (stack (n:=n+1) a b) = stack (tailMean a) b := by
      funext j
      simp [tailMean,stack]
      rfl
    have t (c : Bool) (x : Bits n) (y : Bits m) :
        stack (Net.push c x) y = Net.push c (stack x y) := by
      simp only [stack,Net.push_zero,Net.push_succ]
      rfl
    change cube (m+n+1) (stack (n:=n+1) (m:=m) a b) V = _
    rw [cube,e,cube,ih,ih]
    rw [stack,pre_zero]
    unfold slice
    simp only [t]

lemma cube_avg (a : Means n) (x : ℝ) (f g : Signal n) :
    cube n a (fun y => avg x (f y) (g y)) = avg x (cube n a f) (cube n a g) := by
  have e (b c : ℝ) : avg x b c = (1+x)/2*b + (1-(1+x)/2)*c := by unfold avg; ring
  simp only [e]
  exact cube_mix a _ f g

lemma cube_avg_base (a : Means n) (f : Signal n) (x y : ℝ) :
    cube n a (fun z => avg (f z) x y) = avg (cube n a f) x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have s (b : Bool) : slice (fun z => avg (f z) x y) b =
        fun z => avg (slice f b z) x y := rfl
    simp only [cube,s,ih]
    unfold avg
    ring

end ParityNoise

end

/-! A fresh source of cost k can bind one sample for any subsequent
program. The wiring may depend on the program, never on its input or
on the random value drawn. -/
noncomputable section
namespace ParityNoise
variable {n m k l : ℕ} {G : Basis} {v w : Signal n}

def feed (v : Signal n) (g : Signal (n+1)) : Signal n :=
  fun x => expect (v x) (fun b => g (Net.push b x))

def Fresh (G : Basis) (k : ℕ) (v : Signal n) : Prop :=
  ∀ (m : ℕ) (ρ : Fin n → Fin m) (l : ℕ) (g : Signal (m+1)),
    Full G l (m+1) g → Full G (k+l) m (feed (fun x => v (x ∘ ρ)) g)

lemma Full.store {g : Signal (n+1)} {f : Formula n} (h : Full G l (n+1) g)
    (a : f.gated) (j : f.Legal G) : Full G (f.size+l) n (feed f.eval g) := by
  have e (p : ℝ) (v w : Signal (n+1)) :
      feed f.eval (mix p v w) = mix p (feed f.eval v) (feed f.eval w) := by
    funext x
    simp only [feed,mix,expect,avg]
    ring
  refine Hull.map (feed f.eval) e ?_ h
  rintro _ ⟨q,hq,b,rfl⟩
  exact Hull.point ⟨.store f q,⟨a,j,hq⟩,Nat.add_le_add_left b _,rfl⟩

lemma Fresh.from_gate {f : Formula n} (a : f.gated) (j : f.Legal G) :
    Fresh G f.size f.eval := by
  intro m ρ l g h
  have e : (f.pull ρ).eval = fun x => f.eval (x ∘ ρ) := funext (Formula.eval_pull ρ f)
  have z := h.store (Formula.pull_gated a ρ) (Formula.Legal.pull ρ j)
  rwa [e,f.pull_size] at z

lemma Fresh.grow (h : Fresh G k v) (a : k ≤ l) : Fresh G l v :=
  fun m ρ j g e => (h m ρ j g e).grow (Nat.add_le_add_right a j)

lemma Fresh.pull (h : Fresh G k v) (ρ : Fin n → Fin m) :
    Fresh G k (fun x => v (x ∘ ρ)) := fun _ r l g e => h _ (r ∘ ρ) l g e

lemma Fresh.mix {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1)
    (h : Fresh G k v) (j : Fresh G k w) : Fresh G k (ParityNoise.mix p v w) := by
  intro m ρ l g f
  have q := Hull.join a b (h m ρ l g f) (j m ρ l g f)
  convert q using 1
  funext x
  simp only [feed,ParityNoise.mix,expect,avg]
  ring

lemma Fresh.single (h : Fresh G k v) : Full G k n v := by
  have b : Full G 0 (n+1) (fun x => spin (x 0)) :=
    Hull.point ⟨.output (.bit 0),trivial,le_rfl,rfl⟩
  have e := h n id 0 _ b
  have u : feed (fun x => v (x ∘ id)) (fun x => spin (x 0)) = v := by
    funext x
    simp only [feed,expect,avg,Net.push_zero,spin_true,spin_false,Function.comp_id]
    ring
  rwa [u,Nat.add_zero] at e

def batch (m : ℕ) (v : Signal n) (g : Signal (n+m)) : Signal n :=
  fun x => cube m (fun _ => v x) (fun y => g (stack y x))

lemma Fresh.draws (h : Fresh G k v) (m : ℕ) {g : Signal (n+m)}
    (a : Full G l (n+m) g) : Full G (k*m+l) n (batch m v g) := by
  induction m generalizing l with
  | zero =>
    simpa only [Nat.mul_zero,Nat.zero_add] using a
  | succ m ih =>
    let f := feed (fun x => v (x ∘ after n m)) g
    have e : Full G (k+l) (n+m) f := h _ _ _ _ a
    have eq : batch (m+1) v g = batch m v f := by
      funext x
      have j (y : Bits m) : f (stack y x) = avg (v x)
          (g (Net.push false (stack y x))) (g (Net.push true (stack y x))) := by
        have z : stack y x ∘ after n m = x := stack_after y x
        unfold f feed expect
        dsimp only
        rw [z]
      have t (b : Bool) (y : Bits m) :
          stack (Net.push b y) x = Net.push b (stack y x) := by
        simp only [stack,Net.push_zero,Net.push_succ]
        rfl
      unfold batch
      rw [cube]
      unfold slice
      simp only [t,j,cube_avg]
      rfl
    rw [eq,show k*(m+1)+l=k*m+(k+l) by ring]
    exact ih e

end ParityNoise

end
