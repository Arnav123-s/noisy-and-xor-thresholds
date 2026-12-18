import ParityNoise.Model.Basis

/-! A finite gate DAG written with local wire names. A binding samples its left
subcircuit once. The new leading variable in the body denotes that very sample
at every read. A body is one fixed circuit, never a choice between programs. -/
noncomputable section
namespace ParityNoise

inductive Net : ℕ → Type where
  | bit {n} (i : Fin n) : Net n
  | lit {n} (b : Bool) : Net n
  | node {n} (op : Kind) (left right : Net n) : Net n
  | wire {n} (source : Net n) (body : Net (n+1)) : Net n

namespace Net
variable {n m : ℕ}

def push (b : Bool) (x : Bits n) : Bits (n+1) := Fin.cons b x

@[simp] lemma push_zero (b : Bool) (x : Bits n) : push b x 0 = b := by simp [push]
@[simp] lemma push_succ (b : Bool) (x : Bits n) (i : Fin n) :
    push b x i.succ = x i := by simp [push]

def eval (r t : ℝ) : {n : ℕ} → Net n → Signal n
  | _, .bit i => fun x => spin (x i)
  | _, .lit b => fun _ => spin b
  | _, .node op f g => fun x => op.val r t (f.eval r t x) (g.eval r t x)
  | _, .wire f g => fun x => expect (f.eval r t x) (fun b => g.eval r t (push b x))

def sample (r t : ℝ) : {n : ℕ} → Net n → Bits n → (Bool → ℝ) → ℝ
  | _, .bit i, x, h => h (x i)
  | _, .lit b, _, h => h b
  | _, .node op f g, x, h =>
    f.sample r t x (fun b => g.sample r t x (fun c =>
      expect (op.coeff r t * spin (op.act b c)) h))
  | _, .wire f g, x, h => f.sample r t x (fun b => g.sample r t (push b x) h)

lemma sample_eq (r t : ℝ) (f : Net n) (x : Bits n) (h : Bool → ℝ) :
    f.sample r t x h = expect (f.eval r t x) h := by
  induction f generalizing h with
  | bit | lit => simp only [eval, sample, expect_point]
  | node op f g ih jh =>
    simp only [sample, eval, ih, jh]
    cases op <;> norm_num [expect, avg, Kind.act, Kind.val, Kind.coeff, both, spin] <;> ring
  | wire f g ih jh =>
    simp only [sample, eval, ih, jh, expect, avg]
    ring

lemma sample_correct (r t : ℝ) (f : Net n) (x : Bits n) (b : Bool) :
    f.sample r t x (fun y => if y = b then 1 else 0) = ticket (f.eval r t x) b := by
  rw [sample_eq]
  cases b <;> norm_num [expect, avg, ticket]; ring

def liftIndex (ρ : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

lemma liftIndex_push (ρ : Fin n → Fin m) (b : Bool) (x : Bits m) :
    push b x ∘ liftIndex ρ = push b (x ∘ ρ) := by
  funext i
  cases i using Fin.cases <;> simp [liftIndex]

def rename : {n m : ℕ} → Net n → (Fin n → Fin m) → Net m
  | _, _, .bit i, ρ => .bit (ρ i)
  | _, _, .lit b, _ => .lit b
  | _, _, .node op f g, ρ => .node op (f.rename ρ) (g.rename ρ)
  | _, _, .wire f g, ρ => .wire (f.rename ρ) (g.rename (liftIndex ρ))

lemma eval_rename (f : Net n) (ρ : Fin n → Fin m) (x : Bits m) (r t : ℝ) :
    (f.rename ρ).eval r t x = f.eval r t (x ∘ ρ) := by
  induction f generalizing m with
  | bit | lit => rfl
  | node op f g ih jh => simp only [rename, eval, ih, jh]
  | wire f g ih jh => simp only [rename, eval, ih, jh, liftIndex_push]

def up (f : Net n) : Net (n+1) := f.rename Fin.succ

@[simp] lemma eval_up (f : Net n) (b : Bool) (x : Bits n) (r t : ℝ) :
    f.up.eval r t (push b x) = f.eval r t x := by
  rw [up, eval_rename]
  have h : push b x ∘ Fin.succ = x := by funext i; simp
  rw [h]

def vote (f : Net n) : Net n :=
  .wire f (.node .parity (.bit 0)
    (.node .meet (.node .parity (.bit 0) f.up) (.node .parity (.bit 0) f.up)))

def select (i : Fin n) (z y : Net n) : Net n :=
  .wire z (.node .parity (.bit 0)
    (.node .meet (.bit i.succ) (.node .parity y.up (.bit 0))))

end Net

def DAG (r t : ℝ) (n : ℕ) (v : Signal n) := ∃ f : Net n, f.eval r t = v

end ParityNoise

end

/-! Executable algebraic witnesses for the distinction between a repeated
external bit, two freshly sampled subtrees and one reused noisy wire. -/
noncomputable section
namespace ParityNoise
namespace Witness

def coinTree : Formula 2 := .node .meet (3/4) (.lit false) (.lit true)
def coinNet : Net 2 := .node .meet (.lit false) (.lit true)
def fresh : Formula 2 := .node .parity 1 coinTree coinTree
def shared : Net 2 := .wire coinNet (.node .parity (.bit 0) (.bit 0))
def repeated : Formula 2 := .node .parity 1 (.bit 0) (.bit 0)

theorem different_readings (x : Bits 2) :
    fresh.Legal (pair (gain (1/8)) 1) ∧
    coinTree.sample x (fun b => if b then 1 else 0) = 1/8 ∧
    repeated.eval x = 1 ∧ fresh.eval x = 9/16 ∧
    shared.eval (gain (1/8)) 1 x = 1 := by
  have he : gain (1/8) = 3/4 := by norm_num [gain]
  rw [he, Formula.sample_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [fresh, coinTree, Formula.Legal, pair, Kind.coeff]
  · norm_num [coinTree, Formula.eval, Kind.val, both, expect, avg]
  · simp [repeated, Formula.eval, Kind.val]
  · norm_num [fresh, coinTree, Formula.eval, Kind.val, both]
  · norm_num [shared, coinNet, Net.eval, Kind.val, both, expect, avg]

/-- A shared ancestor of two independent noisy copies gives strict covariance.
Both descendants are XOR with zero, at flip probability 1/128. -/
def branch (b : Bool) := Kind.parity.val (3/4) (gain (1/128)) (spin b) (spin false)

theorem downstream_correlation (x : Bits 2) :
    let p := coinNet.eval (gain (1/8)) (gain (1/128)) x
    let c := expect p (fun b => branch b * branch b) - (expect p branch)^2
    c = 27783/65536 ∧ 0 < c := by
  norm_num [coinNet, Net.eval, branch, gain, Kind.val, both, expect, avg]

def freshVote : Formula 2 :=
  .node .parity 1 coinTree
    (.node .meet (3/4) (.node .parity 1 coinTree coinTree)
      (.node .parity 1 coinTree coinTree))

theorem majority_substitution (x : Bits 2) :
    freshVote.Legal (pair (3/4) 1) ∧ freshVote.eval x = 4167/8192 ∧
    coinNet.vote.eval (3/4) 1 x = 351/512 ∧
    freshVote.eval x < coinNet.vote.eval (3/4) 1 x := by
  have h : freshVote.eval x = 4167/8192 := by
    norm_num [freshVote, coinTree, Formula.eval, Kind.val, both]
  have g : coinNet.vote.eval (3/4) 1 x = 351/512 := by
    norm_num [Net.vote, Net.eval, Kind.val, both, expect, avg, coinNet, Net.up, Net.rename]
  refine ⟨?_, h, g, ?_⟩
  · simp [freshVote, coinTree, Formula.Legal, pair, Kind.coeff]
  · rw [h, g]
    norm_num

theorem mixture_real (r t : ℝ) :
    Mixed (pair r t) 2 (fun _ => (1/3 : ℝ)) := by
  let P := pair r t
  have h (b : Bool) : Mixed P 2 (fun _ => spin b) :=
    Hull.point ⟨Formula.lit b, trivial, rfl⟩
  have hm := Hull.join (p := (2:ℝ)/3) (by norm_num) (by norm_num) (h false) (h true)
  convert hm using 1
  funext x
  norm_num [mix]

/-- A nonpositive margin imposes no restriction on the target. -/
theorem zero_margin (r t : ℝ) (n : ℕ) (f : Bits n → Bool) :
    ∃ v, Mixed (pair r t) n v ∧ Margin 0 f v := by
  have h (b : Bool) : Mixed (pair r t) n (fun _ => spin b) :=
    Hull.point ⟨Formula.lit b, trivial, rfl⟩
  refine ⟨_, Hull.join (p := (1:ℝ)/2) (by norm_num) (by norm_num)
    (h false) (h true), ?_⟩
  intro x
  norm_num [mix]

/-- If the choice of tree could depend on the input, two constants suffice. -/
theorem adaptive_choice (r t : ℝ) (n : ℕ) (f : Bits n → Bool) :
    ∀ x, ∃ v, Trees (pair r t) n v ∧ spin (f x) * v x = 1 := by
  intro x
  exact ⟨_, ⟨.lit (f x), trivial, rfl⟩, spin_sq _⟩

theorem strict_parameters :
    beta < 1/8 ∧ (1:ℝ)/8 < 1/6 ∧
    gain (1/8) * gain (1/128) * (1 + 2*gain (1/128)) > 2 := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have p := Real.sqrt_nonneg (7:ℝ)
  unfold beta R gain
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · norm_num
  · norm_num

end Witness
end ParityNoise

end

/-! A necessity test for independence. All AND gates share the same Bernoulli
flip. Each individual gate still has the advertised input-independent flip
marginal, and its shared flip can be removed by a second gate and perfect XOR. -/
noncomputable section
namespace ParityNoise.Witness
open Formula
variable {n : ℕ}

def common (e : Bool) : Formula n → Bits n → Bool
  | .bit i, x => x i
  | .lit b, _ => b
  | .node .meet _ f g, x => ((common e f x && common e g x) ^^ e)
  | .node .parity _ f g, x => common e f x ^^ common e g x

def shield (r : ℝ) (f g : Formula n) : Formula n :=
  .node .parity 1 (.node .meet r f g) (.node .meet r (.lit false) (.lit false))

lemma shield_ok (e : Bool) (r : ℝ) (f g : Formula n) (x : Bits n) :
    common e (shield r f g) x = (common e f x && common e g x) := by
  simp only [shield, common]
  cases e <;> cases common false f x <;> cases common false g x <;>
    cases common true f x <;> cases common true g x <;> rfl

theorem common_universal (r : ℝ) (f : Bits n → Bool) :
    ∃ p : Formula n, p.Legal (pair r 1) ∧ ∀ b x, common b p x = f x := by
  apply all_bits (fun h => ∃ p : Formula n,
    p.Legal (pair r 1) ∧ ∀ b x, common b p x = h x) _ _ f
  · intro a
    exact ⟨.lit a, trivial, fun _ _ => rfl⟩
  · rintro i g h ⟨p,hp,ep⟩ ⟨q,hq,eq⟩
    let w := Formula.node .parity 1 p q
    refine ⟨.node .parity 1 p (shield r (.bit i) w), ?_, ?_⟩
    · exact ⟨rfl,hp,rfl,⟨rfl,trivial,rfl,hp,hq⟩,rfl,trivial,trivial⟩
    · intro b x
      rw [common, shield_ok]
      simp only [w, common, ep, eq, chooseBit]
      cases x i <;> cases g x <;> cases h x <;> rfl

theorem common_flip_marginal (e : ℝ) :
    ticket (gain e) true = e ∧ ticket (gain e) false = 1-e := by
  simp only [ticket, gain, spin_true, spin_false]
  constructor <;> ring

theorem common_output (e : ℝ) (f : Bits n → Bool) :
    ∃ p : Formula n, p.Legal (pair (gain e) 1) ∧
      ∀ x, expect (gain e) (fun b => spin (common b p x)) = spin (f x) := by
  obtain ⟨p,hp,ep⟩ := common_universal (gain e) f
  exact ⟨p,hp,fun x => by simp only [ep, expect_const]⟩

theorem exact_input_parity (r : ℝ) :
    ∃ p : Formula 2, p.Legal (pair r 1) ∧
      ∀ x, p.eval x = spin (x 0 ^^ x 1) := by
  refine ⟨.node .parity 1 (.bit 0) (.bit 1), ⟨rfl,trivial,trivial⟩, ?_⟩
  intro x
  simp [eval, Kind.val, spin_xor]

end ParityNoise.Witness

end

/-! Two complementary countermodels for gain restrictions.
The first uses a deterministic complementary gate. The second has no
information in the output of any proper gate, even after public mixing. -/
noncomputable section
namespace ParityNoise.Witness
variable {n : ℕ} {r t : ℝ} {g h : Bits n → Bool}

def ExactTree (r t : ℝ) (g : Bits n → Bool) :=
  ∃ f : Formula n, f.Legal (pair r t) ∧ ∀ x, f.eval x = spin (g x)

lemma ExactTree.combine (p : ExactTree r t g) (q : ExactTree r t h)
    (j : r = -1 ∨ (r = 1 ∧ t = -1)) :
    ExactTree r t (fun x => !(g x && h x)) := by
  obtain ⟨f,e,u⟩ := p
  obtain ⟨k,d,v⟩ := q
  rcases j with a | ⟨a,b⟩
  · subst r
    refine ⟨.node .meet (-1) f k,⟨rfl,e,d⟩,?_⟩
    intro x
    simp only [Formula.eval,u,v,Kind.val]
    cases g x <;> cases h x <;> norm_num [both,spin]
  · subst r t
    refine ⟨.node .parity (-1) (.node .meet 1 f k) (.lit false),
      ⟨rfl,⟨rfl,e,d⟩,trivial⟩,?_⟩
    intro x
    simp only [Formula.eval,u,v,Kind.val]
    cases g x <;> cases h x <;> norm_num [both,spin]

theorem complementary_gate (j : r = -1 ∨ (r = 1 ∧ t = -1)) :
    ∀ f : Bits n → Bool, ExactTree r t f := by
  apply all_bits (ExactTree r t)
  · exact fun b => ⟨.lit b,trivial,fun _ => rfl⟩
  · intro i f g a b
    have v : ExactTree r t (fun x : Bits n => x i) := ⟨.bit i,trivial,fun _ => rfl⟩
    have z := (v.combine b j).combine ((v.combine v j).combine a j) j
    convert z using 1
    funext x
    unfold chooseBit
    cases x i <;> cases f x <;> cases g x <;> rfl

def row (a b : Bool) : Bits 2 := fun i => if i = 0 then a else b

lemma four_corners {v : Signal 2} (w : Mixed (pair 0 0) 2 v) :
    v (row false false)+v (row true true) =
      v (row false true)+v (row true false) := by
  induction w with
  | point h =>
    obtain ⟨f,a,rfl⟩ := h
    cases f with
    | lit b => rfl
    | bit i =>
      by_cases e : i = 0 <;> simp [Formula.eval,row,e]
    | node k s f g =>
      have hs : s = 0 := by
        have i : pair 0 0 k s := a.1
        cases k <;> exact i
      subst s
      cases k <;> simp [Formula.eval,Kind.val,both]
  | @join p u v _ _ _ _ a b =>
    simp only [mix]
    linear_combination p*a + (1-p)*b

theorem zero_pair {δ : ℝ} (z : 0 < δ) :
    ¬ ∃ v, Mixed (pair 0 0) 2 v ∧ Margin δ (fun x => xor (x 0) (x 1)) v := by
  rintro ⟨v,a,m⟩
  have u : δ ≤ v (row false false) := by simpa [spin, row] using m (row false false)
  have w : δ ≤ v (row true true) := by simpa [spin, row] using m (row true true)
  have l : δ ≤ -v (row true false) := by simpa [spin, row] using m (row true false)
  have r : δ ≤ -v (row false true) := by simpa [spin, row] using m (row false true)
  linarith only [four_corners a,u,w,l,r,z]

end ParityNoise.Witness

end
