import ParityNoise.Windows.Coding
import ParityNoise.Model.Basis

/-! A different restoration rule at two strictly positive error rates.
This section uses probabilities of true, with exact rational endpoints. -/
noncomputable section
namespace ParityNoise.Alternate
variable {n : ℕ} {f g : Bits n → Bool} {l u v w : ℝ}
def r : ℝ := 99/100
def t : ℝ := 41/50

lemma valid : ∀ k a, pair r t k a → |a| ≤ 1 := by
  intro k a z
  rw [show a = k.coeff r t from z,abs_le]
  cases k <;> norm_num [Kind.coeff,r,t]

lemma interval {p : Formula n} (a : p.Legal (pair r t)) (x : Bits n) :
    0 ≤ p.prob x ∧ p.prob x ≤ 1 := by
  have b := abs_le.mp (Formula.eval_bound valid a x)
  unfold Formula.prob
  constructor <;> linarith

lemma falling {a b : ℝ} (p : 0 ≤ a) (q : a ≤ b) :
    Formula.wave r t b ≤ Formula.wave r t a := by
  have g := pow_le_pow_left₀ p q 3
  unfold Formula.wave r t
  linarith only [q,g]

def State (l u : ℝ) (f : Bits n → Bool) : Prop :=
  ∃ p : Formula n, p.Legal (pair r t) ∧
    ∀ x, if f x then u ≤ p.prob x else p.prob x ≤ l

def Jump (l u v w : ℝ) :=
  0 ≤ u ∧ Formula.wave r t u ≤ v ∧ w ≤ Formula.wave r t l

lemma State.next (s : State l u f) (a : Jump l u v w) :
    State v w (fun x => !(f x)) := by
  obtain ⟨p,h,e⟩ := s
  refine ⟨_,h.triple,?_⟩
  intro x
  specialize e x
  rw [Formula.triple_response]
  cases b : f x <;> simp only [b,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    if_true,if_false] at e ⊢
  · exact a.2.2.trans (falling (interval h x).1 e)
  · exact (falling a.1 e).trans a.2.1

lemma State.twice {v' w' : ℝ} (s : State l u f) (a : Jump l u v w)
    (b : Jump v w v' w') : State v' w' f := by
  simpa only [Bool.not_not] using (s.next a).next b

lemma State.relax (s : State l u f) (a : l ≤ v) (b : w ≤ u) : State v w f := by
  obtain ⟨p,h,e⟩ := s
  refine ⟨p,h,?_⟩
  intro x
  specialize e x
  split at e <;> split <;> first | exact b.trans e | exact e.trans a | contradiction

end ParityNoise.Alternate

end

/-! Outward-rounded rational intervals. Each line checks two monotone
applications of the ternary response, hence preserves the logical sign. -/
noncomputable section
namespace ParityNoise.Alternate
variable {n : ℕ} {f : Bits n → Bool}

set_option maxHeartbeats 3200000 in
lemma restore (s : State (5938/10000) (6943/10000) f) :
    State (432/1000) (4/5) f := by
  have s := s.twice (v:=6341/10000) (w:=7352/10000) (v':=5836/10000) (w':=6984/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=6293/10000) (w:=7437/10000) (v':=5724/10000) (w':=7030/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=6239/10000) (w:=7528/10000) (v':=5600/10000) (w':=7081/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=6177/10000) (w:=7624/10000) (v':=5467/10000) (w':=7139/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=6106/10000) (w:=7723/10000) (v':=5326/10000) (w':=7204/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=6026/10000) (w:=7823/10000) (v':=5180/10000) (w':=7275/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=5936/10000) (w:=7920/10000) (v':=5035/10000) (w':=7353/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=5835/10000) (w:=8012/10000) (v':=4894/10000) (w':=7438/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=5722/10000) (w:=8097/10000) (v':=4760/10000) (w':=7530/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=5598/10000) (w:=8172/10000) (v':=4640/10000) (w':=7626/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=5464/10000) (w:=8237/10000) (v':=4535/10000) (w':=7725/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=5323/10000) (w:=8291/10000) (v':=4445/10000) (w':=7825/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=5177/10000) (w:=8335/10000) (v':=4372/10000) (w':=7922/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  have s := s.twice (v:=5032/10000) (w:=8369/10000) (v':=4315/10000) (w':=8014/10000)
    (by norm_num [Jump,Formula.wave,r,t]) (by norm_num [Jump,Formula.wave,r,t])
  exact s.relax (by norm_num) (by norm_num)

end ParityNoise.Alternate

end

/-! A true-biased source made with the allowed gates. No random choice
of wiring is needed in this counterexample to a global product test. -/
noncomputable section
namespace ParityNoise.Alternate
variable {n : ℕ} {f g : Bits n → Bool}

def source (n : ℕ) : ℕ → Formula n
  | 0 => .lit true
  | k+1 => .node .parity t (source n k) (.lit false)

lemma source_legal (n k : ℕ) : (source n k).Legal (pair r t) := by
  induction k with
  | zero => trivial
  | succ _ ih => exact ⟨rfl,ih,trivial⟩

lemma source_mean (k : ℕ) (x : Bits n) : (source n k).eval x = -(t^k) := by
  induction k with
  | zero => simp [source,Formula.eval]
  | succ k ih => simp [source,Formula.eval,Kind.val,ih,pow_succ',mul_neg]

def cross (p q : Formula n) :=
  Formula.negMeet r t (source n 8) (.node .meet r p q)

def response (z : ℝ) := (1+r*t)/2-r*t*((1+t^8)/2)*((1-r)/2+r*z)

lemma cross_prob (p q : Formula n) (x : Bits n) :
    (cross p q).prob x = response (p.prob x*q.prob x) := by
  unfold Formula.prob cross response
  rw [Formula.eval_negMeet,Formula.eval,Kind.val,source_mean]
  unfold both
  ring

lemma response_anti {x y : ℝ} (a : x ≤ y) : response y ≤ response x := by
  unfold response r t
  linarith only [a]

def Good (f : Bits n → Bool) := State (432/1000) (4/5) f

lemma Good.nand (a : Good f) (b : Good g) : Good (fun x => !(f x && g x)) := by
  obtain ⟨p,hp,e⟩ := a
  obtain ⟨q,hq,j⟩ := b
  apply restore
  refine ⟨cross p q,(source_legal n 8).negMeet ⟨rfl,hp,hq⟩,?_⟩
  intro x
  rw [cross_prob]
  have hi : (6943:ℝ)/10000 ≤ response (432/1000) := by norm_num [response,r,t]
  have lo : response (4/5*(4/5)) ≤ 5938/10000 := by norm_num [response,r,t]
  have l := interval hp x
  have m := interval hq x
  specialize e x
  specialize j x
  cases F : f x <;> cases G : g x <;> simp only [F,G,Bool.false_eq_true,if_true,if_false,
    Bool.false_and,Bool.true_and,Bool.not_false,Bool.not_true] at e j ⊢
  · exact hi.trans (response_anti ((mul_le_of_le_one_right l.1 m.2).trans e))
  · exact hi.trans (response_anti ((mul_le_of_le_one_right l.1 m.2).trans e))
  · exact hi.trans (response_anti ((mul_le_of_le_one_left m.1 l.2).trans j))
  · exact (response_anti (mul_le_mul e j (by norm_num) l.1)).trans lo

lemma good_all (f : Bits n → Bool) : Good f := by
  apply all_bits Good _ _ f
  · intro b
    refine ⟨.lit b,trivial,?_⟩
    intro x
    cases b <;> norm_num [Formula.prob,Formula.eval]
  · intro i g j e h
    have v : Good (fun x : Bits n => x i) := by
      refine ⟨.bit i,trivial,?_⟩
      intro x
      cases b : x i <;> norm_num [Formula.prob,Formula.eval,b]
    have z := (v.nand h).nand ((v.nand v).nand e)
    convert z using 1
    funext x
    unfold chooseBit
    cases x i <;> cases g x <;> cases j x <;> rfl

theorem product_counterexample :
    (99:ℝ)/100 * (41/50) < R ∧
    ∀ n, ∀ f : Bits n → Bool, ∃ p : Formula n,
      p.Legal (pair (99/100) (41/50)) ∧ Margin (1/8) f p.eval := by
  refine ⟨Witness.alternate_rates.1,?_⟩
  intro m target
  obtain ⟨p,hp,j⟩ := good_all target
  refine ⟨p,hp,?_⟩
  intro x
  specialize j x
  unfold Formula.prob at j
  cases h : target x <;> simp only [h,spin_false,spin_true,Bool.false_eq_true,
    if_true,if_false] at j ⊢ <;> linarith only [j]

end ParityNoise.Alternate

end
