import ParityNoise.Model.Profile

/-! Below the formula threshold, encode bit b by the equilibrium value
−d or d of two rounds of noisy NAND. We work in the coordinate 2 r p − 1,
where p is the probability of output one. -/
noncomputable section
namespace ParityNoise

structure Strong (r : ℝ) : Prop where
  lo : R < r
  hi : r ≤ 1

def discr (r : ℝ) := 2*r^2+2*r-3
def level (r : ℝ) := Real.sqrt (discr r)
def highEnd (r : ℝ) := 2*r-1
def code (r : ℝ) (b : Bool) := if b then level r else -level r
def blendN (r x y : ℝ) := (discr r-x-y-x*y)/2
def turn (r x : ℝ) := blendN r x x
def relax (r x : ℝ) := turn r (turn r x)

namespace Strong
variable {r : ℝ} (h : Strong r)
include h

lemma lb : 82/100 ≤ r := R_lo.trans h.lo.le
lemma pos : 0 < r := R_pos.trans h.lo
lemma top : 0 ≤ highEnd r := by unfold highEnd; linarith [h.lb]

lemma discr_pos : 0 < discr r := by
  unfold discr
  have p := mul_pos (sub_pos.mpr h.lo) (show 0 < r+R+1 by linarith [R_pos,h.pos])
  nlinarith only [p,R_ch]

lemma discr_le : discr r ≤ 1 := by unfold discr; nlinarith [h.hi,h.lb]

lemma level_pos : 0 < level r := Real.sqrt_pos.mpr h.discr_pos
lemma level_sq : level r^2 = discr r := Real.sq_sqrt h.discr_pos.le

lemma level_hi : level r ≤ highEnd r := by
  have l : discr r ≤ highEnd r^2 := by
    unfold highEnd discr
    nlinarith [h.hi]
  nlinarith [h.level_sq,h.top]

lemma level_le : level r ≤ 1 := h.level_hi.trans (by unfold highEnd; linarith [h.hi])

lemma discr_level : discr r ≤ level r := by
  nlinarith [h.level_sq,h.level_pos,h.level_le]

lemma code_bound (b : Bool) : |code r b| ≤ 1 := by
  cases b <;> simp [code,abs_of_pos h.level_pos,h.level_le]

lemma flip_pos : turn r (level r) = -level r := by
  unfold turn blendN
  nlinarith only [h.level_sq]

lemma flip_neg : turn r (-level r) = level r := by
  unfold turn blendN
  nlinarith only [h.level_sq]

lemma turn_top : turn r (-1) ≤ highEnd r := by
  unfold turn blendN highEnd discr
  nlinarith [h.pos,h.hi]

lemma turn_bottom : -1 ≤ turn r (highEnd r) := by
  unfold turn blendN highEnd discr
  nlinarith [h.pos,h.hi]

end Strong

lemma turn_anti (r : ℝ) {x y : ℝ} (l : -1 ≤ x) (e : x ≤ y) : turn r y ≤ turn r x := by
  unfold turn blendN
  nlinarith [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 2+x+y by linarith)]

lemma relax_delta (r x : ℝ) :
    relax r x - x = (x-turn r x)*(discr r-x^2)/4 := by
  unfold relax turn blendN
  ring

namespace Strong
variable {r : ℝ} (h : Strong r)
include h

lemma turn_range {x : ℝ} (l : -1 ≤ x) (u : x ≤ highEnd r) :
    -1 ≤ turn r x ∧ turn r x ≤ highEnd r :=
  ⟨h.turn_bottom.trans (turn_anti r l u), (turn_anti r le_rfl l).trans h.turn_top⟩

lemma relax_range {x : ℝ} (l : -1 ≤ x) (u : x ≤ highEnd r) :
    -1 ≤ relax r x ∧ relax r x ≤ highEnd r :=
  h.turn_range (h.turn_range l u).1 (h.turn_range l u).2

lemma relax_mono {x y : ℝ} (l : -1 ≤ x) (e : x ≤ y) (u : y ≤ highEnd r) :
    relax r x ≤ relax r y :=
  turn_anti r (h.turn_range (l.trans e) u).1 (turn_anti r l e)

lemma fixed_pos : relax r (level r) = level r := by rw [relax,h.flip_pos,h.flip_neg]
lemma fixed_neg : relax r (-level r) = -level r := by rw [relax,h.flip_neg,h.flip_pos]

end Strong
end ParityNoise

end

/-! A noisy NAND is a noisy AND followed by XOR with true. All terms here
are single finite formulas, including the auxiliary probability sources. -/
noncomputable section
namespace ParityNoise
namespace Formula
variable {n : ℕ} {r : ℝ}

def inv (f : Formula n) := node .parity 1 f (.lit true)
def nand (r : ℝ) (f g : Formula n) := (node .meet r f g).inv

lemma Legal.inv {f : Formula n} (a : f.Legal (pair r 1)) : f.inv.Legal (pair r 1) :=
  ⟨rfl,a,trivial⟩

lemma Legal.nand {f g : Formula n} (a : f.Legal (pair r 1)) (b : g.Legal (pair r 1)) :
    (nand r f g).Legal (pair r 1) :=
  Legal.inv ⟨rfl,a,b⟩

lemma eval_inv (f : Formula n) (x : Bits n) : f.inv.eval x = -f.eval x := by
  simp [inv,eval,Kind.val]

lemma eval_nand (r : ℝ) (f g : Formula n) (x : Bits n) :
    (nand r f g).eval x = -both r (f.eval x) (g.eval x) := by
  rw [nand,eval_inv]
  rfl

def prob (f : Formula n) (x : Bits n) := (1-f.eval x)/2
def coord (r : ℝ) (f : Formula n) (x : Bits n) := r*(1-f.eval x)-1

lemma prob_nand (r : ℝ) (f g : Formula n) (x : Bits n) :
    (nand r f g).prob x = (1+r)/2-r*f.prob x*g.prob x := by
  unfold prob
  rw [eval_nand]
  unfold both
  ring

lemma coord_nand (r : ℝ) (f g : Formula n) (x : Bits n) :
    (nand r f g).coord r x = blendN r (f.coord r x) (g.coord r x) := by
  unfold coord blendN discr
  rw [eval_nand]
  unfold both
  ring

lemma decode (r : ℝ) (f g : Formula n) (x : Bits n) :
    (nand r f g).inv.eval x = r - g.prob x*(1+f.coord r x) := by
  rw [eval_inv, eval_nand]
  unfold both coord prob
  ring

lemma coord_range (h : Strong r) {f : Formula n} (a : f.Legal (pair r 1)) (x : Bits n) :
    |f.coord r x| ≤ 1 := by
  have h' : ∀ k b, pair r 1 k b → |b| ≤ 1 := by
    intro k b e
    rw [show b = k.coeff r 1 from e]
    cases k
    · change |r| ≤ 1
      rw [abs_of_pos h.pos]
      exact h.hi
    · exact abs_one.le
  have b := abs_le.mp (eval_bound h' a x)
  unfold coord
  rw [abs_le]
  have u := h.hi
  have p := h.pos
  constructor <;> nlinarith [mul_nonneg p.le (show 0 ≤ 1-f.eval x by linarith),
    mul_le_mul u (show 1-f.eval x ≤ 2 by linarith) (by linarith) zero_le_one]

/-- Record that all inverters in the encoding stage occur immediately
after AND. This is stronger than legality at perfect parity. -/
inductive Plain (r : ℝ) : Formula n → Prop where
  | bit (i : Fin n) : Plain r (.bit i)
  | lit (b : Bool) : Plain r (.lit b)
  | nand {f g : Formula n} : Plain r f → Plain r g → Plain r (Formula.nand r f g)

lemma Plain.legal {f : Formula n} (h : Plain r f) : f.Legal (pair r 1) := by
  induction h with
  | bit | lit => trivial
  | nand _ _ a b => exact a.nand b

end Formula

/-- Uniform closure at each finite input arity. -/
def Reach (r : ℝ) {n : ℕ} (v : Signal n) :=
  ∀ η : ℝ, 0 < η → ∃ p : Formula n, p.Plain r ∧
    ∀ x, |p.coord r x - v x| ≤ η

namespace Reach
variable {n : ℕ} {r : ℝ} {v w : Signal n}

lemma point {f : Formula n} (h : f.Plain r) : Reach r (f.coord r) := by
  intro η p
  exact ⟨f,h, by simp [p.le]⟩

lemma blend (h : Strong r) (f : Reach r v) (g : Reach r w) (a : ∀ x, |v x| ≤ 1) :
    Reach r (fun x => blendN r (v x) (w x)) := by
  intro η e
  obtain ⟨p,hp,m⟩ := f (η/2) (by positivity)
  obtain ⟨q,hq,l⟩ := g (η/2) (by positivity)
  refine ⟨_, hp.nand hq, ?_⟩
  intro x
  rw [Formula.coord_nand]
  have d := Formula.coord_range h hq.legal x
  have b : |(1+q.coord r x)/2| ≤ 1 := by
    rw [abs_le] at d ⊢; constructor <;> linarith
  have c : |(1+v x)/2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp (a x)).1,(abs_le.mp (a x)).2]
  have t := abs_prod₁ b (m x)
  have j := abs_prod₁ c (l x)
  dsimp only
  rw [show blendN r (p.coord r x) (q.coord r x) - blendN r (v x) (w x) =
    -((1+q.coord r x)/2*(p.coord r x-v x)+(1+v x)/2*(q.coord r x-w x))
    by unfold blendN; ring,abs_neg]
  exact (abs_add_le _ _).trans (by linarith only [t,j])

end Reach
end ParityNoise

end

/-! Evidence for the signed distinction between paying for a noisy
inverter and permitting a free output sign. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {r t : ℝ}

def tilted (u : ℝ) : Basis
  | .meet, a => 0 ≤ a ∧ a ≤ 1 ∧ u*a ≤ R
  | .parity, a => |a| ≤ u

structure Window (u : ℝ) : Prop where
  lo : 63/64 ≤ u
  hi : u ≤ 1

namespace Formula

def flipPaid (t : ℝ) (f : Formula n) := node .parity t f (.lit true)
def negMeet (r t : ℝ) (f g : Formula n) := (node .meet r f g).flipPaid t

lemma Legal.flipPaid {f : Formula n} (a : f.Legal (pair r t)) :
    (f.flipPaid t).Legal (pair r t) := ⟨rfl,a,trivial⟩

lemma Legal.negMeet {f g : Formula n} (a : f.Legal (pair r t)) (b : g.Legal (pair r t)) :
    (negMeet r t f g).Legal (pair r t) := Legal.flipPaid ⟨rfl,a,b⟩

lemma eval_flipPaid (t : ℝ) (f : Formula n) (x : Bits n) :
    (f.flipPaid t).eval x = -t*f.eval x := by
  simp [flipPaid,eval,Kind.val]

lemma eval_negMeet (r t : ℝ) (f g : Formula n) (x : Bits n) :
    (negMeet r t f g).eval x = -both (r*t) (f.eval x) (g.eval x) := by
  rw [negMeet,eval_flipPaid,eval,Kind.val]
  unfold both
  ring

def triple (r t : ℝ) (f : Formula n) := negMeet r t f (.node .meet r f f)

lemma Legal.triple {f : Formula n} (a : f.Legal (pair r t)) :
    (f.triple r t).Legal (pair r t) := a.negMeet ⟨rfl,a,a⟩

def wave (r t p : ℝ) := (1+r*t)/2-r*t*p*((1-r)/2+r*p^2)

theorem triple_response (r t : ℝ) (f : Formula n) (x : Bits n) :
    (f.triple r t).prob x = wave r t (f.prob x) := by
  unfold prob triple wave
  rw [eval_negMeet,eval,Kind.val]
  unfold both
  ring

end Formula

namespace Witness

theorem tilted_boundary :
    Window (63/64) ∧ R < R*64/63 ∧
    tilted (63/64) .meet (R*64/63) ∧ tilted (63/64) .parity (63/64) ∧
    ¬ broad 1 .meet (R*64/63) ∧ ¬ tilted (63/64) .parity 1 := by
  have p : 0 < R*64/63 := by linarith [R_pos]
  refine ⟨⟨le_rfl,by norm_num⟩,by linarith [R_pos],
    ⟨p.le,by linarith [R_hi],by linarith⟩,?_,?_,?_⟩
  · exact (abs_of_pos (show (0:ℝ) < 63/64 by norm_num)).le
  · simp only [broad,abs_of_pos p,not_le]
    linarith [R_pos]
  · norm_num [tilted]

theorem charged_inversion :
    let f : Formula 1 := .bit 0
    (f.flipPaid (63/64)).Legal (pair (R*64/63) (63/64)) ∧
    (f.flipPaid (63/64)).eval (fun _ => false) = -63/64 ∧
    f.inv.eval (fun _ => false) = -1 := by
  exact ⟨Formula.Legal.flipPaid (f:=.bit 0) trivial,by norm_num [Formula.eval_flipPaid,Formula.eval],
    by norm_num [Formula.eval_inv,Formula.eval]⟩

theorem alternate_rates :
    (99:ℝ)/100 * (41/50) < R ∧
    ((Formula.bit 0 : Formula 1).triple (99/100) (41/50)).Legal (pair (99/100) (41/50)) ∧
    Formula.wave (99/100) (41/50) (2/5) > 4/5 ∧
    Formula.wave (99/100) (41/50) (17/20) < 21/50 := by
  exact ⟨by linarith [R_lo],Formula.Legal.triple (f:=.bit 0) trivial,
    by norm_num [Formula.wave],by norm_num [Formula.wave]⟩

end Witness
end ParityNoise

end
