import ParityNoise.Windows.Coding
import ParityNoise.Model.Basis
import ParityNoise.Wires.Separation
import ParityNoise.Windows.Phase

/-! Quantitative restoration under two more independent NAND levels. -/
noncomputable section
namespace ParityNoise

def Basin (r : ℝ) (b : Bool) (x : ℝ) :=
  -1 ≤ x ∧ x ≤ highEnd r ∧ (if b then discr r ≤ x else x ≤ -level r)

def ratio (r : ℝ) := 1-discr r*level r/4

namespace Strong
variable {r x : ℝ} (h : Strong r)
include h

lemma ratio_range : 0 ≤ ratio r ∧ ratio r < 1 := by
  unfold ratio
  constructor
  · linarith only [mul_le_one₀ h.discr_le h.level_pos.le h.level_le]
  · linarith only [mul_pos h.discr_pos h.level_pos]

lemma d_start : discr r ≤ relax r (discr r) := by
  have a : 0 ≤ discr r-turn r (discr r) := by
    unfold turn blendN
    nlinarith [h.discr_pos]
  have b : 0 ≤ discr r - discr r^2 := by nlinarith [h.discr_pos,h.discr_le]
  rw [← sub_nonneg,relax_delta]
  exact div_nonneg (mul_nonneg a b) (by norm_num)

lemma basin_next {b : Bool} (g : Basin r b x) : Basin r b (relax r x) := by
  obtain ⟨l,u,y⟩ := g
  obtain ⟨s,t⟩ := h.relax_range l u
  refine ⟨s,t,?_⟩
  cases b with
  | false =>
    change x ≤ -level r at y
    change relax r x ≤ -level r
    exact (h.relax_mono l y (by linarith [h.top,h.level_pos])).trans h.fixed_neg.le
  | true =>
    change discr r ≤ x at y
    exact h.d_start.trans (h.relax_mono (by linarith [h.discr_pos]) y u)

lemma basin_factor {b : Bool} (g : Basin r b x) :
    discr r*level r ≤ (x-turn r x)*(x+code r b) := by
  obtain ⟨l,u,y⟩ := g
  cases b with
  | false =>
    change x ≤ -level r at y
    have j : level r ≤ turn r x := h.flip_neg.ge.trans (turn_anti r l y)
    have a : discr r ≤ turn r x-x := by linarith [h.level_pos,h.discr_level]
    have c : level r ≤ level r-x := by linarith [h.level_pos]
    change _ ≤ (x-turn r x)*(x+ -level r)
    nlinarith only [mul_le_mul a c h.level_pos.le (h.discr_pos.le.trans a)]
  | true =>
    change discr r ≤ x at y
    have a : discr r ≤ x-turn r x := by unfold turn blendN; nlinarith [h.discr_pos]
    have c : level r ≤ x+level r := by linarith [h.discr_pos]
    exact mul_le_mul a c h.level_pos.le (h.discr_pos.le.trans a)

lemma basin_decay {b : Bool} (g : Basin r b x) :
    |relax r x-code r b| ≤ ratio r * |x-code r b| := by
  have t := h.turn_range g.1 g.2.1
  have one : highEnd r ≤ 1 := by unfold highEnd; linarith [h.hi]
  have a : |x-turn r x| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [g.1,g.2.1]
  have c : |x+code r b| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [g.1,g.2.1,(abs_le.mp (h.code_bound b)).1,
      (abs_le.mp (h.code_bound b)).2]
  have p := (abs_le.mp (abs_prod a c)).2
  have k : code r b^2 = discr r := by
    cases b <;> simp [code,h.level_sq]
  have eq : relax r x-code r b =
      (1-(x-turn r x)*(x+code r b)/4)*(x-code r b) := by
    linear_combination relax_delta r x - (x-turn r x)/4 * k
  rw [eq,abs_mul,abs_of_nonneg (by linarith only [p] :
    0 ≤ 1-(x-turn r x)*(x+code r b)/4)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold ratio
  linarith only [h.basin_factor g]

lemma raw_basin (b : Bool) : Basin r b (r*(1-spin b)-1) := by
  cases b
  · simp [Basin,h.level_le]
    linarith [h.top]
  · have hD := h.discr_level.trans h.level_hi
    have ht := h.top
    rw [spin_true, show r*(1- -1)-1 = highEnd r by unfold highEnd; ring]
    exact ⟨by linarith,le_rfl,hD⟩

lemma code_basin (i j : Bool) :
    Basin r (!(i && j)) (blendN r (code r i) (code r j)) := by
  have p : blendN r (-level r) (-level r) = level r := h.flip_neg
  have q : blendN r (level r) (level r) = -level r := h.flip_pos
  have a : blendN r (-level r) (level r) = discr r := by
    unfold blendN; nlinarith only [h.level_sq]
  have b : blendN r (level r) (-level r) = discr r := by
    unfold blendN; nlinarith only [h.level_sq]
  cases i <;> cases j <;> simp only [code,Basin,p,q,a,b,Bool.false_and,Bool.true_and,
    Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false] <;>
    refine ⟨?_,?_,?_⟩ <;> linarith [h.level_pos,h.level_le,h.level_hi,h.top,
      h.discr_pos,h.discr_level]

end Strong
end ParityNoise

end

/-! Reachable signal limits, with an explicit geometric improvement at
each pair of independent NAND levels. The actual implementations stay finite. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {r : ℝ} {v : Signal n} {f g : Bits n → Bool}

lemma range_abs (h : Strong r) {x : ℝ} (l : -1 ≤ x) (u : x ≤ highEnd r) : |x| ≤ 1 := by
  rw [abs_le]
  exact ⟨l,u.trans (by unfold highEnd; linarith [h.hi])⟩

lemma Reach.relaxation (h : Strong r) (w : Reach r v)
    (e : ∀ x, -1 ≤ v x ∧ v x ≤ highEnd r) :
    Reach r (fun x => relax r (v x)) := by
  have z : Reach r (fun x => turn r (v x)) :=
    Reach.blend h w w (fun x => range_abs h (e x).1 (e x).2)
  apply Reach.blend h z z
  intro x
  have c := h.turn_range (e x).1 (e x).2
  exact range_abs h c.1 c.2

lemma iteration (h : Strong r) (w : Reach r v) (a : ∀ x, Basin r (f x) (v x))
    (k : ℕ) :
    ∃ u : Signal n, Reach r u ∧ (∀ x, Basin r (f x) (u x)) ∧
      ∀ x, |u x-code r (f x)| ≤ 2*ratio r^k := by
  induction k with
  | zero =>
    refine ⟨v,w,a,?_⟩
    intro x
    have b := range_abs h (a x).1 (a x).2.1
    refine (abs_sub _ _).trans ?_
    rw [pow_zero]
    linarith [h.code_bound (f x)]
  | succ k ih =>
    obtain ⟨u,z,b,q⟩ := ih
    have e := Reach.relaxation h z (fun x => ⟨(b x).1,(b x).2.1⟩)
    refine ⟨_,e,fun x => h.basin_next (b x),?_⟩
    intro x
    apply (h.basin_decay (b x)).trans
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left (q x) h.ratio_range.1]

lemma restore_code (h : Strong r) (w : Reach r v) (a : ∀ x, Basin r (f x) (v x)) :
    Reach r (fun x => code r (f x)) := by
  intro η p
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < η/4) h.ratio_range.2
  obtain ⟨u,z,_,q⟩ := iteration h w a k
  obtain ⟨t,ht,l⟩ := z (η/2) (by positivity)
  refine ⟨t,ht,?_⟩
  intro x
  have e := abs_add_le (t.coord r x-u x) (u x-code r (f x))
  rw [sub_add_sub_cancel] at e
  exact e.trans (by linarith only [hk,q x,l x])

def Encoded (r : ℝ) (f : Bits n → Bool) :=
  Reach r (fun x => code r (f x))

lemma Encoded.nand (h : Strong r) (u : Encoded r f) (w : Encoded r g) :
    Encoded r (fun x => !(f x && g x)) :=
  restore_code h (Reach.blend h u w (fun x => h.code_bound (f x)))
    (fun x => h.code_basin (f x) (g x))

lemma raw_encoded (h : Strong r) (i : Fin n) : Encoded r (fun x => x i) :=
  restore_code h (Reach.point (f:=Formula.bit i) (.bit i)) (fun x => h.raw_basin (x i))

theorem encoded_all (h : Strong r) (f : Bits n → Bool) : Encoded r f := by
  apply all_bits (Encoded r) _ _ f
  · intro b
    exact restore_code h (Reach.point (f:=Formula.lit b) (.lit b)) (fun _ => h.raw_basin b)
  · intro i g j hg hj
    have v := raw_encoded h i
    have z := Encoded.nand h (Encoded.nand h v hj)
      (Encoded.nand h (Encoded.nand h v v) hg)
    convert z using 1
    funext x
    unfold chooseBit
    cases x i <;> cases j x <;> cases g x <;> rfl

end ParityNoise

end

/-! A self-contained two-map covering argument. The desired constant is the
gain r. The auxiliary gate probability auxBit r is produced by six noisy
inversions of false. -/
noncomputable section
namespace ParityNoise

def auxBit (r : ℝ) := (1-r^6)/2
def cap (r : ℝ) := (1+r)/2
def floorBit (r : ℝ) := cap r - r^2

namespace Strong
variable {r : ℝ} (h : Strong r)
include h

omit h in
lemma floor_identity : floorBit r = (1-r)*(1+2*r)/2 := by
  unfold floorBit cap
  ring

lemma floor_bounds : 0 ≤ floorBit r ∧ floorBit r ≤ r := by
  rw [floor_identity (r:=r)]
  constructor
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr h.hi) (by linarith [h.pos])) (by norm_num)
  · nlinarith [h.lb]

lemma aux_low : 0 ≤ auxBit r := by
  have g := pow_le_pow_left₀ h.pos.le h.hi 6
  rw [one_pow] at g
  unfold auxBit
  linarith

lemma aux_hi : auxBit r ≤ 7/20 := by
  have e := pow_le_pow_left₀ (show (0:ℝ) ≤ 82/100 by norm_num) h.lb 6
  unfold auxBit
  linarith only [e]

lemma aux_product : r*auxBit r ≤ 1/3 := by
  rcases le_total r (9/10) with a | a
  · linarith only [mul_le_mul a h.aux_hi h.aux_low (by norm_num)]
  · have e := pow_le_pow_left₀ (show (0:ℝ) ≤ 9/10 by norm_num) a 6
    have m : auxBit r ≤ 1/3 := by unfold auxBit; linarith only [e]
    exact (mul_le_of_le_one_left h.aux_low h.hi).trans m

lemma covering_overlap : floorBit r ≤ r*auxBit r := by
  have l := h.lb
  have p : (0:ℝ) ≤ 82/100 := by norm_num
  have ge : 1+2*r ≤ r+r^2+r^3+r^4+r^5+r^6 := by
    linarith only [l,h.hi,pow_le_pow_left₀ p l 2,pow_le_pow_left₀ p l 3,
      pow_le_pow_left₀ p l 4,pow_le_pow_left₀ p l 5,pow_le_pow_left₀ p l 6]
  rw [floor_identity (r:=r)]
  unfold auxBit
  nlinarith only [mul_le_mul_of_nonneg_left ge (sub_nonneg.mpr h.hi)]

lemma covering_top : r ≤ cap r - r*auxBit r*floorBit r := by
  have g := mul_le_mul h.aux_product (show 1+2*r ≤ 3 by linarith [h.hi])
    (by linarith [h.lb]) (by norm_num)
  rw [floor_identity (r:=r)]
  unfold cap
  nlinarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr h.hi)]

lemma pullback (s : r < 1) {z : ℝ} (l : floorBit r ≤ z) (u : z ≤ r) :
    ∃ b y : ℝ, (b = 1 ∨ b = auxBit r) ∧ floorBit r ≤ y ∧ y ≤ r ∧
      z = cap r - r*b*y := by
  by_cases q : z ≤ cap r-r*floorBit r
  · refine ⟨1,(cap r-z)/r,Or.inl rfl,?_,?_,?_⟩
    · rw [le_div_iff₀ h.pos]
      linarith
    · rw [div_le_iff₀ h.pos]
      unfold floorBit at l
      nlinarith
    · rw [mul_one,mul_div_cancel₀ _ h.pos.ne']
      ring
  · have p : 0 < r*auxBit r := by
      have pp : 0 < floorBit r := by
        rw [floor_identity (r:=r)]
        exact div_pos (mul_pos (sub_pos.mpr s) (by linarith [h.pos])) (by norm_num)
      exact pp.trans_le h.covering_overlap
    refine ⟨auxBit r,(cap r-z)/(r*auxBit r),Or.inr rfl,?_,?_,?_⟩
    · rw [le_div_iff₀ p]
      linarith only [u,h.covering_top]
    · rw [div_le_iff₀ p]
      linarith only [q,mul_le_mul_of_nonneg_left h.covering_overlap h.pos.le]
    · rw [mul_div_cancel₀ _ p.ne']
      ring

end Strong
end ParityNoise

end

/-! Generating a constant probability near the target r using only gates
of the given fixed accuracy. No independent auxiliary coin is assumed. -/
noncomputable section
namespace ParityNoise
variable {r a b : ℝ} {n : ℕ}

def Supply (n : ℕ) (r z : ℝ) :=
  ∃ f : Formula n, f.Plain r ∧ ∀ x, f.prob x = z

namespace Supply

lemma zero (n : ℕ) (r : ℝ) : Supply n r 0 :=
  ⟨.lit false,.lit false,fun x => by norm_num [Formula.prob,Formula.eval]⟩

lemma one (n : ℕ) (r : ℝ) : Supply n r 1 :=
  ⟨.lit true,.lit true,fun x => by norm_num [Formula.prob,Formula.eval]⟩

lemma compose (p : Supply n r a) (q : Supply n r b) : Supply n r (cap r-r*a*b) := by
  obtain ⟨f,hf,e⟩ := p
  obtain ⟨g,hg,d⟩ := q
  refine ⟨_,hf.nand hg,?_⟩
  intro x
  rw [Formula.prob_nand,e,d,cap]

lemma series (n : ℕ) (r : ℝ) (k : ℕ) : Supply n r ((1-(-r)^k)/2) := by
  induction k with
  | zero => simpa using zero n r
  | succ k ih =>
    convert compose (one n r) ih using 1
    rw [pow_succ,cap]
    ring

lemma aux (n : ℕ) (r : ℝ) : Supply n r (auxBit r) := by
  convert series n r 6 using 1
  unfold auxBit
  ring

lemma resolution (h : Strong r) (s : r < 1) (k : ℕ) (n : ℕ) :
    ∀ z, floorBit r ≤ z → z ≤ r → ∃ a, Supply n r a ∧ |a-z| ≤ r^k := by
  induction k with
  | zero =>
    intro z l u
    refine ⟨0,zero n r,?_⟩
    rw [pow_zero,abs_le]
    constructor <;> linarith [h.hi,h.floor_bounds.1]
  | succ k ih =>
    intro z l u
    obtain ⟨b,y,hb,ly,uy,rfl⟩ := h.pullback s l u
    obtain ⟨a,ha,d⟩ := ih y ly uy
    have sb : Supply n r b := by
      rcases hb with e|e
      · rw [e]; exact one _ _
      · rw [e]; exact aux _ _
    have ab : |b| ≤ 1 := by
      rcases hb with e|e
      · rw [e,abs_one]
      · rw [e,abs_of_nonneg h.aux_low]
        linarith [h.aux_hi]
    refine ⟨_,compose sb ha,?_⟩
    rw [show cap r-r*b*a-(cap r-r*b*y) = -(r*(b*(a-y))) by ring,
      abs_neg,pow_succ']
    exact abs_prod (abs_of_pos h.pos).le (abs_prod₁ ab d)

theorem near (h : Strong r) (n : ℕ) {η : ℝ} (p : 0 < η) :
    ∃ a, Supply n r a ∧ |a-r| ≤ η := by
  rcases h.hi.eq_or_lt with e | l
  · rw [e]
    exact ⟨1,one n 1,by simp [p.le]⟩
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one p l
  obtain ⟨a,ha,q⟩ := resolution h l k n r h.floor_bounds.2 le_rfl
  exact ⟨a,ha,q.trans hk.le⟩

end Supply
end ParityNoise

end

/-! Positive direction with deterministic choice of a formula. The same
threshold therefore holds for individual formulas and for finite mixtures. -/
noncomputable section
namespace ParityNoise
variable {r ε : ℝ} {n : ℕ}

lemma decode_bound (h : Strong r) (b : Bool) {a x : ℝ}
    (p : |x| ≤ 1) (u : |x-code r b| ≤ r*level r/8) (v : |a-r| ≤ r*level r/8) :
    r*level r/2 ≤ spin b * (r-a*(1+x)) := by
  have e : |1+x| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have m := abs_prod v e
  have j := abs_prod₁ (show |r| ≤ 1 by rw [abs_of_pos h.pos]; exact h.hi) u
  have z : |r-a*(1+x)+r*code r b| ≤ 3*(r*level r/8) := by
    rw [show r-a*(1+x)+r*code r b = -((a-r)*(1+x)+r*(x-code r b)) by ring,
       abs_neg]
    exact (abs_add_le _ _).trans (by linarith only [m,j])
  have pos := mul_pos h.pos h.level_pos
  rw [abs_le] at z
  cases b <;> simp only [code,if_true,Bool.false_eq_true,if_false,spin_false,spin_true] at z ⊢ <;>
    linarith only [z,pos]

theorem tree_construction (h : Strong r) (f : Bits n → Bool) :
    ∃ p : Formula n, p.Legal (pair r 1) ∧ Margin (r*level r/2) f p.eval := by
  have d : 0 < r*level r/8 := div_pos (mul_pos h.pos h.level_pos) (by norm_num)
  obtain ⟨p,hp,g⟩ := encoded_all h f _ d
  obtain ⟨a,⟨q,hq,b⟩,ea⟩ := Supply.near h n d
  refine ⟨_,(hp.nand hq).legal.inv,?_⟩
  intro x
  rw [Formula.decode,b]
  exact decode_bound h (f x) (Formula.coord_range h hp.legal x) (g x) ea

lemma tree_reliable (h : Strong r) : Reliable (Trees (pair r 1)) := by
  refine ⟨r*level r/2,div_pos (mul_pos h.pos h.level_pos) (by norm_num),?_⟩
  intro n _ f
  obtain ⟨p,hp,m⟩ := tree_construction h f
  exact ⟨_,⟨p,hp,rfl⟩,m⟩

lemma tree_to_mixture {G : Basis} (h : Reliable (Trees G)) : Reliable (Mixed G) := by
  obtain ⟨δ,p,h⟩ := h
  refine ⟨δ,p,?_⟩
  intro n hn f
  obtain ⟨v,t,w⟩ := h n hn f
  exact ⟨v,Hull.point t,w⟩

theorem sharp_threshold (lo : 0 ≤ ε) (hi : ε ≤ 1/2) :
    (Reliable (Trees (pair (gain ε) 1)) ↔ ε < beta) ∧
    (Reliable (Mixed (pair (gain ε) 1)) ↔ ε < beta) := by
  have l : ε < beta → Reliable (Trees (pair (gain ε) 1)) := by
    intro h
    exact tree_reliable ⟨by unfold beta at h; unfold gain; linarith,(gain_range lo hi).2⟩
  have u : Reliable (Mixed (pair (gain ε) 1)) → ε < beta := by
    intro h
    by_contra! e
    exact formula_impossible (gain_broad e (by linarith)) abs_one.le h
  exact ⟨⟨fun h => u (tree_to_mixture h),l⟩,⟨u,fun h => tree_to_mixture (l h)⟩⟩

end ParityNoise

end

/-! Compile the two-coded NAND construction at effective gain r*t.
The terminal decoder uses an additional paid inversion. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {r t : ℝ}

lemma Formula.Plain.recode {f : Formula n} (h : f.Plain (r*t)) :
    ∃ p : Formula n, p.Legal (pair r t) ∧ ∀ x, p.eval x = f.eval x := by
  induction h with
  | bit i => exact ⟨.bit i,trivial,fun _ => rfl⟩
  | lit b => exact ⟨.lit b,trivial,fun _ => rfl⟩
  | nand _ _ a b =>
    obtain ⟨p,g,e⟩ := a
    obtain ⟨q,i,j⟩ := b
    refine ⟨_,g.negMeet i,?_⟩
    intro x
    rw [eval_negMeet,eval_nand,e,j]

theorem product_sufficient (h : Strong (r*t)) (l : 0 < t) :
    Reliable (Trees (pair r t)) := by
  have z := mul_pos h.pos h.level_pos
  have d : 0 < (r*t)*level (r*t)/8 := by positivity
  refine ⟨t*((r*t)*level (r*t)/2),by positivity,?_⟩
  intro m _ f
  obtain ⟨p,hp,g⟩ := encoded_all h f _ d
  obtain ⟨a,⟨q,hq,b⟩,ea⟩ := Supply.near h m d
  obtain ⟨w,hw,u⟩ := (hp.nand hq).recode (r:=r) (t:=t)
  refine ⟨_,⟨_,hw.flipPaid,rfl⟩,?_⟩
  intro x
  have k : (r*t)*level (r*t)/2 ≤ spin (f x)*(Formula.nand (r*t) p q).inv.eval x := by
    rw [Formula.decode,b]
    exact decode_bound h (f x) (Formula.coord_range h hp.legal x) (g x) ea
  rw [Formula.eval_inv] at k
  rw [Formula.eval_flipPaid,u]
  linarith only [mul_le_mul_of_nonneg_left k l.le]

end ParityNoise

end

/-! Two strips of the full two-rate square have a sharp product boundary.
The positive implication holds everywhere. The converse does not. -/
noncomputable section
namespace ParityNoise
variable {r t u : ℝ} {n : ℕ} {v : Signal n}

lemma strip_approximation (w : Window u) (h : Mixed (tilted u) n v) (k : ℕ) :
    ∃ z, AffineHull n z ∧ Within (2*errorAt k) v (fun x => scaleAt k * z x) := by
  have a : ∃ w, Scaled (scaleAt k) w ∧ Within (2*errorAt k) v w := by
    apply hull_approx _ _ h
    · rintro _ ⟨f,hf,rfl⟩
      refine ⟨f.cut k 0,⟨_,Formula.cut_scale_any w.valid hf k,?_⟩,Formula.tilt_error w hf k⟩
      funext x
      rw [mul_div_cancel₀ _ (scale_pos k).ne']
    · rintro p hp hq _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
      refine ⟨_,Hull.join hp hq hz hw,?_⟩
      funext x
      unfold mix
      ring
  obtain ⟨_,⟨z,hz,rfl⟩,b⟩ := a
  exact ⟨z,hz,b⟩

theorem strip_elimination (w : Window u) {η : ℝ} (a : 0 < η) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n (v : Signal n), Mixed (tilted u) n v →
      ∃ z, AffineHull n z ∧ ∀ x, |v x-B*z x| < η := by
  obtain ⟨k,hk⟩ := error_small (half_pos a)
  refine ⟨scaleAt k,scale_ge k,?_⟩
  intro m v hv
  obtain ⟨z,hz,hw⟩ := strip_approximation w hv k
  exact ⟨z,hz,fun x => (hw x).trans_lt (by linarith only [hk])⟩

theorem strip_collapse (w : Window u) (F : Class) (h : Supports (Mixed (tilted u)) F) :
    Supports AffineHull F := by
  obtain ⟨δ,d,h⟩ := h
  obtain ⟨k,hk⟩ := error_small (half_pos d)
  refine ⟨(δ-2*errorAt k)/scaleAt k,div_pos (by linarith) (scale_pos k),?_⟩
  intro m hm f hf
  obtain ⟨v,hv,cm⟩ := h m hm f hf
  obtain ⟨z,hz,hw⟩ := strip_approximation w hv k
  exact ⟨z,hz,Margin.unscale (scale_pos k) (hw.transfer cm)⟩

lemma strip_obstruction (w : Window u) (p : 0 ≤ r) (q : r ≤ 1) (l : |t| ≤ u) (g : u*r ≤ R) :
    ¬ Reliable (Mixed (pair r t)) := by
  have a : ∀ op x, pair r t op x → tilted u op x := by
    intro op x e
    rw [show x = op.coeff r t from e]
    cases op
    · exact ⟨p,q,g⟩
    · exact l
  intro h
  have k : Reliable (Mixed (tilted u)) := by
    obtain ⟨δ,d,f⟩ := h
    refine ⟨δ,d,?_⟩
    intro m b target
    obtain ⟨v,hv,e⟩ := f m b target
    exact ⟨v,mixed_widen a hv,e⟩
  rw [every_target] at k
  exact affine_impossible ((every_target _).mpr (strip_collapse w _ k))

theorem sharp_strips (p : 0 ≤ r) (q : r ≤ 1) (a : 0 ≤ t) (b : t ≤ 1)
    (d : 63/64 ≤ t ∨ r*(63/64) ≤ R) :
    (Reliable (Trees (pair r t)) ↔ R < r*t) ∧
    (Reliable (Mixed (pair r t)) ↔ R < r*t) := by
  have pos : R < r*t → Reliable (Trees (pair r t)) := by
    intro e
    have l : 0 < t := by
      have j := mul_le_mul_of_nonneg_right q a
      linarith [R_pos]
    exact product_sufficient ⟨e,mul_le_one₀ q a b⟩ l
  have neg : Reliable (Mixed (pair r t)) → R < r*t := by
    intro h
    by_contra! j
    rcases le_total (63/64) t with s|s
    · exact strip_obstruction ⟨s,b⟩ p q (abs_of_nonneg a).le (by rwa [mul_comm]) h
    · have g : r*(63/64) ≤ R := by
        rcases d with e|e
        · rwa [le_antisymm e s]
        · exact e
      exact strip_obstruction ⟨le_rfl,by norm_num⟩ p q
        (by rwa [abs_of_nonneg a]) (by rwa [mul_comm]) h
  exact ⟨⟨fun e => neg (tree_to_mixture e),pos⟩,⟨neg,fun e => tree_to_mixture (pos e)⟩⟩

end ParityNoise

end
