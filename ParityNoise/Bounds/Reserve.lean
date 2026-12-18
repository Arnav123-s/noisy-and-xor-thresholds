import ParityNoise.Banks.Forests
import ParityNoise.Banks.RoundArity
import ParityNoise.Banks.RoundCollapse
import ParityNoise.Bounds.Collapse
import ParityNoise.Bounds.Transport
import ParityNoise.Bounds.Splitting

/-! Fractional certificates at one fixed base assignment. A single
nonnegative vector must pay for all simultaneous changes of labels. -/
noncomputable section
namespace ParityNoise
variable {n m : ℕ} {v w : Signal n} {K L p q : ℝ} {x y : Bits n}

def Fees (c : Fin n → ℝ) (K : ℝ) := (∀ i, 0 ≤ c i) ∧ ∑ i, c i ≤ K

lemma gap_nonneg (a b : Bool) : 0 ≤ gapBit a b := by
  unfold gapBit
  split <;> norm_num

lemma Fees.nonneg {c : Fin n → ℝ} (h : Fees c K) (x y : Bits n) : 0 ≤ charge c x y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h.1 i) (gap_nonneg _ _)

lemma Fees.mix {c d : Fin n → ℝ} (h : Fees c K) (g : Fees d L) (a : 0 ≤ p) (b : 0 ≤ q) :
    Fees (fun i => p*c i+q*d i) (p*K+q*L) := by
  refine ⟨fun i => add_nonneg (mul_nonneg a (h.1 i)) (mul_nonneg b (g.1 i)),?_⟩
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left h.2 a) (mul_le_mul_of_nonneg_left g.2 b)

lemma charge_add (c d : Fin n → ℝ) (p q : ℝ) (x y : Bits n) :
    charge (fun i => p*c i+q*d i) x y = p*charge c x y + q*charge d x y := by
  simp only [charge,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

lemma charge_mul (c : Fin n → ℝ) (p : ℝ) (x y : Bits n) :
    charge (fun i => p*c i) x y = p*charge c x y := by
  simp only [charge,mul_assoc,Finset.mul_sum]

lemma Controls.all_changes {c : Fin n → ℝ} (h : Controls c v) (x y : Bits n) :
    |v x-v y| ≤ 2*charge c x y := by
  have a := cube_change h (a:=fun i => spin (x i)) (b:=fun i => spin (y i))
    (fun i => (spin_abs _).le) (fun i => (spin_abs _).le)
  rw [cube_point,cube_point] at a
  apply a.trans
  rw [charge,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  dsimp only
  cases x i <;> cases y i <;> norm_num [gapBit] <;> linarith

lemma LocalCost.join (a : 0 ≤ p) (b : p ≤ 1)
    (hv : LocalCost K v x) (hw : LocalCost K w x) : LocalCost K (mix p v w) x := by
  obtain ⟨c,hc,k,f⟩ := hv
  obtain ⟨d,hd,l,g⟩ := hw
  have e : Fees c K := ⟨hc,k⟩
  have t := e.mix (d:=d) (L:=K) ⟨hd,l⟩ a (sub_nonneg.mpr b)
  refine ⟨_,t.1,t.2.trans (by linarith),?_⟩
  intro y
  rw [charge_add,mix,mix]
  rw [show p*v x+(1-p)*w x-(p*v y+(1-p)*w y) =
    p*(v x-v y)+(1-p)*(w x-w y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg (sub_nonneg.mpr b)]
  exact add_le_add (mul_le_mul_of_nonneg_left (f y) a)
    (mul_le_mul_of_nonneg_left (g y) (sub_nonneg.mpr b))

lemma Hull.localize {S : Signal n → Prop} (h : Hull S v)
    (e : ∀ f, S f → LocalCost K f x) : LocalCost K v x := by
  induction h with
  | point p => exact e _ p
  | join a b _ _ ih jh => exact LocalCost.join a b ih jh

end ParityNoise

end

/-! One certificate can control every charged truncation at once. This
detects large changes without assuming a Taylor bound beyond its radius. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {p u a b r s t v : ℝ} {f g : Formula n}
    {c d : Means n} {x : Bits n}

def Discount (p : ℝ) (f : Formula n) (x : Bits n) (c : Means n) : Prop :=
  ∀ (k : ℕ) (y : Bits n), p^(k+1) * |f.cut k 0 x - f.cut k 0 y| ≤ charge c x y

def AtFlat (p : ℝ) (f : Formula n) (x : Bits n) (c : Means n) : Prop :=
  Discount p f x c ∧ ∀ y, |f.eval x - f.eval y| ≤ charge c x y

structure Rates (p u : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1/1000
  lo : 0 ≤ u
  reserve : u+p ≤ 1

lemma Rates.hi (h : Rates p u) : u < 1 := by linarith [h.pos,h.reserve]
lemma Rates.one (h : Rates p u) : p ≤ 1 := by linarith [h.small]

lemma Rates.cut_le (h : Rates p u) (l : f.Legal (broad u)) (k : ℕ) (x : Bits n) :
    |f.cut k 0 x| ≤ 1 :=
  ((f.cut_budget h.lo h.hi l k).forget h.lo (allowance_pos h.hi k).le).1 x

lemma Discount.at_flat (h : Rates p u) (a : f.flat = true)
    (e : ∀ y, |f.eval x - f.eval y| ≤ charge c x y) : AtFlat p f x c := by
  refine ⟨?_,e⟩
  intro k y
  rw [Formula.cut_flat a,Formula.cut_flat a]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h.pos.le h.one)).trans (e y)

lemma flat_charge (h : Rates p u) (l : f.Legal (broad u)) (a : f.flat = true)
    (x : Bits n) :
    ∃ c, Fees c (2*allowance u 0) ∧ AtFlat p f x c := by
  obtain ⟨z,g,k⟩ := ((f.cut_budget h.lo h.hi l 0).forget h.lo (allowance_pos h.hi 0).le).2
  refine ⟨fun i => 2*z i,⟨fun i => mul_nonneg (by norm_num) (g.1 i),?_⟩,?_⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left k (by norm_num)
  · apply Discount.at_flat h a
    intro y
    rw [charge_mul]
    simpa only [Formula.cut_flat a] using g.all_changes x y

lemma binary_unit (op : Kind) (h : |a| ≤ 1) (l : |r| ≤ 1) (q : |v| ≤ 1) :
    |op.val a a r s - op.val a a t v| ≤ |r-t| + |s-v| := by
  cases op with
  | meet =>
    have lr : |(1-r)/2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp l).1,(abs_le.mp l).2]
    have lv : |(1-v)/2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp q).1,(abs_le.mp q).2]
    rw [Kind.val,show both a r s - both a t v =
      a*((1-v)/2*(r-t)+(1-r)/2*(s-v)) by unfold both; ring]
    exact abs_prod₁ h ((abs_add_le _ _).trans (add_le_add
      (abs_prod₁ lv le_rfl) (abs_prod₁ lr le_rfl)))
  | parity =>
    change |a*(r*s)-a*(t*v)| ≤ _
    rw [← mul_sub,show r*s-t*v=v*(r-t)+r*(s-v) by ring]
    exact abs_prod₁ h ((abs_add_le _ _).trans (add_le_add
      (abs_prod₁ q le_rfl) (abs_prod₁ l le_rfl)))

lemma parity_unit (h : |a| ≤ u) (l : |r| ≤ 1) (q : |v| ≤ 1) :
    |a*(r*s)-a*(t*v)| ≤ u*(|r-t| + |s-v|) := by
  rw [← mul_sub,show r*s-t*v=v*(r-t)+r*(s-v) by ring]
  exact abs_prod h ((abs_add_le _ _).trans (add_le_add
    (abs_prod₁ q le_rfl) (abs_prod₁ l le_rfl)))

lemma Discount.nn (h : Discount p f x c) (a : 0 ≤ p) (y : Bits n) : 0 ≤ charge c x y :=
  (mul_nonneg (pow_nonneg a _) (abs_nonneg _)).trans (h 0 y)

lemma Discount.branch (h : Rates p u) {op : Kind} (l : f.Legal (broad u))
    (q : g.Legal (broad u)) {j : ℝ} (bj : |j| ≤ 1)
    (eq : op = .meet ∨ (f.flat = false ∧ g.flat = false))
    (ha : p ≤ a) (hb : p ≤ b)
    (F : Discount p f x c) (G : Discount p g x d) :
    Discount p (.node op j f g) x (fun i => a*c i + b*d i) := by
  intro k y
  rw [charge_add]
  have e := F.nn h.pos.le y
  have w := G.nn h.pos.le y
  have ap := h.pos.le.trans ha
  have bp := h.pos.le.trans hb
  cases k with
  | zero =>
    have z (z : Bits n) : (Formula.node op j f g).cut 0 0 z = 0 := by
      cases op with
      | meet => rw [Formula.cut_meet_zero,zero_mul]
      | parity =>
        obtain ⟨m,n⟩ := eq.resolve_left (by simp)
        rw [Formula.cut_parity_zero _ _ _ _ _ m n,zero_mul]
    rw [z,z,sub_self,abs_zero,mul_zero]
    exact add_nonneg (mul_nonneg ap e) (mul_nonneg bp w)
  | succ k =>
    have z (z : Bits n) : (Formula.node op j f g).cut (k+1) 0 z =
        op.val j j (f.cut k 0 z) (g.cut k 0 z) := by
      cases op with
      | meet => rfl
      | parity =>
        obtain ⟨m,n⟩ := eq.resolve_left (by simp)
        exact Formula.cut_parity _ _ _ _ _ _ m n
    rw [z,z]
    apply (mul_le_mul_of_nonneg_left (binary_unit op bj (h.cut_le l k x)
      (h.cut_le q k y)) (pow_nonneg h.pos.le _)).trans
    rw [pow_succ' p (k+1)]
    linarith only [mul_le_mul_of_nonneg_left (F k y) h.pos.le,
      mul_le_mul_of_nonneg_left (G k y) h.pos.le,mul_le_mul_of_nonneg_right ha e,
      mul_le_mul_of_nonneg_right hb w]

end ParityNoise

end

/-! At a parity with a flat child, transmit a fraction u of the
certificate to the other child. This matches the gain of the long chain. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {p u a b j : ℝ} {f g : Formula n} {c d : Means n} {x : Bits n}

lemma free_charge {P Q C D : ℝ} (h : Rates p u) (k : ℕ)
    (la : p ≤ a) (lb : u ≤ b) (m : P ≤ C) (e : p^(k+1)*Q ≤ D)
    (cn : 0 ≤ C) (dn : 0 ≤ D) :
    p^(k+1) * (u*(P+Q)) ≤ a*C + b*D := by
  have w : p^(k+1)*u ≤ a := by
    rw [pow_succ,mul_comm (p^k),mul_assoc]
    exact (mul_le_of_le_one_right h.pos.le
      (mul_le_one₀ (pow_le_one₀ h.pos.le h.one) h.lo h.hi.le)).trans la
  have pp : 0 ≤ p^(k+1)*u := mul_nonneg (pow_nonneg h.pos.le _) h.lo
  linarith only [mul_le_mul_of_nonneg_left m pp,mul_le_mul_of_nonneg_right w cn,
    mul_le_mul_of_nonneg_left e h.lo,mul_le_mul_of_nonneg_right lb dn]

lemma Discount.left (h : Rates p u) (l : f.Legal (broad u))
    (q : g.Legal (broad u)) (hj : |j| ≤ u) (e : f.flat = true)
    (ha : p ≤ a) (hb : u ≤ b) (F : AtFlat p f x c) (G : Discount p g x d) :
    Discount p (.node .parity j f g) x (fun i => a*c i + b*d i) := by
  intro k y
  rw [charge_add,Formula.cut_free _ _ _ _ _ _ (.inl e),Formula.cut_free _ _ _ _ _ _ (.inl e)]
  apply (mul_le_mul_of_nonneg_left (parity_unit hj (h.cut_le l k x) (h.cut_le q k y))
    (pow_nonneg h.pos.le _)).trans
  rw [Formula.cut_flat e,Formula.cut_flat e]
  exact free_charge h k ha hb (F.2 y) (G k y) (F.1.nn h.pos.le y) (G.nn h.pos.le y)

lemma Discount.right (h : Rates p u) (l : f.Legal (broad u))
    (q : g.Legal (broad u)) (hj : |j| ≤ u) (e : g.flat = true)
    (ha : u ≤ a) (hb : p ≤ b) (F : Discount p f x c) (G : AtFlat p g x d) :
    Discount p (.node .parity j f g) x (fun i => a*c i + b*d i) := by
  intro k y
  rw [charge_add,Formula.cut_free _ _ _ _ _ _ (.inr e),Formula.cut_free _ _ _ _ _ _ (.inr e)]
  apply (mul_le_mul_of_nonneg_left (parity_unit hj (h.cut_le l k x) (h.cut_le q k y))
    (pow_nonneg h.pos.le _)).trans
  rw [Formula.cut_flat e,Formula.cut_flat e,add_comm (|_|),add_comm (a*_)]
  exact free_charge h k hb ha (G.2 y) (F k y) (G.1.nn h.pos.le y) (F.nn h.pos.le y)

theorem charge_radius (h : Rates p u) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n (f : Formula n) (x y : Bits n) (c : Means n),
    f.Legal (broad u) → Discount p f x c → charge c x y ≤ ρ → |f.eval x - f.eval y| ≤ tiny/2 := by
  have t := tiny_pos
  obtain ⟨k,a⟩ := error_small (show 0 < tiny/8 by positivity)
  have pp : 0 < p^(k+1) := pow_pos h.pos _
  refine ⟨p^(k+1)*(tiny/4),by positivity,?_⟩
  intro n f x y c l d e
  have b := le_of_mul_le_mul_left ((d k y).trans e) pp
  have w := Formula.cut_error (l.widen (broad_one h.hi.le)) k
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp b,abs_le.mp (w x),abs_le.mp (w y),a]

end ParityNoise

end

/-! Give every small-weight gate branch a positive minimum payment.
The same assignment-dependent coefficients pay for the truncated trees
and for the full finite changes. -/
noncomputable section
namespace ParityNoise

structure Setup (p u K : ℝ) : Prop extends Rates p u where
  scale : 1 ≤ K
  basic : surcharge ≤ K*p
  detect : ∀ n (f : Formula n) (x y : Bits n) (c : Means n),
    f.Legal (broad u) → Discount p f x c →
    |f.eval x - f.eval y| ≤ tiny/2 ∨ liftCost 4 ≤ K*p*charge c x y

structure Interior (p K : ℝ) {n : ℕ} (f : Formula n) (x : Bits n) (c : Means n) : Prop where
  disc : Discount p f x c
  core : ∀ z, |f.eval z| ≤ R
  pay : ∀ y, fare (f.eval x) (f.eval y) ≤ K*charge c x y

variable {p u K a b r s : ℝ} {n : ℕ} {x : Bits n} {f g : Formula n} {c d : Means n}

lemma setup_exists (l : 0 ≤ u) (e : u < 1) : ∃ p K, Setup p u K := by
  let p := min (1/1000) (1-u)
  have h : Rates p u := ⟨lt_min (by norm_num) (by linarith),min_le_left _ _,l,
    by linarith [show p ≤ 1-u from min_le_right _ _]⟩
  obtain ⟨ρ,t,w⟩ := charge_radius h
  let K := max 1 (max (surcharge/p) ((liftCost 4/ρ)/p))
  have j := h.pos
  have b : surcharge ≤ K*p :=
    (div_le_iff₀ j).mp ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨p,K,h,le_max_left _ _,b,?_⟩
  intro n f x y c hf hc
  rcases le_total (charge c x y) ρ with v|v
  · exact .inl (w n f x y c hf hc v)
  · right
    have g : liftCost 4/ρ/p ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have kp := surcharge_pos.le.trans b
    exact ((div_le_iff₀ t).mp ((div_le_iff₀ j).mp g)).trans
      (mul_le_mul_of_nonneg_left v kp)

lemma Setup.kn (h : Setup p u K) : 0 ≤ K := by linarith [h.scale]

lemma Fees.split {L : ℝ} (h : Fees c L) (k : Fees d L)
    (la : 0 ≤ a) (lb : 0 ≤ b) (s : a+b ≤ 1) :
    Fees (fun i => a*c i+b*d i) L := by
  have n : 0 ≤ L := (Finset.sum_nonneg (fun i _ => h.1 i)).trans h.2
  have w := h.mix k la lb
  exact ⟨w.1,w.2.trans (by rw [← add_mul]; exact mul_le_of_le_one_left n s)⟩

lemma Interior.dichotomy (h : Setup p u K) (l : f.Legal (broad u))
    (F : Interior p K f x c) (y : Bits n) :
    travel (f.eval x) (f.eval y) ≤ tiny ∨ liftCost 4 ≤ K*p*charge c x y :=
  (h.detect n f x y c l F.disc).imp_left (travel_small (F.core _) (F.core _))

lemma joint_pay (h : Setup p u K) (l : f.Legal (broad u)) (q : g.Legal (broad u))
    (F : Interior p K f x c) (G : Interior p K g x d)
    (ha : p ≤ a) (hb : p ≤ b) (y : Bits n) (i : |r| ≤ R) (j : |s| ≤ R)
    (small : travel (f.eval x) (f.eval y) ≤ tiny → travel (g.eval x) (g.eval y) ≤ tiny →
      fare r s ≤ a*fare (f.eval x) (f.eval y) + b*fare (g.eval x) (g.eval y)) :
    fare r s ≤ K*charge (fun i => a*c i+b*d i) x y := by
  have an := h.pos.le.trans ha
  have bn := h.pos.le.trans hb
  have cn := F.disc.nn h.pos.le y
  have dn := G.disc.nn h.pos.le y
  rw [charge_add]
  rcases Interior.dichotomy h l F y with t|t
  · rcases Interior.dichotomy h q G y with z|z
    · apply (small t z).trans
      linarith only [mul_le_mul_of_nonneg_left (F.pay y) an,
        mul_le_mul_of_nonneg_left (G.pay y) bn]
    · apply (fare_bounds i j).2.trans
      linarith only [z,mul_nonneg h.kn (mul_nonneg an cn),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb dn) h.kn]
  · apply (fare_bounds i j).2.trans
    linarith only [t,mul_nonneg h.kn (mul_nonneg bn dn),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha cn) h.kn]

end ParityNoise

end
