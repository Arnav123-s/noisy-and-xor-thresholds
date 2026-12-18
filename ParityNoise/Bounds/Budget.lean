import ParityNoise.Model.Profile

/-! Summed coordinate oscillations. The allowance drops when a signal is
near a deterministic endpoint. This makes the allowance closed under XOR
even when the XOR gain is very close to one. -/
noncomputable section
namespace ParityNoise

variable {n : ℕ} {v w : Signal n} {c d : Fin n → ℝ} {K L x y a u : ℝ}

def Controls (c : Fin n → ℝ) (v : Signal n) :=
  (∀ i, 0 ≤ c i) ∧
  ∀ (i : Fin n) (p q : Bits n), (∀ j, j ≠ i → p j = q j) → |v p - v q| ≤ c i

def Cost (K : ℝ) (v : Signal n) :=
  ∃ c, Controls c v ∧ ∑ i, c i ≤ K

def Budget (u K : ℝ) (v : Signal n) :=
  ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ (∀ p, |v p| ≤ x) ∧ Cost (K*(1-u*x)) v

lemma Cost.grow (h : Cost K v) (e : K ≤ L) : Cost L v := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,h.trans e⟩

lemma Cost.zero (hp : 0 ≤ K) (b : ℝ) : Cost K (fun _ : Bits n => b) :=
  ⟨fun _ => 0, ⟨fun _ => le_rfl, by simp⟩, by simpa using hp⟩

lemma Cost.bit (i : Fin n) : Cost 2 (fun p : Bits n => spin (p i)) := by
  refine ⟨fun j => if i = j then 2 else 0, ⟨?_,?_⟩, ?_⟩
  · intro j
    dsimp only
    split <;> norm_num
  · intro j p q h
    dsimp only
    by_cases e : i = j
    · rw [if_pos e]
      exact (abs_sub _ _).trans (by norm_num)
    · rw [if_neg e,h i e,sub_self,abs_zero]
  · simp

lemma Controls.prod (f : Controls c v) (g : Controls d w)
    (m : ∀ p, |v p| ≤ x) (l : ∀ p, |w p| ≤ y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : |a| ≤ u) :
    Controls (fun i => u*(y*c i+x*d i)) (fun p => a*(v p*w p)) := by
  have up := (abs_nonneg a).trans ha
  refine ⟨fun i => mul_nonneg up (add_nonneg (mul_nonneg hy (f.1 i))
    (mul_nonneg hx (g.1 i))), ?_⟩
  intro i p q e
  rw [← mul_sub,show v p*w p - v q*w q =
    w p*(v p-v q)+v q*(w p-w q) by ring]
  exact abs_prod ha ((abs_add_le _ _).trans (add_le_add
    (abs_prod (l p) (f.2 i p q e)) (abs_prod (m q) (g.2 i p q e))))

lemma Cost.prod (f : Cost K v) (g : Cost L w) (m : ∀ p, |v p| ≤ x)
    (l : ∀ p, |w p| ≤ y) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : |a| ≤ u) :
    Cost (u*(y*K+x*L)) (fun p => a*(v p*w p)) := by
  obtain ⟨c,hc,hk⟩ := f
  obtain ⟨d,hd,hl⟩ := g
  refine ⟨_,hc.prod hd m l hx hy ha,?_⟩
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hk hy) (mul_le_mul_of_nonneg_left hl hx))
    ((abs_nonneg a).trans ha)

lemma Budget.parity (f : Budget u K v) (g : Budget u K w)
    (hk : 0 ≤ K) (hu : u ≤ 1) (ha : |a| ≤ u) :
    Budget u K (fun p => a*(v p*w p)) := by
  obtain ⟨x,hx,x1,m,hf⟩ := f
  obtain ⟨y,hy,y1,l,hg⟩ := g
  have up := (abs_nonneg a).trans ha
  have one := mul_le_one₀ hu (mul_nonneg hx hy) (mul_le_one₀ x1 hy y1)
  refine ⟨u*(x*y),by positivity,one,fun p => abs_prod ha (abs_prod (m p) (l p)),?_⟩
  apply (hf.prod hg m l hx hy ha).grow
  have q := mul_nonneg (sub_nonneg.mpr (mul_le_one₀ hu hx x1))
    (sub_nonneg.mpr (mul_le_one₀ hu hy y1))
  nlinarith only [mul_nonneg hk q]

lemma Budget.grow (f : Budget u K v) (hu : u ≤ 1) (hk : K ≤ L) : Budget u L v := by
  obtain ⟨x,p,q,e,g⟩ := f
  exact ⟨x,p,q,e,g.grow (mul_le_mul_of_nonneg_right hk
    (sub_nonneg.mpr (mul_le_one₀ hu p q)))⟩

lemma Budget.forget (f : Budget u K v) (hu : 0 ≤ u) (hk : 0 ≤ K) :
    (∀ p, |v p| ≤ 1) ∧ Cost K v := by
  obtain ⟨x,p,q,e,g⟩ := f
  exact ⟨fun i => (e i).trans q, g.grow
    (mul_le_of_le_one_right hk (by linarith [mul_nonneg hu p]))⟩

end ParityNoise

end

/-! Uniform oscillation budget for a cut. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {u K a : ℝ} {v w : Signal n}

def allowance (u : ℝ) : ℕ → ℝ
  | 0 => 2/(1-u)
  | k+1 => 2*allowance u k/(1-u)

lemma allowance_pos (h : u < 1) (k : ℕ) : 0 < allowance u k := by
  have p := sub_pos.mpr h
  induction k with
  | zero => rw [allowance]; positivity
  | succ k ih => rw [allowance]; positivity

lemma allowance_step (l : 0 ≤ u) (h : u < 1) (k : ℕ) :
    allowance u k ≤ allowance u (k+1) := by
  rw [allowance, le_div_iff₀ (sub_pos.mpr h)]
  have p := allowance_pos h k
  nlinarith

lemma allowance_min (l : 0 ≤ u) (h : u < 1) (k : ℕ) :
    2 ≤ allowance u k * (1-u) := by
  induction k with
  | zero =>
    rw [allowance, div_mul_cancel₀ _ (sub_pos.mpr h).ne']
  | succ k ih =>
    exact ih.trans (mul_le_mul_of_nonneg_right (allowance_step l h k) (sub_nonneg.mpr h.le))

lemma Cost.meet (f : Cost K v) (g : Cost K w)
    (m : ∀ p, |v p| ≤ 1) (l : ∀ p, |w p| ≤ 1) (ha : |a| ≤ 1) :
    Cost (2*K) (fun p => both a (v p) (w p)) := by
  obtain ⟨c,hc,k⟩ := f
  obtain ⟨d,hd,j⟩ := g
  refine ⟨fun i => c i+d i,⟨fun i => add_nonneg (hc.1 i) (hd.1 i),?_⟩,?_⟩
  · intro i p q h
    have pe : |(1-w p)/2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp (l p)).1,(abs_le.mp (l p)).2]
    have qe : |(1-v q)/2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp (m q)).1,(abs_le.mp (m q)).2]
    dsimp only
    rw [show both a (v p) (w p)-both a (v q) (w q) =
      a*((1-w p)/2*(v p-v q)+(1-v q)/2*(w p-w q)) by unfold both; ring]
    exact abs_prod₁ ha ((abs_add_le _ _).trans (add_le_add
      (abs_prod₁ pe (hc.2 i p q h)) (abs_prod₁ qe (hd.2 i p q h))))
  · rw [Finset.sum_add_distrib]
    linarith

lemma Budget.meet {k : ℕ} (lo : 0 ≤ u) (hi : u < 1) (ha : |a| ≤ 1)
    (p : Budget u (allowance u k) v) (q : Budget u (allowance u k) w) :
    Budget u (allowance u (k+1)) (fun x => both a (v x) (w x)) := by
  obtain ⟨m,f⟩ := p.forget lo (allowance_pos hi k).le
  obtain ⟨l,g⟩ := q.forget lo (allowance_pos hi k).le
  refine ⟨1,zero_le_one,le_rfl,fun x => (both_bound (m x) (l x)).trans ha,?_⟩
  rw [allowance,mul_one,div_mul_cancel₀ _ (sub_pos.mpr hi).ne']
  exact f.meet g m l ha

lemma Budget.constant (p : 0 ≤ K) (h : u ≤ 1) (b : ℝ) (v : |b| ≤ 1) :
    Budget u K (fun _ : Bits n => b) := by
  refine ⟨1,zero_le_one,le_rfl,fun _ => v,?_⟩
  exact Cost.zero (mul_nonneg p (by linarith)) _

lemma Formula.cut_budget {p : Formula n} (lo : 0 ≤ u) (hi : u < 1)
    (hp : p.Legal (broad u)) (k : ℕ) : Budget u (allowance u k) (p.cut k 0) := by
  induction p generalizing k with
  | bit i =>
    refine ⟨1,zero_le_one,le_rfl,fun x => (spin_abs _).le,?_⟩
    rw [mul_one]
    exact (Cost.bit i).grow (allowance_min lo hi k)
  | lit b => exact Budget.constant (allowance_pos hi k).le hi.le _ (spin_abs b).le
  | node op a f g ih jh =>
    obtain ⟨ha,hf,hg⟩ := hp
    have hb := broad_bound hi.le op a ha
    cases op with
    | meet =>
      cases k with
      | zero =>
        rw [show (node .meet a f g).cut 0 0 = fun _ => 0 by
          funext x; rw [cut_meet_zero,zero_mul]]
        exact Budget.constant (allowance_pos hi 0).le hi.le _ (by norm_num)
      | succ k => exact Budget.meet lo hi hb (ih hf k) (jh hg k)
    | parity =>
      by_cases h : f.flat = true ∨ g.flat = true
      · rw [show (node .parity a f g).cut k 0 =
          (fun x => a*(f.cut k 0 x*g.cut k 0 x)) from
          funext (fun x => cut_free f g a 0 k x h)]
        exact (ih hf k).parity (jh hg k) (allowance_pos hi k).le hi.le ha
      push_neg at h
      have l := Bool.eq_false_iff.mpr h.1
      have r := Bool.eq_false_iff.mpr h.2
      cases k with
      | zero =>
        rw [show (node .parity a f g).cut 0 0 = fun _ => 0 by
          funext x; rw [cut_parity_zero _ _ _ _ _ l r,zero_mul]]
        exact Budget.constant (allowance_pos hi 0).le hi.le _ (by norm_num)
      | succ k =>
        have z := (ih hf k).parity (jh hg k) (allowance_pos hi k).le hi.le
          (show |a| ≤ u from ha)
        rw [show (node .parity a f g).cut (k+1) 0 =
            (fun x => a*(f.cut k 0 x*g.cut k 0 x)) from
          funext (fun x => cut_parity f g a 0 k x l r)]
        exact z.grow hi.le (allowance_step lo hi k)

end ParityNoise

end

/-! Local comparison of two experiments. x is their midpoint, d the signed
half-difference. A single comparison is small, the experiments need not be. -/
noncomputable section
namespace ParityNoise

def step (h : ℝ) := h*(1-h^2/1000)

structure Small (h : ℝ) : Prop where
  lo : 0 ≤ h
  hi : h ≤ 1/1000

structure Band (h x d : ℝ) : Prop where
  core : |x| ≤ R
  width : |d| ≤ h*W x

variable {h x d y e a u : ℝ}

lemma Small.unit (s : Small h) : h ≤ 1 := by linarith [s.hi]

lemma Small.square (s : Small h) : h^2 ≤ 1/1000000 := by
  have w := pow_le_pow_left₀ s.lo s.hi 2
  norm_num at w
  exact w

lemma Small.next (s : Small h) : Small (step h) := by
  have h1 : 0 ≤ 1-h^2/1000 := by linarith [s.square]
  exact ⟨mul_nonneg s.lo h1,
    (mul_le_of_le_one_right s.lo (by nlinarith : 1-h^2/1000 ≤ 1)).trans s.hi⟩

lemma Small.finish (s : Small h) (x : ℝ) :
    h * (W x - h^2/1000) ≤ step h * W x := by
  unfold step
  nlinarith only [mul_nonneg (mul_nonneg s.lo (sq_nonneg h)) (sub_nonneg.mpr (W_ceiling x))]

lemma Band.bound (c : Band h x d) : |x| ≤ 1 := c.core.trans R_lt.le

lemma Band.narrow (c : Band h x d) (s : Small h) : |d| ≤ h :=
  c.width.trans (mul_le_of_le_one_right s.lo (W_ceiling _))

lemma Band.scale (c : Band h x d) (s : Small h) (ha : |a| ≤ 1) :
    Band h (a*x) (a*d) :=
  ⟨abs_prod₁ ha c.core, (abs_prod₁ ha c.width).trans
    (mul_le_mul_of_nonneg_left (W_shrink ha) s.lo)⟩

lemma Band.from_loose (p : 0 ≤ h) (hx : |x| ≤ R) (hd : |d| ≤ h/4) :
    Band h x d :=
  ⟨hx, hd.trans (by linarith only [mul_le_mul_of_nonneg_left (W_lower hx) p])⟩

lemma Band.fixed (p : 0 ≤ h) (hx : |x| ≤ R) : Band h x 0 :=
  Band.from_loose p hx (by rw [abs_zero]; linarith)

lemma Band.ends (c : Band h x d) (s : Small h) : |x+d| ≤ 1 ∧ |x-d| ≤ 1 := by
  have b : |x|+|d| ≤ 1 := by linarith only [c.core,R_hi,c.narrow s,s.hi]
  exact ⟨(abs_add_le _ _).trans b, (abs_sub _ _).trans b⟩

lemma half_bound {a b k : ℝ} (ha : |a| ≤ k) (hb : |b| ≤ k) : |(a+b)/2| ≤ k := by
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

lemma Band.meet_mid (c : Band h x d) (f : Band h y e) (s : Small h) :
    |both R x y - R*d*e/2| ≤ R := by
  have one : |both R (x+d) (y+e)| ≤ R := by
    simpa only [abs_of_pos R_pos] using
      (both_bound (r:=R) (c.ends s).1 (f.ends s).1)
  have two : |both R (x-d) (y-e)| ≤ R := by
    simpa only [abs_of_pos R_pos] using
      (both_bound (r:=R) (c.ends s).2 (f.ends s).2)
  rw [show both R x y - R*d*e/2 =
      (both R (x+d) (y+e) + both R (x-d) (y-e))/2 by unfold both; ring]
  exact half_bound one two

lemma Band.parity_mid (c : Band h x d) (f : Band h y e) (s : Small h) :
    |x*y+d*e| ≤ R := by
  have p := abs_prod c.core f.core
  have q := abs_prod (c.narrow s) (f.narrow s)
  refine (abs_add_le _ _).trans ?_
  nlinarith only [p,q,s.square,R_lo,R_hi, mul_le_mul R_hi R_hi R_pos.le (by norm_num)]

lemma shrink_of_gain (ha : |a| ≤ R) : |a/R| ≤ 1 := by
  rw [abs_div, abs_of_pos R_pos]
  exact (div_le_one R_pos).mpr ha

end ParityNoise

end

/-! Explicit comparison radius. Its decay is uniform over formulas of arbitrary size. -/
noncomputable section
namespace ParityNoise

def radius : ℕ → ℝ
  | 0 => 1/1000
  | k+1 => step (radius k)

lemma radius_small (k : ℕ) : Small (radius k) := by
  induction k with
  | zero => rw [radius]; exact ⟨by norm_num,le_rfl⟩
  | succ k ih => exact ih.next

lemma rate (k : ℕ) : (1000000+(k:ℝ)/1000)*radius k^2 ≤ 1 := by
  induction k with
  | zero => norm_num [radius]
  | succ k ih =>
    let t := radius k ^ 2 / 1000
    let a := 1000000+(k:ℝ)/1000
    have t0 : 0 ≤ t := by unfold t; positivity
    have t1 : t ≤ 1 := by unfold t; linarith [(radius_small k).square]
    have h : (1-t)^2 ≤ 1-t := by nlinarith
    have j : a*radius k^2 + t ≤ 1+t := by unfold a; linarith only [ih]
    have hp : 0 ≤ a*radius k^2 + t := by unfold a; positivity
    have b := mul_le_mul h j hp (by linarith)
    rw [Nat.cast_succ, radius, step]
    change (1000000+((k:ℝ)+1)/1000)*(radius k*(1-t))^2 ≤ 1
    calc
      _ = (1-t)^2 * (a*radius k^2 + t) := by unfold a t; ring
      _ ≤ (1-t)*(1+t) := b
      _ ≤ 1 := by nlinarith

def errorAt (k : ℕ) := 4000 * radius k

lemma error_nonneg (k : ℕ) : 0 ≤ errorAt k :=
  mul_nonneg (by norm_num) (radius_small k).lo

lemma error_small {u : ℝ} (hu : 0 < u) : ∃ k, errorAt k < u := by
  obtain ⟨k,hk⟩ := exists_nat_gt (16000000000 / u^2)
  refine ⟨k,?_⟩
  rw [div_lt_iff₀ (by positivity)] at hk
  by_contra! h
  unfold errorAt at h
  have s := pow_le_pow_left₀ hu.le h 2
  have t := mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) k)
  nlinarith only [hk,t,rate k,sq_nonneg (radius k)]

end ParityNoise

end
