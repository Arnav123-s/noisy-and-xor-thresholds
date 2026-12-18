import ParityNoise.Banks.Forests
import ParityNoise.Wires.Separation
import ParityNoise.Model.Profile
import ParityNoise.Bounds.Collapse
import ParityNoise.Wires.Fanout

/-! Conditioning on an entire bank gives a sup-norm contraction. A parity
test of the outputs reduces to an actual tree because each surviving bit
is needed exactly once. -/
noncomputable section
namespace ParityNoise
variable {n m : ℕ} {x u v a b d p : ℝ}

lemma avg_diff (hx : |x| ≤ 1) (h : |u-v| ≤ d) (k : |a-b| ≤ d) :
    |avg x u a-avg x v b| ≤ d := by
  rw [abs_le] at hx h k ⊢
  have f : 0 ≤ 1+x := by linarith
  have g : 0 ≤ 1-x := by linarith
  unfold avg
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h.1 f,mul_le_mul_of_nonneg_left k.1 g]
  · nlinarith only [mul_le_mul_of_nonneg_left h.2 f,mul_le_mul_of_nonneg_left k.2 g]

lemma cube_scale (A : ℝ) (a : Means m) (f : Signal m) :
    cube m a (fun y => A*f y) = A*cube m a f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have s (i : Bool) : slice (fun y => A*f y) i = fun y => A*slice f i y := rfl
    simp only [cube,s,ih]
    unfold avg
    ring

lemma cube_mix (a : Means m) (p : ℝ) (f g : Signal m) :
    cube m a (mix p f g) = p*cube m a f + (1-p)*cube m a g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have s (i : Bool) : slice (mix p f g) i = mix p (slice f i) (slice g i) := rfl
    simp only [cube,s,ih]
    unfold avg
    ring

lemma cube_diff {a : Means m} (ha : ∀ i, |a i| ≤ 1)
    {f g : Signal m} (h : Within d f g) :
    |cube m a f-cube m a g| ≤ d := by
  induction m with
  | zero => exact h _
  | succ m ih =>
    rw [cube,cube]
    apply avg_diff (ha 0)
    · exact ih (fun i => ha i.succ) (fun y => h (Net.push false y))
    · exact ih (fun i => ha i.succ) (fun y => h (Net.push true y))

lemma cube_phase {f : Signal (m+1)} {g : Signal m} {b : Bool}
    (h : ∀ i y, f (Net.push i y) = phase b i * g y) (a : Means (m+1)) :
    cube (m+1) a f = (if b then a 0 else 1)*cube m (tailMean a) g := by
  have s (i : Bool) : slice f i = fun y => phase b i * g y := funext (h i)
  rw [cube,s,s,cube_scale,cube_scale]
  cases b <;> norm_num [phase,spin,avg] <;> ring

lemma gather_character (P : Fin m → Formula n)
    (h : ∀ i, (P i).Legal (broad 1)) {f : Signal m} (hf : Character m f) :
    Trees (broad 1) n (gather P f) := by
  induction m with
  | zero =>
    let y : Bits 0 := fun _ => false
    have z := character_abs hf y
    rcases eq_or_eq_neg_of_abs_eq z with a|a
    · exact ⟨.lit false,trivial,funext fun _ => a.symm⟩
    · exact ⟨.lit true,trivial,funext fun _ => a.symm⟩
  | succ m ih =>
    obtain ⟨b,g,hg,e⟩ := split_character hf
    obtain ⟨q,hq,l⟩ := ih (fun i => P i.succ) (fun i => h i.succ) hg
    cases b with
    | false =>
      refine ⟨q,hq,?_⟩
      funext x
      rw [l,gather,gather,cube_phase e]
      simp only [Bool.false_eq_true,if_false,one_mul]
      rfl
    | true =>
      refine ⟨.node .parity 1 (P 0) q,⟨abs_one.le,h 0,hq⟩,?_⟩
      funext x
      rw [Formula.eval,l]
      unfold gather
      rw [cube_phase e]
      simp only [if_true,Kind.val,one_mul]
      rfl

lemma gather_affine (P : Fin m → Formula n)
    (h : ∀ i, (P i).Legal (broad 1)) {f : Signal m} (hf : AffineHull m f) :
    Mixed (broad 1) n (gather P f) := by
  refine Hull.map (gather P) ?_ (fun _ z => .point (gather_character P h z)) hf
  intro p v w
  funext x
  exact cube_mix _ p v w

end ParityNoise

end

/-! Boundedly many rounds of arbitrary parallel, arbitrarily wide sharing
do not lift the formula obstruction. -/
noncomputable section
namespace ParityNoise
variable {m n k : ℕ} {v : Signal n} {G H : Basis} {u r t : ℝ}

lemma Rounds.widen (j : ∀ op a, G op a → H op a)
    (p : Rounds G k n v) : Rounds H k n v := by
  induction k generalizing n with
  | zero => exact mixed_widen j p
  | succ k ih =>
    rw [Rounds] at p ⊢
    refine Hull.mono ?_ p
    rintro _ ⟨m,b,f,hb,hf,rfl⟩
    exact ⟨m,b,f,fun i => (hb i).widen j,ih hf,rfl⟩

lemma cube_point (x : Bits m) (f : Signal m) :
    cube m (fun i => spin (x i)) f = f x := by
  induction m with
  | zero =>
    have e : (fun _ : Fin 0 => false) = x := Subsingleton.elim _ _
    rw [cube,e]
  | succ m ih =>
    let y : Bits m := fun i => x i.succ
    have t : tailMean (fun i => spin (x i)) = fun i => spin (y i) := rfl
    have r : Net.push (x 0) y = x := by
      funext i
      cases i using Fin.cases <;> simp [y]
    rw [cube,t,ih,ih]
    change expect (spin (x 0)) (fun b => f (Net.push b y)) = _
    rw [expect_point,r]

lemma Rounds.pad (d : ℕ) (h : Mixed G n v) : Rounds G d n v := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Rounds]
    exact Hull.point ⟨n,Formula.bit,v,fun _ => trivial,ih,funext fun x => (cube_point x v).symm⟩

private lemma scaled_join {A p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {v w : Signal n} (a : Scaled A v) (b : Scaled A w) : Scaled A (mix p v w) := by
  obtain ⟨i,hi,rfl⟩ := a
  obtain ⟨j,hj,rfl⟩ := b
  refine ⟨_,Hull.join hp hq hi hj,?_⟩
  funext x
  unfold mix
  ring

theorem round_approximation (d : ℕ) (hu : 0 < u) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n (v : Signal n), Rounds (broad 1) d n v →
      ∃ w, Scaled B w ∧ Within u v w := by
  induction d generalizing u with
  | zero =>
    obtain ⟨B,b,h⟩ := uniform_elimination hu
    refine ⟨B,b,?_⟩
    intro n v hv
    obtain ⟨z,hz,e⟩ := h n v hv
    exact ⟨_,⟨z,hz,rfl⟩,fun x => (e x).le⟩
  | succ d ih =>
    obtain ⟨A,a,h⟩ := ih (show 0 < u/2 by positivity)
    have p : 0 < A := by linarith
    obtain ⟨B,b,g⟩ := uniform_elimination (show 0 < u/2/A by positivity)
    refine ⟨A*B,one_le_mul_of_one_le_of_one_le a b,?_⟩
    intro n v hv
    rw [Rounds] at hv
    apply hull_approx _ (fun _ hp hq _ _ => scaled_join hp hq) hv
    rintro _ ⟨m,P,f,hP,hf,rfl⟩
    obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := h m f hf
    obtain ⟨j,hj,k⟩ := g n _ (gather_affine P hP hz)
    refine ⟨_,⟨j,hj,rfl⟩,?_⟩
    intro x
    have L : |gather P f x - A*gather P z x| ≤ u/2 := by
      have y := cube_diff (a:=fun i => (P i).eval x)
        (fun i => Formula.eval_bound (broad_bound le_rfl) (hP i) x) e
      rw [cube_scale] at y
      exact y
    have U := mul_le_mul_of_nonneg_left (k x).le p.le
    rw [mul_div_cancel₀ _ p.ne'] at U
    have J : |A*gather P z x-A*B*j x| ≤ u/2 := by
      rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos p]
      exact U
    have q := abs_add_le (gather P f x - A*gather P z x) (A*gather P z x-A*B*j x)
    rw [sub_add_sub_cancel] at q
    exact q.trans (by linarith only [L,J])

theorem fixed_round_elimination (d : ℕ) (F : Class)
    (h : Supports (Rounds (broad 1) d) F) : Supports AffineHull F := by
  obtain ⟨δ,p,h⟩ := h
  obtain ⟨B,b,w⟩ := round_approximation d (show 0 < δ/2 by positivity)
  have a : 0 < B := by linarith
  refine ⟨(δ-δ/2)/B,div_pos (by linarith) a,?_⟩
  intro n hn f hf
  obtain ⟨v,hv,m⟩ := h n hn f hf
  obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := w n v hv
  exact ⟨z,hz,Margin.unscale a (e.transfer m)⟩

theorem fixed_round_impossible (d : ℕ) : ¬ Reliable (Rounds (broad 1) d) := by
  rw [every_target]
  intro h
  exact affine_impossible ((every_target _).mpr (fixed_round_elimination d _ h))

theorem fixed_round_perfect (d : ℕ) (F : Class) (hr : |r| ≤ R) :
    Supports (Rounds (pair r 1) d) F ↔ Supports AffineHull F := by
  constructor
  · rintro ⟨δ,p,h⟩
    apply fixed_round_elimination d
    refine ⟨δ,p,?_⟩
    intro n hn f hf
    obtain ⟨v,g,m⟩ := h n hn f hf
    exact ⟨v,Rounds.widen (embed_pair hr abs_one.le) g,m⟩
  · rintro ⟨δ,p,h⟩
    refine ⟨δ,p,?_⟩
    intro n hn f hf
    obtain ⟨z,hz,m⟩ := h n hn f hf
    exact ⟨z,Rounds.pad d (hz.tree r),m⟩

end ParityNoise

end

/-! Unlimited rounds suffice with at most two uses of every computed output.
All nonconstant gate outputs travel through real gates. -/
noncomputable section
namespace ParityNoise
variable {r t ε τ : ℝ} {n : ℕ}

def FanTwo (r t : ℝ) (n : ℕ) (v : Signal n) :=
  ∃ p : Net n, p.ready ∧ p.eval r t = v

namespace Net

def buffered (p : Net n) : ℕ → Net n
  | 0 => p
  | k+1 => (p.buffered k).forkVote

lemma buffered_ready {p : Net n} (h : p.ready) (k : ℕ) : (p.buffered k).ready := by
  induction k with
  | zero => exact h
  | succ _ ih => exact fork_ready ih

lemma fork_margin (h : ForkRegion r t) {p : Net n} {g : Bits n → Bool} {b : ℝ}
    (e : 0 ≤ b) (w : Margin b g (p.eval r t)) (k : ℕ) :
    Margin (min (forkSize r t) ((1+forkSize r t)^k*b)) g ((p.buffered k).eval r t) := by
  intro x
  induction k with
  | zero => rw [pow_zero,one_mul,buffered]; exact (min_le_right _ _).trans (w x)
  | succ k ih =>
    have a : 0 ≤ (1+forkSize r t)^k*b := by have := h.size_pos; positivity
    have u : spin (g x)*(p.buffered k).eval r t x ≤ 1 :=
      (abs_le.mp (abs_prod₁ (spin_abs _).le (bounded h.region (p.buffered k) x))).2
    rw [buffered,buffered_response,fork_signed,pow_succ',mul_assoc]
    exact h.restore_step a ih u

lemma fork_restore (h : ForkRegion r t) {p : Net n} {f : Bits n → Bool} {b : ℝ}
    (a : p.ready) (e : 0 < b) (w : Margin b f (p.eval r t)) :
    ∃ c : Net n, c.ready ∧ Margin (forkSize r t) f (c.eval r t) := by
  obtain ⟨k,u⟩ := geometric (show 1 < 1+forkSize r t by linarith [h.size_pos])
    e (forkSize r t)
  have m := fork_margin h e.le w k
  rw [min_eq_left u] at m
  exact ⟨_,buffered_ready a k,m⟩

end Net

theorem two_construction (h : ForkRegion r t) (f : Bits n → Bool) :
    ∃ c : Net n, c.ready ∧ Margin (forkSize r t) f (c.eval r t) := by
  apply all_bits (fun g => ∃ c : Net n,
    c.ready ∧ Margin (forkSize r t) g (c.eval r t)) _ _ f
  · intro b
    refine ⟨.lit b,⟨trivial,trivial⟩,?_⟩
    intro x
    simpa only [Net.eval,spin_sq] using h.size_le
  · rintro i g j ⟨z,az,hz⟩ ⟨y,ay,hy⟩
    exact Net.fork_restore h (Net.select_ready az ay) (mul_pos h.region.loss_pos h.size_pos)
      (Net.select_margin h.region i h.size_pos.le hz hy)

theorem fan_two_reliable (h : ForkRegion r t) : Reliable (FanTwo r t) := by
  refine ⟨forkSize r t,h.size_pos,?_⟩
  intro n _ f
  obtain ⟨p,a,b⟩ := two_construction h f
  exact ⟨_,⟨p,a,rfl⟩,b⟩

theorem round_lower (hr : |r| ≤ R) (ht : |t| ≤ 1) (d : ℕ) :
    ¬ Reliable (Rounds (pair r t) d) := by
  rintro ⟨δ,p,h⟩
  apply fixed_round_impossible d
  refine ⟨δ,p,?_⟩
  intro n hn f
  obtain ⟨v,hv,m⟩ := h n hn f
  exact ⟨v,Rounds.widen (embed_pair hr ht) hv,m⟩

theorem round_separation (lo : beta ≤ ε) (hi : ε ≤ 1/2) (l : 0 ≤ τ) (u : τ ≤ 1/2)
    (s : 2 < gain ε * gain τ * (1+2*(gain τ)^2)) :
    Reliable (FanTwo (gain ε) (gain τ)) ∧
    ∀ d : ℕ, ¬ Reliable (Rounds (pair (gain ε) (gain τ)) d) := by
  have p : 0 ≤ ε := by unfold beta at lo; linarith [R_lt]
  obtain ⟨a,b⟩ := gain_range p hi
  obtain ⟨c,e⟩ := gain_range l u
  exact ⟨fan_two_reliable ⟨a,b,c,e,s⟩,
    round_lower (gain_broad lo (by linarith)) (gain_valid l (by linarith))⟩

theorem noisy_round_separation :
    Reliable (FanTwo (gain (1/8)) (gain (1/128))) ∧
    ∀ d : ℕ, ¬ Reliable (Rounds (pair (gain (1/8)) (gain (1/128))) d) :=
  round_separation Witness.strict_parameters.1.le (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [gain])

theorem perfect_round_separation (lo : beta ≤ ε) (hi : ε < 1/6) :
    Reliable (FanTwo (gain ε) 1) ∧ ∀ d : ℕ, ¬ Reliable (Rounds (pair (gain ε) 1) d) := by
  have h := round_separation (τ:=0) lo (by linarith) le_rfl (by norm_num)
    (by unfold gain; linarith)
  simpa only [show gain 0 = 1 by unfold gain; ring] using h

end ParityNoise

end
