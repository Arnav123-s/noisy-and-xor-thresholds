import ParityNoise.Model.Profile
import ParityNoise.Bounds.Budget
import ParityNoise.Bounds.Contact
import ParityNoise.Model.Basis

/-! Uniform cut error by interpolation along one common scalar parameter.
Each small segment contracts at charged levels. There is no restriction on
the number of zero-cost affine factors between such levels. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {s t : ℝ}

private lemma cut_start {b : ℝ} (hb : |b| ≤ R)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (d : |s-t| ≤ 1/2000) :
    Close (radius 0) (s*b) (t*b) := by
  unfold Close
  apply Band.from_loose (radius_small 0).lo (half_bound (abs_prod₁ hs hb) (abs_prod₁ ht hb))
  rw [← sub_mul, abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num),radius]
  linarith only [abs_prod d (hb.trans R_lt.le)]

namespace Formula
variable {p : Formula n}

lemma cut_close (hp : p.Legal (broad 1)) (core : p.flat = false)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) (d : |s-t| ≤ 1/2000)
    (x : Bits n) (k : ℕ) : Close (radius k) (p.cut k s x) (p.cut k t x) := by
  have H := broad_bound (u:=1) le_rfl
  induction p generalizing k with
  | bit | lit => contradiction
  | node op a f g ih jh =>
    have base := cut_start (core_eval hp core x) hs ht d
    obtain ⟨ha,hf,hg⟩ := hp
    have F := eval_bound H hf x
    have G := eval_bound H hg x
    cases op with
    | meet =>
      change |a| ≤ R at ha
      cases k with
      | zero => rw [cut_meet_zero,cut_meet_zero]; exact base
      | succ i =>
        rw [cut_meet,cut_meet,radius]
        have h := radius_small i
        cases l : f.flat <;> cases r : g.flat
        · exact Close.meet h (ih hf l i) (jh hg r i) ha
        · rw [cut_flat r,cut_flat r]
          exact Close.meet_right h (ih hf l i) G ha
        · rw [cut_flat l,cut_flat l]
          exact Close.meet_left h F (jh hg r i) ha
        · rw [cut_flat r,cut_flat r,cut_flat l,cut_flat l]
          exact Close.eq h.next ((both_bound F G).trans ha)
    | parity =>
      change |a| ≤ 1 at ha
      cases l : f.flat <;> cases r : g.flat
      · cases k with
        | zero =>
          rw [cut_parity_zero _ _ _ _ _ l r,cut_parity_zero _ _ _ _ _ l r]
          exact base
        | succ i =>
          rw [cut_parity _ _ _ _ _ _ l r,cut_parity _ _ _ _ _ _ l r,radius]
          exact Close.mul (radius_small i) (ih hf l i) (jh hg r i) ha
      · rw [cut_free _ _ _ _ _ _ (.inr r),cut_free _ _ _ _ _ _ (.inr r),
          cut_flat r,cut_flat r,mul_comm (f.cut k s x),mul_comm (f.cut k t x)]
        exact Close.scale (radius_small k) (Close.scale (radius_small k) (ih hf l k) G) ha
      · rw [cut_free _ _ _ _ _ _ (.inl l),cut_free _ _ _ _ _ _ (.inl l),
          cut_flat l,cut_flat l]
        exact Close.scale (radius_small k) (Close.scale (radius_small k) (jh hg r k) F) ha
      · simp [flat,l,r] at core

lemma accumulate (g : ℝ → ℝ) (B : ℝ)
    (h : ∀ s t, |s| ≤ 1 → |t| ≤ 1 → |s-t| ≤ 1/2000 → |g s-g t| ≤ B)
    (i : ℕ) (hi : i ≤ 2000) : |g (i/2000)-g 0| ≤ i*B := by
  induction i with
  | zero => simp
  | succ i ih =>
    have b : (i:ℝ)+1 ≤ 2000 := by exact_mod_cast hi
    have j := ih (Nat.le_trans (Nat.le_succ _) hi)
    have p := Nat.cast_nonneg (α:=ℝ) i
    have u := h (((i:ℝ)+1)/2000) (i/2000)
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    rw [Nat.cast_succ]
    have w := abs_add_le (g (((i:ℝ)+1)/2000)-g (i/2000)) (g (i/2000)-g 0)
    rw [sub_add_sub_cancel] at w
    linarith only [w,u,j]

theorem cut_error (hp : p.Legal (broad 1)) (k : ℕ) (x : Bits n) :
    |p.eval x - p.cut k 0 x| ≤ errorAt k := by
  cases c : p.flat with
  | true =>
    rw [cut_flat c,sub_self,abs_zero]
    exact error_nonneg k
  | false =>
    have h := accumulate (fun s => p.cut k s x) (2*radius k)
      (fun _ _ hs ht d => Close.bound (radius_small k) (cut_close hp c hs ht d x k))
      2000 le_rfl
    norm_num [cut_full] at h
    unfold errorAt
    linarith only [h]

end Formula
end ParityNoise

end

/-! A single uniform bound on all essential input counts at a fixed margin. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {K p u δ : ℝ} {v w : Signal n}

lemma Cost.join (hp : 0 ≤ p) (hq : p ≤ 1) (f : Cost K v) (g : Cost K w) :
    Cost K (mix p v w) := by
  obtain ⟨c,hc,a⟩ := f
  obtain ⟨d,hd,b⟩ := g
  have q := sub_nonneg.mpr hq
  refine ⟨fun i => p*c i+(1-p)*d i,⟨fun i =>
    add_nonneg (mul_nonneg hp (hc.1 i)) (mul_nonneg q (hd.1 i)),?_⟩,?_⟩
  · intro i s t h
    have u := abs_le.mp (hc.2 i s t h)
    have z := abs_le.mp (hd.2 i s t h)
    dsimp only [mix]
    rw [abs_le]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left u.1 hp,mul_le_mul_of_nonneg_left z.1 q]
    · nlinarith only [mul_le_mul_of_nonneg_left u.2 hp,mul_le_mul_of_nonneg_left z.2 q]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left a hp, mul_le_mul_of_nonneg_left b q]

lemma cost_approx (lo : 0 ≤ u) (hi : u < 1) (h : Mixed (broad u) n v) (k : ℕ) :
    ∃ w, Cost (allowance u k) w ∧ Within (errorAt k) v w := by
  apply hull_approx _ (fun _ hp hq _ _ => Cost.join hp hq) h
  rintro _ ⟨f,hf,rfl⟩
  have z := (Formula.cut_budget lo hi hf k).forget lo (allowance_pos hi k).le
  exact ⟨_,z.2,Formula.cut_error (hf.widen (broad_one hi.le)) k⟩

lemma Cost.junta {f : Bits n → Bool} (c : Cost K v) (h : Margin δ f v)
    {N : ℕ} (p : 0 < δ) (t : K ≤ N*(2*δ)) : Junta N f := by
  classical
  obtain ⟨g,hg,k⟩ := c
  let S := Finset.univ.filter (Essential f)
  have l (i : Fin n) (hi : i ∈ S) : 2*δ ≤ g i := by
    obtain ⟨x,y,a,e⟩ := (Finset.mem_filter.mp hi).2
    have b := h x
    have d := h y
    have r := abs_le.mp (hg.2 i x y a)
    cases u : f x <;> cases w : f y <;>
      simp only [u,w,spin_true,spin_false] at b d e <;> first | contradiction | linarith
  have b : (S.card:ℝ)*(2*δ) ≤ K := by
    calc
      _ = ∑ _i ∈ S, (2*δ) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, g i := Finset.sum_le_sum l
      _ ≤ ∑ i, g i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => hg.1 i)
      _ ≤ K := k
  have z : (S.card:ℝ) ≤ N := le_of_mul_le_mul_right (b.trans t) (by positivity)
  exact ⟨S,by exact_mod_cast z, fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩

theorem essential_limit (lo : 0 ≤ u) (hi : u < 1) (d : 0 < δ) :
    ∃ N : ℕ, ∀ n (f : Bits n → Bool) (v : Signal n),
    Mixed (broad u) n v → Margin δ f v → Junta N f := by
  obtain ⟨k,hk⟩ := error_small d
  have p := sub_pos.mpr hk
  obtain ⟨N,hN⟩ := exists_nat_gt (allowance u k / (2*(δ-errorAt k)))
  rw [div_lt_iff₀ (by positivity)] at hN
  refine ⟨N,?_⟩
  intro n f v hv hm
  obtain ⟨w,c,h⟩ := cost_approx lo hi hv k
  exact c.junta (h.transfer hm) p hN.le

end ParityNoise

end

/-! Each truncated response, divided by a size-independent number, belongs to
the convex hull of signed parities. -/
noncomputable section
namespace ParityNoise

def scaleAt : ℕ → ℝ
  | 0 => 1
  | k+1 => 2*scaleAt k^2

lemma scale_ge (k : ℕ) : 1 ≤ scaleAt k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [scaleAt]; nlinarith

lemma scale_pos (k : ℕ) : 0 < scaleAt k := by linarith [scale_ge k]

variable {n : ℕ} {v w : Signal n} {B a : ℝ}

private lemma meet_scale (b : 1 ≤ B) (ha : |a| ≤ 1)
    (hv : AffineHull n (fun x => v x / B)) (hw : AffineHull n (fun x => w x / B)) :
    AffineHull n (fun x => both a (v x) (w x) / (2*B^2)) := by
  have p : 0 < B := by linarith
  have h1 : |a/B| ≤ 1 := by
    rw [abs_div,abs_of_pos p]
    exact (div_le_one p).mpr (ha.trans b)
  have h2 : |a/B^2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < B^2)]
    exact (div_le_one (by positivity : 0 < B^2)).mpr (by nlinarith)
  have h3 : |-a| ≤ 1 := by rwa [abs_neg]
  have H := average_four (AffineHull.const n h2) (hv.scale h1) (hw.scale h1)
    ((hv.prod hw).scale h3)
  unfold AffineHull
  convert H using 1
  funext x
  unfold both
  field_simp
  ring

private lemma prod_scale (b : 1 ≤ B) (ha : |a| ≤ 1)
    (hv : AffineHull n (fun x => v x / B)) (hw : AffineHull n (fun x => w x / B)) :
    AffineHull n (fun x => a*(v x*w x) / (2*B^2)) := by
  have h : |a/2| ≤ 1 := by rw [abs_le] at ha ⊢; constructor <;> linarith
  convert (hv.prod hw).scale h using 1
  funext x
  have p : 0 < B := by linarith
  field_simp
  ring_nf
  simp

lemma Formula.cut_scale_any {G : Basis} (hG : ∀ op a, G op a → |a| ≤ 1)
    {p : Formula n} (hp : p.Legal G) (k : ℕ) :
    AffineHull n (fun x => p.cut k 0 x / scaleAt k) := by
  induction p generalizing k with
  | bit i =>
    have h : |1/scaleAt k| ≤ 1 := by
      rw [abs_div,abs_of_pos (scale_pos k), abs_one]
      exact (div_le_one (scale_pos k)).mpr (scale_ge k)
    have c : AffineHull n (fun x => spin (x i)) := Hull.point (.var i)
    simpa only [one_div, inv_mul_eq_div, cut] using c.scale h
  | lit b =>
    exact AffineHull.const (p:=spin b / scaleAt k) n (by
      rw [abs_div,abs_of_pos (scale_pos k),spin_abs]
      exact (div_le_one (scale_pos k)).mpr (scale_ge k))
  | node op a f g ih jh =>
    obtain ⟨ha,hf,hg⟩ := hp
    have hb := hG op a ha
    cases op with
    | meet =>
      cases k with
      | zero =>
        simp only [cut_meet_zero,zero_mul,zero_div]
        exact AffineHull.const n (by norm_num)
      | succ k =>
        simp only [cut_meet,scaleAt]
        exact meet_scale (scale_ge k) hb (ih hf k) (jh hg k)
    | parity =>
      by_cases l : f.flat = true
      · simp only [cut_free _ _ _ _ _ _ (.inl l),cut_flat l]
        convert ((flat_affine_any hG hf l).prod (jh hg k)).scale hb using 1
        funext x
        ring
      by_cases j : g.flat = true
      · simp only [cut_free _ _ _ _ _ _ (.inr j),cut_flat j]
        convert ((ih hf k).prod (flat_affine_any hG hg j)).scale hb using 1
        funext x
        ring
      have l' := Bool.eq_false_iff.mpr l
      have j' := Bool.eq_false_iff.mpr j
      cases k with
      | zero =>
        simp only [cut_parity_zero _ _ _ _ _ l' j',zero_mul,zero_div]
        exact AffineHull.const n (by norm_num)
      | succ k =>
        simp only [cut_parity _ _ _ _ _ _ l' j',scaleAt]
        exact prod_scale (scale_ge k) hb (ih hf k) (jh hg k)

theorem Formula.cut_scale {p : Formula n} (hp : p.Legal (broad 1)) (k : ℕ) :
    AffineHull n (fun x => p.cut k 0 x / scaleAt k) :=
  Formula.cut_scale_any (broad_bound le_rfl) hp k

end ParityNoise

end

/-! Uniform elimination of nonlinear gates at and above the critical error.
Neither the choice of cut nor the scaling depends on the target or its arity. -/
noncomputable section
namespace ParityNoise
variable {n : ℕ} {v : Signal n} {r t : ℝ}

def Scaled (A : ℝ) (w : Signal n) :=
  ∃ z, AffineHull n z ∧ w = fun x => A*z x

theorem uniform_approximation (h : Mixed (broad 1) n v) (k : ℕ) :
    ∃ z, AffineHull n z ∧ Within (errorAt k) v (fun x => scaleAt k * z x) := by
  have a : ∃ w, Scaled (scaleAt k) w ∧ Within (errorAt k) v w := by
    apply hull_approx _ _ h
    · rintro _ ⟨f,hf,rfl⟩
      refine ⟨f.cut k 0,⟨_,Formula.cut_scale hf k,?_⟩,Formula.cut_error hf k⟩
      funext x
      rw [mul_div_cancel₀ _ (scale_pos k).ne']
    · rintro p hp hq _ _ ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
      refine ⟨_,Hull.join hp hq hz hw,?_⟩
      funext x
      unfold mix
      ring
  obtain ⟨_,⟨z,hz,rfl⟩,b⟩ := a
  exact ⟨z,hz,b⟩

theorem uniform_elimination {u : ℝ} (hu : 0 < u) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n (v : Signal n), Mixed (broad 1) n v →
      ∃ z, AffineHull n z ∧ ∀ x, |v x-B*z x| < u := by
  obtain ⟨k,hk⟩ := error_small hu
  refine ⟨scaleAt k,scale_ge k,?_⟩
  intro n v hv
  obtain ⟨z,hz,hw⟩ := uniform_approximation hv k
  exact ⟨z,hz,fun x => (hw x).trans_lt hk⟩

theorem affine_collapse (F : Class) (h : Supports (Mixed (broad 1)) F) :
    Supports AffineHull F := by
  obtain ⟨δ,d,h⟩ := h
  obtain ⟨k,hk⟩ := error_small d
  refine ⟨(δ-errorAt k)/scaleAt k, div_pos (sub_pos.mpr hk) (scale_pos k),?_⟩
  intro n hn f hf
  obtain ⟨v,hv,hm⟩ := h n hn f hf
  obtain ⟨z,hz,hw⟩ := uniform_approximation hv k
  exact ⟨z,hz,Margin.unscale (scale_pos k) (hw.transfer hm)⟩

lemma supports_pair {F : Class} (hr : |r| ≤ R) (ht : |t| ≤ 1)
    (h : Supports (Mixed (pair r t)) F) : Supports (Mixed (broad 1)) F := by
  obtain ⟨δ,p,h⟩ := h
  refine ⟨δ,p,?_⟩
  intro n hn f hf
  obtain ⟨v,hv,m⟩ := h n hn f hf
  exact ⟨v,mixed_widen (embed_pair hr ht) hv,m⟩

theorem perfect_xor_families (F : Class) (hr : |r| ≤ R) :
    Supports (Mixed (pair r 1)) F ↔ Supports AffineHull F := by
  constructor
  · exact fun h => affine_collapse F (supports_pair hr (by norm_num) h)
  · rintro ⟨δ,d,h⟩
    refine ⟨δ,d,?_⟩
    intro n hn f hf
    obtain ⟨z,hz,m⟩ := h n hn f hf
    exact ⟨z,hz.tree r,m⟩

end ParityNoise

end

/-! Uniformity of the parity noise deficit is indispensable to any
essential-coordinate bound, even if the rates are positive at every size. -/
noncomputable section
namespace ParityNoise.Witness
open Formula
variable {n : ℕ}

def token (i : Fin n) : Bits n := fun j => decide (j = i)

theorem parity_tree (r t : ℝ) (S : Finset (Fin n)) :
    ∃ (p : Formula n) (f : Bits n → Bool), p.Legal (pair r t) ∧
      (∀ x, p.eval x = t^S.card * spin (f x)) ∧ f (fun _ => false) = false ∧
      ∀ i, f (token i) = decide (i ∈ S) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨.lit false, fun _ => false, trivial, by simp [eval], rfl, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨p,f,hp,hh,hz,ht⟩ := ih
    refine ⟨.node .parity t (.bit i) p, fun x => x i ^^ f x,
      ⟨rfl, trivial, hp⟩, ?_, ?_, ?_⟩
    · intro x
      simp only [eval, Kind.val, hh, Finset.card_insert_of_not_mem hi, pow_succ, spin_xor]
      ring
    · simp [hz]
    · intro j
      simp only [ht]
      by_cases h : j = i
      · subst j
        simp [token, hi]
      · simp [token, h, Ne.symm h]

theorem parity_margin (r t : ℝ) (ht : 1/2 ≤ t^n) :
    ∃ (f : Bits n → Bool) (p : Formula n), p.Legal (pair r t) ∧
      Margin (1/2) f p.eval ∧ ∀ i, Essential f i := by
  obtain ⟨p,f,hp,hh,hz,htok⟩ := parity_tree r t (Finset.univ : Finset (Fin n))
  refine ⟨f,p,hp,?_,?_⟩
  · intro x
    rw [hh, Finset.card_univ, Fintype.card_fin, ← mul_assoc, mul_comm (spin _), mul_assoc,
      spin_sq, mul_one]
    exact ht
  · intro i
    refine ⟨fun _ => false,token i,?_,?_⟩
    · intro j hj
      simp [token,hj]
    · simp [hz,htok]

lemma small_loss (d : ℝ) (h : d ≤ 1) (k : ℕ) :
    1 - k*d ≤ (1-d)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h))
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg d)]

theorem varying_rates (r : ℝ) (n : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∃ (f : Bits n → Bool) (p : Formula n), p.Legal (pair r t) ∧
        Margin (1/2) f p.eval ∧ ∀ i, Essential f i := by
  let d : ℝ := 1 / (2 * ((n:ℝ)+1))
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hd : 0 < d := by unfold d; positivity
  have he : d * (2*((n:ℝ)+1)) = 1 := by
    exact div_mul_cancel₀ 1 (by positivity)
  have hc : d ≤ 1/2 := by nlinarith
  refine ⟨1-d, by linarith, by linarith, parity_margin r _ ?_⟩
  exact le_trans (by nlinarith) (small_loss d (by linarith) n)

end ParityNoise.Witness

end

/-! An informative but imperfect XOR channel gives exactly the families of
bounded essential arity. This can be strictly weaker than perfect XOR. -/
noncomputable section
namespace ParityNoise
variable {r t : ℝ}

theorem bounded_necessary (F : Class) (hr : |r| ≤ R) (ht : |t| < 1)
    (h : Supports (Mixed (pair r t)) F) : Bounded F := by
  obtain ⟨δ,p,h⟩ := h
  obtain ⟨N,b⟩ := essential_limit (abs_nonneg t) ht p
  refine ⟨N,?_⟩
  intro n hn f hf
  obtain ⟨v,hv,m⟩ := h n hn f hf
  exact b n f v (mixed_widen (embed_pair hr le_rfl) hv) m

theorem noisy_xor_families (F : Class) (hr : |r| ≤ R) (hp : 0 < |t|) (ht : |t| < 1) :
    Supports (Mixed (pair r t)) F ↔ Bounded F :=
  ⟨bounded_necessary F hr ht, bounded_supports F r hp ht.le⟩

def ExactParityClass : Class := fun n f => Character n (fun x => spin (f x))

theorem all_parities (r : ℝ) : Supports (Mixed (pair r 1)) ExactParityClass := by
  refine ⟨1,zero_lt_one,?_⟩
  intro n _ f h
  exact ⟨_,Hull.point (Character.tree h r),fun _ => (spin_sq _).ge⟩

lemma parity_full (n : ℕ) :
    ∃ f : Bits n → Bool, ExactParityClass n f ∧ ∀ i, Essential f i := by
  have aux (S : Finset (Fin n)) : ∃ f : Bits n → Bool, ExactParityClass n f ∧
      f (fun _ => false) = false ∧ ∀ i, f (Witness.token i) = decide (i ∈ S) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => false,.sign false,rfl,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨f,hf,z,v⟩ := ih
      refine ⟨fun x => x i ^^ f x,?_,?_,?_⟩
      · unfold ExactParityClass
        simp only [spin_xor]
        exact .prod (.var i) hf
      · simp [z]
      · intro j
        by_cases h : j=i
        · subst j
          simp [v,Witness.token,hi]
        · simp only [v]
          simp [Witness.token,h,Ne.symm h]
  obtain ⟨f,h,z,w⟩ := aux Finset.univ
  refine ⟨f,h,?_⟩
  intro i
  exact ⟨fun _ => false, Witness.token i, fun j hj => by simp [Witness.token,hj],by simp [z,w]⟩

theorem parity_loss (hr : |r| ≤ R) (ht : |t| < 1) :
    ¬ Supports (Mixed (pair r t)) ExactParityClass := by
  intro h
  obtain ⟨N,b⟩ := bounded_necessary ExactParityClass hr ht h
  obtain ⟨f,hf,e⟩ := parity_full (N+1)
  obtain ⟨S,l,m⟩ := b (N+1) (Nat.succ_pos _) f hf
  have hs : S = Finset.univ := Finset.eq_univ_of_forall (fun i => m i (e i))
  rw [hs, Finset.card_univ, Fintype.card_fin] at l
  exact Nat.not_succ_le_self N l

end ParityNoise

end
