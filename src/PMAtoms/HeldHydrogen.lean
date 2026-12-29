import PMAtoms.Hydrogen
import E8Transitions.PulledWave
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The held branch of the radial Coulomb equation

The continuum equation and the point-source boundary are inputs. For
existence descend from a constant derivative of exp(κr)y. For necessity
ascend in the derivative index with a decaying weight. A nonterminating
chain eventually contradicts the maximum principle on the positive ray.
-/
noncomputable section
namespace PMAtoms.HeldHydrogen
open Filter Topology Set Real

/-- The open channel has the same pull g = ηp and opposite sign
of the free term. No continuation of the scattering integral is needed. -/
theorem scattering {p g : ℝ} (hp : 0 < p) (hg : 0 < g) :
    ∃ y v : ℝ → ℝ, y 0 = 0 ∧ v 0 = p * √(E8Transitions.PulledWave.height (g/p)) ∧
      ∀ r > 0, HasDerivAt y (v r) r ∧ HasDerivAt v ((-p^2 - 2*g/r)*y r) r := by
  obtain ⟨y,v,a,b,c,d,_⟩ := E8Transitions.PulledWave.wave hp (div_pos hg hp).ne'
  refine ⟨y,v,a,b,fun r hr => ⟨c r,?_⟩⟩
  convert d r hr using 1
  field_simp <;> ring

/-- Positive half-line with the reduced radial wave zero at both ends. -/
def Bound (g k : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = 0 ∧ Tendsto y (𝓝[>] 0) (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧
  (∃ x > 0, y x ≠ 0) ∧ ∃ v : ℝ → ℝ, ∀ x > 0,
    HasDerivAt y (v x) x ∧ HasDerivAt v ((k^2 - 2*g/x)*y x) x

private def Fast (u : ℝ → ℝ) := ∀ n : ℕ, Tendsto (fun x => x^n * u x) atTop (𝓝 0)
private theorem Fast.add {u v} (hu : Fast u) (hv : Fast v) : Fast (fun x => u x + v x) :=
  fun n => by simpa [mul_add] using (hu n).add (hv n)
private theorem Fast.scale {u} (hu : Fast u) (a : ℝ) : Fast (fun x => a*u x) :=
  fun n => by simpa [mul_left_comm] using (hu n).const_mul a
private theorem Fast.times {u} (hu : Fast u) : Fast (fun x => x*u x) :=
  fun n => by simpa [pow_succ,mul_assoc] using hu (n+1)
private theorem Fast.ends {u} (hu : Fast u) : Tendsto u atTop (𝓝 0) := by simpa using hu 0

private theorem fast_exp {k : ℝ} (hk : 0 < k) : Fast (fun x => exp (-k*x)) := by
  intro n
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.atTop_mul_const hk)).div_const (k^n)
  rw [zero_div] at h
  apply h.congr
  intro x
  simp only [Function.comp_apply,id_eq,mul_pow,neg_mul,mul_comm x k]
  field_simp

/-- Consecutive derivatives of exp(k r)y, each with the exponential removed. -/
private def Level (g k j : ℝ) (u v : ℝ → ℝ) :=
  ∀ x > 0, HasDerivAt u (v x-k*u x) x ∧
    HasDerivAt v (((k*x-j)*v x-2*(g-j*k)*u x)/x) x

private theorem bottom {g k : ℝ} {u v} (h : Level g k 0 u v)
    (zero : u 0 = 0) (near : Tendsto u (𝓝[>] 0) (𝓝 0)) (far : Fast u)
    (live : ∃ x > 0, u x ≠ 0) : Bound g k u := by
  refine ⟨zero,near,far.ends,live,fun x => v x-k*u x,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := h x hx
  refine ⟨a, ?_⟩
  convert b.sub (a.const_mul k) using 1
  field_simp
  ring

private theorem descend {g k : ℝ} {n : ℕ} (hn : g = (n:ℝ)*k) (hk : 0 < k)
    (j : ℕ) (hj : j ≤ n) :
    ∃ u v, Level g k j u v ∧ Fast u ∧ Fast v ∧ Continuous u ∧ Continuous v ∧
      (∃ x > 0, u x ≠ 0) ∧ (j = 0 → 0 < n → u 0 = 0) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    refine ⟨fun x => exp (-k*x), fun _ => 0, ?_,fast_exp hk,fun i => by simp,
      by fun_prop,continuous_const,⟨1,one_pos,(exp_pos _).ne'⟩,by omega⟩
    intro x hx
    constructor
    · simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-k)).exp
    · simp [hn,hasDerivAt_const]
  | of_succ j hj ih =>
    obtain ⟨u,v,h,fu,fv,cu,cv,live,_⟩ := ih
    let d := 2*(g-j*k)
    have dn : d ≠ 0 := by
      have t : (j:ℝ) < n := by exact_mod_cast (show j < n from hj)
      unfold d
      rw [hn]; nlinarith
    let w := fun x : ℝ => ((2*k*x-j)*u x-x*v x)/d
    have l : Level g k j w u := by
      intro x hx
      obtain ⟨a,b⟩ := h x hx
      have e := hasDerivAt_id' x
      constructor
      · convert (((((e.const_mul (2*k)).sub_const (j:ℝ)).mul a).sub (e.mul b)).div_const d) using 1
        unfold w
        push_cast
        field_simp
        unfold d
        ring
      · convert a using 1
        unfold w
        field_simp
        unfold d
        ring
    refine ⟨w,u,l,?_,fu,by unfold w; fun_prop,cu,?_,by intro h0 _; simp [w,h0]⟩
    · have t := (((fu.times.scale (2*k)).add (fu.scale (-(j:ℝ)))).add
        (fv.times.scale (-1))).scale d⁻¹
      convert t using 1
      funext x; unfold w; ring
    · by_contra! z
      obtain ⟨x,hx,ux⟩ := live
      have a := (l x hx).1
      have b : HasDerivAt w 0 x := (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
        (by filter_upwards [lt_mem_nhds hx] with y hy using z y hy)
      exact ux (by simpa [z x hx] using a.unique b)

theorem exists_level {g k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (h : g = n*k) :
    ∃ y, Bound g k y := by
  obtain ⟨u,v,l,fu,_,cu,_,live,z⟩ := descend h hk 0 (Nat.zero_le _)
  rw [Nat.cast_zero] at l
  exact ⟨u,bottom l (z rfl hn) (by have t := cu.continuousAt (x := 0) |>.tendsto; rw [z rfl hn] at t; exact t.mono_left nhdsWithin_le_nhds) fu live⟩

/-- z and w are consecutive derivatives j+1 and j+2 of exp(k r)y
times r^j exp(-3 k r/2) and r^(j+1) exp(-3 k r/2). -/
private def Steps (g k j : ℝ) (z w : ℝ → ℝ) :=
  ∀ x > 0, HasDerivAt z (((j-3*k/2*x)*z x+w x)/x) x ∧
    HasDerivAt w (k/2*w x-2*(g-(j+1)*k)*z x) x

private theorem advance {g k j : ℝ} {z w} (h : Steps g k j z w) :
    Steps g k (j+1) w (fun x => (2*k*x-(j+1))*w x-2*(g-(j+1)*k)*(x*z x)) := by
  intro x hx
  obtain ⟨a,b⟩ := h x hx
  constructor
  · convert b using 1; field_simp; ring
  · have e := hasDerivAt_id' x
    convert (((e.const_mul (2*k)).sub_const (j+1)).mul b).sub
      ((e.mul a).const_mul (2*(g-(j+1)*k))) using 1
    field_simp
    ring

private theorem next_live {g k j : ℝ} {z w} (h : Steps g k j z w)
    (live : ∃ x > 0, z x ≠ 0) (hn : g ≠ (j+1)*k) : ∃ x > 0, w x ≠ 0 := by
  by_contra! zero
  obtain ⟨x,hx,l⟩ := live
  have t : HasDerivAt w 0 x := (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds hx] with y hy using zero y hy)
  have b := (h x hx).2.unique t
  simp [zero x hx,sub_ne_zero.mpr hn,l] at b

private theorem no_peak {g k j : ℝ} {z w} (h : Steps g k j z w)
    (hk : 0 < k) (big : 2*g < 3*k*j/2 + k/2)
    {x : ℝ} (hx : 0 < x) (pos : 0 < z x) (peak : IsLocalMax z x) : False := by
  obtain ⟨a,b⟩ := h x hx
  let f := fun t => (j-3*k/2*t)*z t+w t
  have st : f x / x = 0 := peak.hasDerivAt_eq_zero a
  have fx := (div_eq_zero_iff.mp st).resolve_right hx.ne'
  have wx : w x = -(j-3*k/2*x)*z x := by unfold f at fx; linarith
  have d : HasDerivAt f ((3*k*j/2+k/2-2*g+3*k^2*x/4)*z x) x := by
    change HasDerivAt z (f x/x) x at a
    rw [st] at a
    convert ((((hasDerivAt_id' x).const_mul (3*k/2)).const_sub j).mul a).add b using 1
    rw [wx]; ring
  have p : 0 < (3*k*j/2+k/2-2*g+3*k^2*x/4)*z x :=
    mul_pos (add_pos (sub_pos.mpr big) (by positivity)) pos
  have inc : ∀ᶠ t in 𝓝[>] x, 0 < f t := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp d).2.eventually
      (lt_mem_nhds p), self_mem_nhdsWithin] with t ht xt
    rw [slope_def_field, fx, sub_zero] at ht
    exact (div_pos_iff_of_pos_right (sub_pos.mpr xt)).mp ht
  obtain ⟨r,xr,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp inc
  have zz : ∀ᶠ t in 𝓝[>] x, z t ≤ z x := (show ∀ᶠ t in 𝓝 x, z t ≤ z x from peak).filter_mono nhdsWithin_le_nhds
  have rr : ∀ᶠ t in 𝓝[>] x, t ∈ Ioo x r := Ioo_mem_nhdsGT xr
  obtain ⟨t,⟨tx,tr⟩,zt⟩ := (rr.and zz).exists
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope z (fun u => f u/u) tx
    (fun u hu => (h u (hx.trans_le hu.1)).1.continuousAt.continuousWithinAt)
    (fun u hu => (h u (hx.trans hu.1)).1)
  have pc : 0 < f c := hr ⟨hc.1,hc.2.trans tr⟩
  have good := div_pos pc (hx.trans hc.1)
  rw [eq] at good
  exact good.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr zt) (sub_nonneg.mpr tx.le))

private theorem peak_exists {z : ℝ → ℝ} (c : ContinuousOn z (Ioi 0))
    (near : Tendsto z (𝓝[>] 0) (𝓝 0)) (far : Tendsto z atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) (p : 0 < z x) : ∃ r > 0, 0 < z r ∧ IsLocalMax z r := by
  have ev : ∀ᶠ a in 𝓝[>] 0, a ∈ Ioo 0 x := Ioo_mem_nhdsGT hx
  obtain ⟨a,⟨ha,ax⟩,az⟩ := (ev.and
    (near.eventually (gt_mem_nhds p))).exists
  obtain ⟨b,xb,bz⟩ := ((eventually_gt_atTop x).and (far.eventually (gt_mem_nhds p))).exists
  obtain ⟨r,hr,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (ax.trans xb).le)
    (c.mono fun y hy => ha.trans_le hy.1)
  have l : z x ≤ z r := m ⟨ax.le,xb.le⟩
  have ar := hr.1.lt_of_ne (by intro e; subst r; exact az.not_ge l)
  have rb := hr.2.lt_of_ne (by intro e; subst r; exact bz.not_ge l)
  exact ⟨r,ha.trans ar,p.trans_le l,m.isLocalMax (Icc_mem_nhds ar rb)⟩

private def Quiet (f : ℝ → ℝ) := Tendsto f (𝓝[>] 0) (𝓝 0) ∧ Fast f

private theorem Quiet.add {u v} (hu : Quiet u) (hv : Quiet v) : Quiet (fun x => u x + v x) :=
  ⟨by simpa using hu.1.add hv.1,hu.2.add hv.2⟩
private theorem Quiet.scale {u} (hu : Quiet u) (a : ℝ) : Quiet (fun x => a*u x) :=
  ⟨by simpa using hu.1.const_mul a,hu.2.scale a⟩
private theorem Quiet.times {u} (hu : Quiet u) : Quiet (fun x => x*u x) :=
  ⟨by simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul hu.1,hu.2.times⟩

private theorem propagate {g k : ℝ} (avoid : ∀ n : ℕ, g ≠ (n+1)*k)
    {u v} (h : Steps g k 0 u v) (a : Quiet (fun x => x*u x)) (b : Quiet v)
    (live : ∃ x > 0, u x ≠ 0) (n : ℕ) :
    ∃ z w, Steps g k (n+1) z w ∧ Quiet z ∧ Quiet w ∧ ∃ x > 0, z x ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨_,_,by simpa only [Nat.cast_zero] using advance h,b,?_,
      next_live h live (by simpa using avoid 0)⟩
    convert ((b.times.scale (2*k)).add (b.scale (-1))).add
      (a.scale (-2*(g-k))) using 1
    funext x; ring
  | succ n ih =>
    obtain ⟨z,w,r,s,t,l⟩ := ih
    rw [Nat.cast_succ]
    refine ⟨_,_,advance r,t,?_,next_live r l (by simpa using avoid (n+1))⟩
    convert ((t.times.scale (2*k)).add (t.scale (-((n:ℝ)+1+1)))).add
      (s.times.scale (-2*(g-((n:ℝ)+1+1)*k))) using 1
    funext x; ring

private theorem impossible {g k : ℝ} (hk : 0 < k) (avoid : ∀ n : ℕ, g ≠ (n+1)*k)
    {u v} (h : Steps g k 0 u v) (a : Quiet (fun x => x*u x)) (b : Quiet v)
    (live : ∃ x > 0, u x ≠ 0) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*g/k)
  have big : 2*g < 3*k*((n:ℝ)+1)/2+k/2 := by
    nlinarith [(div_lt_iff₀ hk).mp hn, mul_nonneg hk.le (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨z,w,r,s,_,x,hx,l⟩ := propagate avoid h a b live n
  have c : ContinuousOn z (Ioi 0) := fun t ht => (r t ht).1.continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne l with neg|pos
  · obtain ⟨y,hy,p,m⟩ := peak_exists c.neg (by simpa [Pi.neg_def] using s.1.neg)
      (by simpa [Pi.neg_def] using s.2.ends.neg) hx (neg_pos.mpr neg)
    have t : Steps g k (n+1) (-z) (-w) := by
      intro t ht
      obtain ⟨d,e⟩ := r t ht
      constructor
      · convert d.neg using 1; simp; ring
      · convert e.neg using 1; simp; ring
    exact no_peak t hk big hy p m
  · obtain ⟨y,hy,p,m⟩ := peak_exists c s.1 s.2.ends hx pos
    exact no_peak r hk big hy p m

private theorem damp {y : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (near : Tendsto y (𝓝[>] 0) (𝓝 0)) (far : Tendsto y atTop (𝓝 0)) :
    Quiet (fun x => exp (-k*x)*y x) := by
  constructor
  · have t : ContinuousAt (fun x => exp (-k*x)) 0 := by fun_prop
    simpa using (t.continuousWithinAt (s := Ioi 0) |>.tendsto).mul near
  · intro n
    simpa [mul_assoc] using (fast_exp hk n).mul far

private theorem Quiet.vary {u : ℝ → ℝ} (hu : Quiet u) (b : ℝ → ℝ)
    (hb : ∀ x > 0, b x ∈ Icc (0:ℝ) 1) : Quiet (fun x => b x * u x) := by
  have help {f : ℝ → ℝ} {L : Filter ℝ} (hf : Tendsto f L (𝓝 0))
      (h : ∀ᶠ x in L, 0 < x) : Tendsto (fun x => b x*f x) L (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hf.norm : Tendsto (fun x => ‖f x‖) L (𝓝 0))
    filter_upwards [h] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hb x hx).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x hx).2
  exact ⟨help hu.1 self_mem_nhdsWithin,fun n => by
    simpa [mul_left_comm] using help (hu.2 n) (eventually_gt_atTop 0)⟩

private theorem Quiet.eq {u v : ℝ → ℝ} (h : Quiet u) (e : ∀ x > 0, u x = v x) : Quiet v :=
  ⟨h.1.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using e x hx),
   fun n => (h.2 n).congr' (by filter_upwards [eventually_gt_atTop 0] with x hx using congrArg (fun b => x^n*b) (e x hx))⟩

/-- Two mean value steps on [r,2r] control the derivative without
assuming differentiability at the proton or decay of the derivative. -/
private theorem slope_bound {y v : ℝ → ℝ} {g k : ℝ} (hk : 0 < k)
    (near : Tendsto y (𝓝[>] 0) (𝓝 0)) (far : Tendsto y atTop (𝓝 0))
    (law : ∀ x > 0, HasDerivAt y (v x) x ∧ HasDerivAt v ((k^2-2*g/x)*y x) x) :
    Quiet (fun x => x*(exp (-k/2*x)*v x)) := by
  have aux (x : ℝ) (hx : 0 < x) :
      ∃ s t, x < s ∧ s < 2*x ∧ x < t ∧ t < s ∧
        v s = (y (2*x)-y x)/x ∧ (k^2-2*g/t)*y t = (v s-v x)/(s-x) := by
    obtain ⟨s,hs,es⟩ := exists_hasDerivAt_eq_slope y v (show x < 2*x by linarith)
      (fun r hr => (law r (hx.trans_le hr.1)).1.continuousAt.continuousWithinAt)
      (fun r hr => (law r (hx.trans hr.1)).1)
    obtain ⟨t,ht,et⟩ := exists_hasDerivAt_eq_slope v (fun r => (k^2-2*g/r)*y r) hs.1
      (fun r hr => (law r (hx.trans_le hr.1)).2.continuousAt.continuousWithinAt)
      (fun r hr => (law r (hx.trans hr.1)).2)
    rw [show 2*x-x=x by ring] at es
    exact ⟨s,t,hs.1,hs.2,ht.1,ht.2,es,et⟩
  choose! s t h using aux
  have dy (f : ℝ → ℝ) (hf : ∀ x > 0, x ≤ f x ∧ f x ≤ 2*x) :
      Quiet (fun x => exp (-k/2*x)*y (f x)) := by
    have lo : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hi : Tendsto (fun x : ℝ => 2*x) (𝓝[>] 0) (𝓝 0) := by simpa using lo.const_mul 2
    have l : Tendsto f (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
        (by filter_upwards [self_mem_nhdsWithin] with x hx using (hf x hx).1)
        (by filter_upwards [self_mem_nhdsWithin] with x hx using (hf x hx).2),
        by filter_upwards [self_mem_nhdsWithin] with x hx using lt_of_lt_of_le hx (hf x hx).1⟩
    have r : Tendsto f atTop atTop := tendsto_atTop_mono' atTop
      (by filter_upwards [eventually_gt_atTop 0] with x hx using (hf x hx).1) tendsto_id
    simpa only [neg_div,Function.comp_def] using damp (half_pos hk) (near.comp l) (far.comp r)
  have q := dy t (fun x hx => by obtain ⟨_,a,b,c,_⟩ := h x hx; exact ⟨b.le,(c.trans a).le⟩)
  have A := q.vary (fun x => (s x-x)/x) (by
    intro x hx; obtain ⟨a,b,_⟩ := h x hx
    exact ⟨div_nonneg (by linarith) hx.le,(div_le_one hx).mpr (by linarith)⟩)
  have B := q.vary (fun x => (s x-x)/t x) (by
    intro x hx; obtain ⟨a,b,c,_⟩ := h x hx
    exact ⟨div_nonneg (by linarith) (hx.trans c).le,(div_le_one (hx.trans c)).mpr (by linarith)⟩)
  apply ((((dy (fun x => 2*x) (by intros; constructor <;> linarith)).add
    ((dy id (by intro x hx; simp; linarith)).scale (-1))).add
    (A.times.times.scale (-(k^2)))).add (B.times.scale (2*g))).eq
  intro x hx
  obtain ⟨a,_,b,_,e,d⟩ := h x hx
  have ht := hx.trans b
  have m := (eq_div_iff (sub_pos.mpr a).ne').mp d
  rw [e] at m
  simp only [id_eq]
  field_simp at m ⊢
  grind +ring

/-- The weighted derivative chain can only stop at g = n k.
Otherwise a sufficiently high member violates the maximum principle. -/
theorem necessary {g k : ℝ} (hg : 0 < g) (hk : 0 < k) {y} (held : Bound g k y) :
    ∃ n : ℕ, 0 < n ∧ g = n*k := by
  obtain ⟨_,near,far,live,v,law⟩ := held
  by_contra! no
  have avoid (n : ℕ) : g ≠ (n+1)*k := by simpa using no (n+1) (Nat.succ_pos n)
  let f := fun x : ℝ => exp (-k/2*x)
  let u := fun x => f x * v x + k*(f x*y x)
  let w := fun x => 2*k*(x*u x) + (-2*g)*(f x*y x)
  have h : Steps g k 0 u w := by
    intro x hx
    obtain ⟨a,b⟩ := law x hx
    have e := hasDerivAt_id' x
    have d := (e.const_mul (-k/2)).exp
    have t := d.mul a
    have du := (d.mul b).add (t.const_mul k)
    constructor
    · convert du using 1
      unfold w u f
      field_simp
      ring
    · convert ((e.mul du).const_mul (2*k)).add (t.const_mul (-2*g)) using 1
      simp only [Pi.add_apply,Pi.mul_apply]
      unfold w u f
      field_simp
      ring
  have q : Quiet (fun x => f x*y x) := by simpa only [f,neg_div] using damp (half_pos hk) near far
  have a : Quiet (fun x => x*u x) := by
    apply ((slope_bound hk near far law).add (q.times.scale k)).eq
    intro x _
    unfold u f
    ring
  apply impossible hk avoid h a ((a.scale (2*k)).add (q.scale (-2*g)))
  by_contra! z
  obtain ⟨x,hx,l⟩ := live
  have t : HasDerivAt u 0 x := (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds hx] with r hr using z r hr)
  have hz := (h x hx).1.unique t
  simp [w,z x hx,hx.ne',hg.ne',l,f] at hz

theorem spectrum {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    (∃ y, Bound g k y) ↔ ∃ n : ℕ, 0 < n ∧ k = g/n := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨n,p,e⟩ := necessary hg hk h
    exact ⟨n,p,(eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr (by rw [mul_comm,e])⟩
  · rintro ⟨n,p,e⟩
    exact exists_level hk p (by rw [mul_comm, (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mp e])

theorem ground {g : ℝ} (hg : 0 < g) : Bound g g (fun r => r*exp (-g*r)) := by
  have f := fast_exp hg
  apply bottom (v := fun r => exp (-g*r)) _ (by simp) _ f.times
    ⟨1,one_pos,by simp⟩
  · intro x hx
    have e := hasDerivAt_id' x
    have t := (e.const_mul (-g)).exp
    constructor
    · convert e.mul t using 1; ring
    · convert t using 1; field_simp; ring
  · have c : Continuous (fun r : ℝ => r*exp (-g*r)) := by fun_prop
    simpa using (c.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))

/-- The peak of the reduced radial amplitude is also the radial
probability peak. This length is the exponential decay length. -/
theorem peak {g : ℝ} (hg : 0 < g) (x : ℝ) :
    x * exp (-g*x) ≤ g⁻¹ * exp (-g*g⁻¹) := by
  have p := Real.add_one_le_exp (g*x-1)
  rw [sub_add_cancel] at p
  have t := mul_le_mul_of_nonneg_right p (exp_pos (-g*x)).le
  rw [← exp_add,show g*x-1 + -g*x = -1 by ring] at t
  rw [neg_mul g g⁻¹, mul_inv_cancel₀ hg.ne']
  field_simp
  simpa [mul_assoc,mul_left_comm,mul_comm] using t

theorem radius {α m : ℝ} (ha : 0 < α) (hm : 0 < m) (hc r : ℝ) :
    bohrRadius α m hc = hc * (α*m)⁻¹ ∧
    r * exp (-(α*m)*r) ≤ (α*m)⁻¹ * exp (-(α*m)*(α*m)⁻¹) :=
  ⟨div_eq_mul_inv _ _,peak (mul_pos ha hm) r⟩

/-- The low binding energy reading uses a stationary proton and g = αm.
Angular momentum, spin, recoil and the squared potential are absent. -/
theorem levels {α m k : ℝ} (ha : 0 < α) (hm : 0 < m) (hk : 0 < k) :
    (∃ y, Bound (α*m) k y) ↔
      ∃ n : ℕ, 0 < n ∧ k = α*m/n ∧ -(k^2)/(2*m) = hydrogenLevel α m n := by
  rw [spectrum (mul_pos ha hm) hk]
  constructor
  · rintro ⟨n,p,e⟩
    refine ⟨n,p,e,?_⟩
    rw [e, hydrogenLevel, rydbergEnergy]
    field_simp
  · rintro ⟨n,p,e,_⟩
    exact ⟨n,p,e⟩

theorem rydberg {α m : ℝ} (hm : 0 < m) :
    (α*m)^2/(2*m) = rydbergEnergy α m := by
  unfold rydbergEnergy; field_simp

/-- Keeping the full bill in the pull changes the spectrum. The radial
law alone cannot certify the next physical order. -/
theorem full_bill {α w k : ℝ} (ha : 0 < α) (hw : 0 < w) (hk : 0 < k)
    (gap : k^2 = 1-w^2) (held : ∃ y, Bound (α*w) k y) :
    ∃ n : ℕ, 0 < n ∧ w = 1 / √(1+α^2/(n:ℝ)^2) := by
  obtain ⟨n,p,e⟩ := (spectrum (mul_pos ha hw) hk).mp held
  refine ⟨n,p,(eq_div_iff (by positivity : √(1+α^2/(n:ℝ)^2) ≠ 0)).mpr ?_⟩
  apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
  rw [mul_pow, sq_sqrt (by positivity), one_pow]
  rw [e,div_pow,mul_pow] at gap
  linear_combination gap

private theorem constant_on_ray {f : ℝ → ℝ} (h : ∀ r > 0, HasDerivAt f 0 r) :
    ∃ c, ∀ r > 0, f r = c :=
  isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr => (h r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (h r hr).deriv)

/-- No second independent solution satisfies the origin condition. -/
theorem ground_unique {g : ℝ} (hg : 0 < g) {y : ℝ → ℝ} (h : Bound g g y) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ r ≥ 0, y r = c * (r*exp (-g*r)) := by
  obtain ⟨zero,near,far,⟨s,hs,live⟩,v,law⟩ := h
  let W := fun x => (x*exp (-g*x))*v x - ((1-g*x)*exp (-g*x))*y x
  obtain ⟨c,hc⟩ := constant_on_ray (f := W) (by
    intro x hx
    obtain ⟨a,b⟩ := law x hx
    have e := hasDerivAt_id' x
    have t := (e.const_mul (-g)).exp
    convert ((e.mul t).mul b).sub ((((e.const_mul g).const_sub 1).mul t).mul a) using 1
    simp only [Pi.mul_apply]
    field_simp
    ring)
  have lim : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have f : Continuous (fun x => exp (-g/2*x)) := by fun_prop
    have l : Continuous (fun x => (1-g*x)*exp (-g*x)) := by fun_prop
    have p := ((f.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul
      (slope_bound hg near far law).1).sub
      ((l.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul near)
    rw [mul_zero,mul_zero,sub_zero] at p
    apply p.congr
    intro x
    unfold W
    rw [show -g*x = -g/2*x + -g/2*x by ring, exp_add]
    ring
  have cz : c = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using
      (hc x hx).symm)) lim
  obtain ⟨a,ha⟩ := constant_on_ray (f := fun x => y x/(x*exp (-g*x))) (by
    intro x hx
    have e := hasDerivAt_id' x
    have p := (law x hx).1.div (e.mul (e.const_mul (-g)).exp) (mul_ne_zero hx.ne' (exp_pos _).ne')
    convert p using 1
    have q := (hc x hx).trans cz
    unfold W at q
    rw [eq_comm,div_eq_zero_iff]
    left
    simp only [Pi.mul_apply]
    linear_combination q)
  have b (x : ℝ) (hx : 0 < x) := (div_eq_iff (by positivity : x*exp (-g*x) ≠ 0)).mp (ha x hx)
  refine ⟨a,fun e => live (by simpa [e] using b s hs),?_⟩
  intro x hx
  rcases hx.eq_or_lt with e|p
  · simp [← e,zero]
  · exact b x p

/-- The error of the first-order binding formula for the scalar full-bill
reading is explicitly quadratic in t = α²/n². -/
theorem full_error {t w : ℝ} (ht : 0 ≤ t) (h : w = 1/√(1+t)) :
    w - (1-t/2) = t^2 * w^2 * (1+2*w) / (2*(1+w)^2) := by
  have hw : 0 < w := by rw [h]; positivity
  have e : w^2*(1+t) = 1 := by
    rw [h,div_pow,sq_sqrt (by positivity)]
    field_simp
  have d : t*w^2 = (1-w)*(1+w) := by linarith
  field_simp
  grind +ring

end PMAtoms.HeldHydrogen
