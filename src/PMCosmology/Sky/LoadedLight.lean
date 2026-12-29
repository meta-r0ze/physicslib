import PMCosmology.Sky.Brightness
import PMCosmology.Sky.LoadCurve

/-!
# How bright a far light looks, with matter on the way

`Brightness.curve`: with no load the distance from brightness is `(K² − 1)/2` of the age, for the shift `K`. What does matter do to it?

**Follow the light back from the eye.** `s` is the length along the ray, measured so that its unit is that of the ruler at the eye. `K` is the shift at `s`, `v` the speed at which things part there, and `D` the size of a ruler over the angle that it fills. The distance from brightness is `K² D` (`Brightness.weaker`).

**A ray has an end.** All laws here hold for `0 ≤ s ≤ S`, from the eye to the source. No ray of this kind goes on for ever: with matter that only pulls, `S` times the rate now is less than `1/2` (`Pulled.short`, `Ray.short`), for at that length the shift has no bound. An earlier form of this module asked for the laws at each `s ≥ 0`. No sky fulfils that, so its theorems said nothing.

**An even sky** (`Ray`). With what is left of the steps as the unit (`E = 1` in `OneLaw`), space has the bend of `TwoAccounts.own_clocks`, and `D = x sinh χ`.
* `ray_shift`: `K' = K³ v / x₀`. `ray_speed`: `v' = K N/(6x²)`. Things parted faster before, since a load slows them.
* `focus`: `D'' = −(N/x³) K² D / 2`. **Matter bends the rays together.**
* **There are such rays.** `empty_ray`: with no load, for each `S < x₀/2`. `dust_ray`: with each load `N > 0`, for each `S` up to the start of the growth.

**Any sky in which matter only pulls** (`Pulled`): `v` does not fall along the ray and `D` does not bend up. An even sky is of this kind (`ray_pulled`), so there are such skies with no load and with each load (`empty_pulled`, `dust_pulled`).
* `not_fainter`: **matter makes a far light look brighter or leaves it as it is, and never fainter.** The distance from brightness is at most `(K² − 1)/2` over the rate, at each shift. This is what an empty sky gives (`empty_exact`).
* `never_up`: **the picture of `D` over `y = (1 − K⁻²)/2` does not bend up, as long as `D` grows.** Of two pieces that follow each other, the farther one is not steeper. `bends_down` says it for the slopes. This test needs no amount, no rate and no brightness of the source.
* `falls_after`: where `D` has stopped to grow it does not grow again. **From there on the picture may bend up**: only the sign of the slope is known.

**The focal point.** `of_focus`: if `D'' = −R D` with `R ≥ 0`, then `D` does not bend up as long as `D ≥ 0`. This is up to the first focal point, where the rays meet. Past it the sign turns, so `Pulled` is a reading only for a source before the first focal point. In an even sky with `E > 0` there is none.

**So matter on the way does not turn a slowing into a speeding up.** It goes the other way.

**The test** is in `tools/supernova_test.py`, and its result is in the OVERVIEW. It uses the measured brightness itself and no fitted `q₀`.

**Premises.** Light and rulers follow the metric of the own clocks, with a load as without. For matter in lumps, `Pulled` is the reading: a load in the ray bends it together, a load beside the ray shears it, and both make `D''` smaller, before the first focal point. Also that the speed `v` does not fall along such a ray is proved only for an even sky. The brightness of a source at rest does not depend on its age.
-/

noncomputable section
open Set
namespace PMCosmology.LoadedLight
open E8Transitions
open Differences

/-- A function with a slope that is not negative on the range does not fall there. -/
theorem climbs {f f' : ℝ → ℝ} {S : ℝ} (d : ∀ s ∈ Icc 0 S, HasDerivWithinAt f (f' s) (Icc 0 S) s) (p : ∀ s ∈ Icc 0 S, 0 ≤ f' s) : MonotoneOn f (Icc 0 S) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 S) (fun s hs => (d s hs).continuousWithinAt)
    (fun s hs => (d s (interior_subset hs)).mono interior_subset) fun s hs => p s (interior_subset hs)

/-- A ray in an even sky, from the eye at `0` back to the source at `S`. `x` is the length that grows, `v` its speed in own time, `χ` the angle of the bent space, `x₀` the length now. -/
structure Ray (S N x₀ : ℝ) (x v χ : ℝ → ℝ) : Prop where
  long : 0 < S
  now : 0 < x₀
  pos : ∀ s ∈ Icc 0 S, 0 < x s
  back : ∀ s ∈ Icc 0 S, HasDerivWithinAt x (-(x₀ / x s) * v s) (Icc 0 S) s
  pulled : ∀ s ∈ Icc 0 S, HasDerivWithinAt v (-(x₀ / x s) * patch 0 N (x s)) (Icc 0 S) s
  light : ∀ s ∈ Icc 0 S, HasDerivWithinAt χ (x₀ / x s / x s) (Icc 0 S) s
  left : ∀ s ∈ Icc 0 S, OneLaw.energy N 0 (x s) (v s) = 1

variable {S N x₀ : ℝ} {x v χ : ℝ → ℝ}

/-- The slope of the size `x sinh χ`. -/
def slope (x₀ : ℝ) (x v χ : ℝ → ℝ) (s : ℝ) : ℝ := x₀ / x s * (Real.cosh (χ s) - v s * Real.sinh (χ s))

theorem ray_shift (r : Ray S N x₀ x v χ) {s : ℝ} (hs : s ∈ Icc 0 S) : HasDerivWithinAt (fun s => x₀ / x s) ((x₀ / x s) ^ 3 * (v s / x₀)) (Icc 0 S) s := by
  have p := (r.pos s hs).ne'
  have q := r.now.ne'
  refine ((hasDerivWithinAt_const s _ x₀).fun_div (r.back s hs) p).congr_deriv ?_
  field_simp; ring

/-- **Things parted faster before.** -/
theorem ray_speed (r : Ray S N x₀ x v χ) {s : ℝ} (hs : s ∈ Icc 0 S) : HasDerivWithinAt v (x₀ / x s * (N / (6 * x s ^ 2))) (Icc 0 S) s :=
  (r.pulled s hs).congr_deriv (by unfold patch; ring)

theorem ray_size (r : Ray S N x₀ x v χ) {s : ℝ} (hs : s ∈ Icc 0 S) : HasDerivWithinAt (fun s => x s * Real.sinh (χ s)) (slope x₀ x v χ s) (Icc 0 S) s := by
  have p := (r.pos s hs).ne'
  refine ((r.back s hs).fun_mul (r.light s hs).sinh).congr_deriv ?_
  unfold slope; field_simp; ring

/-- **Matter bends the rays together.** `N / x³` is the density. -/
theorem focus (r : Ray S N x₀ x v χ) {s : ℝ} (hs : s ∈ Icc 0 S) :
    HasDerivWithinAt (slope x₀ x v χ) (-(N / x s ^ 3 * (x₀ / x s) ^ 2 / 2) * (x s * Real.sinh (χ s))) (Icc 0 S) s := by
  have p := (r.pos s hs).ne'
  have q := r.now.ne'
  have e : v s ^ 2 = 1 + N / (3 * x s) := by have := r.left s hs; unfold OneLaw.energy at this; linarith
  refine ((ray_shift r hs).fun_mul ((r.light s hs).cosh.fun_sub ((r.pulled s hs).fun_mul (r.light s hs).sinh))).congr_deriv ?_
  have : (x₀ / x s) ^ 3 * (v s / x₀) * (Real.cosh (χ s) - v s * Real.sinh (χ s)) + x₀ / x s * (Real.sinh (χ s) * (x₀ / x s / x s) - (-(x₀ / x s) * patch 0 N (x s) * Real.sinh (χ s) + v s * (Real.cosh (χ s) * (x₀ / x s / x s))))
      = x₀ ^ 2 / x s ^ 3 * Real.sinh (χ s) * (1 - v s ^ 2 + x s * patch 0 N (x s)) := by field_simp; ring
  rw [this, e]; unfold patch; field_simp; ring

/-! ## Any sky in which matter only pulls -/

/-- **A sky in which matter only pulls**, seen along one ray from the eye at `0` to the source at `S`. `V` is the speed over the length now, so `V 0` is the rate now. `D₁` is the slope of `D`. -/
structure Pulled (S : ℝ) (K V D D₁ : ℝ → ℝ) : Prop where
  long : 0 < S
  shift : ∀ s ∈ Icc 0 S, HasDerivWithinAt K (K s ^ 3 * V s) (Icc 0 S) s
  size : ∀ s ∈ Icc 0 S, HasDerivWithinAt D (D₁ s) (Icc 0 S) s
  red : ∀ s ∈ Icc 0 S, 0 < K s
  slowed : MonotoneOn V (Icc 0 S)
  bent : AntitoneOn D₁ (Icc 0 S)
  eyeK : K 0 = 1
  eyeD : D 0 = 0
  eye1 : D₁ 0 = 1
  rate : 0 < V 0

variable {K V D D₁ : ℝ → ℝ}

/-- The picture for the shift. -/
def red (K : ℝ) : ℝ := (1 - (K ^ 2)⁻¹) / 2

/-- It is below `1/2` for each shift. -/
theorem red_lt {K : ℝ} (h : 0 < K) : red K < 1 / 2 := by
  have : 0 < (K ^ 2)⁻¹ := by positivity
  unfold red; linarith

theorem Pulled.eye (h : Pulled S K V D D₁) : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, h.long.le⟩

theorem red_deriv (h : Pulled S K V D D₁) {s : ℝ} (hs : s ∈ Icc 0 S) : HasDerivWithinAt (fun s => red (K s)) (V s) (Icc 0 S) s := by
  have p := (h.red s hs).ne'
  refine ((((h.shift s hs).fun_pow 2).fun_inv (pow_ne_zero 2 p)).const_sub 1).div_const 2 |>.congr_deriv ?_
  push_cast; field_simp

theorem speed_pos (h : Pulled S K V D D₁) {s : ℝ} (hs : s ∈ Icc 0 S) : 0 < V s := h.rate.trans_le (h.slowed h.eye hs hs.1)

/-- The shift grows at least as in an empty sky. -/
theorem red_least (h : Pulled S K V D D₁) {s : ℝ} (hs : s ∈ Icc 0 S) : V 0 * s ≤ red (K s) := by
  have b := climbs (f := fun s => red (K s) - V 0 * s) (fun s hs => (red_deriv h hs).fun_sub ((hasDerivAt_id' s).hasDerivWithinAt.const_mul (V 0)))
    (fun s hs => by have := h.slowed h.eye hs hs.1; linarith) h.eye hs hs.1
  simp only [h.eyeK] at b
  have : red 1 = 0 := by norm_num [red]
  linarith

/-- **Each ray is short.** -/
theorem Pulled.short (h : Pulled S K V D D₁) : S * V 0 < 1 / 2 := by
  have e : S ∈ Icc 0 S := ⟨h.long.le, le_rfl⟩
  linarith [red_least h e, red_lt (h.red S e)]

/-- **Never fainter than in an empty sky.** -/
theorem not_fainter (h : Pulled S K V D D₁) {s : ℝ} (hs : s ∈ Icc 0 S) : K s ^ 2 * D s ≤ (K s ^ 2 - 1) / 2 / V 0 := by
  have a := climbs (f := fun s => s - D s) (fun s hs => (hasDerivAt_id' s).hasDerivWithinAt.fun_sub (h.size s hs)) (fun s hs => by have := h.bent h.eye hs hs.1; rw [h.eye1] at this; linarith) h.eye hs hs.1
  have b := red_least h hs
  simp only [h.eyeD, red] at a b
  have p := h.red s hs
  have v := h.rate
  have c : D s ≤ (1 - (K s ^ 2)⁻¹) / 2 / V 0 := by rw [le_div_iff₀ v]; nlinarith
  calc K s ^ 2 * D s ≤ K s ^ 2 * ((1 - (K s ^ 2)⁻¹) / 2 / V 0) := by gcongr
    _ = _ := by field_simp

/-- **The slope falls**, while it is not negative. `D₁ / V` is the slope of `D` over `red K`. -/
theorem bends_down (h : Pulled S K V D D₁) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (st : s ≤ t) (up : 0 ≤ D₁ t) : D₁ t / V t ≤ D₁ s / V s := by
  have b := h.bent hs ht st
  exact div_le_div₀ (up.trans b) b (speed_pos h hs) (h.slowed hs ht st)

/-- A piece of the picture has the slope of a point in it. -/
theorem piece (h : Pulled S K V D D₁) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (st : s < t) :
    ∃ c ∈ Ioo s t, (D t - D s) / (red (K t) - red (K s)) = D₁ c / V c := by
  have sub : Icc s t ⊆ Icc 0 S := Icc_subset_Icc hs.1 ht.2
  have nb (c : ℝ) (hc : c ∈ Ioo s t) : Icc 0 S ∈ nhds c := Icc_mem_nhds (hs.1.trans_lt hc.1) (hc.2.trans_le ht.2)
  obtain ⟨c, hc, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope D D₁ st (fun c hc => ((h.size c (sub hc)).continuousWithinAt).mono sub)
    (fun c hc => (h.size c (sub (Ioo_subset_Icc_self hc))).hasDerivAt (nb c hc)) (fun s => red (K s)) V (fun c hc => ((red_deriv h (sub hc)).continuousWithinAt).mono sub)
    (fun c hc => (red_deriv h (sub (Ioo_subset_Icc_self hc))).hasDerivAt (nb c hc))
  have v := speed_pos h (sub (Ioo_subset_Icc_self hc))
  have g : 0 < red (K t) - red (K s) := by
    have b := climbs (f := fun s => red (K s) - V 0 * s) (fun s hs => (red_deriv h hs).fun_sub ((hasDerivAt_id' s).hasDerivWithinAt.const_mul (V 0)))
      (fun s hs => by have := h.slowed h.eye hs hs.1; linarith) hs ht st.le
    simp only at b
    nlinarith [h.rate]
  refine ⟨c, hc, ?_⟩
  rw [div_eq_div_iff g.ne' v.ne']; linarith

/-- **The picture of `D` does not bend up as long as `D` grows.** Of two pieces that follow each other, the farther one is not steeper. -/
theorem never_up (h : Pulled S K V D D₁) {s t u : ℝ} (hs : s ∈ Icc 0 S) (hu : u ∈ Icc 0 S) (st : s < t) (tu : t < u) (up : 0 ≤ D₁ u) :
    (D u - D t) / (red (K u) - red (K t)) ≤ (D t - D s) / (red (K t) - red (K s)) := by
  have ht : t ∈ Icc 0 S := ⟨hs.1.trans st.le, tu.le.trans hu.2⟩
  obtain ⟨a, ha, ea⟩ := piece h hs ht st
  obtain ⟨b, hb, eb⟩ := piece h ht hu tu
  have ma : a ∈ Icc 0 S := ⟨hs.1.trans ha.1.le, ha.2.le.trans ht.2⟩
  have mb : b ∈ Icc 0 S := ⟨ht.1.trans hb.1.le, hb.2.le.trans hu.2⟩
  rw [ea, eb]
  exact bends_down h ma mb (ha.2.trans hb.1).le (up.trans (h.bent mb hu hb.2.le))

/-- **Where `D` has stopped to grow it does not grow again.** -/
theorem falls_after (h : Pulled S K V D D₁) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (st : s ≤ t) (stop : D₁ s ≤ 0) : D t ≤ D s := by
  rcases st.eq_or_lt with rfl | lt
  · exact le_rfl
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope D D₁ lt (fun c hc => ((h.size c ⟨hs.1.trans hc.1, hc.2.trans ht.2⟩).continuousWithinAt).mono (Icc_subset_Icc hs.1 ht.2))
    fun c hc => (h.size c ⟨hs.1.trans hc.1.le, hc.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds (hs.1.trans_lt hc.1) (hc.2.trans_le ht.2))
  have := h.bent hs ⟨hs.1.trans hc.1.le, hc.2.le.trans ht.2⟩ hc.1.le
  have l : (D t - D s) / (t - s) ≤ 0 := by linarith
  rw [div_le_iff₀ (sub_pos.2 lt)] at l
  linarith

/-- **Before the first focal point** a pull bends `D` down: `D'' = −R D` with `R ≥ 0`, as long as `D ≥ 0`. -/
theorem of_focus {R : ℝ → ℝ} (d : ∀ s ∈ Icc 0 S, HasDerivWithinAt D₁ (-R s * D s) (Icc 0 S) s) (pull : ∀ s ∈ Icc 0 S, 0 ≤ R s) (ahead : ∀ s ∈ Icc 0 S, 0 ≤ D s) :
    AntitoneOn D₁ (Icc 0 S) := by
  have := climbs (f := fun s => -D₁ s) (fun s hs => (d s hs).fun_neg) fun s hs => by have := mul_nonneg (pull s hs) (ahead s hs); linarith
  exact fun a ha b hb ab => neg_le_neg_iff.1 (this ha hb ab)

/-! ## The even sky -/

/-- **An even sky is of this kind.** It has no focal point. -/
theorem ray_pulled (r : Ray S N x₀ x v χ) (hN : 0 ≤ N) (x0 : x 0 = x₀) (c0 : χ 0 = 0) (v0 : 0 < v 0) :
    Pulled S (fun s => x₀ / x s) (fun s => v s / x₀) (fun s => x s * Real.sinh (χ s)) (slope x₀ x v χ) := by
  have n := r.now
  have e : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, r.long.le⟩
  have cm := climbs r.light fun s hs => by have := r.pos s hs; positivity
  have cp (s : ℝ) (hs : s ∈ Icc 0 S) : 0 ≤ Real.sinh (χ s) := Real.sinh_nonneg_iff.2 (by simpa [c0] using cm e hs hs.1)
  refine ⟨r.long, fun s => ray_shift r, fun s => ray_size r, fun s hs => div_pos n (r.pos s hs), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact climbs (fun s hs => (ray_speed r hs).div_const x₀) fun s hs => by have := r.pos s hs; positivity
  · exact of_focus (R := fun s => N / x s ^ 3 * (x₀ / x s) ^ 2 / 2) (fun s hs => focus r hs) (fun s hs => by have := r.pos s hs; positivity)
      fun s hs => mul_nonneg (r.pos s hs).le (cp s hs)
  · simp [x0, n.ne']
  · simp [c0]
  · simp [slope, x0, c0, n.ne']
  · positivity

/-- **A ray in an even sky is short**: `S < x₀ / (2 v)` with the speed now. -/
theorem Ray.short (r : Ray S N x₀ x v χ) (hN : 0 ≤ N) (x0 : x 0 = x₀) (c0 : χ 0 = 0) (v0 : 0 < v 0) : S * (v 0 / x₀) < 1 / 2 := (ray_pulled r hN x0 c0 v0).short

/-! ## There are such skies -/

/-- The length along a ray in an empty sky. -/
def emptyX (x₀ s : ℝ) : ℝ := √(x₀ ^ 2 - 2 * x₀ * s)

/-- **The empty sky**: a ray for each `S < x₀ / 2`. The angle is the logarithm of the shift. -/
theorem empty_ray (n : 0 < x₀) (hS : 0 < S) (short : S < x₀ / 2) : Ray S 0 x₀ (emptyX x₀) (fun _ => 1) (fun s => Real.log (x₀ / emptyX x₀ s)) := by
  have p (s : ℝ) (hs : s ∈ Icc 0 S) : 0 < x₀ ^ 2 - 2 * x₀ * s := by nlinarith [hs.2]
  have q (s : ℝ) (hs : s ∈ Icc 0 S) : 0 < emptyX x₀ s := Real.sqrt_pos.2 (p s hs)
  have b (s : ℝ) (hs : s ∈ Icc 0 S) : HasDerivAt (emptyX x₀) (-(x₀ / emptyX x₀ s)) s := by
    refine ((((hasDerivAt_id' s).const_mul (2 * x₀)).const_sub (x₀ ^ 2)).sqrt (p s hs).ne').congr_deriv ?_
    have := (q s hs).ne'
    unfold emptyX at this ⊢
    field_simp
  refine ⟨hS, n, q, fun s hs => ((b s hs).congr_deriv (by ring)).hasDerivWithinAt, fun s hs => ((hasDerivAt_const s (1 : ℝ)).congr_deriv (by simp [patch])).hasDerivWithinAt, fun s hs => ?_, fun s hs => by simp [OneLaw.energy]⟩
  have m := (q s hs).ne'
  refine ((((hasDerivAt_const s x₀).fun_div (b s hs) m).log (div_ne_zero n.ne' m)).congr_deriv ?_).hasDerivWithinAt
  field_simp; ring

theorem emptyX_zero (n : 0 < x₀) : emptyX x₀ 0 = x₀ := by simp [emptyX, Real.sqrt_sq n.le]

theorem empty_pulled (n : 0 < x₀) (hS : 0 < S) (short : S < x₀ / 2) :
    Pulled S (fun s => x₀ / emptyX x₀ s) (fun _ => 1 / x₀) (fun s => emptyX x₀ s * Real.sinh (Real.log (x₀ / emptyX x₀ s))) (slope x₀ (emptyX x₀) (fun _ => 1) fun s => Real.log (x₀ / emptyX x₀ s)) :=
  ray_pulled (empty_ray n hS short) le_rfl (emptyX_zero n) (by simp [emptyX_zero n, n.ne']) one_pos

/-- **The bound of `not_fainter` is reached** in the empty sky, at each length. -/
theorem empty_exact (n : 0 < x₀) (hS : 0 < S) (short : S < x₀ / 2) {s : ℝ} (hs : s ∈ Icc 0 S) :
    (x₀ / emptyX x₀ s) ^ 2 * (emptyX x₀ s * Real.sinh (Real.log (x₀ / emptyX x₀ s))) = ((x₀ / emptyX x₀ s) ^ 2 - 1) / 2 / (1 / x₀) := by
  have q := (empty_ray n hS short).pos s hs
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos n q)]
  field_simp

/-- The length of the ray from the start of the growth, in an even sky with matter. -/
def dustS (c u : ℝ) : ℝ := c * (Real.sinh (4 * u) / 32 - Real.sinh (2 * u) / 4 + 3 * u / 8)

theorem dustS_deriv (c u : ℝ) : HasDerivAt (dustS c) (c * Real.sinh u ^ 4) u := by
  have a := (((hasDerivAt_id' u).const_mul 4).sinh.div_const 32).fun_sub (((hasDerivAt_id' u).const_mul 2).sinh.div_const 4)
  refine ((a.fun_add (((hasDerivAt_id' u).const_mul 3).div_const 8)).const_mul c).congr_deriv ?_
  have e : Real.cosh (4 * u) = 2 * Real.cosh (2 * u) ^ 2 - 1 := by
    have := Real.cosh_two_mul (2 * u); rw [Real.sinh_sq] at this; rw [show 4 * u = 2 * (2 * u) by ring, this]; ring
  have f : Real.cosh (2 * u) = 1 + 2 * Real.sinh u ^ 2 := by rw [Real.cosh_two_mul, Real.cosh_sq]; ring
  rw [e, f]; ring

/-- **The sky with even matter**: for each load `N > 0` and each time `a` there is a ray, for each `S` up to the start of the growth. The length now is `N/3 · sinh² a`, and the speed now is `coth a`. -/
theorem dust_ray {a : ℝ} (hN : 0 < N) (ha : 0 < a) (hS : 0 < S) (short : S < dustS (2 * (N / 3) / Real.sinh a ^ 2) a) :
    ∃ u : ℝ → ℝ, u 0 = a ∧ (∀ s ∈ Icc 0 S, 0 < u s) ∧
      Ray S N (N / 3 * Real.sinh a ^ 2) (fun s => N / 3 * Real.sinh (u s) ^ 2) (fun s => Real.cosh (u s) / Real.sinh (u s)) fun s => 2 * (a - u s) := by
  have sa := Real.sinh_pos_iff.2 ha
  set c := 2 * (N / 3) / Real.sinh a ^ 2 with hc
  have c0 : 0 < c := by positivity
  obtain ⟨g, mono, right, dg⟩ := LoadCurve.undo (f := dustS c) (f' := fun u => c * Real.sinh u ^ 4) (dustS_deriv c) (fun u hu => by
    have := Real.sinh_ne_zero.2 hu; positivity)
  have back : g (dustS c a) = a := mono.injective (right _ ⟨a, rfl⟩)
  have z : dustS c 0 = 0 := by simp [dustS]
  have mem (s : ℝ) (hs : s ∈ Icc 0 S) : dustS c a - s ∈ Ioo (dustS c 0) (dustS c (a + 1)) := by
    have := mono (show a < a + 1 by linarith)
    exact ⟨by rw [z]; linarith [hs.2], by linarith [hs.1]⟩
  have up (s : ℝ) (hs : s ∈ Icc 0 S) : 0 < g (dustS c a - s) := by
    obtain ⟨h1, -⟩ := mem s hs
    refine mono.lt_iff_lt.1 ?_
    rw [right _ (LoadCurve.between (fun u => (dustS_deriv c u).continuousAt) (mem s hs))]; exact h1
  have du (s : ℝ) (hs : s ∈ Icc 0 S) : HasDerivAt (fun s => g (dustS c a - s)) (-(1 / (c * Real.sinh (g (dustS c a - s)) ^ 4))) s := by
    have := (dg _ 0 (a + 1) (mem s hs) (up s hs).ne').comp s ((hasDerivAt_id' s).const_sub (dustS c a))
    exact this.congr_deriv (by ring)
  refine ⟨fun s => g (dustS c a - s), by simp [back], up, hS, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; have := Real.sinh_pos_iff.2 (up s hs); positivity
  · intro s hs
    have k := (Real.sinh_pos_iff.2 (up s hs)).ne'
    refine ((((du s hs).sinh.fun_pow 2).const_mul (N / 3)).congr_deriv ?_).hasDerivWithinAt
    rw [hc]; push_cast; field_simp
  · intro s hs
    have k := (Real.sinh_pos_iff.2 (up s hs)).ne'
    refine (((du s hs).cosh.fun_div (du s hs).sinh k).congr_deriv ?_).hasDerivWithinAt
    have h := Real.cosh_sq (g (dustS c a - s))
    generalize Real.sinh (g (dustS c a - s)) = σ at k h ⊢
    generalize Real.cosh (g (dustS c a - s)) = γ at h ⊢
    have e : (γ ^ 2 : ℝ) = σ ^ 2 + 1 := h
    have : (σ * -(1 / (c * σ ^ 4)) * σ - γ * (γ * -(1 / (c * σ ^ 4)))) / σ ^ 2 = 1 / (c * σ ^ 6) := by
      have : σ * -(1 / (c * σ ^ 4)) * σ - γ * (γ * -(1 / (c * σ ^ 4))) = (γ ^ 2 - σ ^ 2) / (c * σ ^ 4) := by ring
      rw [this, e]; field_simp; ring
    rw [this, hc]; unfold patch; field_simp; ring
  · intro s hs
    have k := (Real.sinh_pos_iff.2 (up s hs)).ne'
    refine ((((du s hs).const_sub a).const_mul 2).congr_deriv ?_).hasDerivWithinAt
    rw [hc]; field_simp
  · intro s hs
    have k := (Real.sinh_pos_iff.2 (up s hs)).ne'
    have := Real.cosh_sq (g (dustS c a - s))
    unfold OneLaw.energy; rw [div_pow, this]; field_simp; ring

/-- **So for each load there is a sky in which matter only pulls.** -/
theorem dust_pulled {a : ℝ} (hN : 0 < N) (ha : 0 < a) : ∃ S K V D D₁, Pulled S K V D D₁ ∧ V 0 = Real.cosh a / Real.sinh a / (N / 3 * Real.sinh a ^ 2) := by
  have sa := Real.sinh_pos_iff.2 ha
  have c0 : 0 < 2 * (N / 3) / Real.sinh a ^ 2 := by positivity
  have p : 0 < dustS (2 * (N / 3) / Real.sinh a ^ 2) a := by
    have m := (LoadCurve.undo (dustS_deriv (2 * (N / 3) / Real.sinh a ^ 2)) fun u hu => by have := Real.sinh_ne_zero.2 hu; positivity).choose_spec.1 ha
    rwa [show dustS (2 * (N / 3) / Real.sinh a ^ 2) 0 = 0 by simp [dustS]] at m
  obtain ⟨u, u0, -, r⟩ := dust_ray hN ha (half_pos p) (half_lt_self p)
  refine ⟨_, _, _, _, _, ray_pulled r hN.le (by simp [u0]) (by simp [u0]) ?_, by simp [u0]⟩
  have := Real.cosh_pos a
  simp only [u0]; positivity

end PMCosmology.LoadedLight
