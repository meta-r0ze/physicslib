import E8Transitions.Seed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# What the exact spreading law says by itself

`Spread.spread_law`: `I(n) = I₀ + 2 n J₀ + n² K`, with `I` the size, `J` the trend and `K` the rate. Write `D = I₀ K − J₀²`.

**On the ticks (exact).**
* `spare_nonneg`: `J₀² ≤ I₀ K`, so `D ≥ 0`. `spare_kept`: a history keeps `D`.
* `square`: for `K > 0`, `I(n) = D/K + K (n − n*)²` with `n* = −J₀/K`.
* `least_tick`: the least size is at the whole number nearest to `n*`. `tie`: two ticks tie exactly if `n*` is halfway between them. `outward`: if `J₀ ≥ 0`, the size only grows from the start, and the least size is at the start.
* `second_step`: `I(n+2) − 2 I(n+1) + I(n) = 2K`.
* `length_convex`: the length `a = √I` never bends down. `length_bound`: and `a(n) ≤ a(0) + n √K`. **So it can speed up, but it never grows faster than in proportion to time for good.**
* `tick_rate`: `I(n) − n J(n) = I₀ + n J₀`. `tick_limit`: so `n J(n)/I(n)` goes to `1`.
* `common_start`: from one place `I(n) = n² K`, and `a(n)/a(m) = n/m`. It does not depend on the number of nodes, their steps or the frame, if `K > 0`.

**Between the ticks (smooth reading).** `t` is a real number, and the same formula is used.
* `speed`, `bend`: `a' = J/a` and `a'' = D/a³`. So `a'' ≥ 0`, and `a'' = 0` exactly if `D = 0`.
* `smooth_law`: `H² = K/a² − D/a⁴`. `smooth_limit`: `t H → 1`.
* **This bend is not a force.** Each relative step is constant. The length of a straight path that misses the origin bends in this way.

**One scale factor for all distances.** Let the nodes move freely, and let all distances grow by one factor at each tick (`OneFactor`).
* `three_open`: **if four of the nodes span space, all relative steps are one multiple of the relative positions.** So there is no turn, `D = 0`, and the growth is a straight line. All distances reach zero at one time, if the line goes back that far.
* `plane_turns`: in a plane it is not so. Four nodes on a square, each with a step at a right angle to its place, keep the shape of the square. It turns, each distance is `√(1 + n²)` times the first one, and it speeds up. All of its steps are ticks of E8.
* So in three dimensions `D > 0` means that the shape changes. **Speeding up and one common scale factor exclude each other there.**

**The direction of time.**
* `back`, `back_odd`: the sign of the relative steps reverses the history. It keeps `I` and `K` and changes the sign of `J`. So `J` tells in from out, and **no extra direction bit is needed** if the relative steps are part of the state. `PersistenceMechanics.Turning` needs its bit because its state has no steps.
* At `J = 0` the state has no direction. This is the least size.
* `axis_back`, `corner_no_back`: ticks go forward, so E8 cannot reverse each step. For the six axis ticks it can reverse all relative steps: the tick to the other side does it. **For the four corners it cannot.** The mirrored tetrahedron is not among the ticks.
* `PersistenceMechanics.Growth.orbit_minimum` gives a least cost in E8 for each orbit. `Relative.pair` obeys it with the same quadratic. Here the least size is in space. They are two quantities.
* `Smallest.no_turn` excludes a least size for the law `3H² = N/a³ + Λ`. There is no conflict. `smooth_law` is another law. It has a term that falls as `1/a⁴` with the sign minus, and no term `N/a³` or `Λ`.

**To be the scale factor of an observer** this length needs more: one factor for all distances (`D = 0` in three dimensions), distances read by signals (`Redshift.echo_law`, on its premises), and a light that is stretched with it. `a = √I` is a mean over all pairs. No node measures it alone.
-/

noncomputable section
open Finset Filter Topology Matrix
open scoped RealInnerProductSpace
namespace PMCosmology.Quadratic
open E8Transitions
open Spread

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The size at time `t`, if no node changes its step. -/
theorem size_at (x v : ι → W) (t : ℝ) : size (fun i => x i + t • v i) = size x + 2 * t * trend x v + t ^ 2 * rate v := by
  simp only [size, trend, rate, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show x i + t • v i - (x j + t • v j) = (x i - x j) + t • (v i - v j) by rw [smul_sub]; abel, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

omit [InnerProductSpace ℝ W] in
theorem size_nonneg (x : ι → W) : 0 ≤ size x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

/-- `I K − J²`. -/
def spare (x v : ι → W) : ℝ := size x * rate v - trend x v ^ 2

/-- **The trend is bounded by the size and the rate.** -/
theorem spare_nonneg (x v : ι → W) : 0 ≤ spare x v := by
  have h : ∀ t : ℝ, 0 ≤ rate v * (t * t) + 2 * trend x v * t + size x := fun t => by
    have := size_nonneg fun i => x i + t • v i
    rw [size_at] at this; linarith
  have := discrim_le_zero h
  unfold discrim at this; unfold spare; linarith

theorem spare_kept {x v : ℕ → ι → W} (h : History x v) (n : ℕ) : spare (x n) (v n) = spare (x 0) (v 0) := by
  obtain ⟨a, b, c⟩ := spread_law h n
  unfold spare; rw [a, b, c]; ring

/-! ## The quadratic. `I`, `J`, `K` are the start values -/

variable {I J K : ℝ}

def quad (I J K t : ℝ) : ℝ := I + 2 * t * J + t ^ 2 * K

theorem size_quad {x v : ℕ → ι → W} (h : History x v) (n : ℕ) : size (x n) = quad (size (x 0)) (trend (x 0) (v 0)) (rate (v 0)) n := (spread_law h n).1

theorem square (hK : K ≠ 0) (t : ℝ) : quad I J K t = (I * K - J ^ 2) / K + K * (t - -J / K) ^ 2 := by unfold quad; field_simp; ring

theorem least_iff (hK : 0 < K) (s t : ℝ) : quad I J K s ≤ quad I J K t ↔ |s - -J / K| ≤ |t - -J / K| := by
  rw [square hK.ne', square hK.ne', add_le_add_iff_left, mul_le_mul_iff_right₀ hK, sq_le_sq]

/-- **The least size is at the nearest tick.** -/
theorem least_tick (hK : 0 < K) (z : ℤ) : quad I J K (round (-J / K)) ≤ quad I J K z := by
  rw [least_iff hK, abs_sub_comm, abs_sub_comm (z : ℝ)]; exact round_le _ z

theorem tie (hK : 0 < K) {s t : ℝ} (ne : s ≠ t) : quad I J K s = quad I J K t ↔ (s + t) / 2 = -J / K := by
  have e : quad I J K s - quad I J K t = (s - t) * (2 * J + (s + t) * K) := by unfold quad; ring
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right (sub_ne_zero.2 ne), eq_div_iff hK.ne']
  constructor <;> intro h <;> linarith

/-- **If the start does not go inward, the size grows from the start.** -/
theorem outward (hK : 0 < K) (hJ : 0 ≤ J) {s t : ℝ} (hs : 0 ≤ s) (h : s < t) : quad I J K s < quad I J K t := by
  have e : quad I J K t - quad I J K s = (t - s) * (2 * J + (s + t) * K) := by unfold quad; ring
  have : 0 < (t - s) * (2 * J + (s + t) * K) := mul_pos (sub_pos.2 h) (by have : 0 < (s + t) * K := mul_pos (by linarith) hK; linarith)
  linarith

theorem second_step (t : ℝ) : quad I J K (t + 2) - 2 * quad I J K (t + 1) + quad I J K t = 2 * K := by unfold quad; ring

theorem quad_nonneg (hI : 0 ≤ I) (hK : 0 ≤ K) (hD : J ^ 2 ≤ I * K) (t : ℝ) : 0 ≤ quad I J K t := by
  rcases hK.eq_or_lt with e | p
  · subst e
    have : J = 0 := by nlinarith [sq_nonneg J]
    unfold quad; rw [this]; linarith
  · rw [square p.ne']
    have : 0 ≤ (I * K - J ^ 2) / K := div_nonneg (by linarith) p.le
    positivity

/-- The length. -/
def len (I J K t : ℝ) : ℝ := √(quad I J K t)

/-- **The length does not bend down**, from tick to tick. -/
theorem length_convex (hI : 0 ≤ I) (hK : 0 ≤ K) (hD : J ^ 2 ≤ I * K) (t : ℝ) : 2 * len I J K (t + 1) ≤ len I J K (t + 2) + len I J K t := by
  have q := quad_nonneg hI hK hD
  have a := Real.sq_sqrt (q t); have b := Real.sq_sqrt (q (t + 1)); have c := Real.sq_sqrt (q (t + 2))
  have a0 := Real.sqrt_nonneg (quad I J K t); have b0 := Real.sqrt_nonneg (quad I J K (t + 1)); have c0 := Real.sqrt_nonneg (quad I J K (t + 2))
  have key : quad I J K (t + 1) - K ≤ √(quad I J K (t + 2)) * √(quad I J K t) := by
    rw [← Real.sqrt_mul (q _)]
    refine Real.le_sqrt_of_sq_le ?_
    have : quad I J K (t + 2) * quad I J K t - (quad I J K (t + 1) - K) ^ 2 = 4 * (I * K - J ^ 2) := by unfold quad; ring
    linarith
  have s := second_step (I := I) (J := J) (K := K) t
  unfold len
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith

/-- **No growth faster than in proportion to time.** -/
theorem length_bound (hI : 0 ≤ I) (hK : 0 ≤ K) (hD : J ^ 2 ≤ I * K) {t : ℝ} (ht : 0 ≤ t) : len I J K t ≤ √I + t * √K := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have a := Real.sq_sqrt hI; have b := Real.sq_sqrt hK
  have c : J ≤ √I * √K := by rw [← Real.sqrt_mul hI]; exact Real.le_sqrt_of_sq_le hD
  have d := mul_le_mul_of_nonneg_left c ht
  unfold quad
  nlinarith

theorem tick_rate {x v : ℕ → ι → W} (h : History x v) (n : ℕ) : size (x n) - n * trend (x n) (v n) = size (x 0) + n * trend (x 0) (v 0) := by
  obtain ⟨a, b, c⟩ := spread_law h n
  rw [a, b]; ring

/-- `t J(t)/I(t)` goes to `1`. -/
theorem smooth_limit (hK : 0 < K) : Tendsto (fun t : ℝ => t * ((J + t * K) / quad I J K t)) atTop (𝓝 1) := by
  have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have t : Tendsto (fun t : ℝ => (J * t⁻¹ + K) / (I * (t⁻¹ * t⁻¹) + 2 * J * t⁻¹ + K)) atTop (𝓝 ((J * 0 + K) / (I * (0 * 0) + 2 * J * 0 + K))) :=
    ((i.const_mul _).add_const _).div ((((i.mul i).const_mul _).add (i.const_mul _)).add_const _) (by simpa using hK.ne')
  have e : (J * 0 + K) / (I * (0 * 0) + 2 * J * 0 + K) = 1 := by rw [mul_zero, mul_zero, mul_zero, mul_zero, zero_add, zero_add, zero_add, div_self hK.ne']
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have : quad I J K s = s ^ 2 * (I * (s⁻¹ * s⁻¹) + 2 * J * s⁻¹ + K) := by unfold quad; field_simp
  have k : s * (J + s * K) = s ^ 2 * (J * s⁻¹ + K) := by field_simp
  rw [this, ← mul_div_assoc, k, mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]

/-- **The same on the ticks.** -/
theorem tick_limit {x v : ℕ → ι → W} (h : History x v) (r : 0 < rate (v 0)) : Tendsto (fun n : ℕ => n * (trend (x n) (v n) / size (x n))) atTop (𝓝 1) := by
  refine ((smooth_limit (I := size (x 0)) (J := trend (x 0) (v 0)) r).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp]
  rw [(spread_law h n).2.1, size_quad h n]

/-- **From one place the growth law has no free number.** -/
theorem common_start {x v : ℕ → ι → W} (h : History x v) (start : ∀ i j, x 0 i = x 0 j) :
    (∀ n, size (x n) = n ^ 2 * rate (v 0)) ∧ (∀ n, trend (x n) (v n) = n * rate (v 0)) ∧ (0 < rate (v 0) → ∀ n m : ℕ, m ≠ 0 → √(size (x n)) / √(size (x m)) = n / m) := by
  have a : size (x 0) = 0 := sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [start i j, sub_self, norm_zero, zero_pow two_ne_zero]
  have b : trend (x 0) (v 0) = 0 := by
    unfold trend; exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [start i j, sub_self, inner_zero_left]
  have s (n : ℕ) : size (x n) = n ^ 2 * rate (v 0) := by rw [(spread_law h n).1, a, b]; ring
  refine ⟨s, fun n => by rw [(spread_law h n).2.1, b, zero_add], fun r n m hm => ?_⟩
  have : √(rate (v 0)) ≠ 0 := (Real.sqrt_pos.2 r).ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [s, s, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

/-! ## The smooth reading -/

theorem quad_deriv (t : ℝ) : HasDerivAt (quad I J K) (2 * (J + t * K)) t := by
  have a := (((hasDerivAt_id' t).const_mul 2).mul_const J).const_add I
  have b := ((hasDerivAt_id' t).pow 2).mul_const K
  refine (a.add b).congr_deriv ?_
  push_cast; ring

theorem speed {t : ℝ} (p : 0 < quad I J K t) : HasDerivAt (len I J K) ((J + t * K) / len I J K t) t := by
  refine ((quad_deriv t).sqrt p.ne').congr_deriv ?_
  unfold len; rw [mul_div_mul_left _ _ two_ne_zero]

/-- **The bend is `D/a³`.** -/
theorem bend {t : ℝ} (p : 0 < quad I J K t) : HasDerivAt (fun s => (J + s * K) / len I J K s) ((I * K - J ^ 2) / len I J K t ^ 3) t := by
  have l : 0 < len I J K t := Real.sqrt_pos.2 p
  have q : len I J K t ^ 2 = quad I J K t := Real.sq_sqrt p.le
  have a : HasDerivAt (fun s => J + s * K) K t := by simpa using ((hasDerivAt_id' t).mul_const K).const_add J
  convert a.div (speed p) l.ne' using 1
  have : I * K - J ^ 2 = K * quad I J K t - (J + t * K) ^ 2 := by unfold quad; ring
  rw [this, ← q]
  field_simp

theorem bend_sign (hD : J ^ 2 ≤ I * K) {t : ℝ} (p : 0 < quad I J K t) : 0 ≤ (I * K - J ^ 2) / len I J K t ^ 3 ∧ ((I * K - J ^ 2) / len I J K t ^ 3 = 0 ↔ I * K = J ^ 2) := by
  have l : 0 < len I J K t ^ 3 := pow_pos (Real.sqrt_pos.2 p) 3
  exact ⟨div_nonneg (by linarith) l.le, by rw [div_eq_zero_iff, or_iff_left l.ne', sub_eq_zero]⟩

/-- **The law of the rate.** `H = a'/a`. -/
theorem smooth_law {t : ℝ} (p : 0 < quad I J K t) : ((J + t * K) / len I J K t / len I J K t) ^ 2 = K / len I J K t ^ 2 - (I * K - J ^ 2) / len I J K t ^ 4 := by
  have l : 0 < len I J K t := Real.sqrt_pos.2 p
  have q : len I J K t ^ 2 = quad I J K t := Real.sq_sqrt p.le
  have : I * K - J ^ 2 = K * len I J K t ^ 2 - (J + t * K) ^ 2 := by rw [q]; unfold quad; ring
  rw [this]; field_simp; ring

/-! ## One scale factor -/

/-- All distances grow by one factor at each tick, while the nodes move freely. -/
def OneFactor (x v : ι → W) (s : ℕ → ℝ) : Prop := ∀ (n : ℕ) i j, ‖(x i - x j) + (n : ℝ) • (v i - v j)‖ = s n * ‖x i - x j‖

omit [Fintype ι] in
/-- Then two numbers rule all pairs. -/
theorem two_numbers {x v : ι → W} {s : ℕ → ℝ} (h : OneFactor x v s) :
    ∀ i j, ⟪x i - x j, v i - v j⟫ = ((4 * s 1 ^ 2 - s 2 ^ 2 - 3) / 4) * ‖x i - x j‖ ^ 2 ∧ ‖v i - v j‖ ^ 2 = ((s 2 ^ 2 - 2 * s 1 ^ 2 + 1) / 2) * ‖x i - x j‖ ^ 2 := by
  intro i j
  have e (n : ℕ) : ‖x i - x j‖ ^ 2 + 2 * n * ⟪x i - x j, v i - v j⟫ + n ^ 2 * ‖v i - v j‖ ^ 2 = s n ^ 2 * ‖x i - x j‖ ^ 2 := by
    rw [← mul_pow (s n), ← h n i j, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_natCast]; ring
  have a := e 1; have b := e 2
  push_cast at a b
  constructor <;> linarith

/-- **In three dimensions one scale factor is a straight line with no turn.** -/
theorem three_open {x v : ι → EuclideanSpace ℝ (Fin 3)} {s : ℕ → ℝ} (h : OneFactor x v s) (q : Fin 4 → ι) (span : Volume.span (fun a => x (q a)) ≠ 0) :
    ∃ α : ℝ, (∀ i j, v i - v j = α • (x i - x j)) ∧ spare x v = 0 ∧ ∀ t : ℝ, size (fun i => x i + t • v i) = (1 + t * α) ^ 2 * size x := by
  obtain ⟨α, κ, a, b⟩ : ∃ α κ : ℝ, (∀ i j, ⟪x i - x j, v i - v j⟫ = α * ‖x i - x j‖ ^ 2) ∧ ∀ i j, ‖v i - v j‖ ^ 2 = κ * ‖x i - x j‖ ^ 2 :=
    ⟨_, _, fun i j => (two_numbers h i j).1, fun i j => (two_numbers h i j).2⟩
  -- the part of the steps that turns
  obtain ⟨y, hy⟩ : ∃ y : ι → EuclideanSpace ℝ (Fin 3), y = fun i => x i - x (q 0) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ι → EuclideanSpace ℝ (Fin 3), u = fun i => (v i - v (q 0)) - α • y i := ⟨_, rfl⟩
  have uy (i j : ι) : u i - u j = (v i - v j) - α • (x i - x j) := by simp only [hu, hy, smul_sub]; abel
  have yy (i j : ι) : y i - y j = x i - x j := by simp only [hy]; abel
  have p (i j : ι) : ⟪y i - y j, u i - u j⟫ = 0 := by
    rw [yy, uy, inner_sub_right, inner_smul_right, a, real_inner_self_eq_norm_sq, sub_self]
  have w (i j : ι) : ‖u i - u j‖ ^ 2 = (κ - α ^ 2) * ‖y i - y j‖ ^ 2 := by
    rw [yy, uy, norm_sub_sq_real, inner_smul_right, real_inner_comm, a, b, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have y0 : y (q 0) = 0 := by simp [hy]
  have u0 : u (q 0) = 0 := by simp [hu, y0]
  have p0 (i : ι) : ⟪y i, u i⟫ = 0 := by simpa [y0, u0] using p i (q 0)
  have w0 (i : ι) : ‖u i‖ ^ 2 = (κ - α ^ 2) * ‖y i‖ ^ 2 := by simpa [y0, u0] using w i (q 0)
  have skew (i j : ι) : ⟪y i, u j⟫ = -⟪y j, u i⟫ := by
    have := p i j
    rw [inner_sub_left, inner_sub_right, inner_sub_right, p0, p0] at this; linarith
  have gram (i j : ι) : ⟪u i, u j⟫ = (κ - α ^ 2) * ⟪y i, y j⟫ := by
    have := w i j
    rw [norm_sub_sq_real, norm_sub_sq_real, w0, w0] at this; linarith
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => y (q i.succ) j
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => u (q i.succ) j
  have hY : Y.det ≠ 0 := by simp only [Y, hy]; exact span
  have dot (c d : EuclideanSpace ℝ (Fin 3)) : ∑ k, c k * d k = ⟪c, d⟫ := by simp [PiLp.inner_apply, mul_comm]
  have e1 : (Y * Uᵀ)ᵀ = -(Y * Uᵀ) := by
    ext i j
    rw [transpose_apply, Matrix.neg_apply, mul_apply, mul_apply]
    simp only [transpose_apply, Y, U, of_apply, dot]
    exact skew _ _
  have e2 : U * Uᵀ = (κ - α ^ 2) • (Y * Yᵀ) := by
    ext i j
    rw [Matrix.smul_apply, mul_apply, mul_apply, smul_eq_mul]
    simp only [transpose_apply, Y, U, of_apply, dot]
    exact gram _ _
  have d1 : U.det = 0 := by
    have := congrArg det e1
    rw [det_transpose, det_neg, det_mul, det_transpose, Fintype.card_fin] at this
    have : Y.det * U.det = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hY
  have k : κ - α ^ 2 = 0 := by
    have := congrArg det e2
    rw [det_mul, d1, zero_mul, det_smul, det_mul, det_transpose, Fintype.card_fin] at this
    exact pow_eq_zero_iff three_ne_zero |>.1 ((mul_eq_zero.1 this.symm).resolve_right (mul_ne_zero hY hY))
  have z (i j : ι) : v i - v j = α • (x i - x j) := by
    have := w i j
    rw [k, zero_mul, uy] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  have tr : trend x v = α * size x := by
    simp only [trend, size, mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => a i j
  have ra : rate v = α ^ 2 * size x := by
    simp only [rate, size, mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [b, sub_eq_zero.1 k]
  exact ⟨α, z, by rw [spare, tr, ra]; ring, fun t => by rw [size_at, tr, ra]; ring⟩

/-! ## On E8 -/

open E8Substrate E8Substrate.Lattices E8Action.ClockRing Space TickSpeeds

/-- Two axes and their opposite ticks, in the order of a turn. -/
def around : Fin 4 → V := ![![2, 2, 3, 4, 3, 2, 2, 1], ![2, 2, 3, 4, 3, 2, 1, 1], ![0, -1, -1, -2, -2, -2, -2, -1], ![0, -1, -1, -2, -2, -2, -1, -1]]

/-- **A square that turns, grows, speeds up and keeps its shape.** Node `i` starts at one corner and goes to the next. -/
theorem plane_turns : (∀ i, around i ∈ ticks) ∧ (∀ i, far (around i - around (i + 1)) = 8) ∧
    ∀ (n : ℤ) (i j : Fin 4), far ((around i + n • around (i + 1)) - (around j + n • around (j + 1))) = (1 + n ^ 2) * far (around i - around j) := by
  refine ⟨by decide +kernel, by decide +kernel, fun n i j => ?_⟩
  have r : ∀ i j : Fin 4, far (around (i + 1) - around (j + 1)) = far (around i - around j) ∧
      place (around i - around j) 0 * place (around (i + 1) - around (j + 1)) 0 + place (around i - around j) 1 * place (around (i + 1) - around (j + 1)) 1 + place (around i - around j) 2 * place (around (i + 1) - around (j + 1)) 2 = 0 := by decide +kernel
  obtain ⟨a, b⟩ := r i j
  have e : (around i + n • around (i + 1)) - (around j + n • around (j + 1)) = (around i - around j) + n • (around (i + 1) - around (j + 1)) := by rw [smul_sub]; abel
  have s (d : V) : place (n • d) = n • place d := funext fun k => by simp only [place, pairing, Pi.smul_apply, smul_dotProduct]
  rw [e]
  unfold far at a ⊢
  rw [place_add, s]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination n ^ 2 * a + 2 * n * b

omit [Fintype ι] [InnerProductSpace ℝ W] in
/-- **The sign of the steps is the direction of time.** Step, flip, step, flip: back where it was. -/
theorem back (x v : ι → W) : (x + v) + -v = x := add_neg_cancel_right x v

theorem back_odd (x v : ι → W) : trend x (-v) = -trend x v ∧ rate (-v) = rate v := by
  constructor
  · simp only [trend, Pi.neg_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← inner_neg_right]; congr 1; abel
  · simp only [rate, Pi.neg_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← norm_neg]; congr 2; abel

/-- **On the axes the other tick reverses the relative steps.** -/
theorem axis_back : ∀ r ∈ RestTicks.spacetimeTicks, RestTicks.rest - r ∈ RestTicks.spacetimeTicks := by decide +kernel

/-- **The tetrahedron cannot be reversed by ticks**, whatever common step is added. -/
theorem corner_no_back : ¬ ∃ a ∈ ticks, ∃ b ∈ ticks, place a - place b = -(Seed.corner 0 - Seed.corner 1) ∧ ∃ c ∈ ticks, place a - place c = -(Seed.corner 0 - Seed.corner 2) ∧
    ∃ d ∈ ticks, place a - place d = -(Seed.corner 0 - Seed.corner 3) := by decide +kernel

end PMCosmology.Quadratic
