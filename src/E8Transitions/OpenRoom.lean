import E8Transitions.SilentPair
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Do the two part for good on open E8?

`SilentReturn`: on finitely many addresses each closed step comes back near its start. The addresses modulo 43 of `ClockStep.on_e8` are finite only so that the matrices are. The addresses of E8 have no end. This module takes the open line of places along an axis.

**The two part for good, if they move.** The pair has the momenta `q` and `−q` along an axis, in a packet `g`. The amplitude to find them `x` places apart after `n` ticks is `apart`, the sum over the packet of `exp(i q x − 2 i n E(q))`. `E` is the rate of `RootHop` (`axis_rate`).
* `faster`: `E` rises with `q` for all `0 < q < π`. So no wave of the packet stands still.
* `thin_of`: the amplitude is at most `C / n`, at each separation.
* `parts`: **so the sum of all chances to meet is finite, and what is left of it after the tick `N` goes to zero.** This is what `PairBirth.undone_tail` asks for, and here it is no premise.

**The way back** (`light_parts`). A pair that ends gives two waves of light, and these part for good in the same way. So a decay on open E8 stays, with nothing lost. This is the fresh room of `PersistenceMechanics.DecayRoom`. `thin_of` and `parts_of` hold for each rate that rises over the packet.

**What makes the difference is room**, and not the step: the same step comes back on a ring.

**Limits.** The packet is along one axis, and it is wide across. It is smooth, and it is zero at the ends of a range of momenta inside `0 < q < π`. So a pair that is made exactly at rest is not in it. The spin factors are part of `g`. The two do not act on each other after the event. The chance is the one to be found together at a tick, with no look before.
-/

noncomputable section
namespace E8Transitions.OpenRoom
open RootHop SilentPair Filter Topology MeasureTheory intervalIntegral

/-! ## The rate along an axis -/

/-- The square of the rate. -/
def square (m q : ℝ) : ℝ := 32 * Real.sin q ^ 2 + (m + 8 * (1 - Real.cos q)) ^ 2

/-- **It is the rate of the step of matter.** -/
theorem axis_rate (m q : ℝ) : omega m q = Real.sqrt (square m q) := by
  have l : lift 1 m (K q) = m + 8 * (1 - Real.cos q) := by
    simp [lift, K, SilentLight.six, Fin.sum_univ_succ]; ring
  rw [omega, rate, axis, l, square]
  congr 1
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [K, Fin.sum_univ_three, Matrix.cons_val]
  linear_combination 16 * Real.sin q ^ 2 * s

theorem square_pos {m : ℝ} (hm : 0 < m) (q : ℝ) : 0 < square m q := by
  have := Real.cos_le_one q
  have : 0 < m + 8 * (1 - Real.cos q) := by linarith
  unfold square; positivity

/-- How fast the rate rises with the momentum. -/
def speed (m q : ℝ) : ℝ := 8 * Real.sin q * (8 + m - 4 * Real.cos q) / omega m q

theorem rate_deriv {m : ℝ} (hm : 0 < m) (q : ℝ) : HasDerivAt (omega m) (speed m q) q := by
  have d : HasDerivAt (square m) (2 * (8 * Real.sin q * (8 + m - 4 * Real.cos q))) q := by
    have a := ((Real.hasDerivAt_sin q).pow 2).const_mul 32
    have b := (((((Real.hasDerivAt_cos q).const_sub 1).const_mul 8).const_add m).pow 2)
    refine (a.add b).congr_deriv ?_
    norm_num; ring
  have e := d.sqrt (square_pos hm q).ne'
  rw [show omega m = fun q => Real.sqrt (square m q) from funext (axis_rate m)]
  refine e.congr_deriv ?_
  rw [speed, axis_rate]; field_simp

/-- **No wave with `0 < q < π` stands still.** -/
theorem faster {m q : ℝ} (hm : 0 < m) (h0 : 0 < q) (h1 : q < Real.pi) : 0 < speed m q := by
  have s := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have c := Real.cos_le_one q
  have o : 0 < omega m q := by rw [axis_rate]; exact Real.sqrt_pos.2 (square_pos hm q)
  have : 0 < 8 + m - 4 * Real.cos q := by linarith
  unfold speed; positivity

/-! ## Any rate that rises -/

/-- The amplitude of two that leave with `q` and `−q`, each at the rate `E q`, to be `x` places apart after `n` ticks. The packet `g` has the momenta between `a` and `b`. -/
def between (E : ℝ → ℝ) (a b : ℝ) (g : ℝ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  ∫ q in a..b, g q * Complex.exp (Complex.I * (q * x : ℝ)) * Complex.exp (((-2 * n * E q : ℝ) : ℂ) * Complex.I)

/-- **The amplitude thins out**, for each rate `E` that rises at the speed `v` over the whole packet. -/
theorem thin_of {E v : ℝ → ℝ} {a b : ℝ} (rise : ∀ q, HasDerivAt E (v q) q) (vsm : ContDiff ℝ 1 v) (hab : a ≤ b) (up : ∀ q ∈ Set.Icc a b, 0 < v q) {g : ℝ → ℂ} (smooth : ContDiff ℝ 1 g) (ga : g a = 0) (gb : g b = 0) (x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖between E a b g x n‖ * n ≤ C := by
  let G : ℝ → ℂ := fun q => g q * Complex.exp (Complex.I * (q * x : ℝ))
  have Gs : ContDiff ℝ 1 G := by
    refine smooth.mul (ContDiff.cexp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const))))
  have vs : ContDiff ℝ 1 fun q => ((v q : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp vsm
  have inside : ∀ q ∈ Set.uIcc a b, 0 < v q := fun q hq => by
    rw [Set.uIcc_of_le hab] at hq; exact up q hq
  have v0 : ∀ q ∈ Set.uIcc a b, ((v q : ℝ) : ℂ) ≠ 0 := fun q hq => by exact_mod_cast (inside q hq).ne'
  let u : ℝ → ℂ := fun q => G q / v q
  let u' : ℝ → ℂ := fun q => (deriv G q * v q - G q * deriv (fun q => ((v q : ℝ) : ℂ)) q) / (v q : ℂ) ^ 2
  have du : ∀ q ∈ Set.uIcc a b, HasDerivAt u (u' q) q := fun q hq =>
    ((Gs.differentiable one_ne_zero q).hasDerivAt).div ((vs.differentiable one_ne_zero q).hasDerivAt) (v0 q hq)
  have cu' : ContinuousOn u' (Set.uIcc a b) := by
    refine ContinuousOn.div (Continuous.continuousOn ?_) (Continuous.continuousOn (vs.continuous.pow 2)) fun q hq => pow_ne_zero 2 (v0 q hq)
    exact ((Gs.continuous_deriv le_rfl).mul vs.continuous).sub (Gs.continuous.mul (vs.continuous_deriv le_rfl))
  refine ⟨∫ q in a..b, ‖u' q‖, integral_nonneg hab fun q _ => norm_nonneg _, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using integral_nonneg hab fun q _ => norm_nonneg (u' q)
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let w : ℝ → ℂ := fun q => Complex.exp (((-2 * n * E q : ℝ) : ℂ) * Complex.I)
  let w' : ℝ → ℂ := fun q => w q * (((-2 * n * v q : ℝ) : ℂ) * Complex.I)
  have dw : ∀ q ∈ Set.uIcc a b, HasDerivAt w (w' q) q := fun q _ => by
    have := (((rise q).const_mul (-2 * n : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    exact this
  have cw : Continuous w := by
    have : Continuous (E) := continuous_iff_continuousAt.2 fun q => (rise q).continuousAt
    simp only [w]; fun_prop
  have cw' : Continuous w' := by
    have : Continuous (v) := vsm.continuous
    simp only [w']; fun_prop
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul du dw cu'.intervalIntegrable (cw'.intervalIntegrable a b)
  have ua : u a = 0 := by simp [u, G, ga]
  have ub : u b = 0 := by simp [u, G, gb]
  have left : ∫ q in a..b, u q * w' q = (-2 * n * Complex.I) * between E a b g x n := by
    rw [between, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun q hq => ?_
    have := v0 q hq
    simp only [u, w', w, G]
    push_cast
    field_simp
  rw [ua, ub, zero_mul, zero_mul, sub_zero, zero_sub, left] at parts
  have size : ‖(-2 * n * Complex.I) * between E a b g x n‖ ≤ ∫ q in a..b, ‖u' q‖ := by
    rw [parts, norm_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (le_of_eq (integral_congr fun q _ => ?_))
    simp only [norm_mul, w, Complex.norm_exp_ofReal_mul_I, mul_one]
  have e : ‖(-2 * n * Complex.I : ℂ)‖ = 2 * n := by simp
  rw [norm_mul, e] at size
  nlinarith [norm_nonneg (between E a b g x n), mul_nonneg (norm_nonneg (between E a b g x n)) (Nat.cast_nonneg (α := ℝ) n)]

/-- **Two that move part for good**: the sum of all chances to be found `x` places apart is finite, and what is left of it goes to zero. -/
theorem parts_of {E v : ℝ → ℝ} {a b : ℝ} (rise : ∀ q, HasDerivAt E (v q) q) (vsm : ContDiff ℝ 1 v) (hab : a ≤ b) (up : ∀ q ∈ Set.Icc a b, 0 < v q) {g : ℝ → ℂ} (smooth : ContDiff ℝ 1 g) (ga : g a = 0) (gb : g b = 0) (x : ℝ) :
    Summable (fun n => ‖between E a b g x n‖ ^ 2) ∧ Tendsto (fun N => ∑' n, ‖between E a b g x (n + N)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, C0, hC⟩ := thin_of rise vsm hab up smooth ga gb x
  refine ⟨?_, tendsto_sum_nat_add fun n => ‖between E a b g x n‖ ^ 2⟩
  have s : Summable fun n : ℕ => C ^ 2 * (1 / (n : ℝ) ^ 2) := (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _
  refine (summable_nat_add_iff 1).1 (.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((summable_nat_add_iff 1).2 s))
  have p : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have := pow_le_pow_left₀ (by positivity) (hC (n + 1)) 2
  rw [mul_pow] at this
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  exact this

/-! ## A pair of matter -/

/-- The amplitude for a pair of matter. -/
def apart (m a b : ℝ) (g : ℝ → ℂ) (x : ℝ) (n : ℕ) : ℂ := between (omega m) a b g x n

theorem speed_diff {m : ℝ} (hm : 0 < m) : ContDiff ℝ 1 (speed m) := by
  have o : ContDiff ℝ 1 (omega m) := by
    rw [show omega m = fun q => Real.sqrt (square m q) from funext (axis_rate m)]
    refine ContDiff.sqrt ?_ fun q => (square_pos hm q).ne'
    unfold square; fun_prop
  unfold speed
  refine ContDiff.div ?_ o fun q => ?_
  · fun_prop
  · rw [axis_rate]; exact (Real.sqrt_pos.2 (square_pos hm q)).ne'

/-- **A pair that moves parts for good**: the sum of all chances to be found `x` places apart is finite, and what is left of it after the tick `N` goes to zero. With `x = 0` this is to meet. -/
theorem parts {m a b : ℝ} (hm : 0 < m) (h0 : 0 < a) (hab : a ≤ b) (h1 : b < Real.pi) {g : ℝ → ℂ} (smooth : ContDiff ℝ 1 g) (ga : g a = 0) (gb : g b = 0) (x : ℝ) :
    Summable (fun n => ‖apart m a b g x n‖ ^ 2) ∧ Tendsto (fun N => ∑' n, ‖apart m a b g x (n + N)‖ ^ 2) atTop (𝓝 0) :=
  parts_of (rate_deriv hm) (speed_diff hm) hab (fun q hq => faster hm (by linarith [hq.1]) (by linarith [hq.2])) smooth ga gb x

/-! ## A pair that ends as light -/

/-- The rate of light along an axis that is as fast as matter at long waves. -/
def lightRate (k : ℝ) : ℝ := 16 * Real.sqrt 2 * Real.sin (k / 4)

/-- **It is the rate of the triangles**: its square is `64` times the cost `4 (1 − cos (k/2))` of `SilentPair.light_mode`. -/
theorem light_square (k : ℝ) : lightRate k ^ 2 = 64 * (4 * (1 - Real.cos (k / 2))) := by
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have c := Real.cos_two_mul (k / 4)
  have t := Real.sin_sq_add_cos_sq (k / 4)
  rw [show 2 * (k / 4) = k / 2 by ring] at c
  rw [lightRate, mul_pow, mul_pow, s, c]; linear_combination -(512 : ℝ) * t + 1024 * t

theorem light_deriv (k : ℝ) : HasDerivAt lightRate (4 * Real.sqrt 2 * Real.cos (k / 4)) k := by
  have := (((hasDerivAt_id' k).div_const 4).sin).const_mul (16 * Real.sqrt 2)
  exact this.congr_deriv (by ring)

/-- **A decay is for good.** A pair that ended as two waves of light, with the momenta `k` and `−k`, has a finite sum of all chances that the two waves are found together again. So on open E8 the way back closes by itself, and nothing has to be lost. -/
theorem light_parts {a b : ℝ} (h0 : 0 < a) (hab : a ≤ b) (h1 : b < Real.pi) {g : ℝ → ℂ} (smooth : ContDiff ℝ 1 g) (ga : g a = 0) (gb : g b = 0) (x : ℝ) :
    Summable (fun n => ‖between lightRate a b g x n‖ ^ 2) ∧ Tendsto (fun N => ∑' n, ‖between lightRate a b g x (n + N)‖ ^ 2) atTop (𝓝 0) := by
  refine parts_of light_deriv (by fun_prop) hab (fun k hk => ?_) smooth ga gb x
  have := Real.cos_pos_of_mem_Ioo (show k / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hk.1, Real.pi_pos], by linarith [hk.2, Real.pi_pos]⟩)
  positivity

end E8Transitions.OpenRoom
