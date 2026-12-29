import PMCosmology.Sky.LoadedLight

/-!
# A ruler in the sky

Many pairs in the sky have one same distance `L`. It is seen in two ways: across, as an angle, and along, as a difference of the shift. Does a sky on E8 carry such a ruler, and what does it show?

**It is carried.** `scaled`: if a length obeys the law of `OneLaw`, then so does each multiple of it, with the load that belongs to it. So in an even sky all distances grow by one factor, and a ruler that is laid down once grows with them. With no load this is `Space.scaling_in_space`.

**What if its length is not known, or not one length for all time?** Then compare the two ways at one shift. The angle is `L / (x sinh χ)` with `L` as it was then, and the difference of the shift is `L v K / x`.
* `length_drops_out`: their ratio does not have `L`. It is `K v sinh χ` (`ratio`), and it is zero here and grows with the shift.
* `empty_ratio`: with no load it is `(K² − 1)/2`, with no free number.
* `matter_raises`: **with even matter it is larger, for each amount, at each shift up to `K = 3 + 2√2`**, which is `z = 4.8`. `dust`: the curve that is used is the solution of `OneLaw` in units where `E = 1`. `LoadedLight.dust_ray` gives the ray on it, with the angle `2 (a − b)`, for each amount and each source after the start.

**So the least that E8 allows is `(K² − 1)/2`.** This test needs no length, no brightness and no rate now. The result is in the OVERVIEW (`tools/supernova_test.py`).

**Premises.** The ruler has the same length along and across. Light follows the metric of own clocks (`LoadedLight`). The matter is even.
-/

noncomputable section
namespace PMCosmology.Ruler
open E8Transitions
open Real

/-- **All lengths grow by one factor.** -/
theorem scaled {x v : ℝ → ℝ} {N Λ t₀ c : ℝ} (hc : 0 < c) (h : OneLaw.Falls x v N Λ t₀) : OneLaw.Falls (fun t => c * x t) (fun t => c * v t) (c ^ 3 * N) Λ t₀ := by
  refine ⟨fun t ht => mul_pos hc (h.pos t ht), fun t ht => (h.moves t ht).const_mul c, fun t ht => ((h.pulled t ht).const_mul c).congr_deriv ?_⟩
  have := (h.pos t ht).ne'
  unfold Differences.patch; field_simp

/-- What is seen along, over what is seen across, for the shift `K`, the speed `v` and the angle `χ`. -/
def ratio (K v χ : ℝ) : ℝ := K * v * sinh χ

/-- **The length of the ruler drops out.** -/
theorem length_drops_out {L x v K χ : ℝ} (hL : L ≠ 0) (hx : x ≠ 0) (hs : sinh χ ≠ 0) : (L * v * K / x) / (L / (x * sinh χ)) = ratio K v χ := by
  unfold ratio; field_simp

/-- **With no load.** Then `v = 1`, and the angle is the logarithm of the shift. -/
theorem empty_ratio {K : ℝ} (hK : 0 < K) : ratio K 1 (log K) = (K ^ 2 - 1) / 2 := by
  rw [ratio, sinh_eq, exp_neg, exp_log hK]; field_simp

/-- **The sky with even matter.** The length is `N/3 · sinh² u`, its speed `coth u`, and the angle grows by `2` for each unit of `u`. -/
theorem dust {N u : ℝ} (hN : 0 < N) (hu : 0 < u) :
    OneLaw.energy N 0 (N / 3 * sinh u ^ 2) (cosh u / sinh u) = 1 ∧ HasDerivAt (fun u => N / 3 * sinh u ^ 2) (2 * (N / 3 * sinh u ^ 2) * (cosh u / sinh u)) u := by
  have s := (sinh_pos_iff.2 hu).ne'
  have n := hN.ne'
  constructor
  · unfold OneLaw.energy
    rw [div_pow, cosh_sq]; field_simp; ring
  · refine (((hasDerivAt_sinh u).fun_pow 2).const_mul (N / 3)).congr_deriv ?_
    push_cast; field_simp

/-- **Matter raises the ratio.** `a` is now and `b` is then. -/
theorem matter_raises {a b : ℝ} (hb : 0 < b) (ab : b < a) (near : sinh a / sinh b ≤ 1 + √2) :
    ((sinh a ^ 2 / sinh b ^ 2) ^ 2 - 1) / 2 ≤ ratio (sinh a ^ 2 / sinh b ^ 2) (cosh b / sinh b) (2 * (a - b)) := by
  have B := sinh_pos_iff.2 hb
  have d1 := one_le_cosh b
  have c0 := cosh_pos a
  have d0 := cosh_pos b
  have cs := cosh_sq a
  have ds := cosh_sq b
  set r := sinh a / sinh b with hr
  have A : sinh a = r * sinh b := by rw [hr]; field_simp
  have r1 : 1 < r := by rw [hr, one_lt_div B]; exact sinh_lt_sinh.2 ab
  have r2 : r ^ 2 - 2 * r - 1 ≤ 0 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  set B' := sinh b
  set c := cosh a
  set d := cosh b
  rw [A] at cs
  have cd : d ≤ c := by
    refine (pow_le_pow_iff_left₀ d0.le c0.le two_ne_zero).1 ?_
    have : B' ^ 2 * 1 ≤ B' ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    nlinarith
  have cr : c ≤ r * d := by
    refine (pow_le_pow_iff_left₀ c0.le (by positivity) two_ne_zero).1 ?_
    nlinarith
  have key : (r ^ 2 + 1) * (r * d + c) ^ 2 ≤ 4 * r ^ 3 * (c * d) + 4 * r ^ 2 * d ^ 2 := by
    have e : 4 * r ^ 3 * (c * d) + 4 * r ^ 2 * d ^ 2 - (r ^ 2 + 1) * (r * d + c) ^ 2 = (r * d - c) * ((r ^ 2 + 1) * (c - d) + (r + 1) * (1 + 2 * r - r ^ 2) * d) := by ring
    have : 0 ≤ (r * d - c) * ((r ^ 2 + 1) * (c - d) + (r + 1) * (1 + 2 * r - r ^ 2) * d) := by
      refine mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) d0.le))
    linarith
  have w : ratio (sinh a ^ 2 / B' ^ 2) (d / B') (2 * (a - b)) = 2 * r ^ 2 * d * (r * d - c) * (c * d - r * B' ^ 2) := by
    rw [ratio, sinh_two_mul, sinh_sub, cosh_sub, A]
    change (r * B') ^ 2 / B' ^ 2 * (d / B') * (2 * (r * B' * d - c * B') * (c * d - r * B' * B')) = _
    field_simp
  have q : sinh a ^ 2 / B' ^ 2 = r ^ 2 := by rw [hr, div_pow]
  rw [w, q]
  have S : 0 < r * d + c := by positivity
  have f1 : (r * d - c) * (r * d + c) = r ^ 2 - 1 := by nlinarith
  have f2 : (c * d - r * B' ^ 2) * (r * d + c) = r * (r * d + c) - d * (r ^ 2 - 1) := by
    have : B' ^ 2 = d ^ 2 - 1 := by linarith
    rw [this]; linear_combination (-d) * f1
  have g : 0 ≤ (r ^ 2 - 1) / 2 * (4 * r ^ 3 * (c * d) + 4 * r ^ 2 * d ^ 2 - (r ^ 2 + 1) * (r * d + c) ^ 2) := mul_nonneg (by nlinarith) (by linarith)
  have m : (2 * r ^ 2 * d * (r * d - c) * (c * d - r * B' ^ 2) - ((r ^ 2) ^ 2 - 1) / 2) * (r * d + c) ^ 2
      = (r ^ 2 - 1) / 2 * (4 * r ^ 3 * (c * d) + 4 * r ^ 2 * d ^ 2 - (r ^ 2 + 1) * (r * d + c) ^ 2) := by
    have : (2 * r ^ 2 * d * (r * d - c) * (c * d - r * B' ^ 2)) * (r * d + c) ^ 2 = 2 * r ^ 2 * d * ((r * d - c) * (r * d + c)) * ((c * d - r * B' ^ 2) * (r * d + c)) := by ring
    rw [sub_mul, this, f1, f2]; ring
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left (m ▸ g) (by positivity))

end PMCosmology.Ruler
