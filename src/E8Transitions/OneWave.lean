import E8Transitions.SilentPair
import E8Transitions.OpenRoom

/-!
# One wave along an axis never has enough for a pair

`SilentPair.omega m q` is the rate of a silent matter wave with momentum
`q` along an axis.  `OpenRoom.axis_rate` identifies it with the length of
`(4√2 sin q, m + 8(1 − cos q))`.

For `m > 0`, `0 ≤ k ≤ π`, and any real `q`, the triangle inequality applied
to the two rates at `q` and `k − q` gives
`omega m q + omega m (k − q) > 16 √(1 − cos(k/2))`.
The right-hand side is the rate of light that is as fast as matter along the
axis.  So one wave of light along that axis never has enough phase for a pair.
-/

noncomputable section
namespace E8Transitions.OneWave
open SilentPair OpenRoom

/-- First coordinate of the matter rate vector at momentum `q`. -/
def vx (q : ℝ) : ℝ := 4 * Real.sqrt 2 * Real.sin q

/-- Second coordinate of the matter rate vector at momentum `q`. -/
def vy (m q : ℝ) : ℝ := m + 8 * (1 - Real.cos q)

lemma omega_eq_vec (m q : ℝ) :
    omega m q = Real.sqrt (vx q ^ 2 + vy m q ^ 2) := by
  rw [OpenRoom.axis_rate]
  unfold OpenRoom.square vx vy
  congr 1
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (4 * Real.sqrt 2 * Real.sin q) ^ 2 = 32 * Real.sin q ^ 2 := by
    rw [show 4 * Real.sqrt 2 * Real.sin q = 4 * Real.sqrt 2 * (Real.sin q) by ring]
    rw [mul_pow, mul_pow, h2]
    ring
  rw [hsq]

lemma dot_le_sqrt (a b c d : ℝ) :
    a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  by_cases h : a * c + b * d ≤ 0
  · exact h.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · rw [← Real.sqrt_mul (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
    have hp : (0 : ℝ) ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by positivity
    refine (Real.le_sqrt (by linarith) hp).mpr ?_
    nlinarith [sq_nonneg (a * d - b * c)]

lemma sqrt_add_le (a b c d : ℝ) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤
      Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have hd := dot_le_sqrt a b c d
  have hA := Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)
  have hB := Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 + d ^ 2)
  have hsq : (a + c) ^ 2 + (b + d) ^ 2 ≤
      (Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (a ^ 2 + b ^ 2), Real.sqrt_nonneg (c ^ 2 + d ^ 2), hA, hB]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

lemma pair_norm_bound (c d m s : ℝ) (hm : 0 < m) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hd1 : d ≤ 1) (hs : s ^ 2 = 1 - c ^ 2) :
    256 * (1 - c) <
      (8 * Real.sqrt 2 * s * d) ^ 2 + (2 * m + 16 * (1 - c * d)) ^ 2 := by
  have hpos : 0 < 1 + c ^ 2 := by positivity
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgd : 0 ≤ 1 - c * d := by nlinarith
  have hdiff : (1 + c ^ 2) *
      ((8 * Real.sqrt 2 * s * d) ^ 2 + (16 * (1 - c * d)) ^ 2) -
      256 * (1 - c ^ 2) = 128 * ((1 + c ^ 2) * d - 2 * c) ^ 2 := by
    rw [show (8 * Real.sqrt 2 * s * d) ^ 2 = 128 * s ^ 2 * d ^ 2 by
      rw [show 8 * Real.sqrt 2 * s * d = 8 * Real.sqrt 2 * (s * d) by ring]
      rw [mul_pow, mul_pow, h2]
      ring]
    rw [hs]
    ring
  have hge : 256 * (1 - c ^ 2) / (1 + c ^ 2) ≤
      (8 * Real.sqrt 2 * s * d) ^ 2 + (16 * (1 - c * d)) ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg ((1 + c ^ 2) * d - 2 * c)]
  have hratio : 256 * (1 - c) ≤ 256 * (1 - c ^ 2) / (1 + c ^ 2) := by
    rw [le_div_iff₀ hpos]
    have hc2 : c ^ 2 ≤ c := by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1)]
    nlinarith [hc2]
  have hstrict : (8 * Real.sqrt 2 * s * d) ^ 2 + (16 * (1 - c * d)) ^ 2 <
      (8 * Real.sqrt 2 * s * d) ^ 2 + (2 * m + 16 * (1 - c * d)) ^ 2 := by
    nlinarith [hm, hgd, sq_nonneg m]
  linarith

/-- **One wave along an axis never has enough for a pair.** -/
theorem one_wave_lt {m k q : ℝ} (hm : 0 < m) (hk0 : 0 ≤ k) (hkπ : k ≤ Real.pi) :
    16 * Real.sqrt (1 - Real.cos (k / 2)) < omega m q + omega m (k - q) := by
  let c := Real.cos (k / 2)
  let d := Real.cos (q - k / 2)
  let s := Real.sin (k / 2)
  have hpi := Real.pi_pos
  have hc0 : 0 ≤ c := by
    have hmem : k / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith
    simpa [c] using Real.cos_nonneg_of_mem_Icc hmem
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hd1 : d ≤ 1 := Real.cos_le_one _
  have hs2 : s ^ 2 = 1 - c ^ 2 := by
    simp only [s, c]
    rw [Real.sin_sq]
  have hsin : Real.sin q + Real.sin (k - q) = 2 * s * d := by
    have h := Real.sin_add_sin q (k - q)
    have h1 : (q + (k - q)) / 2 = k / 2 := by ring
    have h2 : (q - (k - q)) / 2 = q - k / 2 := by ring
    simpa [s, d, h1, h2] using h
  have hcos : Real.cos q + Real.cos (k - q) = 2 * c * d := by
    have h := Real.cos_add_cos q (k - q)
    have h1 : (q + (k - q)) / 2 = k / 2 := by ring
    have h2 : (q - (k - q)) / 2 = q - k / 2 := by ring
    simpa [c, d, h1, h2] using h
  have hxsum : vx q + vx (k - q) = 8 * Real.sqrt 2 * s * d := by
    simp only [vx]
    rw [← mul_add, hsin]
    ring
  have hysum : vy m q + vy m (k - q) = 2 * m + 16 * (1 - c * d) := by
    simp only [vy]
    linear_combination -8 * hcos
  have htri := sqrt_add_le (vx q) (vy m q) (vx (k - q)) (vy m (k - q))
  have hsum_omega : omega m q + omega m (k - q) =
      Real.sqrt (vx q ^ 2 + vy m q ^ 2) +
        Real.sqrt (vx (k - q) ^ 2 + vy m (k - q) ^ 2) := by
    rw [omega_eq_vec, omega_eq_vec]
  rw [hsum_omega]
  refine lt_of_lt_of_le ?_ htri
  have hrewrite : (vx q + vx (k - q)) ^ 2 + (vy m q + vy m (k - q)) ^ 2 =
      (8 * Real.sqrt 2 * s * d) ^ 2 + (2 * m + 16 * (1 - c * d)) ^ 2 := by
    rw [hxsum, hysum]
  rw [hrewrite]
  have hnon : 0 ≤ 16 * Real.sqrt (1 - c) := by
    have : 0 ≤ 1 - c := by linarith
    positivity
  refine (Real.lt_sqrt hnon).mpr ?_
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - c)]
  norm_num
  exact pair_norm_bound c d m s hm hc0 hc1 hd1 hs2

end E8Transitions.OneWave
