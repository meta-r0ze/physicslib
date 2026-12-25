import E8Action.CarrierPair

/-!
# The step to the corners, and the speed of light

The fermion of `ForwardStep` uses the six ticks along the axes and goes `1/√3` of a hop for each tick. The two ends of a link message are spinor carriers and go to corners (`E8Transitions.LinkMessage.half`): half a hop along each axis. So the two machines do not have one speed. Here the fermion steps to corners too.

**The step** (`walk`). Half a hop along axis 0, then along axis 1, then along axis 2, and the spin says which way. Three half hops are one step to a corner of the cube. There are two components, and no coin and no number to choose.
* `half_split`: each factor is a sum of two steps, one each way. `walk_unitary`: the step is exactly unitary.
* `walk_wave`: `cos ω = c₀ c₁ c₂ − s₀ s₁ s₂`, with `c` and `s` the cosine and sine of half of the phase for a hop.
* `on_axis`: along an axis `cos ω = cos (k/2)`. This is half a hop for each tick at each wavelength, the same as an end of a message.
* `speed`: in long waves `ω² = |k|²/4` in all directions. **Half a hop for each tick, with no preferred direction.**

**A pair has the speed of its parts, for any step** (`pair_wave`). Two parts of one kind share the momentum, and their joint record goes from `M` to `U M Uᵀ`. If both have the phase `ω`, the record turns by `2ω`. `same_speed`: with half of the momentum for each part it has the speed of one part.
* `pair_across`: it is a transverse wave: with the metric `eps` of the spin it has no part along the turn of the step.
* `pair_even`: it does not change if the two parts change places.
* `offset_wave`: the record `U M Uᴴ` is another thing. There the second part goes the opposite way, so its phase follows the offset of the two parts and not their common motion.

**What speaks against it.** `twin`: at `k = (π, π, −π)` the step has a second wave with `ω = 0`. `ForwardStep.one_rest` has none.

**It is not the step of a matter channel.** `ParticleAction.MatterStep`: a channel has four forward corners and not eight, and a lossless step to them needs four states and not two. What stays is `pair_wave`: a pair has the speed of its parts, for any step.
-/

noncomputable section
open Matrix Filter Topology
namespace E8Action.CornerStep

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

/-- The three directions of a spin. -/
def sigma : Fin 3 → Two := ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Half a hop along axis `j`, with the phase `t` for a whole hop. -/
def halfHop (j : Fin 3) (t : ℝ) : Two := (Real.cos (t / 2) : ℂ) • 1 - (Complex.I * Real.sin (t / 2)) • sigma j

theorem sigma_facts (j : Fin 3) : sigma j * sigma j = 1 ∧ (sigma j)ᴴ = sigma j := by
  constructor <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [sigma, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **Half a hop is two steps**, one each way, each with one state of the spin. -/
theorem half_split (j : Fin 3) (t : ℝ) : halfHop j t = Complex.exp (-(Complex.I * (t / 2))) • ((1 / 2 : ℂ) • (1 + sigma j)) + Complex.exp (Complex.I * (t / 2)) • ((1 / 2 : ℂ) • (1 - sigma j)) := by
  have a : Complex.exp (-(Complex.I * (t / 2))) = Real.cos (t / 2) - Complex.I * Real.sin (t / 2) := by
    rw [show -(Complex.I * ((t : ℂ) / 2)) = ((-(t / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have b : Complex.exp (Complex.I * (t / 2)) = Real.cos (t / 2) + Complex.I * Real.sin (t / 2) := by
    rw [show Complex.I * ((t : ℂ) / 2) = ((t / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [halfHop, a, b]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem half_unitary (j : Fin 3) (t : ℝ) : (halfHop j t)ᴴ * halfHop j t = 1 := by
  have p : (Real.cos (t / 2) : ℂ) ^ 2 + (Real.sin (t / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
  have h : (halfHop j t)ᴴ = (Real.cos (t / 2) : ℂ) • 1 + (Complex.I * Real.sin (t / 2)) • sigma j := by
    rw [halfHop, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, (sigma_facts j).2, conjTranspose_one]
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul, sub_neg_eq_add]
  rw [h, halfHop]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, (sigma_facts j).1]
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 : Two) x y * p - (Real.sin (t / 2) : ℂ) ^ 2 * (1 : Two) x y * Complex.I_sq

/-- **The step to the corners.** -/
def walk (k : Fin 3 → ℝ) : Two := halfHop 0 (k 0) * halfHop 1 (k 1) * halfHop 2 (k 2)

theorem walk_unitary (k : Fin 3 → ℝ) : (walk k)ᴴ * walk k = 1 := by
  rw [walk, conjTranspose_mul, conjTranspose_mul]
  calc _ = (halfHop 2 (k 2))ᴴ * ((halfHop 1 (k 1))ᴴ * ((halfHop 0 (k 0))ᴴ * halfHop 0 (k 0)) * halfHop 1 (k 1)) * halfHop 2 (k 2) := by simp only [mul_assoc]
    _ = 1 := by rw [half_unitary, mul_one, half_unitary, mul_one, half_unitary]

/-- Half of the trace: the cosine of the phase for each tick. -/
def wave (k : Fin 3 → ℝ) : ℝ := ∏ j, Real.cos (k j / 2) - ∏ j, Real.sin (k j / 2)

theorem wave_eq (k : Fin 3 → ℝ) : wave k = Real.cos (k 0 / 2) * Real.cos (k 1 / 2) * Real.cos (k 2 / 2) - Real.sin (k 0 / 2) * Real.sin (k 1 / 2) * Real.sin (k 2 / 2) := by
  simp only [wave, Fin.prod_univ_three]

theorem walk_trace (k : Fin 3 → ℝ) : (walk k).trace = 2 * (wave k : ℂ) ∧ (walk k).det = 1 := by
  have p (j : Fin 3) : (Real.cos (k j / 2) : ℂ) ^ 2 + (Real.sin (k j / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (k j / 2)
  have d (j : Fin 3) : (halfHop j (k j)).det = 1 := by
    rw [← p j]
    fin_cases j <;> simp [halfHop, sigma, Matrix.det_fin_two] <;> ring_nf <;> simp [Complex.I_sq]
  refine ⟨?_, by rw [walk, det_mul, det_mul, d, d, d, one_mul, one_mul]⟩
  simp only [walk, halfHop, sigma, wave_eq, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val, of_apply]
  push_cast
  simp
  ring_nf
  simp [Complex.I_pow_four]

/-- **The cone.** `e^{−iω}` is a phase of the step exactly if `cos ω = wave k`. -/
theorem walk_wave (k : Fin 3 → ℝ) (ω : ℝ) : (walk k - Complex.exp (-(Complex.I * ω)) • (1 : Two)).det = 0 ↔ Real.cos ω = wave k := by
  have g (U : Two) (z : ℂ) : (U - z • (1 : Two)).det = z ^ 2 - z * U.trace + U.det := by simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  obtain ⟨t, d⟩ := walk_trace k
  have e : Complex.exp (-(Complex.I * ω)) * Complex.exp (Complex.I * ω) = 1 := by rw [← Complex.exp_add]; simp
  have c : (2 : ℂ) * Real.cos ω = Complex.exp (Complex.I * ω) + Complex.exp (-(Complex.I * ω)) := by
    rw [Complex.ofReal_cos, Complex.two_cos]; ring_nf
  have z := Complex.exp_ne_zero (-(Complex.I * (ω : ℂ)))
  rw [g, t, d]
  constructor
  · intro h
    have : Complex.exp (-(Complex.I * ω)) * (2 * (Real.cos ω : ℂ) - 2 * wave k) = 0 := by rw [c]; linear_combination h + e
    have := (mul_eq_zero.1 this).resolve_left z
    exact_mod_cast (by linear_combination this / 2 : (Real.cos ω : ℂ) = wave k)
  · intro h
    have h' : (Real.cos ω : ℂ) = wave k := by exact_mod_cast h
    rw [← h']
    linear_combination (-Complex.exp (-(Complex.I * ω))) * c - e

/-- **Along an axis: half a hop for each tick**, at each wavelength. -/
theorem on_axis (j : Fin 3) (t : ℝ) : wave (Pi.single j t) = Real.cos (t / 2) := by fin_cases j <;> simp [wave_eq]

/-- **A twin.** A second place with phase zero. -/
theorem twin : wave ![Real.pi, Real.pi, -Real.pi] = 1 := by simp [wave_eq, neg_div]

/-! ## Long waves -/

theorem small_cos (a : ℝ) : Tendsto (fun t : ℝ => (1 - Real.cos (t * a)) / t ^ 2) (𝓝[≠] 0) (𝓝 (a ^ 2 / 2)) := by
  have s : Tendsto (fun t : ℝ => Real.sin (t * (a / 2)) / t) (𝓝[≠] 0) (𝓝 (a / 2)) := by
    have h : HasDerivAt (fun t : ℝ => Real.sin (t * (a / 2))) (a / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a / 2)).sin
    simpa [hasDerivAt_iff_tendsto_slope, slope_fun_def_field] using h
  have := (s.pow 2).const_mul 2
  rw [show 2 * (a / 2) ^ 2 = a ^ 2 / 2 by ring] at this
  refine this.congr' (eventually_of_mem self_mem_nhdsWithin fun t _ => ?_)
  have e : Real.cos (t * a) = 1 - 2 * Real.sin (t * (a / 2)) ^ 2 := by
    rw [show t * a = 2 * (t * (a / 2)) by ring, Real.cos_two_mul, Real.cos_sq']; ring
  simp only [e, div_pow]; ring

/-- **The speed in long waves is half a hop for each tick, in all directions**: `1 − cos ω` goes as `|k/2|²/2`. -/
theorem speed (k : Fin 3 → ℝ) : Tendsto (fun t : ℝ => (1 - wave (t • k)) / t ^ 2) (𝓝[≠] 0) (𝓝 (((k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) / 4) / 2)) := by
  have co (a : ℝ) : Tendsto (fun t : ℝ => Real.cos (t * a)) (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous fun t : ℝ => Real.cos (t * a) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have si (a : ℝ) : Tendsto (fun t : ℝ => Real.sin (t * a) / t) (𝓝[≠] 0) (𝓝 a) := by
    have h : HasDerivAt (fun t : ℝ => Real.sin (t * a)) a 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).sin
    simpa [hasDerivAt_iff_tendsto_slope, slope_fun_def_field] using h
  have s0 (a : ℝ) : Tendsto (fun t : ℝ => Real.sin (t * a)) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => Real.sin (t * a) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have main := (((small_cos (k 0 / 2)).add ((co (k 0 / 2)).mul (small_cos (k 1 / 2)))).add (((co (k 0 / 2)).mul (co (k 1 / 2))).mul (small_cos (k 2 / 2)))).add (((si (k 0 / 2)).mul (si (k 1 / 2))).mul (s0 (k 2 / 2)))
  rw [show (k 0 / 2) ^ 2 / 2 + 1 * ((k 1 / 2) ^ 2 / 2) + 1 * 1 * ((k 2 / 2) ^ 2 / 2) + k 0 / 2 * (k 1 / 2) * 0 = ((k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) / 4) / 2 by ring] at main
  refine main.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
  have : t ≠ 0 := ht
  simp only [wave_eq, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  field_simp
  ring

/-! ## Two parts -/

/-- The metric of the spin. It turns a record of two parts into a sum of the three directions and one number. -/
def eps : Two := !![0, 1; -1, 0]

/-- **A pair of one kind turns by twice the phase of a part**, for any step. -/
theorem pair_wave (U : Two) {v : Fin 2 → ℂ} {z : ℂ} (hv : U *ᵥ v = z • v) : U * vecMulVec v v * Uᵀ = z ^ 2 • vecMulVec v v := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hv, smul_vecMulVec, vecMulVec_smul, smul_smul, sq]

theorem pair_even (v : Fin 2 → ℂ) : (vecMulVec v v)ᵀ = vecMulVec v v := by
  ext i j; simp [vecMulVec_apply, mul_comm]

/-- **It is at a right angle to the turn of the step.** -/
theorem pair_across (U : Two) {v : Fin 2 → ℂ} {z : ℂ} (hv : U *ᵥ v = z • v) : (vecMulVec v v * eps).trace = 0 ∧ (U * (vecMulVec v v * eps)).trace = 0 := by
  have t : (vecMulVec v v * eps).trace = 0 := by simp [Matrix.trace_fin_two, Matrix.mul_apply, vecMulVec_apply, eps]; ring
  exact ⟨t, by rw [← mul_assoc, mul_vecMulVec, hv, smul_vecMulVec, smul_mul_assoc, trace_smul, t, smul_zero]⟩

/-- **The other record follows the offset.** Parts that go to `p` and `q` give the phase of `p − q`. -/
theorem offset_wave {ι : Type*} [Fintype ι] (p : ι → ℝ) (A : ι → Two) (M : Two) :
    (∑ i, Complex.exp (-(Complex.I * p i)) • A i) * M * (∑ i, Complex.exp (-(Complex.I * p i)) • A i)ᴴ = ∑ i, ∑ j, Complex.exp (-(Complex.I * ((p i - p j : ℝ) : ℂ))) • (A i * M * (A j)ᴴ) := by
  rw [conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 2
  simp
  ring

/-- **The same speed.** If each part has the phase `c |k/2|`, the pair has the phase `c |k|`. -/
theorem same_speed (c : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : 2 * (c * ‖(1 / 2 : ℝ) • k‖) = c * ‖k‖ := by rw [norm_smul]; norm_num; ring

end E8Action.CornerStep
