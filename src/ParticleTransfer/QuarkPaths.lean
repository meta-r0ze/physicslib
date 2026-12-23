import ParticleTransfer.CKM

/-!
Forward-compatible placements of the jump, and why the removal is read at the output.

The conjugate event's jump is removed from the two-step (`EventTransfer.removal_corner`). In the finished
matrix the jump reaches the `V_td` entry with amplitude `c₁₂c₂₃j` (`jump_paths`); its bare size belongs to
the `V_ub` entry.
* `added_counts_twice`: adding the jump instead of removing it counts its routes twice.
* `exact_removal_iff`: the entry weighs the two-step less the removed path exactly when the removed path is
  orthogonal to what is kept.
* `adds_up_iff`: that fixes the corner. It is `CKM.cornerRatio` and no other value.
* `vtd_sq_bounds`, `vts_sq_bounds`: the third row, `|V_td| ≈ 0.00858` and `|V_ts| ≈ 0.0406`.
* `right_angle_iff`, `alpha_right`: it is the unitarity triangle with `α = 90°` exactly.
-/
noncomputable section
namespace ParticleTransfer.QuarkPaths
open CKM Matrix ComplexConjugate

/-- Extreme placements filter the jump once. The middle placement leaves it bare. -/
theorem jump_paths (A a B b H j : ℝ) (u : ℂ) :
    let C := rot12 A a
    let P := rot23 B b
    let W := rot13 H j u
    (P*C*W) 0 2 = A * (j * conj u) ∧
    (P*W*C) 0 2 = j * conj u ∧
    (W*P*C) 0 2 = B * (j * conj u) ∧
    (P*C*W) 2 0 = H*a*b - B*j*u ∧
    (P*W*C) 2 0 = (a:ℂ)*b - A*B*j*u ∧
    (W*P*C) 2 0 = H*a*b - A*j*u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [rot12, rot23, rot13, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- For nonzero jump the two filters are observable even in modulus. -/
theorem filtered (z : ℂ) (hz : z ≠ 0) (c : ℝ) (hc : 0 < c) (h : c < 1) :
    ‖(c:ℂ)*z‖ < ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hz) h

/-- Signed difference between coherent weight and a subset subtraction
on these very paths. t is the two-step, d the returned jump magnitude. -/
theorem residual (t d : ℝ) (u : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq ((t:ℂ) - d*u) - (t^2-d^2) = 2*d*(d-t*u.re) := by
  simp [Complex.normSq_apply] at hu ⊢
  linear_combination d^2 * hu

/-! ## The removal on the actual paths -/

/-- **The removed routes are inside the two-step.** So their union weighs no more than the two-step, and
adding the two weights counts the shared routes twice. -/
theorem added_counts_twice {Ω : Type*} [DecidableEq Ω] (w : Ω → ℝ) (R T : Finset Ω) (h : R ⊆ T) :
    ∑ x ∈ T ∪ R, w x = ∑ x ∈ T, w x ∧
      ∑ x ∈ T \ R, w x = ∑ x ∈ T, w x - ∑ x ∈ R, w x := by
  refine ⟨by rw [Finset.union_eq_left.mpr h], ?_⟩
  linarith [Finset.sum_sdiff (f := w) h]

/-- **The removal adds up on the real paths exactly when the kept part is orthogonal to the removed one.**
`t` is the two-step amplitude and `d u` the removed jump's. -/
theorem exact_removal_iff {t d : ℝ} {u : ℂ} (hu : Complex.normSq u = 1) :
    Complex.normSq ((t : ℂ) - d * u) = t ^ 2 - d ^ 2 ↔ (((t : ℂ) - d * u) * conj (d * u)).re = 0 := by
  have h := residual t d u hu
  have e : (((t : ℂ) - d * u) * conj (d * u)).re = d * (t * u.re - d) := by
    simp [Complex.normSq_apply] at hu ⊢
    linear_combination (-d ^ 2) * hu
  rw [e, ← sub_eq_zero, h]
  constructor <;> intro k <;> linarith

/-- **It is the right-angled unitarity triangle.** `α` is the argument of `-V_td V_tb* / (V_ud V_ub*)`, and
the exact removal holds exactly when that number is imaginary. -/
theorem right_angle_iff {A a B b H j : ℝ} {u : ℂ} (hu : Complex.normSq u = 1)
    (hH : H ≠ 0) :
    let V := ckm A a B b H j u
    Complex.normSq (V 2 0) = (a * b) ^ 2 - (A * B * j) ^ 2 ↔
      (-(V 2 0 * conj (V 2 2)) * conj (V 0 0 * conj (V 0 2))).re = 0 := by
  intro V
  have h := exact_removal_iff (t := a * b) (d := A * B * j) hu
  have e : V 2 0 = ((a * b : ℝ) : ℂ) - ((A * B * j : ℝ) : ℂ) * u := by simp [V, ckm]
  rw [e, h]
  have q : (-((((a * b : ℝ) : ℂ) - ((A * B * j : ℝ) : ℂ) * u) * conj (V 2 2)) *
      conj (V 0 0 * conj (V 0 2))).re =
      -H ^ 2 * (((((a * b : ℝ) : ℂ) - ((A * B * j : ℝ) : ℂ) * u) *
        conj (((A * B * j : ℝ) : ℂ) * u)).re) := by
    simp [V, ckm]
    ring
  rw [q]
  constructor
  · intro k; rw [k, mul_zero]
  · intro k; exact (mul_eq_zero.mp k).resolve_left (by simpa using hH)

/-- **The removal adds up at one corner only.** The `V_td` weight is the two-step's less the removed path's
exactly when `cos δ` is `CKM.cornerRatio`. -/
theorem adds_up_iff {u : ℂ} (hu : Complex.normSq u = 1) :
    Complex.normSq (ckm c12 s12 c23 s23 c13 s13 u 2 0) =
      (s12 * s23) ^ 2 - (c12 * c23 * s13) ^ 2 ↔ u.re = cornerRatio := by
  have e : ckm c12 s12 c23 s23 c13 s13 u 2 0 =
      ((s12 * s23 : ℝ) : ℂ) - ((c12 * c23 * s13 : ℝ) : ℂ) * u := by simp [ckm]
  have hs : 0 < s12 * s23 := mul_pos (by linarith [s12_bounds.1]) (by linarith [s23_bounds.1])
  have hd : 0 < c12 * c23 * s13 :=
    mul_pos (mul_pos (by linarith [c12_bounds.1]) (by linarith [c23_bounds.1])) (by linarith [s13_bounds.1])
  have r := residual (s12 * s23) (c12 * c23 * s13) u hu
  rw [e, cornerRatio, eq_div_iff hs.ne', ← sub_eq_zero, r]
  constructor
  · intro h
    have := (mul_eq_zero.mp h).resolve_left (by positivity)
    linarith
  · intro h
    rw [show c12 * c23 * s13 - s12 * s23 * u.re = 0 by linarith, mul_zero]

/-- **`α = 90°`** for the matrix with the phase `CKM.δ`: the number whose argument is `α` is imaginary. -/
theorem alpha_right :
    let V := ckm c12 s12 c23 s23 c13 s13 ⟨Real.cos δ, Real.sin δ⟩
    (-(V 2 0 * conj (V 2 2)) * conj (V 0 0 * conj (V 0 2))).re = 0 := by
  have hu : Complex.normSq ⟨Real.cos δ, Real.sin δ⟩ = 1 := by
    rw [Complex.normSq_mk]; nlinarith [Real.sin_sq_add_cos_sq δ]
  exact (right_angle_iff hu (by linarith [c13_bounds.1] : (0 : ℝ) < c13).ne').1
    ((adds_up_iff hu).2 cosδ_eq)

/-- `CKM.δ`'s phase as a unit number. -/
def phase : ℂ := ⟨Real.cos δ, Real.sin δ⟩

theorem phase_unit : Complex.normSq phase = 1 := by
  rw [phase, Complex.normSq_mk]; nlinarith [Real.sin_sq_add_cos_sq δ]

/-- `|V_td|² ≈ 7.359·10⁻⁵`: the two-step less the removed jump. -/
theorem vtd_sq_bounds :
    (7.358e-5 : ℝ) < Complex.normSq (ckm c12 s12 c23 s23 c13 s13 phase 2 0) ∧
      Complex.normSq (ckm c12 s12 c23 s23 c13 s13 phase 2 0) < 7.360e-5 := by
  rw [(adds_up_iff phase_unit).2 cosδ_eq]
  have p := mul_bounds (by norm_num) (by norm_num) s12_bounds s23_bounds
  have q := mul_bounds (by norm_num) (by norm_num)
    (mul_bounds (by norm_num) (by norm_num) c12_bounds c23_bounds) s13_tight
  have pp := mul_bounds (by norm_num) (by norm_num) p p
  have qq := mul_bounds (by norm_num) (by norm_num) q q
  rw [sq, sq]
  constructor
  · norm_num at pp qq ⊢; linarith [pp.1, qq.2]
  · norm_num at pp qq ⊢; linarith [pp.2, qq.1]

/-- `|V_ts|² = |V_ub|² + |V_cb|² − |V_td|²`, from the unit third row. -/
theorem vts_sq :
    Complex.normSq (ckm c12 s12 c23 s23 c13 s13 phase 2 1) =
      s13 ^ 2 + vcb ^ 2 - Complex.normSq (ckm c12 s12 c23 s23 c13 s13 phase 2 0) := by
  have h12 : c12 ^ 2 + s12 ^ 2 = 1 := by
    unfold c12; rw [Real.sq_sqrt (by nlinarith [s12_bounds.1, s12_bounds.2])]; ring
  have h13 : c13 ^ 2 + s13 ^ 2 = 1 := by
    unfold c13; rw [Real.sq_sqrt (by nlinarith [s13_bounds.1, s13_bounds.2])]; ring
  have h23 : c23 ^ 2 + s23 ^ 2 = 1 := by
    unfold c23; rw [Real.sq_sqrt (by nlinarith [s23_bounds.1, s23_bounds.2])]; ring
  have hc : 0 < c13 := by linarith [c13_bounds.1]
  have hv : vcb = s23 * c13 := by unfold s23; field_simp
  have hu : phase * conj phase = 1 := by rw [Complex.mul_conj, phase_unit]; norm_num
  have h := congrArg Complex.re (ckm_unitary h12 h23 h13 hu 2 2)
  simp only [Fin.sum_univ_three, Complex.mul_conj, Complex.add_re, Complex.ofReal_re,
    ite_true, Complex.one_re] at h
  have h22 : Complex.normSq (ckm c12 s12 c23 s23 c13 s13 phase 2 2) = (c23 * c13) ^ 2 := by
    have e : ckm c12 s12 c23 s23 c13 s13 phase 2 2 = ((c23 * c13 : ℝ) : ℂ) := by simp [ckm]
    rw [e, Complex.normSq_ofReal]; ring
  rw [h22] at h
  rw [hv]
  linear_combination h - c13 ^ 2 * h23 - h13

/-- `|V_ts|² ≈ 1.6458·10⁻³`. -/
theorem vts_sq_bounds :
    (1.6457e-3 : ℝ) < Complex.normSq (ckm c12 s12 c23 s23 c13 s13 phase 2 1) ∧
      Complex.normSq (ckm c12 s12 c23 s23 c13 s13 phase 2 1) < 1.6459e-3 := by
  rw [vts_sq]
  have h := vtd_sq_bounds
  have a := mul_bounds (by norm_num) (by norm_num) s13_tight s13_tight
  have b := mul_bounds (by norm_num) (by norm_num) vcb_tight vcb_tight
  constructor <;> norm_num at a b h ⊢ <;> nlinarith [a.1, a.2, b.1, b.2, h.1, h.2]

end ParticleTransfer.QuarkPaths
