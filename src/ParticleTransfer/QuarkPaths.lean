import ParticleTransfer.CKM

/-!
Forward-compatible placements of the jump and the scope of removal.

**Where the removal adds up.** `EventTransfer.removal_corner` takes the jump's removed weight at its bare
size `j²`. In the finished matrix the jump reaches the `V_td` entry with amplitude `c₁₂c₂₃j`
(`jump_paths`), and its bare size belongs to the `V_ub` entry.
* `exact_removal_iff`: the entry's weight is the two-step's less the removed path's exactly when the
  removed path is orthogonal to what is kept.
* `right_angle_iff`: that is the unitarity triangle with `α = 90°` exactly.
* `bare_not_exact`: the bare corner `CKM.cornerRatio` misses it. `exactCorner_bounds`, `exactJ_bounds`: the
  exact corner has `cos δ ≈ 0.3789` (67.73° instead of 67.10°) and `J ≈ 3.013e-5` instead of `2.999e-5`.
* `added_counts_twice`: adding the jump instead of removing it counts its routes twice.

`CKM.δ` still uses the bare corner.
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

/-- A filtered jump and an undiminished or larger two-step oversubtract
in the coherent sum if the bare corner phase is retained. -/
theorem strict_residual (t d : ℝ) (u : ℂ) (hu : Complex.normSq u = 1)
    (hx : u.re = cornerRatio) (hd : 0 < d) (hf : d < s13)
    (ht : s12 * vcb ≤ t) :
    Complex.normSq ((t:ℂ) - d*u) < t^2-d^2 := by
  apply sub_neg.mp
  rw [residual t d u hu, hx]
  have hp : 0 < s12 * vcb := mul_pos (by linarith [s12_bounds.1]) (by linarith [vcb_bounds.1])
  have he : s12 * vcb * cornerRatio = s13 := by
    unfold cornerRatio
    rw [mul_comm, div_mul_cancel₀ _ hp.ne']
  have hl := mul_le_mul_of_nonneg_right ht (show 0 ≤ cornerRatio by linarith [cornerRatio_bounds.1])
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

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

/-- The corner that makes the removal exact in the finished matrix. -/
def exactCorner : ℝ := c12 * c23 * s13 / (s12 * s23)

theorem exactCorner_bounds : (0.3788 : ℝ) < exactCorner ∧ exactCorner < 0.3790 := by
  have p1 := mul_bounds (by norm_num) (by norm_num) c12_bounds c23_bounds
  have p2 := mul_bounds (by norm_num) (by norm_num) p1 s13_tight
  have q := mul_bounds (by norm_num) (by norm_num) s12_bounds s23_bounds
  have hq : 0 < s12 * s23 := by linarith [q.1]
  unfold exactCorner
  constructor
  · rw [lt_div_iff₀ hq]; linarith [p2.1, q.2]
  · rw [div_lt_iff₀ hq]; linarith [p2.2, q.1]

/-- With that phase the `V_td` weight is exactly the two-step's less the removed path's. -/
theorem exactCorner_adds_up {u : ℂ} (hu : Complex.normSq u = 1) (h : u.re = exactCorner) :
    Complex.normSq (ckm c12 s12 c23 s23 c13 s13 u 2 0) =
      (s12 * s23) ^ 2 - (c12 * c23 * s13) ^ 2 := by
  have e : ckm c12 s12 c23 s23 c13 s13 u 2 0 =
      ((s12 * s23 : ℝ) : ℂ) - ((c12 * c23 * s13 : ℝ) : ℂ) * u := by simp [ckm]
  have hs : 0 < s12 * s23 := mul_pos (by linarith [s12_bounds.1]) (by linarith [s23_bounds.1])
  have r := residual (s12 * s23) (c12 * c23 * s13) u hu
  have k : s12 * s23 * u.re = c12 * c23 * s13 := by
    rw [h, exactCorner]; exact mul_div_cancel₀ _ hs.ne'
  rw [e]
  rw [k] at r
  linarith

/-- **The bare corner does not add up**: with it the entry weighs strictly less. -/
theorem bare_not_exact {u : ℂ} (hu : Complex.normSq u = 1) (h : u.re = cornerRatio) :
    Complex.normSq (ckm c12 s12 c23 s23 c13 s13 u 2 0) <
      (s12 * s23) ^ 2 - (c12 * c23 * s13) ^ 2 := by
  have e : ckm c12 s12 c23 s23 c13 s13 u 2 0 =
      ((s12 * s23 : ℝ) : ℂ) - ((c12 * c23 * s13 : ℝ) : ℂ) * u := by simp [ckm]
  have p1 := mul_bounds (by norm_num) (by norm_num) c12_bounds c23_bounds
  have p2 := mul_bounds (by norm_num) (by norm_num) p1 s13_tight
  have hc : 0 < c13 := by linarith [c13_bounds.1]
  have hv : vcb ≤ s23 := by
    unfold s23
    rw [le_div_iff₀ hc]
    nlinarith [c13_bounds.2, vcb_bounds.1]
  rw [e]
  refine strict_residual _ _ u hu h (by linarith [p2.1]) ?_ ?_
  · linarith [p2.2, s13_tight.1]
  · exact mul_le_mul_of_nonneg_left hv (by linarith [s12_bounds.1])

/-- The Jarlskog invariant with the exact corner. -/
def exactJ : ℝ := c12 * s12 * c23 * s23 * c13 ^ 2 * s13 * Real.sqrt (1 - exactCorner ^ 2)

theorem exactJ_bounds : (3.012e-5 : ℝ) < exactJ ∧ exactJ < 3.014e-5 := by
  have hx := exactCorner_bounds
  have hs : (0.92539 : ℝ) < Real.sqrt (1 - exactCorner ^ 2) ∧
      Real.sqrt (1 - exactCorner ^ 2) < 0.92549 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; nlinarith [hx.1, hx.2]
    · rw [Real.sqrt_lt' (by norm_num)]; nlinarith [hx.1, hx.2]
  have c13' : (0.999993 : ℝ) < c13 ∧ c13 < 1.0000001 := ⟨c13_bounds.1, by linarith [c13_bounds.2]⟩
  have p1 := mul_bounds (by norm_num) (by norm_num) c12_bounds s12_bounds
  have p2 := mul_bounds (by norm_num) (by norm_num) p1 c23_bounds
  have p3 := mul_bounds (by norm_num) (by norm_num) p2 s23_bounds
  have q := mul_bounds (by norm_num) (by norm_num) c13' c13'
  have p4 := mul_bounds (by norm_num) (by norm_num) p3 q
  have p5 := mul_bounds (by norm_num) (by norm_num) p4 s13_tight
  have p6 := mul_bounds (by norm_num) (by norm_num) p5 hs
  have he : exactJ = c12*s12*c23*s23*(c13*c13)*s13*Real.sqrt (1 - exactCorner ^ 2) := by
    unfold exactJ; ring
  rw [he]
  constructor
  · refine lt_of_le_of_lt ?_ p6.1; norm_num
  · refine lt_of_lt_of_le p6.2 ?_; norm_num

end ParticleTransfer.QuarkPaths
