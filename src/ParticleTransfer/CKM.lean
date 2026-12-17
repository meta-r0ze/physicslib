import ParticleAction.NodeLaws
import ParticleAction.Transfer.FlavorConstants
import E8Substrate.Impedance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# The CKM matrix: unitarity, determinant, Jarlskog invariant and the paper's values

* `ckm`: the standard parametrization with real `cᵢⱼ, sᵢⱼ` and a phase `u` (`u = e^{iδ}`).
* `ckm_unitary`: for `cᵢⱼ² + sᵢⱼ² = 1` and `u ū = 1`, every row pair satisfies
  `Σₖ Vᵢₖ V̄ⱼₖ = δᵢⱼ`: the matrix is exactly unitary. Unitarity holds for every choice of
  the three angles and the phase; it constrains nothing about their values.
* `ckm_det`: `det V = 1`. The mixing is complex while its determinant is real, so CP violation
  in mixing does not by itself feed `arg det` (the strong-CP combination; Paper III `CPPhases`).
* `jarlskog_ckm`: `Im(V_ud V_cs V̄_us V̄_cd) = c₁₂s₁₂c₂₃s₂₃c₁₃²s₁₃ · Im u`.

The values: `s₁₂ = π/(ν−χ)`, `|V_cb| = (π+χ)/(α⁻¹ − Dπ)` with `s₂₃ = |V_cb|/c₁₃`,
`s₁₃ = 1/(χα⁻¹ + π)`, with Paper I's certified `α⁻¹` (`FlavorInvariants` evaluates the
numerals on the invariants). The phase is not supplied: `δ = arccos(s₁₃/(s₁₂|V_cb|))`, the
removal corner `Re(κ₀κ₁κ₂) = |κ₁|²` (`EventTransfer.removal_corner`, with `κ₀ = s₁₂`,
`κ₁ = s₁₃`, `κ₂ = |V_cb|`): the conjugate event's reverse jump removes a subset of the forward
two-step's transitions. `arccos` takes the positive-sine branch. The sign is a naming convention:
swapping the wall names gives `J → −J` (`LinkFlux.flux_swapped`) and swaps each event with its
conjugate (matter with antimatter); the positive branch names the reference wall's forward events
matter.

* `cornerRatio_bounds`, `cosδ_eq`, `sinδ_eq`, `sinδ_bounds`: `cos δ = 0.389161…`,
  `sin δ = 0.921170…` (`δ = 67.098°`, `CPPhases`).
* `pm_jarlskog_matrix`: these values in the unitary matrix give exactly `pmJ`.
* `pmJ_bounds`: `2.999×10⁻⁵ < J < 3.000×10⁻⁵`.
* `pm3J_bounds`: Paper III's separate proposal `J = φ² T_geo η`, with
  `T_geo = χ(R_M − σ)/(N³σR_M)`, `N = 32`, `R_M = 172`, lies in `(3.0848, 3.0850)×10⁻⁵`.
* `papers_disagree`: the two proposals for the same invariant differ by more than 1.6%
  (`1.016 · pmJ < pm3J`). Both lie inside the calculator's comparison value `(3.06 ± 0.20)×10⁻⁵`, but at most
  one of them can be the derivation.
-/

noncomputable section
namespace ParticleTransfer.CKM
open Complex ComplexConjugate Matrix

def ckm (c12 s12 c23 s23 c13 s13 : ℝ) (u : ℂ) : Fin 3 → Fin 3 → ℂ :=
  ![![(c12:ℂ)*c13, (s12:ℂ)*c13, (s13:ℂ)*conj u],
    ![-(s12:ℂ)*c23 - (c12:ℂ)*s23*s13*u, (c12:ℂ)*c23 - (s12:ℂ)*s23*s13*u, (s23:ℂ)*c13],
    ![(s12:ℂ)*s23 - (c12:ℂ)*c23*s13*u, -(c12:ℂ)*s23 - (s12:ℂ)*c23*s13*u, (c23:ℂ)*c13]]

theorem ckm_unitary {c12 s12 c23 s23 c13 s13 : ℝ} {u : ℂ}
    (r12 : c12^2 + s12^2 = 1) (r23 : c23^2 + s23^2 = 1) (r13 : c13^2 + s13^2 = 1)
    (hu : u * conj u = 1) (i j : Fin 3) :
    (∑ k, ckm c12 s12 c23 s23 c13 s13 u i k * conj (ckm c12 s12 c23 s23 c13 s13 u j k)) =
      if i = j then 1 else 0 := by
  have h12 : (c12:ℂ)^2 + (s12:ℂ)^2 = 1 := by exact_mod_cast r12
  have h23 : (c23:ℂ)^2 + (s23:ℂ)^2 = 1 := by exact_mod_cast r23
  have h13 : (c13:ℂ)^2 + (s13:ℂ)^2 = 1 := by exact_mod_cast r13
  set w := conj u with hw
  have hww : conj w = u := by rw [hw, Complex.conj_conj]
  fin_cases i <;> fin_cases j <;>
    simp [ckm, Fin.sum_univ_three, map_mul, map_sub, map_neg, Complex.conj_ofReal, ← hw, hww]
  · linear_combination ((c13:ℂ)^2) * h12 + (1) * h13 + ((s13:ℂ)^2) * hu
  · linear_combination (-(c13:ℂ)*(s13:ℂ)*(s23:ℂ)*w) * h12
  · linear_combination (-(c13:ℂ)*(c23:ℂ)*(s13:ℂ)*w) * h12
  · linear_combination (-(c13:ℂ)*(s13:ℂ)*(s23:ℂ)*u) * h12
  · linear_combination ((c23:ℂ)^2 + (s13:ℂ)^2*(s23:ℂ)^2*u*w) * h12 + (1) * h23 +
      ((s23:ℂ)^2) * h13 + ((s13:ℂ)^2*(s23:ℂ)^2) * hu
  · linear_combination ((c23:ℂ)*(s13:ℂ)^2*(s23:ℂ)*u*w - (c23:ℂ)*(s23:ℂ)) * h12 +
      ((c23:ℂ)*(s23:ℂ)) * h13 + ((c23:ℂ)*(s13:ℂ)^2*(s23:ℂ)) * hu
  · linear_combination (-(c13:ℂ)*(c23:ℂ)*(s13:ℂ)*u) * h12
  · linear_combination ((c23:ℂ)*(s13:ℂ)^2*(s23:ℂ)*u*w - (c23:ℂ)*(s23:ℂ)) * h12 +
      ((c23:ℂ)*(s23:ℂ)) * h13 + ((c23:ℂ)*(s13:ℂ)^2*(s23:ℂ)) * hu
  · linear_combination ((c23:ℂ)^2*(s13:ℂ)^2*u*w + (s23:ℂ)^2) * h12 +
      ((c13:ℂ)^2 + (s13:ℂ)^2*u*w) * h23 + (1 - (s23:ℂ)^2) * h13 +
      (-(s13:ℂ)^2*(s23:ℂ)^2 + (s13:ℂ)^2) * hu

theorem ckm_det {c12 s12 c23 s23 c13 s13 : ℝ} {u : ℂ}
    (r12 : c12^2 + s12^2 = 1) (r23 : c23^2 + s23^2 = 1) (r13 : c13^2 + s13^2 = 1)
    (hu : u * conj u = 1) :
    (Matrix.of (ckm c12 s12 c23 s23 c13 s13 u)).det = 1 := by
  have h12 : (c12:ℂ)^2 + (s12:ℂ)^2 = 1 := by exact_mod_cast r12
  have h23 : (c23:ℂ)^2 + (s23:ℂ)^2 = 1 := by exact_mod_cast r23
  have h13 : (c13:ℂ)^2 + (s13:ℂ)^2 = 1 := by exact_mod_cast r13
  set w := conj u with hw
  rw [Matrix.det_fin_three]
  simp [ckm, ← hw]
  linear_combination ((c13:ℂ)^2*(c23:ℂ)^2 + (c13:ℂ)^2*(s23:ℂ)^2 + (c23:ℂ)^2*(s13:ℂ)^2*u*w +
      (s13:ℂ)^2*(s23:ℂ)^2*u*w) * h12 + ((c13:ℂ)^2 + (s13:ℂ)^2*u*w) * h23 + (1) * h13 +
      ((s13:ℂ)^2) * hu

/-! ## The event as an ordered product

The three factors have ParticleSubstrate's `NodeLaws.one_class_node` form, proved below by
`rot12_one_reference`, `rot13_one_reference` and `rot23_one_reference`. Their stationary
reference classes are respectively 2, 1 and 0. The existing transfer names are in-cycle
(class 0), other-wall (class 1, carrying the phase) and reference-wall (class 2); these names
are distinct from the fixed-reference indices. The conditional unitary factors give the
all-orders product (`ckm_product_unitary`), extending the second-order
`EventTransfer.forward_completion`. Their physical scheduling is not derived by this identity.

`ckm` is the acting order class `0` → class `1` → class `2` (rightmost acts first).

Forward composition (`EventTransfer.counted_event_corner`, `w = 0`) puts class `0` before class
`2`. Three orders satisfy that. `tools/ckm_order_check.py` checks all six with the PM moduli: the
three allowed orders agree with data (chi2 10–12), the three others put `|Vub|` near 0.011.

Open: the place of class `1` among the allowed orders (it moves `J` by at most 2.5%). It is a node
slot-order question (ParticleTransfer TODO, "Reference passage order").
-/

/-- In-cycle transfer class 0; stationary reference class 2. See ParticleSubstrate `NodeLaws.one_class_node`
and `rot12_one_reference`. This reference identification does not derive the physical routing. -/
def rot12 (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(c : ℂ), (s : ℂ), 0; -(s : ℂ), (c : ℂ), 0; 0, 0, 1]

/-- Reference-wall transfer class 2; stationary reference class 0. Its ParticleSubstrate one-reference
form is proved by `rot23_one_reference`. -/
def rot23 (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, (c : ℂ), (s : ℂ); 0, -(s : ℂ), (c : ℂ)]

/-- Other-wall transfer class 1, with the phase; stationary reference class 1. Its ParticleSubstrate
one-reference form is proved by `rot13_one_reference`. -/
def rot13 (c s : ℝ) (u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(c : ℂ), 0, (s : ℂ) * conj u; 0, 1, 0; -(s : ℂ) * u, 0, (c : ℂ)]

/-- **`ckm` is the ordered product of the three single-class changes.** -/
theorem ckm_eq_product (c12 s12 c23 s23 c13 s13 : ℝ) (u : ℂ) :
    Matrix.of (ckm c12 s12 c23 s23 c13 s13 u) =
      rot23 c23 s23 * rot13 c13 s13 u * rot12 c12 s12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ckm, rot12, rot23, rot13, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem mul_isometry {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA,
    Matrix.one_mul, hB]

theorem rot12_unitary {c s : ℝ} (h : c^2 + s^2 = 1) :
    (rot12 c s)ᴴ * rot12 c s = 1 := by
  have hh : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot12, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  all_goals first | linear_combination hh | linear_combination -hh | ring

theorem rot23_unitary {c s : ℝ} (h : c^2 + s^2 = 1) :
    (rot23 c s)ᴴ * rot23 c s = 1 := by
  have hh : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot23, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  all_goals first | linear_combination hh | linear_combination -hh | ring

theorem rot13_unitary {c s : ℝ} {u : ℂ} (h : c^2 + s^2 = 1) (hu : u * conj u = 1) :
    (rot13 c s u)ᴴ * rot13 c s u = 1 := by
  have hh : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast h
  have hu' : conj u * u = 1 := by rw [mul_comm, hu]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot13, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      map_mul, Complex.conj_ofReal]
  all_goals first
    | linear_combination hh + ((s : ℂ)^2) * hu'
    | linear_combination hh + ((s : ℂ)^2) * hu
    | linear_combination hh
    | linear_combination -hh
    | ring

/-- The 23 factor has stationary reference class 0; its complement obeys ParticleSubstrate's
`one_class_node` law. Transfer-class labels and stationary reference labels are distinct. -/
theorem rot23_one_reference {c s : ℝ} (h : c^2+s^2=1) :
    ParticleAction.NodeLaws.OneClassNode (rot23 c s) 0 := by
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr (rot23_unitary h), ?_⟩
  rw [Matrix.mulVec_single_one]
  ext i; fin_cases i <;> simp [rot23]

/-- The phase-carrying 13 factor has stationary reference class 1. -/
theorem rot13_one_reference {c s : ℝ} {u : ℂ} (h : c^2+s^2=1)
    (hu : u * conj u=1) : ParticleAction.NodeLaws.OneClassNode (rot13 c s u) 1 := by
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr (rot13_unitary h hu), ?_⟩
  rw [Matrix.mulVec_single_one]
  ext i; fin_cases i <;> simp [rot13]

/-- The 12 factor has stationary reference class 2. -/
theorem rot12_one_reference {c s : ℝ} (h : c^2+s^2=1) :
    ParticleAction.NodeLaws.OneClassNode (rot12 c s) 2 := by
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr (rot12_unitary h), ?_⟩
  rw [Matrix.mulVec_single_one]
  ext i; fin_cases i <;> simp [rot12]

/-- The supplied CKM product is three one-reference transitions. This is an algebraic
identification of its factors, not a selection of their physical schedule order. -/
theorem ckm_one_reference_product {c12 s12 c23 s23 c13 s13 : ℝ} {u : ℂ}
    (r12 : c12^2+s12^2=1) (r23 : c23^2+s23^2=1) (r13 : c13^2+s13^2=1)
    (hu : u * conj u=1) :
    Matrix.of (ckm c12 s12 c23 s23 c13 s13 u) =
      rot23 c23 s23 * rot13 c13 s13 u * rot12 c12 s12 ∧
    ParticleAction.NodeLaws.OneClassNode (rot23 c23 s23) 0 ∧
    ParticleAction.NodeLaws.OneClassNode (rot13 c13 s13 u) 1 ∧
    ParticleAction.NodeLaws.OneClassNode (rot12 c12 s12) 2 :=
  ⟨ckm_eq_product _ _ _ _ _ _ _, rot23_one_reference r23,
    rot13_one_reference r13 hu, rot12_one_reference r12⟩

/-- **The event is unitary to all orders.** -/
theorem ckm_product_unitary {c12 s12 c23 s23 c13 s13 : ℝ} {u : ℂ}
    (r12 : c12^2 + s12^2 = 1) (r23 : c23^2 + s23^2 = 1) (r13 : c13^2 + s13^2 = 1)
    (hu : u * conj u = 1) :
    (Matrix.of (ckm c12 s12 c23 s23 c13 s13 u))ᴴ *
      Matrix.of (ckm c12 s12 c23 s23 c13 s13 u) = 1 := by
  rw [ckm_eq_product]
  exact mul_isometry (mul_isometry (rot23_unitary r23) (rot13_unitary r13 hu))
    (rot12_unitary r12)

/-- The quartet `Im(V_ud V_cs V̄_us V̄_cd)`. -/
def jarlskog (V : Fin 3 → Fin 3 → ℂ) : ℝ := (V 0 0 * V 1 1 * conj (V 0 1) * conj (V 1 0)).im

/-- A real mixing matrix has zero Jarlskog invariant. -/
theorem jarlskog_real (V : Fin 3 → Fin 3 → ℂ) (hV : ∀ i j, (V i j).im = 0) : jarlskog V = 0 := by
  have h : ∀ i j, V i j = ((V i j).re : ℂ) := fun i j => Complex.ext (by simp) (by simp [hV i j])
  unfold jarlskog
  rw [h 0 0, h 1 1, h 0 1, h 1 0]
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- A nonzero Jarlskog invariant needs a non-real mixing amplitude
(`E8Constants.RealUpdate`: the same reality fixes `θ ∈ πℤ`). -/
theorem cp_needs_complex_mixing (V : Fin 3 → Fin 3 → ℂ) (hJ : jarlskog V ≠ 0) :
    ∃ i j, (V i j).im ≠ 0 := by
  by_contra h
  push Not at h
  exact hJ (jarlskog_real V h)

theorem jarlskog_ckm {c12 s12 c23 s23 c13 s13 : ℝ} (u : ℂ) (r12 : c12^2 + s12^2 = 1) :
    jarlskog (ckm c12 s12 c23 s23 c13 s13 u) = c12*s12*c23*s23*c13^2*s13 * u.im := by
  simp [jarlskog, ckm, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linear_combination (c12*s12*c23*s23*c13^2*s13*u.im) * r12

/-! ## Paper IV's values -/

def s12 : ℝ := Real.pi / 14
def c12 : ℝ := Real.sqrt (1 - s12^2)
def s13 : ℝ := 1 / (2*E8Substrate.geometricIndex + Real.pi)
def c13 : ℝ := Real.sqrt (1 - s13^2)
def vcb : ℝ := (Real.pi + 2) / (E8Substrate.geometricIndex - 4*Real.pi)
def s23 : ℝ := vcb / c13
def c23 : ℝ := Real.sqrt (1 - s23^2)
/-- `|κ₁|/|κ₀κ₂| = s₁₃/(s₁₂|V_cb|)`, the cosine of the removal corner. -/
def cornerRatio : ℝ := s13 / (s12 * vcb)
/-- The CKM phase from the removal corner (`EventTransfer.removal_corner`), positive-sine branch. -/
def δ : ℝ := Real.arccos cornerRatio
def pmJ : ℝ := c12*s12*c23*s23*c13^2*s13*Real.sin δ

lemma ai_bounds : (137.0359992 : ℝ) < E8Substrate.geometricIndex ∧ E8Substrate.geometricIndex < 137.0359993 := by
  have h := E8Substrate.geometricIndex_bounds
  constructor <;> linarith [h.1, h.2]

lemma s12_bounds : (0.2243994 : ℝ) < s12 ∧ s12 < 0.2243995 := by
  unfold s12; constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]

lemma s13_bounds : (0.0036073 : ℝ) < s13 ∧ s13 < 0.0036074 := by
  have ha := ai_bounds
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  have hd : 0 < 2*E8Substrate.geometricIndex + Real.pi := by linarith
  unfold s13
  constructor
  · rw [lt_div_iff₀ hd]; linarith
  · rw [div_lt_iff₀ hd]; linarith

lemma s13_tight : (0.00360732 : ℝ) < s13 ∧ s13 < 0.00360733 := by
  have ha := ai_bounds
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  have hd : 0 < 2*E8Substrate.geometricIndex + Real.pi := by linarith
  unfold s13
  constructor
  · rw [lt_div_iff₀ hd]; linarith
  · rw [div_lt_iff₀ hd]; linarith

lemma vcb_tight : (0.041308 : ℝ) < vcb ∧ vcb < 0.04130802 := by
  have ha := ai_bounds
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  have hd : 0 < E8Substrate.geometricIndex - 4*Real.pi := by linarith
  unfold vcb
  constructor
  · rw [lt_div_iff₀ hd]; linarith
  · rw [div_lt_iff₀ hd]; linarith

lemma vcb_bounds : (0.041308 : ℝ) < vcb ∧ vcb < 0.0413081 := by
  have ha := ai_bounds
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  have hd : 0 < E8Substrate.geometricIndex - 4*Real.pi := by linarith
  unfold vcb
  constructor
  · rw [lt_div_iff₀ hd]; linarith
  · rw [div_lt_iff₀ hd]; linarith

lemma c12_bounds : (0.974497 : ℝ) < c12 ∧ c12 < 0.974498 := by
  have h := s12_bounds
  unfold c12
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith [h.1, h.2]
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith [h.1, h.2]

lemma c13_bounds : (0.999993 : ℝ) < c13 ∧ c13 ≤ 1 := by
  have h := s13_bounds
  unfold c13
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith [h.1, h.2]
  · rw [Real.sqrt_le_one]; nlinarith [h.1]

lemma s23_bounds : (0.041308 : ℝ) < s23 ∧ s23 < 0.0413084 := by
  have hv := vcb_bounds
  have hc := c13_bounds
  have hc0 : 0 < c13 := by linarith [hc.1]
  unfold s23
  constructor
  · rw [lt_div_iff₀ hc0]; nlinarith [hv.1, hc.2]
  · rw [div_lt_iff₀ hc0]; nlinarith [hv.2, hc.1]

lemma c23_bounds : (0.999146 : ℝ) < c23 ∧ c23 < 0.999147 := by
  have h := s23_bounds
  unfold c23
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith [h.1, h.2]
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith [h.1, h.2]

lemma cornerRatio_bounds : (0.389160 : ℝ) < cornerRatio ∧ cornerRatio < 0.3891617 := by
  obtain ⟨a1, a2⟩ := s12_bounds; obtain ⟨b1, b2⟩ := s13_tight; obtain ⟨v1, v2⟩ := vcb_tight
  have P1 : (0.2243994 : ℝ) * 0.041308 < s12 * vcb := mul_lt_mul'' a1 v1 (by norm_num) (by norm_num)
  have P2 : s12 * vcb < (0.2243995 : ℝ) * 0.04130802 :=
    mul_lt_mul'' a2 v2 (by linarith) (by linarith)
  have hp : 0 < s12 * vcb := by linarith
  unfold cornerRatio
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

lemma cosδ_eq : Real.cos δ = cornerRatio := by
  have h := cornerRatio_bounds
  unfold δ
  exact Real.cos_arccos (by linarith [h.1]) (by linarith [h.2])

lemma sinδ_eq : Real.sin δ = Real.sqrt (1 - cornerRatio ^ 2) := by
  unfold δ
  exact Real.sin_arccos cornerRatio

lemma sinδ_bounds : (0.9211694 : ℝ) < Real.sin δ ∧ Real.sin δ < 0.9211702 := by
  have h := cornerRatio_bounds
  have hr1 : (0.389160 : ℝ) ^ 2 < cornerRatio ^ 2 :=
    pow_lt_pow_left₀ h.1 (by norm_num) (by norm_num : (2:ℕ) ≠ 0)
  have hr2 : cornerRatio ^ 2 < (0.3891617 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ h.2 (by linarith [h.1]) (by norm_num : (2:ℕ) ≠ 0)
  rw [sinδ_eq]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num at hr2 ⊢; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num at hr1 ⊢; linarith

lemma mul_bounds {a b la ua lb ub : ℝ} (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (ha : la < a ∧ a < ua) (hb : lb < b ∧ b < ub) : la*lb < a*b ∧ a*b < ua*ub :=
  ⟨mul_lt_mul'' ha.1 hb.1 hla hlb, mul_lt_mul'' ha.2 hb.2 (by linarith [ha.1]) (by linarith [hb.1])⟩

theorem pmJ_bounds : (2.999e-5 : ℝ) < pmJ ∧ pmJ < 3.000e-5 := by
  have c13' : (0.999993 : ℝ) < c13 ∧ c13 < 1.0000001 := ⟨c13_bounds.1, by linarith [c13_bounds.2]⟩
  have p1 := mul_bounds (by norm_num) (by norm_num) c12_bounds s12_bounds
  have p2 := mul_bounds (by norm_num) (by norm_num) p1 c23_bounds
  have p3 := mul_bounds (by norm_num) (by norm_num) p2 s23_bounds
  have q := mul_bounds (by norm_num) (by norm_num) c13' c13'
  have p4 := mul_bounds (by norm_num) (by norm_num) p3 q
  have p5 := mul_bounds (by norm_num) (by norm_num) p4 s13_bounds
  have p6 := mul_bounds (by norm_num) (by norm_num) p5 sinδ_bounds
  have he : pmJ = c12*s12*c23*s23*(c13*c13)*s13*Real.sin δ := by unfold pmJ; ring
  rw [he]
  constructor
  · refine lt_of_le_of_lt ?_ p6.1; norm_num
  · refine lt_of_lt_of_le p6.2 ?_; norm_num

/-- `|V_ud| = c₁₂ c₁₃`, with the certified enclosures. -/
lemma vud_bounds : (0.974490 : ℝ) < c12*c13 ∧ c12*c13 < 0.974499 := by
  have hc : (0.999993 : ℝ) < c13 ∧ c13 < 1.0000001 :=
    ⟨c13_bounds.1, by linarith [c13_bounds.2]⟩
  have p := mul_bounds (by norm_num) (by norm_num) c12_bounds hc
  constructor <;> linarith [p.1, p.2]

theorem pm_jarlskog_matrix :
    jarlskog (ckm c12 s12 c23 s23 c13 s13 (Complex.exp ((δ:ℂ) * Complex.I))) = pmJ := by
  have hs := s12_bounds
  have r12 : c12^2 + s12^2 = 1 := by
    unfold c12; rw [Real.sq_sqrt (by nlinarith [hs.1, hs.2])]; ring
  rw [jarlskog_ckm _ r12, Complex.exp_ofReal_mul_I_im]
  rfl

/-! ## Paper III's separate proposal -/

def pm3J : ℝ := ParticleAction.Transfer.FlavorConstants.φ^2 * (2*(172 - 5)/(32^3 * 5 * 172)) * (171/172)

theorem pm3J_bounds : (3.0848e-5 : ℝ) < pm3J ∧ pm3J < 3.0850e-5 := by
  have h1 : (2.236067 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 5 < (2.236068 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold pm3J ParticleAction.Transfer.FlavorConstants.φ
  constructor <;> nlinarith [h1, h2]

theorem papers_disagree : 1.016 * pmJ < pm3J := by
  have h1 := pmJ_bounds; have h2 := pm3J_bounds
  linarith [h1.2, h2.1]

end ParticleTransfer.CKM
