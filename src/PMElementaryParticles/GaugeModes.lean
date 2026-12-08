import PMConstants.ReferenceDirections
import PMConstants.ScalarLedger

/-!
# Gauge and scalar modes: polarizations, spin and the scalar

Fermions are records on sites (KA `RecordLabels`). Gauge modes live on links: every hop update is
transport by a unique unitary link (PMAction `GaugeTransport.extract_unique`, `extract_unitary`).
A link has one component per D4 direction, so a plane-wave link mode of momentum `k` has a
polarization `ε : Fin 4 → ℝ` (time first, one time direction: `PMSubstrate` signature postulate).

* **Transverse.** A conserved link mode satisfies `k · ε = 0` (`transverse k`; the link's
  norm conservation, `GaugeTransport.unitary_of_norm`, read on a plane wave).
* **Massive.** At rest, `k = (m, 0, 0, 0)` with `m ≠ 0`: the transverse space is the three spatial
  directions (`massiveEquiv`, `massive_polarizations = 3`). `k` itself is not transverse, so a
  frame change (which shifts a link mode along `k`: `GaugeTransport.framed_is_transformed`, read on
  a plane wave) leaves no transverse direction unphysical.
* **Massless.** For `k = (1, 0, 0, 1)` (`light`), `k` is transverse (`light_transverse`), and the
  transverse space is two physical directions plus the frame-change direction `k`
  (`masslessEquiv`, `light_is_gauge`): `massless_polarizations = 2 + 1`, two physical.
* **Spin one.** On the three spatial polarizations the rotation generators `L k`
  (`(L k)_{ij} = -i ε_{kij}`) close on `su(2)` (`vector_spin_algebra`) with
  `L1² + L2² + L3² = 2 = j(j+1)` at `j = 1` (`vector_casimir`). Along the motion the two
  massless polarizations `(1, ±i, 0)` have helicity `±1` (`helicity_plus`, `helicity_minus`); the
  third, `(0, 0, 1)`, is the direction of `k`, the frame-change direction.
* **The scalar.** The reference doublet has four real components. Every electroweak generator
  moves the reference along the chart's tangent `(i d₁, i d₂)`, which has no radial part
  (`tangent_not_radial`); the reference itself is radial (`reference_radial`). Every doublet is one
  radial amount plus one tangent move, uniquely (`doublet_decomposition`, `radial_part`,
  `moved_part`). The tangent directions are the three that move the reference
  (`ReferenceDirections.displacement_dim`, the scalar budget `ScalarLedger.scalarBudget_eq_movedCount`);
  the radial direction is one more, which no generator moves: the scalar mode
  (`scalar_mode_count`). A scalar has no link index, so no rotation acts on it: spin `0`.
* **Counting.** The three moved directions are the electroweak gauge directions that do not fix
  the reference (`ReferenceDirections.fixes_iff`): W⁺, W⁻, Z. Each is massive, so each has three
  polarizations, not two; the extra one per direction is a moved doublet direction. The fixed
  direction (`Q`) and the colour directions stay massless. `electroweak_mode_count`: before the
  reference, `4 × 2 + 4 = 12`; after, `3 × 3 + 1 × 2 + 1 = 12`.

The W mass is `PMConstants.GaugeSpectrum.wMassSquared` (tree; `WZOnShell` for `Delta r`).
-/

noncomputable section
namespace PMElementaryParticles.GaugeModes
open Matrix

/-! ## Link polarizations -/

abbrev Vec := Fin 4 → ℝ

/-- The pairing of a momentum with a polarization, time first. -/
def mdot (k ε : Vec) : ℝ := k 0 * ε 0 - k 1 * ε 1 - k 2 * ε 2 - k 3 * ε 3

/-- Polarizations transverse to `k`. -/
def transverse (k : Vec) : Submodule ℝ Vec where
  carrier := {ε | mdot k ε = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, mdot, Pi.add_apply] at *
    linear_combination ha + hb
  zero_mem' := by simp [mdot]
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq, mdot, Pi.smul_apply, smul_eq_mul] at *
    linear_combination c * ha

/-- A mode of mass `m` at rest. -/
def rest (m : ℝ) : Vec := ![m, 0, 0, 0]

/-- A light-like momentum along the third spatial axis. -/
def light : Vec := ![1, 0, 0, 1]

/-- **A massive mode's polarizations are the three spatial directions.** -/
def massiveEquiv (m : ℝ) (hm : m ≠ 0) : transverse (rest m) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun ε := fun i => ε.1 i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨Fin.cons 0 v, by
    show mdot (rest m) (Fin.cons 0 v) = 0
    simp [mdot, rest]⟩
  left_inv ε := by
    have h : mdot (rest m) ε.1 = 0 := ε.2
    have h0 : ε.1 0 = 0 := by
      rcases (by simpa [mdot, rest] using h : m = 0 ∨ ε.1 0 = 0) with h | h
      · exact absurd h hm
      · exact h
    apply Subtype.ext
    funext i
    induction i using Fin.cases with
    | zero => simp [h0]
    | succ j => simp
  right_inv v := by
    funext i
    simp

theorem massive_polarizations (m : ℝ) (hm : m ≠ 0) :
    Module.finrank ℝ (transverse (rest m)) = 3 := by
  rw [(massiveEquiv m hm).finrank_eq, Module.finrank_fin_fun]

/-- At rest the momentum is not transverse: no polarization is a frame change. -/
theorem rest_not_transverse (m : ℝ) (hm : m ≠ 0) : rest m ∉ transverse (rest m) := by
  intro h
  have h' : mdot (rest m) (rest m) = 0 := h
  have h'' : m * m = 0 := by simpa [mdot, rest] using h'
  exact hm (mul_self_eq_zero.mp h'')

theorem light_transverse : light ∈ transverse light := by
  show mdot light light = 0
  simp [mdot, light]

/-- **A massless mode: two physical polarizations plus the frame-change direction.** -/
def masslessEquiv : transverse light ≃ₗ[ℝ] (Fin 2 → ℝ) × ℝ where
  toFun ε := (![ε.1 1, ε.1 2], ε.1 0)
  map_add' a b := by
    ext i
    · fin_cases i <;> simp
    · simp
  map_smul' c a := by
    ext i
    · fin_cases i <;> simp
    · simp
  invFun p := ⟨![p.2, p.1 0, p.1 1, p.2], by
    show mdot light ![p.2, p.1 0, p.1 1, p.2] = 0
    simp [mdot, light]⟩
  left_inv ε := by
    have h : mdot light ε.1 = 0 := ε.2
    have h3 : ε.1 0 = ε.1 3 := by
      simp [mdot, light] at h
      linarith
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [h3]
  right_inv p := by
    ext i
    · fin_cases i <;> simp
    · simp

/-- The frame-change direction `k` is the second factor: it carries no physical polarization. -/
theorem light_is_gauge : masslessEquiv ⟨light, light_transverse⟩ = (0, 1) := by
  ext i
  · fin_cases i <;> simp [masslessEquiv, light]
  · simp [masslessEquiv, light]

theorem massless_polarizations :
    Module.finrank ℝ (transverse light) = 2 + 1 := by
  rw [masslessEquiv.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]

/-! ## Spin one -/

/-- Rotation generators on the three spatial polarizations, `(L k)_{ij} = -i ε_{kij}`. -/
def L1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0]
def L2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, Complex.I; 0, 0, 0; -Complex.I, 0, 0]
def L3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]

/-- **The generators close on `su(2)`.** -/
theorem vector_spin_algebra :
    L1 * L2 - L2 * L1 = Complex.I • L3 ∧ L2 * L3 - L3 * L2 = Complex.I • L1 ∧
      L3 * L1 - L1 * L3 = Complex.I • L2 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L1, L2, L3, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_three]

/-- **Spin one.** `L1² + L2² + L3² = 2 = j(j+1)` with `j = 1`. -/
theorem vector_casimir :
    L1 * L1 + L2 * L2 + L3 * L3 = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L1, L2, L3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> norm_num

/-- Helicity `+1` along the motion. -/
theorem helicity_plus : L3 *ᵥ ![1, Complex.I, 0] = ![1, Complex.I, 0] := by
  ext i
  fin_cases i <;> simp [L3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Helicity `-1` along the motion. -/
theorem helicity_minus : L3 *ᵥ ![1, -Complex.I, 0] = (-1 : ℂ) • ![1, -Complex.I, 0] := by
  ext i
  fin_cases i <;> simp [L3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The direction of motion has helicity `0`: it is the frame-change direction, not physical. -/
theorem helicity_zero_along_motion : L3 *ᵥ ![0, 0, 1] = 0 := by
  ext i
  fin_cases i <;> simp [L3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ## The scalar mode -/

open PMConstants.ReferenceDirections.DoubletChart

/-- A generator's move of the reference has no radial part. -/
theorem tangent_not_radial (d : ℝ × ℂ) : (tangent d 0).re = 0 := by
  simp [tangent]

/-- The reference itself is radial. -/
theorem reference_radial : (referenceDoublet 0).re = 1 := by
  simp [referenceDoublet]

/-- **Every doublet is a radial amount plus a tangent move.** -/
theorem doublet_decomposition (ψ : Doublet) :
    ψ = (ψ 0).re • referenceDoublet + tangent (displacement ψ) := by
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [referenceDoublet, tangent, displacement, Complex.mul_re, Complex.mul_im]

/-- The radial amount is read back. -/
theorem radial_part (r : ℝ) (d : ℝ × ℂ) : ((r • referenceDoublet + tangent d) 0).re = r := by
  simp [referenceDoublet, tangent]

/-- The tangent move is read back. -/
theorem moved_part (r d₁ : ℝ) (d₂ : ℂ) :
    displacement (r • referenceDoublet + tangent (d₁, d₂)) = (d₁, d₂) := by
  refine Prod.ext ?_ ?_
  · simp [displacement, referenceDoublet, tangent]
  · apply Complex.ext <;>
      simp [displacement, referenceDoublet, tangent, Complex.mul_re, Complex.mul_im]

/-- **One scalar mode.** The doublet's four real directions are the three moved ones plus the
radial one; the scalar budget counts the moved ones. -/
theorem scalar_mode_count :
    Module.finrank ℝ (ℝ × ℂ) + 1 = 4 ∧
      PMConstants.ScalarLedger.scalarBudget = Module.finrank ℝ (ℝ × ℂ) := by
  refine ⟨?_, PMConstants.ScalarLedger.scalarBudget_eq_movedCount⟩
  rw [PMConstants.ReferenceDirections.displacement_dim]

/-! ## Counting -/

/-- **The electroweak modes are conserved in number.** With `g` electroweak directions of which
`m` move the reference: massless gauge modes plus the doublet (`2g + (m + 1)`) equal `m` massive
modes, `g - m` massless ones and one scalar (`3m + 2(g - m) + 1`): `12 = 12`. -/
theorem electroweak_mode_count :
    let g := Module.finrank ℝ (ℝ × ℂ × ℝ)
    let m := Module.finrank ℝ (ℝ × ℂ)
    2 * g + (m + 1) = 3 * m + 2 * (g - m) + 1 ∧ 2 * g + (m + 1) = 12 := by
  simp only [PMConstants.ReferenceDirections.generator_dim,
    PMConstants.ReferenceDirections.displacement_dim]
  norm_num

end PMElementaryParticles.GaugeModes
