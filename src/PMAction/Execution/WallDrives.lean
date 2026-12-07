import PMAction.DomainWallSpectrum

/-!
# The walls' drives at rest and in motion

The record's Protocol pillar reads its two components as the two walls of the domain-wall
Hamiltonian `DomainWallSpectrum.H` (PMAction OVERVIEW, "Execution"; the `UnitaryProtocol` input of `RestExecution`). This
module gives the two facts that decide whether Protocol is forced.

* `rest_zero_modes`: with no momentum and no detuning, a chirality `+1` vector on wall 1 and a
  chirality `-1` vector on wall 2 are zero modes: one zero mode per wall, at the same energy. With
  EQUAL detunings on the two walls (`DomainWallSpectrum.H`) the walls' drives stay equal at rest. The
  repo's rest Hamiltonian has unequal detunings (`ReferenceDetuning.Hw d 0`); there the drives
  differ and the hop is needed (`RestProtocol.nonzero_energy_both_walls`, `noHop_unlocks`), with
  protected single-wall reference modes exempt (`RestProtocol.single_wall_reference_counterexample`).
* `opposite_drives`: a momentum term `K` that anticommutes with `beta` (`K beta = -beta K`) has
  opposite expectations on a vector and its `beta` partner: `<beta u, K beta u> = -<u, K u>`. The
  `beta` partner has the opposite chirality (`beta Gamma = -Gamma beta`). So in motion the two walls'
  chiral components are driven oppositely, and a moving record needs the exchange to stay coherent.
-/

noncomputable section
namespace PMAction.Execution.WallDrives
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **At rest the two walls carry one zero mode each.** -/
theorem rest_zero_modes (β Γ : Matrix n n ℂ) (u w : n → ℂ) (hu : Γ *ᵥ u = u)
    (hw : Γ *ᵥ w = -w) :
    DomainWallSpectrum.H 0 β Γ 0 *ᵥ Sum.elim u 0 = 0 ∧
      DomainWallSpectrum.H 0 β Γ 0 *ᵥ Sum.elim 0 w = 0 := by
  have hm : DomainWallSpectrum.minus Γ *ᵥ u = 0 := by
    rw [DomainWallSpectrum.minus, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      hu, sub_self, smul_zero]
  have hp : DomainWallSpectrum.plus Γ *ᵥ w = 0 := by
    rw [DomainWallSpectrum.plus, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      hw, add_neg_cancel, smul_zero]
  have hm' : (β * DomainWallSpectrum.minus Γ) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec, hm, Matrix.mulVec_zero]
  have hp' : (β * DomainWallSpectrum.plus Γ) *ᵥ w = 0 := by
    rw [← Matrix.mulVec_mulVec, hp, Matrix.mulVec_zero]
  constructor
  · simp [DomainWallSpectrum.H, Matrix.fromBlocks_mulVec, DomainWallSpectrum.back,
      Matrix.neg_mulVec, hm']
  · simp [DomainWallSpectrum.H, Matrix.fromBlocks_mulVec, DomainWallSpectrum.hop,
      Matrix.neg_mulVec, hp']

/-- **In motion the walls are driven oppositely.** -/
theorem opposite_drives (K β : Matrix n n ℂ) (hβ : β * β = 1) (hh : βᴴ = β)
    (hK : K * β = -(β * K)) (u : n → ℂ) :
    star (β *ᵥ u) ⬝ᵥ (K *ᵥ (β *ᵥ u)) = -(star u ⬝ᵥ (K *ᵥ u)) := by
  have h1 : K *ᵥ (β *ᵥ u) = -(β *ᵥ (K *ᵥ u)) := by
    rw [Matrix.mulVec_mulVec, hK, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  have h2 : ∀ x : n → ℂ, star (β *ᵥ u) ⬝ᵥ (β *ᵥ x) = star u ⬝ᵥ x := by
    intro x
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hh, hβ,
      Matrix.vecMul_one]
  rw [h1, dotProduct_neg, h2]

omit [DecidableEq n] in
/-- The `beta` partner has the opposite chirality. -/
theorem partner_chirality (β Γ : Matrix n n ℂ) (hac : β * Γ = -(Γ * β)) (u : n → ℂ)
    (hu : Γ *ᵥ u = u) : Γ *ᵥ (β *ᵥ u) = -(β *ᵥ u) := by
  rw [Matrix.mulVec_mulVec, show Γ * β = -(β * Γ) by rw [hac, neg_neg], Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, hu]

end PMAction.Execution.WallDrives
