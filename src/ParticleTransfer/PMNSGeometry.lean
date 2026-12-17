import ParticleTransfer.PMNS
import ParticleTransfer.FlavorInvariants
import E8Action.ChiralityConvention
import ParticleTransfer.DressingEvent

/-! **PMNS geometry as chamber/capacity statements.**

The original Paper IV PMNS formulae are restated as explicit geometric objects:
the atmospheric angle is a maximal bisection dilated by the bulk strain of the
`ν+σ` capacity basin, and the reactor angle is the colour-remainder admittance.
The upper octant follows from the 23 direction (SCOPE, Lepton 23); the CP sign
follows from the quark sign through the readout (`FlavorCurrent.lepton_readout_reverses`).
-/

/-!

# The reactor angle as a node conductance into the spatial axes

The PMNS reactor angle is written `sin²θ₁₃ = (σ − χ)/α⁻¹`. Its pieces are E8 quantities with
established readings:
* `α = 1/Z_geo` is the node admittance in units of one open channel (`E8Substrate.causalCoupling`),
  and a node's through weight is its conductance in those units
  (`ParticleSubstrate.HandoffAdmittance.node_current`, Landauer's relation derived from the two streams);
* `σ − χ = D − 1` are the spatial axes (`E8Constants.VevLedger.noiseDenominator_eq_orthogonal`),
  the axes on which readout events occur (`E8Constants.VevEvent`).

**Reactor construction.** The outlets are the `D − 1` spatial axes: the transfer out of the block
is one counted event (PM-1 Toll, `PersistenceMechanics.EventCount`), the time axis never fires
(`E8Constants.VevEvent.time_never_fires`), and the spatial axes share equally
(`DressingEvent.event_law_spatial`, as for the dressing). Each outlet is one leg from the reference
node, because the reference axis is the lepton axis (`E8Transfer.NodeElimination.one_leg`), at leg
price `α = 1/Z_geo` (`ParticleSubstrate.SectorToll.calibrated_leg_price`). Admittances add
(`ConductionRule.parallel_three`), giving `(D − 1)/Z_geo` (`reactor_event_outlets`). These are
cited readings (SCOPE, Lepton 13). The comparison with data is in e8p
(`E8PConstants.FlavorPulls.reactor_pull`).

**Atmospheric construction.** `atmospheric_role_form` writes the value as a bisection times
`1 + π/(ν+σ)`. Its derivation is `LeptonAction.conducted_offset` with `LeptonRoutes.atmospheric_wall`
(SCOPE, Lepton 23).
-/

noncomputable section
namespace ParticleTransfer.PMNSGeometry

open ParticleTransfer

/-- Active bulk capacity basin `ν+σ`. -/
def capacityBasin : ℕ := E8Substrate.E8Values.nu + E8Substrate.E8Values.sigma

theorem capacityBasin_eq : capacityBasin = 21 := by
  norm_num [capacityBasin, E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.sigma_eq]

/-- Bare two-channel bisection. -/
def bareBisection : ℝ := 1 / E8Substrate.E8Values.chi

/-- Bulk strain carried by the capacity basin. -/
def bulkStrain : ℝ := Real.pi / capacityBasin

/-- Dressed atmospheric squared sine. -/

theorem atmospheric_role_form : PMNS.sineSquared 1 = bareBisection * (1 + bulkStrain) := by
  unfold bareBisection bulkStrain capacityBasin
  rw [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.sigma_eq]
  simp [PMNS.sineSquared]
  ring

/-- The bulk strain puts the atmospheric angle in the upper octant. -/
theorem atmos_upper_octant : (1 / 2 : ℝ) < PMNS.sineSquared 1 := by
  rw [atmospheric_role_form]
  unfold bareBisection bulkStrain capacityBasin
  rw [E8Substrate.E8Values.chi_eq, E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.sigma_eq]
  norm_num
  nlinarith [Real.pi_pos]

/-- Colour-sector remainder `σ−χ`. -/
def colourRemainder : ℕ := E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi

theorem colourRemainder_eq : colourRemainder = 3 := by
  norm_num [colourRemainder, E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]

/-- Reactor (colour cross-talk) squared sine. -/

theorem reactor_role_form : PMNS.sineSquared 2 = colourRemainder / E8Substrate.geometricIndex := by
  unfold colourRemainder
  rw [E8Substrate.E8Values.sigma_eq, E8Substrate.E8Values.chi_eq]
  simp [PMNS.sineSquared]

/-- Atmospheric octant. -/
inductive Octant
  | lower
  | upper
  deriving DecidableEq, Repr

/-- Selected octant: the bulk strain makes it upper. -/
def selectedOctant : Octant := .upper

theorem selectedOctant_eq : selectedOctant = .upper := rfl

/-- CP sign branch. -/
inductive CPBranch
  | positiveSin
  | negativeSin
  deriving DecidableEq, Repr

/-- **The CP branch is read off the substrate orientation.**
`ChiralityConvention.Orientation.referenceOrientation` is the substrate object
that fixes the reference's chirality orientation (`reference_proj`); the branch is
its image under `left ↔ negativeSin`. The mixing data cannot select the branch
(`ReferenceFlavor.ckm_normSq_conj`). The map is not a separate convention: the quark sign is the
wall-naming convention (`CKM`), and the printed PMNS matrix is the adjoint of the lepton vertex,
so its sign is the opposite (`FlavorCurrent.lepton_readout_reverses`). -/
def selectedCPBranch : CPBranch :=
  match E8Action.ChiralityConvention.Orientation.referenceOrientation with
  | .left => CPBranch.negativeSin
  | .right => CPBranch.positiveSin

theorem selectedCPBranch_eq : selectedCPBranch = .negativeSin := by
  simp only [selectedCPBranch,
    E8Action.ChiralityConvention.Orientation.referenceOrientation]

/-- **The reactor outlets are the dressing's.** With the event law of the dressing (no weight on the
time axis, the spatial axes equivalent; `DressingEvent.event_law_spatial`), each spatial outlet takes
`1/3` of the transfer; with each outlet passing the node admittance `α` in parallel the reactor
probability is `(D − 1) α`. -/
theorem reactor_event_outlets (w f : Fin 4 → ℝ) (hf0 : f 0 = 0) (hZ : 0 < ∑ j, w j * f j)
    (h12 : w 1 * f 1 = w 2 * f 2) (h13 : w 1 * f 1 = w 3 * f 3) :
    w 0 * f 0 / (∑ j, w j * f j) = 0 ∧
      w 1 * f 1 / (∑ j, w j * f j) = 1 / ((E8Substrate.E8Values.D : ℝ) - 1) ∧
      w 2 * f 2 / (∑ j, w j * f j) = 1 / ((E8Substrate.E8Values.D : ℝ) - 1) ∧
      w 3 * f 3 / (∑ j, w j * f j) = 1 / ((E8Substrate.E8Values.D : ℝ) - 1) ∧
      PMNS.sineSquared 2 = ((E8Substrate.E8Values.D : ℝ) - 1) * (1 / E8Substrate.geometricIndex) := by
  obtain ⟨h0, h1, h2, h3⟩ := DressingEvent.event_law_spatial w f hf0 hZ h12 h13
  have hD : ((E8Substrate.E8Values.D : ℝ) - 1) = 3 := by
    rw [E8Substrate.E8Values.D_eq]; norm_num
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · rw [h1, hD]
  · rw [h2, hD]
  · rw [h3, hD]
  · rw [hD]; norm_num [PMNS.sineSquared, div_eq_mul_inv]

end ParticleTransfer.PMNSGeometry
