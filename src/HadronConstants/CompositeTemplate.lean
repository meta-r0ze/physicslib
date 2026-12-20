import HadronAction.HadronForm
import HadronSubstrate.Nucleon
import E8Action.PairSubRecord
import ParticleConstants.BoundaryCredits
import ParticleConstants.BoundaryInterface

/-! # Composite prices in electron units

The catalogue supplies switches. The proposed coefficients below are scoped
to the six exported masses. Other composites can use the partial template
without inheriting an extrapolated rest.
-/

noncomputable section
namespace HadronConstants
open HadronSubstrate HadronAction.HadronForm E8Substrate.E8Values

/-- One proposed half-step per line part, also used in the spin spectrum. -/
def strangeStep : ℝ := (sigma : ℝ) / 2 * E8Substrate.geometricIndex

namespace CompositeTemplate

/-- **Proposed line-part cost.** The direction register has `sigma` addresses, but neither
that cardinality nor the two valid cover returns fixes occupation or a price divided by two.
`lineCost` retains the proposed half-step allocation; `HadronConstants.strangeStep` and the kaon
identities preserve the old total ledger. Deriving this coefficient requires an actual
service/currency and ownership law, not selection by a spectrum comparison. -/
def lineCost (x : Composite) : ℝ := lineParts x * strangeStep

theorem lineCost_of_zero {x : Composite} (h : lineParts x = 0) : lineCost x = 0 := by
  simp [lineCost, h]

open E8Substrate.E8Values in
/-- **The hold.** A closed composite holds the one-cycle causal cone, `Δ²` events
(`CausalCone.causalCone_eq_sq`), plus its line parts' cost; an open one holds `χ` cells, each a
minimal defect (`E8Substrate.geometricIndex`), plus its line parts' cost. -/
def hold (x : Composite) : ℝ :=
  if Closes x then (CausalCone.causalCone : ℝ) + lineCost x
  else (chi : ℝ) * E8Substrate.geometricIndex + lineCost x

/-- **The open hold**: `χ` cells plus the line cost. -/
theorem open_hold_eq {x : Composite} (h : ¬ Closes x) :
    hold x = (E8Substrate.E8Values.chi : ℝ) * E8Substrate.geometricIndex + lineCost x := by
  simp [hold, h]

/-- **The closed hold with line parts**: cone plus `σℓ/2` cells. -/
theorem closed_hold_eq {x : Composite} (h : Closes x) :
    hold x = (CausalCone.causalCone : ℝ) +
      (E8Substrate.E8Values.sigma : ℝ) * (lineParts x : ℝ) / 2 * E8Substrate.geometricIndex := by
  simp only [hold, lineCost, h, ↓reduceIte, strangeStep]
  ring

open E8Substrate.E8Values in
/-- **The covering term.** A closed composite saves its sphere's covering, `-πD` (FC `LightPair`). -/
def covering (x : Composite) : ℝ := if Closes x then -(Real.pi * (D : ℝ)) else 0

/-- Partial price used for Λ while its interface is open. -/
def template (x : Composite) : ℝ := hold x + covering x

/-- Proposed coefficients. A zero Margin divisor means no Margin term (division by zero in ℝ).
`bindingCoupling` is the shared binding Protocol coupling (negative for a saving). -/
structure ProposedCoefficients where
  tollLegs : ℤ := 0
  marginDivisor : ℝ := 0
  content : ℝ := 0
  chargeLoad : ℝ := 0
  bindingCoupling : ℝ := 0

/-- **Content per extra light d.** The owned held-coordinate support is `σ + χ` legs: interface
support on a closed composite (`ParticleConstants.BoundaryInterface.interface_leg_count`) and
occupancy `χ + σ` on a line-bearing composite (`HadronSubstrate.StrangeCarrier.kaon_occupancy`).
One extra closing orientation carries half of that support. An open composite with no line part
owns neither support and holds zero. The support cardinalities are library theorems; pricing the
one extra closing orientation at half the support is the narrow owner rule recorded here. -/
noncomputable def contentPerExtraLightD (x : Composite) : ℝ :=
  if Closes x ∨ 0 < lineParts x then ((sigma : ℝ) + chi) / 2 else 0

/-- Proposed coefficients for the nucleon, pion and kaon switch patterns. The nucleon Toll and
Margin coefficients were selected by matching data (`CompositeMassPulls`); the content per extra
light d is `contentPerExtraLightD` on the line-bearing uncharged branch, and the open line-bearing
binding coupling is shared by both kaon rows. -/
def proposed (x : Composite) : ProposedCoefficients :=
  if Closes x then
    if Charged x then
      { tollLegs := sigma, marginDivisor := chi, content := -1, chargeLoad := -((D : ℝ) + 1 / D) }
    else
      { tollLegs := (sigma : ℤ) - chi, marginDivisor := 1, content := (sigma : ℝ) / 2 }
  else
    let load := -(((sigma : ℝ) - chi) / chi)
    if lineParts x = 0 then
      { content := -((chi : ℝ) * sigma) + ChannelShares.unitShare, chargeLoad := load }
    else
      { content := if Charged x then 0 else contentPerExtraLightD x,
          bindingCoupling := -((chi : ℝ) * ChannelShares.halfTurnShare), chargeLoad := load }

def reference (x : Composite) : ℝ := if Closes x then Units.inverseD else 0

def margin (p : ProposedCoefficients) : ℝ :=
  -(E8Substrate.marginTerm E8Substrate.baseline / p.marginDivisor)

def binding (p : ProposedCoefficients) : ℝ :=
  p.tollLegs * E8Substrate.tollTerm E8Substrate.baseline + margin p + p.bindingCoupling

/-- **The charged term**: one electron unit per valid colour return of a charged whole's
electric reading. The reading is colour-blind, so every held colour state is a valid return
(`PairSubRecord.held_on_all_colours`), and a held reading is paid once per valid return
(ParticleConstants `MassHop.held_return_counts`, from `StateIdentity`). Closed (three quarks):
`PairSubRecord.baryonColourStates = 1`; open (q q̄): `quarkAntiquarkPairStates = 9`. -/
def chargedReturns (x : Composite) : ℝ :=
  if Closes x then (E8Action.PairSubRecord.baryonColourStates : ℝ)
  else (E8Action.PairSubRecord.quarkAntiquarkPairStates : ℝ)

theorem chargedReturns_proton : chargedReturns Composite.proton = 1 := by
  simp [chargedReturns, proton_closes, E8Action.PairSubRecord.baryonColourStates_eq]

theorem chargedReturns_pionPlus : chargedReturns Composite.pionPlus = 9 := by
  simp [chargedReturns, pionPlus_open, E8Action.PairSubRecord.quarkAntiquarkPairStates_eq]

theorem chargedReturns_kaonPlus : chargedReturns Composite.kaonPlus = 9 := by
  simp [chargedReturns, kaonPlus_open, E8Action.PairSubRecord.quarkAntiquarkPairStates_eq]

/-- Content, then for a charged whole its valid returns; the charge load is shared by every
charged composite and by every line-bearing uncharged composite (both kaon rows). -/
def boundary (x : Composite) (p : ProposedCoefficients) : ℝ :=
  p.content + if Charged x then chargedReturns x + p.chargeLoad * E8Constants.Values.alpha
  else if 0 < lineParts x then p.chargeLoad * E8Constants.Values.alpha else 0

/-- C after the Protocol credit already in the template. -/
def rest (x : Composite) (p : ProposedCoefficients) : ℝ :=
  reference x + binding p + boundary x p

/-- B prices signed spin totals relative to the light anchor. PairSpin
gives −3 for both N and π. A joint occupation is not an assignment of
simultaneous classical values to overlapping pairs. PairSubRecord's
unit price and the mass ratio remain supplied readings. -/
def spin (states : ℕ) (r : ℝ) (a b c : ℚ) : ℝ :=
  E8Action.PairSubRecord.unitPrice states Units.line 1 1 *
    ((a : ℝ) + 3 + (b : ℝ) * r + (c : ℝ) * r ^ 2)

/-- Pair weights are supplied by a spin sector, independently of A and C. -/
structure SpinSector where
  ratio : ℝ
  ll : ℚ
  ls : ℚ
  ss : ℚ

/-- Apply B once, also usable on an isospin mean of anchored rows. -/
def withSpin (base : ℝ) (closed : Bool) (s : SpinSector) : ℝ :=
  base + spin (if closed then E8Action.PairSubRecord.quarkPairStates
              else E8Action.PairSubRecord.quarkAntiquarkPairStates) s.ratio s.ll s.ls s.ss

theorem spin_anchor (base r : ℝ) (closed : Bool) :
    withSpin base closed ⟨r, -3, 0, 0⟩ = base := by
  simp [withSpin, spin]

/-- A holds the cone or cells, with the other proposed half-step for open
lines. B adds only a supplied spin increment. C books
the covering in the template and the remaining interface in `rest`.
The default binding coefficients are data-selected (see `proposed`). -/
def row (x : Composite) (p : ProposedCoefficients := proposed x)
    (sector : Option SpinSector := none) : ℝ :=
  let base := template x + (if Closes x then 0 else lineCost x) + rest x p
  match sector with
  | none => base
  | some s => withSpin base (decide (Closes x)) s

theorem open_cells {x : Composite} (h : ¬ Closes x) (p : ProposedCoefficients) :
    row x p = ((chi : ℝ) + sigma * (lineParts x : ℝ)) * E8Substrate.geometricIndex +
      rest x p := by
  simp only [row, template, covering, open_hold_eq h, h, ↓reduceIte, lineCost, strangeStep]
  ring

theorem closed_row {x : Composite} (h : Closes x) (p : ProposedCoefficients) :
    row x p = template x + rest x p := by simp [row, h]

/-- **The pion splitting is the charged reading's valid returns.** π⁺ and π⁰ have the same
content field, so their boundary difference is the nine valid returns (`chargedReturns`) less
the charged-loop load. The old proposed `σ + D` was this count. -/
theorem pion_charged_returns :
    boundary Composite.pionPlus (proposed Composite.pionPlus) -
        boundary Composite.pion0 (proposed Composite.pion0) =
      9 - ((sigma : ℝ) - chi) / chi * E8Constants.Values.alpha := by
  simp [boundary, proposed, pionPlus_open, pion0_open, lineParts_pionPlus, lineParts_pion0,
    charged_switches.2.2.1, charged_switches.2.2.2.1, chargedReturns_pionPlus]
  ring

open ParticleConstants.BoundaryCredits in
/-- **The nucleon Toll legs are configuration wires** (candidate reading, HadronConstants TODO §1).
The data-selected legs (`CompositeMassPulls`: proton 5, neutron 3) are the substrate's split
σ = 3 position wires + χ boundary wires (`BoundaryCredits.coordinate_split_counts`,
`RowTemplate.boundary_wires_are_time`): the neutral nucleon's binding uses the position wires,
the charged one also the boundary wires. Why charge adds them, from cited readings: a charged
whole carries net compensating boundary flux (HadronAction `ElectricReader.shell_reading`), and
a boundary-coupled protocol routes all its flux through the χ = 2 boundary
(`BoundaryHolonomyOwnsPath`, PM-5); a neutral whole has no such flux. The Margin divisor
(1 neutral, χ charged) is not derived here (HadronConstants TODO §1). -/
theorem nucleon_binding_legs :
    (proposed Composite.proton).tollLegs = ((positionWires.card + boundaryWires.card : ℕ) : ℤ) ∧
      (proposed Composite.neutron).tollLegs = ((positionWires.card : ℕ) : ℤ) := by
  rw [show positionWires.card = 3 by decide +kernel, show boundaryWires.card = 2 by decide +kernel]
  simp only [proposed, proton_closes, neutron_closes, charged_switches.1, charged_switches.2.1,
    ↓reduceIte, sigma_eq, chi_eq]
  norm_num

theorem geometricIndex_pillars : E8Substrate.geometricIndex =
    E8Substrate.capacityTerm E8Substrate.baseline + E8Substrate.mapTerm E8Substrate.baseline +
    E8Substrate.protocolTerm E8Substrate.baseline + E8Substrate.governorTerm E8Substrate.baseline +
    E8Substrate.tollTerm E8Substrate.baseline + E8Substrate.marginTerm E8Substrate.baseline := rfl

end CompositeTemplate
end HadronConstants
