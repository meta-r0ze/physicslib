import HadronConstants.NucleonLedger
import HadronConstants.Content
import HadronAction.ClockReserve
import ParticleConstants.BoundaryCredits

/-!
# The row of a nucleon, by its three systems and their pillars

A nucleon is three systems (`NucleonLedger`): **A** the room that it holds, **B** the record in it (colour and spin), **C** the interface to the outside. Each has six pillars. An entry is the price of that pillar in the row, for a refresh.

| Pillar | A. The room | B. The record | C. The interface |
| --- | --- | --- | --- |
| Protocol | `0`. The three parts tick on one clock (`NucleonInterface.slot_time`) | `0`. The singlet turns at one rate (`HeldNucleon.singlet_held`) | `−πD`. The cover of the pair is run once and not two times (`covering_eq_pair`) |
| Map | `0`. The room covers each shift (`ClosedHold.admitted_covers`) | `0`. One return of colour, and the room has paid it (`CompositeTemplate.chargedReturns`) | `−1/D`. The reference is shared by the `D` rows (`reference_eq_share`) |
| Margin | `0`. The lines keep a reserve that is no bill (`InterfaceBilling`) | the price of a flip, `0` in the least state | the Margin term, shared by the wires of the boundary that carry flux |
| Toll | in the room: `43` for each of `43` ticks | in the room | the Toll term for each wire in use |
| Governor | `0`. No debt at rest (`NucleonOperations.line_debt`) | `0`. Gain one | the charge load, for a charged whole |
| Capacity | `Δ²` | one state of colour | **the content**: `σ/2` for the neutron. A reserve of the clock gives this number (`HadronAction.ClockReserve`), with a test that it fails for wholes with an s |

* `counts`: **one switch gives the counts of Toll and Margin.** Let `b` be the wires of the boundary with flux, two for a charged whole and none for a neutral one. Then the Toll counts `3 + b` wires, and the Margin term is shared by `b` wires, or whole if there is none. So the four numbers `(5, 2)` and `(3, 1)` are one fact.
* `content`: the content of both rows is the number that the least reserve of the clock has.
* `nucleon_row`: so each row is fixed by `b` and by the number of d less u.

**Premises.** A closed whole holds the cone of its boundary (SCOPE). Each wire in use registers one Toll in a refresh, and the wires with flux share one Margin term alike. Those of `HadronAction.ClockReserve`. The reference and the cover as in `NucleonLedger`.
-/

noncomputable section
namespace HadronConstants.ThreeSystems
open HadronSubstrate HadronAction HadronAction.HadronForm CompositeTemplate E8Substrate.E8Values ParticleConstants.BoundaryCredits

/-- The wires of the boundary that carry flux. -/
def withFlux (x : Composite) : Finset (Fin 5) := if Charged x then boundaryWires else ∅

/-- **One switch for the counts of Toll and Margin.** -/
theorem counts (n : Nucleon) : (proposed n.toComposite).tollLegs = ((positionWires.card + (withFlux n.toComposite).card : ℕ) : ℤ) ∧
    (proposed n.toComposite).marginDivisor = ((max 1 (withFlux n.toComposite).card : ℕ) : ℝ) := by
  have p : positionWires.card = 3 := by decide +kernel
  have b : boundaryWires.card = 2 := by decide +kernel
  cases n <;> simp only [Nucleon.toComposite, proposed, withFlux, proton_closes, neutron_closes, charged_switches.1, charged_switches.2.1, ↓reduceIte, p, b,
    Finset.card_empty, sigma_eq, chi_eq] <;> norm_num

/-- **The content has the value of the least reserve of the clock.** -/
theorem content (c : Fin 3) : IsLeast {r : ℚ | ClockReserve.Enough (ClockReserve.ahead 2 1 c) r} ((sigma : ℚ) / 2) ∧ (proposed Composite.neutron).content = (((sigma : ℚ) / 2 : ℚ) : ℝ) ∧
    IsLeast {r : ℚ | ClockReserve.Enough (ClockReserve.ahead 1 2 c) r} 0 ∧ (proposed Composite.proton).content = 0 := by
  refine ⟨(ClockReserve.nucleon c).1, ?_, (ClockReserve.nucleon c).2, nucleon_content.2⟩
  simp [proposed, neutron_closes, charged_switches.2.1]

/-- **The row**, pillar by pillar: room, cover, reference, Toll, Margin, reserve and charge load. -/
theorem nucleon_row (n : Nucleon) : row n.toComposite = (HadronSubstrate.CausalCone.causalCone : ℝ) - Real.pi * D + HadronSubstrate.Units.inverseD +
    (positionWires.card + (withFlux n.toComposite).card : ℕ) * E8Substrate.tollTerm E8Substrate.baseline -
    E8Substrate.marginTerm E8Substrate.baseline / (max 1 (withFlux n.toComposite).card : ℕ) + (proposed n.toComposite).content +
    (if Charged n.toComposite then (proposed n.toComposite).chargeLoad * E8Constants.Values.alpha else 0) := by
  have t := (counts n).1
  have m := (counts n).2
  have cl : Closes n.toComposite := by cases n <;> [exact proton_closes; exact neutron_closes]
  have lp : lineParts n.toComposite = 0 := by cases n <;> [exact lineParts_proton; exact lineParts_neutron]
  have tr : ((proposed n.toComposite).tollLegs : ℝ) = ((positionWires.card + (withFlux n.toComposite).card : ℕ) : ℝ) := by rw [t]; norm_cast
  simp only [row, template, hold, covering, rest, reference, binding, margin, boundary, chargedReturns, cl, lineCost_of_zero lp, ↓reduceIte, tr, m]
  split <;> ring

end HadronConstants.ThreeSystems
