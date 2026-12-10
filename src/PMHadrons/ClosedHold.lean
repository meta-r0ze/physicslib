import PMHadrons.HadronForm
import PMFermionConstants.Localization

/-!
# The closed hold: a support-rule instance and the one-cycle area cone

`HadronForm.closed_holds_area` and `open_holds_line` read the hold's dimension from FC's support rule
for any instance. This module gives the composite's own instance and connects dimension 2 to the
`Δ²` cone.

* `regulates x`: what a composite regulates at each tier. A closed composite owns its boundary
  (`NucleonInterface.no_flux_admissible`: no flux leaves), so it regulates the boundary
  coordinates; an open one regulates configuration only. The switch is `HadronForm.Closes`, read
  from the parts.
* `regulates_support`, `regulates_minimal`: with the geometric support typing, the held dimension
  `heldDim x` (2 closed, 1 open) and the sphere as the closed surface, `regulates x` satisfies FC's
  `SupportRule` and Economy's `MinimalHeld`.
* `closes_holds_area`, `open_holds_line'`: so `closed_holds_area` / `open_holds_line` apply: a
  closed composite holds dimension 2, an open one dimension 1.
* `closed_hold_card`: the dimension-2 held region of one cycle is FC's `Localization.held` at tier
  2, the area cone `{t < Δ, |x| ≤ t}`, with `Δ²` events: `NucleonBase.causalCone`.

Premise (named): a closed composite regulates its boundary coordinates and an open one its
configuration coordinates (the reading of `no_flux_admissible`). The sphere is the closed surface
(`Derived.boundary_sphere`).
-/

noncomputable section
namespace PMHadrons.ClosedHold
open PMFermionConstants.SupportDimension PMSubstrate.E8Values HadronForm

/-- What a composite regulates at each tier: its boundary if it closes, its configuration if not. -/
def regulates (x : Composite) : Increment :=
  fun _ => if Closes x then boundaries else configurations

/-- The held dimension: 2 for a closed composite, 1 for an open one. -/
def heldDim (x : Composite) : ℕ → ℕ := fun _ => if Closes x then 2 else 1

/-- The closed surface a closed composite owns: the sphere. -/
def surfaceOf (x : Composite) : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface :=
  fun _ => if Closes x then some (.orientable 0) else none

theorem boundaries_kind : ∀ c ∈ boundaries, kind c = .boundary := by decide +kernel

theorem configurations_kind : ∀ c ∈ configurations, kind c = .configuration := by decide +kernel

theorem boundaries_nonempty : boundaries.Nonempty :=
  Finset.card_pos.mp (by rw [family_counts.2.2, chi_eq]; norm_num)

theorem configurations_nonempty : configurations.Nonempty :=
  Finset.card_pos.mp (by rw [family_counts.2.1, sigma_eq]; norm_num)

theorem geometric_typing : SupportTyping geometricDimension := ⟨rfl, rfl, rfl, rfl⟩

/-- **The composite's regulation satisfies FC's support rule.** -/
theorem regulates_support (x : Composite) :
    SupportRule geometricDimension (heldDim x) (surfaceOf x) (regulates x) := by
  intro n c hc
  by_cases h : Closes x
  · simp only [regulates, h, ↓reduceIte] at hc
    simp [heldDim, surfaceOf, h, boundaries_kind c hc, geometricDimension]
  · simp only [regulates, h, ↓reduceIte] at hc
    simp [heldDim, h, configurations_kind c hc, geometricDimension]

/-- **Economy: the composite holds no more than it regulates.** -/
theorem regulates_minimal (x : Composite) : MinimalHeld geometricDimension (heldDim x) (regulates x) := by
  intro n m hm
  by_cases h : Closes x
  · obtain ⟨c, hc⟩ := boundaries_nonempty
    have := hm c (by simp [regulates, h, hc])
    simpa [heldDim, h, boundaries_kind c hc, geometricDimension] using this
  · obtain ⟨c, hc⟩ := configurations_nonempty
    have := hm c (by simp [regulates, h, hc])
    simpa [heldDim, h, configurations_kind c hc, geometricDimension] using this

/-- **A closed composite holds an area** (`closed_holds_area` on the composite's instance). -/
theorem closes_holds_area {x : Composite} (hx : Closes x) (n : ℕ) : heldDim x n = 2 := by
  obtain ⟨c, hc⟩ := boundaries_nonempty
  exact closed_holds_area geometric_typing (regulates_support x) (regulates_minimal x)
    ⟨c, by simp [regulates, hx, hc], boundaries_kind c hc⟩

/-- **An open composite holds a line** (`open_holds_line` on the composite's instance). -/
theorem open_holds_line' {x : Composite} (hx : ¬ Closes x) (n : ℕ) : heldDim x n = 1 := by
  obtain ⟨c, hc⟩ := configurations_nonempty
  refine open_holds_line geometric_typing (regulates_support x) (regulates_minimal x)
    ⟨c, by simp [regulates, hx, hc], configurations_kind c hc⟩ ?_
  intro c' hc'
  simp only [regulates, hx, ↓reduceIte] at hc'
  rw [configurations_kind c' hc']
  decide

/-- **The dimension-2 region of one cycle is the `Δ²` cone.** FC's held region at tier 2 is the
area cone `{t < Δ, |x| ≤ t}`; it has `NucleonBase.causalCone = Δ²` events. -/
theorem closed_hold_card (shape : PMSubstrate.PersistenceCounts.CausalCones.Shape) :
    (PMFermionConstants.Localization.held shape 2).card = NucleonBase.causalCone := by
  rw [NucleonBase.causalCone_eq_sq]
  have h : PMFermionConstants.Localization.held shape 2 =
      PMFermionConstants.Localization.areaCone shape Delta := by
    unfold PMFermionConstants.Localization.held PMFermionConstants.Localization.heldAt
    rfl
  rw [h, PMFermionConstants.Localization.area_card]

/-- The nucleons close and hold an area; the mesons are open and hold a line. -/
theorem nucleons_hold_area (n : ℕ) :
    heldDim Composite.proton n = 2 ∧ heldDim Composite.neutron n = 2 :=
  ⟨closes_holds_area proton_closes n, closes_holds_area neutron_closes n⟩

theorem mesons_hold_line (n : ℕ) :
    heldDim Composite.pion0 n = 1 ∧ heldDim Composite.pionPlus n = 1 ∧
      heldDim Composite.kaon0 n = 1 ∧ heldDim Composite.kaonPlus n = 1 :=
  ⟨open_holds_line' pion0_open n, open_holds_line' pionPlus_open n,
    open_holds_line' kaon0_open n, open_holds_line' kaonPlus_open n⟩

end PMHadrons.ClosedHold
