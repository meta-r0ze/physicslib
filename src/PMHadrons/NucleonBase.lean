import PMHadrons.MesonMasses
import PMSubstrate.PersistencePremises
import PMFermionConstants.LightPair
import Mathlib.Tactic

/-!

# The nucleon base is Margin's causal cone

The two composite bases are both **pillar counts**, not fitted numbers:

* mesons: `n = χ + σ·ℓ` substrate cells — the Map base `χ` plus, for each line-tier
  carrier, the Protocol interaction-direction count `σ` (`StrangeCarrier`);
* nucleons: the base `Δ²` is **Margin's causal cone of one cycle** — the events reachable from an
  origin in one clock period at speed one, `{(t, x) : t < Δ, |x| ≤ t}`, which number exactly `Δ²`
  (`PMSubstrate.PersistencePremises.causal_cone_card`). Each held event has unit price.

`causal_cone_card` is the substrate theorem; here it is connected to the nucleon ledger
`CompositeMasses.base = Δ² − πD − 1/D`, so the leading `Δ²` is the cone, not an independent
integer. This is the pillar-consistent answer to "why the nucleons and the mesons use different
bases". Nucleons count the cone events. Mesons count whole cells.

**The `-πD` residual** (`base_residual_pair_covering`): `πD = 2πχ` (`D = 2χ`), the full curvature of
the owned sphere, two spin-half covers (FC `LightPair.pairCovering`). Candidate reading
(`CoveringAtRest`, FC TODO u and d rows; `residual_is_pair_run`: the pair runs every boundary
stream of the sphere): the composite owns the sphere and saves its covering, as
the muon saves its `πχ` (`CorrectionsII.DynamicalPricing`: the structural phase is included once and
saved once); here the inclusion sits in the light pair (`u + d = 2πχ`) and the saving in the
composite (`-πD`). Both nucleons contain exactly one `ud` pair (`uud`, `udd`), so the term is in the
shared base. The pion (`q q̄`) has no `ud` pair and its ledger has no such term. The nucleus link
weight is the same `πD` (PMAtoms `LinkWeights.mapWeight`).
-/

noncomputable section

namespace PMHadrons.NucleonBase

open Finset
open PMSubstrate.E8Values PMSubstrate.OccupancyCost

/-- The number of causal-cone events in one cycle, `{(t, x) : t < Δ, |x| ≤ t}`. -/
def causalCone : ℕ :=
  ∑ t ∈ range Delta, (Icc (-(t : ℤ)) t).card

/-- **The causal cone of one cycle has `Δ²` events** — Margin's count. -/
theorem causalCone_eq_sq : causalCone = Delta ^ 2 :=
  PMSubstrate.PersistencePremises.causal_cone_card Delta

/-- **The base residual's `πD` is the light pair's covering `2πχ`.** -/
theorem base_residual_pair_covering :
    Real.pi * (D : ℝ) = PMFermionConstants.LightPair.pairCovering := by
  unfold PMFermionConstants.LightPair.pairCovering
  rw [D_eq, chi_eq]
  push_cast
  ring

/-- **The base residual is what the nucleon's light pair runs.** The `ud` pair runs every boundary
stream of the nucleon's sphere (FC `LightPair.pair_runs_closure`), carrying `2 pi chi = pi D`. The
nucleon owns the sphere and saves it: its `-pi D`. -/
theorem residual_is_pair_run (e : Bool ≃ PMFermionConstants.BoundaryInterface.Stream) (c : Fin 3) :
    ∑ s ∈ PMFermionConstants.LightPair.runStreams e (.inl (c,0)) (.inr (.inl (c,0))) ∪
        PMFermionConstants.LightPair.runStreams e (.inl (c,1)) (.inr (.inl (c,1))),
        2 * PMFermionConstants.BoundaryInterface.streamPrice s = Real.pi * (D : ℝ) :=
  (PMFermionConstants.LightPair.pair_runs_closure e c).2.trans base_residual_pair_covering.symm

theorem causalCone_eq : causalCone = 1849 := by
  rw [causalCone_eq_sq, PMSubstrate.E8Values.Delta_eq]
  norm_num

/-- **The nucleon base carries Margin's causal cone.** `base = Δ² − πD − 1/D` with `Δ²` the
one-cycle causal-cone count, so the nucleon's leading room is the cone, not an independent
integer. -/
theorem base_eq_causalCone :
    PMHadrons.CompositeMasses.base =
      (causalCone : ℝ) - Real.pi * (D : ℝ) - 1 / (D : ℝ) := by
  unfold causalCone PMHadrons.CompositeMasses.base
  rw [PMSubstrate.PersistencePremises.causal_cone_card Delta, Nat.cast_pow]

/-- **The proton mass is the causal-cone base minus the pillar costs.** -/
theorem proton_eq_causalCone :
    PMHadrons.CompositeMasses.proton =
      (causalCone : ℝ) - Real.pi * (D : ℝ) - 1 / (D : ℝ) +
        (sigma : ℝ) * PMHadrons.CompositeMasses.zTol -
          PMHadrons.CompositeMasses.zMar / (chi : ℝ) -
            PMConstants.Values.alpha * ((D : ℝ) + 1 / (D : ℝ)) := by
  unfold PMHadrons.CompositeMasses.proton
  rw [base_eq_causalCone]

/-- The shared base counts cone events. The two corrections remain in the residual. -/
def baseFootprint : Footprint :=
  { events := causalCone
    residual := -Real.pi * (D : ℝ) - 1 / (D : ℝ) }

theorem base_eq_cost : PMHadrons.CompositeMasses.base = cost baseFootprint := by
  rw [base_eq_causalCone]
  have event_cost (n : ℕ) (r : ℝ) : cost { events := n, residual := r } = (n : ℝ) + r := by
    simp [cost]
  rw [baseFootprint, event_cost]
  ring

/-- Add the whole proton Toll charge. The fractional Margin term stays in the residual. -/
def protonFootprint : Footprint :=
  baseFootprint.add
    { toll := sigma
      residual := -PMHadrons.CompositeMasses.zMar / (chi : ℝ) -
        PMConstants.Values.alpha * ((D : ℝ) + 1 / (D : ℝ)) }

/-- Add the neutron Toll, Margin, and boundary entries to the shared base. -/
def neutronFootprint : Footprint :=
  baseFootprint.add
    { toll := (sigma : ℤ) - (chi : ℤ)
      margin := -1
      residual := (sigma : ℝ) / 2 }

theorem proton_eq_cost : PMHadrons.CompositeMasses.proton = cost protonFootprint := by
  rw [PMHadrons.CompositeMasses.proton, protonFootprint, cost_add, ← base_eq_cost]
  simp [cost, PMHadrons.MesonMasses.tollTerm_eq_zTol, PMHadrons.MesonMasses.marginTerm_eq_zMar]
  ring

theorem neutron_eq_cost : PMHadrons.CompositeMasses.neutron = cost neutronFootprint := by
  rw [PMHadrons.CompositeMasses.neutron, neutronFootprint, cost_add, ← base_eq_cost]
  simp [cost, PMHadrons.MesonMasses.tollTerm_eq_zTol, PMHadrons.MesonMasses.marginTerm_eq_zMar]
  ring

end PMHadrons.NucleonBase
