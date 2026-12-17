import E8Action.RayPersistence
import E8Substrate.ClockScale
import PersistenceMechanics.UnitaryPillars
import E8Action.ReferenceDetuning
import E8Action.SplitUpdate
import E8Substrate.NetCost
import PersistenceMechanics.PillarNecessity
import ParticleSubstrate.LineCount
import E8Action.LightSpectrum
import ParticleSubstrate.FixedWalk
import E8Action.DomainWallSpectrum
import E8Action.CommonResponse
import E8Action.GenerationParity
import E8Substrate.PersistenceEvents
import E8Substrate.CapacityBarbier

/-!
# Sector pillars: Capacity, crossing support, substrate event counts

Capacity is intake >= demand in PillarNecessity. In the phase currency the
single-line intake is pi*Delta per refresh and demand is the principal rest
phase of the mode, using the canonical OccupancyCost.massEvents conversion.
The bound covers the exact wall branch and the LightSpectrum effective
energies alike when read as principal tick phases. Unwrapped energies and
independent-line additivity require their existing branch/admission inputs.
CapacityBarbier attains the same numerical bound as a boundary measure; this
is not an identification of a geometric boundary with an occupied phase line.
A reserve trajectory is sustained only under the explicitly stated balance law.

Protocol and the unitary Governor of the record at rest are E8Action's (`E8Action.Execution.RestProtocol`:
the scalar wall pair of `ReferenceDetuning.Hw d 0`, coherent iff the hop is present; the
single-wall reference zero mode, `hop_has_kernel`, `nonzero_energy_both_walls`;
`split_update_governor`). This module keeps the sector readings above E8Action.

GenerationParity.crossing_entry and CyclicSeesaw.cyc_support restrict forward
crossings to h -> h+1 (the adjoint hop has reverse support). FixedWalk proves
the Wilson doubler gap. These are derived spectral/support restrictions, but
the generic Governor is bounded feedback. Support alone admits arbitrarily
amplifying nonunitary cyclic matrices, as the factor-two orbit shows, even with
the independently fixed Wilson rates. Unitarity instead bounds total amplitude
norm (E8Action `RestProtocol.split_update_governor`, `restRecord`).

The substrate probabilities are 1/167 and 2/43. With N admitted trials their
expected counts are N/167 and 2N/43; independence is not needed for this sum.
A full traversal has exactly two boundary slots. There is no derived sector
trial cadence, detector/instrument or amplitude-to-event law here. Principal
phase budgets are radians, not numbers of transitions. Hence no sector C/P/G
transition count is selected. Toll is round 2; Map and Margin are round 3.
-/
noncomputable section
namespace ParticleSubstrate.SectorPillarsCPG
open Matrix E8Action E8Substrate
open PersistenceMechanics

/-- The single-line intake in canonical event units, not an event frequency. -/
abbrev lineIntake : ℝ := capacityTerm baseline

/-- Capacity as a budget predicate, independent of the other five fields. -/
def Capacity (demand : ℝ) : Prop := demand ≤ lineIntake

/-- Identifies exactly the Capacity projection of an admitted generic model.
This is not a construction of the other model mechanisms. -/
theorem capacity_is_generic {E : Type*} [NormedAddCommGroup E]
    {P : Type*} (m : PillarNecessity.Model E P) (d : ℝ)
    (hi : m.intake = lineIntake) (hd : m.demand = d) :
    PillarNecessity.Capacity m ↔ Capacity d := by
 simp only [PillarNecessity.Capacity, Capacity, hi, hd]

/-- Any principal line phase fits; a physical light eigenmode is a special case. -/
theorem principal_mode_capacity (z : ℂ) :
    Capacity (OccupancyCost.massEvents (AlignedRestPhase.eigenphase z)) := by
 simpa [Capacity, OccupancyCost.massEvents_eq, E8Substrate.E8Values.Delta_eq]
   using AlignedRestPhase.line_phase_bound z

/-- Applies to lightGap and to each effective LightSpectrum singular energy
when that energy is admitted as the coherent tick energy relative to Evac. -/
theorem light_energy_capacity (E Evac : ℝ) :
    Capacity (OccupancyCost.massEvents (AlignedRestPhase.eigenphase
      (Complex.exp (-Complex.I*(E:ℂ))*star (Complex.exp (-Complex.I*(Evac:ℂ)))))) :=
 principal_mode_capacity _

/-- The exact wall branch in the same principal-phase currency. -/
theorem wall_light_capacity (delta Evac : ℝ) :
    Capacity (OccupancyCost.massEvents (AlignedRestPhase.eigenphase
      (Complex.exp (-Complex.I*(DetuningGap.lightGap delta:ℂ))*
        star (Complex.exp (-Complex.I*(Evac:ℂ)))))) :=
 light_energy_capacity _ _

/-- The two effective forward light energies use the same reading; no
identification of this effective operator with the exact wall coin is asserted. -/
theorem effective_light_capacity (k t Evac : ℝ) :
    (∀ E ∈ ({LightSpectrum.plusSmall k t, LightSpectrum.plusLarge k t} : Set ℝ),
      Capacity (OccupancyCost.massEvents (AlignedRestPhase.eigenphase
        (Complex.exp (-Complex.I*(E:ℂ))*star (Complex.exp (-Complex.I*(Evac:ℂ))))))) := by
 intro E _
 exact light_energy_capacity E Evac

theorem excess_demand_fails (d : ℝ) (h : lineIntake < d) : ¬ Capacity d :=
 not_le_of_gt h

/-- LineCount's ceiling bound, with explicit independent-line additivity. -/
theorem excess_needs_lines (n : ℕ) (d : ℝ) (phase : Fin n → ℝ)
    (hd : lineIntake < d) (hl : ∀ i, phase i ≤ lineIntake)
    (ha : d = ∑ i, phase i) : ⌈d / lineIntake⌉₊ ≤ n ∧ 2 ≤ n :=
 LineCount.electron_unit_line_count n d phase hd hl ha

/-- Conditional reserve execution: the phase inequality supplies hi in
capacity_sustains; the resource balance recurrence remains an execution input. -/
theorem capacity_sustains_mode (z : ℂ) (reserve : ℕ → ℝ)
    (h0 : 0 ≤ reserve 0)
    (hs : ∀ t, reserve (t+1) = reserve t -
      OccupancyCost.massEvents (AlignedRestPhase.eigenphase z) + lineIntake) :
    ∀ t, 0 ≤ reserve t :=
 Pillars.capacity_sustains h0 (fun _ => principal_mode_capacity z) hs

theorem excess_depletes (d : ℝ) (hd : lineIntake < d) (reserve : ℕ → ℝ)
    (hs : ∀ t, reserve (t+1) = reserve t - d + lineIntake) :
    ∃ t, reserve t < 0 := by
 obtain ⟨t, _, ht⟩ := Pillars.starvation (r := reserve)
   (show 0 < d-lineIntake from sub_pos.mpr hd)
   (fun t => by rw [hs]; linarith)
 exact ⟨t, ht⟩

/-- Equal numerical capacities, with different geometrical/phase meanings. -/
theorem substrate_capacity : lineIntake = Real.pi * 43 ∧
    (∀ h : ℝ → ℝ, Continuous h →
      (∀ θ, h θ + h (θ+Real.pi) ≤ (E8Substrate.E8Values.Delta:ℝ)) →
      (∫ θ in (0)..(2*Real.pi), h θ) ≤ lineIntake) := by
 refine ⟨by rfl, (E8Substrate.Capacity.capacity_is_max baseline).1⟩

/-- The forward crossing in one incidence convention; the Hermitian reverse
block is not required to have this same forward-only support. -/
theorem crossing_support (y : Fin 3 → ℂ) :
    (∀ c : Fin 3, GenerationWalls.omitted true c = GenerationWalls.omitted false c+1) ∧
    (∀ i j : Fin 3, i ≠ j+1 → CyclicSeesaw.cyc y i j = 0) :=
 ⟨GenerationParity.crossing_entry, CyclicSeesaw.cyc_support y⟩

theorem fixed_doubler_restriction : GenerationIndex.CornersGapped FixedWalk.fixedRates :=
 FixedWalk.fixed_doublers_gapped

/-- The corner criterion requires the existing nonnegative-rate domain. -/
theorem doubler_criterion (a : Fin 3 → ℝ) (hA : 0 ≤ a 0+a 1) (hS : 0 ≤ a 2) :
    GenerationIndex.CornersGapped a ↔ 0 < a 0+a 1 :=
 GenerationIndex.corner_gap_nonnegative a hA hS

/-- Forward-only support does not bound feedback amplitude: the constant
colour-independent weight 2 amplifies the uniform generation vector each step. -/
theorem cyclic_feedback_counterexample :
    (∀ i j : Fin 3, i ≠ j+1 → CyclicSeesaw.cyc (fun _ => 2) i j = 0) ∧
    (∀ t : ℕ, CyclicSeesaw.cyc (fun _ => 2) *ᵥ (fun _ => (2:ℂ)^t) =
      fun _ => (2:ℂ)^(t+1)) ∧
    (∀ B : ℝ, ∃ t : ℕ, B < (2:ℝ)^t) := by
 refine ⟨CyclicSeesaw.cyc_support _, ?_, ?_⟩
 · intro t
   ext i
   fin_cases i <;> norm_num [CyclicSeesaw.cyc, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_succ] <;> ring
 · exact Pillars.runaway (a := 2) (x := fun t => (2:ℝ)^t) (by norm_num) (by norm_num)
     (fun t => by rw [pow_succ]; ring)

/-- Substrate event probabilities only. These do not set a sector trial rate. -/
theorem substrate_probabilities :
    PersistenceMechanics.EventCount.prob ({0} : Finset (Fin 167)) = 1/167 ∧
    PersistenceMechanics.EventCount.prob
      (Finset.univ.filter fun i : Fin 43 => (i:ℕ)<2) = 2/43 :=
 ⟨PersistenceEvents.corrections_as_probabilities.1,
  PersistenceEvents.corrections_as_probabilities.2.1⟩

/-- Sum of marginal event probabilities for supplied trial counts. No
independence assumption, primitive cadence or sector event identification. -/
theorem substrate_expected_counts (nP nG : ℕ) :
    (∑ _ : Fin nP, PersistenceMechanics.EventCount.prob
      ({0} : Finset (Fin 167))) = (nP:ℝ)/167 ∧
    (∑ _ : Fin nG, PersistenceMechanics.EventCount.prob
      (Finset.univ.filter fun i : Fin 43 => (i:ℕ)<2)) = (nG:ℝ)*2/43 := by
 simp only [substrate_probabilities.1, substrate_probabilities.2,
   Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
 constructor <;> ring

/-- A full clock traversal visits exactly chi=2 boundary slots. Inferring two
sector Governor events would require that each visit triggers that event. -/
theorem substrate_boundary_count :
    (Finset.univ.filter fun i : Fin 43 => (i:ℕ)<2).card = 2 := by decide +kernel

/-- Nonzero flip follows from a nonzero Economy carrier product, not from
Economy alone (the product-zero case is retained). -/
theorem economy_flip_nonzero (d : ℝ) (product : ℂ) (hp : product ≠ 0)
    (he : (d:ℂ)^3 = -product) : d ≠ 0 := by
 intro hd
 have hz : product=0 := by simpa [hd] using (congrArg Neg.neg he).symm
 exact hp hz

/-- Allowed forward positions; the adjoint reverse block is separate. -/
def allowedCrossings : Finset (Fin 3 × Fin 3) :=
 Finset.univ.filter fun ij => ij.1=ij.2+1

theorem allowed_crossing_count : allowedCrossings.card=3 := by decide +kernel

/-- Governor as removal of forbidden forward events, in EventCount's supplied
uniform event model. This is a restriction reading, not a derived trial rate. -/
theorem crossing_removal_cost (baselineEvents : Finset (Fin 3 × Fin 3)) :
    PersistenceMechanics.EventCount.prob (baselineEvents ∩ allowedCrossings) = PersistenceMechanics.EventCount.prob baselineEvents -
      PersistenceMechanics.EventCount.prob (baselineEvents \ allowedCrossings) := by
 have h := PersistenceMechanics.EventCount.removal_subtracts (baselineEvents \ allowedCrossings)
   baselineEvents Finset.sdiff_subset
 have he : baselineEvents \ (baselineEvents \ allowedCrossings) =
     baselineEvents ∩ allowedCrossings := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto
 rw [he] at h
 exact h

open E8Substrate.ClockScale E8Substrate.E8Values

/-- Remove exchange on the centred Wilson slice while retaining
the two occupied coordinates. At the actual clock step their free
drives cannot return to the same ray. The test is independent of
which occupied vector is offered, including after free evolution. -/
theorem free_misses (u : Fin 2 → ℂ) (hu : u 0 ≠ 0 ∧ u 1 ≠ 0) :
    let ω : Fin 2 → ℝ := ![1/2, -1/2]
    ¬ ∃ c : ℂ, ∀ i, u i * Complex.exp (-((ω i * recordTick.electronUnits : ℝ) : ℂ) *
      Complex.I) = c * u i := by
  intro ω
  have hv : u ≠ 0 := fun h => hu.1 (congrFun h 0)
  have hb : ∀ i, u i ≠ 0 → -Real.pi ≤ ω i * recordTick.electronUnits ∧
      ω i * recordTick.electronUnits < Real.pi := by
    intro i _
    fin_cases i <;> norm_num [ω, recordTick, Delta_eq] <;> constructor <;>
      linarith [Real.pi_gt_three]
  rw [RayPersistence.one_tick_iff_of_band ω u hv _ recordTick.positive.ne' hb,
    RayPersistence.persists_iff_single_energy ω u hv]
  rintro ⟨e,h⟩
  have h' := (h 0 hu.1).trans (h 1 hu.2).symm
  norm_num [ω] at h'

end ParticleSubstrate.SectorPillarsCPG
