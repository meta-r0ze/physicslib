import PersistenceMechanics.UnitaryPillars
import PMAction.ReferenceDetuning
import PMAction.SplitUpdate
import PMSubstrate.NetCost
import PersistenceMechanics.PillarNecessity
import PMKAutomaton.LineCount
import PMAction.LightSpectrum
import PMKAutomaton.FixedWalk
import PMAction.DomainWallSpectrum
import PMAction.CommonResponse
import PMAction.GenerationParity
import PMSubstrate.PersistenceEvents
import PMSubstrate.CapacityBarbier

/-!
# Sector pillars, round 1: Capacity, Protocol, Governor

Capacity is intake >= demand in PillarNecessity. In the phase currency the
single-line intake is pi*Delta per refresh and demand is the principal rest
phase of the mode, using the canonical OccupancyCost.massEvents conversion.
The bound covers the exact wall branch and the LightSpectrum effective
energies alike when read as principal tick phases. Unwrapped energies and
independent-line additivity require their existing branch/admission inputs.
CapacityBarbier attains the same numerical bound as a boundary measure; this
is not an identification of a geometric boundary with an occupied phase line.
A reserve trajectory is sustained only under the explicitly stated balance law.

The two components of Protocol can be assigned to the two walls, but
protocol_coheres requires REAL replica values with a convex averaging gain
0 < k <= 1/2 and bounded additive disturbances. DomainWallSpectrum.hop is a
complex Hamiltonian block, with a negative entry, not such a gain. No theorem
in the supplied walk gives the required replica recurrences. The real wall-record result below states exactly the averaging equations still needed.
Round 2 adds the generic unitary alternative and the protected single-wall
reference counterexample; a scalar nonzero-coupling theorem cannot apply to
every polarization of the matrix-valued hop. It does
not infer those equations from unitary wall mixing or a light eigenvector.

GenerationParity.crossing_entry and CyclicSeesaw.cyc_support restrict forward
crossings to h -> h+1 (the adjoint hop has reverse support). FixedWalk proves
the Wilson doubler gap. These are derived spectral/support restrictions, but
the generic Governor is bounded feedback. Support alone admits arbitrarily
amplifying nonunitary cyclic matrices, as the factor-two orbit shows, even with
the independently fixed Wilson rates. Unitarity instead bounds total amplitude
norm. unitary_feedback_governor derives generic Governor if feedback is
identified with that norm. Another feedback reading needs its own recurrence.

The substrate probabilities are 1/167 and 2/43. With N admitted trials their
expected counts are N/167 and 2N/43; independence is not needed for this sum.
A full traversal has exactly two boundary slots. There is no derived sector
trial cadence, detector/instrument or amplitude-to-event law here. Principal
phase budgets are radians, not numbers of transitions. Hence no sector C/P/G
transition count is selected. Toll is round 2; Map and Margin are round 3.
-/
noncomputable section
namespace PMKAutomaton.SectorPillarsCPG
open Matrix PMAction PMSubstrate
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
 simpa [Capacity, OccupancyCost.massEvents_eq, PMSubstrate.E8Values.Delta_eq]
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
      (∀ θ, h θ + h (θ+Real.pi) ≤ (baseline.period:ℝ)) →
      (∫ θ in (0)..(2*Real.pi), h θ) ≤ lineIntake) := by
 refine ⟨by rfl, (PMSubstrate.Capacity.capacity_is_max baseline).1⟩

/-- Conditional two-wall RECORD coherence, with every generic premise exposed.
The Hamiltonian amplitude hop is not identified with the real gain k. -/
theorem wall_records_cohere {left right u v : ℕ → ℝ} {k W : ℝ}
    (hk : 0 < k) (hkhalf : k ≤ 1/2)
    (hu : ∀ t, |u t| ≤ W) (hv : ∀ t, |v t| ≤ W)
    (hl : ∀ t, left (t+1) = left t + k*(right t-left t)+u t)
    (hr : ∀ t, right (t+1) = right t + k*(left t-right t)+v t) :
    ∀ t, |left t-right t| ≤ max |left 0-right 0| (2*W/(2*k)) :=
 Pillars.protocol_coheres hk hkhalf hu hv hl hr

/-- The concrete Hamiltonian hop even has a negative real entry. It is
not a scalar nonnegative exchange probability in the replica recurrence. -/
theorem hop_negative_entry :
    DomainWallSpectrum.hop ConcreteFermion.beta ConcreteFermion.gamma 2 0 = -1 := by
 simp only [DomainWallSpectrum.hop, DomainWallSpectrum.plus, Matrix.neg_apply,
   Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.add_apply,
   Matrix.one_apply]
 norm_num [ConcreteFermion.beta, ConcreteFermion.gamma]

/-- Without the real wall-record exchange, different persistent drives decohere. -/
theorem wall_records_separate {left right : ℕ → ℝ} {u v : ℝ} (h : v < u)
    (hl : ∀ t, left (t+1) = left t+u) (hr : ∀ t, right (t+1) = right t+v) :
    ∀ B, ∃ t, B < left t-right t := Pillars.decoherence h hl hr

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

/-- An admitted unitary execution conserves its amplitude-norm readout.
This is a bounded observable, independent of the crossing support and gap;
identifying it with physical feedback remains a reading. -/
theorem unitary_norm_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ℕ → Matrix ι ι ℂ) (psi : ℕ → ι → ℂ)
    (hu : ∀ t, U t ∈ unitary (Matrix ι ι ℂ))
    (hs : ∀ t, psi (t+1) = U t *ᵥ psi t) :
    ∀ t, CommonResponse.nsq (psi t) = CommonResponse.nsq (psi 0) :=
 UnitaryPillars.norm_conserved U psi hu hs

/-- Generic Governor follows if the model's feedback is identified with the
norm of an admitted unitary execution. In the uncapped case its positive
feedback must have gain exactly one; the physical feedback reading is hf. -/
theorem unitary_feedback_governor {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Type*} (m : PillarNecessity.Model E P)
    (U : ℕ → Matrix ι ι ℂ) (psi : ℕ → ι → ℂ)
    (hu : ∀ t, U t ∈ unitary (Matrix ι ι ℂ))
    (hs : ∀ t, psi (t+1) = U t *ᵥ psi t)
    (hf : ∀ t, (m.trace t).feedback = CommonResponse.nsq (psi t)) :
    PillarNecessity.Governor m :=
 UnitaryPillars.feedback_governor m U psi hu hs hf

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

/-- A feedback cap would close the generic Governor; no such execution
observable or cap law is inferred from a spectral gap or a support mask. -/
theorem feedback_if_capped {x : ℕ → ℝ} {gain bound : ℝ} (h0 : x 0 ≤ bound)
    (hstep : ∀ t, x (t+1) = min (gain*x t) bound) : ∀ t, x t ≤ bound :=
 Pillars.governor_bounds h0 hstep

/-- Substrate event probabilities only. These do not set a sector trial rate. -/
theorem substrate_probabilities :
    PersistenceEvents.uniformEventProbability ({0} : Finset (Fin 167)) = 1/167 ∧
    PersistenceEvents.uniformEventProbability
      (Finset.univ.filter fun i : Fin 43 => (i:ℕ)<2) = 2/43 :=
 ⟨PersistenceEvents.corrections_as_probabilities.1,
  PersistenceEvents.corrections_as_probabilities.2.1⟩

/-- Sum of marginal event probabilities for supplied trial counts. No
independence assumption, primitive cadence or sector event identification. -/
theorem substrate_expected_counts (nP nG : ℕ) :
    (∑ _ : Fin nP, PersistenceEvents.uniformEventProbability
      ({0} : Finset (Fin 167))) = (nP:ℝ)/167 ∧
    (∑ _ : Fin nG, PersistenceEvents.uniformEventProbability
      (Finset.univ.filter fun i : Fin 43 => (i:ℕ)<2)) = (nG:ℝ)*2/43 := by
 simp only [substrate_probabilities.1, substrate_probabilities.2,
   Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
 constructor <;> ring

/-- A full clock traversal visits exactly chi=2 boundary slots. Inferring two
sector Governor events would require that each visit triggers that event. -/
theorem substrate_boundary_count :
    (Finset.univ.filter fun i : Fin 43 => (i:ℕ)<2).card = 2 := by decide +kernel


/-! ## Round 2: scalar coherence and the matrix-hop obstruction -/

/-- Nonzero flip follows from a nonzero Economy carrier product, not from
Economy alone (the product-zero case is retained). -/
theorem economy_flip_nonzero (d : ℝ) (product : ℂ) (hp : product ≠ 0)
    (he : (d:ℂ)^3 = -product) : d ≠ 0 := by
 intro hd
 have hz : product=0 := by simpa [hd] using (congrArg Neg.neg he).symm
 exact hp hz

/-- On an admitted scalar two-wall block the generic unitary Protocol closes.
The full spin-dependent wall Hamiltonian is not such a scalar block. -/
theorem scalar_wall_protocol (d E : ℝ) (J : ℂ) (v : Fin 2 → ℂ)
    (hJ : J ≠ 0) (hv : v ≠ 0)
    (he : UnitaryPillars.generator d 0 J *ᵥ v = (E:ℂ) • v) :
    (v 0 ≠ 0 ∧ v 1 ≠ 0) ∧ UnitaryPillars.LockedRatio (UnitaryPillars.eigenmode E v) :=
 UnitaryPillars.coupled_eigenmode_coherent d 0 E J v hJ hv he

/-- The actual unequal-detuning Hamiltonian has a stationary, single-wall
reference mode for EVERY other-wall detuning, including nonzero detuning.
The inter-wall hop is nonzero but kills this spin polarization. -/
theorem single_wall_reference_counterexample (d : ℝ) :
    ∃ v : ConcreteFermion.Sites → ℂ, v ≠ 0 ∧
      ReferenceDetuning.Hw d 0 *ᵥ v = 0 ∧
      (∀ i, v (Sum.inl i)=0) ∧ v (Sum.inr 2)=1 := by
 refine ⟨Sum.elim (fun _ => 0) ![0,0,1,0], ?_, ?_, ?_, ?_⟩
 · intro h
   have := congrFun h (Sum.inr 2)
   norm_num at this
 · exact (ReferenceDetuning.stationary_iff d 0 1 0 (Or.inl one_ne_zero)).mpr rfl
 · intro i; rfl
 · rfl

/-- Nonzero-energy eigenmodes of the actual unequal-wall rest Hamiltonian
occupy both walls. Zero modes are excluded: the reference counterexample
above shows that exclusion is essential. -/
theorem nonzero_energy_both_walls (d : ℝ) (E : ℂ) (v : ConcreteFermion.Sites → ℂ)
    (hE : E ≠ 0) (hv : v ≠ 0) (he : ReferenceDetuning.Hw d 0 *ᵥ v = E • v) :
    (fun i => v (Sum.inl i)) ≠ 0 ∧ (fun i => v (Sum.inr i)) ≠ 0 := by
 have hL0 := congrFun he (Sum.inl 0)
 have hL1 := congrFun he (Sum.inl 1)
 have hR0 := congrFun he (Sum.inr 0)
 have hR1 := congrFun he (Sum.inr 1)
 have hR2 := congrFun he (Sum.inr 2)
 have hR3 := congrFun he (Sum.inr 3)
 simp [ReferenceDetuning.Hw, ConcreteFermion.beta, ConcreteFermion.gamma,
   DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
   DomainWallSpectrum.minus, Matrix.fromBlocks, Matrix.mulVec, Matrix.vecMul,
   dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.smul_apply,
   Matrix.add_apply, Matrix.one_apply] at hL0 hL1 hR0 hR1 hR2 hR3
 have hz2 : v (Sum.inr 2)=0 := hR2.resolve_left hE
 have hz3 : v (Sum.inr 3)=0 := hR3.resolve_left hE
 constructor
 · intro hl
   have hlv (i) : v (Sum.inl i)=0 := congrFun hl i
   have hr0 : v (Sum.inr 0)=0 := (mul_eq_zero.mp (by simpa [hlv] using hR0.symm)).resolve_left hE
   have hr1 : v (Sum.inr 1)=0 := (mul_eq_zero.mp (by simpa [hlv] using hR1.symm)).resolve_left hE
   apply hv
   ext i
   rcases i with i | i
   · exact hlv i
   · fin_cases i <;> simp [hr0,hr1,hz2,hz3]
 · intro hr
   have hrv (i) : v (Sum.inr i)=0 := congrFun hr i
   have hl2 : v (Sum.inl 2)=0 := by simpa [hrv] using hR0
   have hl3 : v (Sum.inl 3)=0 := by simpa [hrv] using hR1
   have hl0 : v (Sum.inl 0)=0 := (mul_eq_zero.mp (by simpa [hl2] using hL0.symm)).resolve_left hE
   have hl1 : v (Sum.inl 1)=0 := (mul_eq_zero.mp (by simpa [hl3] using hL1.symm)).resolve_left hE
   apply hv
   ext i
   rcases i with i | i
   · fin_cases i <;> simp [hl0,hl1,hl2,hl3]
   · exact hrv i

/-- Nonzero-energy light eigenmodes have a well-defined locked relative
phase across occupied walls under their common eigenmode phase. -/
theorem nonzero_mode_locked (d E : ℝ) (v : ConcreteFermion.Sites → ℂ)
    (hE : E ≠ 0) (hv : v ≠ 0) (he : ReferenceDetuning.Hw d 0 *ᵥ v = (E:ℂ) • v) :
    ∃ i j : Fin 4, v (Sum.inl i) ≠ 0 ∧ v (Sum.inr j) ≠ 0 ∧
      UnitaryPillars.LockedRatio (UnitaryPillars.eigenmode E ![v (Sum.inl i),v (Sum.inr j)]) := by
 have hb := nonzero_energy_both_walls d E v (by exact_mod_cast hE) hv he
 have hl : ∃ i, v (Sum.inl i) ≠ 0 := by
  by_contra! h
  exact hb.1 (funext h)
 have hr : ∃ j, v (Sum.inr j) ≠ 0 := by
  by_contra! h
  exact hb.2 (funext h)
 obtain ⟨i,hi⟩ := hl
 obtain ⟨j,hj⟩ := hr
 exact ⟨i,j,hi,hj,UnitaryPillars.eigenmode_locked _ _⟩

/-- Removing the actual hop leaves a beta rotation on the other wall and
identity on the zero-detuning reference wall. At pi/|d| the relative sign
changes for every occupied cross-wall pair. Pure reference modes are exempt. -/
theorem remove_hop_breaks_relative (d : ℝ) (hd : d ≠ 0)
    (left right : Fin 4 → ℂ) (i j : Fin 4) (hi : left i ≠ 0) (hj : right j ≠ 0) :
    ∃ t : ℝ,
      ((Matrix.fromBlocks (LocalUnitary.rotation ConcreteFermion.beta (-d*t)) 0 0
        (1 : ConcreteFermion.Spin)) *ᵥ Sum.elim left right) (Sum.inl i) * right j ≠
      ((Matrix.fromBlocks (LocalUnitary.rotation ConcreteFermion.beta (-d*t)) 0 0
        (1 : ConcreteFermion.Spin)) *ᵥ Sum.elim left right) (Sum.inr j) * left i := by
 refine ⟨Real.pi/d, ?_⟩
 have hp : -d*(Real.pi/d) = -Real.pi := by field_simp
 have hf : (Matrix.fromBlocks (LocalUnitary.rotation ConcreteFermion.beta
       (-d*(Real.pi/d))) 0 0 (1 : ConcreteFermion.Spin)) *ᵥ Sum.elim left right =
       Sum.elim (-left) right := by
  simp [hp, LocalUnitary.rotation, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
 rw [hf]
 simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
 intro h
 apply mul_ne_zero hi hj
 linear_combination -(1/2:ℂ)*h

/-- A nonzero matrix hop need not couple each spin-polarized state. -/
theorem hop_has_kernel :
    DomainWallSpectrum.hop ConcreteFermion.beta ConcreteFermion.gamma ≠ 0 ∧
    DomainWallSpectrum.hop ConcreteFermion.beta ConcreteFermion.gamma *ᵥ
      (![0,0,1,0] : Fin 4 → ℂ) = 0 := by
 constructor
 · intro h
   have he := congrFun (congrFun h 2) 0
   rw [hop_negative_entry] at he
   norm_num at he
 · ext i
   fin_cases i <;>
     norm_num [DomainWallSpectrum.hop, DomainWallSpectrum.plus, ConcreteFermion.beta,
       ConcreteFermion.gamma, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_four,
       Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]

/-- Removing the hop decoheres a mixed scalar block with unequal drives.
It does not decohere a pure protected reference state. -/
theorem scalar_remove_hop_decoheres (d : ℝ) (hd : d ≠ 0) (v : Fin 2 → ℂ)
    (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) :
    ¬ UnitaryPillars.LockedRatio (UnitaryPillars.uncoupled d 0 v) :=
 UnitaryPillars.uncoupled_not_locked d 0 hd v h0 h1

/-- An actual split-update execution has exactly conserved amplitude norm.
No feedback cap, scalar gain choice or measurement cadence is needed. -/
theorem split_update_norm {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin 3 → Equiv.Perm X) (Q : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ)
    (tau : ℝ) (hq : Q ∈ unitary (Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ))
    (psi : ℕ → X × ConcreteFermion.Sites → ℂ)
    (hs : ∀ t, psi (t+1)=SplitUpdate.update e Q tau *ᵥ psi t) :
    ∀ t, CommonResponse.nsq (psi t)=CommonResponse.nsq (psi 0) :=
 UnitaryPillars.norm_conserved (fun _ => SplitUpdate.update e Q tau) psi
   (fun _ => SplitUpdate.update_unitary e Q tau hq) hs

/-- The split walk supplies unitarity in the generic Governor bridge. The
physical feedback-as-norm identification remains hf. -/
theorem split_update_governor {E X : Type*} [NormedAddCommGroup E]
    [Fintype X] [DecidableEq X] {P : Type*} (m : PillarNecessity.Model E P)
    (e : Fin 3 → Equiv.Perm X) (Q : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ)
    (tau : ℝ) (hq : Q ∈ unitary (Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ))
    (psi : ℕ → X × ConcreteFermion.Sites → ℂ)
    (hs : ∀ t, psi (t+1)=SplitUpdate.update e Q tau *ᵥ psi t)
    (hf : ∀ t, (m.trace t).feedback=CommonResponse.nsq (psi t)) :
    PillarNecessity.Governor m :=
 UnitaryPillars.feedback_governor m (fun _ => SplitUpdate.update e Q tau) psi
   (fun _ => SplitUpdate.update_unitary e Q tau hq) hs hf

/-- Allowed forward positions; the adjoint reverse block is separate. -/
def allowedCrossings : Finset (Fin 3 × Fin 3) :=
 Finset.univ.filter fun ij => ij.1=ij.2+1

theorem allowed_crossing_count : allowedCrossings.card=3 := by decide +kernel

/-- Governor as removal of forbidden forward events, in NetCost's supplied
uniform event model. This is a restriction reading, not a derived trial rate. -/
theorem crossing_removal_cost (baselineEvents : Finset (Fin 3 × Fin 3)) :
    NetCost.prob (baselineEvents ∩ allowedCrossings) = NetCost.prob baselineEvents -
      NetCost.prob (baselineEvents \ allowedCrossings) := by
 have h := NetCost.removal_subtracts (baselineEvents \ allowedCrossings)
   baselineEvents Finset.sdiff_subset
 have he : baselineEvents \ (baselineEvents \ allowedCrossings) =
     baselineEvents ∩ allowedCrossings := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto
 rw [he] at h
 exact h

end PMKAutomaton.SectorPillarsCPG
