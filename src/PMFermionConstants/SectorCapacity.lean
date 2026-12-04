import PersistenceMechanics.CapacityPartitioning
import PersistenceMechanics.Hierarchy
import PersistenceMechanics.LedgerSigns
import PMKAutomaton.LineCount
import PMKAutomaton.SectorPillarsCPG
import PMSubstrate.PersistencePremises
import PMElementaryParticles.TierLedger
import PMConstants.ElectroweakE8

/-!
# Sector Capacity from Nested Rule 1

One interval here is one Delta-tick refresh. Workload w and interface overhead
h are nonnegative quantities in the SAME phase-event currency as the line
intake, pi*Delta (LineCount). RefreshAllocation is the Rule 1 divisible-service
model with one sector task and an arbitrary finite family of equal-capacity
subsystems. Its physical line/subsystem and common-currency interpretation,
fixed workload, deadline and independent additive service are named inputs.

Overload rules out one loop and any admitted allocation requires at least
ceil((w+TOTAL overhead)/(pi*Delta)) workers. Under overflow it needs at least
two. This is the fixed-workload, fixed-deadline architectural consequence,
not a choice of calibration or proof that the lower bound schedules a walk.
Adding workers must add capacity: repartitioning an insufficient unchanged
budget cannot help. Repeated bounded-backlog balance is necessary, not an
instantaneous schedule. Neither saturation nor an allocation is selected.

TierLadder remains the named held-cone/price premise. Labelled disjoint copies
have multiplicity times the cone count. Multiplicity, cone shape, physical
occupation and the phase/held-event bridge stay inputs; none is set to a
particle-specific number. A provision is priced by that premise, not inferred
from an aliasing ceiling or utilization. No other pillar is priced here.

Recursive Universality additionally needs a UNIFORM positive per-paid-level
floor c_min and a branch budget B in the same currency. The floor bound is
floor(B/c_min) paid levels. It is the exact maximum of the FLOOR-ONLY budget
model; actual costs/scheduling can permit fewer. If tier zero also costs one
paid level, its label is depth-1; no level is funded when the bound is zero.

The link-budget corollary names B=y*vev(alpha,scale)/sqrt(2) in this SAME
resource currency. It does not derive a resource budget from an energy scale,
fix coupling, scale or the tier floor, or choose an actual maximum tier.
MassInterface derives unit coupling from its named zero-reserve interface model. Its formula
retains Delta and all canonical VEV factors symbolically. No comparison or
per-particle correction is made in this module.
-/
noncomputable section
namespace PMFermionConstants.SectorCapacity
open PMElementaryParticles
open Finset PersistenceMechanics PMSubstrate PMSubstrate.E8Values
open PMSubstrate.PersistencePremises.CausalCones
open PMElementaryParticles.ProtocolDynamics

/-- Reuse the canonical principal-phase intake; no second capacity value. -/
abbrev lineCapacity : ℝ := PMKAutomaton.SectorPillarsCPG.lineIntake

theorem line_capacity_eq : lineCapacity=Real.pi*(Delta:ℝ) := rfl

theorem line_capacity_pos : 0<lineCapacity := by
 rw [line_capacity_eq]
 exact mul_pos Real.pi_pos (by norm_num)

/-- The existing attained line bound, not a compulsory utilization or event rate. -/
theorem line_maximum : IsGreatest {p : ℝ | ∃ z : ℂ, z*star z=1 ∧
 p=(Delta:ℝ)*PMAction.AlignedRestPhase.eigenphase z/OccupancyCost.cost {events := 1}}
 lineCapacity := by
 simpa [Delta_eq] using PMKAutomaton.LineCount.line_maximum_in_events

/-- [Execution contract] All service must fit in one refresh. Overhead is PER
worker; its sum is the total h in the count bound. This is aggregate divisible
service, not a theorem selecting physical independent lines or a tick schedule. -/
structure RefreshAllocation {J : Type*} [Fintype J]
 (w : ℝ) (overhead : J → ℝ) (service : Unit → J → ℝ) : Prop where
 workload_nonneg : 0≤w
 overhead_nonneg : ∀ j,0≤overhead j
 rule1 : CapacityPartitioning.Feasible (fun _ : Unit => w) (fun _ : J => lineCapacity) overhead service

/-- Exactly the abstract one-worker budget. No extra tick-level feasibility follows. -/
theorem single_loop_iff (w h : ℝ) :
 (∃ service : Unit → Unit → ℝ, RefreshAllocation w (fun _ => h) service) ↔
 0≤w ∧ 0≤h ∧ w+h≤lineCapacity := by
 constructor
 · rintro ⟨s,hf⟩
   have hb := CapacityPartitioning.global_budget hf.rule1
   exact ⟨hf.workload_nonneg,hf.overhead_nonneg (),by simpa using hb⟩
 · rintro ⟨hw,hh,hfit⟩
   refine ⟨fun _ _ => w,hw,fun _ => hh,?_,?_,?_⟩
   · intro _ _; exact hw
   · intro _; simp
   · intro _; simpa using hfit

theorem single_loop_overflow {w h : ℝ} (ho : lineCapacity<w+h) :
 ¬∃ service : Unit → Unit → ℝ, RefreshAllocation w (fun _ => h) service := by
 rw [single_loop_iff]
 exact fun hf => (not_le_of_gt ho) hf.2.2

theorem refresh_global_budget {J : Type*} [Fintype J] {w : ℝ}
 {overhead : J → ℝ} {service : Unit → J → ℝ}
 (hf : RefreshAllocation w overhead service) :
 w+∑ j,overhead j≤(Fintype.card J:ℝ)*lineCapacity := by
 simpa using CapacityPartitioning.global_budget hf.rule1

/-- Necessary worker count from Rule 1; h is total interface overhead, not
an overhead charged only once when each worker has its own interface. -/
theorem parallel_count {J : Type*} [Fintype J] {w h : ℝ}
 {overhead : J → ℝ} {service : Unit → J → ℝ}
 (hf : RefreshAllocation w overhead service) (hh : ∑ j,overhead j=h) :
 ⌈(w+h)/lineCapacity⌉₊≤Fintype.card J := by
 apply Nat.ceil_le.2
 have hb := CapacityPartitioning.count_lower_bound line_capacity_pos hf.rule1
 simpa [hh] using hb

/-- Fixed demand and deadline under overflow force parallel capacity if an
allocation exists. This does not force a unit calibration or construct workers. -/
theorem overflow_forces_parallel {J : Type*} [Fintype J] {w h : ℝ}
 {overhead : J → ℝ} {service : Unit → J → ℝ}
 (hf : RefreshAllocation w overhead service) (hh : ∑ j,overhead j=h)
 (ho : lineCapacity<w+h) : 2≤Fintype.card J := by
 have hb := refresh_global_budget hf
 rw [hh] at hb
 have hc := line_capacity_pos
 have hn : (1:ℝ)<Fintype.card J := by nlinarith
 have hn' : 1<Fintype.card J := by exact_mod_cast hn
 omega

/-- The Rule 1 allocation also gives LineCount's additive real phase budget,
IF service-plus-overhead is the admitted independent-line phase reading. -/
theorem additive_line_reading {n : ℕ} {w : ℝ} {overhead : Fin n → ℝ}
 {service : Unit → Fin n → ℝ} (hf : RefreshAllocation w overhead service) :
 w+∑ j,overhead j = ∑ j,(service () j+overhead j) ∧
 ⌈(w+∑ j,overhead j)/lineCapacity⌉₊≤n := by
 have hs : ∑ j,service () j=w := hf.rule1.serves ()
 have ha : w+∑ j,overhead j=∑ j,(service () j+overhead j) := by
   rw [sum_add_distrib,hs]
 refine ⟨ha,PMKAutomaton.LineCount.additive_line_count n _ _ ?_ ha⟩
 intro j
 simpa using hf.rule1.fits j

/-- Per-refresh balance for the actual Delta-phase index. Bounded affine
backlog and a repeating cycle are hypotheses, not deadline sufficiency. -/
theorem refresh_service_balance (q0 rate : ℝ) (demand service : Fin Delta → ℝ)
 (backlogBound : ℝ)
 (hb : ∀ n : ℕ, |q0+n*(rate*(∑ t,demand t)-∑ t,service t)|≤backlogBound) :
 (∑ t,service t)=rate*(∑ t,demand t) :=
 CapacityPartitioning.service_balance q0 rate _ _ backlogBound hb

/-- Pure product geometry: copies have distinct subsystem labels. Physical
independence/disjoint occupation is an additional application identification. -/
theorem labelled_cones_count (shape : Shape) (k period multiplicity : ℕ) :
 ((univ : Finset (Fin multiplicity)) ×ˢ cone shape k period).card=
 multiplicity*(cone shape k period).card := by
 rw [card_product,card_univ,Fintype.card_fin]

/-- Capacity footprint under the held-cone/price premise, with arbitrary
multiplicity. Rule 1 alone does not identify occupied cones with phase work. -/
theorem tier_partition {shape : Shape} {capacity : Tier → ℝ}
 (ladder : TierLedger.TierLadder shape capacity) (tier : Tier) (multiplicity : ℕ) :
 (multiplicity:ℝ)*capacity tier=(multiplicity*TierLedger.tierConeCount shape tier:ℕ) := by
 rw [ladder tier,OccupancyCost.cost_oneEvent,mul_one,Nat.cast_mul]

theorem first_tier_partitions {shape : Shape} {capacity : Tier → ℝ}
 (ladder : TierLedger.TierLadder shape capacity) (multiplicity : ℕ) :
 (multiplicity:ℝ)*capacity TierLedger.t0=multiplicity ∧
 (multiplicity:ℝ)*capacity TierLedger.t1=(multiplicity:ℝ)*Delta ∧
 (multiplicity:ℝ)*capacity TierLedger.t2=(multiplicity:ℝ)*(Delta:ℝ)^2 := by
 rw [(TierLedger.leading_tiers ladder).1,(TierLedger.leading_tiers ladder).2.1,
   (TierLedger.leading_tiers ladder).2.2,mul_one]
 exact ⟨rfl,rfl,rfl⟩

/-- The phase/held-cone equality remains a named application bridge;
this equivalence states its required value, without selecting a phase. -/
theorem tier_workload_bridge {shape : Shape} {capacity : Tier → ℝ}
 (ladder : TierLedger.TierLadder shape capacity) (tier : Tier) (multiplicity : ℕ)
 (phasePerTick : ℝ) :
 OccupancyCost.massEvents phasePerTick=(multiplicity:ℝ)*capacity tier ↔
 (Delta:ℝ)*phasePerTick=(multiplicity*TierLedger.tierConeCount shape tier:ℕ) := by
 rw [OccupancyCost.massEvents_eq,tier_partition ladder tier multiplicity]

/-- Combine geometry with Rule 1 ONLY under the named workload admission hw.
Holding a cone does not itself supply its required service work per refresh. -/
theorem partition_worker_count {J : Type*} [Fintype J]
 {shape : Shape} {capacity : Tier → ℝ} (ladder : TierLedger.TierLadder shape capacity)
 (tier : Tier) (multiplicity : ℕ) {w h : ℝ}
 {overhead : J → ℝ} {service : Unit → J → ℝ}
 (hf : RefreshAllocation w overhead service) (hh : ∑ j,overhead j=h)
 (hw : w=(multiplicity:ℝ)*capacity tier) :
 ⌈(((multiplicity*TierLedger.tierConeCount shape tier:ℕ):ℝ)+h)/lineCapacity⌉₊≤Fintype.card J := by
 have hp := parallel_count hf hh
 rw [hw,tier_partition ladder tier multiplicity] at hp
 exact hp

/-- A floor-only depth bound; not a selected occupied hierarchy. -/
def maxPaidDepth (budget floor : ℝ) : ℕ := ⌊budget/floor⌋₊

theorem depth_le {cost : ℕ → ℝ} {floor budget : ℝ} {depth : ℕ}
 (hf : 0<floor) (hc : ∀ i<depth,floor≤cost i)
 (hb : ∑ i ∈ range depth,cost i≤budget) : depth≤maxPaidDepth budget floor :=
 Nat.le_floor (Hierarchy.depth_bound cost floor budget depth hf hc hb)

/-- Exact maximum permitted by ONLY the uniform-floor budget constraint.
It need not be attained by actual cost functions or sector executions. -/
theorem max_depth_characterization {budget floor : ℝ} (hb : 0≤budget) (hf : 0<floor)
 (depth : ℕ) : (depth:ℝ)*floor≤budget ↔ depth≤maxPaidDepth budget floor := by
 rw [maxPaidDepth,Nat.le_floor_iff (div_nonneg hb hf.le),le_div_iff₀ hf]

theorem floor_only_maximum {budget floor : ℝ} (hb : 0≤budget) (hf : 0<floor) :
 IsGreatest {n : ℕ | (n:ℝ)*floor≤budget} (maxPaidDepth budget floor) := by
 refine ⟨(max_depth_characterization hb hf _).2 le_rfl,?_⟩
 intro n hn
 exact (max_depth_characterization hb hf n).1 hn

/-- [Index convention] If tier zero is the first PAID level, label k costs
k+1 floor units. The admissible labels are exactly k<maxPaidDepth; they are
empty at zero depth, otherwise the largest is maxPaidDepth-1. -/
theorem funded_tier_iff {budget floor : ℝ} (hb : 0≤budget) (hf : 0<floor) (tier : ℕ) :
 ((tier+1:ℕ):ℝ)*floor≤budget ↔ tier<maxPaidDepth budget floor := by
 rw [max_depth_characterization hb hf]
 omega

/-- If any paid tier is funded, the largest zero-based label in the
floor-only model is floor(B/c_min)-1. The indexing convention is explicit. -/
theorem maximum_funded_tier {budget floor : ℝ} (hb : 0≤budget) (hf : 0<floor)
 (hpaid : 0<maxPaidDepth budget floor) :
 IsGreatest {k : ℕ | ((k+1:ℕ):ℝ)*floor≤budget} (maxPaidDepth budget floor-1) := by
 refine ⟨(funded_tier_iff hb hf _).2 (by omega),?_⟩
 intro k hk
 have h := (funded_tier_iff hb hf k).1 hk
 omega

theorem no_funded_tier {budget floor : ℝ} (hb : 0≤budget) (hf : 0<floor)
 (hz : maxPaidDepth budget floor=0) :
 ¬∃ k : ℕ, ((k+1:ℕ):ℝ)*floor≤budget := by
 rintro ⟨k,hk⟩
 have h := (funded_tier_iff hb hf k).1 hk
 rw [hz] at h
 omega

/-- Named dimensional input: the scalar-link scale is y*v/sqrt(2), and this
quantity is identified with B in the resource/event currency. No conversion
or available branch budget follows from the VEV formula alone. -/
def LinkBudgetIdentification (budget alpha scale coupling : ℝ) : Prop :=
 budget=coupling*PMConstants.ElectroweakE8.vev alpha scale/Real.sqrt 2

theorem link_budget_depth {cost : ℕ → ℝ} {floor budget alpha scale coupling : ℝ}
 {depth : ℕ} (hlink : LinkBudgetIdentification budget alpha scale coupling)
 (hf : 0<floor) (hc : ∀ i<depth,floor≤cost i)
 (hb : ∑ i ∈ range depth,cost i≤budget) :
 depth≤maxPaidDepth (coupling*PMConstants.ElectroweakE8.vev alpha scale/Real.sqrt 2) floor := by
 have hd := depth_le hf hc hb
 simpa only [LinkBudgetIdentification] using hlink ▸ hd

/-- The same bound retains Delta symbolically in the EXISTING VEV factors.
All scale, coupling and per-tier floor inputs remain unselected. -/
theorem link_budget_depth_in_Delta {cost : ℕ → ℝ} {floor budget alpha scale coupling : ℝ}
 {depth : ℕ} (hlink : LinkBudgetIdentification budget alpha scale coupling)
 (hf : 0<floor) (hc : ∀ i<depth,floor≤cost i)
 (hb : ∑ i ∈ range depth,cost i≤budget) :
 depth≤⌊(coupling *
   ((((chi:ℝ)*(Delta:ℝ)^2-((nu:ℝ)+(D:ℝ)*Delta))/alpha)*
     (1+alpha/PMConstants.ElectroweakE8.effectiveDimension)*
     (1-PMConstants.ElectroweakE8.bareYukawa/((sigma:ℝ)-chi))*scale))/Real.sqrt 2/floor⌋₊ := by
 simpa only [maxPaidDepth,PMConstants.ElectroweakE8.vev,PMConstants.ElectroweakE8.vevRatio,mul_assoc]
   using link_budget_depth hlink hf hc hb

/-- Positive provision relative to a named baseline; no saving is inferred
from unused capacity. The paid amount is an explicit pricing input. -/
def provisionEntry (amount : ℝ) (ha : 0≤amount) : LedgerSigns.Entry :=
 ⟨amount,0,ha,le_rfl⟩

theorem provision_net (amount : ℝ) (ha : 0≤amount) :
 (provisionEntry amount ha).net=LedgerSigns.Role.signed .provision amount := by
 simp [provisionEntry,LedgerSigns.Entry.net,LedgerSigns.Role.signed]

def capacityLedger (baselineName : String) (baseline amount : ℝ)
 (hb : 0≤baseline) (ha : 0≤amount) : LedgerSigns.Ledger Unit where
 baselineName := baselineName
 baseline := baseline
 baseline_nonneg := hb
 entry := fun _ => provisionEntry amount ha

theorem capacity_ledger_value (baselineName : String) (baseline amount : ℝ)
 (hb : 0≤baseline) (ha : 0≤amount) :
 (capacityLedger baselineName baseline amount hb ha).value=baseline+amount := by
 simp [capacityLedger,LedgerSigns.Ledger.value,provisionEntry]

/-- TierLadder's named unit pricing gives a nonnegative provision with
symbolic multiplicity. It does not set utilization equal to the aliasing bound. -/
theorem tier_provision {shape : Shape} {capacity : Tier → ℝ}
 (ladder : TierLedger.TierLadder shape capacity) (tier : Tier) (multiplicity : ℕ) :
 ∃ ha : 0≤(multiplicity:ℝ)*capacity tier,
 (provisionEntry ((multiplicity:ℝ)*capacity tier) ha).net=
   (multiplicity*TierLedger.tierConeCount shape tier:ℕ) := by
 have hp := tier_partition ladder tier multiplicity
 have hn : 0≤(multiplicity:ℝ)*capacity tier := by rw [hp]; positivity
 refine ⟨hn,?_⟩
 simpa only [provisionEntry,LedgerSigns.Entry.net,sub_zero] using hp

end PMFermionConstants.SectorCapacity
