import PersistenceMechanics.OperationalBilling
import PersistenceMechanics.TickRegistration
import ParticleAction.NodeDensity
import ParticleAction.NodeCarrier
import ParticleAction.NodeLaws
import ParticleAction.NodeInterface
import ParticleAction.NodeBoundary
import ParticleAction.NodeRecord
import ParticleAction.MaximinRefresh
import ParticleSubstrate.SectorToll
import E8Substrate.ClockScale

/-!
# The node's operational action: registered inventory and the remaining coupling

One refresh has `Delta` substrate ticks. With the admitted primitive-to-substrate clock this
is f = 1/Delta refreshes per tick. A service census is not a primitive execution: registered
operations are time-tagged distinct (type, landing) pairs supplied by the execution word at
each tick. Repeated attempts merge within that tick; returns to its refresh register nothing.

Registration excludes the already-paid refresh. `nodeCycle` therefore includes a supplied
baseline inventory as well as time-tagged extra events; neither its physical content nor price
is inferred from an empty extra-event census. The service-only instance below proves an exact reference/service ownership partition of the
32 already active opportunities. It does not prove that the opportunities execute primitives
or that record, interface and whole work is absent. Reference work already assigned one of
those services is not an additional service surcharge.

`action_eq_work` is the node specialization of the generic owned-operation bridge.
The missing substantive premise is a bounded, unwrapped debt recurrence driven by the whole's
actual phase demand and discharged by calibrated primitive prices on the common clock. Neither
service balance, Born weights nor a duration floor supplies that physical coupling. The arriving work is explicit and does not require selecting a node generator. `NodeLaws`
provides the response identity for every admitted unitary and the stationary reference budget;
identifying physical work with an occupied phase remains separate.
No ParticleFlavor or later library is imported, and no phase price is selected to close the equality.
-/

noncomputable section
namespace ParticleAction.NodeAction
open E8Substrate E8Substrate.E8Values
open PersistenceMechanics PersistenceMechanics.OperationalBilling
open ParticleSubstrate.SubstrateSchedule

/-- One refresh per `Delta` substrate ticks. Physical primitive clock admission is separate. -/
def refreshFrequency : ℝ := 1 / (Delta : ℝ)

theorem refresh_frequency : refreshFrequency * (Delta : ℝ) = 1 := by
  norm_num [refreshFrequency, Delta_eq]

/-- The already derived substrate clock makes one refresh one electron time unit. -/
theorem refresh_duration : ClockScale.periodTime ClockScale.recordTick = 1 :=
  ClockScale.recordTick_period

/-- Time-tagged events registered from supplied execution words. The tick tag prevents
merging equal typed outcomes occurring at different ticks. -/
def RegisteredOp {τ σ : Type*} [DecidableEq τ] [DecidableEq σ]
    (refresh : Fin Delta → σ) (word : Fin Delta → List (TickRegistration.Step τ σ)) :=
  (t : Fin Delta) × ↥(TickRegistration.registered (refresh t) (word t))

instance {τ σ : Type*} [DecidableEq τ] [DecidableEq σ]
    (refresh : Fin Delta → σ) (word : Fin Delta → List (TickRegistration.Step τ σ)) :
    Fintype (RegisteredOp refresh word) := by
  unfold RegisteredOp
  infer_instance

instance {τ σ : Type*} [DecidableEq τ] [DecidableEq σ]
    (refresh : Fin Delta → σ) (word : Fin Delta → List (TickRegistration.Step τ σ)) :
    DecidableEq (RegisteredOp refresh word) := by
  unfold RegisteredOp
  infer_instance

/-- K follows registration of the execution words, not the count of reserved services. -/
theorem registered_count {τ σ : Type*} [DecidableEq τ] [DecidableEq σ]
    (refresh : Fin Delta → σ) (word : Fin Delta → List (TickRegistration.Step τ σ)) :
    Fintype.card (RegisteredOp refresh word) =
      ∑ t, (TickRegistration.registered (refresh t) (word t)).card := by
  simp [RegisteredOp, Fintype.card_sigma]

theorem registered_count_le_steps {τ σ : Type*} [DecidableEq τ] [DecidableEq σ]
    (refresh : Fin Delta → σ) (word : Fin Delta → List (TickRegistration.Step τ σ)) :
    Fintype.card (RegisteredOp refresh word) ≤ ∑ t, (word t).length := by
  rw [registered_count]
  exact Finset.sum_le_sum fun t _ => TickRegistration.registered_le_steps _ _

/-- A fully returning word registers no operation even on an allocated service schedule. -/
theorem returning_count_zero {τ σ : Type*} [DecidableEq τ] [DecidableEq σ]
    (refresh : Fin Delta → σ) (word : Fin Delta → List (TickRegistration.Step τ σ))
    (hreturn : ∀ t s, s ∈ word t → s.2 = refresh t) :
    Fintype.card (RegisteredOp refresh word) = 0 := by
  rw [registered_count]
  simp [TickRegistration.return_free _ _ (hreturn _)]

/-- Complete ownership and pricing of the registered events of the supplied words.
Actual word/update/readout completeness, physical owners and calibration are still inputs. -/
def registeredCycle {τ σ A : Type*} [DecidableEq τ] [DecidableEq σ]
    (refresh : Fin Delta → σ) (word : Fin Delta → List (TickRegistration.Step τ σ))
    (owner : RegisteredOp refresh word → A) (price : RegisteredOp refresh word → ℝ)
    (hprice : ∀ op, 0 ≤ price op) : Cycle (RegisteredOp refresh word) A Delta where
  slot := fun op => op.1
  owner := owner
  price := price
  price_nonneg := hprice

/-- Baseline refresh/record operations and extra registered events are separate inventories.
Their physical non-overlap and completeness must be established by the node execution. -/
abbrev NodeOp (Base : Type*) {τ σ : Type*} [DecidableEq τ] [DecidableEq σ]
    (refresh : Fin Delta → σ) (word : Fin Delta → List (TickRegistration.Step τ σ)) :=
  Base ⊕ RegisteredOp refresh word

/-- Include the already-paid baseline omitted by TickRegistration. Sum tags do not by
 themselves prove that the baseline and extras are physically disjoint. -/
def nodeCycle {Base τ σ A : Type*} [DecidableEq τ] [DecidableEq σ]
    (base : Cycle Base A Delta) (refresh : Fin Delta → σ)
    (word : Fin Delta → List (TickRegistration.Step τ σ))
    (owner : RegisteredOp refresh word → A) (price : RegisteredOp refresh word → ℝ)
    (hprice : ∀ op, 0 ≤ price op) : Cycle (NodeOp Base refresh word) A Delta :=
  base.append (registeredCycle refresh word owner price hprice)

theorem node_count {Base τ σ : Type*} [Fintype Base] [DecidableEq τ] [DecidableEq σ]
    (refresh : Fin Delta → σ) (word : Fin Delta → List (TickRegistration.Step τ σ)) :
    Fintype.card (NodeOp Base refresh word) = Fintype.card Base +
      ∑ t, (TickRegistration.registered (refresh t) (word t)).card := by
  simp only [NodeOp, Fintype.card_sum, registered_count]

/-- Node specialization with baseline plus extras: local bounded debt derives the global
operational action. The complete physical baseline, price and phase coupling remain inputs. -/
theorem action_eq_work {Base τ σ A Actual : Type*} [Fintype Base] [Fintype Actual]
    [DecidableEq τ] [DecidableEq σ]
    (work : ℝ)
    (base : Cycle Base A Delta) (refresh : Fin Delta → σ)
    (word : Fin Delta → List (TickRegistration.Step τ σ))
    (owner : RegisteredOp refresh word → A) (price : RegisteredOp refresh word → ℝ)
    (hprice : ∀ op, 0 ≤ price op) (c C : ℝ)
    (hc : ∀ op, (nodeCycle base refresh word owner price hprice).price op = c)
    (realize : NodeOp Base refresh word ≃ Actual)
    (actualSlot : Actual → Fin Delta) (actualPrice : Actual → ℝ)
    (hclock : ∀ op, (nodeCycle base refresh word owner price hprice).slot op = actualSlot (realize op))
    (hcharge : ∀ op, (nodeCycle base refresh word owner price hprice).price op = actualPrice (realize op))
    (q : ℕ → Fin (Delta + 1) → ℝ)
    (hstep : ∀ n t, q n t.succ = q n t.castSucc + work -
      ∑ a, if actualSlot a = t then actualPrice a else 0)
    (hlink : ∀ n, q (n+1) 0 = q n (Fin.last Delta))
    (hbounded : ∀ n, 0 ≤ q n 0 ∧ q n 0 ≤ C) :
    OperationalClock.demand c (Fintype.card (NodeOp Base refresh word)) refreshFrequency =
      work :=
  (nodeCycle base refresh word owner price hprice).realized_action_eq_phase
    (by norm_num [Delta_eq]) realize actualSlot actualPrice hclock hcharge hc q hstep hlink hbounded

/-- Density-whole demand reads only rho-changing local occurrences. Original local
owners are retained on the right; the Bool account on the left is a reporting view,
not a new paid whole actor. Prices, actual occurrences and their common clock are supplied. -/
theorem density_work_by_owner {Op Account : Type*} [Fintype Op] [Fintype Account]
    [DecidableEq Account] {period : ℕ} (B : Cycle Op Account period)
    (before after : Op → Fin 3 → ℂ) :
    (PersistenceMechanics.Execution.CompositeExecution.classifiedCycle B
      DensityGrain.density before after).accountWork true =
      ∑ a : Account, ∑ op ∈ B.accountOps a,
        if DensityGrain.density (after op) = DensityGrain.density (before op)
        then 0 else B.price op := by
  have h := PersistenceMechanics.Execution.CompositeExecution.coarse_work_by_local_owner
    B DensityGrain.density before after
  apply h.trans
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro op _
  by_cases hp : DensityGrain.density (after op) = DensityGrain.density (before op)
  · simp [hp]
  · simp [hp]

open Execution.CompositeExecution DensityGrain NodeCarrier in
/-- One charge per occurrence even if several columns move. The local clock
is scheduling metadata here. Its upkeep remains in the complete bill. -/
theorem carrier_work_by_owner {Op Account : Type*} [Fintype Op] [Fintype Account]
    [DecidableEq Account] (B : Cycle Op Account Delta)
    (before after : Op → Register) :
    (classifiedCycle B columnRays before after).accountWork true =
      ∑ a : Account, ∑ op ∈ B.accountOps a,
        if ∃ j, density ((after op).col j) ≠ density ((before op).col j)
        then B.price op else 0 := by
  classical
  refine (coarse_work_by_local_owner B columnRays before after).trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun op _ => ?_
  by_cases h : columnRays (after op) = columnRays (before op)
  · have same : ∀ j, density ((after op).col j) = density ((before op).col j) :=
      fun j => congrFun h j
    simp [h, same]
  · have diff : ∃ j, density ((after op).col j) ≠ density ((before op).col j) := by
      by_contra! same
      exact h (funext same)
    simp [h, diff]

/-- Service-only ownership annotation: true is reference, false is remaining class service.
This is not a claim that these exhaust the node's physical work. -/
def serviceCycle (R : Refresh) (use : Booking) (c : ℝ) (hc : 0 ≤ c) :
    Cycle Service Bool Delta where
  slot := fun op => (R.label op).val
  owner := fun op => decide (op ∈ use)
  price := fun _ => c
  price_nonneg := fun _ => hc

theorem reference_account (R : Refresh) (use : Booking) (c : ℝ) (hc : 0 ≤ c) :
    (serviceCycle R use c hc).accountOps true = use := by
  ext op
  simp [Cycle.accountOps, serviceCycle]

theorem remaining_account (R : Refresh) (use : Booking) (c : ℝ) (hc : 0 ≤ c) :
    (serviceCycle R use c hc).accountOps false = remaining use := by
  ext op
  simp [Cycle.accountOps, serviceCycle, remaining]

/-- A booked reference subset reallocates existing opportunities; it adds no new service. -/
theorem service_partition (use : Booking) :
    use.card + (remaining use).card = Channels.channelTotal := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ use)
  rw [Finset.card_univ, service_card] at h
  simpa only [remaining, Nat.add_comm] using h

/-- Operational action if every service opportunity were one primitive at price c.
The if is an admission condition, not discharged by the balanced schedule. -/
theorem service_action (c : ℝ) :
    OperationalClock.demand c (Fintype.card Service) refreshFrequency =
      c * (Channels.channelTotal : ℝ) / (Delta : ℝ) := by
  rw [service_card]
  unfold OperationalClock.demand refreshFrequency
  ring

/-- The unit-price service annotation does not saturate a one-line budget. -/
theorem unit_service_not_saturated :
    OperationalClock.demand 1 (Fintype.card Service) refreshFrequency < Real.pi := by
  rw [service_action]
  norm_num [Channels.channel_total, Delta_eq]
  linarith [Real.pi_gt_three]

/-- Saturation would select a price from the desired phase; this identity does not derive it. -/
theorem service_saturation_iff (c : ℝ) :
    OperationalClock.demand c (Fintype.card Service) refreshFrequency = Real.pi ↔
      c = Real.pi * (Delta : ℝ) / (Channels.channelTotal : ℝ) := by
  rw [service_action]
  norm_num [Channels.channel_total, Delta_eq]
  constructor <;> intro h <;> linarith

/-- Optional calibrated leg-service reading, not the total price of a class transfer.
NodeBoundary's leg count alone does not admit or schedule those primitives. -/
theorem leg_action (cls : Fin 3) (toll : ℝ) :
    OperationalClock.demand (toll * causalCoupling) (NodeBoundary.legs cls) refreshFrequency =
      E8Action.CommonResponse.responseCost toll (NodeBoundary.legs cls) causalCoupling /
        (Delta : ℝ) := by
  unfold OperationalClock.demand refreshFrequency E8Action.CommonResponse.responseCost
  ring

/-- K2's Born readout is invariant under a unit-modulus phase, so it cannot select the
absolute phase used by the operational-action bridge. A physical reference update is required. -/
theorem branch_phase_invariant (U : Matrix (Fin 3) (Fin 3) ℂ) (z : ℂ)
    (hz : Complex.normSq z = 1) (g j : Fin 3) :
    NodeRecord.branchWeight (z • U) g j = NodeRecord.branchWeight U g j := by
  simp [NodeRecord.branchWeight, Complex.normSq_mul, hz]

end ParticleAction.NodeAction
