import HadronAction.PionExecution
import HadronAction.InterfaceBilling
import PersistenceMechanics.OperationalBilling
import PersistenceMechanics.Execution.InducedWhole
import PersistenceMechanics.TickRegistration
import PersistenceMechanics.StateIdentity
import E8Action.PairSubRecord
import HadronSubstrate.ColourReturns
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Meson operations: the π⁰ refresh, the π⁺ interface line and the local colour return

The π⁰ execution (`PionExecution.pairExecution`) has two mode parts and the derived open-pair
binding `openPairBinding`, with no interface line (`pairInterface` has capacity `0`). Its refresh
inventory therefore contains the forty-three × two part mode visits and the binding's upkeep
account; the interface account is empty. The parts' slack carries the binding overhead
(`pion0_persists` / `PionExecution.pairExecution_persists`).

π⁺ is the same two-part execution and binding with `pairInterfaceWithCapacity ... Real.pi`: one
interface line. The line's own cycle is `interfaceLinesFor` with one line, and `lineCycle_workAt`
gives its per-tick work. The price link to
`HadronConstants.CompositeTemplate.pion_charged_returns` (`9 - (σ - χ) α / χ` per refresh) is in
HadronConstants, since `HadronConstants` owns the row.

The local update of that line is the per-payload colour exchange
(`HadronSubstrate.ColourReturns.perPayload`), which reaches all nine colour states of the q q̄
pair (`per_payload_reaches_all`). The whole's electric reading is colour-blind, so all nine
states are valid returns (`PairSubRecord.quark_antiquark_held_on_nine`,
`StateIdentity.validReturns`). One line carries the nine events on three ticks, three per tick:
the total is above `2π` and below `3π`, so one line cannot fit them on one or two ticks
(`cycle_slots_at_least_three`), and the three-tick schedule does fit (`colourReturnCycle_fits`).
Under `TickRegistration.registered`, the step landing on the refresh state is the refresh itself
and is excluded; the remaining eight distinct landings are registered events. Whether that refresh
return is booked as the ninth paid return or is the already-paid refresh is the narrowest open
premise (`colourReturn_registered_card` records the eight non-refresh registrations).
-/

noncomputable section
namespace HadronAction.MesonInventory

open PersistenceMechanics OperationalBilling
open PersistenceMechanics.Execution.CompositeExecution
open PersistenceMechanics.PillarNecessity
open PersistenceMechanics.TickRegistration
open HadronAction.PionExecution
open E8Action.Execution.MovingRecord
open HadronSubstrate

/-! ## π⁰ operation inventory -/

/-- Two parts (`inl i`) or the binding/interface accounts (`inr false`, `inr true`). -/
abbrev Owner := Fin 2 ⊕ Bool

/-- One mode visit per part per tick, priced at the part's occupied phase. -/
def partVisits (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ) (hτ : 0 < τ) :
    OperationalBilling.Cycle (Fin 43 × Fin 2) Owner 43 where
  slot := Prod.fst
  owner := fun op => Sum.inl op.2
  price := fun op => (pairParts q τ hτ op.2).model.demand
  price_nonneg := fun op => (pairParts q τ hτ op.2).model.demand_nonneg

/-- The open-pair binding account: one symbolic nonnegative operation per tick at a supplied
price. The open-pair binding has no marker/stream traversal (unlike the closed cover word);
its physical completeness is a separate input. -/
def bindingOps (ov : ℝ) (hov : 0 ≤ ov) : OperationalBilling.Cycle (Fin 43) Owner 43 where
  slot := id
  owner := fun _ => Sum.inr false
  price := fun _ => ov
  price_nonneg := fun _ => hov

/-- A π⁰ refresh: two mode visits per tick, the open-binding account, no interface operations. -/
def pion0Cycle (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ) (hτ : 0 < τ)
    (ov : ℝ) (hov : 0 ≤ ov) : OperationalBilling.Cycle ((Fin 43 × Fin 2) ⊕ Fin 43) Owner 43 :=
  (partVisits q τ hτ).append (bindingOps ov hov)

theorem pion0Cycle_workAt (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (ov : ℝ) (hov : 0 ≤ ov) (t : Fin 43) :
    (pion0Cycle q τ hτ ov hov).workAt t =
      (∑ i, (pairParts q τ hτ i).model.demand) + ov := by
  unfold pion0Cycle OperationalBilling.Cycle.append OperationalBilling.Cycle.workAt
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t]
    · simp [partVisits]
    · intro s _ h
      simp [partVisits, h]
    · simp
  · rw [Finset.sum_eq_single t]
    · simp [bindingOps]
    · intro s _ h
      simp [bindingOps, h]
    · simp

theorem pion0Cycle_total (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (ov : ℝ) (hov : 0 ≤ ov) :
    (∑ op, (pion0Cycle q τ hτ ov hov).price op) =
      (E8Substrate.E8Values.Delta : ℝ) *
        ((∑ i, (pairParts q τ hτ i).model.demand) + ov) := by
  rw [← OperationalBilling.Cycle.workAt_total]
  simp only [pion0Cycle_workAt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, E8Substrate.E8Values.Delta_eq]

theorem pion0Cycle_no_interface (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (ov : ℝ) (hov : 0 ≤ ov) :
    (pion0Cycle q τ hτ ov hov).accountOps (Sum.inr true) = ∅ := by
  ext op
  simp only [Finset.notMem_empty, iff_false]
  intro h
  unfold pion0Cycle OperationalBilling.Cycle.append partVisits bindingOps
    OperationalBilling.Cycle.accountOps at h
  rcases op with ⟨t, i⟩ | t <;> simp at h

/-! ### Staging and classification

Serializing the two independent slots is a reporting choice. Only the last ranked slot per
tick advances the common minimum clock; binding operations leave it fixed. -/

/-- Staged slots after `k` slot updates of tick `t`. -/
def pairStage (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ) (hτ : 0 < τ)
    (rank : Equiv.Perm (Fin 2)) (t k : ℕ) : PairSlots := fun i =>
  if (rank i).val < k then pairAtTick q τ hτ (t + 1) i else pairAtTick q τ hτ t i

theorem pairStage_clock (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (rank : Equiv.Perm (Fin 2)) (t k : ℕ) :
    pairClock (pairStage q τ hτ rank t k) = if k < 2 then t else t + 1 := by
  have hs (i : Fin 2) : (pairStage q τ hτ rank t k i).1 =
      if (rank i).val < k then t + 1 else t := by
    unfold pairStage
    split <;> exact pair_slot_time q τ hτ _ i
  by_cases hk : k < 2
  · simp only [hk, ↓reduceIte]
    rw [pairClock_eq_min]
    rw [hs, hs]
    have hlt0 : (rank 0).val < 2 := (rank 0).isLt
    have hlt1 : (rank 1).val < 2 := (rank 1).isLt
    have hne : (rank 0).val ≠ (rank 1).val := by
      intro h
      exact absurd (rank.injective (Fin.ext h)) (by decide)
    split_ifs <;> omega
  · simp only [hk, ↓reduceIte]
    have he (i : Fin 2) : (rank i).val < k := by
      have := (rank i).isLt
      omega
    rw [pairClock_eq_min]
    rw [hs, hs]
    simp [he]

/-- Before/after states of a π⁰ inventory occurrence, with slots serialized by `rank`. -/
def pion0Snapshot (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ) (hτ : 0 < τ)
    (rank : Equiv.Perm (Fin 2)) (after : Bool) :
    ((Fin 43 × Fin 2) ⊕ Fin 43) → PairSlots
  | Sum.inl (t, i) =>
      pairStage q τ hτ rank t.val ((rank i).val + if after then 1 else 0)
  | Sum.inr t => pairAtTick q τ hτ t.val

theorem pion0_classification (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (rank : Equiv.Perm (Fin 2)) (ov : ℝ) (hov : 0 ≤ ov)
    (op : (Fin 43 × Fin 2) ⊕ Fin 43) :
    (classifiedCycle (pion0Cycle q τ hτ ov hov) pairClock
      (pion0Snapshot q τ hτ rank false) (pion0Snapshot q τ hτ rank true)).owner op =
      match op with
      | Sum.inl (_, i) => decide (rank i = 1)
      | Sum.inr _ => false := by
  rcases op with ⟨t, i⟩ | t
  · simp only [classifiedCycle, pion0Snapshot, pairStage_clock]
    generalize rank i = j
    fin_cases j <;> simp
  · simp [classifiedCycle, pion0Snapshot]

/-- **The π⁰ refresh inventory.** Disjoint coarse-changing and coarse-preserving accounts; the
total priced work is the cycle total; the interface account is empty; the parts carry the
coarse-changing slices. -/
theorem pion0_inventory (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (rank : Equiv.Perm (Fin 2)) (ov : ℝ) (hov : 0 ≤ ov) :
    let B := pion0Cycle q τ hτ ov hov
    let pre := pion0Snapshot q τ hτ rank false
    let post := pion0Snapshot q τ hτ rank true
    let W := classifiedCycle B pairClock pre post
    Disjoint (W.accountOps true) (W.accountOps false) ∧
    (∑ b : Bool, W.accountWork b) = ∑ op, B.price op ∧
    W.accountWork true = ∑ a : Owner, ∑ op ∈ B.accountOps a,
      @ite ℝ (pairClock (post op) = pairClock (pre op)) (Classical.propDecidable _) 0
        (B.price op) ∧
    B.accountOps (Sum.inr true) = ∅ := by
  have h := classified_partition (pion0Cycle q τ hτ ov hov) pairClock
    (pion0Snapshot q τ hτ rank false) (pion0Snapshot q τ hτ rank true)
  refine ⟨h.1, h.2, ?_, pion0Cycle_no_interface q τ hτ ov hov⟩
  exact coarse_work_by_local_owner (pion0Cycle q τ hτ ov hov) pairClock
    (pion0Snapshot q τ hτ rank false) (pion0Snapshot q τ hτ rank true)

/-! ## π⁺: the same parts and binding with one interface line -/

/-- π⁺ has one interface line: capacity `π` per tick, no incident flux. -/
def pionPlusInterface (ov : ℝ) (hov : 0 ≤ ov) :
    PersistenceMechanics.Execution.Interface 2 (Fin 2) :=
  pairInterfaceWithCapacity ov hov Real.pi

/-- The π⁺ execution: same parts, same derived binding `openPairBinding`, one interface line. -/
def pionPlusExecution (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ)
    (hτ : 0 < τ) (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :=
  pairExecution q τ hτ (pionPlusInterface ov hov) d hd θ hθ

theorem pionPlus_linked (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ)
    (hτ : 0 < τ) (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) :
    (pionPlusExecution q τ hτ ov hov d hd θ hθ).WholeLinked :=
  pairExecution_linked q τ hτ (pionPlusInterface ov hov) d hd θ hθ

theorem pionPlus_pillars (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ)
    (hτ : 0 < τ) (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi) :
    let m := (pionPlusExecution q τ hτ ov hov d hd θ hθ).whole.model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  pairExecution_pillars q τ hτ (pionPlusInterface ov hov) d hd θ hθ hπ

theorem pionPlus_persists (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams) (τ : ℝ)
    (hτ : 0 < τ) (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)
    (hπ : θ ≤ Real.pi)
    (hq : ∀ i, lightEnergy (q i).ε (q i).m * τ ≤ Real.pi)
    (hfit : ov ≤ Real.pi + (2 * Real.pi - ∑ i, lightEnergy (q i).ε (q i).m * τ)) :
    (pionPlusExecution q τ hτ ov hov d hd θ hθ).Persists :=
  pairExecution_persists q τ hτ (pionPlusInterface ov hov) d hd θ hθ hπ hq
    (by simpa [pionPlusInterface, pairInterfaceWithCapacity, lineInterfaceWithCapacity] using hfit) rfl rfl rfl rfl

/-! ## One interface line and its clock preservation -/

/-- One interface line: one operation per tick, price `p`, interface-owned. -/
def lineCycle (p : ℝ) (hp : 0 ≤ p) : OperationalBilling.Cycle (Fin 43 × Fin 1) Owner 43 :=
  NucleonInventory.interfaceLinesFor (Sum.inr true) (fun _ => p) (fun _ => hp)

theorem lineCycle_workAt (p : ℝ) (hp : 0 ≤ p) (t : Fin 43) :
    (lineCycle p hp).workAt t = p := by
  unfold lineCycle
  rw [NucleonInventory.line_workFor]
  simp

theorem lineCycle_total (p : ℝ) (hp : 0 ≤ p) :
    (∑ op, (lineCycle p hp).price op) = (E8Substrate.E8Values.Delta : ℝ) * p := by
  rw [← OperationalBilling.Cycle.workAt_total]
  simp only [lineCycle_workAt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, E8Substrate.E8Values.Delta_eq]

theorem lineCycle_fits (p : ℝ) (hp : 0 ≤ p) (hpi : p ≤ Real.pi) (t : Fin 43) :
    (lineCycle p hp).workAt t ≤ Real.pi := by
  rw [lineCycle_workAt]
  exact hpi

/-- Interface operations leave the pair's common clock fixed. -/
theorem lineCycle_preserves_clock (q : Fin 2 → E8Action.Execution.MovingRecord.LightParams)
    (τ : ℝ) (hτ : 0 < τ) (p : ℝ) (hp : 0 ≤ p) (op : Fin 43 × Fin 1) :
    (classifiedCycle (lineCycle p hp) pairClock
      (fun _ => pairAtTick q τ hτ 0) (fun _ => pairAtTick q τ hτ 0)).owner op = false := by
  simp [classifiedCycle]


/-! ## The interface line's local update: the nine colour returns -/

/-- A colour configuration of the q q̄ pair. -/
abbrev ColourState := Fin 3 × Fin 3

private theorem colourExchangeAxes_exists (r q : ColourState) :
    ∃ A : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      HadronSubstrate.ColourReturns.perPayload A.1 A.2.1 A.2.2.1 A.2.2.2 r = q := by
  obtain ⟨a, b, c, d, h⟩ := HadronSubstrate.ColourReturns.per_payload_reaches_all r q
  exact ⟨(a, b, c, d), h⟩

/-- Per-payload axis exchange taking reference `r` to `q` (`ColourReturns.per_payload_reaches_all`). -/
noncomputable def colourExchangeAxes (r q : ColourState) :
    Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  Classical.choose (colourExchangeAxes_exists r q)

theorem colourExchangeAxes_spec (r q : ColourState) :
    let A := colourExchangeAxes r q
    HadronSubstrate.ColourReturns.perPayload A.1 A.2.1 A.2.2.1 A.2.2.2 r = q :=
  Classical.choose_spec (colourExchangeAxes_exists r q)

/-- The nine-step colour return word: one per-payload exchange step per valid colour state, all of
the same colour-exchange type (the exchange axes are the step type) and each landing on its state. -/
noncomputable def colourRefreshWord (r : ColourState) :
    List (TickRegistration.Step (Fin 3 × Fin 3 × Fin 3 × Fin 3) ColourState) :=
  (Finset.univ : Finset ColourState).toList.map fun q => (colourExchangeAxes r q, q)

theorem colourRefreshWord_toFinset (r : ColourState) :
    (colourRefreshWord r).toFinset =
      (Finset.univ : Finset ColourState).image (fun q => (colourExchangeAxes r q, q)) := by
  ext s
  simp [colourRefreshWord]

theorem colourRefreshWord_card (r : ColourState) :
    (colourRefreshWord r).toFinset.card = 9 := by
  rw [colourRefreshWord_toFinset]
  rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.snd h)]
  simp [ColourState]

/-- Under `TickRegistration`, the return landing on the refresh state is the refresh itself and is
not a new event; the other eight distinct landings are distinct registered events. -/
theorem colourRefresh_registered_card (r : ColourState) :
    (TickRegistration.registered r (colourRefreshWord r)).card = 8 := by
  classical
  unfold TickRegistration.registered
  rw [colourRefreshWord_toFinset]
  have hfilt :
      ((Finset.univ : Finset ColourState).image (fun q => (colourExchangeAxes r q, q))).filter
          (fun s => s.2 ≠ r) =
        (Finset.univ.erase r).image (fun q => (colourExchangeAxes r q, q)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨q, -, rfl⟩, hqr⟩
      exact ⟨q, ⟨by simpa using hqr, Finset.mem_univ q⟩, rfl⟩
    · rintro ⟨q, ⟨hqr, -⟩, rfl⟩
      exact ⟨⟨q, Finset.mem_univ q, rfl⟩, hqr⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun x y h => congrArg Prod.snd h)]
  rw [Finset.card_erase_of_mem (Finset.mem_univ r)]
  simp [ColourState]

/-- A colour-blind held reading accepts all nine colour states as valid returns. -/
theorem colourBlind_returns_card {H : Type*} [DecidableEq H] (held : ColourState → H)
    (r : ColourState) (hblind : ∀ q : ColourState, held q = held r) :
    PersistenceMechanics.StateIdentity.validReturns held (Finset.univ : Finset ColourState) r =
        Finset.univ ∧
      (PersistenceMechanics.StateIdentity.validReturns held
        (Finset.univ : Finset ColourState) r).card = 9 := by
  have hset := PersistenceMechanics.StateIdentity.constant_reading_all held
    (Finset.univ : Finset ColourState) r (Finset.mem_univ r)
    (by intro c _; exact hblind c)
  refine ⟨hset, ?_⟩
  rw [hset, Finset.card_univ]
  simp [ColourState]

/-- The local update reaches every one of the nine returns: the two-payload exchange takes the
reference colour state to any desired colour state. -/
theorem colourRefresh_reaches_all (r q : ColourState) :
    ∃ A : Fin 3 × Fin 3 × Fin 3 × Fin 3,
      HadronSubstrate.ColourReturns.perPayload A.1 A.2.1 A.2.2.1 A.2.2.2 r = q :=
  ⟨colourExchangeAxes r q, colourExchangeAxes_spec r q⟩

/-- The nine return events on one line: three per tick at ticks `0, 1, 2`. Their per-event price
is `H / 9`, so the line's total is `H`; each occupied tick carries `H / 3`. -/
def colourReturnCycle (H : ℝ) (hH : 0 ≤ H) : OperationalBilling.Cycle ColourState Owner 43 where
  slot := fun q => ⟨q.1.val, lt_of_lt_of_le q.1.isLt (by decide : 3 ≤ 43)⟩
  owner := fun _ => Sum.inr true
  price := fun _ => H / 9
  price_nonneg := fun _ => div_nonneg hH (by norm_num)

theorem colourReturnCycle_workAt (H : ℝ) (hH : 0 ≤ H) (t : Fin 43) :
    (colourReturnCycle H hH).workAt t = if t.val < 3 then H / 3 else 0 := by
  unfold OperationalBilling.Cycle.workAt colourReturnCycle
  rw [Fintype.sum_prod_type]
  have hinner (a : Fin 3) :
      (∑ b : Fin 3,
        if (⟨a.val, lt_of_lt_of_le a.isLt (by decide : 3 ≤ 43)⟩ : Fin 43) = t
          then H / 9 else 0) = if a.val = t.val then H / 3 else 0 := by
    by_cases ha : a.val = t.val
    · simp [ha]
      ring
    · have hfin : (⟨a.val, lt_of_lt_of_le a.isLt (by decide : 3 ≤ 43)⟩ : Fin 43) ≠ t :=
        fun h => ha (congrArg Fin.val h)
      simp [hfin, ha]
  simp_rw [hinner]
  by_cases ht : t.val < 3
  · rw [Finset.sum_eq_single (⟨t.val, ht⟩ : Fin 3)]
    · simp [ht]
    · intro a _ ha
      have hne : a.val ≠ t.val := fun h => ha (Fin.ext h)
      simp [hne]
    · simp
  · have hne : ∀ a : Fin 3, a.val ≠ t.val := by
      intro a h
      have := a.isLt
      omega
    simp only [ht, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro a _
    simp [hne a]

theorem colourReturnCycle_total (H : ℝ) (hH : 0 ≤ H) :
    (∑ op, (colourReturnCycle H hH).price op) = H := by
  rw [← OperationalBilling.Cycle.workAt_total]
  simp only [colourReturnCycle_workAt]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun t : Fin 43 => t.val < 3)) =
      {(⟨0, by decide⟩ : Fin 43), (⟨1, by decide⟩ : Fin 43), (⟨2, by decide⟩ : Fin 43)} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfilt]
  have hcard : ({(⟨0, by decide⟩ : Fin 43), (⟨1, by decide⟩ : Fin 43),
      (⟨2, by decide⟩ : Fin 43)} : Finset (Fin 43)).card = 3 := by decide
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num
  ring

theorem colourReturnCycle_fits (H : ℝ) (hH : 0 ≤ H) (h3 : H ≤ 3 * Real.pi) (t : Fin 43) :
    (colourReturnCycle H hH).workAt t ≤ Real.pi := by
  rw [colourReturnCycle_workAt]
  split_ifs
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith
  · exact Real.pi_pos.le

/-- A line cycle whose operations are all on at most two ticks can carry at most `2π`. Hence a
cycle with total work strictly above `2π` needs at least three distinct ticks. -/
theorem cycle_workAt_image {Op : Type*} [Fintype Op] {Account : Type*}
    (B : OperationalBilling.Cycle Op Account 43) :
    (∑ t ∈ Finset.univ.image B.slot, B.workAt t) = ∑ op, B.price op := by
  rw [← OperationalBilling.Cycle.workAt_total]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ ht
  unfold OperationalBilling.Cycle.workAt
  apply Finset.sum_eq_zero
  intro op _
  have hne : B.slot op ≠ t := fun h => ht (Finset.mem_image.mpr ⟨op, Finset.mem_univ _, h⟩)
  simp [hne]

theorem cycle_slots_at_least_three {Op : Type*} [Fintype Op] {Account : Type*}
    (B : OperationalBilling.Cycle Op Account 43)
    (hH : 2 * Real.pi < ∑ op, B.price op)
    (hfit : ∀ t, B.workAt t ≤ Real.pi) :
    3 ≤ (Finset.univ.image B.slot).card := by
  by_contra hlt
  have hcard : (Finset.univ.image B.slot).card ≤ 2 := by omega
  have hsum := cycle_workAt_image B
  have hle : (∑ t ∈ Finset.univ.image B.slot, B.workAt t) ≤
      ((Finset.univ.image B.slot).card : ℝ) * Real.pi := by
    calc
      (∑ t ∈ Finset.univ.image B.slot, B.workAt t) ≤
          ∑ _t ∈ Finset.univ.image B.slot, Real.pi := by
            exact Finset.sum_le_sum fun t _ => hfit t
      _ = ((Finset.univ.image B.slot).card : ℝ) * Real.pi := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcardR : ((Finset.univ.image B.slot).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  nlinarith [Real.pi_pos]

theorem colourReturnCycle_slots_at_least_three (H : ℝ) (hH : 0 ≤ H)
    (h2 : 2 * Real.pi < H)
    (hfit : ∀ t, (colourReturnCycle H hH).workAt t ≤ Real.pi) :
    3 ≤ (Finset.univ.image (colourReturnCycle H hH).slot).card := by
  apply cycle_slots_at_least_three
  · rw [colourReturnCycle_total]; exact h2
  · exact hfit

end HadronAction.MesonInventory
