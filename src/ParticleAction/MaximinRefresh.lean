import ParticleSubstrate.SubstrateSchedule
import E8Substrate.PersistenceMaximin

/-!
# A balanced labelled refresh

The idle slots are floor(43 k / 11). The active services use round robin.
`streamOf` names the four sector/direction streams. Carrier addresses order
services inside each stream. That order is not physical, by Closure.

[Reading of PersistenceMaximin.maximin_iff] Uniform return probabilities
motivate minimizing the longest service wait. This reading changes the
objective from probability to latency; it is not a consequence of that
probability theorem. `worst_run_lower_bound` proves the idle-run bound in
this latency model. `idle_unique` proves idle uniqueness structurally from
an ordered cyclic enumeration of the eleven idle slots and its active runs.
It does not enumerate idle subsets. Stream uniqueness is only the exhaustive
check in tools/refresh_maximin_schedule.py; Lean checks the witness's gaps.

This is a service schedule, not an admitted primitive execution. Sector,
outer wall, carrier operation, ownership and transport phase remain separate
inputs. No spectral mode or spin half-angle is assigned to a service here.

## Naming the streams

The tool checks all 24 sector/direction namings on the fixed idle pattern.
Eight minimize the combined worst real-slot gap at four slots. They split
into sector-alternating and direction-alternating families; their sector and
direction worst gaps are respectively (3,4) and (4,3). Merely quotienting by
cyclic renaming loses the offset relative to the unique short idle gap.

`RingReceiver` routes retained ports; `RecordTransport.tick_fifo` orders a
supplied buffer. Neither identifies input/output ports with these direction
addresses (which select classes through `serviceClass`). `CarrierEvents`
supplies reflection matrices, not their scheduled order. The weak refresh
acts on one Packet bank, while reference stationarity fixes a Sites wall.
No bank/port/wall-to-service map or deadline breaks the two-family tie.
The equivalence `streamOf` therefore remains a parameter.
-/
noncomputable section
namespace ParticleAction.MaximinRefresh
open E8Substrate ParticleSubstrate.SubstrateSchedule

/-- One idle origin followed by a short active run and ten long ones. -/
def idlePoint (k : Fin 11) : Fin 43 := ⟨43 * k.val / 11, by omega⟩
def idle : Finset (Fin 43) := Finset.univ.image idlePoint
def active : Finset (Fin 43) := Finset.univ \ idle

def slot : Fin 32 → Fin 43 := ![1,2,4,5,6,8,9,10,12,13,14,16,17,18,20,21,
  22,24,25,26,28,29,30,32,33,34,36,37,38,40,41,42]

theorem slot_bijective : Function.Bijective
    (fun i : Fin 32 => (⟨slot i, by fin_cases i <;> decide⟩ : {s // s ∈ active})) := by
  decide +kernel

def slotEquiv : Fin 32 ≃ {s : Fin 43 // s ∈ active} :=
  Equiv.ofBijective _ slot_bijective

/-- Address order is a coding convention, not a physical carrier order. -/
def serviceIndex (streamOf : Fin 4 ≃ Fin 2 × Fin 2) : Service ≃ Fin 32 :=
  by
  unfold Service
  rw [Channels.channel_capacity.1]
  exact (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 8)).symm |>.trans
    ((Equiv.prodCongr streamOf.symm (Equiv.refl (Fin 8))).trans
      ((Equiv.prodComm (Fin 4) (Fin 8)).trans finProdFinEquiv))

theorem no_adjacent_idle : NoAdjacentIdle (finRotate 43) active := by
  unfold NoAdjacentIdle
  decide +kernel

def maximinRefresh (streamOf : Fin 4 ≃ Fin 2 × Fin 2) : Refresh where
  active := active
  label := (serviceIndex streamOf).trans slotEquiv
  gap := no_adjacent_idle

def activeRun (k : Fin 11) : ℕ :=
  ((idlePoint (k + 1)).val + 43 - (idlePoint k).val) % 43 - 1

theorem active_runs : activeRun = ![2,3,3,3,3,3,3,3,3,3,3] := by decide +kernel

theorem refresh_cards : idle.card = 11 ∧ active.card = 32 := by decide +kernel

def streamSlot (s : Fin 4) (c : Fin 8) : Fin 43 := slot ⟨4*c.val+s.val, by omega⟩
/-- The stream/address service decoded by the same index used in Refresh.label. -/
def streamService (streamOf : Fin 4 ≃ Fin 2 × Fin 2) (s : Fin 4) (c : Fin 8) : Service :=
  (serviceIndex streamOf).symm ⟨4*c.val+s.val, by omega⟩

/-- The checked stream slots are the actual slots of the labelled refresh. -/
theorem label_stream_slot (streamOf : Fin 4 ≃ Fin 2 × Fin 2) (s : Fin 4) (c : Fin 8) :
    ((maximinRefresh streamOf).label (streamService streamOf s c)).val = streamSlot s c := by
  change (slotEquiv (serviceIndex streamOf
    ((serviceIndex streamOf).symm ⟨4*c.val+s.val, by omega⟩))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

def streamGap (s : Fin 4) (c : Fin 8) : ℕ :=
  ((streamSlot s (c+1)).val + 43 - (streamSlot s c).val) % 43

theorem stream_gaps : ∀ s c, streamGap s c = 5 ∨ streamGap s c = 6 := by decide +kernel

theorem stream_card : ∀ s : Fin 4, (Finset.univ.image (streamSlot s)).card = 8 := by
  decide +kernel

/-- Eleven active runs totaling 32 cannot all be shorter than three. -/
theorem worst_run_lower_bound (r : Fin 11 → ℕ) (total : ∑ i, r i = 32) :
    ∃ i, 3 ≤ r i := by
  by_contra h
  push Not at h
  have hb := Finset.sum_le_sum (s := Finset.univ) (f := r) (g := fun _ => 2)
    (fun i _ => by have := h i; omega)
  norm_num at hb
  omega

/-- There is exactly one short run. This is a sum argument, not a search. -/
theorem unique_short (r : Fin 11 → ℕ) (bounds : ∀ i, r i = 2 ∨ r i = 3)
    (total : ∑ i, r i = 32) : ∃ j, ∀ i, r i = if i = j then 2 else 3 := by
  have le3 : ∀ i, r i ≤ 3 := fun i => by rcases bounds i with h | h <;> omega
  have deficit : ∑ i, (3 - r i) = 1 := by
    have h := Finset.sum_add_distrib (s := Finset.univ) (f := fun i => 3-r i) (g := r)
    have hterm : ∑ i : Fin 11, ((3-r i)+r i) = 33 := by
      simp_rw [Nat.sub_add_cancel (le3 _)]
      norm_num
    omega
  obtain ⟨j,hj⟩ : ∃ j, r j = 2 := by
    by_contra h
    push Not at h
    have hall : ∀ i, r i = 3 := fun i => (bounds i).resolve_left (h i)
    simp [hall] at total
  have hjd : 3-r j = 1 := by omega
  have he := Finset.sum_erase_add Finset.univ (fun i => 3-r i) (Finset.mem_univ j)
  have hz : ∑ i ∈ Finset.univ.erase j, (3-r i) = 0 := by omega
  have hz' := Finset.sum_eq_zero_iff.mp hz
  refine ⟨j, fun i => ?_⟩
  split_ifs with h
  · simpa [h] using hj
  · have hi := hz' i (by simp [h])
    have := bounds i
    omega

/-- An ordered cyclic description of an idle set. Positive gaps and one
complete period rule out repeated laps. No preferred origin is required. -/
structure IdleCycle (s : Finset (Fin 43)) where
  mark : Fin 11 → Fin 43
  covers : s = Finset.univ.image mark
  runs : Fin 11 → ℕ
  bounds : ∀ i, runs i = 2 ∨ runs i = 3
  total : ∑ i, runs i = 32
  next : ∀ i, mark (i+1) = mark i + Fin.ofNat 43 (runs i + 1)

/-- `idle` has such a description. -/
def idleCycle : IdleCycle idle where
  mark := idlePoint
  covers := rfl
  runs := activeRun
  bounds := by decide +kernel
  total := by decide +kernel
  next := by decide +kernel

private theorem point_next : ∀ k : Fin 10,
    idlePoint ⟨k.val+1, by omega⟩ =
      idlePoint ⟨k.val, by omega⟩ + (if k.val = 0 then 3 else 4 : Fin 43) := by
  decide +kernel

private theorem index_next : ∀ (a : Fin 11) (k : Fin 10),
    a + (⟨k.val+1, by omega⟩ : Fin 11) = (a + ⟨k.val, by omega⟩) + 1 := by
  decide +kernel

/-- Every size-eleven idle set whose cyclic active runs are two or three
is a rotation of `idle`. The explicit IdleCycle is its ordered run witness. -/
theorem idle_unique (s : Finset (Fin 43)) (cycle : IdleCycle s) :
    ∃ origin : Fin 43, s = idle.image (fun x => origin + x) := by
  obtain ⟨j,hj⟩ := unique_short cycle.runs cycle.bounds cycle.total
  have anchored : ∀ n : ℕ, (hn : n < 11) →
      cycle.mark (j + ⟨n,hn⟩) = cycle.mark j + idlePoint ⟨n,hn⟩ := by
    intro n
    induction n with
    | zero => intro hn; simp [idlePoint]
    | succ n ih =>
      intro hn
      have hn' : n < 11 := by omega
      have hstep := cycle.next (j + ⟨n,hn'⟩)
      have hindex : j + (⟨n,hn'⟩ : Fin 11) = j ↔ n = 0 := by
        rw [add_eq_left]
        constructor
        · intro h; exact congrArg Fin.val h
        · rintro rfl; rfl
      have hnext := index_next j (⟨n, by omega⟩ : Fin 10)
      rw [hnext, hstep, ih hn', point_next ⟨n,by omega⟩, hj]
      by_cases h : n = 0
      · simp [h, add_assoc, Fin.ofNat]
      · simp [hindex.not.mpr h, h, add_assoc, Fin.ofNat]
  refine ⟨cycle.mark j, ?_⟩
  calc
    s = Finset.univ.image cycle.mark := cycle.covers
    _ = idle.image (fun x => cycle.mark j + x) := by
      rw [idle, Finset.image_image]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i,rfl⟩
        refine ⟨i-j, ?_⟩
        have h := anchored (i-j).val (i-j).isLt
        simpa using h.symm
      · rintro ⟨i,rfl⟩
        exact ⟨j+i, anchored i.val i.isLt⟩

/-! ## Reference ownership is not a service count
`reference_labels` fixes vector class and lepton axis; `reference_stationary`
fixes the reference Sites wall's detuning. `reference_class_eligibility` only
requires that a proposed nonempty class-zero booking use a selected class.
There is no map from the Packet bank or Sites wall to the D4 service sector,
no physical carrier-address order and no primitive maintenance/read quota.
`ReferenceEconomy.servedCount .L = 2` counts representation service, not slots.

Even restricting a booking to one supplied sector/direction stream leaves all
quotas zero through eight. These are resource annotations, not physical
admission witnesses. The tool keeps every best-spread subset at each quota.
Minimizing delay without a quota or cost constraint would fill the stream;
that optimization does not derive the reference's required workload.
-/

/-- A prefix booking witnesses each quota; its address order is not selected. -/
def bankBooking (pair : Fin 2 × Fin 2) (quota : Fin 9) : Booking :=
  (Finset.univ.filter fun c : Fin Channels.channelCapacity => c.val < quota.val).image
    fun c => (pair.1,pair.2,c)

theorem bank_booking_sizes : ∀ (pair : Fin 2 × Fin 2) (quota : Fin 9),
    (bankBooking pair quota).card = quota.val ∧
    bankBooking pair quota ⊆ bankBooking pair 8 := by decide +kernel

/-- All 256 one-stream subsets are allowed by resource bookkeeping alone. -/
theorem bank_booking_subsets (pair : Fin 2 × Fin 2) :
    ((bankBooking pair 8).powerset).card = 256 := by
  rw [Finset.card_powerset, (bank_booking_sizes pair 8).1]
  norm_num

/-- The balanced schedule does not remove any of these quota witnesses. -/
theorem every_quota_fits (streamOf : Fin 4 ≃ Fin 2 × Fin 2)
    (pair : Fin 2 × Fin 2) (quota : Fin 9) :
    (bookedSlots (maximinRefresh streamOf) (bankBooking pair quota)).card = quota.val ∧
    bookedSlots (maximinRefresh streamOf) (bankBooking pair quota) ⊆ active := by
  exact ⟨(booked_card _ _).trans (bank_booking_sizes pair quota).1,
    (reference_fits (maximinRefresh streamOf) (bankBooking pair quota)).1⟩

/-! ## What the first layer does not place
The event identities `GenerationCurrent.shift_false_then_glue` and
`EventTransfer.entry_of_class` specify glue classes, not Service addresses.
They give no sector/direction/carrier code for a class-one or class-two
primitive, no entry/exit slots and no primitive-to-walk-slot clock map.
`slotAdjacent` tests only a temporal annotation. Its empty/full alternatives
are resource witnesses, not admitted reference executions or a refutation
of physical adjacency. The tool also tests all conditional one-stream
bookings; each nonempty one leaves both adjacent and non-adjacent active
slots available, with no event assignment selecting either.

`WallRestPhase.step` is a stream walk, not the operator of a booked channel
service. `one_period_phase` is its fundamental spectral gap times a refresh;
the zero mode and all other modes remain. Slot elapsed time alone selects no
mode, nor an intertwiner to a generation change. Internal spinor glue classes
also do not select a spacetime spin eigenstate of `AlignedSpinLift`. Thus no
spin half-angle rule or cycle phase follows from this service schedule.
`LinkFlux.flux_cyclic` still leaves its input phase free. These missing maps
must precede a phase sum or a timed node-adjacency theorem.
-/

/-- A slot is booked or immediately follows a booked slot. Temporal only. -/
def slotAdjacent (R : Refresh) (use : Booking) (s : Fin E8Substrate.E8Values.Delta) : Prop :=
  s ∈ bookedSlots R use ∨ (finRotate E8Substrate.E8Values.Delta).symm s ∈ bookedSlots R use

/-- The refresh does not fix even the temporal test without ownership. -/
theorem adjacency_annotations (R : Refresh) (x : Service) :
    slotAdjacent R Finset.univ (R.label x).val ∧
    ¬ slotAdjacent R ∅ (R.label x).val := by
  constructor
  · exact Or.inl (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  · simp [slotAdjacent, bookedSlots]

end ParticleAction.MaximinRefresh
