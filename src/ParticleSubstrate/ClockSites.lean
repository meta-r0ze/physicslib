import ParticleSubstrate.SubstrateSchedule
import E8Constants.GaugeWalkBudget
import E8Constants.CoherentBudget
import E8Action.Machine.HomogeneousRouting
import E8Constants.General.ReferenceCapacity
import ParticleSubstrate.ClockTickWeights
import ParticleSubstrate.RingReceiver
import E8Substrate.E8Values

/-!
# Receiver sites are clock readings

`E8Action.ClockRing` proves that a `+1` root step is `finRotate 43` on the clock
reading. `RingReceiver` runs its two streams on `Fin Δ` by `streamShift` of
`finRotate`. This module identifies the two: a lattice point `z` has receiver
site `site z = clockReading z`, the ring size is `Δ = 43`, forward tick roots
advance the site and backward tick roots retreat it.

The main arrival theorem is `arrivals_are_lattice_steps`: the live arrival at a
site comes from one forward root step back, and the record arrival from one
backward root step back.

The identification of one receiver tick with one root event is the update
model, and Closure for equal weights is the premise stated in
`SCOPE.md` named premises. Neither premise is proved here.
-/

namespace ParticleSubstrate.ClockSites

open E8Action.ClockRing
open ParticleSubstrate.ClockTickWeights
open E8Substrate

/-- The receiver site of a lattice point: its clock reading in `Fin 43`. -/
def site (z : V) : Fin 43 := toFin (clockReading z)

/-- The receiver ring size is the substrate period `Δ`. -/
theorem ring_size : (43 : ℕ) = E8Substrate.E8Values.Delta :=
  E8Substrate.E8Values.Delta_eq.symm

/-- A forward tick root advances the receiver site. -/
theorem site_add_forward (f z : V) (hf : clockReading f = 1) :
    site (z + f) = finRotate 43 (site z) :=
  E8Action.ClockRing.plus_step_rotates z f hf

/-- A backward tick root retreats the receiver site. -/
theorem site_add_backward (b z : V) (hb : clockReading b = -1) :
    site (z + b) = (finRotate 43).symm (site z) := by
  have hneg : clockReading (-b) = 1 := by
    rw [clockReading_neg, hb]
    norm_num
  have h := E8Action.ClockRing.plus_step_rotates (z + b) (-b) hneg
  have hz : (z + b) + (-b) = z := by abel
  rw [hz] at h
  have h' := congrArg (finRotate 43).symm h.symm
  simpa [site] using h'

/-- **Arrivals are lattice steps.** With a forward tick root `f` and a
backward tick root `b`, the live arrival at `site z` is the live field at
`site (z - f)`, and the record arrival is the record field at `site (z - b)`. -/
theorem arrivals_are_lattice_steps
    (s : E8Action.OpenReferenceFlow.State (Fin 43) Bool) (z f b : V)
    (hf : clockReading f = 1) (hb : clockReading b = -1) :
    RingReceiver.arrivals s (site z) =
      ((s (site (z - f))).1, (s (site (z - b))).2) := by
  have hlive : (finRotate 43)⁻¹ (site z) = site (z - f) := by
    have h := site_add_forward f (z - f) hf
    have hz : z - f + f = z := by abel
    rw [hz] at h
    have h' := congrArg (finRotate 43).symm h
    simpa [site] using h'
  have hrecord : finRotate 43 (site z) = site (z - b) := by
    have h := site_add_backward b (z - b) hb
    have hz : z - b + b = z := by abel
    rw [hz] at h
    have h' := congrArg (finRotate 43) h
    simpa [site] using h'
  unfold RingReceiver.arrivals E8Action.OpenReferenceFlow.streamShift
  rw [hlive, hrecord]

/-- The frame grid and the receiver advance together on every
forward tick, for every row and phase origin. On row zero this
identifies the directed clock addresses. A physical choice to execute
a weak restoring word once per orbit remains separate. -/
theorem directed_frame (row : Fin 4) (z : ℕ → V) (f : ℕ → V)
    (step : ∀ n, z (n+1) = z n + f n) (forward : ∀ n, clockReading (f n) = 1)
    (n : ℕ) :
    (E8Constants.General.ReferenceCapacity.gridTick^[n]) (row, site (z 0)) =
      (row, site (z n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step, site_add_forward _ _ (forward n)]
    rfl

/-- The directed phase labels alone form a finite ring. Even starting
with clean incoming records, the retained swap on those labels cannot
restore all possible live disturbances forever. A lattice stream may
project to this same clock without closing its physical orbit. -/
theorem phase_ring_not_supply (o : Fin 43) :
    ¬ ∀ s : Fin 43 → Bool × Bool, (∀ x, (s x).2 = false) →
      ∀ t : ℕ, 1 ≤ t →
        (E8Action.RecordSupply.run o (finRotate 43) t s o).1 = false := by
  intro h
  have hi := E8Action.HomogeneousRouting.forever_needs_infinite
    o (finRotate 43) false true (by decide) h
  exact (not_infinite_iff_finite.mpr (inferInstance : Finite (Fin 43))) hi

/-- The opposite root pair realizes the receiver arrivals and an
open supply on the same lattice. The record input comes from z+f,
even when its phase has wrapped. The initial data here are
periodic, but the swap is at one lattice site rather than every image
of its phase. The initial clean stream must still be provided. -/
theorem lattice_receiver_supply (z f : V) (hf : clockReading f = 1)
    (field : E8Action.OpenReferenceFlow.State (Fin 43) Bool)
    (r : Bool) (clean : ∀ i, (field i).2 = r) :
    RingReceiver.arrivals field (site z) =
      ((field (site (z - f))).1, (field (site (z + f))).2) ∧
    ∀ t : ℕ, 1 ≤ t →
      (E8Action.RecordSupply.run z (Equiv.addRight f) t (field ∘ site) z).1 = r := by
  have hn : f ≠ 0 := by
    intro he
    rw [he, clockReading_zero] at hf
    exact (by decide : (0 : ZMod 43) ≠ 1) hf
  constructor
  · simpa using arrivals_are_lattice_steps field z f (-f) hf (by rw [clockReading_neg,hf])
  · exact E8Action.RecordSupply.lattice_forever f hn z (field ∘ site) r (fun x => clean (site x))

open Matrix E8Action NativeReferenceBackground E8Constants
  ReferenceDirections.DoubletChart GaugeWalkBudget

/-- The two inputs of the gauge repair are the two arrivals at z.
Prepare only the backward component from the stationary native field
in the reference chart. The forward stream may carry any doublets.
After initialization the dynamics is on the open lattice, with one
coupling site. No permanent local copy or reinitialization is used.
The finite phase projection alone would return the exported error. On the
Paper I torus the orbit returns too; `RecordSupply.run_preserves` keeps the site within the
disturbance bound after the first loop, which is the viability PM requires. -/
theorem gauge_stream_repair (z f : V) (hf : clockReading f = 1) (live : V → Doublet) :
    let bg : NativeCarrierState.Config (Fin 43) ℂ := referenceField referenceDoublet
    let init := fun x : V => (live x, fun i => (readPair bg i (site x)).2)
    let e := Equiv.addRight f
    NativeCarrierState.tick 0 (finRotate 43) bg = bg ∧
    ∀ t : ℕ,
      let before := RecordSupply.run z e t init
      let after := RecordSupply.run z e (t+1) init z
      let incoming := (before (e⁻¹ z)).1
      let record := (before (e z)).2
      let output := run (GaugeRecordEmbedding.embedding *ᵥ packet incoming record)
      record = referenceDoublet ∧
      output = GaugeRecordEmbedding.embedding *ᵥ packet after.1 after.2 ∧
      liveOf output = referenceDoublet ∧ observe output = 0 ∧
      after = (referenceDoublet, incoming) := by
  intro bg init e
  have labels (x : Fin 43) (i : Fin 2) :
      bg (x, ActualRootRepair.label (.inl i)) = referenceDoublet i ∧
      bg (x, ActualRootRepair.label (.inr i)) = referenceDoublet i := by
    simp only [bg, referenceField, RootCarrierWalk.field, ActualRootRepair.pack,
      ActualRootRepair.encoded_coordinate, Sum.elim_inl, Sum.elim_inr, and_self]
  refine ⟨(stationary_iff 0 (finRotate 43) (ring_connected 42) bg).mpr
    ⟨referenceDoublet, labels⟩, ?_⟩
  have clean (x : V) : (init x).2 = referenceDoublet :=
    funext fun i => (labels (site x) i).2
  have hn : f ≠ 0 := by
    intro h
    rw [h, clockReading_zero] at hf
    exact (by decide : (0 : ZMod 43) ≠ 1) hf
  intro t before after incoming record output
  have restored : after.1 = referenceDoublet :=
    RecordSupply.lattice_forever f hn z init referenceDoublet clean (t+1) (by omega)
  have hr : record = referenceDoublet := by
    simpa only [after, RecordSupply.run_succ, RecordSupply.step, ite_true] using restored
  have pair : after = (referenceDoublet, incoming) :=
    Prod.ext restored (RecordSupply.disturbance_exported z e init t)
  have out : output = GaugeRecordEmbedding.embedding *ᵥ packet referenceDoublet incoming := by
    rw [show output = _ from run_embedded incoming record, hr]
  have hl : liveOf output = referenceDoublet := by rw [out, liveOf_embedded]
  exact ⟨hr, by rw [pair]; exact out, hl,
    by rw [observe, hl, CoherentBudget.displacement_reference], pair⟩

open SubstrateSchedule in
/-- Count the four scheduled arrivals in every refresh, numbering
slots from zero and observing the state just after the slot. The
coupling is unconditional on arrival. This gives no claim of four
nonzero errors, four paid swaps, or idleness outside these slots. -/
theorem scheduled_repairs (z f : V) (hf : clockReading f = 1) (live : V → Doublet)
    {o : Choice} (C : VectorChart o) (R : Refresh) (cycle : ℕ) :
    let bg : NativeCarrierState.Config (Fin 43) ℂ := referenceField referenceDoublet
    let init := fun x : V => (live x, fun i => (readPair bg i (site x)).2)
    let slots := bookedSlots R C.axisBooking
    slots.card = 4 ∧ ∀ j ∈ slots,
      (RecordSupply.run z (Equiv.addRight f)
        (cycle * E8Values.Delta + j.val + 1) init z).1 = referenceDoublet := by
  intro bg init slots
  refine ⟨?_, fun j _ => ?_⟩
  · unfold slots
    rw [booked_card, C.axis_card, E8Values.D_eq]
  · exact congrArg Prod.fst ((gauge_stream_repair z f hf live).2
      (cycle * E8Values.Delta + j.val)).2.2.2.2

end ParticleSubstrate.ClockSites
