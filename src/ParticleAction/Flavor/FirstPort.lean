import ParticleAction.RecordPortIdentification
import ParticleSubstrate.BoundaryErasure
import PersistenceMechanics.TickRegistration
import ParticleAction.Flavor.FirstTransfer

/-! Equal-endpoint histories. Receipt and irreversible disposal are separate premises. -/
namespace ParticleAction.Flavor.FirstPort
open ParticleSubstrate E8Constants.PacketGaugeActions HeavyFlipControl
open FirstTransfer CompanionHeavyFlip ProtocolInventory ControlledGluedRegister

/-- Move the change block from before to after a stay word. One shift
serves the forward direction and two serve the reverse. -/
theorem recombine (g : Fin 3) (c : Channels) (a k : Fin 8) (n : ℕ) (hc : active c = true) :
    stay (shiftBoth^[n] (stay (pack g c a k))) =
    shiftBoth^[n] (stay (stay (pack g c a k))) := by
  suffices h : ∀ m : ℕ, ∀ j : Fin 3,
      stay (shiftBoth^[m] (pack j (flipWeak c) a k)) =
      shiftBoth^[m] (stay (pack j (flipWeak c) a k)) by
    rw [stay_pack _ _ _ _ hc]
    exact h n g
  intro m
  induction m with
  | zero => intro j; rfl
  | succ m ih =>
    intro j
    have hw := (weak_active c).trans hc
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, shift_pack,
      stay_pack _ _ _ _ hw, shift_pack, ih, stay_pack _ _ _ _ hw]

/-- The direct-address guard can write a path bit even though the
electric label itself has no generation argument. -/
theorem same_record_iff (c : Fin 3) (s : Fin 2) (a : Fin 8) :
    (writeRecord ((0,.inl (c,s),a),(false,false))).2 =
    (writeRecord ((2,.inl (c,s),a),(false,false))).2 ↔ s = 0 := by
  rw [write_clean, write_clean]
  revert c s
  simp only [direct_iff]
  decide +kernel

/-- The registered heavy consumer preserves the writer key, so a local
inverse clears the clean record even after the controlled exchange.
This assumes no exported copy and makes no claim about scheduling. -/
theorem after_consumer (w : Wire) (r : Record) :
    (writeRecord.symm (controlledFlip r (writeRecord (w,(false,false))))).2 =
      (false,false) := by
  rcases w with ⟨g,c,a⟩
  rw [write_clean]
  by_cases hg : direct g
  · by_cases h : labelRecord c = r
    · rw [show controlledFlip r ((g,c,a), if direct g then labelRecord c else (false,false)) =
          ((g,opposite c,a),labelRecord c) by simp [controlledFlip,hg,h]]
      have e := write_clean g (opposite c) a
      rw [record_opposite, ite_eq_left hg] at e
      rw [← e, Equiv.symm_apply_apply]
    · have e := write_clean g c a
      rw [show controlledFlip r ((g,c,a), if direct g then labelRecord c else (false,false)) =
          ((g,c,a),if direct g then labelRecord c else (false,false)) by simp [controlledFlip,hg,h]]
      rw [← e, Equiv.symm_apply_apply]
  · have e := write_clean g c a
    rw [show controlledFlip r ((g,c,a), if direct g then labelRecord c else (false,false)) =
          ((g,c,a),if direct g then labelRecord c else (false,false)) by simp [controlledFlip,hg]]
    rw [← e, Equiv.symm_apply_apply]

/-- Registration of a non-refresh landing survives a later return.
This is a fact about the ledger only. -/
theorem returned_flag (t : Fin 43) :
    PersistenceMechanics.TickRegistration.registered false [(t,true),(t,false)] = {(t,true)} := by
  revert t
  decide +kernel

/-- Sending a bit through the candidate ring preserves precisely the
distinctions in its initial live slot at every common time. -/
theorem bit_visible {n : ℕ} (site : Fin n) (requests : Fin n → IsolatedExcitation.IsolatedRequests)
    (either ref a b : Bool) (t : ℕ) :
    (RingReceiver.tick n either)^[t] (IsolatedExcitation.bitRingEmbed ref a site requests) =
    (RingReceiver.tick n either)^[t] (IsolatedExcitation.bitRingEmbed ref b site requests) ↔ a = b := by
  rw [((RingReceiver.tick n either).injective.iterate t).eq_iff]
  constructor
  · intro h
    simpa [IsolatedExcitation.bitRingEmbed] using
      congrArg (fun x : RingReceiver.State n => (x.2.2.2 site).1) h
  · rintro rfl
    rfl

/-- A differing input at visit j is still present at depth N-j. -/
theorem exported {V : Type} (s t : OpenHandoff.State V) {j N : ℕ}
    (hj : 0 < j) (hn : j ≤ N) :
    (OpenHandoff.run s N (-((N-j : ℕ) : ℤ))).2 =
    (OpenHandoff.run t N (-((N-j : ℕ) : ℤ))).2 ↔
    (s (-(j : ℤ))).1 = (t (-(j : ℤ))).1 := by
  have h : N-j < N := by omega
  rw [OpenHandoff.export_trace s h, OpenHandoff.export_trace t h]
  rw [Nat.cast_sub hn]
  simp

/-- A pointwise protected vector-axis register cannot receive the
diagonal companion from a different class by an injective update. -/
theorem shared_bank_blocked (k : Fin 8)
    (F : E8Action.GluedRegister.Wt × E8Action.GluedRegister.Wt →
      E8Action.GluedRegister.Wt × E8Action.GluedRegister.Wt)
    (hi : Function.Injective F)
    (hf : F (frame 0 k,frame 0 k) = (frame 0 k,frame 0 k)) :
    F (frame 1 k,frame 1 k) ≠ InCycleEvent.runGenerationShift (frame 1 k,frame 1 k) := by
  rw [diagonal_shift]
  change F (frame 1 k,frame 1 k) ≠ (frame 0 k,frame 0 k)
  intro h
  exact (by decide : (1 : Fin 3) ≠ 0)
    (frame_class_unique _ _ _ _ (congrArg Prod.fst (hi (h.trans hf.symm))))

open WireSchedule

/-- Counterexamples to a forced export order. These are finite template
witnesses, without a physical calibration or additional admission tests. -/
theorem export_order :
    ∃ (p : Premises 86) (early late absent : Schedule 86),
      p.address = 0 ∧ p.chargedCurrent = true ∧
      admissible p early = true ∧ admissible p late = true ∧ admissible p absent = true ∧
      endsBefore p early .recordExport .chargedCurrent = true ∧
      endsBefore p late .chargedCurrent .recordExport = true ∧
      absent.2 .recordExport = none := by
  let p : Premises 86 := ⟨0,true,1,true,fun _ => 1,fun _ => true⟩
  let s : Option (Placement 86) → Schedule 86 := fun e => (true, fun
    | .staticFlip => some (1,.carrier,true)
    | .gappedCrossing => some (25,.carrier,true)
    | .position => some (37,.recorded,true)
    | .sector => some (38,.recorded,true)
    | .referenceFlip => some (40,.recorded,true)
    | .doublet => some (67,.recorded,true)
    | .chargedCurrent => some (68,.recorded,true)
    | .recordExport => e
    | _ => none)
  refine ⟨p,s (some (64,.recorded,true)),s (some (69,.recorded,true)),s none,?_⟩
  unfold p s
  decide +kernel

end ParticleAction.Flavor.FirstPort
