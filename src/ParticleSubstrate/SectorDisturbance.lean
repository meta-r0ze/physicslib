import PersistenceMechanics.MinimumMargin
import ParticleSubstrate.GenerationClock
import ParticleSubstrate.ClockSites
import ParticleSubstrate.OddReferenceSource
import E8Action.Machine.NativeReferenceBackground
import E8Constants.VevEvent

/-!
# What the existing backgrounds do and do not count

There is no selected background event train, occupied sector state and
response contract attached to each aligned generation key. We therefore
leave the three physical disturbance rates undefined. No new action of a
reference, VEV value, clock vector or carrier-class index on those keys is
introduced here. In particular, carrier class c : Fin 3 is not identified
with `E8Substrate.Generation.key c`.

The native reference protocol has a fixed common field, but also a moving
one-carrier configuration. Adding its stationary field creates no extra
source term in discrepancy evolution. The odd-reference loader changes its
two displayed rest modes in every carrier class. Loading is conditional on
supplied seeds and visits, not a compulsory event at every site per refresh.
The register-vacuum Hamiltonians supply operator/readout constructions with
free parameters; their presence does not specify a background kick schedule.
The constants' VEV and reference ledgers retain preparation, drift, readout
and calibration premises. None attaches an event stream to the aligned keys.

Two diagnostic counts CAN be made from existing actions. Every aligned
spacetime-root translation has zero glue increment, so the given root word
has key-transfer counts (0,0,0), and repeating it over a refresh still has
zero key transfers. Every supplied finite sequence of full-reading-fixing
symmetries also has zero key transfers. With cu alone the clock key is fixed
and the other two counts tie; no sequence or occurrence rate is selected.
These are key-transfer counts, not physical disturbance rates.

State invariance is stronger than preserving a key or commuting with its
projector. At every nonzero key an actual root translation preserves support
but changes an exhibited point-supported field. Its clock reading advances.
Thus key conservation alone cannot count state-changing background events.
The zero key-transfer count disagrees with silent counts 2,8 at the first two
keys and agrees accidentally with zero at the third; it cannot reproduce the
key-separating reading histograms. No histogram is used as an event weight.

The missing input to `OperationalClock.necessary_response` is a mandatory
background/sector interaction, its occupied state, retained discrepancy or
comparison readout, and its event schedule and deadline. A nonzero response
flag needs a specified action and compared state; it is not supplied by a
clock observable or a root count. The inventory and its premise status are
in the ParticleSubstrate overview. These theorems do not assert that physical disturbances
vanish, or that all possible states are invariant.
-/
noncomputable section
namespace ParticleSubstrate.SectorDisturbance
open Matrix E8Action.ClockRing E8Action.ClockAlignment ClockSymmetry E8Action

/-- The existing native value-change account vanishes on a uniform field. -/
theorem uniform_reference_changes_zero {X A : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq A] (o : X) (e : Equiv.Perm X) (a : A) :
    (NativeReferenceBackground.changed o e (fun _ => a)).card = 0 := by
  apply (NativeReferenceBackground.changed_zero_iff o e _).2
  funext p
  rfl

/-- The very same finite protocol changes an existing one-carrier state.
No generation-key assignment is supplied for these native registers. -/
theorem native_state_dependence {X : Type*} [Fintype X] [DecidableEq X]
    (o : X) (e : Equiv.Perm X) :
    (NativeReferenceBackground.changed o e (fun _ => false)).card = 0 ∧
    0 < (NativeReferenceBackground.changed o e
      (NativeCarrierState.oneHot (o,ActualRootRepair.label (.inl 0)))).card := by
  refine ⟨uniform_reference_changes_zero o e false, ?_⟩
  apply Nat.pos_of_ne_zero
  intro h
  exact NativeReferenceBackground.single_carrier_not_fixed o e
    ((NativeReferenceBackground.changed_zero_iff o e _).1 h)

/-- A stationary reference adds no forcing term to the native linear discrepancy. -/
theorem stationary_reference_no_extra_source {X : Type*} [Fintype X] [DecidableEq X]
    (o : X) (e : Equiv.Perm X) (r s : Fin 2 → ℂ)
    (delta : X × ActualRootRepair.C → ℂ) :
    RootCarrierWalk.update o e *ᵥ (NativeReferenceBackground.referenceField r + delta) -
        NativeReferenceBackground.referenceField r =
      RootCarrierWalk.update o e *ᵥ (NativeReferenceBackground.referenceField s + delta) -
        NativeReferenceBackground.referenceField s := by
  rw [NativeReferenceBackground.discrepancy_evolution,
    NativeReferenceBackground.discrepancy_evolution]

/-- For the existing comparison readout, a maintained native reference has zero flag. -/
theorem maintained_reference_flag_zero {X : Type*} [Fintype X] [DecidableEq X]
    (o : X) (e : Equiv.Perm X) (r : Fin 2 → ℂ) :
    CommonResponse.stateFlag (RootCarrierWalk.update o e)
      (NativeReferenceBackground.referenceField r) = 0 :=
  E8Constants.VevEvent.time_never_fires _ _ (NativeReferenceBackground.referenceField_fixed o e r)

/-- The conditional loader really changes its displayed state in every carrier
class; the class label is not a generation key and no cadence is specified. -/
theorem odd_loader_changes (c : Fin 3) (wall record : Bool) :
 (OddReferenceSource.loadingRoot c wall).permMatrix ℂ*ᵥ
   OddReferenceSource.localMode c wall record≠OddReferenceSource.localMode c wall record := by
 rw [OddReferenceSource.load_record_coordinate]
 cases record
 · exact (OddReferenceSource.record_modes_distinct c wall).symm
 · exact OddReferenceSource.record_modes_distinct c wall

/-- A filter on the existing root word, not a supplied disturbance process. -/
def rootKeyChanges (k : E8Substrate.Generation) : ℕ :=
  (AlignedRootWalk.order.filter fun r => glueKey r.val + k.val ≠ k.val).length

private theorem root_key_zero (r : AlignedRootWalk.Root) : glueKey r.val = 0 :=
  sector_root_keys.1 r.val (List.mem_toFinset.mp r.property)

theorem root_key_changes_zero (k : E8Substrate.Generation) : rootKeyChanges k = 0 := by
  simp [rootKeyChanges, root_key_zero]

/-- The same transfer diagnostic, split by its existing clock-reading tags.
Update increments and nonzero-key root addresses are different inventories. -/
def rootTransferHistogram (k : E8Substrate.Generation) (t : ZMod 43) : ℕ :=
  (AlignedRootWalk.order.filter fun r =>
    glueKey r.val + k.val ≠ k.val ∧ clockReading r.val = t).length

theorem root_transfer_histogram_zero (k : E8Substrate.Generation) (t : ZMod 43) :
    rootTransferHistogram k t = 0 := by
  simp [rootTransferHistogram, root_key_zero]

/-- Every reading-tagged transfer subtotal is zero. The geometric root
histograms are nonzero and cannot be identified with these event counts. -/
theorem transfer_histogram_disagrees : ∀ i : Fin 3,
    (rootTransferHistogram (E8Substrate.Generation.key i) 1,
      rootTransferHistogram (E8Substrate.Generation.key i) (-1),
      rootTransferHistogram (E8Substrate.Generation.key i) 0) ≠
    (GenerationClock.histogram (E8Substrate.Generation.key i) 1,
      GenerationClock.histogram (E8Substrate.Generation.key i) (-1),
      GenerationClock.histogram (E8Substrate.Generation.key i) 0) := by
  intro i
  simp only [root_transfer_histogram_zero]
  rw [GenerationClock.histogram_table]
  fin_cases i <;> decide +kernel

/-- Zero transfers per word remain zero under any supplied number of repetitions. -/
theorem repeated_root_key_changes_zero (n : ℕ) (k : E8Substrate.Generation) :
    n*rootKeyChanges k = 0 := by rw [root_key_changes_zero, mul_zero]

/-- In particular there are zero key transfers over Delta ticks, not a derived lambda. -/
theorem root_refresh_table : ∀ i : Fin 3,
    E8Substrate.E8Values.Delta * rootKeyChanges (E8Substrate.Generation.key i) = 0 := by
  intro i
  exact repeated_root_key_changes_zero _ _

/-- Count only the already defined induced key action of a supplied symmetry word. -/
def symmetryKeyChanges {N : ℕ} (events : Fin N → Gplus) (k : E8Substrate.Generation) : ℕ :=
  (Finset.univ.filter fun t => generationAction (events t) k ≠ k).card

theorem reading_key_changes_zero {N : ℕ} (events : Fin N → GenerationClock.readingGroup)
    (k : E8Substrate.Generation) : symmetryKeyChanges (fun t => (events t).val) k = 0 := by
  have he : ∀ t, generationAction (events t).val = 1 := fun t =>
    GenerationClock.reading_fixes_keys (events t).val (events t).property
  simp [symmetryKeyChanges, he]

/-- cu alone does not distinguish the two other key-change counts. -/
theorem cu_key_change_table {N : ℕ} (events : Fin N → Gplus) :
    symmetryKeyChanges events (E8Substrate.Generation.key 0) = 0 ∧
    symmetryKeyChanges events (E8Substrate.Generation.key 1) =
      symmetryKeyChanges events (E8Substrate.Generation.key 2) := by
  constructor
  · have he : ∀ t, generationAction (events t) (E8Substrate.Generation.key 0) = E8Substrate.Generation.key 0 :=
      fun t => fixes_clock_key (events t)
    simp [symmetryKeyChanges, he]
  · have he : ∀ t, (generationAction (events t) (E8Substrate.Generation.key 1) ≠ E8Substrate.Generation.key 1) ↔
        (generationAction (events t) (E8Substrate.Generation.key 2) ≠ E8Substrate.Generation.key 2) := by
      intro t
      rcases generation_image_upper_bound (events t) with h | h <;> rw [h] <;> decide +kernel
    unfold symmetryKeyChanges
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he]

/-- Zero transfer counts match the silent histogram only at the third key. -/
theorem silent_count_agreement : ∀ i : Fin 3,
    (rootKeyChanges (E8Substrate.Generation.key i) = GenerationClock.histogram (E8Substrate.Generation.key i) 0) ↔ i = 2 := by
  intro i
  rw [root_key_changes_zero, GenerationClock.silent_table]
  fin_cases i <;> norm_num

/-- The zero diagnostic cannot encode the full-reading histogram separation. -/
theorem zero_counts_do_not_separate :
    rootKeyChanges (E8Substrate.Generation.key 0) = rootKeyChanges (E8Substrate.Generation.key 1) ∧
    GenerationClock.histogram (E8Substrate.Generation.key 0) 0 ≠
      GenerationClock.histogram (E8Substrate.Generation.key 1) 0 := by
  constructor
  · rw [root_key_changes_zero, root_key_changes_zero]
  · rw [GenerationClock.silent_table, GenerationClock.silent_table]
    decide +kernel

/-- Root translation preserves the existing full-field support predicate. -/
theorem root_translation_preserves_support {I : Type*} [Fintype I]
    (k : E8Substrate.Generation) (r : AlignedRootWalk.Root) (psi : AlignedRootWalk.Field I)
    (hs : AlignedRootWalk.Supported k.val psi) :
    AlignedRootWalk.Supported k.val (AlignedRootWalk.translate r.val psi) := by
  intro z hz
  apply hs
  rwa [AlignedRootWalk.translate_key, root_key_zero, sub_zero]

/-- At EVERY aligned key a point-supported field changes under an actual root
translation, although its key support is retained. This is not a newly selected
background event or a physical initial-state admission. -/
theorem key_conservation_not_state_invariance (k : E8Substrate.Generation) :
    ∃ psi : AlignedRootWalk.Field Unit,
      AlignedRootWalk.Supported k.val psi ∧
      AlignedRootWalk.Supported k.val (AlignedRootWalk.translate (AlignedRootWalk.seed 0).val psi) ∧
      AlignedRootWalk.translate (AlignedRootWalk.seed 0).val psi ≠ psi := by
  let x : V := ClockSymmetry.keyRepresentative k.val
  let psi : AlignedRootWalk.Field Unit := fun z _ => if z = x then 1 else 0
  have hx : glueKey x = k.val := ClockSymmetry.representative_key _
  have hs : AlignedRootWalk.Supported k.val psi := by
    intro z hz
    have hn : z ≠ x := fun h => hz (h ▸ hx)
    funext i
    simp [psi, hn]
  have hr : (AlignedRootWalk.seed 0).val ≠ 0 := by decide +kernel
  have hn : x-(AlignedRootWalk.seed 0).val ≠ x := by
    intro h
    apply hr
    calc
      (AlignedRootWalk.seed 0).val = x-(x-(AlignedRootWalk.seed 0).val) := by abel
      _ = x-x := congrArg (fun z : V => x-z) h
      _ = 0 := sub_self x
  refine ⟨psi, hs, root_translation_preserves_support k _ psi hs, ?_⟩
  intro he
  have hp := congrFun (congrFun he x) ()
  simp [AlignedRootWalk.translate, psi, hn] at hp

/-- The same root advances the clock site while preserving the generation key. -/
theorem forward_step_key_and_site (z : V) :
    glueKey (z+(AlignedRootWalk.seed 0).val) = glueKey z ∧
    ClockSites.site (z+(AlignedRootWalk.seed 0).val) = finRotate 43 (ClockSites.site z) := by
  refine ⟨?_, ?_⟩
  · rw [glueKey_add, root_key_zero, add_zero]
  · exact ClockSites.site_add_forward _ z (by decide +kernel)

open PersistenceMechanics

/-- Under the scalar repair law at the mode model's unit gain, a
closed disturbance envelope fits the open site cell exactly below
half a site. Equality fails already at the first tick. -/
theorem site_envelope (W : ℝ) (hw : 0 ≤ W) :
    (∀ w : ℕ → ℝ, (∀ t, |w t| ≤ W) → ∀ t,
      MinimumMargin.response 1 w t ∈ Set.Ioo (-1/2 : ℝ) (1/2)) ↔ W < 1/2 := by
  constructor
  · intro h
    simpa [MinimumMargin.response] using
      (h (fun _ => W) (fun _ => (abs_of_nonneg hw).le) 1).2
  · intro h w hbound t
    cases t with
    | zero => norm_num [MinimumMargin.response]
    | succ t =>
      have ht := abs_lt.mp ((hbound t).trans_lt h)
      simp only [MinimumMargin.response, one_mul, sub_self, zero_add, Set.mem_Ioo]
      exact ⟨by linarith [ht.1], ht.2⟩

end ParticleSubstrate.SectorDisturbance
