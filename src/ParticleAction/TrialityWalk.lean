import ParticleSubstrate.TypedModes
import E8Action.WallCoin
import ParticleAction.FullGenerationOrbits
import ParticleSubstrate.AlignedAmplitude
import E8Action.CarrierFlip
import E8Action.ClassAdmission
import E8Action.GenerationWalls

/-!
# Triality, retained axes and the existing amplitude flip

There are three different indices. Carrier c labels one D4 minimal-vector
class. GenerationEncoding.PacketCarriers g contains the two classes other
than g. ParticleAction generation g is a nonzero aligned E8 glue key. Identifying these
encodings with a physical particle sector is not proved by their counts.

The clock and the lepton reference do not belong to one common internal
vector class. In the existing epsilon chart the doubled internal clock
projection is (1,-1,-1,-1), class 3. The reference is (2,0,0,0), class 1.
Their aligned internal keys are (0,1) and (1,0). The raw clock-root group
fixes the first. Requiring it to retain the second removes its spinor swap.
This is a constraint on the existing placement, not a selected turn law.
It agrees with FullGenerationOrbits: its class-respecting group has no
cross-generation orbit. The full 43-state reading is also extra data.

Native beta and the native link matrices act inside each carrier class.
They never couple the spinor classes. Raw beta has different fixed-point
counts in the two spinor classes. On the selected odd coordinate sectors,
all classes instead realize the same four-mode beta and link matrices.
The common observed vacuum Hamiltonian is class symmetric even under S3.
Neither statement identifies the classes with physical ParticleAction generations.

A retained orientation, the fixed root words and the ordered split are
operators or incidence data, not vectors with a glue class. Their symmetry
must be checked as an operator covariance. A lepton-axis sign flip keeps
the reference ray and exchanges spinor classes, but fails to commute with
the chosen beta word. It does not preserve the actual internal clock ray.
No supplied p, detuning, link or tick acquires a physical sector law here.

For a genuinely conserved generation, an inter-generation flip block is
zero. If an exchange symmetry is also proved, the two diagonal sector
readings agree. A nonzero two-by-two coupling would change the generation;
it cannot be inferred from the within-class chirality flip.

Flavor is read only. GenerationLink uses an omitted-class index and its
residual exchange is 1 with 2. ReferenceFlavor.reference_omitted_pair_balance assumes
that exchange on a unique least-cost reference; balanced_rows_of_reference_pair also assumes
the charged-lepton basis identification. ParticleAction placed channels omit native
classes in order (2,0,1). Under that common
class transport the raw clock exchange is 0 with 1 on omitted classes,
whereas the flavor reference uses 1 with 2. An identity of bare Fin 3
indices hides this difference. No physical mu-tau energy map is proved.
-/
noncomputable section
namespace ParticleAction.TrialityWalk
open Matrix E8Action E8Action.CarrierEvents
open E8Action.ClockRing E8Action.ClockAlignment ParticleSubstrate.ClockSymmetry
open ParticleAction.ChannelPlacement

/-- The existing lepton-axis direction, embedded in the aligned internal factor. -/
def referenceWeight : V := sector1Embed (d4FromEps ![2,0,0,0])

theorem clock_internal_coordinates :
    internalProjection E8Substrate.ClockPlane.cu =
      sector1Embed (d4FromEps ![1,-1,-1,-1]) := by decide +kernel

theorem internal_classes :
    E8Substrate.Channels.glueClass (![2,0,0,0] : Fin 4 → ℤ) = 1 ∧
    E8Substrate.Channels.glueClass (![1,-1,-1,-1] : Fin 4 → ℤ) = 3 ∧
    internalClass referenceWeight = (1,0) ∧
    internalClass (internalProjection E8Substrate.ClockPlane.cu) = (0,1) := by
  decide +kernel

private def referenceLift : V :=
  (rootList.find? fun r => decide (internalProjection r = referenceWeight)).getD 0

private theorem referenceLift_correct :
    internalProjection referenceLift = referenceWeight := by decide +kernel

/-- Keeping both existing breaker classes removes the raw clock-root swap. -/
theorem reference_class_fixes_generations {reverse : Bool} (w : fullGroup reverse)
    (href : internalClass (w.val.val referenceWeight) = internalClass referenceWeight) :
    generationAction w = 1 := by
  rcases generation_image_upper_bound w with h | h
  · exact h
  · have ha := internal_glue_action w.val w.property.1 referenceLift
    rw [referenceLift_correct] at ha
    have hk : glueKey referenceLift = internalClass referenceWeight := by
      rw [← diagonal_glue, referenceLift_correct]
    rw [hk, href, internal_classes.2.2.1] at ha
    have he := congrArg Subtype.val
      (Equiv.congr_fun h (⟨(1,0), by decide⟩ : E8Substrate.Generation))
    change keyAction w.val (1,0) = (1,1) at he
    rw [he] at ha
    exact False.elim (by simp at ha)

theorem reference_ray_fixes_generations {reverse : Bool} (w : fullGroup reverse)
    (href : w.val.val referenceWeight = referenceWeight ∨
      w.val.val referenceWeight = -referenceWeight) : generationAction w = 1 := by
  apply reference_class_fixes_generations w
  rcases href with h | h
  · rw [h]
  · rw [h]
    decide +kernel

/-- The reference class itself distinguishes the raw spinor-key pair. -/
theorem reference_distinguishes_pair :
    (E8Substrate.Generation.key 1).val = internalClass referenceWeight ∧
    (E8Substrate.Generation.key 2).val ≠ internalClass referenceWeight := by
  decide +kernel

theorem key_index_table :
    (E8Substrate.Generation.key 0).val = (0,1) ∧
    (E8Substrate.Generation.key 1).val = (1,0) ∧
    (E8Substrate.Generation.key 2).val = (1,1) ∧
    (∀ g : Fin 3, FullGenerationOrbits.swapIndex g = Equiv.swap 1 2 g) := by
  decide +kernel

/-- Omitted-class packets, not a carrier of the named class. -/
theorem packet_class_table :
    GenerationEncoding.occupiedClasses 0 = {1,2} ∧
    GenerationEncoding.occupiedClasses 1 = {0,2} ∧
    GenerationEncoding.occupiedClasses 2 = {0,1} := by decide +kernel

/-- Native minimal-vector classes occupied by the existing placed channels. -/
def placedCarrierClasses (g : Fin 3) : Finset ℕ :=
  Finset.univ.image fun c : E8Constants.PacketGaugeActions.Channels =>
    E8Substrate.Channels.glueClass (EPLabelGen.channelCoordGen g c)

theorem placed_class_table :
    placedCarrierClasses 0 = {1,2} ∧ placedCarrierClasses 1 = {2,3} ∧
    placedCarrierClasses 2 = {1,3} := by decide +kernel

/-- The omitted native class read from that table, not a particle assignment. -/

theorem placed_omission : ∀ g : Fin 3,
    (GenerationEncoding.occupiedClasses (E8Substrate.Generation.omittedIndex g)).image classLabel =
      placedCarrierClasses g := by decide +kernel

/-- The class-content map is forced by the placed sets, not a row-name choice. -/
theorem placed_omission_unique : ∀ g o : Fin 3,
    (GenerationEncoding.occupiedClasses o).image classLabel = placedCarrierClasses g ↔
      o = E8Substrate.Generation.omittedIndex g := by decide +kernel

theorem placed_omission_table :
    E8Substrate.Generation.omittedIndex 0 = 2 ∧ E8Substrate.Generation.omittedIndex 1 = 0 ∧ E8Substrate.Generation.omittedIndex 2 = 1 := by
  decide +kernel

/-- The raw clock exchange fixes native omitted class 2, not class 0. -/
theorem clock_exchange_transport : ∀ g : Fin 3,
    E8Substrate.Generation.omittedIndex (FullGenerationOrbits.swapIndex g) =
      Equiv.swap 0 1 (E8Substrate.Generation.omittedIndex g) := by decide +kernel

/-- The omitted-class exchange used by the flavor reference pulls back to 0 with 2. -/
theorem reference_exchange_transport : ∀ g : Fin 3,
    E8Substrate.Generation.omittedIndex (Equiv.swap 0 2 g) =
      Equiv.swap 1 2 (E8Substrate.Generation.omittedIndex g) := by decide +kernel

/-- The full scalar clock reading already distinguishes the two spinor keys.
Negating the time reading does not change silence. This is not a turn rate. -/
theorem silent_root_counts : ∀ g : Fin 3,
    ((rootsOfKey (E8Substrate.Generation.key g).val).filter
      fun r => clockReading r = 0).length = (![2,8,0] : Fin 3 → ℕ) g := by
  decide +kernel

/-- Internal root-word coordinate certificate only; no spin placement or price. -/
theorem coordinate_swap_entry (c : Fin 3) (v w : Carrier c) :
 (CarrierWeyl.lookup c 0).permMatrix ℂ v w=
   if CarrierWeyl.lookup c 0 v=w then 1 else 0 := by
 simp [Equiv.Perm.permMatrix,PEquiv.toMatrix_apply]

theorem beta_fixed_counts : ∀ c : Fin 3,
    ((Finset.univ : Finset (Carrier c)).filter
      fun v => CarrierWeyl.lookup c 0 v = v).card = (![0,4,0] : Fin 3 → ℕ) c := by
  decide +kernel

/-- A family of typed class charts, not three new physical generation copies. -/
abbrev TypedFamily := Σ c : Fin 3, ParticleSubstrate.TypedModes.Mode c

def typedWilson (r : ℂ) : Matrix TypedFamily TypedFamily ℂ :=
 blockDiagonal' fun c=>ParticleSubstrate.TypedModes.onSites c ((-(r/2)) • E8Action.WallCoin.beta8)

theorem wilson_cross_class_zero (r : ℂ) {c d : Fin 3} (h : c≠d)
 (v : ParticleSubstrate.TypedModes.Mode c) (w : ParticleSubstrate.TypedModes.Mode d) :
 typedWilson r ⟨c,v⟩ ⟨d,w⟩=0 := blockDiagonal'_apply_ne _ v w h

theorem wilson_same_class (r : ℂ) (c : Fin 3) (v w : ParticleSubstrate.TypedModes.Mode c) :
 typedWilson r ⟨c,v⟩ ⟨c,w⟩=
   ParticleSubstrate.TypedModes.onSites c ((-(r/2)) • E8Action.WallCoin.beta8) v w := by
 simp [typedWilson]

def typedLinks (j : Fin 3) : Matrix TypedFamily TypedFamily ℂ :=
 blockDiagonal' fun c=>ParticleSubstrate.TypedModes.onSites c (E8Action.SplitUpdate.coefficient j)

theorem link_cross_class_zero (j : Fin 3) {c d : Fin 3} (h : c≠d)
 (v : ParticleSubstrate.TypedModes.Mode c) (w : ParticleSubstrate.TypedModes.Mode d) :
 typedLinks j ⟨c,v⟩ ⟨d,w⟩=0 := blockDiagonal'_apply_ne _ v w h

theorem link_same_class (j c : Fin 3) (v w : ParticleSubstrate.TypedModes.Mode c) :
 typedLinks j ⟨c,v⟩ ⟨c,w⟩=ParticleSubstrate.TypedModes.onSites c (E8Action.SplitUpdate.coefficient j) v w := by
 simp [typedLinks]

/-- The geometric lepton-axis sign flip is not a symmetry of the fixed beta word. -/
theorem lepton_flip_beta_obstruction :
    E8Substrate.ChannelSymmetry.flip
      (CarrierWeyl.realMatrix 0 *ᵥ (![1,1,1,1] : Fin 4 → ℤ)) ≠
      CarrierWeyl.realMatrix 0 *ᵥ
        E8Substrate.ChannelSymmetry.flip (![1,1,1,1] : Fin 4 → ℤ) := by
  decide +kernel

/-- Exact generation conservation leaves no inter-generation pair coupling.
With an additional exchange symmetry, the two diagonal values must agree. -/
theorem conserved_symmetric_form (H : Matrix (Fin 3) (Fin 3) ℂ)
    (hgen : ∀ i j, i ≠ j → H i j = 0)
    (hswap : ∀ i j, H (Equiv.swap 1 2 i) (Equiv.swap 1 2 j) = H i j) :
    H = diagonal ![H 0 0, H 1 1, H 1 1] := by
  have hd : H 2 2 = H 1 1 := by simpa using hswap 1 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

end ParticleAction.TrialityWalk
