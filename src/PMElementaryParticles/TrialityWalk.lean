import PMElementaryParticles.FullGenerationOrbits
import PMKAutomaton.AlignedAmplitude
import PMKAutomaton.ClockPhaseSymmetry
import PMAction.CarrierFlip
import PMAction.ClassAdmission
import PMAction.GenerationWalls

/-!
# Triality, retained axes and the existing amplitude flip

There are three different indices. Carrier c labels one D4 minimal-vector
class. GenerationEncoding.PacketCarriers g contains the two classes other
than g. EP generation g is a nonzero aligned E8 glue key. Identifying these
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
Neither statement identifies the classes with physical EP generations.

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

Flavour is read only. GenerationLink uses an omitted-class index and its
residual exchange is 1 with 2. ReferenceFlavour.reference_z2_balance assumes
that exchange on a unique least-cost reference; mu_tau_column also assumes
the charged-lepton basis identification. EP placed channels omit native
classes in order (2,0,1). Under that common
class transport the raw clock exchange is 0 with 1 on omitted classes,
whereas the flavour reference uses 1 with 2. An identity of bare Fin 3
indices hides this difference. No physical mu-tau energy map is proved.
-/
noncomputable section
namespace PMElementaryParticles.TrialityWalk
open Matrix PMAction PMAction.CarrierEvents
open PMKAutomaton.ClockRing PMKAutomaton.ClockAlignment PMKAutomaton.ClockSymmetry
open PMElementaryParticles.ChannelPlacement

/-- The existing lepton-axis direction, embedded in the aligned internal factor. -/
def referenceWeight : V := sector1Embed (d4FromEps ![2,0,0,0])

theorem clock_internal_coordinates :
    internalProjection PMSubstrate.ClockPlane.cu =
      sector1Embed (d4FromEps ![1,-1,-1,-1]) := by decide +kernel

theorem internal_classes :
    PMSubstrate.Channels.glueClass (![2,0,0,0] : Fin 4 → ℤ) = 1 ∧
    PMSubstrate.Channels.glueClass (![1,-1,-1,-1] : Fin 4 → ℤ) = 3 ∧
    internalClass referenceWeight = (1,0) ∧
    internalClass (internalProjection PMSubstrate.ClockPlane.cu) = (0,1) := by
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
      (Equiv.congr_fun h (⟨(1,0), by decide⟩ : NonzeroKey))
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
    (GluedExcursions.generationAt 1).val = internalClass referenceWeight ∧
    (GluedExcursions.generationAt 2).val ≠ internalClass referenceWeight := by
  decide +kernel

theorem key_index_table :
    (GluedExcursions.generationAt 0).val = (0,1) ∧
    (GluedExcursions.generationAt 1).val = (1,0) ∧
    (GluedExcursions.generationAt 2).val = (1,1) ∧
    (∀ g : Fin 3, FullGenerationOrbits.swapIndex g = Equiv.swap 1 2 g) := by
  decide +kernel

/-- Omitted-class packets, not a carrier of the named class. -/
theorem packet_class_table :
    GenerationEncoding.occupiedClasses 0 = {1,2} ∧
    GenerationEncoding.occupiedClasses 1 = {0,2} ∧
    GenerationEncoding.occupiedClasses 2 = {0,1} := by decide +kernel

/-- Native minimal-vector classes occupied by the existing placed channels. -/
def placedCarrierClasses (g : Fin 3) : Finset ℕ :=
  Finset.univ.image fun c : PMConstants.PacketGaugeActions.Channels =>
    PMSubstrate.Channels.glueClass (EPLabelGen.channelCoordGen g c)

theorem placed_class_table :
    placedCarrierClasses 0 = {1,2} ∧ placedCarrierClasses 1 = {2,3} ∧
    placedCarrierClasses 2 = {1,3} := by decide +kernel

/-- The omitted native class read from that table, not a particle assignment. -/
def placedOmittedIndex (g : Fin 3) : Fin 3 := g - 1

theorem placed_omission : ∀ g : Fin 3,
    (GenerationEncoding.occupiedClasses (placedOmittedIndex g)).image classLabel =
      placedCarrierClasses g := by decide +kernel

/-- The class-content map is forced by the placed sets, not a row-name choice. -/
theorem placed_omission_unique : ∀ g o : Fin 3,
    (GenerationEncoding.occupiedClasses o).image classLabel = placedCarrierClasses g ↔
      o = placedOmittedIndex g := by decide +kernel

theorem placed_omission_table :
    placedOmittedIndex 0 = 2 ∧ placedOmittedIndex 1 = 0 ∧ placedOmittedIndex 2 = 1 := by
  decide +kernel

/-- The raw clock exchange fixes native omitted class 2, not class 0. -/
theorem clock_exchange_transport : ∀ g : Fin 3,
    placedOmittedIndex (FullGenerationOrbits.swapIndex g) =
      Equiv.swap 0 1 (placedOmittedIndex g) := by decide +kernel

/-- The omitted-class exchange used by the flavour reference pulls back to 0 with 2. -/
theorem reference_exchange_transport : ∀ g : Fin 3,
    placedOmittedIndex (Equiv.swap 0 2 g) =
      Equiv.swap 1 2 (placedOmittedIndex g) := by decide +kernel

/-- The full scalar clock reading already distinguishes the two spinor keys.
Negating the time reading does not change silence. This is not a turn rate. -/
theorem silent_root_counts : ∀ g : Fin 3,
    ((rootsOfKey (GluedExcursions.generationAt g).val).filter
      fun r => clockReading r = 0).length = (![2,8,0] : Fin 3 → ℕ) g := by
  decide +kernel

/-- The native beta entry is one permutation entry within the same class. -/
theorem beta_entry (c : Fin 3) (v w : Carrier c) :
    CarrierVacuumSector.beta c v w =
      if CarrierWeyl.lookup c 0 v = w then 1 else 0 := by
  simp [CarrierVacuumSector.beta, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem beta_fixed_counts : ∀ c : Fin 3,
    ((Finset.univ : Finset (Carrier c)).filter
      fun v => CarrierWeyl.lookup c 0 v = v).card = (![0,4,0] : Fin 3 → ℕ) c := by
  decide +kernel

/-- Display all three existing native flips in one matrix; no new coupling is added. -/
def nativeWilson (r : ℂ) : Matrix GenerationEncoding.Native GenerationEncoding.Native ℂ :=
  blockDiagonal' fun c => (-(r/2)) • CarrierVacuumSector.beta c

theorem wilson_cross_class_zero (r : ℂ) {c d : Fin 3} (h : c ≠ d)
    (v : Carrier c) (w : Carrier d) : nativeWilson r ⟨c,v⟩ ⟨d,w⟩ = 0 :=
  blockDiagonal'_apply_ne _ v w h

theorem wilson_same_class (r : ℂ) (c : Fin 3) (v w : Carrier c) :
    nativeWilson r ⟨c,v⟩ ⟨c,w⟩ =
      if CarrierWeyl.lookup c 0 v = w then -(r/2) else 0 := by
  by_cases h : CarrierWeyl.lookup c 0 v = w <;>
    simp [nativeWilson, beta_entry, smul_eq_mul, h]

def nativeLinks (p : ℝ) (j : Fin 3) :
    Matrix GenerationEncoding.Native GenerationEncoding.Native ℂ :=
  blockDiagonal' fun c => (1/2 : ℂ) • CarrierVacuumSector.beta c +
    (Complex.I/2) • CarrierVacuumSector.alpha c p j

theorem link_cross_class_zero (p : ℝ) (j : Fin 3) {c d : Fin 3} (h : c ≠ d)
    (v : Carrier c) (w : Carrier d) : nativeLinks p j ⟨c,v⟩ ⟨d,w⟩ = 0 :=
  blockDiagonal'_apply_ne _ v w h

theorem link_same_class (p : ℝ) (j c : Fin 3) (v w : Carrier c) :
    nativeLinks p j ⟨c,v⟩ ⟨c,w⟩ =
      (1/2 : ℂ) * (if CarrierWeyl.lookup c 0 v = w then 1 else 0) +
        (Complex.I/2) * CarrierVacuumSector.alpha c p j v w := by
  simp [nativeLinks, beta_entry, smul_eq_mul]

/-- Two link directions use real root-word permutation entries. -/
theorem alpha_real_entries (c : Fin 3) (p : ℝ) (v w : Carrier c) :
    CarrierVacuumSector.alpha c p 0 v w =
      (if CarrierWeyl.lookup c 2 v = w then 1 else 0) ∧
    CarrierVacuumSector.alpha c p 2 v w =
      (if CarrierWeyl.lookup c 3 v = w then 1 else 0) := by
  simp [CarrierVacuumSector.alpha, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- The remaining direction uses the existing within-class coherent phase. -/
theorem alpha_phase_entry (c : Fin 3) (p : ℝ) (v w : Carrier c) :
    CarrierVacuumSector.alpha c p 1 v w =
      ∑ u, OddCarrierPhase.phaseI c p v u *
        (if CarrierWeyl.lookup c 4 u = w then 1 else 0) := by
  simp [CarrierVacuumSector.alpha, OddCarrierPhase.alpha1, Matrix.mul_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- Every odd-sector Wilson flip has the same coordinate matrix, at supplied r. -/
theorem wilson_odd_restriction (r : ℂ) (c : Fin 3) :
    ((-(r/2)) • CarrierVacuumSector.beta c) * CarrierParity.embedding c =
      CarrierParity.embedding c * CarrierFlip.flip r := by
  rw [Matrix.smul_mul, CarrierVacuumSector.beta_intertwining,
    CarrierFlip.flip, Matrix.mul_smul]

/-- The full eight-label root permutation has the same beta after odd readout. -/
theorem beta_odd_readout (c : Fin 3) :
    (CarrierParity.embedding c)ᴴ * CarrierVacuumSector.beta c *
      CarrierParity.embedding c = ConcreteFermion.beta := by
  rw [Matrix.mul_assoc, CarrierVacuumSector.beta_intertwining,
    ← Matrix.mul_assoc, CarrierParity.isometry, one_mul]

/-- The link readout is independent of carrier class, at the supplied phase input. -/
theorem link_odd_readout (c : Fin 3) (p : ℝ) (hp : 0 < p) (hp1 : p < 1/2)
    (j : Fin 3) :
    (CarrierParity.embedding c)ᴴ *
      ((1/2 : ℂ) • CarrierVacuumSector.beta c +
        (Complex.I/2) • CarrierVacuumSector.alpha c p j) *
      CarrierParity.embedding c = LocalUnitary.coefficient j := by
  rw [Matrix.mul_assoc, PMKAutomaton.AlignedAmplitude.native_coefficient_intertwining c p hp hp1 j,
    ← Matrix.mul_assoc, CarrierParity.isometry, one_mul]

/-- The geometric lepton-axis sign flip is not a symmetry of the fixed beta word. -/
theorem lepton_flip_beta_obstruction :
    PMSubstrate.ChannelSymmetry.flip
      (CarrierWeyl.realMatrix 0 *ᵥ (![1,1,1,1] : Fin 4 → ℤ)) ≠
      CarrierWeyl.realMatrix 0 *ᵥ
        PMSubstrate.ChannelSymmetry.flip (![1,1,1,1] : Fin 4 → ℤ) := by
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

end PMElementaryParticles.TrialityWalk
