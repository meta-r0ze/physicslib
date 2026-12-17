import ParticleSubstrate.VertexTicks
import E8Constants.ReferenceLink
import ParticleSubstrate.SubstrateSchedule
import E8Constants.CarrierActions
import PersistenceMechanics.ReversibleEncoding
import E8Action.WallCoin
import ParticleSubstrate.TypedModes
import E8Action.Execution.ModeRecord
import E8Action.Execution.RestProtocol
import E8Action.Execution.MovingRecord
import ParticleSubstrate.WilsonRoots
import ParticleSubstrate.RestReversal
import E8Action.WallChiralCurrent

/-!
# Bridge (b): a record carries an internal label

A record's mass is ParticleConstants's row and its update acts on its own sites (the walls; E8Action
`Execution.ModeRecord`). The walk's labels sit in a separate factor: `TypedModes` puts a mode in
`Sites × Generation × InternalCarrier c`, and the internal carrier carries species and charge
(`species`, `chargeOperator`, `charge_of_type`). A label is a joint eigenvalue of an operator that
commutes with the record's update. So the bridge for the internal labels is the lift `A ⊗ 1`
(`TypedModes.liftInternal`):

* `lifted_mode`: the lifted update turns a labelled record by the record's own phase. The labelled
  record is an eigenmode with the same energy, so its tick, lines and persistence are the record's
  (`ModeRecord.tick_forced`, `single_line_iff`, `RayPersistence.persists_iff_single_energy`).
* `lifted_charge`: with an internal basis label of species `t`, the record carries charge
  `typeCharge t` (`u 2/3`, `d -1/3`, `n 0`, `e -1`; `TypedModes.charge_table`).
* `charge_conserved`, `species_conserved`: the lifted update commutes with the charge and every
  species projector (`TypedModes.lift_commutes`), so the label is kept at every tick.
* `record_labels`: the three together, for a record on an eigenmode.
* `rest_record_labels`: the record at rest (`RestProtocol.restMode`, on the same eight-component
  `Sites` as `TypedModes`) placed in the typed-mode space `Mode c` with a generation label `g` and an
  internal label `w`: one tick returns it to itself up to its phase, so both labels are kept, and it
  carries charge `typeCharge t`. A labelled record returns to itself every tick, so every label it
  carries is kept, internal or not.
* Spin (`rest_spin`): the spin generators act the same on both walls (`siteSpin`, `(1/2) σ_k` on each
  wall's two-component blocks). The rest Hamiltonian commutes with all three (`Hw_spin`; it reduces
  to `beta` and `gamma` commuting with them, `beta_spin`, `gamma_spin`), and `restMode` has
  `S_z = +1/2`. So the record at rest carries a definite, conserved spin `1/2`. `spin_casimir`:
  `S^2 = 3/4` on all of `Sites`, so the spin is `j = 1/2` (the finite little group of
  `ParticleAction.CatalogueSpin` could not fix `j`; the continuous generators do).
* The moving record on `Sites` (`moving_on_sites`): with momentum along `z` (`sin kappa = epsilon`)
  and the mass coupling `massLink m` (a `beta`-graded wall swap: it joins wall 1's `Gamma = +1`
  component to wall 2's `Gamma = -1` one, a chirality flip), the pair `(wall 1, e0)`, `(wall 2, e2)` is
  invariant and the Hamiltonian acts on it exactly as `MovingRecord.recordGenerator epsilon m`. So
  `lightRecord` is a record on `Sites` (`moving_record_on_sites`: its mode is an eigenmode there with
  the same energy), both components have `S_z = +1/2`, and the RecordLabels lift applies.
* Generation (`onSites_keeps_generation`): every operator on the sites alone (the rest and moving
  Hamiltonians, the mass coupling) keeps the generation label; only an operator on the generation
  factor (a glue step: ParticleTransfer's Map) changes it. So the mass coupling, the single wall crossing,
  is not a generation transport: it reverses the orientation and keeps the label
  (`E8Action.GenerationOrientation.swap_keeps_label`); `single_crossing_unequal` concerns
  `GenerationWalls`' index, whose orientation is frozen.
* Electric charge (`onSites_keeps_charge`): the same for the internal charge, so the mass coupling
  conserves it. Hypercharge needs the scalar doublet's transport (E8Constants, the link transport
  form).
* The walk (`rest_record_from_wilson`): the Wilson-root Hamiltonian at rest is the domain-wall
  Hamiltonian with detuning `W - m0` on both walls (`WilsonRoots.hamiltonian_rest`); the record's
  rest Hamiltonian `Hw (W - m0) 0` is it with the reference wall's detuning removed, which
  `ReferenceDetuning.stationary_iff` forces when the reference persists stationary. The
  Wilson-root Hamiltonian is on-site (`TypedModes.wilsonHamiltonian`), so it keeps charge and
  generation (`onSites_keeps_charge`, `onSites_keeps_generation`).
* The wall link (`onsite_is_domain_link`): the Wilson-root Hamiltonian's on-site term is the directed
  domain-wall link plus its adjoint plus the `beta` detuning. So the wall hop is on-site, not a root
  link, and `WallBridge.directed_not_root_seed` (it cannot be a covariant root link) does not
  obstruct it.
* The sixteen channels (`sixteen_channels`): the 8 internal carriers on the 2 walls. One wall reads
  the left types (`Q` 6, `L` 2), the other the right types (`u` 3, `d` 3, `e` 1, `n` 1)
  (`E8Constants.CarrierRepresentation.multiplicities_from_carriers`). A moving record occupies both
  walls, joined by `massLink` (`moving_on_sites`), so each massive fermion is one record spanning a
  left and a right channel: a generation is 8 records.
* Walls and sectors (`light_wall_type`, `hop_hypercharge`, `hop_electric`). Reading (PM-2
  `4_cap_map_dirac.tex`: "the two sectors as two slices of a Wilson/domain-wall Hamiltonian"): on the
  light sector the walls are the two D4 sectors. Wall 1 carries `Gamma = +1` and wall 2
  `Gamma = -1` (`WallDrives.rest_zero_modes`). Which wall reads the left types is not a choice: the
  charged current acts on the left types, and on the zero kernel its projector `(1 - Gamma)/2` is
  wall 2 (`WallChiralCurrent.kernel_projector`). So wall 2 reads the left types and wall 1 the right
  types. On full `Sites` the left label is chirality, not the wall (`chiral_split`, below).
  Then `massLink` moves a carrier `v` from `leftType v` to `rightType v`: its hypercharge changes by
  the link's charge, `+1` for a positive carrier and `-1` otherwise (`hop_hypercharge`; the scalar
  doublet and its conjugate, `SectorLinks.standard_links`), and its electric charge is kept, with
  `T_3 = +-1/2` on the left wall and `0` on the right (`hop_electric`). The coupling's strength is
  the row (ParticleConstants), not an input.
* Left label on full `Sites` (`chiral_split`, `kinetic_keeps_left`, `flip_moves_left`). The left
  label is the charged-current projector `(1 - Gamma)/2` on all of `Sites`. The Hamiltonian splits
  into the kinetic part (`sin k_j alpha_j` on each wall), which keeps it, and the `beta` part
  (detunings and wall hop, `Hw`), which moves the left label to the right one. So every change of
  the left/right type is a `beta` term, and each carries the link's hypercharge (`hop_hypercharge`).
  On the zero kernel the left label is wall 2; off it a mode carries both.
* Reversal (`reversal_hw`, `reversal_update`, `reversed_record_phase`). The graded reversal
  (`SpinRootFamily.reversalMatrix`, the one that exchanges the outer walls, `RestReversal`) maps the
  record's Hamiltonian `Hw a b` to `-Hw b a`. So it maps the record's update at `tau` to the update
  with the walls' detunings exchanged at `-tau`: reversal is wall exchange and time reversal together.
  The record at rest (detuning on the reference wall only) goes to a mode with energy `-E` on the
  other wall's detuning, phase `exp(+i E tau)`. With equal detunings it is the record's own update run
  backward. The wall family's rest phase rate is the Wilson scalar `W`, the scalar part of the
  record's detuning `W - m0`; the energy adds the wall hop, `E^2 = (W - m0)^2 + 1`
  (`wall_rate_is_detuning`).
* `catalogue_records`: every right species `t` (`u`, `d`, `n`, `e`) in every generation `g` has a
  labelled record at rest: an eigenmode with the record's energy, charge `typeCharge t`, spin
  `S_z = +1/2` on its sites. The conserved species are the internal right-species refinement
  (`TypedModes`: wall-dependent `Q/L` labels change under a wall hop, the refinement does not).

Which label is occupied is not selected here: the creating transition's carry sets it, with
conservation at the vertex (ParticleAction, joint Q/B/L). Labels that live on the walls (the wall-dependent
`Q/L/u/d/nu/e` species before refinement; `TypedModes`) and the generation (the address; glue
steps change it, ParticleTransfer) are not internal labels and are not covered by this lift.
-/

noncomputable section
namespace ParticleSubstrate.RecordLabels
open Matrix ParticleSubstrate.TypedModes E8Action E8Constants
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The lifted update turns a labelled record by the record's own phase.** -/
theorem lifted_mode (c : Fin 3) (H : Matrix X X ℂ) (v : X → ℂ) (E τ : ℝ)
    (hv : H *ᵥ v = (E : ℂ) • v) (χ : InternalCarrier c → ℂ) :
    liftInternal c (E8Action.Execution.ModeRecord.modeUpdate H τ) *ᵥ tensor v χ =
      Complex.exp (((-(E * τ) : ℝ) : ℂ) * Complex.I) • tensor v χ := by
  unfold liftInternal
  rw [tensor_action, E8Action.Execution.ModeRecord.modeUpdate_mode H v E τ hv, Matrix.one_mulVec]
  ext p
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  ring

/-- **A record with a label of species `t` carries charge `typeCharge t`.** -/
theorem lifted_charge (c : Fin 3) (t : RequirementTable.Ty) (v : X → ℂ) (w : InternalCarrier c)
    (hw : species c w = t) :
    ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) *ᵥ tensor v (Pi.single w 1) =
      (typeCharge t : ℂ) • tensor v (Pi.single w 1) := by
  rw [tensor_action, Matrix.one_mulVec, (basis_properties c t w hw).2]
  ext p
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Charge is conserved by the record's update.** -/
theorem charge_conserved (c : Fin 3) (H : Matrix X X ℂ) (τ : ℝ) :
    liftInternal c (E8Action.Execution.ModeRecord.modeUpdate H τ) *
        ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) =
      ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) *
        liftInternal c (E8Action.Execution.ModeRecord.modeUpdate H τ) :=
  lift_commutes c _ _

/-- **Species is conserved by the record's update.** -/
theorem species_conserved (c : Fin 3) (t : RequirementTable.Ty) (H : Matrix X X ℂ) (τ : ℝ) :
    liftInternal c (E8Action.Execution.ModeRecord.modeUpdate H τ) *
        ((1 : Matrix X X ℂ) ⊗ₖ typeProjector c t) =
      ((1 : Matrix X X ℂ) ⊗ₖ typeProjector c t) *
        liftInternal c (E8Action.Execution.ModeRecord.modeUpdate H τ) :=
  lift_commutes c _ _

/-- **A record carries an internal label.** A record on an eigenmode `v` of energy `E`, labelled by
an internal carrier `w` of species `t`: the lifted update turns it by the record's phase, it carries
charge `typeCharge t`, and the update keeps its charge and species. -/
theorem record_labels (c : Fin 3) (t : RequirementTable.Ty) (H : Matrix X X ℂ) (v : X → ℂ)
    (E τ : ℝ) (hv : H *ᵥ v = (E : ℂ) • v) (w : InternalCarrier c) (hw : species c w = t) :
    liftInternal c (E8Action.Execution.ModeRecord.modeUpdate H τ) *ᵥ tensor v (Pi.single w 1) =
        Complex.exp (((-(E * τ) : ℝ) : ℂ) * Complex.I) • tensor v (Pi.single w 1) ∧
      ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) *ᵥ tensor v (Pi.single w 1) =
        (typeCharge t : ℂ) • tensor v (Pi.single w 1) ∧
      liftInternal c (E8Action.Execution.ModeRecord.modeUpdate H τ) *
          ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) =
        ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) *
          liftInternal c (E8Action.Execution.ModeRecord.modeUpdate H τ) ∧
      liftInternal c (E8Action.Execution.ModeRecord.modeUpdate H τ) *
          ((1 : Matrix X X ℂ) ⊗ₖ typeProjector c t) =
        ((1 : Matrix X X ℂ) ⊗ₖ typeProjector c t) *
          liftInternal c (E8Action.Execution.ModeRecord.modeUpdate H τ) :=
  ⟨lifted_mode c H v E τ hv _, lifted_charge c t v w hw, charge_conserved c H τ,
    species_conserved c t H τ⟩

/-- **Every right species has a record label** (`TypedModes.type_nonempty`): an electron record
can carry charge `-1`, a neutrino record `0`. -/
theorem electron_label (c : Fin 3) (v : X → ℂ) :
    ∃ w : InternalCarrier c, species c w = .e ∧
      ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) *ᵥ tensor v (Pi.single w 1) =
        (-1 : ℂ) • tensor v (Pi.single w 1) := by
  obtain ⟨w, hw⟩ := type_nonempty c .e (Or.inr (Or.inr (Or.inr rfl)))
  refine ⟨w, hw, ?_⟩
  rw [lifted_charge c .e v w hw, charge_table.2.2.2]
  norm_num

/-- **The record at rest in the typed-mode space.** `restMode d` on `Sites`, generation `g`,
internal carrier `w` of species `t`: an eigenmode of the lifted rest Hamiltonian
(`ReferenceDetuning.Hw d 0 ⊗ 1` on `Sites × Generation`, `⊗ 1` on the internal factor) with the
record's energy, so it returns to itself up to its phase every tick and keeps both labels; its
charge is `typeCharge t`. -/
theorem rest_record_labels (c : Fin 3) (t : RequirementTable.Ty) (d τ : ℝ) (g : E8Substrate.Generation)
    (w : InternalCarrier c) (hw : species c w = t) :
    liftInternal c (E8Action.Execution.ModeRecord.modeUpdate
        (ReferenceDetuning.Hw d 0 ⊗ₖ (1 : Matrix E8Substrate.Generation E8Substrate.Generation ℂ)) τ) *ᵥ
        tensor (tensor (E8Action.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) =
      Complex.exp (((-(E8Action.Execution.RestProtocol.restEnergy d * τ) : ℝ) : ℂ) * Complex.I) •
        tensor (tensor (E8Action.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) ∧
    ((1 : Matrix External External ℂ) ⊗ₖ chargeOperator c) *ᵥ
        tensor (tensor (E8Action.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) =
      (typeCharge t : ℂ) •
        tensor (tensor (E8Action.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) := by
  have hv : (ReferenceDetuning.Hw d 0 ⊗ₖ (1 : Matrix E8Substrate.Generation E8Substrate.Generation ℂ)) *ᵥ
      tensor (E8Action.Execution.RestProtocol.restMode d) (Pi.single g 1) =
      ((E8Action.Execution.RestProtocol.restEnergy d : ℝ) : ℂ) •
        tensor (E8Action.Execution.RestProtocol.restMode d) (Pi.single g 1) := by
    rw [tensor_action, E8Action.Execution.RestProtocol.rest_mode, Matrix.one_mulVec]
    ext p
    simp only [tensor, Pi.smul_apply, smul_eq_mul]
    ring
  exact ⟨lifted_mode c _ _ _ τ hv _, lifted_charge c t _ w hw⟩

/-! ## Spin -/

open ConcreteFermion in
/-- The spin generators on one wall: `(1/2) σ_k` on each two-component block. -/
def spinGen : Fin 3 → Spin := ![
  !![0, 1/2, 0, 0; 1/2, 0, 0, 0; 0, 0, 0, 1/2; 0, 0, 1/2, 0],
  !![0, -Complex.I/2, 0, 0; Complex.I/2, 0, 0, 0; 0, 0, 0, -Complex.I/2; 0, 0, Complex.I/2, 0],
  !![1/2, 0, 0, 0; 0, -1/2, 0, 0; 0, 0, 1/2, 0; 0, 0, 0, -1/2]]

open ConcreteFermion in
/-- The spin generators on both walls. -/
def siteSpin (k : Fin 3) : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ :=
  fromBlocks (spinGen k) 0 0 (spinGen k)

open ConcreteFermion in
theorem beta_spin (k : Fin 3) : Commute beta (spinGen k) := by
  unfold Commute SemiconjBy
  fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [beta, spinGen, Matrix.mul_apply, Fin.sum_univ_four])

open ConcreteFermion in
theorem gamma_spin (k : Fin 3) : Commute gamma (spinGen k) := by
  unfold Commute SemiconjBy
  fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [gamma, spinGen, Matrix.mul_apply, Fin.sum_univ_four])

open ConcreteFermion in
/-- **The rest Hamiltonian commutes with spin.** -/
theorem Hw_spin (d : ℝ) (k : Fin 3) : Commute (ReferenceDetuning.Hw d 0) (siteSpin k) := by
  have hb := beta_spin k
  have hg := gamma_spin k
  have hp : Commute (DomainWallSpectrum.plus gamma) (spinGen k) := by
    unfold DomainWallSpectrum.plus
    exact ((Commute.one_left _).add_left hg).smul_left _
  have hm : Commute (DomainWallSpectrum.minus gamma) (spinGen k) := by
    unfold DomainWallSpectrum.minus
    exact ((Commute.one_left _).sub_left hg).smul_left _
  have hhop : Commute (DomainWallSpectrum.hop beta gamma) (spinGen k) := by
    unfold DomainWallSpectrum.hop
    exact (hb.mul_left hp).neg_left
  have hback : Commute (DomainWallSpectrum.back beta gamma) (spinGen k) := by
    unfold DomainWallSpectrum.back
    exact (hb.mul_left hm).neg_left
  unfold Commute SemiconjBy ReferenceDetuning.Hw siteSpin
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add, zero_smul, smul_zero, smul_mul_assoc,
    mul_smul_comm, hb.eq, hhop.eq, hback.eq]

open ConcreteFermion in
theorem spinGen_sq (k : Fin 3) : spinGen k * spinGen k = (1/4 : ℂ) • (1 : Spin) := by
  fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinGen, Matrix.mul_apply, Fin.sum_univ_four])
  all_goals (try ring_nf)
  all_goals (try simp [Complex.I_sq])
  all_goals (try ring_nf)

open ConcreteFermion in
theorem siteSpin_sq (k : Fin 3) :
    siteSpin k * siteSpin k = (1/4 : ℂ) • (1 : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ) := by
  unfold siteSpin
  rw [fromBlocks_multiply, spinGen_sq, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  simp

/-- **Spin one half.** `S^2 = 3/4` on `Sites`. -/
theorem spin_casimir :
    ∑ k, siteSpin k * siteSpin k =
      (3/4 : ℂ) • (1 : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ) := by
  rw [Fin.sum_univ_three, siteSpin_sq, siteSpin_sq, siteSpin_sq, ← add_smul, ← add_smul]
  norm_num

open ConcreteFermion in
/-- **The record at rest has `S_z = +1/2`**, and its spin is conserved. -/
theorem rest_spin (d : ℝ) :
    (∀ k, Commute (ReferenceDetuning.Hw d 0) (siteSpin k)) ∧
      siteSpin 2 *ᵥ E8Action.Execution.RestProtocol.restMode d =
        (1/2 : ℂ) • E8Action.Execution.RestProtocol.restMode d := by
  refine ⟨Hw_spin d, ?_⟩
  ext x
  rcases x with i | i <;> fin_cases i <;>
    simp [siteSpin, spinGen, E8Action.Execution.RestProtocol.restMode, fromBlocks, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Fintype.sum_sum_type]

/-! ## Catalogue entries as records -/

/-- **Every right species, in every generation, is a labelled record at rest.** -/
theorem catalogue_records (c : Fin 3) (t : RequirementTable.Ty) (ht : RightSpecies t) (d τ : ℝ)
    (g : E8Substrate.Generation) :
    ∃ w : InternalCarrier c, species c w = t ∧
      liftInternal c (E8Action.Execution.ModeRecord.modeUpdate
          (ReferenceDetuning.Hw d 0 ⊗ₖ (1 : Matrix E8Substrate.Generation E8Substrate.Generation ℂ)) τ) *ᵥ
          tensor (tensor (E8Action.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) =
        Complex.exp (((-(E8Action.Execution.RestProtocol.restEnergy d * τ) : ℝ) : ℂ) * Complex.I) •
          tensor (tensor (E8Action.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) ∧
      ((1 : Matrix External External ℂ) ⊗ₖ chargeOperator c) *ᵥ
          tensor (tensor (E8Action.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) =
        (typeCharge t : ℂ) •
          tensor (tensor (E8Action.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) ∧
      siteSpin 2 *ᵥ E8Action.Execution.RestProtocol.restMode d =
        (1/2 : ℂ) • E8Action.Execution.RestProtocol.restMode d := by
  obtain ⟨w, hw⟩ := type_nonempty c t ht
  obtain ⟨h1, h2⟩ := rest_record_labels c t d τ g w hw
  exact ⟨w, hw, h1, h2, (rest_spin d).2⟩

/-! ## The moving record on `Sites` -/

open ConcreteFermion in
/-- The mass coupling on `Sites`: a `beta`-graded wall swap of strength `m`. -/
def massLink (m : ℝ) : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ :=
  fromBlocks 0 ((m : ℂ) • beta) ((m : ℂ) • beta) 0

open ConcreteFermion in
/-- The moving Hamiltonian on `Sites`: the domain-wall Hamiltonian with momentum `kappa` along `z`
and no detuning, plus the mass coupling. -/
def movingHamiltonian (κ m : ℝ) : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ :=
  hamiltonian ![0, 0, κ] 0 + massLink m

/-- The two-wall pair inside `Sites`: wall 1's `e0`, wall 2's `e2`. -/
def pairEmbed (v : Fin 2 → ℂ) : ConcreteFermion.Sites → ℂ :=
  Sum.elim ![v 0, 0, 0, 0] ![0, 0, v 1, 0]

open ConcreteFermion in
/-- **The moving record is the moving Hamiltonian on the pair.** -/
theorem moving_on_sites (κ m : ℝ) (v : Fin 2 → ℂ) :
    movingHamiltonian κ m *ᵥ pairEmbed v =
      pairEmbed (E8Action.Execution.MovingRecord.recordGenerator (Real.sin κ) m *ᵥ v) := by
  ext x
  rcases x with i | i <;> fin_cases i <;>
    simp [movingHamiltonian, massLink, hamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.momentum,
      DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
      DomainWallSpectrum.minus, pairEmbed, E8Action.Execution.MovingRecord.recordGenerator,
      PersistenceMechanics.UnitaryPillars.generator, alpha, beta, gamma, fromBlocks, Matrix.mulVec,
      Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, Fintype.sum_sum_type, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.sub_apply, Complex.real_smul, Real.sin_zero]

/-- **The light record lives on `Sites`.** Its mode, embedded, is an eigenmode of the moving
Hamiltonian with the same energy, so it is a record there and the RecordLabels lift applies. -/
theorem moving_record_on_sites (κ m : ℝ) :
    movingHamiltonian κ m *ᵥ pairEmbed (E8Action.Execution.MovingRecord.lightMode (Real.sin κ) m) =
      ((E8Action.Execution.MovingRecord.lightEnergy (Real.sin κ) m : ℝ) : ℂ) •
        pairEmbed (E8Action.Execution.MovingRecord.lightMode (Real.sin κ) m) := by
  rw [moving_on_sites, E8Action.Execution.MovingRecord.light_mode]
  ext x
  rcases x with i | i <;> fin_cases i <;> simp [pairEmbed]

/-- **The moving pair has `S_z = +1/2`.** -/
theorem moving_spin (v : Fin 2 → ℂ) :
    siteSpin 2 *ᵥ pairEmbed v = (1/2 : ℂ) • pairEmbed v := by
  ext x
  rcases x with i | i <;> fin_cases i <;>
    simp [siteSpin, spinGen, pairEmbed, fromBlocks, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fintype.sum_sum_type]

/-! ## What an on-site operator keeps -/

/-- **An on-site operator keeps the generation label.** -/
theorem onSites_keeps_generation (c : Fin 3)
    (A : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ)
    (P : Matrix E8Substrate.Generation E8Substrate.Generation ℂ) :
    onSites c A * liftInternal c ((1 : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ) ⊗ₖ P) =
      liftInternal c ((1 : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ) ⊗ₖ P) * onSites c A := by
  unfold onSites liftInternal
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **An on-site operator keeps the internal charge.** -/
theorem onSites_keeps_charge (c : Fin 3) (A : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ) :
    onSites c A * ((1 : Matrix External External ℂ) ⊗ₖ chargeOperator c) =
      ((1 : Matrix External External ℂ) ⊗ₖ chargeOperator c) * onSites c A := by
  unfold onSites
  exact lift_commutes c _ _

/-! ## The walk and the record -/

open ConcreteFermion in
/-- **The record's rest Hamiltonian is the Wilson-root Hamiltonian at rest with the reference
wall's detuning removed.** -/
theorem rest_record_from_wilson (a : Fin 3 → ℝ) (m0 : ℝ) :
    ReferenceDetuning.Hw (WilsonRoots.W a - m0) 0 =
      WilsonRoots.rootHamiltonian a m0 0 -
        fromBlocks 0 0 0 ((WilsonRoots.W a - m0) • ConcreteFermion.beta) := by
  rw [WilsonRoots.root_hamiltonian_eq, WilsonRoots.hamiltonian_rest]
  unfold ReferenceDetuning.Hw DomainWallSpectrum.H
  ext (i | i) (j | j) <;> simp [Matrix.sub_apply]

/-- **The wall hop is the on-site term.** The Wilson-root Hamiltonian's on-site term is the directed
domain-wall link plus its adjoint, plus the detuning `-m0 beta8`. -/
theorem onsite_is_domain_link (m0 : ℝ) :
    WilsonRoots.onsite m0 =
      WallRest.domainLink + WallRest.domainLinkᴴ + ((-m0 : ℝ) : ℂ) • WallCoin.beta8 := by
  have h := WallRest.directed_generator 1 (-m0) one_ne_zero
  simp only [one_smul, div_one, Complex.ofReal_one] at h
  rw [h]
  unfold WilsonRoots.onsite DomainWallSpectrum.H
  congr 1 <;> simp

/-- **Sixteen channels: 8 carriers on 2 walls**, with the left and right multiplicities. -/
theorem sixteen_channels :
    Fintype.card (Bool × E8Constants.CarrierRepresentation.V) = 16 ∧
    (Finset.univ.filter fun v : E8Constants.CarrierRepresentation.V =>
        E8Constants.CarrierRepresentation.leftType v = .Q).card = 6 ∧
    (Finset.univ.filter fun v : E8Constants.CarrierRepresentation.V =>
        E8Constants.CarrierRepresentation.rightType v = .u).card = 3 ∧
    (Finset.univ.filter fun v : E8Constants.CarrierRepresentation.V =>
        E8Constants.CarrierRepresentation.rightType v = .d).card = 3 ∧
    (Finset.univ.filter fun v : E8Constants.CarrierRepresentation.V =>
        E8Constants.CarrierRepresentation.leftType v = .L).card = 2 ∧
    (Finset.univ.filter fun v : E8Constants.CarrierRepresentation.V =>
        E8Constants.CarrierRepresentation.rightType v = .e).card = 1 ∧
    (Finset.univ.filter fun v : E8Constants.CarrierRepresentation.V =>
        E8Constants.CarrierRepresentation.rightType v = .n).card = 1 :=
  ⟨by decide +kernel, E8Constants.CarrierRepresentation.multiplicities_from_carriers⟩

/-! ## Walls as sectors on the light pair -/

/-- The type a carrier reads on a light wall: the left type on the charged-current wall
(`false`; wall 2, `WallChiralCurrent.kernel_projector`), the right type on the other (`true`). -/
def lightWallType (w : Bool) (v : E8Constants.CarrierRepresentation.V) : RequirementTable.Ty :=
  if w then E8Constants.CarrierRepresentation.rightType v else E8Constants.CarrierRepresentation.leftType v

/-- The weak isospin a carrier carries on a light wall: `+-1/2` on the left wall, `0` on the right. -/
def lightWallIsospin (w : Bool) (v : E8Constants.CarrierRepresentation.V) : ℚ :=
  if w then 0 else if E8Constants.CarrierRepresentation.positive v then 1/2 else -1/2

/-- The wall swap reads the left type on one wall and the right type on the other. -/
theorem light_wall_type (v : E8Constants.CarrierRepresentation.V) :
    lightWallType false v = E8Constants.CarrierRepresentation.leftType v ∧
      lightWallType true v = E8Constants.CarrierRepresentation.rightType v := ⟨rfl, rfl⟩

/-- **The hop carries the link's hypercharge**: `+1` for a positive carrier, `-1` otherwise. -/
theorem hop_hypercharge : ∀ v : E8Constants.CarrierRepresentation.V,
    RequirementTable.packetHypercharge E8Constants.CarrierRepresentation.carrierStandard
        (lightWallType true v) -
      RequirementTable.packetHypercharge E8Constants.CarrierRepresentation.carrierStandard
        (lightWallType false v) =
      if E8Constants.CarrierRepresentation.positive v then 1 else -1 := by
  decide +kernel

/-- On the light pair a passive read of the current left-wall component
already recovers the signed wall difference. A reversible carrier update
may change its sign. No second stored copy is needed for this value. -/
theorem hop_from_left (v : CarrierRepresentation.V) :
    RequirementTable.packetHypercharge CarrierRepresentation.carrierStandard
        (lightWallType true v) -
      RequirementTable.packetHypercharge CarrierRepresentation.carrierStandard
        (lightWallType false v) = 2 * lightWallIsospin false v := by
  rw [hop_hypercharge]
  cases h : CarrierRepresentation.positive v <;> norm_num [lightWallIsospin, h]

/-- A retained comparison can be read across arbitrary refreshes exactly
while the sign agrees. This tests the carrier label, not the independent
discrepancy of a disturbed wall. -/
theorem retained_hop_iff (v w : CarrierRepresentation.V) :
    2 * lightWallIsospin false v =
      RequirementTable.packetHypercharge CarrierRepresentation.carrierStandard
        (lightWallType true w) -
      RequirementTable.packetHypercharge CarrierRepresentation.carrierStandard
        (lightWallType false w) ↔
    CarrierRepresentation.positive v = CarrierRepresentation.positive w := by
  rw [← hop_from_left v, hop_hypercharge, hop_hypercharge]
  cases CarrierRepresentation.positive v <;> cases CarrierRepresentation.positive w <;> norm_num

/-- In contrast, even one independently variable discrepancy at fixed
carrier requires two distinguishable metadata states for reversible
retention. A pre-existing free bit could supply them. -/
theorem independent_wall_bit {M : Type*} [Fintype M]
    (store : CarrierRepresentation.V × Bool → M)
    (h : Function.Injective (PersistenceMechanics.ReversibleEncoding.encode Prod.fst store))
    (v : CarrierRepresentation.V) : 2 ≤ Fintype.card M := by
  have hi : Function.Injective (fun b => store (v,b)) := by
    intro b c he
    exact congrArg Prod.snd (h (show
      PersistenceMechanics.ReversibleEncoding.encode Prod.fst store (v,b) =
      PersistenceMechanics.ReversibleEncoding.encode Prod.fst store (v,c) from Prod.ext rfl he))
  simpa using Fintype.card_le_of_injective _ hi

/-- **The hop keeps electric charge**, `Q = T_3 + Y/2`, on both walls. -/
theorem hop_electric : ∀ v : E8Constants.CarrierRepresentation.V,
    lightWallIsospin false v +
        RequirementTable.packetHypercharge E8Constants.CarrierRepresentation.carrierStandard
          (lightWallType false v) / 2 =
      lightWallIsospin true v +
        RequirementTable.packetHypercharge E8Constants.CarrierRepresentation.carrierStandard
          (lightWallType true v) / 2 := by
  decide +kernel

/-! ### Reversal of a record -/

open ConcreteFermion in
private theorem plus_gamma : DomainWallSpectrum.plus gamma = !![1,0,0,0; 0,1,0,0; 0,0,0,0; 0,0,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [DomainWallSpectrum.plus, gamma, Matrix.one_apply]

open ConcreteFermion in
private theorem minus_gamma : DomainWallSpectrum.minus gamma = !![0,0,0,0; 0,0,0,0; 0,0,1,0; 0,0,0,1] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [DomainWallSpectrum.minus, gamma, Matrix.one_apply]

open ConcreteFermion in
private theorem hop_eq : DomainWallSpectrum.hop beta gamma = !![0,0,0,0; 0,0,0,0; -1,0,0,0; 0,-1,0,0] := by
  rw [DomainWallSpectrum.hop, plus_gamma]
  ext i j; fin_cases i <;> fin_cases j <;> simp [beta]

open ConcreteFermion in
private theorem back_eq : DomainWallSpectrum.back beta gamma = !![0,0,-1,0; 0,0,0,-1; 0,0,0,0; 0,0,0,0] := by
  rw [DomainWallSpectrum.back, minus_gamma]
  ext i j; fin_cases i <;> fin_cases j <;> simp [beta]

open ConcreteFermion in
private theorem reversal_eq : PinAction.reversal =
    !![0,0,-Complex.I,0; 0,0,0,-Complex.I; Complex.I,0,0,0; 0,Complex.I,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PinAction.reversal, beta, gamma]

open ConcreteFermion in
private theorem rev_back : PinAction.reversal * DomainWallSpectrum.back beta gamma =
    -(DomainWallSpectrum.hop beta gamma * PinAction.reversal) := by
  rw [reversal_eq, hop_eq, back_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

open ConcreteFermion in
private theorem rev_hop : PinAction.reversal * DomainWallSpectrum.hop beta gamma =
    -(DomainWallSpectrum.back beta gamma * PinAction.reversal) := by
  rw [reversal_eq, hop_eq, back_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem reversal_sq : SpinRootFamily.reversalMatrix * SpinRootFamily.reversalMatrix = 1 := by
  change fromBlocks 0 PinAction.reversal PinAction.reversal 0 *
    fromBlocks 0 PinAction.reversal PinAction.reversal 0 = 1
  rw [fromBlocks_multiply, ← fromBlocks_one]
  simp [PinAction.reversal_relations.2.1]

open ConcreteFermion in
/-- **Reversal exchanges the walls' detunings and flips the sign of the record's Hamiltonian.** -/
theorem reversal_hw (a b : ℝ) :
    SpinRootFamily.reversalMatrix * ReferenceDetuning.Hw a b =
      -(ReferenceDetuning.Hw b a * SpinRootFamily.reversalMatrix) := by
  change fromBlocks 0 PinAction.reversal PinAction.reversal 0 *
      fromBlocks (a • beta) (DomainWallSpectrum.hop beta gamma) (DomainWallSpectrum.back beta gamma)
        (b • beta) =
    -(fromBlocks (b • beta) (DomainWallSpectrum.hop beta gamma) (DomainWallSpectrum.back beta gamma)
        (a • beta) * fromBlocks 0 PinAction.reversal PinAction.reversal 0)
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> simp [PinAction.reversal_relations.2.2.1, rev_back, rev_hop]

/-- **Reversal of the record's update**: the update at `tau` goes to the update with the walls'
detunings exchanged at `-tau`. -/
theorem reversal_update (a b τ : ℝ) :
    SpinRootFamily.reversalMatrix * E8Action.Execution.ModeRecord.modeUpdate (ReferenceDetuning.Hw a b) τ =
      E8Action.Execution.ModeRecord.modeUpdate (ReferenceDetuning.Hw b a) (-τ) *
        SpinRootFamily.reversalMatrix := by
  have hRR := reversal_sq
  have hc := Matrix.exp_units_conj
    (⟨SpinRootFamily.reversalMatrix, SpinRootFamily.reversalMatrix, hRR, hRR⟩ :
      (SpinRootFamily.Mat)ˣ) ((-Complex.I * (τ : ℂ)) • ReferenceDetuning.Hw a b)
  simp only [Units.inv_mk, Units.val_mk] at hc
  have hconj : SpinRootFamily.reversalMatrix * ((-Complex.I * (τ : ℂ)) • ReferenceDetuning.Hw a b) *
      SpinRootFamily.reversalMatrix = (-Complex.I * ((-τ : ℝ) : ℂ)) • ReferenceDetuning.Hw b a := by
    rw [Matrix.mul_smul, Matrix.smul_mul, reversal_hw, Matrix.neg_mul, Matrix.mul_assoc, hRR,
      Matrix.mul_one, smul_neg, ← neg_smul]
    congr 1
    push_cast
    ring
  unfold E8Action.Execution.ModeRecord.modeUpdate
  rw [← hconj, hc, Matrix.mul_assoc _ SpinRootFamily.reversalMatrix SpinRootFamily.reversalMatrix,
    hRR, Matrix.mul_one]

/-- The reversed rest record is a mode of the exchanged Hamiltonian with energy `-E`. -/
theorem reversed_rest_mode (d : ℝ) :
    ReferenceDetuning.Hw 0 d *ᵥ (SpinRootFamily.reversalMatrix *ᵥ E8Action.Execution.RestProtocol.restMode d) =
      ((-E8Action.Execution.RestProtocol.restEnergy d : ℝ) : ℂ) •
        (SpinRootFamily.reversalMatrix *ᵥ E8Action.Execution.RestProtocol.restMode d) := by
  have h := congrArg (fun M => M *ᵥ E8Action.Execution.RestProtocol.restMode d) (reversal_hw d 0)
  simp only [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, E8Action.Execution.RestProtocol.rest_mode,
    Matrix.mulVec_smul] at h
  push_cast
  rw [neg_smul, h, neg_neg]

/-- **The reversed record's phase** runs backward: `exp(+i E tau)`. -/
theorem reversed_record_phase (d τ : ℝ) :
    E8Action.Execution.ModeRecord.modeUpdate (ReferenceDetuning.Hw 0 d) τ *ᵥ
        (SpinRootFamily.reversalMatrix *ᵥ E8Action.Execution.RestProtocol.restMode d) =
      Complex.exp (((E8Action.Execution.RestProtocol.restEnergy d * τ : ℝ) : ℂ) * Complex.I) •
        (SpinRootFamily.reversalMatrix *ᵥ E8Action.Execution.RestProtocol.restMode d) := by
  rw [E8Action.Execution.ModeRecord.modeUpdate_mode _ _ _ _ (reversed_rest_mode d)]
  congr 2
  push_cast
  ring

/-- **The wall family's rest rate is the record's Wilson scalar.** The rest phase rate of the wall
family (`RestReversal.wall_phase`) is `W` (`WilsonRoots.W`). The record's detuning is `W - m0`
(`rest_record_from_wilson`), and its energy is `E` with `E^2 = (W - m0)^2 + 1`: the rate is the
scalar part of the detuning, and the wall hop adds the `1`. -/
theorem wall_rate_is_detuning (a : Fin 3 → ℝ) (m0 : ℝ) :
    RestReversal.rateTotal a = WilsonRoots.W a ∧
    ReferenceDetuning.Hw (RestReversal.rateTotal a - m0) 0 *ᵥ
        E8Action.Execution.RestProtocol.restMode (RestReversal.rateTotal a - m0) =
      (E8Action.Execution.RestProtocol.restEnergy (RestReversal.rateTotal a - m0) : ℂ) •
        E8Action.Execution.RestProtocol.restMode (RestReversal.rateTotal a - m0) ∧
    E8Action.Execution.RestProtocol.restEnergy (RestReversal.rateTotal a - m0) ^ 2 =
      (RestReversal.rateTotal a - m0) ^ 2 + 1 :=
  ⟨rfl, E8Action.Execution.RestProtocol.rest_mode _, E8Action.Execution.RestProtocol.restEnergy_sq _⟩

/-! ### The left label on full `Sites` -/

open ConcreteFermion in
private theorem gamma_alpha (j : Fin 3) : gamma * alpha j = alpha j * gamma := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [gamma, alpha, Matrix.mul_apply, Fin.sum_univ_four]

open ConcreteFermion in
private theorem gamma_beta : gamma * beta = -(beta * gamma) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [gamma, beta, Matrix.mul_apply, Fin.sum_univ_four]

open ConcreteFermion in
private theorem gamma_hop : gamma * DomainWallSpectrum.hop beta gamma =
    -(DomainWallSpectrum.hop beta gamma * gamma) := by
  rw [hop_eq]
  ext a b; fin_cases a <;> fin_cases b <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]

open ConcreteFermion in
private theorem gamma_back : gamma * DomainWallSpectrum.back beta gamma =
    -(DomainWallSpectrum.back beta gamma * gamma) := by
  rw [back_eq]
  ext a b; fin_cases a <;> fin_cases b <;> simp [gamma, Matrix.mul_apply, Fin.sum_univ_four]

open ConcreteFermion in
/-- The kinetic part: `sin k_j alpha_j` on each wall. -/
def kineticPart (k : Fin 3 → ℝ) : SpinRootFamily.Mat :=
  fromBlocks (DomainWallSpectrum.momentum alpha k) 0 0 (DomainWallSpectrum.momentum alpha k)

/-- **The Hamiltonian splits** into the kinetic part and the `beta` part `Hw δ δ`. -/
theorem chiral_split (k : Fin 3 → ℝ) (δ : ℝ) :
    ConcreteFermion.hamiltonian k δ = kineticPart k + ReferenceDetuning.Hw δ δ := by
  unfold ConcreteFermion.hamiltonian DomainWallSpectrum.H kineticPart ReferenceDetuning.Hw
  rw [fromBlocks_add]
  simp

open ConcreteFermion in
theorem kinetic_chirality (k : Fin 3 → ℝ) :
    WallChiralCurrent.chirality * kineticPart k = kineticPart k * WallChiralCurrent.chirality := by
  have hm : gamma * DomainWallSpectrum.momentum alpha k =
      DomainWallSpectrum.momentum alpha k * gamma := by
    simp only [DomainWallSpectrum.momentum, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, gamma_alpha]
  unfold WallChiralCurrent.chirality kineticPart
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp [hm]

open ConcreteFermion in
theorem flip_chirality (a b : ℝ) :
    WallChiralCurrent.chirality * ReferenceDetuning.Hw a b =
      -(ReferenceDetuning.Hw a b * WallChiralCurrent.chirality) := by
  unfold WallChiralCurrent.chirality ReferenceDetuning.Hw
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> simp [gamma_beta, gamma_hop, gamma_back]

/-- **The kinetic part keeps the left label.** -/
theorem kinetic_keeps_left (k : Fin 3 → ℝ) :
    WallChiralCurrent.projector * kineticPart k = kineticPart k * WallChiralCurrent.projector := by
  simp only [WallChiralCurrent.projector, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, kinetic_chirality]

/-- **The `beta` part moves the left label to the right one.** -/
theorem flip_moves_left (a b : ℝ) :
    WallChiralCurrent.projector * ReferenceDetuning.Hw a b =
      ReferenceDetuning.Hw a b * (1 - WallChiralCurrent.projector) := by
  simp only [WallChiralCurrent.projector, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, flip_chirality]
  module

/-! ### The scalar coupling on full `Sites`

`massLink m` is the inter-wall hop weighted by `beta`, scaled by the strength `m`
(`massLink_scale`). On full `Sites` it is a `beta` term: it flips chirality and moves the left label
to the right one (`massLink_flips`, `massLink_moves_left`), so it carries the link's hypercharge
(`hop_hypercharge`) everywhere, not only on the light pair. With the left doublet's pair index, the
coupling is `phi` times the hop (`coupling`); transporting the left doublet by a pair transport `U`
(`E8Constants.WeakPair`) is transporting `phi` by `U` (`coupling_transport`). The strength `|phi|`
is the row (ParticleConstants). -/

theorem massLink_scale (m : ℝ) : massLink m = (m : ℂ) • massLink 1 := by
  unfold massLink
  rw [fromBlocks_smul]
  simp

open ConcreteFermion in
theorem massLink_flips (m : ℝ) :
    WallChiralCurrent.chirality * massLink m = -(massLink m * WallChiralCurrent.chirality) := by
  unfold WallChiralCurrent.chirality massLink
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> simp [gamma_beta]

/-- **The mass coupling moves the left label to the right one** on all of `Sites`. -/
theorem massLink_moves_left (m : ℝ) :
    WallChiralCurrent.projector * massLink m = massLink m * (1 - WallChiralCurrent.projector) := by
  simp only [WallChiralCurrent.projector, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, massLink_flips]
  module

/-- The coupling: the scalar `phi` (a pair vector) times the inter-wall hop, from the right singlet
to the left doublet. -/
def coupling (φ : Fin 2 → ℂ) :
    Matrix (Fin 2 × ConcreteFermion.Sites) (Fin 1 × ConcreteFermion.Sites) ℂ :=
  (Matrix.of fun i (_ : Fin 1) => φ i) ⊗ₖ massLink 1

/-- **The scalar's transport.** Transporting the left doublet by `U` is transporting `phi` by `U`. -/
theorem coupling_transport (U : Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 2 → ℂ) :
    (U ⊗ₖ (1 : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ)) * coupling φ =
      coupling (U *ᵥ φ) := by
  unfold coupling
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1

open SubstrateSchedule CarrierRepresentation

/-- The two banks of the carrier enumeration read the two vector
sectors of the chart. Traffic direction and code remain chart data. -/
def packetKey {o : Choice} (C : VectorChart o) : CarrierActions.Packet → Service :=
  Sum.elim (fun v => C.key (0,v)) (fun v => C.key (1,v))

/-- Table indices are zero based. In order the four booked channels
are νL, eL, eR, νR. The signs distinguish the two copies of L. -/
theorem lepton_channels {o : Choice} (C : VectorChart o) (p : CarrierActions.Packet) :
    (packetKey C p ∈ C.axisBooking ↔
      CarrierActions.index p ∈ ({12,13,14,15} : Finset (Fin 16))) ∧
    RequirementTable.ty (CarrierActions.index p) =
      Sum.elim (lightWallType false) (lightWallType true) p := by
  rw [CarrierActions.type_preserved]
  cases p with
  | inl v =>
    refine ⟨(C.booked 0 v).trans ?_, (light_wall_type v).1.symm⟩
    revert v
    decide +kernel
  | inr v =>
    refine ⟨(C.booked 1 v).trans ?_, (light_wall_type v).2.symm⟩
    revert v
    decide +kernel

/-- Every booked service has exactly one packet preimage. Together
with index_bijective this rules out aliases and surplus keys. -/
theorem booking_iff_unique {o : Choice} (C : VectorChart o) (j : Service) :
    j ∈ C.axisBooking ↔ ∃! p : CarrierActions.Packet,
      CarrierActions.index p ∈ ({12,13,14,15} : Finset (Fin 16)) ∧ packetKey C p = j := by
  have hi : Function.Injective (packetKey C) := by
    rintro (v | v) (w | w) h <;> simp [packetKey, C.inj.eq_iff] at h ⊢ <;> assumption
  constructor
  · intro hj
    obtain ⟨⟨s,v⟩, _, he⟩ := Finset.mem_image.mp hj
    obtain ⟨p, hp⟩ : ∃ p, packetKey C p = j := by
      fin_cases s
      · exact ⟨.inl v, he⟩
      · exact ⟨.inr v, he⟩
    exact ⟨p, ⟨(lepton_channels C p).1.mp (hp.symm ▸ hj), hp⟩,
      fun q hq => hi (hq.2.trans hp.symm)⟩
  · rintro ⟨p, ⟨hl, rfl⟩, _⟩
    exact (lepton_channels C p).1.mpr hl

/-- Every lepton channel has exactly one booked time in a refresh.
The sterile slot is included without assigning it a disturbance.
Conversely no other channel has a time in that booking. -/
theorem channel_visit_iff {o : Choice} (C : VectorChart o) (R : Refresh)
    (c : PacketGaugeActions.Channels) :
    let j := packetKey C (PacketGaugeActions.channelEquiv c)
    (∃! t : VertexTicks.ActiveTick R, VertexTicks.tickService R t = j ∧
      t.val ∈ bookedSlots R C.axisBooking) ↔
      PacketGaugeActions.channelIndex c ∈ ({12,13,14,15} : Finset (Fin 16)) := by
  intro j
  rw [← PacketGaugeActions.channelEquiv_index, ← (lepton_channels C _).1]
  constructor
  · rintro ⟨t, ⟨ht, hb⟩, _⟩
    obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hb
    have h : s = j := (R.label.symm_apply_eq.mpr (Subtype.ext he.symm)).symm.trans ht
    exact (congrArg (fun key => key ∈ C.axisBooking) h).mp hs
  · intro hj
    refine ⟨R.label j, ⟨R.label.symm_apply_apply j, Finset.mem_image_of_mem _ hj⟩, ?_⟩
    exact fun t ht => R.label.symm_apply_eq.mp ht.1

/-- The scheduled νR service is fixed even by the weak sign flip.
A slot therefore need not register a change of its label. -/
theorem sterile_visit {o : Choice} (C : VectorChart o) (R : Refresh) :
    (∃! t : VertexTicks.ActiveTick R, VertexTicks.tickService R t =
      packetKey C (PacketGaugeActions.channelEquiv ReferenceLink.nuR) ∧
      t.val ∈ bookedSlots R C.axisBooking) ∧
    PacketGaugeActions.flipWeak ReferenceLink.nuR = ReferenceLink.nuR :=
  ⟨(channel_visit_iff C R ReferenceLink.nuR).mpr (by decide +kernel), rfl⟩



end ParticleSubstrate.RecordLabels
