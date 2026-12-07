import PMKAutomaton.TypedModes
import PMAction.Execution.ModeRecord
import PMAction.Execution.RestProtocol
import PMAction.Execution.MovingRecord
import PMKAutomaton.WilsonRoots

/-!
# Bridge (b): a record carries an internal label

A record's mass is FC's row and its update acts on its own sites (the walls; PMAction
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
  `EP.CatalogueSpin` could not fix `j`; the continuous generators do).
* The moving record on `Sites` (`moving_on_sites`): with momentum along `z` (`sin kappa = epsilon`)
  and the mass coupling `massLink m` (a `beta`-graded wall swap: it joins wall 1's `Gamma = +1`
  component to wall 2's `Gamma = -1` one, a chirality flip), the pair `(wall 1, e0)`, `(wall 2, e2)` is
  invariant and the Hamiltonian acts on it exactly as `MovingRecord.recordGenerator epsilon m`. So
  `lightRecord` is a record on `Sites` (`moving_record_on_sites`: its mode is an eigenmode there with
  the same energy), both components have `S_z = +1/2`, and the RecordLabels lift applies.
* Generation (`onSites_keeps_generation`): every operator on the sites alone (the rest and moving
  Hamiltonians, the mass coupling) keeps the generation label; only an operator on the generation
  factor (a glue step: PMFlavor's Map) changes it. So the mass coupling, the single wall crossing,
  is not a generation transport: it reverses the orientation and keeps the label
  (`PMAction.GenerationOrientation.swap_keeps_label`); `single_crossing_unequal` concerns
  `GenerationWalls`' index, whose orientation is frozen.
* Electric charge (`onSites_keeps_charge`): the same for the internal charge, so the mass coupling
  conserves it. Hypercharge needs the scalar doublet's transport (PMConstants, the link transport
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
  (`PMConstants.CarrierRepresentation.multiplicities_from_carriers`). A moving record occupies both
  walls, joined by `massLink` (`moving_on_sites`), so each massive fermion is one record spanning a
  left and a right channel: a generation is 8 records.
* Walls and sectors (`light_wall_type`, `hop_hypercharge`, `hop_electric`). Reading (PM-2
  `4_cap_map_dirac.tex`: "the two sectors as two slices of a Wilson/domain-wall Hamiltonian"): on the
  light sector the walls are the two D4 sectors. Wall 1 carries `Gamma = +1` (`WallDrives.rest_zero_modes`)
  and reads the left types, wall 2 carries `Gamma = -1` and reads the right types. On full `Sites`
  wall, chirality and sector stay distinct labels (`LinkCrossing`); they lock only on the light pair.
  Then `massLink` moves a carrier `v` from `leftType v` to `rightType v`: its hypercharge changes by
  the link's charge, `+1` for a positive carrier and `-1` otherwise (`hop_hypercharge`; the scalar
  doublet and its conjugate, `SectorLinks.standard_links`), and its electric charge is kept, with
  `T_3 = +-1/2` on the left wall and `0` on the right (`hop_electric`). The coupling's strength is
  the row (FC), not an input.
* `catalogue_records`: every right species `t` (`u`, `d`, `n`, `e`) in every generation `g` has a
  labelled record at rest: an eigenmode with the record's energy, charge `typeCharge t`, spin
  `S_z = +1/2` on its sites. The conserved species are the internal right-species refinement
  (`TypedModes`: wall-dependent `Q/L` labels change under a wall hop, the refinement does not).

Which label is occupied is not selected here: the creating transition's carry sets it, with
conservation at the vertex (EP, joint Q/B/L). Labels that live on the walls (the wall-dependent
`Q/L/u/d/nu/e` species before refinement; `TypedModes`) and the generation (the address; glue
steps change it, PMFlavor) are not internal labels and are not covered by this lift.
-/

noncomputable section
namespace PMKAutomaton.RecordLabels
open Matrix PMKAutomaton.TypedModes PMAction PMConstants
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The lifted update turns a labelled record by the record's own phase.** -/
theorem lifted_mode (c : Fin 3) (H : Matrix X X ℂ) (v : X → ℂ) (E τ : ℝ)
    (hv : H *ᵥ v = (E : ℂ) • v) (χ : InternalCarrier c → ℂ) :
    liftInternal c (PMAction.Execution.ModeRecord.modeUpdate H τ) *ᵥ tensor v χ =
      Complex.exp (((-(E * τ) : ℝ) : ℂ) * Complex.I) • tensor v χ := by
  unfold liftInternal
  rw [tensor_action, PMAction.Execution.ModeRecord.modeUpdate_mode H v E τ hv, Matrix.one_mulVec]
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
    liftInternal c (PMAction.Execution.ModeRecord.modeUpdate H τ) *
        ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) =
      ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) *
        liftInternal c (PMAction.Execution.ModeRecord.modeUpdate H τ) :=
  lift_commutes c _ _

/-- **Species is conserved by the record's update.** -/
theorem species_conserved (c : Fin 3) (t : RequirementTable.Ty) (H : Matrix X X ℂ) (τ : ℝ) :
    liftInternal c (PMAction.Execution.ModeRecord.modeUpdate H τ) *
        ((1 : Matrix X X ℂ) ⊗ₖ typeProjector c t) =
      ((1 : Matrix X X ℂ) ⊗ₖ typeProjector c t) *
        liftInternal c (PMAction.Execution.ModeRecord.modeUpdate H τ) :=
  lift_commutes c _ _

/-- **A record carries an internal label.** A record on an eigenmode `v` of energy `E`, labelled by
an internal carrier `w` of species `t`: the lifted update turns it by the record's phase, it carries
charge `typeCharge t`, and the update keeps its charge and species. -/
theorem record_labels (c : Fin 3) (t : RequirementTable.Ty) (H : Matrix X X ℂ) (v : X → ℂ)
    (E τ : ℝ) (hv : H *ᵥ v = (E : ℂ) • v) (w : InternalCarrier c) (hw : species c w = t) :
    liftInternal c (PMAction.Execution.ModeRecord.modeUpdate H τ) *ᵥ tensor v (Pi.single w 1) =
        Complex.exp (((-(E * τ) : ℝ) : ℂ) * Complex.I) • tensor v (Pi.single w 1) ∧
      ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) *ᵥ tensor v (Pi.single w 1) =
        (typeCharge t : ℂ) • tensor v (Pi.single w 1) ∧
      liftInternal c (PMAction.Execution.ModeRecord.modeUpdate H τ) *
          ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) =
        ((1 : Matrix X X ℂ) ⊗ₖ chargeOperator c) *
          liftInternal c (PMAction.Execution.ModeRecord.modeUpdate H τ) ∧
      liftInternal c (PMAction.Execution.ModeRecord.modeUpdate H τ) *
          ((1 : Matrix X X ℂ) ⊗ₖ typeProjector c t) =
        ((1 : Matrix X X ℂ) ⊗ₖ typeProjector c t) *
          liftInternal c (PMAction.Execution.ModeRecord.modeUpdate H τ) :=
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
theorem rest_record_labels (c : Fin 3) (t : RequirementTable.Ty) (d τ : ℝ) (g : PMSubstrate.Generation)
    (w : InternalCarrier c) (hw : species c w = t) :
    liftInternal c (PMAction.Execution.ModeRecord.modeUpdate
        (ReferenceDetuning.Hw d 0 ⊗ₖ (1 : Matrix PMSubstrate.Generation PMSubstrate.Generation ℂ)) τ) *ᵥ
        tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) =
      Complex.exp (((-(PMAction.Execution.RestProtocol.restEnergy d * τ) : ℝ) : ℂ) * Complex.I) •
        tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) ∧
    ((1 : Matrix External External ℂ) ⊗ₖ chargeOperator c) *ᵥ
        tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) =
      (typeCharge t : ℂ) •
        tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) := by
  have hv : (ReferenceDetuning.Hw d 0 ⊗ₖ (1 : Matrix PMSubstrate.Generation PMSubstrate.Generation ℂ)) *ᵥ
      tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1) =
      ((PMAction.Execution.RestProtocol.restEnergy d : ℝ) : ℂ) •
        tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1) := by
    rw [tensor_action, PMAction.Execution.RestProtocol.rest_mode, Matrix.one_mulVec]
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
    simp [spinGen, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply])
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
      siteSpin 2 *ᵥ PMAction.Execution.RestProtocol.restMode d =
        (1/2 : ℂ) • PMAction.Execution.RestProtocol.restMode d := by
  refine ⟨Hw_spin d, ?_⟩
  ext x
  rcases x with i | i <;> fin_cases i <;>
    simp [siteSpin, spinGen, PMAction.Execution.RestProtocol.restMode, fromBlocks, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Fintype.sum_sum_type]

/-! ## Catalogue entries as records -/

/-- **Every right species, in every generation, is a labelled record at rest.** -/
theorem catalogue_records (c : Fin 3) (t : RequirementTable.Ty) (ht : RightSpecies t) (d τ : ℝ)
    (g : PMSubstrate.Generation) :
    ∃ w : InternalCarrier c, species c w = t ∧
      liftInternal c (PMAction.Execution.ModeRecord.modeUpdate
          (ReferenceDetuning.Hw d 0 ⊗ₖ (1 : Matrix PMSubstrate.Generation PMSubstrate.Generation ℂ)) τ) *ᵥ
          tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) =
        Complex.exp (((-(PMAction.Execution.RestProtocol.restEnergy d * τ) : ℝ) : ℂ) * Complex.I) •
          tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) ∧
      ((1 : Matrix External External ℂ) ⊗ₖ chargeOperator c) *ᵥ
          tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) =
        (typeCharge t : ℂ) •
          tensor (tensor (PMAction.Execution.RestProtocol.restMode d) (Pi.single g 1)) (Pi.single w 1) ∧
      siteSpin 2 *ᵥ PMAction.Execution.RestProtocol.restMode d =
        (1/2 : ℂ) • PMAction.Execution.RestProtocol.restMode d := by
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
      pairEmbed (PMAction.Execution.MovingRecord.recordGenerator (Real.sin κ) m *ᵥ v) := by
  ext x
  rcases x with i | i <;> fin_cases i <;>
    simp [movingHamiltonian, massLink, hamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.momentum,
      DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
      DomainWallSpectrum.minus, pairEmbed, PMAction.Execution.MovingRecord.recordGenerator,
      PersistenceMechanics.UnitaryPillars.generator, alpha, beta, gamma, fromBlocks, Matrix.mulVec,
      Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, Fintype.sum_sum_type, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.sub_apply, Complex.real_smul, Real.sin_zero]
  all_goals (try ring)

/-- **The light record lives on `Sites`.** Its mode, embedded, is an eigenmode of the moving
Hamiltonian with the same energy, so it is a record there and the RecordLabels lift applies. -/
theorem moving_record_on_sites (κ m : ℝ) :
    movingHamiltonian κ m *ᵥ pairEmbed (PMAction.Execution.MovingRecord.lightMode (Real.sin κ) m) =
      ((PMAction.Execution.MovingRecord.lightEnergy (Real.sin κ) m : ℝ) : ℂ) •
        pairEmbed (PMAction.Execution.MovingRecord.lightMode (Real.sin κ) m) := by
  rw [moving_on_sites, PMAction.Execution.MovingRecord.light_mode]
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
    (P : Matrix PMSubstrate.Generation PMSubstrate.Generation ℂ) :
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
      WallRest.domainLink + WallRest.domainLinkᴴ + ((-m0 : ℝ) : ℂ) • VacuumSplit.beta8 := by
  have h := WallRest.directed_generator 1 (-m0) one_ne_zero
  simp only [one_smul, div_one, Complex.ofReal_one] at h
  rw [h]
  unfold WilsonRoots.onsite DomainWallSpectrum.H
  congr 1 <;> simp

/-- **Sixteen channels: 8 carriers on 2 walls**, with the left and right multiplicities. -/
theorem sixteen_channels :
    Fintype.card (Bool × PMConstants.CarrierRepresentation.V) = 16 ∧
    (Finset.univ.filter fun v : PMConstants.CarrierRepresentation.V =>
        PMConstants.CarrierRepresentation.leftType v = .Q).card = 6 ∧
    (Finset.univ.filter fun v : PMConstants.CarrierRepresentation.V =>
        PMConstants.CarrierRepresentation.rightType v = .u).card = 3 ∧
    (Finset.univ.filter fun v : PMConstants.CarrierRepresentation.V =>
        PMConstants.CarrierRepresentation.rightType v = .d).card = 3 ∧
    (Finset.univ.filter fun v : PMConstants.CarrierRepresentation.V =>
        PMConstants.CarrierRepresentation.leftType v = .L).card = 2 ∧
    (Finset.univ.filter fun v : PMConstants.CarrierRepresentation.V =>
        PMConstants.CarrierRepresentation.rightType v = .e).card = 1 ∧
    (Finset.univ.filter fun v : PMConstants.CarrierRepresentation.V =>
        PMConstants.CarrierRepresentation.rightType v = .n).card = 1 :=
  ⟨by decide +kernel, PMConstants.CarrierRepresentation.multiplicities_from_carriers⟩

/-! ## Walls as sectors on the light pair -/

/-- The type a carrier reads on a light wall: the left type on wall 1 (`false`), the right type on
wall 2 (`true`). Reading of PM-2's two-slice domain wall. -/
def lightWallType (w : Bool) (v : PMConstants.CarrierRepresentation.V) : RequirementTable.Ty :=
  if w then PMConstants.CarrierRepresentation.rightType v else PMConstants.CarrierRepresentation.leftType v

/-- The weak isospin a carrier carries on a light wall: `+-1/2` on the left wall, `0` on the right. -/
def lightWallIsospin (w : Bool) (v : PMConstants.CarrierRepresentation.V) : ℚ :=
  if w then 0 else if PMConstants.CarrierRepresentation.positive v then 1/2 else -1/2

/-- The wall swap reads the left type on one wall and the right type on the other. -/
theorem light_wall_type (v : PMConstants.CarrierRepresentation.V) :
    lightWallType false v = PMConstants.CarrierRepresentation.leftType v ∧
      lightWallType true v = PMConstants.CarrierRepresentation.rightType v := ⟨rfl, rfl⟩

/-- **The hop carries the link's hypercharge**: `+1` for a positive carrier, `-1` otherwise. -/
theorem hop_hypercharge : ∀ v : PMConstants.CarrierRepresentation.V,
    RequirementTable.packetHypercharge PMConstants.CarrierRepresentation.carrierStandard
        (lightWallType true v) -
      RequirementTable.packetHypercharge PMConstants.CarrierRepresentation.carrierStandard
        (lightWallType false v) =
      if PMConstants.CarrierRepresentation.positive v then 1 else -1 := by
  decide +kernel

/-- **The hop keeps electric charge**, `Q = T_3 + Y/2`, on both walls. -/
theorem hop_electric : ∀ v : PMConstants.CarrierRepresentation.V,
    lightWallIsospin false v +
        RequirementTable.packetHypercharge PMConstants.CarrierRepresentation.carrierStandard
          (lightWallType false v) / 2 =
      lightWallIsospin true v +
        RequirementTable.packetHypercharge PMConstants.CarrierRepresentation.carrierStandard
          (lightWallType true v) / 2 := by
  decide +kernel

end PMKAutomaton.RecordLabels
