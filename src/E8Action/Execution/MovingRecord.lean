import E8Action.WallSeesaw
import E8Action.Execution.WallDrives
import PersistenceMechanics.UnitaryPillars
import E8Action.Execution.ModeRecord

/-!
# A moving record needs the wall exchange (Protocol)

The record's two light components are wall 1's `Gamma = +1` mode and wall 2's `Gamma = -1` mode
(`WallDrives.rest_zero_modes`). In motion they are driven oppositely, `+-epsilon` with
`epsilon = <u, K u>` (`WallDrives.opposite_drives`, `partner_chirality`); the walls are joined only by
the light mass `m`: a singular value of the light block. With the reference wall undetuned
(`ReferenceDetuning`, `delta_R = 0`) the equal-detuning seesaw `delta^2 / y`
(`WallSeesaw.effective_light_block`) is absent and the light block is
`M = D_R (delta_O + cyc kappa_O)` (`ReferenceWallFactorization.reference_wall_factorization`).
So the record is the two-component unitary generator `[[epsilon, m], [m, -epsilon]]`
(`UnitaryPillars.generator`).

* `moving_without_exchange_winds`: with `epsilon != 0` and no exchange, a state on both walls has no
  locked ratio: the walls wind apart (`UnitaryPillars.uncoupled_not_locked`).
* `rest_without_exchange_locked`: at rest with equal wall detunings (`epsilon = 0`, equal drives)
  nothing winds. With the repo's unequal rest detunings (`ReferenceDetuning.Hw d 0`) the drives
  differ at rest too, and the hop is needed there (`RestProtocol`).
* `moving_with_exchange_coherent`: with the exchange (`m != 0`) every eigenmode occupies both walls
  with a locked ratio (`UnitaryPillars.coupled_eigenmode_coherent`).
* `movingProtocol`, `movingProtocol_coherent`, `movingProtocol_needs_exchange`: the moving record
  as a `UnitaryPillars.UnitaryProtocol`; coherent iff the exchange `m` is nonzero. This is the
  Protocol reading of `PillarNecessity.Model E UnitaryProtocol`.
* `null_mode_decoheres`: with zero light mass (the wire's resonance null mode) the moving record has
  no coherent Protocol, so the lightest generation's persistence needs a nonzero mass.
* `lightRecord`, `lightRecord_six_pillars`: the light record in motion as an admitted execution
  (`ModeRecord.modeRecord` on `lightMode`, energy `sqrt(epsilon^2 + m^2)`).

So motion forces Protocol on top of any rest detuning difference: the chiral kinetic terms are
opposite on the two walls, and the coupling that keeps them together is the light mass `m`.
On the light block at rest both drives are `0`: Protocol is forced by motion, not at rest. This complements `RestProtocol` (rest, unequal detuning, exchange the hop).
-/

noncomputable section
namespace E8Action.Execution.MovingRecord
open PersistenceMechanics.Execution
open Matrix PersistenceMechanics.UnitaryPillars

/-- The record's two-wall generator: drives `+-epsilon`, exchange the light mass `m`. -/
def recordGenerator (ε m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := generator ε (-ε) (m : ℂ)

/-- **Moving without the exchange, the walls wind apart.** -/
theorem moving_without_exchange_winds (ε : ℝ) (hε : ε ≠ 0) (v : Fin 2 → ℂ) (h0 : v 0 ≠ 0)
    (h1 : v 1 ≠ 0) : ¬ LockedRatio (uncoupled ε (-ε) v) :=
  uncoupled_not_locked ε (-ε) (fun h => hε (by linarith)) v h0 h1

/-- **At rest nothing winds**, with or without the exchange. -/
theorem rest_without_exchange_locked (v : Fin 2 → ℂ) : LockedRatio (uncoupled 0 0 v) := by
  intro t
  simp [uncoupled, mul_comm]

/-- **Moving with the exchange, the record is coherent.** -/
theorem moving_with_exchange_coherent (ε m E : ℝ) (hm : m ≠ 0) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (he : recordGenerator ε m *ᵥ v = (E : ℂ) • v) :
    (v 0 ≠ 0 ∧ v 1 ≠ 0) ∧ LockedRatio (eigenmode E v) :=
  coupled_eigenmode_coherent ε (-ε) E (m : ℂ) v (Complex.ofReal_ne_zero.mpr hm) hv he

/-- The moving record as a `UnitaryProtocol`: drives `+-epsilon`, coupling `m`; with the exchange
it flows as the eigenmode of energy `E`, without it as the uncoupled flow. -/
def movingProtocol (ε m E : ℝ) (hε : ε ≠ 0) (v : Fin 2 → ℂ) (hboth : v 0 ≠ 0 ∧ v 1 ≠ 0) :
    UnitaryProtocol where
  a := ε
  b := -ε
  different := fun h => hε (by linarith)
  J := (m : ℂ)
  v := v
  both := hboth
  flow := if m = 0 then uncoupled ε (-ε) v else eigenmode E v
  flow_uncoupled := by
    intro hJ
    have hm : m = 0 := Complex.ofReal_eq_zero.mp hJ
    simp [hm]

/-- With the exchange the moving record is a coherent unitary Protocol. -/
theorem movingProtocol_coherent (ε m E : ℝ) (hε : ε ≠ 0) (v : Fin 2 → ℂ)
    (hboth : v 0 ≠ 0 ∧ v 1 ≠ 0) (hm : m ≠ 0) :
    (movingProtocol ε m E hε v hboth).Coherent := by
  unfold UnitaryProtocol.Coherent movingProtocol
  dsimp only
  simp only [hm, ↓reduceIte]
  exact eigenmode_locked E v

/-- A coherent moving record has the exchange (`UnitaryPillars.unitary_protocol_necessary`). -/
theorem movingProtocol_needs_exchange (ε m E : ℝ) (hε : ε ≠ 0) (v : Fin 2 → ℂ)
    (hboth : v 0 ≠ 0 ∧ v 1 ≠ 0) (h : (movingProtocol ε m E hε v hboth).Coherent) : m ≠ 0 := by
  intro hm
  exact unitary_protocol_necessary _ h (by simp [movingProtocol, hm])

/-! ## The light record in motion

On the light block the walls are joined by the light mass `m`; at rest both drives are `0`, so
Protocol is forced by motion (`+-epsilon`). `lightMode` is the eigenmode of energy
`sqrt(epsilon^2 + m^2)`; `lightRecord` is the admitted execution on it (`ModeRecord.modeRecord`),
Protocol `movingProtocol`. Its eigenphase per tick is `sqrt(epsilon^2 + m^2) tau`, near `m tau`
for slow motion. -/

/-- The light record's energy. -/
def lightEnergy (ε m : ℝ) : ℝ := Real.sqrt (ε ^ 2 + m ^ 2)

theorem lightEnergy_pos (ε m : ℝ) (hm : m ≠ 0) : 0 < lightEnergy ε m :=
  Real.sqrt_pos.mpr (by positivity)

theorem lightEnergy_sq (ε m : ℝ) : lightEnergy ε m ^ 2 = ε ^ 2 + m ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The light eigenmode `(m, E - epsilon)`. -/
def lightMode (ε m : ℝ) : Fin 2 → ℂ := ![(m : ℂ), (lightEnergy ε m : ℂ) - ε]

theorem light_mode (ε m : ℝ) :
    recordGenerator ε m *ᵥ lightMode ε m = (lightEnergy ε m : ℂ) • lightMode ε m := by
  have hE2 : (lightEnergy ε m : ℂ) ^ 2 = (ε : ℂ) ^ 2 + (m : ℂ) ^ 2 := by
    exact_mod_cast lightEnergy_sq ε m
  ext i
  fin_cases i <;>
    simp [recordGenerator, generator, lightMode, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals first
    | linear_combination (0 : ℂ) * hE2
    | linear_combination (-1 : ℂ) * hE2

theorem lightMode_both (ε m : ℝ) (hm : m ≠ 0) : lightMode ε m 0 ≠ 0 ∧ lightMode ε m 1 ≠ 0 := by
  have hlt : |ε| < lightEnergy ε m := by
    rw [lightEnergy, Real.lt_sqrt (abs_nonneg ε), sq_abs]
    have : 0 < m ^ 2 := by positivity
    linarith
  have hgt : ε < lightEnergy ε m := lt_of_le_of_lt (le_abs_self ε) hlt
  have h1 : lightMode ε m 1 = ((lightEnergy ε m - ε : ℝ) : ℂ) := by simp [lightMode]
  have h0 : lightMode ε m 0 = (m : ℂ) := by simp [lightMode]
  rw [h0, h1]
  exact ⟨by exact_mod_cast hm, by exact_mod_cast (sub_pos.mpr hgt).ne'⟩

theorem lightMode_nsq_pos (ε m : ℝ) (hm : m ≠ 0) : 0 < CommonResponse.nsq (lightMode ε m) := by
  rw [ModeRecord.nsq_eq]
  have hs := Finset.single_le_sum (f := fun j => Complex.normSq (lightMode ε m j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ 0)
  have h0 : Complex.normSq (lightMode ε m 0) = m * m := by simp [lightMode]
  have hp : 0 < m * m := mul_self_pos.mpr hm
  simp only [h0] at hs
  linarith

/-- **The light record in motion** as an admitted execution. -/
def lightRecord (ε m : ℝ) (hε : ε ≠ 0) (hm : m ≠ 0) (τ : ℝ) (hτ : 0 < τ) :
    AdmittedExecution ℝ UnitaryProtocol :=
  ModeRecord.modeRecord (recordGenerator ε m) (lightMode ε m) (lightEnergy ε m) (light_mode ε m)
    (lightMode_nsq_pos ε m hm)
    (movingProtocol ε m (lightEnergy ε m) hε (lightMode ε m) (lightMode_both ε m hm)) τ
    (mul_pos (lightEnergy_pos ε m hm) hτ)

/-- Light-record parameters: velocity term `epsilon`, light mass `m`, tick `tau`. -/
structure LightParams where
  ε : ℝ
  m : ℝ
  hε : ε ≠ 0
  hm : m ≠ 0

/-- A light record from its parameters. -/
def LightParams.record (p : LightParams) (τ : ℝ) (hτ : 0 < τ) : AdmittedExecution ℝ UnitaryProtocol :=
  lightRecord p.ε p.m p.hε p.hm τ hτ

/-- **The light record in motion has all six pillars**; Protocol is the light mass. -/
theorem lightRecord_six_pillars (ε m : ℝ) (hε : ε ≠ 0) (hm : m ≠ 0) (τ : ℝ) (hτ : 0 < τ)
    (hπ : lightEnergy ε m * τ ≤ Real.pi) :
    let r := (lightRecord ε m hε hm τ hτ).model
    PersistenceMechanics.PillarNecessity.Capacity r ∧ PersistenceMechanics.PillarNecessity.Margin r ∧
      PersistenceMechanics.PillarNecessity.Map r ∧ PersistenceMechanics.PillarNecessity.Protocol r ∧
        PersistenceMechanics.PillarNecessity.Toll r ∧ PersistenceMechanics.PillarNecessity.Governor r :=
  ModeRecord.modeRecord_six_pillars _ _ _ (light_mode ε m) (lightMode_nsq_pos ε m hm) _
    (movingProtocol_coherent ε m _ hε _ _ hm) τ _ hπ

/-! ## Zero exchange decoheres in this model

At the economy-selected flip the wire's light mass has a null vector (`OtherWallStationary`), and
it is an exact zero mode of the full two-wall Hamiltonian (`ExactZeroMode.exact_zero_mode`): on the
wire the lightest generation has `m = 0`. In this model, with unequal drives and both walls
occupied, zero exchange decoheres (`null_mode_decoheres`). This is not a rest-mass floor: on the
fixed Wilson walk the exchange is momentum dependent, and a moving record persists with an exact
zero rest gap (ParticleConstants `NeutralAxial.persists`, `no_floor`). A positive lightest mass
needs a price floor on persisting options (`PersistingSelection.floor_selects`); for the charged
records that floor is ParticleConstants' electron Margin floor, one event per refresh. -/

/-- **A moving record with zero light mass has no coherent Protocol.** -/
theorem null_mode_decoheres (ε E : ℝ) (hε : ε ≠ 0) (v : Fin 2 → ℂ) (hboth : v 0 ≠ 0 ∧ v 1 ≠ 0) :
    ¬ (movingProtocol ε 0 E hε v hboth).Coherent :=
  fun h => movingProtocol_needs_exchange ε 0 E hε v hboth h rfl

end E8Action.Execution.MovingRecord
