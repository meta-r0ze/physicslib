import PMAction.WallSeesaw
import PMAction.WallDrives
import PersistenceMechanics.UnitaryPillars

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

So motion forces Protocol on top of any rest detuning difference: the chiral kinetic terms are
opposite on the two walls, and the coupling that keeps them together is the light mass `m`.
On the light block at rest both drives are `0`: Protocol is forced by motion, not at rest. This complements `RestProtocol` (rest, unequal detuning, exchange the hop).
-/

noncomputable section
namespace PMAction.MovingRecord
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

end PMAction.MovingRecord
