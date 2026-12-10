import PMAction.Execution.ModeRecord
import PMAction.ReferenceDetuning
import PMAction.LocalUnitary
import PMAction.AlignedRestPhase
import PMAction.SplitUpdate
import PMAction.CommonResponse

/-!
# The record's Protocol at rest, from the reference-detuning Hamiltonian

At rest the two walls carry detunings `d` (first wall) and `0` (the reference wall):
`ReferenceDetuning.Hw d 0 = [[d beta, hop], [back, 0]]`. The hop is a 4x4 block with a kernel
(`hop_has_kernel` below), so the walls are not one scalar pair. They contain one:

* the first wall's `beta = +1` state `e0 + e2` (`restPair` component 0) has energy `d` under
  `d beta`;
* the reference wall's site `0` (`restPair` component 1) is fixed with the hop removed;
* the hop joins them: `hop` sends reference site 0 to first-wall site 2, `back` returns it.

`Hs d s` scales the hop by `s` (`Hs_one`: `s = 1` is `Hw d 0`). With the hop removed the update
is `noHop d t = [[rotation beta (-d t), 0], [0, 1]]` (the closed form of `exp(-i t d beta)`,
`beta^2 = 1`; the same flow KA used for the removed hop), and on the pair it is exactly the
uncoupled flow with drives `d`, `0` (`noHop_pair`). So the pair is a
`UnitaryPillars.UnitaryProtocol` (`restProtocol`): coherent iff the hop is present
(`restProtocol_coherent`, `restProtocol_needs_hop`).

`restMode`: an actual eigenmode of `Hw d 0`, energy `sqrt(d^2 + 1)` (`rest_mode`), with both pair
components nonzero (`restMode_both`). With it the record at rest is a complete admitted execution:
`rest_record_persists`, `rest_record_six_pillars` (Protocol: the hop is present).

Spectrum of `Hw d 0` (checked numerically): `+-sqrt(d^2 + 1)` twice each and `0` four times (the
two single-wall reference modes and two zero modes on both walls). So `restMode` is the gapped
branch: in hop units its eigenphase per tick is at least `tau`; with `tau = 1` it has `theta >= 1`,
far above the electron's `1/Delta`. The light record is `MovingRecord.lightRecord` with FC's row as
its mass, and the tick is derived (`PMSubstrate.ClockScale.recordTick`, `1/Delta` electron units).

`restRecord`: the same execution on its substrate state (`ModeRecord.modeRecord`: the clock and
the occupied amplitude under the full update; feedback the conserved amplitude norm).

Also here: `hop_negative_entry`, `hop_has_kernel`,
`single_wall_reference_counterexample` (the reference wall keeps a single-wall zero mode),
`nonzero_energy_both_walls` (every nonzero-energy mode occupies both walls), `noHop_unlocks`,
`split_update_norm`, `split_update_governor`.
-/

noncomputable section
namespace PMAction.Execution.RestProtocol
open PersistenceMechanics.Execution
open Matrix ConcreteFermion PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars
open PMAction.CommonResponse (nsq)
open PersistenceMechanics

/-- The rest Hamiltonian with the hop scaled by `s`. -/
def Hs (d s : ℝ) : Matrix Sites Sites ℂ :=
  fromBlocks (d • beta) ((s : ℂ) • DomainWallSpectrum.hop beta gamma)
    ((s : ℂ) • DomainWallSpectrum.back beta gamma) 0

/-- `s = 1` is the actual rest Hamiltonian. -/
theorem Hs_one (d : ℝ) : Hs d 1 = ReferenceDetuning.Hw d 0 := by
  simp [Hs, ReferenceDetuning.Hw]

/-- The update with the hop removed: the first wall turns under `d beta`, the reference wall is
fixed. -/
def noHop (d t : ℝ) : Matrix Sites Sites ℂ :=
  fromBlocks (LocalUnitary.rotation beta (-d * t)) 0 0 1

/-- The scalar pair: the first wall's `beta = +1` component and the reference wall's site 0. -/
def restPair (v : Sites → ℂ) : Fin 2 → ℂ := ![v (Sum.inl 0) + v (Sum.inl 2), v (Sum.inr 0)]

theorem exp_phase (d t : ℝ) :
    Complex.exp (-Complex.I * ((d * t : ℝ) : ℂ)) =
      (Real.cos (-d * t) : ℂ) + Complex.I * (Real.sin (-d * t) : ℂ) := by
  rw [show -Complex.I * ((d * t : ℝ) : ℂ) = ((-d * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

theorem noHop_first (d t : ℝ) (v : Sites → ℂ) :
    (noHop d t *ᵥ v) (Sum.inl 0) + (noHop d t *ᵥ v) (Sum.inl 2) =
      Complex.exp (-Complex.I * ((d * t : ℝ) : ℂ)) * (v (Sum.inl 0) + v (Sum.inl 2)) := by
  rw [exp_phase]
  simp [noHop, LocalUnitary.rotation, beta, fromBlocks, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  ring

theorem noHop_reference (d t : ℝ) (v : Sites → ℂ) :
    (noHop d t *ᵥ v) (Sum.inr 0) = v (Sum.inr 0) := by
  simp [noHop, fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- **With the hop removed the pair is uncoupled**, with drives `d` and `0`. -/
theorem noHop_pair (d t : ℝ) (v : Sites → ℂ) :
    restPair (noHop d t *ᵥ v) = uncoupled d 0 (restPair v) t := by
  funext i
  fin_cases i
  · show restPair (noHop d t *ᵥ v) 0 = uncoupled d 0 (restPair v) t 0
    simp only [restPair, uncoupled, Matrix.cons_val_zero]
    exact noHop_first d t v
  · show restPair (noHop d t *ᵥ v) 1 = uncoupled d 0 (restPair v) t 1
    simp [restPair, uncoupled, noHop_reference]

/-- The pair as a unitary Protocol: drives `d`, `0`, coupling the hop strength `s`. With the hop
the state flows as an eigenmode of energy `E`; without it, as `noHop`. -/
def restProtocol (d : ℝ) (hd : d ≠ 0) (s E : ℝ) (v : Sites → ℂ)
    (hboth : restPair v 0 ≠ 0 ∧ restPair v 1 ≠ 0) : UnitaryProtocol where
  a := d
  b := 0
  different := hd
  J := (s : ℂ)
  v := restPair v
  both := hboth
  flow := if s = 0 then fun t => restPair (noHop d t *ᵥ v) else eigenmode E (restPair v)
  flow_uncoupled := by
    intro hJ
    have hs : s = 0 := Complex.ofReal_eq_zero.mp hJ
    simp only [hs, eq_self, ↓reduceIte]
    funext t
    exact noHop_pair d t v

/-- **With the hop the rest Protocol is coherent.** -/
theorem restProtocol_coherent (d : ℝ) (hd : d ≠ 0) (s E : ℝ) (v : Sites → ℂ)
    (hboth : restPair v 0 ≠ 0 ∧ restPair v 1 ≠ 0) (hs : s ≠ 0) :
    (restProtocol d hd s E v hboth).Coherent := by
  unfold UnitaryProtocol.Coherent restProtocol
  dsimp only
  simp only [hs, ↓reduceIte]
  exact eigenmode_locked E _

/-- **A coherent rest Protocol has the hop.** -/
theorem restProtocol_needs_hop (d : ℝ) (hd : d ≠ 0) (s E : ℝ) (v : Sites → ℂ)
    (hboth : restPair v 0 ≠ 0 ∧ restPair v 1 ≠ 0) (h : (restProtocol d hd s E v hboth).Coherent) :
    s ≠ 0 := by
  intro hs
  exact unitary_protocol_necessary _ h (by simp [restProtocol, hs])

/-- The rest energy `sqrt(d^2 + 1)`. -/
def restEnergy (d : ℝ) : ℝ := Real.sqrt (d ^ 2 + 1)

theorem restEnergy_pos (d : ℝ) : 0 < restEnergy d := Real.sqrt_pos.mpr (by positivity)

theorem restEnergy_sq (d : ℝ) : restEnergy d ^ 2 = d ^ 2 + 1 := Real.sq_sqrt (by positivity)

/-- An eigenmode of `Hw d 0` on the pair's sector. -/
def restMode (d : ℝ) : Sites → ℂ :=
  Sum.elim ![(d : ℂ) / (restEnergy d : ℂ), 0, 1, 0] ![-1 / (restEnergy d : ℂ), 0, 0, 0]

/-- **`restMode` is an eigenmode of the actual rest Hamiltonian**, energy `sqrt(d^2 + 1)`. -/
theorem rest_mode (d : ℝ) :
    ReferenceDetuning.Hw d 0 *ᵥ restMode d = (restEnergy d : ℂ) • restMode d := by
  have hE : (restEnergy d : ℂ) ≠ 0 := by exact_mod_cast (restEnergy_pos d).ne'
  have hE2 : (restEnergy d : ℂ) ^ 2 = (d : ℂ) ^ 2 + 1 := by exact_mod_cast restEnergy_sq d
  ext x
  rcases x with i | i <;> fin_cases i <;>
    simp [restMode, ReferenceDetuning.Hw, beta, gamma, DomainWallSpectrum.hop,
      DomainWallSpectrum.back, DomainWallSpectrum.plus, DomainWallSpectrum.minus, fromBlocks,
      Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fintype.sum_sum_type,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.sub_apply]
  all_goals (try field_simp)
  all_goals first
    | linear_combination hE2
    | linear_combination (-1 : ℂ) * hE2
    | linear_combination (-2 : ℂ) * hE2
    | linear_combination (2 : ℂ) * hE2
    | linear_combination (0 : ℂ) * hE2

/-- Both pair components of `restMode` are nonzero. -/
theorem restMode_both (d : ℝ) : restPair (restMode d) 0 ≠ 0 ∧ restPair (restMode d) 1 ≠ 0 := by
  have hpos := restEnergy_pos d
  have hlt : |d| < restEnergy d := by
    rw [restEnergy, Real.lt_sqrt (abs_nonneg d), sq_abs]
    linarith
  have hsum : 0 < d / restEnergy d + 1 := by
    rw [div_add_one hpos.ne']
    exact div_pos (by linarith [neg_abs_le d]) hpos
  have hE : (restEnergy d : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have h0 : restPair (restMode d) 0 = ((d / restEnergy d + 1 : ℝ) : ℂ) := by
    simp [restPair, restMode]
  have h1 : restPair (restMode d) 1 = -1 / (restEnergy d : ℂ) := by
    simp [restPair, restMode]
  rw [h0, h1]
  exact ⟨by exact_mod_cast hsum.ne', div_ne_zero (by norm_num) hE⟩

/-- The actual rest Protocol: hop present (`s = 1`), the eigenmode `restMode`. -/
def actualRestProtocol (d : ℝ) (hd : d ≠ 0) : UnitaryProtocol :=
  restProtocol d hd 1 (restEnergy d) (restMode d) (restMode_both d)

theorem actualRestProtocol_coherent (d : ℝ) (hd : d ≠ 0) : (actualRestProtocol d hd).Coherent :=
  restProtocol_coherent d hd 1 _ _ _ one_ne_zero

/-- **The record at rest persists** on the actual rest Hamiltonian. -/
theorem rest_record_persists (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi) :
    Persists (RestExecution.model (actualRestProtocol d hd) θ hθ) :=
  RestExecution.restExecution_persists _ (actualRestProtocol_coherent d hd) θ hθ hπ

/-- **The record at rest has all six pillars**; Protocol is the hop. -/
theorem rest_record_six_pillars (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ) (hπ : θ ≤ Real.pi) :
    let m := RestExecution.model (actualRestProtocol d hd) θ hθ
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  RestExecution.restExecution_six_pillars _ (actualRestProtocol_coherent d hd) θ hθ hπ

/-! ## The record's substrate state

`restRecord`: `ModeRecord.modeRecord` on `Hw d 0`, mode `restMode d`, energy `restEnergy d`: the
clock and the occupied amplitude under the full update `exp(-i tau Hw d 0)`, eigenphase per tick
`theta = E tau`, feedback the conserved norm. -/

theorem nsq_restMode_pos (d : ℝ) : 0 < nsq (restMode d) :=
  ModeRecord.nsq_pos_of_unit _ (Sum.inl 2) (by simp [restMode])

/-- **The record at rest on its substrate state.** -/
def restRecord (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ) : AdmittedExecution ℝ UnitaryProtocol :=
  ModeRecord.modeRecord (ReferenceDetuning.Hw d 0) (restMode d) (restEnergy d) (rest_mode d)
    (nsq_restMode_pos d) (actualRestProtocol d hd) τ (mul_pos (restEnergy_pos d) hτ)

/-- **The record at rest has all six pillars** when its eigenphase per tick is at most `pi`. -/
theorem restRecord_six_pillars (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ)
    (hπ : restEnergy d * τ ≤ Real.pi) :
    let m := (restRecord d hd τ hτ).model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  ModeRecord.modeRecord_six_pillars _ _ _ (rest_mode d) (nsq_restMode_pos d) _
    (actualRestProtocol_coherent d hd) τ _ hπ

/-! ## The walls of the rest Hamiltonian

Facts about `ReferenceDetuning.Hw d 0` and the split update that the record's Protocol and
Governor use. -/

/-- The concrete Hamiltonian hop has a negative real entry: it is a unitary coupling, not a
scalar exchange gain (`PillarNecessity.Exchange`). -/
theorem hop_negative_entry :
    DomainWallSpectrum.hop ConcreteFermion.beta ConcreteFermion.gamma 2 0 = -1 := by
 simp only [DomainWallSpectrum.hop, DomainWallSpectrum.plus, Matrix.neg_apply,
   Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.add_apply,
   Matrix.one_apply]
 norm_num [ConcreteFermion.beta, ConcreteFermion.gamma]

/-- A nonzero matrix hop need not couple each spin-polarized state. -/
theorem hop_has_kernel :
    DomainWallSpectrum.hop ConcreteFermion.beta ConcreteFermion.gamma ≠ 0 ∧
    DomainWallSpectrum.hop ConcreteFermion.beta ConcreteFermion.gamma *ᵥ
      (![0,0,1,0] : Fin 4 → ℂ) = 0 := by
 constructor
 · intro h
   have he := congrFun (congrFun h 2) 0
   rw [hop_negative_entry] at he
   norm_num at he
 · ext i
   fin_cases i <;>
     norm_num [DomainWallSpectrum.hop, DomainWallSpectrum.plus, ConcreteFermion.beta,
       ConcreteFermion.gamma, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_four,
       Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]

/-- The actual unequal-detuning Hamiltonian has a stationary, single-wall
reference mode for EVERY other-wall detuning, including nonzero detuning.
The inter-wall hop is nonzero but kills this spin polarization. -/
theorem single_wall_reference_counterexample (d : ℝ) :
    ∃ v : ConcreteFermion.Sites → ℂ, v ≠ 0 ∧
      ReferenceDetuning.Hw d 0 *ᵥ v = 0 ∧
      (∀ i, v (Sum.inl i)=0) ∧ v (Sum.inr 2)=1 := by
 refine ⟨Sum.elim (fun _ => 0) ![0,0,1,0], ?_, ?_, ?_, ?_⟩
 · intro h
   have := congrFun h (Sum.inr 2)
   norm_num at this
 · exact (ReferenceDetuning.stationary_iff d 0 1 0 (Or.inl one_ne_zero)).mpr rfl
 · intro i; rfl
 · rfl

/-- Nonzero-energy eigenmodes of the actual unequal-wall rest Hamiltonian
occupy both walls. Zero modes are excluded: the reference counterexample
above shows that exclusion is essential. -/
theorem nonzero_energy_both_walls (d : ℝ) (E : ℂ) (v : ConcreteFermion.Sites → ℂ)
    (hE : E ≠ 0) (hv : v ≠ 0) (he : ReferenceDetuning.Hw d 0 *ᵥ v = E • v) :
    (fun i => v (Sum.inl i)) ≠ 0 ∧ (fun i => v (Sum.inr i)) ≠ 0 := by
 have hL0 := congrFun he (Sum.inl 0)
 have hL1 := congrFun he (Sum.inl 1)
 have hR0 := congrFun he (Sum.inr 0)
 have hR1 := congrFun he (Sum.inr 1)
 have hR2 := congrFun he (Sum.inr 2)
 have hR3 := congrFun he (Sum.inr 3)
 simp [ReferenceDetuning.Hw, ConcreteFermion.beta, ConcreteFermion.gamma,
   DomainWallSpectrum.hop, DomainWallSpectrum.back, DomainWallSpectrum.plus,
   DomainWallSpectrum.minus, Matrix.fromBlocks, Matrix.mulVec, Matrix.vecMul,
   dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.smul_apply,
   Matrix.add_apply, Matrix.one_apply] at hL0 hL1 hR0 hR1 hR2 hR3
 have hz2 : v (Sum.inr 2)=0 := hR2.resolve_left hE
 have hz3 : v (Sum.inr 3)=0 := hR3.resolve_left hE
 constructor
 · intro hl
   have hlv (i) : v (Sum.inl i)=0 := congrFun hl i
   have hr0 : v (Sum.inr 0)=0 := (mul_eq_zero.mp (by simpa [hlv] using hR0.symm)).resolve_left hE
   have hr1 : v (Sum.inr 1)=0 := (mul_eq_zero.mp (by simpa [hlv] using hR1.symm)).resolve_left hE
   apply hv
   ext i
   rcases i with i | i
   · exact hlv i
   · fin_cases i <;> simp [hr0,hr1,hz2,hz3]
 · intro hr
   have hrv (i) : v (Sum.inr i)=0 := congrFun hr i
   have hl2 : v (Sum.inl 2)=0 := by simpa [hrv] using hR0
   have hl3 : v (Sum.inl 3)=0 := by simpa [hrv] using hR1
   have hl0 : v (Sum.inl 0)=0 := (mul_eq_zero.mp (by simpa [hl2] using hL0.symm)).resolve_left hE
   have hl1 : v (Sum.inl 1)=0 := (mul_eq_zero.mp (by simpa [hl3] using hL1.symm)).resolve_left hE
   apply hv
   ext i
   rcases i with i | i
   · fin_cases i <;> simp [hl0,hl1,hl2,hl3]
   · exact hrv i

/-- An actual split-update execution has exactly conserved amplitude norm.
No feedback cap, scalar gain choice or measurement cadence is needed. -/
theorem split_update_norm {X : Type*} [Fintype X] [DecidableEq X]
    (e : Fin 3 → Equiv.Perm X) (Q : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ)
    (tau : ℝ) (hq : Q ∈ unitary (Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ))
    (psi : ℕ → X × ConcreteFermion.Sites → ℂ)
    (hs : ∀ t, psi (t+1)=SplitUpdate.update e Q tau *ᵥ psi t) :
    ∀ t, CommonResponse.nsq (psi t)=CommonResponse.nsq (psi 0) :=
 UnitaryPillars.norm_conserved (fun _ => SplitUpdate.update e Q tau) psi
   (fun _ => SplitUpdate.update_unitary e Q tau hq) hs

/-- The split walk supplies unitarity in the generic Governor bridge, for any execution whose
feedback reads the amplitude norm (`hf`; `restRecord` is one). -/
theorem split_update_governor {E X : Type*} [NormedAddCommGroup E]
    [Fintype X] [DecidableEq X] {P : Type*} (m : PillarNecessity.Model E P)
    (e : Fin 3 → Equiv.Perm X) (Q : Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ)
    (tau : ℝ) (hq : Q ∈ unitary (Matrix ConcreteFermion.Sites ConcreteFermion.Sites ℂ))
    (psi : ℕ → X × ConcreteFermion.Sites → ℂ)
    (hs : ∀ t, psi (t+1)=SplitUpdate.update e Q tau *ᵥ psi t)
    (hf : ∀ t, (m.trace t).feedback=CommonResponse.nsq (psi t)) :
    PillarNecessity.Governor m :=
 UnitaryPillars.feedback_governor m (fun _ => SplitUpdate.update e Q tau) psi
   (fun _ => SplitUpdate.update_unitary e Q tau hq) hs hf

/-- **With the hop removed the pair winds apart** (`noHop_pair`, `uncoupled_not_locked`). -/
theorem noHop_unlocks (d : ℝ) (hd : d ≠ 0) (v : Sites → ℂ)
    (hboth : restPair v 0 ≠ 0 ∧ restPair v 1 ≠ 0) :
    ¬ LockedRatio (fun t => restPair (noHop d t *ᵥ v)) := by
  have h : (fun t => restPair (noHop d t *ᵥ v)) = uncoupled d 0 (restPair v) := by
    funext t
    exact noHop_pair d t v
  rw [h]
  exact uncoupled_not_locked d 0 hd _ hboth.1 hboth.2

end PMAction.Execution.RestProtocol
