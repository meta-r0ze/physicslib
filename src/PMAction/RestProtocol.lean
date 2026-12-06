import PMAction.RestExecution
import PMAction.ReferenceDetuning
import PMAction.LocalUnitary
import PMAction.AlignedRestPhase

/-!
# The record's Protocol at rest, from the reference-detuning Hamiltonian

At rest the two walls carry detunings `d` (first wall) and `0` (the reference wall):
`ReferenceDetuning.Hw d 0 = [[d beta, hop], [back, 0]]`. The hop is a 4x4 block with a kernel
(KA `SectorPillarsCPG.hop_has_kernel`), so the walls are not one scalar pair. They contain one:

* the first wall's `beta = +1` state `e0 + e2` (`restPair` component 0) has energy `d` under
  `d beta`;
* the reference wall's site `0` (`restPair` component 1) is fixed with the hop removed;
* the hop joins them: `hop` sends reference site 0 to first-wall site 2, `back` returns it.

`Hs d s` scales the hop by `s` (`Hs_one`: `s = 1` is `Hw d 0`). With the hop removed the update
is `noHop d t = [[rotation beta (-d t), 0], [0, 1]]` (the closed form of `exp(-i t d beta)`,
`beta^2 = 1`; the same flow as KA `remove_hop_breaks_relative`), and on the pair it is exactly the
uncoupled flow with drives `d`, `0` (`noHop_pair`). So the pair is a
`UnitaryPillars.UnitaryProtocol` (`restProtocol`): coherent iff the hop is present
(`restProtocol_coherent`, `restProtocol_needs_hop`).

`restMode`: an actual eigenmode of `Hw d 0`, energy `sqrt(d^2 + 1)` (`rest_mode`), with both pair
components nonzero (`restMode_both`). With it the record at rest is a complete admitted execution:
`rest_record_persists`, `rest_record_six_pillars` (Protocol: the hop is present).

`restRecord`: the same execution on its substrate state, the clock and the occupied amplitude;
the feedback reading is the amplitude norm (conserved: `nsq_phase`).
-/

noncomputable section
namespace PMAction.RestProtocol
open Matrix ConcreteFermion PersistenceMechanics.PillarNecessity PersistenceMechanics.UnitaryPillars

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

The state is the clock and the occupied amplitude `(n, psi) : ℕ × (Sites → ℂ)`, starting at
`(0, restMode d)`. One tick advances the clock and applies the full update
`restUpdate d tau = exp(-i tau Hw d 0)`; on the mode it is the phase `exp(-i E tau)`
(`restUpdate_mode`), so the eigenphase per tick is `theta = E tau`. The reading takes the reserve
from the clock and the feedback from the amplitude norm, relative to the start. The norm is
conserved (`nsq_phase`), so the feedback reads `1` at every tick: Governor is read from the
amplitude itself (`restRecord`, `restRecord_six_pillars`). -/

/-- The amplitude norm squared. -/
def nsq (v : Sites → ℂ) : ℝ := (star v ⬝ᵥ v).re

theorem phase_unit (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- **A phase keeps the norm.** -/
theorem nsq_phase (x : ℝ) (v : Sites → ℂ) :
    nsq (Complex.exp ((x : ℂ) * Complex.I) • v) = nsq v := by
  unfold nsq
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, phase_unit, one_smul]

theorem nsq_eq (v : Sites → ℂ) : nsq v = ∑ i, Complex.normSq (v i) := by
  unfold nsq
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply, Complex.mul_re] <;> ring

theorem nsq_restMode_pos (d : ℝ) : 0 < nsq (restMode d) := by
  rw [nsq_eq]
  have h := Finset.single_le_sum (f := fun i => Complex.normSq (restMode d i))
    (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ (Sum.inl 2))
  have h2 : restMode d (Sum.inl 2) = 1 := by simp [restMode]
  simp only [h2, Complex.normSq_one] at h
  linarith

/-- The full one-tick update of duration `tau` on the actual rest Hamiltonian. -/
def restUpdate (d τ : ℝ) : Matrix Sites Sites ℂ :=
  NormedSpace.exp ((-Complex.I * (τ : ℂ)) • ReferenceDetuning.Hw d 0)

/-- **On the occupied mode the full update is its phase** `exp(-i E tau)`
(`AlignedRestPhase.exponential_eigenvector`). -/
theorem restUpdate_mode (d τ : ℝ) :
    restUpdate d τ *ᵥ restMode d =
      Complex.exp (((-(restEnergy d * τ) : ℝ) : ℂ) * Complex.I) • restMode d := by
  rw [restUpdate, AlignedRestPhase.exponential_eigenvector _ _ _ _ (rest_mode d)]
  congr 2
  push_cast
  ring

/-- The occupied amplitude after `t` ticks. -/
def restAmplitude (d τ : ℝ) (t : ℕ) : Sites → ℂ :=
  Complex.exp (((-(restEnergy d * τ * t)) : ℝ) * Complex.I) • restMode d

/-- One tick: the clock advances and the full update acts on the amplitude. -/
def recordTick (d τ : ℝ) (s : ℕ × (Sites → ℂ)) : ℕ × (Sites → ℂ) :=
  (s.1 + 1, restUpdate d τ *ᵥ s.2)

theorem recordTick_iterate (d τ : ℝ) (t : ℕ) :
    (recordTick d τ)^[t] (0, restMode d) = (t, restAmplitude d τ t) := by
  induction t with
  | zero => simp [restAmplitude]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [recordTick, restAmplitude, Matrix.mulVec_smul, restUpdate_mode, smul_smul,
      ← Complex.exp_add, Nat.cast_succ]
    congr 3
    push_cast
    ring

/-- The reading: reserve from the clock, feedback the norm relative to the start. -/
def recordRead (d θ : ℝ) (s : ℕ × (Sites → ℂ)) : State ℝ :=
  ⟨(s.1 : ℝ) * (Real.pi - θ), 0, θ, nsq s.2 / nsq (restMode d)⟩

/-- **The record at rest on its substrate state**: clock and occupied amplitude under the full
update of duration `tau`; the eigenphase per tick is `theta = E tau`, `E = sqrt(d^2 + 1)`. -/
def restRecord (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ) :
    AdmittedExecution ℝ UnitaryProtocol where
  Sub := ℕ × (Sites → ℂ)
  tick := recordTick d τ
  start := (0, restMode d)
  read := recordRead d (restEnergy d * τ)
  model := RestExecution.model (actualRestProtocol d hd) (restEnergy d * τ)
    (mul_pos (restEnergy_pos d) hτ)
  reads_trace := by
    intro t
    rw [recordTick_iterate]
    simp only [recordRead, restAmplitude, nsq_phase, div_self (nsq_restMode_pos d).ne']
    rfl

/-- **The record at rest has all six pillars** when its eigenphase per tick is at most `pi`. -/
theorem restRecord_six_pillars (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ)
    (hπ : restEnergy d * τ ≤ Real.pi) :
    let m := (restRecord d hd τ hτ).model
    Capacity m ∧ Margin m ∧ Map m ∧ Protocol m ∧ Toll m ∧ Governor m :=
  (restRecord d hd τ hτ).six_pillars (rest_record_persists d hd _ _ hπ)

end PMAction.RestProtocol
