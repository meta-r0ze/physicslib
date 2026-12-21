import HadronAction.PionExecution
import PersistenceMechanics.Execution.Link

/-! ### Open-pair calibration

The binding has two components. Each endpoint already has two wall
amplitudes. Test the direct lift acting on the endpoint index at each
wall, after the intrinsic ticks. This identification is a test, since
coherence alone supplies no embedding. The gate needs no extra memory. -/
noncomputable section
namespace HadronAction.PionExecution
open PersistenceMechanics.Execution PersistenceMechanics.UnitaryPillars
open E8Action.Execution.MovingRecord E8Action.Execution.ModeRecord Matrix
open HadronSubstrate.ChannelShares

private abbrev Port := ℕ × (Fin 2 → ℂ)
private abbrev Ports := Port × Unit × Port
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private def act (U : Mat) (x : Ports) : Ports :=
  let y := fun j => U *ᵥ ![x.1.2 j,x.2.2.2 j]
  ((x.1.1,fun j => y j 0),(),(x.2.2.1,fun j => y j 1))

private theorem undo (V U : Mat) (h : V * U = 1) (x : Ports) :
    act V (act U x) = x := by
  have e (v : Fin 2 → ℂ) : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
  simp only [act,e,mulVec_mulVec,h,one_mulVec]
  rfl

private def gate (X : Mat) : Equiv.Perm Ports where
  toFun := act (NormedSpace.exp X)
  invFun := act (NormedSpace.exp (-X))
  left_inv := undo _ _ (by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left]; simp)
  right_inv := undo _ _ (by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right]; simp)

variable (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
  (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)

def pionLink : (pion0Execution q τ hτ ov hov d hd θ hθ).Link where
  left := 0
  right := 1
  distinct := by decide
  B := Unit
  initial := ()
  gate p := gate ((-Complex.I * (τ : ℂ)) • generator p.a p.b p.J)

/-- On each pair of post-tick amplitudes proportional to the occupied
binding vector the exchange supplies exactly this phase. The slot clocks
are untouched. This is a relative mode, not a sum of constituent prices. -/
theorem binding_mode (l r : Port) (j : Fin 2) (z : ℂ)
    (h : ![l.2 j,r.2 j] = z • openPairBinding.v) :
    let y : Ports := (pionLink q τ hτ ov hov d hd θ hθ).gate openPairBinding (l,(),r)
    y.1.1 = l.1 ∧ y.2.2.1 = r.1 ∧
    ![y.1.2 j,y.2.2.2 j] =
      Complex.exp (((-(lightEnergy 1 unitShare * τ) : ℝ) : ℂ) * Complex.I) • ![l.2 j,r.2 j] := by
  refine ⟨rfl,rfl,?_⟩
  let U := modeUpdate (recordGenerator 1 unitShare) τ
  have e (v : Fin 2 → ℂ) : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
  refine (e (U *ᵥ ![l.2 j,r.2 j])).trans ?_
  change ![l.2 j,r.2 j] = z • lightMode 1 unitShare at h
  unfold U
  rw [h,mulVec_smul,modeUpdate_mode _ _ _ _ (light_mode 1 unitShare),smul_comm]

/-- For equal intrinsic generators, the separable collective mode has
one intrinsic phase times the exchange phase. This vector is a spectral
test, not a replacement for the occupied initial state. -/
theorem joint_mode (p : LightParams) (j : Fin 2) :
    let v := lightMode p.ε p.m
    let s : LineSlots 2 := fun i => (0,openPairBinding.v i • v)
    let c := pion0Execution (fun _ => p) τ hτ ov hov d hd θ hθ
    let b := pionLink (fun _ => p) τ hτ ov hov d hd θ hθ
    let y : LineSlots 2 := (c.coupledTick b (s,())).1
    ![(y 0).2 j,(y 1).2 j] =
      Complex.exp (((-(lightEnergy 1 unitShare * τ) : ℝ) : ℂ) * Complex.I) •
      ((Complex.exp (((-(lightEnergy p.ε p.m * τ) : ℝ) : ℂ) * Complex.I) * v j) •
        openPairBinding.v) := by
  intro v s c b y
  let z := Complex.exp (((-(lightEnergy p.ε p.m * τ) : ℝ) : ℂ) * Complex.I) * v j
  let x : LineSlots 2 := c.tick s
  have h : ![(x 0).2 j,(x 1).2 j] = z • openPairBinding.v := by
    have hh (i : Fin 2) : (x i).2 j = z * openPairBinding.v i := by
      change (modeUpdate (recordGenerator p.ε p.m) τ *ᵥ (openPairBinding.v i • lightMode p.ε p.m)) j = _
      rw [mulVec_smul,modeUpdate_mode _ _ _ _ (light_mode p.ε p.m)]
      exact mul_comm _ _
    rw [hh,hh]
    funext i; fin_cases i <;> rfl
  have hg := (binding_mode (fun _ => p) τ hτ ov hov d hd θ hθ (x 0) (x 1) j z h).2.2
  rw [h] at hg
  exact (congrArg (fun a : Ports => ![a.1.2 j,a.2.2.2 j]) (c.ports b (s,()))).trans hg

/-- Equal light parameters give equal initial ports. A nonzero equal
pair cannot be an eigenvector of the opposite-drive binding generator.
In particular this applies at wall zero, where the amplitude is m. -/
theorem equal_start_obstruction (z : ℂ) (hz : z ≠ 0) (lam : ℂ) :
    recordGenerator 1 unitShare *ᵥ ![z,z] ≠ lam • ![z,z] := by
  intro h
  have a := congrFun h 0
  have b := congrFun h 1
  simp [recordGenerator,generator,mulVec,dotProduct,Fin.sum_univ_two] at a b
  apply hz
  linear_combination (1/2 : ℂ) * a - (1/2 : ℂ) * b

end HadronAction.PionExecution
