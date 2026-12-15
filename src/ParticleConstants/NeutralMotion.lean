import E8Action.Execution.MovingRecord
import E8Action.ChiralityConvention
import ParticleSubstrate.RootFermion

/-! Protocol on the two spin components of the weak wall.
The transverse kinetic coefficient disappears at rest. -/
noncomputable section
namespace ParticleConstants.NeutralMotion
open Matrix E8Action E8Action.ConcreteFermion E8Action.ChiralityConvention
open E8Action.Execution E8Action.Execution.MovingRecord
open PersistenceMechanics.UnitaryPillars PersistenceMechanics.Execution

/-- The existing two-component generator restricted to the weak wall.
Here both arguments are components of motion. -/
theorem spin_action (z x : ℝ) (r : Fin 2 → ℂ) :
    lineHamiltonian ![-x,0,-z] 0 *ᵥ physicalBackground r =
      physicalBackground (recordGenerator z x *ᵥ r) := by
  rw [physicalBackground_apply, physicalBackground_apply]
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [lineHamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.hop,
      DomainWallSpectrum.plus, kineticVector, alpha, beta, gamma, fromBlocks,
      recordGenerator, generator, mulVec, vecMul, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three, Fin.sum_univ_two, one_apply, Sum.elim] <;> ring

theorem spin_mode (z x : ℝ) :
    lineHamiltonian ![-x,0,-z] 0 *ᵥ physicalBackground (lightMode z x) =
      (lightEnergy z x : ℂ) • physicalBackground (lightMode z x) := by
  rw [spin_action, light_mode, physicalBackground_apply, physicalBackground_apply]
  funext i
  rcases i with i | i <;> fin_cases i <;> simp <;> ring

/-- A moving execution on the full line, with the actual restricted
spin generator supplying Protocol. No independent protocol is attached. -/
theorem persists (z x τ : ℝ) (hz : z ≠ 0) (hx : x ≠ 0) (hτ : 0 < τ)
    (hb : lightEnergy z x * τ ≤ Real.pi) :
    let v := physicalBackground (lightMode z x)
    let H := lineHamiltonian ![-x,0,-z] 0
    let p := movingProtocol z x (lightEnergy z x) hz (lightMode z x) (lightMode_both z x hx)
    (∀ i, v (.inl i) = 0) ∧ WallChiralCurrent.projector *ᵥ v = v ∧
    hamiltonian 0 0 *ᵥ v = 0 ∧
    ∃ a : AdmittedExecution ℝ UnitaryProtocol, a.Persists ∧ a.model.protocol = p ∧
      ∀ n, a.model.trace n = ModeRecord.modeRead v (lightEnergy z x * τ)
        ((ModeRecord.modeTick H τ)^[n] (0,v)) := by
  intro v H p
  have hn : 0 < CommonResponse.nsq v := by
    rw [ModeRecord.nsq_eq]
    apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    refine ⟨Sum.inr 2, Finset.mem_univ _, Complex.normSq_pos.mpr ?_⟩
    simp [v, physicalBackground_apply, lightMode, hx]
  have ht := mul_pos (lightEnergy_pos z x hx) hτ
  let a := ModeRecord.modeRecord H v _ (spin_mode z x) hn p τ ht
  refine ⟨by simp [v, physicalBackground_apply], weak_acts_on_reference _,
    physicalBackground_kernel _, a, ?_, rfl, a.reads_trace⟩
  exact RestExecution.restExecution_persists p
    (movingProtocol_coherent z x _ hz _ _ hx) _ ht hb

/-- In contrast, nonzero equal detuning precludes a mode confined to
either wall, even for a general kinetic vector. -/
theorem detuned_support (w : Fin 3 → ℝ) (d : ℝ) (hd : d ≠ 0)
    (E : ℂ) (v : Sites → ℂ) (hv : v ≠ 0) (he : lineHamiltonian w d *ᵥ v = E • v) :
    (fun i => v (Sum.inl i)) ≠ 0 ∧ (fun i => v (Sum.inr i)) ≠ 0 := by
  have h0 := congrFun he (Sum.inl 2)
  have h1 := congrFun he (Sum.inl 3)
  have h2 := congrFun he (Sum.inr 0)
  have h3 := congrFun he (Sum.inr 1)
  norm_num [lineHamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.hop,
    DomainWallSpectrum.back, DomainWallSpectrum.plus, DomainWallSpectrum.minus,
    kineticVector, alpha, beta, gamma, fromBlocks, mulVec, vecMul, dotProduct,
    Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_three, one_apply] at h0 h1 h2 h3
  constructor
  · intro hl
    have hz (i) : v (Sum.inl i) = 0 := congrFun hl i
    simp [hz] at h0 h1
    simp [hz, h0, h1, hd] at h2 h3
    apply hv
    funext i
    rcases i with i | i <;> fin_cases i <;> simp [hz, h0, h1, h2, h3]
  · intro hr
    have hz (i) : v (Sum.inr i) = 0 := congrFun hr i
    simp [hz] at h2 h3
    simp [hz, h2, h3, hd] at h0 h1
    apply hv
    funext i
    rcases i with i | i <;> fin_cases i <;> simp [hz, h0, h1, h2, h3]

open ParticleSubstrate ParticleSubstrate.WilsonRoots ParticleSubstrate.FixedWalk

/-- At the fixed massless tuning any nonzero kinetic vector detunes both
walls. This is a momentum correction, vanishing at rest. -/
theorem fixed_support (k : Fin 3 → ℝ) (hk : vector fixedRates k ≠ 0)
    (E : ℂ) (v : Sites → ℂ) (hv : v ≠ 0)
    (he : WilsonRoots.hamiltonian fixedRates fixedWilsonPoint k *ᵥ v = E • v) :
    (fun i => v (Sum.inl i)) ≠ 0 ∧ (fun i => v (Sum.inr i)) ≠ 0 := by
  rw [RootFermion.root_is_line] at he
  refine detuned_support _ _ ?_ E v hv he
  intro h
  rw [RootFermion.scalar_fixed, fixedWilsonPoint_eq, Fin.sum_univ_three] at h
  have hp (i j : Fin 3) : Real.cos (k i) * Real.cos (k j) ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    simpa using mul_le_mul (Real.abs_cos_le_one (k i)) (Real.abs_cos_le_one (k j))
      (abs_nonneg _) (by norm_num)
  have hb := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hp 0 1) (hp 0 2)) (hp 1 2)) (Real.sqrt_nonneg 2)
  apply hk
  funext i
  have hc : Real.cos (k i) = 1 := by
    have h0 : Real.cos (k 0) = 1 := by linarith [Real.cos_le_one (k 0), Real.cos_le_one (k 1), Real.cos_le_one (k 2)]
    have h1 : Real.cos (k 1) = 1 := by linarith [Real.cos_le_one (k 1), Real.cos_le_one (k 2)]
    have h2 : Real.cos (k 2) = 1 := by linarith [Real.cos_le_one (k 2)]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hs : Real.sin (k i) = 0 := by
    have e := Real.sin_sq_add_cos_sq (k i)
    rw [hc] at e
    nlinarith
  simp [RootFermion.vector_fixed, hs]

end ParticleConstants.NeutralMotion
