import E8Action.Execution.MovingRecord
import ParticleSubstrate.RootFermion

/-! Exact light pair on the fixed Wilson walk at zero rest gap. -/
noncomputable section
namespace ParticleConstants.NeutralAxial
open Matrix E8Action E8Action.ConcreteFermion E8Action.DetuningGap
open E8Action.Execution E8Action.Execution.MovingRecord
open ParticleSubstrate ParticleSubstrate.WilsonRoots ParticleSubstrate.FixedWalk
open PersistenceMechanics.UnitaryPillars PersistenceMechanics.Execution

/-- The two kinetic signs on spin indices 0 and 2. The two columns
have disjoint support and the same squared length d² + g². -/
def liftPair (d : ℝ) (r : Fin 2 → ℂ) : Sites → ℂ :=
  let g := (lightGap d : ℂ)
  Sum.elim ![(d:ℂ)*r 0,0,g*r 1,0] ![g*r 0,0,(d:ℂ)*r 1,0]

theorem restriction (z d : ℝ) (r : Fin 2 → ℂ) :
    lineHamiltonian ![0,0,z] d *ᵥ liftPair d r =
      liftPair d (recordGenerator z (lightGap d) *ᵥ r) := by
  have hg : (d:ℂ)^2 = (lightGap d:ℂ) * ((lightGap d:ℂ)+1) := by
    exact_mod_cast (gap_relation d).symm
  funext i
  rcases i with i | i <;> fin_cases i <;>
    norm_num [lineHamiltonian, DomainWallSpectrum.H, DomainWallSpectrum.hop,
      DomainWallSpectrum.back, DomainWallSpectrum.plus, DomainWallSpectrum.minus,
      kineticVector, alpha, beta, gamma, fromBlocks, recordGenerator, generator,
      liftPair, mulVec, vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, one_apply, Sum.elim]
  all_goals first | ring1 | linear_combination r 0 * hg | linear_combination r 1 * hg

/-- Along a lattice axis the flip required for motion is supplied by
curvature. The bare tuning remains exactly the fixed massless point. -/
theorem persists (t τ : ℝ) (hτ : 0 < τ)
    (hz : -(velocity fixedRates * Real.sin t) ≠ 0)
    (hd : curvature fixedRates * (Real.cos t - 1) ≠ 0)
    (hb : lightEnergy (-(velocity fixedRates * Real.sin t))
      (lightGap (curvature fixedRates * (Real.cos t - 1))) * τ ≤ Real.pi) :
    let z := -(velocity fixedRates * Real.sin t)
    let d := curvature fixedRates * (Real.cos t - 1)
    let g := lightGap d
    let H := WilsonRoots.hamiltonian fixedRates fixedWilsonPoint (Pi.single 2 t)
    let v := liftPair d (lightMode z g)
    lightGap (W fixedRates - fixedWilsonPoint) = 0 ∧ g ≠ 0 ∧
    H *ᵥ v = (lightEnergy z g : ℂ) • v ∧
    ∃ a : AdmittedExecution ℝ UnitaryProtocol, a.Persists ∧
      a.model.protocol.J = (g:ℂ) ∧
      ∀ n, a.model.trace n = ModeRecord.modeRead v (lightEnergy z g * τ)
        ((ModeRecord.modeTick H τ)^[n] (0,v)) := by
  intro z d g H v
  have hg : g ≠ 0 := by
    intro h
    have e := gap_relation d
    change lightGap d = 0 at h
    rw [h, zero_mul] at e
    exact hd (sq_eq_zero_iff.mp e.symm)
  have he : H *ᵥ v = (lightEnergy z g : ℂ) • v := by
    have hw : vector fixedRates (Pi.single 2 t) = ![0,0,z] := by
      rw [vector_axis]
      funext i
      fin_cases i <;> simp [z]
    unfold H v
    rw [RootFermion.root_is_line, hw, scalar_axis, fixedWilsonPoint, add_sub_cancel_left]
    change lineHamiltonian ![0,0,z] d *ᵥ liftPair d (lightMode z g) = _
    rw [restriction]
    change liftPair d (recordGenerator z g *ᵥ lightMode z g) = _
    rw [light_mode]
    funext i
    rcases i with i | i <;> fin_cases i <;> simp [liftPair] <;> ring
  have hn : 0 < CommonResponse.nsq v := by
    rw [ModeRecord.nsq_eq]
    apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    refine ⟨Sum.inl 0, Finset.mem_univ _, Complex.normSq_pos.mpr ?_⟩
    simp [v, liftPair, lightMode, hg, show d ≠ 0 from hd]
  have ht := mul_pos (lightEnergy_pos z g hg) hτ
  let p := movingProtocol z g (lightEnergy z g) hz (lightMode z g) (lightMode_both z g hg)
  let a := ModeRecord.modeRecord H v _ he hn p τ ht
  refine ⟨by rw [fixedWilsonPoint, sub_self, light_gap_zero], hg, he, a, ?_, rfl, a.reads_trace⟩
  exact RestExecution.restExecution_persists p
    (movingProtocol_coherent z g _ hz _ _ hg) _ ht hb

open Filter Topology

/-- Every positive tick, including recordTick, admits moving examples with
arbitrarily small nonzero kinetic exchange on the continuous momentum cell. -/
theorem no_floor (τ f : ℝ) (hτ : 0 < τ) (hf : 0 < f) :
    ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧
      let z := -(velocity fixedRates * Real.sin t)
      let d := curvature fixedRates * (Real.cos t - 1)
      let g := lightGap d
      let H := WilsonRoots.hamiltonian fixedRates fixedWilsonPoint (Pi.single 2 t)
      let v := liftPair d (lightMode z g)
      ∃ a : AdmittedExecution ℝ UnitaryProtocol, a.Persists ∧
        a.model.protocol.J = (g:ℂ) ∧
        0 < ‖a.model.protocol.J‖ ∧ ‖a.model.protocol.J‖ < f ∧
        ∀ n, a.model.trace n = ModeRecord.modeRead v (lightEnergy z g * τ)
          ((ModeRecord.modeTick H τ)^[n] (0,v)) := by
  let g := fun t : ℝ => lightGap (curvature fixedRates * (Real.cos t - 1))
  let e := fun t : ℝ => lightEnergy (-(velocity fixedRates * Real.sin t)) (g t) * τ
  have hg : Continuous g := by unfold g lightGap; fun_prop
  have he : Continuous e := by unfold e lightEnergy; fun_prop
  have hg0 : g 0 = 0 := by simp [g, light_gap_zero]
  have he0 : e 0 = 0 := by simp [e, lightEnergy, hg0]
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), g t < f := hg.continuousAt.eventually
    (gt_mem_nhds (show g 0 < f by rwa [hg0]))
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), e t < Real.pi := he.continuousAt.eventually
    (gt_mem_nhds (show e 0 < Real.pi by rw [he0]; exact Real.pi_pos))
  obtain ⟨t, ⟨⟨hs',hb'⟩,ht⟩,hm⟩ := (((hs.and hb).and
    (eventually_lt_nhds Real.pi_pos)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).and eventually_mem_nhdsWithin |>.exists
  have ht0 : 0 < t := hm
  have hz : -(velocity fixedRates * Real.sin t) ≠ 0 := by
    rw [fixed_constraints.2.1, one_mul]
    exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht0 ht).ne'
  have hd : curvature fixedRates * (Real.cos t - 1) ≠ 0 := by
    have hc : Real.cos t ≠ 1 := by
      intro h
      have hsin := Real.sin_pos_of_pos_of_lt_pi ht0 ht
      have hsq := Real.sin_sq_add_cos_sq t
      rw [h] at hsq
      nlinarith
    apply mul_ne_zero _ (sub_ne_zero.mpr hc)
    norm_num [curvature, fixedRates]
    positivity
  obtain ⟨_, hn, _, a, ha, hj, hr⟩ := persists t τ hτ hz hd hb'.le
  refine ⟨t,ht0,ht,a,ha,hj,?_,?_,hr⟩
  · rw [hj]
    exact norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hn)
  · rw [hj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gap_le _).1]
    exact hs'

end ParticleConstants.NeutralAxial
