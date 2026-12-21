import HadronAction.PionLink
import PersistenceMechanics.TickRegistration

/-! ### Which work is visible to the neutral pion link?

The direct lift stores no extra state between ticks. All results about
landings below concern only that register, never the two moving ports. -/
noncomputable section
namespace HadronAction.PionExecution
open PersistenceMechanics Execution PillarNecessity TickRegistration
open E8Action.Execution MovingRecord
open HadronSubstrate.ChannelShares Matrix

variable (q : Fin 2 → LightParams) (τ : ℝ) (hτ : 0 < τ)
  (ov : ℝ) (hov : 0 ≤ ov) (d : ℝ) (hd : d ≠ 0) (θ : ℝ) (hθ : 0 < θ)

/-- On the link alone there is no distinct off-refresh Toll landing,
regardless of the number or types of operations within a tick. -/
theorem link_landings {T : Type} [DecidableEq T]
    (word : List (Step T (pionLink q τ hτ ov hov d hd θ hθ).B)) :
    registered () word = ∅ :=
  return_free _ _ (fun _ _ => Subsingleton.elim _ _)

/-- The register has one state. Map exactly cancels the model's drift
and reserve balance fixes intake to demand. Neither identity counts
repair visits. The radius is a perturbation test on the read model. -/
theorem link_balance
    (a : (pion0Execution q τ hτ ov hov d hd θ hθ).Maintenance
      (pionLink q τ hτ ov hov d hd θ hθ)) :
    let m := a.model
    m.intake = m.demand ∧
    m.mapGain * ((m.trace 0).record - m.reference) = m.drift := by
  intro m
  have ht : m.trace 1 = m.trace 0 :=
    (a.reads 1).trans ((congrArg a.read (by change (_ : Unit) = _; exact Subsingleton.elim _ _)).trans (a.reads 0).symm)
  have hr := m.reserve_step 0
  have hm := m.record_step 0
  rw [show 0 + 1 = (1 : ℕ) by rfl, ht] at hr hm
  constructor <;> linarith

/-- Countermodels, not an assigned price. Use the constant trace of
the saturated rest witness for every p. Its restoration, perturbation
window and binding stay fixed. Changing both flows by the same amount
preserves the reserve equation. Even with the same tick duration and
all six pillars the funded price ranges over the full overhead interval. -/
theorem link_price_free (p : ℝ) (hp : 0 ≤ p) (hf : p ≤ ov) :
    let c := pion0Execution q τ hτ ov hov d hd θ hθ
    let b := pionLink q τ hτ ov hov d hd θ hθ
    ∃ a : c.Maintenance b, (c.linkRecord b a).Persists ∧
      a.model.demand = p ∧ a.model.tollFloor = τ ∧
      a.model.trace = RestExecution.trace Real.pi := by
  intro c b
  let base := RestExecution.model openPairBinding Real.pi Real.pi_pos
  have hbase := RestExecution.restExecution_persists openPairBinding openPairBinding_coherent
    Real.pi Real.pi_pos le_rfl
  let m : Model ℝ UnitaryPillars.UnitaryProtocol := { base with
    demand := p
    demand_nonneg := hp
    intake := p
    intake_nonneg := hp
    reserve_step := by intro t; simp [base, RestExecution.model, RestExecution.trace]
    tollFloor := τ
    toll_nonneg := hτ.le }
  let a : c.Maintenance b := {
    model := m
    read := fun _ => RestExecution.trace Real.pi 0
    reads := by intro t; change RestExecution.trace Real.pi t = _; simp [RestExecution.trace]
    protocol := rfl
    funded := hf }
  refine ⟨a,⟨hbase.1,?_,hbase.2.2⟩,rfl,rfl,rfl⟩
  intro dt had T
  obtain ⟨N,hN⟩ := Pillars.toll_excludes_zeno hτ (fun k => (had k).2) T
  exact ⟨N,hN N le_rfl⟩

/-- The canonical (unnormalized) light vector determines its energy.
Thus scaling both of its components scales its energy. -/
private theorem light_identity (p : LightParams) :
    let E := lightEnergy p.ε p.m
    p.m^2 + (E-p.ε)^2 = 2*E*(E-p.ε) := by
  intro E
  have he : E^2 = p.ε^2 + p.m^2 := lightEnergy_sq _ _
  nlinarith

/-- The two initial ports need not have identical parameters. At equal
energy, proportionality at both walls forces equal amplitudes, already
excluded by equal_start_obstruction. No normalization or rotation of
the occupied start is implicit in the inventory. -/
theorem occupied_obstruction (p r : LightParams)
    (he : lightEnergy p.ε p.m = lightEnergy r.ε r.m) :
    ¬ ∀ j : Fin 2, ∃ z : ℂ,
      ![lightMode p.ε p.m j, lightMode r.ε r.m j] = z • openPairBinding.v := by
  intro h
  let k := (lightEnergy 1 unitShare - 1) / unitShare
  have hk (j : Fin 2) :
      lightMode r.ε r.m j = (k : ℂ) * lightMode p.ε p.m j := by
    obtain ⟨z,hz⟩ := h j
    change _ = z • lightMode 1 unitShare at hz
    have a : lightMode p.ε p.m j = z * unitShare := congrFun hz 0
    have b : lightMode r.ε r.m j = z * ((lightEnergy 1 unitShare : ℂ) - 1) := by
      simpa [lightMode] using congrFun hz 1
    rw [a,b]
    unfold k
    push_cast
    have hn := Complex.ofReal_ne_zero.mpr unitShare_ne_zero
    field_simp
  have hm : r.m = k * p.m := by
    exact_mod_cast (show (r.m : ℂ) = (k : ℂ) * p.m from hk 0)
  have hy : lightEnergy r.ε r.m - r.ε = k * (lightEnergy p.ε p.m - p.ε) := by
    exact_mod_cast (show (lightEnergy r.ε r.m : ℂ) - r.ε =
      (k : ℂ) * ((lightEnergy p.ε p.m : ℂ) - p.ε) from hk 1)
  have hn : lightEnergy r.ε r.m - r.ε ≠ 0 := by
    intro e
    have a := light_identity r
    dsimp only at a
    rw [e] at a
    nlinarith [sq_pos_of_ne_zero r.hm]
  have eq : k = 1 := by
    have a := light_identity p
    have b := light_identity r
    dsimp only at a b
    have hz : 2 * lightEnergy r.ε r.m * (lightEnergy r.ε r.m - r.ε) * (k-1) = 0 := by
      rw [hy,← he,hm] at b
      rw [hy,← he]
      linear_combination b - k^2 * a
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (lightEnergy_pos _ _ r.hm).ne') hn))
  obtain ⟨z,hz⟩ := h 0
  rw [hk,eq,Complex.ofReal_one,one_mul] at hz
  apply equal_start_obstruction _ (lightMode_both _ _ p.hm).1 (lightEnergy 1 unitShare)
  rw [hz]
  change recordGenerator 1 unitShare *ᵥ (z • lightMode 1 unitShare) = _
  rw [Matrix.mulVec_smul,light_mode,smul_comm]
  rfl

end HadronAction.PionExecution
