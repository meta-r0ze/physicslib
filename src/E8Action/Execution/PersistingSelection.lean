import E8Action.OtherWallStationary
import E8Action.Execution.MovingRecord

/-!
# Economy over persisting options: the lightest mass is a floor

`OtherWallStationary.economy_selects` ranks every (flip, light state) pair by a price that is zero
exactly on stationary states, and picks the stationary ones: the flip on the cycle resonance, the
lightest wire mode massless. In the fixed-exchange two-wall moving model that mode cannot persist:
with zero light mass its walls are uncoupled (`MovingRecord.null_mode_decoheres`). (With
momentum-dependent exchange a zero-rest-gap record can persist, ParticleConstants `NeutralAxial`;
so the mass comes from the floor below, not from persistence in motion.) Economy ranks options by persistence, so
the options it compares are the persisting ones. For a moving record they are the non-stationary
states (`MovingPersists`).

* `shift_flip`: moving the flip by `t` adds `t kappa_R v` to the light action.
* `near_resonance`, `near_resonance_moving`: off the resonance by `t != 0`, the resonant null vector
  is a persisting option, with price `|t|^2 C`, `C > 0` (`near_resonance_price`).
* `no_persisting_minimum`: so among persisting options the energy price has no minimum: every
  persisting option is undercut by one nearer the resonance. Economy over persisting options selects
  nothing on a continuum of prices.
* `floor_selects`: with a price floor `f` on persisting options, the options at the floor are
  selected.

This is `PersistenceMechanics.FloorSelection` (`no_floor_no_selection`, `floor_selects`) on the wire.
So a selection exists only if the substrate prices persisting options with a positive floor, and then
the lightest moving mode sits at that floor. The floor is the lightest mass of the protocol. Its
value (a discrete event price; FC's electron Margin floor is one event per refresh) is not derived
here.
-/

noncomputable section
namespace E8Action.Execution.PersistingSelection
open Matrix E8Action.DetunedWire E8Action.ReferenceWallRotation E8Action.OtherWallStationary

/-- An option persists as a moving record when its light state is not stationary. -/
def MovingPersists (κR κO : Fin 3 → ℂ) (δ : ℂ) (v : Fin 3 → ℂ) : Prop :=
  detunedWireOperator δ κR κO *ᵥ v ≠ 0

/-- **Moving the flip by `t` adds `t kappa_R v`.** -/
theorem shift_flip (δ t : ℂ) (κR κO : Fin 3 → ℂ) (v : Fin 3 → ℂ) :
    detunedWireOperator (δ + t) κR κO *ᵥ v =
      detunedWireOperator δ κR κO *ᵥ v + t • (fun i => κR i * v i) := by
  have hM : detunedWireOperator (δ + t) κR κO =
      detunedWireOperator δ κR κO + t • diagonal κR := by
    simp only [detunedWireOperator, X, add_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    abel
  rw [hM, Matrix.add_mulVec, Matrix.smul_mulVec]
  congr 2
  funext i
  simp [Matrix.mulVec_diagonal]

/-- Off the resonance by `t`, the resonant null vector's light action is `t kappa_R v`. -/
theorem near_resonance (δ : ℂ) (κR κO : Fin 3 → ℂ) (hδ0 : δ ≠ 0)
    (hδ : δ ^ 3 = -(κO 0 * κO 1 * κO 2)) (t : ℂ) :
    detunedWireOperator (δ + t) κR κO *ᵥ nullVec δ κO =
      t • (fun i => κR i * nullVec δ κO i) := by
  rw [shift_flip, null_vector δ κR κO hδ0 hδ, zero_add]

/-- **Off the resonance the null vector persists in motion.** -/
theorem near_resonance_moving (δ : ℂ) (κR κO : Fin 3 → ℂ) (hR : ∀ i, κR i ≠ 0) (hδ0 : δ ≠ 0)
    (hδ : δ ^ 3 = -(κO 0 * κO 1 * κO 2)) (t : ℂ) (ht : t ≠ 0) :
    MovingPersists κR κO (δ + t) (nullVec δ κO) := by
  intro h
  have h0 := congrFun h 0
  rw [near_resonance δ κR κO hδ0 hδ] at h0
  simp [nullVec, ht, hR 0] at h0

/-- The price of the null vector off the resonance by a real `s`: `s^2 C`. -/
theorem near_resonance_price (δ : ℂ) (κR κO : Fin 3 → ℂ) (hδ0 : δ ≠ 0)
    (hδ : δ ^ 3 = -(κO 0 * κO 1 * κO 2)) (s : ℝ) :
    energyPrice κR κO (δ + s) (nullVec δ κO) =
      s * s * ∑ i, Complex.normSq (κR i * nullVec δ κO i) := by
  unfold energyPrice
  rw [near_resonance δ κR κO hδ0 hδ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]

/-- **Among persisting options the energy price has no minimum.** -/
theorem no_persisting_minimum (κR κO : Fin 3 → ℂ) (hR : ∀ i, κR i ≠ 0) (δc : ℂ) (hδ0 : δc ≠ 0)
    (hδ : δc ^ 3 = -(κO 0 * κO 1 * κO 2)) :
    ¬ ∃ δ v, MovingPersists κR κO δ v ∧
      ∀ δ' v', MovingPersists κR κO δ' v' → energyPrice κR κO δ v ≤ energyPrice κR κO δ' v' := by
  rintro ⟨δ, v, hp, hmin⟩
  have hpos : 0 < energyPrice κR κO δ v :=
    lt_of_le_of_ne (energyPrice_nonneg κR κO δ v)
      (fun h => hp ((energyPrice_zero_iff κR κO δ v).mp h.symm))
  have hC : 0 < ∑ i, Complex.normSq (κR i * nullVec δc κO i) := by
    have h0 : 0 < Complex.normSq (κR 0 * nullVec δc κO 0) :=
      Complex.normSq_pos.mpr (by simp [nullVec, hR 0])
    exact lt_of_lt_of_le h0 (Finset.single_le_sum
      (f := fun i => Complex.normSq (κR i * nullVec δc κO i))
      (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ 0))
  set C := ∑ i, Complex.normSq (κR i * nullVec δc κO i) with hCdef
  set p := energyPrice κR κO δ v with hpdef
  have hCne : C ≠ 0 := hC.ne'
  have hq : 0 < p / (2 * C) := div_pos hpos (by linarith)
  set s := Real.sqrt (p / (2 * C)) with hsdef
  have hs2 : s * s = p / (2 * C) := Real.mul_self_sqrt hq.le
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hmove := near_resonance_moving δc κR κO hR hδ0 hδ (s : ℂ) (by exact_mod_cast hs0)
  have hle := hmin _ _ hmove
  rw [near_resonance_price δc κR κO hδ0 hδ s, ← hCdef, hs2] at hle
  have hhalf : p / (2 * C) * C = p / 2 := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hCne]
  linarith

/-- **With a floor, the options at the floor are selected.** -/
theorem floor_selects (κR κO : Fin 3 → ℂ) (f : ℝ)
    (hfloor : ∀ δ v, MovingPersists κR κO δ v → f ≤ energyPrice κR κO δ v)
    (δ : ℂ) (v : Fin 3 → ℂ) (hat : energyPrice κR κO δ v = f) :
    ∀ δ' v', MovingPersists κR κO δ' v' → energyPrice κR κO δ v ≤ energyPrice κR κO δ' v' :=
  fun δ' v' h => hat ▸ hfloor δ' v' h

end E8Action.Execution.PersistingSelection
