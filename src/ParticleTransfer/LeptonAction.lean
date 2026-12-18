import ParticleConstants.LeadingMultiplicity
import ParticleTransfer.PMNSGeometry
import E8Constants.CarrierActions
import ParticleTransfer.PMNSIntervals
import ParticleAction.Transfer.Theta23Wall
import ParticleTransfer.DressingInheritance
import ParticleTransfer.HalfTurnAperture

/-! Lepton 23 and the lepton coefficient tests.

* `share_iff`, `oriented_excess_iff`: what the atmospheric readout requires of the μ and τ strengths.
* `residual_service`: the 21 residual hop labels are the 16 channels and 5 wires.
* `half_turn_conductance`, `conducted_offset`: 23 conduction moves π times the mean label strength
  from one row to the other, which gives the readout exactly. The gaining row is μ
  (`LeptonRoutes.atmospheric_wall`; SCOPE, Lepton 23).
* `removal_excluded`: the quark removal corner does not hold for leptons. -/
noncomputable section
namespace ParticleTransfer.LeptonAction
open ParticleAction.Transfer.Theta23Wall PMNS PMNSIntervals

/-- Exact requirement on strengths. No channel count is inferred from the target. -/
theorem share_iff (a b : ℝ) (h : 0 < a+b) :
    asym a b = 2 * sineSquared 1 - 1 ↔
      (21 - Real.pi)*a = (21 + Real.pi)*b := by
  change (a-b)/(a+b) = 2*((1+Real.pi/21)/2)-1 ↔ _
  rw [div_eq_iff h.ne']
  constructor <;> intro e <;> linarith

/-- Apply the same modulus convention as the quark removal corner:
s12, |V23|, s13. Even allowing the opposite cosine sign, no permutation
of these three magnitudes has jump = |cos δ| times the other two.
For the direct ordering d/(kab) ≈ 1.07, about 7% above equality. -/
theorem removal_excluded :
    let a := sine 0
    let b := sine 1 * cosine 2
    let d := sine 2
    let k := |Real.cos delta|
    k * (a*b) < d ∧ k * (a*d) < b ∧ k * (b*d) < a := by
  have a : 0.5604 < sine 0 ∧ sine 0 < 0.5606 := sine_bounds 0
  have s : 0.7581 < sine 1 ∧ sine 1 < 0.7582 := sine_bounds 1
  have c : 0.9889 < cosine 2 ∧ cosine 2 < 0.9891 := cosine_bounds 2
  have d : 0.1479 < sine 2 ∧ sine 2 < 0.1480 := sine_bounds 2
  have k : 0.329 < |Real.cos delta| ∧ |Real.cos delta| < 0.330 := by
    rw [cos_delta, abs_of_pos (by linarith [cosDelta_bounds.1] : 0 < cosDelta)]
    constructor <;> linarith [cosDelta_bounds.1, cosDelta_bounds.2]
  have b := CKM.mul_bounds (by norm_num) (by norm_num) s c
  have ab := CKM.mul_bounds (by norm_num) (by norm_num) a b
  have ad := CKM.mul_bounds (by norm_num) (by norm_num) a d
  have bd := CKM.mul_bounds (by norm_num) (by norm_num) b d
  have x := CKM.mul_bounds (by norm_num) (by norm_num) k ab
  have y := CKM.mul_bounds (by norm_num) (by norm_num) k ad
  have z := CKM.mul_bounds (by norm_num) (by norm_num) k bd
  exact ⟨by linarith [x.2, d.1], by linarith [y.2, b.1], by linarith [z.2, a.1]⟩

open E8Constants.CarrierRepresentation in
/-- Any linear functional of transverse refresh displacements vanishes
on the lepton axis. The physical outlet still has to be such a response. -/
theorem transverse_zero (v : V) (hv : onLepton v = true)
    (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) :
    L (fun k => ((-2 * coord v k.succ : ℤ) : ℝ)) = 0 := by
  have h : (fun k : Fin 3 => ((-2 * coord v k.succ : ℤ) : ℝ)) = 0 := by
    funext k
    rw [DressingInheritance.refresh_along_own_axis v hv k.succ (Fin.succ_ne_zero k)]
    simp
  rw [h, map_zero]

open E8Constants.RegulatoryLabels ParticleConstants.LeadingMultiplicity

/-- With both boundary labels already held, exactly the 16 channel and
five generator labels remain for first-order restoration without repeats.
This identifies the residual hop workload, without assuming that its
restoring effort is a generation strength. -/
theorem residual_service (S : Finset Label) (hd : Disjoint S boundaryLabels) :
    ((∀ d h, deviation (regulate (S ∪ boundaryLabels) d) h = 0) ↔
      S = channelLabels ∪ wireLabels) ∧
    (channelLabels ∪ wireLabels).card = PMNSGeometry.capacityBasin := by
  have partition : (Finset.univ : Finset Label) \ boundaryLabels =
      channelLabels ∪ wireLabels := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [restores_iff, ← partition]
    constructor
    · intro he
      ext x
      have hx : x ∈ S → x ∉ boundaryLabels := fun h => Finset.disjoint_left.mp hd h
      have hy : x ∈ S ∨ x ∈ boundaryLabels :=
        Finset.mem_union.mp (he.symm ▸ Finset.mem_univ x : x ∈ S ∪ boundaryLabels)
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    · rintro rfl
      ext x
      simp
  · rw [PMNSGeometry.capacityBasin_eq]
    decide +kernel

/-- Sign exchange reindexes the channels. Even an arbitrary wire
permutation alongside it preserves total strength. An odd response
summed over the complete label inventory therefore cancels. -/
theorem exchange_total (f : E8Constants.CarrierActions.Packet → ℝ)
    (g : Fin 5 → ℝ) (p : Equiv.Perm (Fin 5)) :
    (∑ x, f (E8Constants.CarrierActions.weak x)) + (∑ j, g (p j)) =
      (∑ x, f x) + ∑ j, g j := by
  rw [Equiv.sum_comp E8Constants.CarrierActions.weak f, Equiv.sum_comp p g]

/-- At a fixed total the offsets from equal provisioning necessarily
have opposite signs. In units of the mean per residual label the sole
remaining datum is the oriented excess on the muon row. -/
theorem oriented_excess_iff (a b : ℝ) (h : 0 < a+b) :
    let q := (a+b) / (2 * (PMNSGeometry.capacityBasin : ℝ))
    asym a b = 2 * sineSquared 1 - 1 ↔
      a - (a+b)/2 = Real.pi*q ∧ b - (a+b)/2 = -Real.pi*q := by
  rw [PMNSGeometry.capacityBasin_eq]
  dsimp only
  rw [share_iff a b h]
  norm_num
  constructor
  · intro he
    constructor <;> linarith
  · rintro ⟨he,_⟩
    linarith

/-- Conduction across the unit boundary at unit thickness is the half-turn measure `π`
(PM-4 interface-limited conduction, `HalfTurnAperture.interfaceConductance`). -/
theorem half_turn_conductance :
    HalfTurnAperture.interfaceConductance (∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ)) 1 = Real.pi := by
  unfold HalfTurnAperture.interfaceConductance HalfTurnAperture.ohmic
  rw [HalfTurnAperture.half_turn_measure, div_one]

/-- **Size of the 23 offset.** Each 23 row holds the 21 residual labels at mean strength `q`
(`residual_service`). On the omitted chart the 23 route is class-0 conduction
(`LeptonRoutes.omitted_routes`), which is PM-4 boundary conduction
(`HalfTurnAperture.in_cycle_is_boundary_conduction`). Across the unit boundary its conductance is
the half-turn measure (`half_turn_conductance`). Moving that conductance, in label units, from one
row to the other gives the atmospheric readout exactly. Which row gains is the direction premise
(SCOPE, Lepton 23); its asymmetric source is `LeptonRoutes.atmospheric_wall`. -/
theorem conducted_offset (q : ℝ) (hq : 0 < q) :
    asym ((PMNSGeometry.capacityBasin : ℝ) * q +
        HalfTurnAperture.interfaceConductance (∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ)) 1 * q)
      ((PMNSGeometry.capacityBasin : ℝ) * q -
        HalfTurnAperture.interfaceConductance (∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ)) 1 * q) =
      2 * sineSquared 1 - 1 := by
  rw [half_turn_conductance, PMNSGeometry.capacityBasin_eq]
  rw [share_iff _ _ (by push_cast; linarith)]
  push_cast
  ring

end ParticleTransfer.LeptonAction
