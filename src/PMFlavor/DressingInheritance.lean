import PMElementaryParticlesDecay.ChargedRowReadout
import PMConstants.CarrierActions
import PMFlavor.CKMClosure
import PMFlavor.DressingEvent

/-!
# Conditional inheritance of the spatial outlet factor

The canonical reference-frame deficit is PMConstants.FlavourDressing.
Under the shared carrier/site axis identification, refresh_along_own_axis
keeps the reference refresh on its own axis. The application reading assigns
the spatial outlet scalar to charged colour-carrier transitions and leaves
the muon calibration undressed. This is not a derivation of a native current.

measured_row and global_cancels are rate-ratio identities for supplied
strengths. calibrated_wall_deficit separates outlet loss from the wall
strength ratio. calibrated_contact_deficit proves inheritance for arbitrary
contact weights WHEN the outlet acts as a common amplitude scalar on those
same physical channels. Deriving that uniform action and the actual event
operator remains open. Neutral-current admission is also a physical input.

The three numerical comparison checks formerly here are now in
E8PConstants.FlavourDressingBenchmarks (tools/e8p/E8PConstants/Experimental.lean).
No measured value is retained in this source module.
-/

namespace PMFlavor.DressingInheritance
open PMConstants.CarrierRepresentation

theorem refresh_along_own_axis :
    ∀ v : V, onLepton v = true → ∀ k : Fin 4, k ≠ 0 → -2 * coord v k = 0 := by
  decide +kernel

theorem measured_row (q2 s : ℝ) (hs : s = 1) : q2 * s / 1 = q2 := by
  rw [hs]; ring

theorem global_cancels (q2 Γq Γμ : ℝ) (hq : q2 ≠ 0) (hμ : Γμ ≠ 0) :
    (q2 * Γq) / (q2 * Γμ) = Γq / Γμ := by
  field_simp

theorem deficit : 1 - CKMDressing.q2 = 1 / 516 := by
  unfold CKMDressing.q2; norm_num

/-- If the quark density strength alone gets the outlet dressing, the
calibrated deficit has an exact dressing term and a dressed wall term.
The inputs are strengths in a common normalization, with nonzero muon strength. -/
theorem calibrated_wall_deficit (quark muon : ℝ) :
    1 - CKMDressing.q2 * quark / muon =
      1 / 516 + CKMDressing.q2 * (1 - quark / muon) := by
  rw [mul_div_assoc, ← deficit]
  ring

/-- When the outlet acts by the same amplitude scalar in each physical
quark channel, arbitrary contact phase-space weights preserve the exact
calibrated dressing formula. The muon strength is undressed. -/
theorem calibrated_contact_deficit {ι : Type*} [Fintype ι] (G m muon : ℝ) (μ : ι → ℝ)
    (a : ι → ℂ) (q : ℂ) (hq : Complex.normSq q = CKMDressing.q2) :
    let quark := PMElementaryParticlesDecay.ChargedRowReadout.contactStrength G m μ a
    1 - PMElementaryParticlesDecay.ChargedRowReadout.contactStrength G m μ (fun i => q * a i) / muon =
      1 / 516 + CKMDressing.q2 * (1 - quark / muon) := by
  dsimp only
  rw [PMElementaryParticlesDecay.ChargedRowReadout.contactStrength_scale, hq]
  exact calibrated_wall_deficit _ _

end PMFlavor.DressingInheritance
