import E8Substrate.Impedance
import ParticleTransfer.Values

/-!
# The matter left over

`baryonRatio` turns a CP invariant `J` into the matter/antimatter excess. The conversion is adopted, not
derived: it needs an event that changes the baryon count (`conserved_baryon`).
-/
noncomputable section
namespace PMCosmology.Primordial

/-- The adopted conversion/dilution law, parameterized by its CP input.
It is not obtained from a CP invariant without baryon-changing dynamics. -/
def baryonRatio (J : ℝ) : ℝ :=
  J/(E8Substrate.E8Values.nu : ℝ) /
    ((Real.pi*E8Substrate.E8Values.Delta) *
      (E8Substrate.E8Values.intrinsicLoad +
        E8Substrate.E8Values.chi/(E8Substrate.E8Values.D : ℝ)))

theorem baryon_ratio_reduced (J : ℝ) : baryonRatio J = J/(16168*Real.pi) := by
  norm_num [baryonRatio, E8Substrate.baseline, E8Substrate.Parameters.intrinsicLoad]
  ring

/-- Frozen rational windows, not a likelihood analysis or new measurements. -/
theorem baryon_windows :
    5.92e-10 < baryonRatio ParticleTransfer.Values.jarlskog ∧
    baryonRatio ParticleTransfer.Values.jarlskog < 5.94e-10 ∧
    6.07e-10 < baryonRatio ParticleTransfer.Values.jarlskogGeo ∧
    baryonRatio ParticleTransfer.Values.jarlskogGeo < 6.08e-10 := by
  have h1 := ParticleTransfer.Values.jarlskog_bounds
  have h2 := ParticleTransfer.Values.jarlskogGeo_bounds
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hd : 0 < 16168*Real.pi := by positivity
  simp only [baryon_ratio_reduced]
  refine ⟨(lt_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_,
    (lt_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_⟩ <;> linarith

/-- A conserved baryon label stays fixed at every iterate, whatever the
numerical CP parameter is. CP alone supplies no baryon-number change. -/
theorem conserved_baryon (X : Type*) (update : X → X) (B : X → ℝ)
    (hB : ∀ x, B (update x)=B x) (n : ℕ) (x : X) : B (update^[n] x)=B x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Function.iterate_succ_apply', hB] using ih

end PMCosmology.Primordial
