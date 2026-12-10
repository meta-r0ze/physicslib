import PMFermionConstants.Values
import PersistenceMechanics.DecayChannel
import PMHadronsDecay.PionWidth
import PMHadronsDecay.KaonWidth
import PMHadronsDecay.NeutronPrediction
import PMSubstrate.E8Margin
import PMFlavor.Values
import PMElementaryParticles.Values
import Mathlib.Tactic

/-!
# Pion, kaon and neutron as six-pillar channels

The three semileptonic decays in the canonical slots of `PersistenceMechanics.Decay.DecayChannel`
(as `MuonDecay.muonChannel` and `PMAtoms.DecayInstantiation`). Each theorem recovers the existing
width; nothing numerical changes. For the mesons this module is superseded by `ChargedCurrentRate`;
e8p reads the neutron from here (`neutronLifetimeUnifiedSeconds`).

| factor | slot |
|---|---|
| price of one transition `c0 = 1` | toll |
| two-body phase space `m m_μ² (1 − m_μ²/m²)² / 8π`; the spectral open-mode fraction (beta) | capacity |
| emission overlap `f²`, CKM `|V|²` (identity overlap) | map |
| weak contact `G_F²`; `G_F²/3` for the beta hazard | protocol |
| none (all three are open charged currents) | governor `1` |
| shared factor `R` | margin |

**History** (the earlier fillings were deleted; git keeps them). The pion was first filled without
`|V_ud|²` in map and with `32/33` in margin, the kaon with `|V_us|²` in map: the same channel type
filled two ways. The neutron once had the surviving-phase fraction `41/43` in its Governor, giving
`neutronLifetimeExactCutoff / (41/43) ≈ 964.8 s`, `+9.8%` against `878.4 s`. Against the SM's
`|V_ud|²(1+3g_A²) f (1+RC)/2π³`, factor by factor (floating-point, outside Lean): Coulomb
attraction of the outgoing electron `1.0322`, radiative correction `1.0399`, `g_A` (`1.2754`
against E8 `σ/D = 5/4`) `1.0338`, spectral `1/(3P)` against the continuum at `g_A = 5/4` `0.9941`,
`|V_ud|²` against `41/43` `0.9944`; product `1.0970`, leaving `0.13%`. So `41/43` sat where the SM
has `|V_ud|²`, which is why one template now carries `|V_ud|²` in map for all three.
-/

noncomputable section
namespace PMHadronsDecay.DecayInstantiation
open PMHadrons
open PersistenceMechanics.Decay

/-! ## One template for the three semileptonic decays

π → μν (`d → u`), K → μν (`s → u`) and n → p e ν̄ (`d → u`) are the same weak contact. Filled the
same way (the CKM magnitude is the identity overlap, so it goes in **map**; a Governor only
restricts), each channel is

  protocol `G_F²` (`G_F²/3` for the beta hazard) · capacity · map `= |V|²·(overlap)` · margin `R`,

with **one** `R` for all three. The pion fixes it: `32/33 = |V_ud|²·R`, so
`sharedFactor = (32/33)/|V_ud|² ≈ 1.0211` (`pionChannelCKM_rate`: the pion is unchanged).
`R` has no E8 derivation yet; it is the factor the SM writes as the short-distance running of
the contact from the W scale (`PMAction.WeakVertex.exchange_at_zero`) to the hadron scale.

Consequences (no new number is introduced):

* **Kaon** (`kaonChannelCKM_rate`): its rate is the present one times `R`, `τ ≈ 1.973×10⁻⁸ s`
  against the `K_μ2` partial `1.948×10⁻⁸ s` (+1.28%); the residual is the `f_K` tension
  (`KaonPionRatio`).
* **Neutron** (`neutronChannelCKM_lifetime`): `|V_ud|²·R = 32/33` replaces the earlier Governor `41/43`;
  `τ_n = τ_exact·33/32`, proved `948.69–948.70 s` (`neutronLifetimeUnifiedSeconds_bounds`),
  +8.0% against `878.4 s`. The 8.0% is, to 0.01%, the three things the neutron channel has and
  the meson channels do not (floating-point comparison): the outgoing charged electron's Coulomb
  attraction (1.032), the nucleon's axial coupling (`g_A`: 1.034 for `1.2754` against E8 `5/4`),
  and the low-energy part of the radiative correction (1.018), times spectral-vs-continuum
  (0.994). E8 counterparts to build: the `3×3×3` cube's own Green function
  (`PMAtoms.LatticeCharge3`) for the first, the composite's axial overlap (same family as the
  emission space behind `f_K`) for the second.
-/

/-- The shared margin `R = (32/33)/|V_ud|²` (not derived; fixed by the pion). -/
def sharedFactor : ℝ := PMSubstrate.E8Margin.pionMargin / PMFlavor.Values.vud ^ 2

lemma vud_ne_zero : PMFlavor.Values.vud ≠ 0 := by
  have h := PMFlavor.Values.vud_bounds
  intro h0; rw [h0] at h; norm_num at h

/-- `|V_ud|²·R = 32/33`. -/
lemma vud_sq_mul_shared :
    PMFlavor.Values.vud ^ 2 * sharedFactor = PMSubstrate.E8Margin.pionMargin := by
  have hv : PMFlavor.Values.vud ^ 2 ≠ 0 := pow_ne_zero 2 vud_ne_zero
  unfold sharedFactor
  rw [mul_div_assoc', mul_div_cancel_left₀ _ hv]

/-- π → μν with `|V_ud|²` in map and the shared margin. -/
def pionChannelCKM : DecayChannel :=
  { capacity := CompositeMasses.pionPlus * PMFermionConstants.Values.muon ^ 2 *
      (1 - (PMFermionConstants.Values.muon / CompositeMasses.pionPlus) ^ 2) ^ 2 /
        (8 * Real.pi)
    map := PionWidth.pionDecayConstantE8 ^ 2 * PMFlavor.Values.vud ^ 2
    protocol := (PMConstants.Values.fermi 1) ^ 2
    governor := 1
    toll := 1
    margin := sharedFactor
    action := 0 }

/-- **The pion is unchanged**: `|V_ud|²·R = 32/33`. -/
theorem pionChannelCKM_rate :
    rate 1 pionChannelCKM = PionWidth.pionWidthE8 * PMSubstrate.E8Margin.pionMargin := by
  have key := vud_sq_mul_shared
  unfold rate pionChannelCKM PionWidth.pionWidthE8 PionWidth.pionWidth
  dsimp only
  simp only [neg_zero, Real.exp_zero]
  linear_combination
    ((PMConstants.Values.fermi 1) ^ 2 * PionWidth.pionDecayConstantE8 ^ 2 *
      (CompositeMasses.pionPlus * PMFermionConstants.Values.muon ^ 2 *
        (1 - (PMFermionConstants.Values.muon / CompositeMasses.pionPlus) ^ 2) ^ 2 /
          (8 * Real.pi))) * key

/-- K → μν with `|V_us|²` in map and the same margin. -/
def kaonChannelCKM : DecayChannel :=
  { capacity := CompositeMasses.kaonPlus * PMFermionConstants.Values.muon ^ 2 *
      (1 - (PMFermionConstants.Values.muon / CompositeMasses.kaonPlus) ^ 2) ^ 2 /
        (8 * Real.pi)
    map := KaonWidth.kaonDecayConstantE8 ^ 2 * KaonWidth.vusE8 ^ 2
    protocol := (PMConstants.Values.fermi 1) ^ 2
    governor := 1
    toll := 1
    margin := sharedFactor
    action := 0 }

/-- **The kaon gets the pion's `R`.** -/
theorem kaonChannelCKM_rate : rate 1 kaonChannelCKM = KaonWidth.kaonWidthE8 * sharedFactor := by
  unfold rate kaonChannelCKM KaonWidth.kaonWidthE8 KaonWidth.kaonWidthCKM
    KaonWidth.kaonWidth
  dsimp only
  simp only [neg_zero, Real.exp_zero]
  ring

/-- n → p e ν̄ with `|V_ud|²` in map, the same margin, no Governor. -/
def neutronChannelCKM : DecayChannel :=
  { capacity := neutronSpectralFractionExact
    map := PMFlavor.Values.vud ^ 2
    protocol := betaHazardE8
    governor := 1
    toll := 1
    margin := sharedFactor
    action := 0 }

/-- **The neutron's correction becomes the pion's `32/33`.** -/
theorem neutronChannelCKM_rate :
    rate 1 neutronChannelCKM =
      betaHazardE8 * neutronSpectralFractionExact * PMSubstrate.E8Margin.pionMargin := by
  have key := vud_sq_mul_shared
  unfold rate neutronChannelCKM
  dsimp only
  simp only [neg_zero, Real.exp_zero]
  linear_combination (betaHazardE8 * neutronSpectralFractionExact) * key

private theorem neutronChannelCKM_rate_pos : 0 < rate 1 neutronChannelCKM := by
  rw [neutronChannelCKM_rate, neutronSpectralFractionExact_eq]
  exact mul_pos (mul_pos betaHazardE8_pos neutronSpectralFraction_pos)
    PMSubstrate.E8Margin.pionMargin_pos

theorem neutronChannelCKM_lifetime :
    lifetime 1 neutronChannelCKM neutronChannelCKM_rate_pos =
      neutronLifetimeExactCutoff / PMSubstrate.E8Margin.pionMargin := by
  unfold lifetime PersistenceMechanics.Rates.meanLife
  rw [neutronChannelCKM_rate]
  unfold neutronLifetimeExactCutoff betaLifetimeFromFraction
  ring

/-- Unified neutron lifetime in seconds. -/
def neutronLifetimeUnifiedSeconds : ℝ :=
  neutronLifetimeExactCutoff / PMSubstrate.E8Margin.pionMargin *
    PMElementaryParticles.PhysicalUnits.electronTime

/-- **With the pion's factor, the E8 neutron lifetime is between `948.69` and `948.70` s.** -/
theorem neutronLifetimeUnifiedSeconds_bounds :
    (948.69 : ℝ) < neutronLifetimeUnifiedSeconds ∧ neutronLifetimeUnifiedSeconds < 948.70 := by
  obtain ⟨hP1, hP2⟩ := neutron_poly_bounds
  obtain ⟨hh1, hh2⟩ := betaHazardE8_tight
  have he := PMElementaryParticles.Values.electronTime_tight
  set P := ∑ s : Fin 7, (neutronWeightCount s.val : ℝ) * Real.exp (-Real.sqrt 2) ^ s.val with hPdef
  have hPpos : 0 < P := lt_of_lt_of_le (by norm_num) hP1
  have hhpos : 0 < betaHazardE8 := lt_trans (by norm_num) hh1
  have hτ : neutronLifetimeUnifiedSeconds =
      (33 / 32) * ((P / betaHazardE8) * PMElementaryParticles.PhysicalUnits.electronTime) := by
    unfold neutronLifetimeUnifiedSeconds
    rw [PMSubstrate.E8Margin.pionMargin_eq]
    unfold neutronLifetimeExactCutoff betaLifetimeFromFraction
    rw [neutronSpectralFractionExact_eq, neutronSpectralFraction_eq_inv_poly, ← hPdef]
    have hPne : P ≠ 0 := hPpos.ne'
    have hhne : betaHazardE8 ≠ 0 := hhpos.ne'
    field_simp
  have hXlo : (2.20828699 : ℝ) / 3.0919962e-24 < P / betaHazardE8 := by
    rw [div_lt_div_iff₀ (by norm_num) hhpos]
    nlinarith
  have hXhi : P / betaHazardE8 < (2.20828851 : ℝ) / 3.0919850e-24 := by
    rw [div_lt_div_iff₀ hhpos (by norm_num)]
    nlinarith
  have hXpos : 0 < P / betaHazardE8 := div_pos hPpos hhpos
  rw [hτ]
  constructor
  · have := mul_lt_mul'' hXlo he.1 (by norm_num) (by norm_num)
    nlinarith
  · have := mul_lt_mul'' hXhi he.2 hXpos.le (lt_trans (by norm_num) he.1).le
    nlinarith

end PMHadronsDecay.DecayInstantiation
