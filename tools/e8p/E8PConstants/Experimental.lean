import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import E8PConstants.Catalog

/-!
# Experimental reference values (frozen comparisons)

Mirrors the spirit of `PM-1-Arch/calculations/experimental_values.py`: each value
carries a measured central value, an uncertainty, and a citation. Stored as exact
`Rat` so the discrepancy/σ display is rational arithmetic, not floating point.
These are *comparison inputs*, not model values and not error bars of the Lean
catalogue. `none` means the value has no experimental counterpart here (or is pure
geometric arithmetic).
Flavor references (checked 2026-11-16 against PDG 2024 "CKM quark-mixing matrix" and NuFIT 6.0,
JHEP 12 (2024) 216): `|V_ud|`, `|V_us|`, `|V_cb|`, `|V_ub|` are the review's averages; `λ`, `A`, `ρ̄`, `η̄`
the global fit; `J` the fit value. Asymmetric errors use the side toward the model value. PMNS: normal
ordering, both NuFIT 6.0 analyses (IC19 without SK-atm; IC24 with SK-atm), since `θ₂₃`'s octant
differs between them.
-/
namespace E8PConstants

structure ExpRef where
  value : Rat
  uncertainty : Rat
  citation : String
  deriving Repr

/- Frozen PDG 2024 lifetime/branching inputs used only to construct matching references.
The uncertainties below are rounded-up first-order quadrature estimates, assuming independent
inputs; unavailable input correlations are not model uncertainties. No model bound is changed. -/
namespace DecayReferences
 def pionLifetime : Rat := 26.033e-9
 def pionMuonBranch : Rat := 0.9998770
 def kaonLifetime : Rat := 12.380e-9
 def kaonMuonBranch : Rat := 0.6356
 def neutralPionLifetime : Rat := 8.43e-17
 def neutralPionPhotonBranch : Rat := 0.98823
 def pionMuonPartialLifetime : Rat := pionLifetime / pionMuonBranch
 def kaonMuonPartialLifetime : Rat := kaonLifetime / kaonMuonBranch
 def neutralPionPhotonPartialLifetime : Rat := neutralPionLifetime / neutralPionPhotonBranch
 def muonicWidthRatio : Rat := pionMuonPartialLifetime / kaonMuonPartialLifetime
end DecayReferences

namespace GaugeReferences

universe u

-- Reuse the exact decimal in the rational report and in real-valued comparison proofs.
abbrev zMassGeV {R : Type u} [OfScientific R] : R := 91.1876
abbrev zMassLoGeV {R : Type u} [OfScientific R] : R := 91.1855
abbrev zMassHiGeV {R : Type u} [OfScientific R] : R := 91.1897
abbrev wMassGeV {R : Type u} [OfScientific R] : R := 80.3692
abbrev wMassSigmaGeV {R : Type u} [OfScientific R] : R := 0.0133
abbrev higgsMassGeV {R : Type u} [OfScientific R] : R := 125.20
abbrev vevRoundedGeV {R : Type u} [OfScientific R] : R := 246.22
abbrev strongComparison {R : Type u} [OfScientific R] : R := 0.1180
abbrev strongSigma {R : Type u} [OfScientific R] : R := 0.0009
abbrev strongWindowHi {R : Type u} [OfScientific R] : R := 0.1189
abbrev inverseZAlphaLo {R : Type u} [OfScientific R] : R := 127.94
abbrev inverseZAlphaHi {R : Type u} [OfScientific R] : R := 127.96
abbrev topLoGeV {R : Type u} [OfScientific R] : R := 172.28
abbrev topHiGeV {R : Type u} [OfScientific R] : R := 172.86
abbrev screeningLo {R : Type u} [OfScientific R] : R := 0.0589
abbrev screeningHi {R : Type u} [OfScientific R] : R := 0.0591
abbrev scalarLo {R : Type u} [OfScientific R] : R := 0.1286
abbrev scalarHi {R : Type u} [OfScientific R] : R := 0.1300

end GaugeReferences

/- PDG 2024 quark summary, MSbar at 2 GeV, individual 90% intervals:
https://pdgweb.lbl.gov/2024/tables/rpp2024-sum-quarks.pdf
These are the same frozen light-quark inputs already used below. The ratio
reference is constructed here, not quoted as an independent PDG average.
The symmetric envelope is a conservative propagation of the two input
intervals; it has no asserted Gaussian or joint confidence interpretation. -/
namespace LightQuarkReferences
def md : Rat := 4.7
def mdSpread : Rat := 0.07
def ms : Rat := 93.5
def msSpread : Rat := 0.8
def ratio : Rat := ms/md
def ratioSpread : Rat := 0.48

theorem ratio_envelope :
 ratio-ratioSpread≤(ms-msSpread)/(md+mdSpread) ∧
 (ms+msSpread)/(md-mdSpread)≤ratio+ratioSpread := by
 norm_num [ratio,ratioSpread,md,mdSpread,ms,msSpread]
end LightQuarkReferences

/-- All experimental references recorded for a key (frozen comparison data). -/
def expRefs : Key → List ExpRef
  | .msOverMd => [⟨LightQuarkReferences.ratio, LightQuarkReferences.ratioSpread,
      "pdg_2024_msbar_2gev_propagated_90pct_inputs"⟩]
  | .msOverMud => [⟨27.227, 0.081, "flag_2024"⟩]
  | .muOverMd => [⟨0.465, 0.024, "flag_2024"⟩]
  | .inverseAlpha => [
      ⟨137.035999177, 0.000000021, "mohr_codata_2025"⟩,
      ⟨137.035999206, 0.000000011, "morel_determination_2020"⟩,
      ⟨137.035999046, 0.000000027, "parker_measurement_2018"⟩,
      ⟨137.035999166, 0.000000015, "fan_measurement_2023"⟩]
  | .alpha => [⟨0.0072973525643, 0.0000000000011, "mohr_codata_2025"⟩]
  | .strong => [⟨0.1179, 0.0009, "navas_review_2024"⟩]
  | .higgsMass => [⟨GaugeReferences.higgsMassGeV, 0.11, "navas_review_2024"⟩]
  | .fermi => [⟨0.000011663788, 0.000000000006, "navas_review_2024"⟩]
  | .vev => [⟨246.21965, 0.00006, "navas_review_2024"⟩]
  | .electronYukawa => [⟨0.000002935, 0.000000001, "navas_review_2024"⟩]
  | .jarlskog => [⟨0.0000312, 0.0000012, "navas_review_2024"⟩]
  | .protonRatio => [⟨1836.152673426, 0.000000032, "mohr_codata_2025"⟩]
  | .neutronRatio => [⟨1838.68366200, 0.00000074, "mohr_codata_2025"⟩]
  | .muonRatio => [⟨206.7682827, 0.0000046, "mohr_codata_2025"⟩,
      ⟨206.768277, 0.000024, "liu_lampf_1999_moment_ratio"⟩]
  | .omegaRatio => [⟨5.36, 0.05, "planck2018"⟩]
  | .hubbleAge => [⟨1.032, 0.029, "riess_2022_h0_valcin_2026_cluster_age"⟩, ⟨0.9505, 0.0092, "planck_2018_lcdm"⟩]
  | .deceleration => [⟨-0.51, 0.024, "riess_2022"⟩, ⟨0.10, 0.23, "desi_dr2_planck_cpl_2026"⟩,
      ⟨-0.22, 0.21, "sdss_planck_cpl_2026"⟩, ⟨-0.37, 0.06, "desi_dr2_planck_pantheon_cpl_2026"⟩]
  | .darkRaw => [⟨5.36, 0.05, "planck2018"⟩]
  | .vonKlitzing => [⟨25812.80745, 0.00001, "mohr_codata_2025"⟩]
  | .planckMass => [⟨1.22091e19, 1.0e14, "mohr_codata_2025"⟩]
  -- `R∞hc` and `a₀` use `m_e` as an input, and CODATA derives `m_e` from `R∞` and `α`, so these two
  -- rows are `α` comparisons. Their σ uses the `m_e` input uncertainty (`3.1×10⁻¹⁰` relative),
  -- combined with the reference's own; CODATA 2022 `R∞hc = 13.605693122990(15)` eV.
  | .rydbergEV => [⟨13.605693122990, 0.0000000043, "codata_2022"⟩]
  -- CODATA 2022 `a₀ = 0.529177210544(82)` Å; σ combines it with the `m_e` input (`1.6×10⁻¹⁰` Å).
  | .bohrRadius => [⟨0.529177210544, 0.00000000018, "codata_2022"⟩]
  -- Light neutrino species from the Z invisible width, LEP with the corrected Bhabha luminosity
  -- (Janot and Jadach, PLB 803 (2020) 135319; PDG 2024 average). Light means m < m_Z/2.
  | .generations => [⟨2.9963, 0.0074, "janot_jadach_2020"⟩]
  | .vud | .vudDressed => [⟨0.97367, 0.00032, "pdg_2024"⟩]
  | .vtd => [⟨0.0086, 0.0002, "pdg_2024"⟩]
  | .vts => [⟨0.0415, 0.0009, "pdg_2024"⟩]
  | .sin2Beta => [⟨0.709, 0.011, "pdg_2024"⟩]
  | .neutronLifetimePredicted => [⟨878.4, 0.5, "pdg_2024"⟩]
  | .pionLifetimePredicted => [⟨DecayReferences.pionMuonPartialLifetime, 5.001e-12, "pdg_2024_pi_mu2_inclusive_partial"⟩]
  | .kaonPionRatio => [⟨DecayReferences.muonicWidthRatio, 0.003176, "pdg_2024_inclusive_muonic_partial_ratio"⟩]
  | .kaonMuLifetimeSeconds | .kaonFiniteLifetimeSeconds => [⟨DecayReferences.kaonMuonPartialLifetime, 4.612e-11, "pdg_2024_k_mu2_inclusive_partial"⟩]
  | .neutralPionFiniteLifetimeSeconds => [⟨DecayReferences.neutralPionPhotonPartialLifetime, 1.316e-18, "pdg_2024_pi0_gamma_gamma_partial"⟩]
  | .zEq => [⟨3387, 21, "planck_2018"⟩]
  | .ckmS13 => [⟨0.00382, 0.00020, "pdg_2024"⟩]
  | .ckmS23 => [⟨0.0411, 0.0012, "pdg_2024"⟩]
  | .ckmVcb => [⟨0.0411, 0.0012, "pdg_2024"⟩]
  | .wolfLambda => [⟨0.22431, 0.00085, "navas_review_2024"⟩]
  | .wolfA => [⟨0.826, 0.015, "navas_review_2024"⟩]
  | .wolfRho => [⟨0.1591, 0.0095, "navas_review_2024"⟩]
  | .wolfEta => [⟨0.3523, 0.0071, "navas_review_2024"⟩]
  | .sin2Theta12 => [
      ⟨0.307, 0.012, "esteban_nufit-60_2024_no_ic19"⟩,
      ⟨0.308, 0.012, "esteban_nufit-60_2024_no_ic24_sk"⟩,
      ⟨0.3092, 0.0087, "juno_first_2026"⟩,
      ⟨0.3085, 0.0073, "capozzi_post_juno_2025"⟩]
  | .sin2Theta23 => [
      ⟨0.561, 0.012, "esteban_nufit-60_2024_no_ic19"⟩,
      ⟨0.470, 0.017, "esteban_nufit-60_2024_no_ic24_sk"⟩]
  | .sin2Theta13 => [
      ⟨0.02195, 0.00058, "esteban_nufit-60_2024_no_ic19"⟩,
      ⟨0.02215, 0.00058, "esteban_nufit-60_2024_no_ic24_sk"⟩]
  | .pm3J => [⟨0.0000312, 0.0000012, "navas_review_2024"⟩]
  | .cabibbo => [⟨0.22501, 0.00068, "navas_review_2024"⟩]
  | .pionPlusMeV => [⟨139.57039, 0.00018, "pdg_2024"⟩]
  | .fPiMeV => [⟨130.2, 0.8, "flag_2024"⟩]
  | .fKMeV => [⟨155.7, 0.3, "flag_2024"⟩]
  | .wRatio => [⟨0.881355, 0.000146, "pdg_2024"⟩]
  | .tauRatio => [⟨3477.36, 0.18, "pdg_2024"⟩]
  | .topRatio => [⟨337711, 568, "pdg_2024"⟩,
      ⟨337613, 646, "atlas_cms_combination_2024"⟩]
  | .bOverS => [⟨53.93, 0.12, "fnal_milc_tumqcd_2018"⟩]
  | .cOverS => [⟨11.766, 0.030, "flag_2024"⟩, ⟨11.784, 0.022, "fnal_milc_tumqcd_2018"⟩]
  | .tauMuOverE => [⟨0.9762, 0.0028, "pdg_2024"⟩]
  | .tauUniversality => [⟨1.34861e6, 3816, "pdg_2024_mulan_2013"⟩]
  | .tauBeUndressed | .tauBeDressed => [⟨0.1782, 0.0004, "pdg_2024"⟩]
  | .rTauUndressed | .rTauDressed => [⟨3.64, 0.012, "pdg_2024"⟩]
  | .tauLifetimeUndressed | .tauLifetimeDressed => [
      ⟨290.3e-15, 0.5e-15, "pdg_2024"⟩,
      ⟨290.3e-15, 0.5e-15, "hflav_2024"⟩]
  | .bOverC => [⟨4.577, 0.008, "fnal_milc_tumqcd_2018"⟩, ⟨4.586, 0.012, "hpqcd_2021"⟩]
  | .protonRadius => [⟨0.84075, 0.00064, "codata_2022"⟩]
  | .pion0MeV => [⟨134.9768, 0.0005, "pdg_2024"⟩]
  | .kaon0MeV => [⟨497.611, 0.013, "pdg_2024"⟩]
  | .kaonPlusMeV => [⟨493.677, 0.016, "pdg_2024"⟩]
  | .lambda0MeV => [⟨1115.683, 0.006, "pdg_2024"⟩]
  | .gANucleon => [⟨1.2754, 0.0013, "pdg_2024"⟩]
  | .lambdaMomentCore => [⟨-0.613, 0.004, "pdg_2024"⟩]
  | .omegaMomentCore => [⟨-2.02, 0.05, "pdg_2024"⟩]
  | .baryonPmJ => [⟨6.12e-10, 4.0e-12, "planck_2018"⟩]
  | .baryonPm3J => [⟨6.12e-10, 4.0e-12, "planck_2018"⟩]
  | .alphaG => [⟨(1752 : Rat) / (10 : Rat)^48, (1 : Rat) / (10 : Rat)^48, "mohr_codata_2025"⟩]
  | .wMassUnc => [
      ⟨GaugeReferences.wMassGeV, GaugeReferences.wMassSigmaGeV, "pdg_2024_world"⟩,
      ⟨80.4335, 0.0094, "cdf_2022"⟩]
  | .zMassUnc => [⟨GaugeReferences.zMassGeV, 0.0021, "pdg_2024"⟩]
  | .muonLifetimeSeconds => [⟨2.1969811e-6, 0.0000022e-6, "pdg_2024"⟩, ⟨2.1969803e-6, 0.0000022e-6, "mulan_2013"⟩,
      ⟨2.1969811e-6, 0.0000022e-6, "arxiv_2607_02657"⟩]
  | _ => []

/-- Comparison-error provenance; tau already includes its supplied branching-input error. -/
def comparisonNote (k : Key) : String :=
  match k with
  | .msOverMd => "PDG mass-input interval envelope; individual inputs have 90% confidence, with no asserted joint confidence or Gaussian sigma; ratio is scheme-specified, and common QCD running cancels."
  | .pionLifetimePredicted => "partial reference = 26.033 ns / 0.9998770; uncertainty from 0.005 ns and BR error 0.0000004 in quadrature, rounded up; input correlations unavailable"
  | .kaonMuLifetimeSeconds => "partial reference = 12.380 ns / 0.6356; uncertainty from 0.020 ns and BR error 0.0011 in quadrature, rounded up; shares comparison inputs with the scored kaon/pion width ratio"
  | .kaonFiniteLifetimeSeconds => "partial reference = 12.380 ns / 0.6356; uncertainty from 0.020 ns and BR error 0.0011 in quadrature, rounded up; raw model is context only"
  | .kaonPionRatio => "ratio uses both muonic branching fractions; uncertainty propagated from frozen lifetimes/branches in quadrature, rounded up; input correlations unavailable"
  | .neutralPionFiniteLifetimeSeconds => "partial reference = 8.43e-17 s / 0.98823; uncertainty from 0.13e-17 s and BR error 0.00034 in quadrature, rounded up; input correlations unavailable"
  | .tauUniversality => "reference = tau_mu B_e / tau_tau with MuLan tau_mu, PDG 2024 tau_tau = 290.3(5) fs and B_e = 17.82(4)%; relative errors in quadrature"
  | .muonLifetimeSeconds => "lifetime average used in arXiv:2607.02657 eq. (20), 2.1969811(22) us; MuLan 2.1969803(22) us and PDG 2024 displayed separately"
  | .tauBeUndressed | .tauBeDressed => "PDG 2024 tau electronic branching fraction 17.82(4)%; the same reference is used for both CKM readings"
  | .rTauUndressed | .rTauDressed => "PDG 2024 inclusive R_tau = 3.64(12); the same reference is used for both CKM readings"
  | .tauLifetimeUndressed | .tauLifetimeDressed => "PDG 2024 and HFLAV tau lifetime 290.3(5) fs; quoted for both CKM readings"
  | .hubbleAge => "H0 t0. First: H0 = 73.04(1.04) km/s/Mpc (arXiv:2112.04510) times 13.81 ± 0.25 ± 0.23 Gyr from globular clusters (arXiv:2603.04872), errors in quadrature. Second: H0 = 67.36(54) times 13.797(23) Gyr (arXiv:1807.06209, Table 2, TT,TE,EE+lowE+lensing), both inferred with flat LCDM, relative errors added; 1 km/s/Mpc = 1/977.792 Gyr"
  | .deceleration => "q0. First: supernovae at 0.15 < z < 0.8 with H0 free (arXiv:2112.04510). The others are from arXiv:2607.07348, with dark energy that may change (CPL): DESI DR2 + Planck +0.10 (+0.21, -0.23); SDSS + Planck -0.22 (+0.20, -0.21); DESI DR2 + Planck + Pantheon+ -0.37(6). The larger side of the error is used. With a constant dark energy the same paper has -0.55(1) for DESI DR2 + Planck. The rows share data and are not independent"
  | _ => ""

/-- The share of curvature in the growth law, `Ω_K`, for `--growth`. It has no catalogue row, because the model gives a curve and not a value.
First: Planck TT,TE,EE+lowE+lensing+BAO (arXiv:1807.06209). Second: DESI DR2 + CMB (arXiv:2503.14738, `10³ Ω_K = 2.3 ± 1.1`). Both are inferred with ΛCDM and curvature. -/
def curvatureRefs : List ExpRef := [⟨0.0007, 0.0019, "planck_2018_bao_curved_lcdm"⟩, ⟨0.0023, 0.0011, "desi_dr2_cmb_curved_lcdm"⟩]

/-- Whether a reference is **scored** in the audit summary. Unscored references are shown for
context, with `·` instead of a glyph:
* `electron_yukawa`: a closure value repeating the VEV comparison, not a direct measurement;
* `electron_closure`: a scheme-dependent tree-relation diagnostic, not a scored test;
* intermediate (tree-level / uncorrected) values, whose corrected counterparts are scored:
  `w_mass_uncorrected`, `z_mass_uncorrected` (→ `w_ratio`), `dark_raw` (→ `omega_ratio`);
* `baryon_pmJ`, the Paper IV Jarlskog proposal that `ParticleTransfer.CKM.papers_disagree` sets against
  Paper III's `baryon_pm3J` (the scored candidate);
* `z_eq`: its multiplier 1075 is assigned;
* `vtd`, `vts`, `sin2_beta`: they follow from the scored CKM rows, and the measured `ρ̄`, `η̄` already contain them;
* `hubble_age`, `deceleration_q0`: the length of the growth law is not shown to be the distance of an observer. The distance from the reference is printed with the row;
* `neutron_lifetime_unified_s`: the `3³` spectral template, kept as a comparison; the scored E8
  neutron is `neutron_lifetime_predicted_s` (continuum route);
* `kaon_finite_lifetime_s`: raw muonic partial channel;
* `kaon_muonic_partial_lifetime_s`: normalized partial channel, sharing
  comparison inputs with the scored kaon/pion width ratio.
-/
def scoredRef (k : Key) (_r : ExpRef) : Bool :=
  match k with
  | .msOverMd | .electronYukawa | .electronClosure
  | .wMassUnc | .zMassUnc | .darkRaw | .baryonPmJ | .zEq
  | .kaonMuLifetimeSeconds | .kaonFiniteLifetimeSeconds
  | .vtd | .vts | .sin2Beta
  | .hubbleAge | .deceleration => false
  | _ => true

/-- Primary experimental reference for display compatibility (first recorded). -/
def expRef (k : Key) : Option ExpRef := (expRefs k).head?

/-! Frozen legacy comparison checks moved from ParticleTransfer.DressingInheritance.
These benchmark numbers are comparison data, not source-theory inputs.
The row/column figures are the CKM 2023 workshop sums; Z and W figures are
the legacy LEP/SM-fit benchmarks recorded by that module. No expRefs row or
scoring policy is changed by the move. -/
namespace FlavorDressingBenchmarks

/-- **Every row and column, against the CKM 2023 workshop sums.** First row `0.9984(7)`, first
column `0.9971(20)`, second row `1.001(12)`, second column `1.003(12)`: the uniform `1 − 1/516` lies
within `1σ` of all four. -/
theorem row_column_tests :
    |(1 - 1/516 : ℝ) - 0.9984| / 0.0007 < 1 ∧ |(1 - 1/516 : ℝ) - 0.9971| / 0.0020 < 1 ∧
      |(1 - 1/516 : ℝ) - 1.001| / 0.012 < 1 ∧ |(1 - 1/516 : ℝ) - 1.003| / 0.012 < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_neg (by norm_num)]; norm_num
  · rw [abs_of_pos (by norm_num)]; norm_num
  · rw [abs_of_neg (by norm_num)]; norm_num
  · rw [abs_of_neg (by norm_num)]; norm_num

/-- **Only the charged current is dressed: the `Z` pole says so.** If `Z → q q̄` carried `q²`, the
hadronic-to-leptonic ratio `R_ℓ` would drop from the SM fit `20.749` to `20.709`, `2.3σ` below the
LEP value `20.767 ± 0.025` (the SM sits at `0.7σ`). The charged-current hadronic `W` branching
fraction instead stays within `1σ` dressed (`0.6750` against `0.6741 ± 0.0027`, SM `0.6754`). -/
theorem z_pole_undressed :
    2 < |20.749 * (515/516 : ℝ) - 20.767| / 0.025 ∧ |(20.749 : ℝ) - 20.767| / 0.025 < 1 := by
  constructor
  · rw [abs_of_neg (by norm_num)]; norm_num
  · rw [abs_of_neg (by norm_num)]; norm_num

theorem w_hadronic_dressed :
    |(515/516 * (0.6754 / 0.3246 : ℝ)) / (515/516 * (0.6754 / 0.3246) + 1) - 0.6741| / 0.0027 < 1 := by
  rw [abs_of_pos (by norm_num)]; norm_num

end FlavorDressingBenchmarks

end E8PConstants
