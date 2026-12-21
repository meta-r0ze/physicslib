import Init.Data.Rat.Basic

/-! Computable data shared by the reporter and `E8PConstantsProof`. No Real
evaluation or floating-point arithmetic occurs in this module. Every key has
a certificate against the current named model definition in that proof module. -/
namespace E8PConstants

inductive Key where
  | inverseAlpha | alpha | overhead | footprint | weakFraction | scalar | scalarToll
  | electronYukawa | strong | vevRatio | electronMassInput | vev | higgsMass | fermi
  | jarlskog | load | hubbleLate | clusteringLate
  | protonRatio | neutronRatio | muonRatio | hubbleSigma | s8Sigma | omegaRatio
  | wolfLambda | wolfA | wolfRho | wolfEta | sin2Theta12 | sin2Theta23 | sin2Theta13 | pmnsJ
  | delta | nu | sigma | chi | dimD | cap | mapT | protocol | governor | toll | margin
  | lIntrinsic | lEmbed | lSubstrate | nSites | rm | pm3J | cabibbo | msOverMd | msOverMud | muOverMd | nc | weinbergGut | alphaG | boundaryStorage | beta0
  | pmnsE11 | pmnsE12 | pmnsE13 | pmnsE21 | pmnsE22 | pmnsE23 | pmnsE31 | pmnsE32 | pmnsE33
  | tauRatio | topRatio | bOverS | cOverS | bOverC | tauMuOverE | tauUniversality | protonRadius | pion0MeV | kaon0MeV | kaonPlusMeV | baryonPmJ | baryonPm3J
  | tauBeUndressed | tauBeDressed | rTauUndressed | rTauDressed
  | tauLifetimeUndressed | tauLifetimeDressed
  | pionPlusMeV | fPiMeV | fKMeV | wRatio
  | lambda0MeV | gANucleon | lambdaMomentCore | omegaMomentCore
  | gaugeHyper | gaugeColour | zEq | darkRaw
  | cLight | vonKlitzing | planckChargeAtt | planckChargeRatio | planckMass | ckmS13 | ckmS23 | ckmVcb
  | wMassUnc | zMassUnc | gWeak | gPrime | electronClosure
  | vud | vudDressed | bRes
  | neutronSpectralFraction
  | muonLifetimeSeconds | neutronLifetimePredicted
  | pionLifetimePredicted | kaonMuLifetimeSeconds | kaonPionRatio
  | pionFiniteWidth | pionFiniteLifetime
  | kaonFiniteWidth | kaonFiniteLifetime
  | neutralPionFiniteWidth | neutralPionFiniteLifetime
  | pionFiniteLifetimeSeconds | kaonFiniteLifetimeSeconds
  | neutralPionFiniteLifetimeSeconds
  | rydbergEV | bohrRadius | shell4
  | generations
  deriving BEq, DecidableEq, Repr

def keys : List Key := [.inverseAlpha, .alpha, .overhead, .footprint, .weakFraction,
  .scalar, .scalarToll, .electronYukawa, .strong, .vevRatio, .electronMassInput,
  .vev, .higgsMass, .fermi, .jarlskog, .load, .hubbleLate, .clusteringLate,
  .protonRatio, .neutronRatio, .muonRatio, .hubbleSigma, .s8Sigma, .omegaRatio,
  .wolfLambda, .wolfA, .wolfRho, .wolfEta, .sin2Theta12, .sin2Theta23, .sin2Theta13, .pmnsJ,
  .delta, .nu, .sigma, .chi, .dimD, .cap, .mapT, .protocol, .governor, .toll, .margin,
  .lIntrinsic, .lEmbed, .lSubstrate, .nSites, .rm, .pm3J, .cabibbo, .msOverMd, .msOverMud, .muOverMd, .nc, .weinbergGut, .alphaG, .boundaryStorage, .beta0,
  .pmnsE11, .pmnsE12, .pmnsE13, .pmnsE21, .pmnsE22, .pmnsE23, .pmnsE31, .pmnsE32, .pmnsE33,
  .tauRatio, .topRatio, .bOverS, .cOverS, .bOverC, .tauMuOverE, .tauUniversality, .protonRadius, .pion0MeV, .kaon0MeV, .kaonPlusMeV, .baryonPmJ, .baryonPm3J,
  .tauBeUndressed, .tauBeDressed, .rTauUndressed, .rTauDressed,
  .tauLifetimeUndressed, .tauLifetimeDressed,
  .pionPlusMeV, .lambda0MeV, .gANucleon, .lambdaMomentCore, .omegaMomentCore, .fPiMeV, .fKMeV, .wRatio,
  .gaugeHyper, .gaugeColour, .zEq, .darkRaw,
  .cLight, .vonKlitzing, .planckChargeAtt, .planckChargeRatio, .planckMass, .ckmS13, .ckmS23, .ckmVcb,
  .wMassUnc, .zMassUnc, .gWeak, .gPrime, .electronClosure,
  .vud, .vudDressed, .bRes,
  .neutronSpectralFraction,
  .muonLifetimeSeconds, .neutronLifetimePredicted,
  .pionLifetimePredicted, .kaonMuLifetimeSeconds, .kaonPionRatio,
  .pionFiniteWidth, .pionFiniteLifetime,
  .kaonFiniteWidth, .kaonFiniteLifetime,
  .neutralPionFiniteWidth, .neutralPionFiniteLifetime,
  .pionFiniteLifetimeSeconds, .kaonFiniteLifetimeSeconds,
  .neutralPionFiniteLifetimeSeconds,
  .rydbergEV, .bohrRadius, .shell4, .generations]

def Key.id : Key → String
  | .inverseAlpha => "alpha_inv" | .alpha => "alpha" | .overhead => "eta"
  | .footprint => "footprint" | .weakFraction => "weak_fraction" | .scalar => "lambda"
  | .scalarToll => "scalar_toll" | .electronYukawa => "electron_yukawa"
  | .strong => "alpha_s" | .vevRatio => "vev_over_me" | .electronMassInput => "electron_mass_input"
  | .vev => "vev" | .higgsMass => "higgs_mass" | .fermi => "fermi_constant"
  | .jarlskog => "jarlskog" | .load => "load"
  | .hubbleLate => "hubble_late" | .clusteringLate => "clustering_late"
  | .protonRatio => "proton_ratio" | .neutronRatio => "neutron_ratio"
  | .muonRatio => "muon_ratio"
  | .hubbleSigma => "hubble_sigma" | .s8Sigma => "s8_sigma" | .omegaRatio => "omega_ratio"
  | .wolfLambda => "wolf_lambda" | .wolfA => "wolf_A" | .wolfRho => "wolf_rho" | .wolfEta => "wolf_eta"
  | .sin2Theta12 => "sin2_theta12" | .sin2Theta23 => "sin2_theta23" | .sin2Theta13 => "sin2_theta13"
  | .pmnsJ => "pmns_jarlskog"
  | .delta => "delta" | .nu => "nu" | .sigma => "sigma" | .chi => "chi" | .dimD => "D"
  | .cap => "cap" | .mapT => "map" | .protocol => "protocol" | .governor => "governor"
  | .toll => "toll" | .margin => "margin"
  | .lIntrinsic => "l_intrinsic" | .lEmbed => "l_embed" | .lSubstrate => "l_substrate"
  | .nSites => "n" | .rm => "rm"
  | .pm3J => "jarlskog_geo" | .cabibbo => "cabibbo" | .msOverMd => "ms_over_md" | .msOverMud => "ms_over_mud" | .muOverMd => "mu_over_md"
  | .nc => "nc"
  | .weinbergGut => "weinberg_gut" | .alphaG => "alpha_G" | .boundaryStorage => "boundary_storage"
  | .beta0 => "beta_0"
  | .pmnsE11 => "pmns_e11"
  | .pmnsE12 => "pmns_e12"
  | .pmnsE13 => "pmns_e13"
  | .pmnsE21 => "pmns_e21"
  | .pmnsE22 => "pmns_e22"
  | .pmnsE23 => "pmns_e23"
  | .pmnsE31 => "pmns_e31"
  | .pmnsE32 => "pmns_e32"
  | .pmnsE33 => "pmns_e33"
  | .tauRatio => "tau_ratio"
  | .topRatio => "top_ratio"
  | .bOverS => "mb_over_ms" | .cOverS => "mc_over_ms" | .bOverC => "mb_over_mc"
  | .tauMuOverE => "tau_mu_over_e" | .tauUniversality => "tau_e_over_mu_width"
  | .tauBeUndressed => "tau_be_undressed"
  | .tauBeDressed => "tau_be_dressed"
  | .rTauUndressed => "r_tau_undressed"
  | .rTauDressed => "r_tau_dressed"
  | .tauLifetimeUndressed => "tau_lifetime_s_undressed"
  | .tauLifetimeDressed => "tau_lifetime_s_dressed"
  | .protonRadius => "proton_radius"
  | .pion0MeV => "pion0_mev"
  | .kaon0MeV => "kaon0_mev"
  | .kaonPlusMeV => "kaon_plus_mev"
  | .baryonPmJ => "baryon_pmJ"
  | .baryonPm3J => "baryon_pm3J"
  | .pionPlusMeV => "pion_plus_mev"
  | .lambda0MeV => "lambda0_mev"
  | .gANucleon => "g_a_nucleon"
  | .lambdaMomentCore => "mu_lambda_core"
  | .omegaMomentCore => "mu_omega_core"
  | .fPiMeV => "f_pi_mev"
  | .fKMeV => "f_k_mev"
  | .wRatio => "w_ratio"
  | .gaugeHyper => "gauge_hyper"
  | .gaugeColour => "gauge_colour"
  | .zEq => "z_eq"
  | .darkRaw => "dark_raw"
  | .cLight => "c_light"
  | .vonKlitzing => "von_klitzing"
  | .planckChargeAtt => "planck_charge_attenuation"
  | .planckChargeRatio => "planck_charge_ratio"
  | .planckMass => "planck_mass"
  | .ckmS13 => "ckm_s13"
  | .ckmS23 => "ckm_s23"
  | .ckmVcb => "ckm_vcb"
  | .wMassUnc => "w_mass_uncorrected"
  | .zMassUnc => "z_mass_uncorrected"
  | .gWeak => "g_weak"
  | .gPrime => "g_prime"
  | .electronClosure => "electron_closure"
  | .vud => "vud"
  | .vudDressed => "vud_dressed"
  | .bRes => "b_res"
  | .neutronSpectralFraction => "neutron_spectral_fraction"
  | .muonLifetimeSeconds => "muon_lifetime_s"
  | .neutronLifetimePredicted => "neutron_lifetime_predicted_s"
  | .pionLifetimePredicted => "pion_lifetime_predicted_s"
  | .kaonMuLifetimeSeconds => "kaon_muonic_partial_lifetime_s"
  | .kaonPionRatio => "kaon_pion_width_ratio"
  | .pionFiniteWidth => "pion_finite_width"
  | .pionFiniteLifetime => "pion_finite_lifetime"
  | .kaonFiniteWidth => "kaon_finite_width"
  | .kaonFiniteLifetime => "kaon_finite_lifetime"
  | .neutralPionFiniteWidth => "neutral_pion_finite_width"
  | .neutralPionFiniteLifetime => "neutral_pion_finite_lifetime"
  | .pionFiniteLifetimeSeconds => "pion_finite_lifetime_s"
  | .kaonFiniteLifetimeSeconds => "kaon_finite_lifetime_s"
  | .neutralPionFiniteLifetimeSeconds => "neutral_pion_finite_lifetime_s"
  | .rydbergEV => "rydberg_ev"
  | .bohrRadius => "bohr_radius"
  | .shell4 => "shell_capacity_n4"
  | .generations => "light_generations"

/-- Exact rational bounds, including exact values as equal endpoints. These
are closed enclosures; the underlying theorems often prove strict inequalities. -/
def bounds : Key → Rat × Rat
  | .inverseAlpha => (137.035999212381397211, 137.035999212381397213)
  | .alpha => (0.007297352562, 0.007297352563)
  | .overhead => (171/172, 171/172)
  | .footprint => (8295/43, 8295/43)
  | .weakFraction => (1849/8295, 1849/8295)
  | .scalar => (128/989, 128/989)
  | .scalarToll => (256/989, 256/989)
  | .electronYukawa => (0.00000293502845, 0.00000293502847)
  | .strong => (0.11799520370, 0.11799520373)
  | .vevRatio => (481839.81165, 481839.81166)
  | .electronMassInput => (0.00051099895069, 0.00051099895069)
  | .vev => (246.2196381, 246.2196382)
  | .higgsMass => (125.2692638, 125.2692640)
  | .fermi => (0.00001166378, 0.00001166380)
  | .jarlskog => (0.00002999, 0.00003000)
  | .load => (1491/1376, 1491/1376)
  | .hubbleLate => (502467/6880, 502467/6880)
  | .clusteringLate => (143104/186375, 143104/186375)
  | .protonRatio => (1836.152673444, 1836.152673445)
  | .muonRatio => (206.7682722, 206.7682723)
  | .neutronRatio => (1838.6836620, 1838.6836621)
  | .hubbleSigma => (1491/2752, 1491/2752)
  | .s8Sigma => (2236/186375, 2236/186375)
  | .omegaRatio => (5.3775, 5.3776)
  | .wolfLambda => (0.22439, 0.22440)
  | .wolfA => (0.8200, 0.8207)
  | .wolfRho => (0.1478, 0.1479)
  | .wolfEta => (0.3494, 0.3495)
  | .sin2Theta12 => (0.314159, 0.31416)
  | .sin2Theta23 => (0.57479, 0.57481)
  | .sin2Theta13 => (0.0218920, 0.0218921)
  | .pmnsJ => (-0.0315, -0.0312)
  | .delta => (43, 43) | .nu => (16, 16) | .sigma => (5, 5) | .chi => (2, 2) | .dimD => (4, 4)
  | .cap => (135.0884, 135.0885)
  | .mapT => (2, 2) | .protocol => (-1/167, -1/167) | .governor => (-2/43, -2/43)
  | .toll => (334/(32^3*5*172), 334/(32^3*5*172))
  | .margin => (1/(31*6*43^2), 1/(31*6*43^2))
  | .lIntrinsic => (23, 23) | .lEmbed => (31, 31) | .lSubstrate => (188, 188)
  | .nSites => (32, 32) | .rm => (172, 172)
  | .msOverMd => (19.964, 19.966)
  | .msOverMud => (27.219, 27.221)
  | .muOverMd => (0.4669, 0.4670)
  | .pm3J => (0.000030848, 0.000030850) | .cabibbo => (0.2243994, 0.2243995)
  | .nc => (3, 3) | .weinbergGut => (0.375, 0.375)
  | .alphaG => ((17517995 : Rat) / (10 : Rat)^52, (17517996 : Rat) / (10 : Rat)^52)
  | .boundaryStorage => (2/3, 2/3)
  | .beta0 => (9, 9)
  | .pmnsE11 => (0.6708, 0.6709)
  | .pmnsE12 => (0.3072, 0.3073)
  | .pmnsE13 => (0.0218, 0.0219)
  | .pmnsE21 => (0.1645, 0.1646)
  | .pmnsE22 => (0.2731, 0.2733)
  | .pmnsE23 => (0.5622, 0.5623)
  | .pmnsE31 => (0.1645, 0.1646)
  | .pmnsE32 => (0.4195, 0.4196)
  | .pmnsE33 => (0.4158, 0.416)
  | .tauRatio => (3477.36, 3477.37)
  | .topRatio => (337725, 337731)
  | .bOverS => (54.027, 54.029)
  | .cOverS => (11.795, 11.796)
  | .bOverC => (4.580, 4.581)
  | .tauMuOverE => (0.9725, 0.9730)
  | .tauUniversality => (1.3458e6, 1.3461e6)
  | .tauBeUndressed => (0.1771, 0.1796)
  | .tauBeDressed => (0.1771, 0.1798)
  | .rTauUndressed => (3.599, 3.671)
  | .rTauDressed => (3.592, 3.6642)
  | .tauLifetimeUndressed => (2.890e-13, 2.932e-13)
  | .tauLifetimeDressed => (2.890e-13, 2.936e-13)
  | .protonRadius => (0.8412356, 0.8412357)
  | .pion0MeV => (134.977014, 134.977015)
  | .kaon0MeV => (497.612411, 497.612412)
  | .kaonPlusMeV => (493.676245, 493.676246)
  | .baryonPmJ => (5.90e-10, 5.91e-10)
  | .baryonPm3J => (6.07e-10, 6.08e-10)
  | .pionPlusMeV => (139.570411, 139.570412)
  | .lambda0MeV => (1113.47878, 1113.47879)
  | .gANucleon => (1.2842, 1.2844)
  | .lambdaMomentCore => (-0.64085, -0.64084)
  | .omegaMomentCore => (-1.92255, -1.92252)
  | .fPiMeV => (130.27, 130.28)
  | .fKMeV => (154.56, 154.57)
  | .wRatio => (0.8815297, 0.8815298)
  | .gaugeHyper => (6446/43, 6446/43)
  | .gaugeColour => (513/43, 513/43)
  | .zEq => (3377.2121, 3377.2122)
  | .darkRaw => (31/6, 31/6)
  | .cLight => (149896229/5000000, 149896229/5000000)
  | .vonKlitzing => (25812.8074694137, 25812.8074694138)
  | .planckChargeAtt => (11.70623761984957, 11.70623761984958)
  | .planckChargeRatio => (0.0854245430918, 0.0854245430919)
  | .planckMass => (1.22089354e+19, 1.22089358e+19)
  | .ckmS13 => (0.0036073, 0.0036074)
  | .ckmS23 => (0.041308, 0.0413084)
  | .ckmVcb => (0.041308, 0.0413081)
  | .wMassUnc => (78.96, 78.97)
  | .zMassUnc => (89.57, 89.58)
  | .gWeak => (0.6413, 0.6415)
  | .gPrime => (0.3435, 0.3436)
  | .electronClosure => (0.99972687, 0.99972689)
  | .vud => (0.97449, 0.974499)
  | .vudDressed => (0.97354, 0.97357)
  | .bRes => (15.3260359807, 15.3260359808)
  | .neutronSpectralFraction => (0.45, 1)
  | .muonLifetimeSeconds => (2.1969728e-6, 2.1969821e-6)
  | .neutronLifetimePredicted => (867.9, 868.3)
  | .pionLifetimePredicted => (2.61592e-8, 2.61602e-8)
  | .kaonMuLifetimeSeconds => (1.99692e-8, 1.99700e-8)
  | .kaonPionRatio => (1.309978, 1.309980)
  | .pionFiniteWidth => (4.9e-14, 5.16e-14)
  | .pionFiniteLifetime => (1.9e13, 2.05e13)
  | .kaonFiniteWidth => (6.1e-14, 6.47e-14)
  | .kaonFiniteLifetime => (1.54e13, 1.64e13)
  | .neutralPionFiniteWidth => (1.52e-5, 1.523e-5)
  | .neutralPionFiniteLifetime => (6.56e4, 6.58e4)
  | .pionFiniteLifetimeSeconds => (2.44e-8, 2.65e-8)
  | .kaonFiniteLifetimeSeconds => (1.98e-8, 2.12e-8)
  | .neutralPionFiniteLifetimeSeconds => (8.44e-17, 8.48e-17)
  | .rydbergEV => (13.6056931158, 13.6056931159)
  | .bohrRadius => (0.5291772106829, 0.5291772106830)
  | .shell4 => (32, 32)
  | .generations => (3, 3)

def Key.unit : Key → String
  | .electronMassInput | .vev | .higgsMass => "GeV"
  | .pion0MeV | .kaon0MeV | .kaonPlusMeV | .pionPlusMeV | .fPiMeV | .fKMeV | .lambda0MeV => "MeV"
  | .protonRadius => "fm"
  | .cLight => "10^7 m/s" | .vonKlitzing => "Ω" | .planckMass => "GeV"
  | .wMassUnc | .zMassUnc => "GeV"
  | .neutronSpectralFraction => "1"
  | .muonLifetimeSeconds | .neutronLifetimePredicted
  | .pionLifetimePredicted | .kaonMuLifetimeSeconds
  | .tauLifetimeUndressed | .tauLifetimeDressed
  | .pionFiniteLifetimeSeconds | .kaonFiniteLifetimeSeconds
  | .neutralPionFiniteLifetimeSeconds => "s"
  | .pionFiniteWidth | .kaonFiniteWidth | .neutralPionFiniteWidth => "m_e"
  | .pionFiniteLifetime | .kaonFiniteLifetime | .neutralPionFiniteLifetime => "m_e^-1"
  | .hubbleLate => "km/s/Mpc"
  | .rydbergEV => "eV" | .bohrRadius => "Å" | .shell4 => "states"
  | .generations => "generations"
  | .fermi => "GeV^-2"
  | .lambdaMomentCore | .omegaMomentCore => "μ_N"
  | _ => "dimensionless"

def Key.inputs : Key → List String
  | .vev | .higgsMass | .fermi => ["electron_mass_input"]
  | .planckMass => ["electron_mass_input"]
  | .wMassUnc | .zMassUnc => ["electron_mass_input"]
  | .rydbergEV | .bohrRadius => ["electron_mass_input"]
  | .pion0MeV | .kaon0MeV | .kaonPlusMeV | .pionPlusMeV | .fPiMeV | .fKMeV | .lambda0MeV => ["electron_mass_input"]
  | .protonRadius => ["electron_mass_input"]
  | .kaonMuLifetimeSeconds => ["electron_mass_input", "delta_K"]
  | .vonKlitzing => ["c_light"]
  | .hubbleLate => ["h0_anchor"]
  | .clusteringLate => ["s8_anchor"]
  | .hubbleSigma => ["h0_sigma_anchor"]
  | .s8Sigma => ["s8_sigma_anchor"]
  | _ => []

def Key.role : Key → String
  | .electronMassInput | .cLight => "external_input"
  | _ => "conditional_model_value"

def Key.theoremName : Key → String
  | .inverseAlpha => "E8Substrate.geometricIndex_bounds"
  | .alpha => "E8Constants.Values.alpha_bounds"
  | .overhead | .footprint | .weakFraction | .scalar | .scalarToll => "E8Constants.exact_partition_values"
  | .electronYukawa => "E8Constants.Values.electron_bounds"
  | .strong => "E8Constants.Values.strong_bounds"
  | .vevRatio => "E8Constants.Values.vev_ratio_bounds"
  | .electronMassInput => "E8Constants.Values.electronGeV (supplied benchmark)"
  | .vev => "E8Constants.Values.vev_bounds"
  | .higgsMass => "E8Constants.Values.higgs_bounds"
  | .fermi => "E8Constants.Values.fermi_bounds"
  | .jarlskog => "ParticleTransfer.Values.jarlskog_bounds"
  | .load => "PMCosmology.Scaling.exact_ratios"
  | .hubbleLate | .clusteringLate => "PMCosmology.SubstrateLoad.revised_numerical_outputs"
  | .protonRatio => "HadronConstants.CompositeMasses.proton_value"
  | .muonRatio => "ParticleConstants.Values.muon_value"
  | .neutronRatio => "HadronConstants.CompositeMasses.neutron_value"
  | .hubbleSigma => "PMCosmology.Tensions.hubbleInputSigma_exact"
  | .s8Sigma => "PMCosmology.Tensions.s8InputSigma_exact"
  | .omegaRatio => "PMCosmology.Tensions.omegaRatio_bounds"
  | .wolfLambda => "ParticleTransfer.Values.wolfLambda_bounds"
  | .wolfA => "ParticleTransfer.Values.wolfA_bounds"
  | .wolfRho => "ParticleTransfer.Values.wolfRho_bounds"
  | .wolfEta => "ParticleTransfer.Values.wolfEta_bounds"
  | .sin2Theta12 | .sin2Theta23 | .sin2Theta13 => "ParticleTransfer.Values.pmnsSin2_bounds"
  | .pmnsJ => "ParticleTransfer.Values.pmnsJarlskog_bounds"
  | .delta | .nu | .sigma | .chi | .dimD => "E8Substrate.Derived.parameters_forced"
  | .cap => "E8Substrate.capacityTerm" | .mapT => "E8Substrate.mapTerm"
  | .protocol => "E8Substrate.protocolTerm" | .governor => "E8Substrate.governorTerm"
  | .toll => "E8Substrate.tollTerm" | .margin => "E8Substrate.marginTerm"
  | .lIntrinsic | .lEmbed | .lSubstrate | .nSites | .rm => "E8Substrate.Derived.parameters_forced"
  | .msOverMd => "ParticleConstants.Values.sOverD_value"
  | .msOverMud => "ParticleConstants.Values.sOverMud_value"
  | .muOverMd => "ParticleConstants.Values.uOverD_value"
  | .pm3J => "ParticleTransfer.Values.jarlskogGeo_bounds" | .cabibbo => "ParticleTransfer.Values.cabibbo_bounds"
  | .nc | .weinbergGut | .boundaryStorage => "E8Substrate.Derived.parameters_forced"
  | .alphaG => "E8Constants.Values.channels_as_frame"
  | .beta0 => "E8Constants.beta_positive_iff"
  | .pmnsE11 => "ParticleTransfer.Values.pmnsEntry_bounds"
  | .pmnsE12 => "ParticleTransfer.Values.pmnsEntry_bounds"
  | .pmnsE13 => "ParticleTransfer.Values.pmnsEntry_bounds"
  | .pmnsE21 => "ParticleTransfer.Values.pmnsEntry_bounds"
  | .pmnsE22 => "ParticleTransfer.Values.pmnsEntry_bounds"
  | .pmnsE23 => "ParticleTransfer.Values.pmnsEntry_bounds"
  | .pmnsE31 => "ParticleTransfer.Values.pmnsEntry_bounds"
  | .pmnsE32 => "ParticleTransfer.Values.pmnsEntry_bounds"
  | .pmnsE33 => "ParticleTransfer.Values.pmnsEntry_bounds"
  | .tauRatio => "ParticleConstants.Values.tau_value"
  | .topRatio => "ParticleConstants.Values.top_value"
  | .bOverS => "ParticleConstants.Values.bOverS_value"
  | .cOverS => "ParticleConstants.Values.cOverS_value"
  | .bOverC => "ParticleConstants.Values.bOverC_value"
  | .tauMuOverE => "ParticleTransitions.Values.muOverECorrected_bounds"
  | .tauUniversality => "ParticleTransitions.Values.universality_bounds"
  | .tauBeUndressed => "HadronTransitions.TauHadronic.be_undressed_bounds"
  | .tauBeDressed => "HadronTransitions.TauHadronic.be_dressed_bounds"
  | .rTauUndressed => "HadronTransitions.TauHadronic.RtauUndressed_bounds"
  | .rTauDressed => "HadronTransitions.TauHadronic.RtauDressed_bounds"
  | .tauLifetimeUndressed | .tauLifetimeDressed =>
      "HadronTransitions.TauHadronic.tauLifetime_bounds"
  | .protonRadius => "HadronConstants.CompositeMasses.protonRadius_value"
  | .pion0MeV => "HadronConstants.CompositeMasses.pion0_mev_value"
  | .kaon0MeV => "HadronConstants.CompositeMasses.kaon0_mev_value"
  | .kaonPlusMeV => "HadronConstants.CompositeMasses.kaonPlus_mev_value"
  | .baryonPmJ => "PMCosmology.Primordial.baryon_windows"
  | .baryonPm3J => "PMCosmology.Primordial.baryon_windows"
  | .pionPlusMeV => "HadronConstants.CompositeMasses.pionPlus_mev_value"
  | .lambda0MeV => "HadronConstants.HadronTemplate.lambda0_template_mev"
  | .gANucleon => "HadronTransitions.PionCloud.gA_bounds"
  | .lambdaMomentCore => "HadronConstants.MagneticShare.lambdaCore_bounds"
  | .omegaMomentCore => "HadronConstants.MagneticShare.omegaCore_bounds"
  | .fPiMeV => "HadronTransitions.PionWidth.pionDecayConstantMeV_bounds"
  | .fKMeV => "HadronTransitions.KaonWidth.kaonDecayConstantMeV_bounds"
  | .wRatio => "E8Constants.Values.ratio_bounds"
  | .gaugeHyper => "E8Constants.Values.hyper_value"
  | .gaugeColour => "E8Constants.Values.colour_ledger"
  | .zEq => "PMCosmology.Background.z_eq_bounds"
  | .darkRaw => "PMCosmology.Scaling.exact_ratios"
  | .cLight => "E8Substrate.speedOfLight_value"
  | .vonKlitzing => "E8Substrate.vonKlitzing_bounds"
  | .planckChargeAtt => "E8Substrate.planckChargeAttenuation_bounds"
  | .planckChargeRatio => "E8Substrate.planckChargeRatio_bounds"
  | .planckMass => "E8Constants.Values.planckMass_bounds"
  | .ckmS13 => "ParticleTransfer.Values.ckmS13_bounds"
  | .ckmS23 => "ParticleTransfer.Values.ckmS23_bounds"
  | .ckmVcb => "ParticleTransfer.Values.vcb_bounds"
  | .wMassUnc => "E8Constants.Values.w_mass_bounds"
  | .zMassUnc => "E8Constants.Values.z_mass_bounds"
  | .gWeak => "E8Constants.Values.coupling_bounds"
  | .gPrime => "E8Constants.Values.coupling_bounds"
  | .electronClosure => "E8Constants.Values.electron_closure_bounds"
  | .vud => "ParticleTransfer.Values.vud_bounds"
  | .vudDressed => "ParticleTransfer.Values.vudDressed_bounds"
  | .bRes => "E8Constants.Values.residual_tight_bounds"
  | .neutronSpectralFraction => "HadronTransitions.neutronSpectralFraction_bounds"
  | .muonLifetimeSeconds => "ParticleTransitions.Values.muonLifetimeSeconds_bounds"
  | .neutronLifetimePredicted => "HadronTransitions.NeutronContinuum.neutronLifetimeContinuumCompleteSeconds_bounds"
  | .pionLifetimePredicted => "HadronTransitions.ChargedCurrentRate.pionMuLifetimeSeconds_bounds"
  | .kaonMuLifetimeSeconds => "HadronTransitions.ChargedCurrentRate.kaonMuLifetimeSeconds_bounds"
  | .kaonPionRatio => "HadronTransitions.ChargedCurrentRate.kaonPionRatioRadiative_bounds"
  | .pionFiniteWidth => "HadronTransitions.pionFiniteWidth_bounds"
  | .pionFiniteLifetime => "HadronTransitions.pionFiniteLifetime_bounds"
  | .kaonFiniteWidth => "HadronTransitions.kaonFiniteWidth_bounds"
  | .kaonFiniteLifetime => "HadronTransitions.kaonFiniteLifetime_bounds"
  | .neutralPionFiniteWidth => "HadronTransitions.neutralPionFiniteWidth_bounds"
  | .neutralPionFiniteLifetime => "HadronTransitions.neutralPionFiniteLifetime_bounds"
  | .pionFiniteLifetimeSeconds => "HadronTransitions.pionFiniteLifetimeSeconds_bounds"
  | .kaonFiniteLifetimeSeconds => "HadronTransitions.kaonFiniteLifetimeSeconds_bounds"
  | .neutralPionFiniteLifetimeSeconds => "HadronTransitions.neutralPionFiniteLifetimeSeconds_bounds"
  | .rydbergEV => "PMAtoms.rydbergEV_bounds"
  | .bohrRadius => "PMAtoms.bohrRadius_bounds"
  | .shell4 => "PMAtoms.shell_capacities"
  | .generations => "E8Substrate.Generation.card"

/-- Owning top-level module, read from the canonical theorem citation. -/
def Key.moduleName (k : Key) : String := (k.theoremName.splitOn ".").headD "Unknown"

/-- Library-tower display order; new owners are still included by the reporter. -/
def moduleOrder : List String :=
  ["PersistenceMechanics", "E8Substrate", "E8Action", "E8Constants", "E8Transfer", "ParticleSubstrate",
   "ParticleAction", "ParticleConstants", "ParticleTransitions", "ParticleTransfer",
   "HadronSubstrate", "HadronAction", "HadronConstants", "HadronTransitions", "HadronTransfer", "PMAtoms", "PMCosmology"]

/-- Within a module, fermion mass readouts come first. -/
def Key.moduleRank : Key → Nat
  | .muonRatio | .tauRatio | .topRatio | .bOverS | .cOverS | .bOverC | .msOverMd | .msOverMud | .muOverMd => 0
  | _ => 1

/-- The LaTeX formula for `--latex` (hand-written; every key must have one). The text and JSON
outputs use `Key.leanFormula`, which `E8PConstantsProof` checks against the Lean definitions. -/
def Key.formula : Key → String
  | .inverseAlpha => "\\pi\\Delta+\\chi-\\frac{1}{D\\Delta-\\sigma}-\\frac{\\chi}{\\Delta}+T+PM"
  | .alpha => "1/\\alpha^{-1}"
  | .overhead => "\\frac{D\\Delta-1}{D\\Delta}"
  | .weakFraction => "\\frac{\\Delta}{D\\Delta+\\nu+\\sigma}"
  | .footprint => "R_M+\\nu\\,\\frac{D\\Delta-1}{D\\Delta}+\\sigma"
  | .scalar => "\\lambda=\\frac{(\\sigma-\\chi)-1/\\Delta}{\\nu+\\sigma+\\chi}"
  | .scalarToll => "2\\lambda"
  | .vevRatio => "\\frac{v}{m_e}=\\frac{\\chi\\Delta^2-(\\nu+D\\Delta)}{\\alpha}\\left(1+\\frac{\\alpha}{d_{\\rm eff}}\\right)\\left(1-\\frac{y_0}{\\sigma-\\chi}\\right)"
  | .electronMassInput => "m_e\\ \\text{(CODATA 2022, unit input)}"
  | .vudDressed => "|V_{ud}|=q\\,c_{12}c_{13},\\ q^2=515/516"
  | .neutronSpectralFraction => "HadronTransitions.neutronSpectralFraction"
  | .strong => "\\frac{\\nu\\cdot\\eta+1/D}{\\alpha^{-1}}"
  | .electronYukawa => "\\sqrt{2}/(v/m_e)"
  | .vev => "v_{geo}\\left(1+\\frac{\\alpha}{D+\\chi/4\\pi}\\right)"
  | .higgsMass => "\\sqrt{2\\lambda}\\,v"
  | .jarlskog => "\\phi^2\\cdot T_{geo}"
  | .load => "1+\\frac{1}{2\\nu}+\\frac{\\chi}{\\Delta}+\\frac{1}{D\\Delta}"
  | .muonRatio => "\\Delta\\sigma-\\chi-2\\pi+\\frac{\\alpha(\\chi+\\sigma)}{1-\\alpha}"
  | .protonRatio => "\\Delta^2-\\pi D-\\frac{1}{D}+5Z_{TOL}-\\frac{Z_{MAR}}{\\chi}-\\alpha(D+\\frac1D)"
  | .neutronRatio => "\\Delta^2-\\pi D-\\frac1D+\\frac{\\sigma}{2}+3Z_{TOL}-Z_{MAR}"
  | .omegaRatio => "\\frac{248}{3\\nu(1-\\chi/\\Delta+\\alpha)}"
  | .wolfLambda => "|V_{us}|" | .wolfA => "|V_{cb}|/\\lambda^2"
  | .wolfRho => "\\bar\\rho" | .wolfEta => "\\bar\\eta"
  | .sin2Theta12 => "\\sin^2\\theta_{12}" | .sin2Theta23 => "\\sin^2\\theta_{23}"
  | .sin2Theta13 => "\\sin^2\\theta_{13}" | .pmnsJ => "J_{PMNS}"
  | .delta => "\\Delta" | .nu => "\\nu" | .sigma => "\\sigma"
  | .chi => "\\chi" | .dimD => "D"
  | .cap => "\\pi\\Delta" | .mapT => "\\chi"
  | .protocol => "-\\frac{1}{D\\Delta-\\sigma}"
  | .governor => "-\\frac{\\chi}{\\Delta}"
  | .toll => "\\frac{\\chi(D\\Delta-\\sigma)}{(2\\nu)^3\\sigma D\\Delta}"
  | .margin => "\\frac{1}{(2D+\\sigma+2\\chi)(\\sigma+1)\\Delta^2}"
  | .lIntrinsic => "\\chi+\\nu+\\sigma" | .lEmbed => "2D+\\chi+\\nu+\\sigma"
  | .lSubstrate => "D\\Delta+\\nu" | .nSites => "2\\nu" | .rm => "D\\Delta"
  | .msOverMd => "\\frac{D\\Delta-1+L+M}{2\\pi\\chi-D}"
  | .msOverMud => "\\frac{D\\Delta-1+L+M}{\\pi\\chi}"
  | .muOverMd => "\\frac{D}{2\\pi\\chi-D}"
  | .pm3J => "\\phi^2 T_{geo}" | .cabibbo => "\\pi/(\\nu-\\chi)"
  | .nc => "\\sigma-\\chi" | .weinbergGut => "\\frac{N_c}{2D}"
  | .alphaG => "B_{res}\\,\\alpha^{\\Delta/2}" | .boundaryStorage => "\\chi/(\\sigma-\\chi)"
  | .beta0 => "11-\\frac{2}{3}n_f"
  | .pmnsE11 => "|U_{ee}|^2"
  | .pmnsE12 => "|U_{emu}|^2"
  | .pmnsE13 => "|U_{etau}|^2"
  | .pmnsE21 => "|U_{mue}|^2"
  | .pmnsE22 => "|U_{mumu}|^2"
  | .pmnsE23 => "|U_{mutau}|^2"
  | .pmnsE31 => "|U_{taue}|^2"
  | .pmnsE32 => "|U_{taumu}|^2"
  | .pmnsE33 => "|U_{tautau}|^2"
  | .topRatio => "\\frac{v}{\\sqrt{2}}\\sqrt{\\frac{D\\Delta-(D-1)}{D\\Delta}}"
  | .tauRatio => "\\chi\\Delta^2-\\sigma\\Delta-\\chi-D+\\frac{\\alpha(\\chi+\\sigma+\\Delta)}{1-\\alpha}+M"
  | .tauMuOverE => "(f(x_\\mu)\\Phi_\\mu+\\sum_{n=1}^3c_n(\\Delta_\\mu)(\\alpha_\\tau/\\pi)^n)/(f(x_e)\\Phi_e+\\sum_{n=1}^3c_n(\\Delta_e)(\\alpha_\\tau/\\pi)^n)"
  | .tauUniversality => "(m_\\tau/m_\\mu)^5 (f(r_e,\\tau)\\Phi_\\tau+\\Delta q_\\tau)/(f(r_e,\\mu)(1+\\Delta q_\\mu/f(r_e,\\mu))w_\\mu)"
  | .tauBeUndressed => "1/(1+B_\\mu/B_e+3h|V_{ud}|^2+3h|V_{us}|^2(1+\\delta_{ms})+\\delta_{NP});\\ \\mathrm{undressed}"
  | .tauBeDressed => "1/(1+B_\\mu/B_e+3h|V_{ud}|^2+3h|V_{us}|^2(1+\\delta_{ms})+\\delta_{NP});\\ \\mathrm{dressed}"
  | .rTauUndressed => "3h(|V_{ud}|^2+|V_{us}|^2)+3h|V_{us}|^2\\delta_{ms}+\\delta_{NP};\\ \\mathrm{undressed}"
  | .rTauDressed => "3h(|V_{ud}|^2+|V_{us}|^2)+3h|V_{us}|^2\\delta_{ms}+\\delta_{NP};\\ \\mathrm{dressed}"
  | .tauLifetimeUndressed => "B_e\\tau_\\mu/(\\Gamma(\\tau\\to e)/\\Gamma(\\mu\\to e));\\ \\mathrm{undressed}"
  | .tauLifetimeDressed => "B_e\\tau_\\mu/(\\Gamma(\\tau\\to e)/\\Gamma(\\mu\\to e));\\ \\mathrm{dressed}"
  | .bOverS => "\\frac{\\sigma\\Delta^2-1-D+L+M}{D\\Delta-1+L+M}"
  | .cOverS => "\\frac{\\Delta^2+D\\Delta-1-(D-1)+L+M}{D\\Delta-1+L+M}"
  | .bOverC => "\\frac{\\sigma\\Delta^2-1-D+L+M}{\\Delta^2+D\\Delta-1-(D-1)+L+M}"
  | .protonRadius => "4\\hbar/(m_p c)"
  | .pion0MeV => "2\\alpha^{-1}-\\sigma\\chi+1/(\\nu-\\chi)"
  | .kaon0MeV => "(\\sigma+\\chi)\\alpha^{-1}-\\sigma+D\\sigma-2\\pi/(\\nu-\\chi)"
  | .kaonPlusMeV => "(\\sigma+\\chi)\\alpha^{-1}-\\sigma+D\\pi-1/\\sqrt2-\\alpha(\\sigma-\\chi)/\\chi"
  | .baryonPmJ => "B(\\mathrm{pm}J)"
  | .baryonPm3J => "B(\\mathrm{pm3}J)"
  | .pionPlusMeV => "2\\alpha^{-1}-\\sigma\\chi+1/(\\nu-\\chi)+\\sigma+D-\\alpha(\\sigma-\\chi)/\\chi"
  | .lambda0MeV => "\\Delta^2+(\\sigma/2)\\alpha^{-1}-\\pi D"
  | .gANucleon => "\\tfrac{5}{3}\\langle\\Sigma_z\\rangle\\ \\text{with the carrier's pion cloud}"
  | .lambdaMomentCore => "-\\tfrac13\\,m_p/\\big((m_p+m_n)/6+(\\sigma/2)\\alpha^{-1}\\big)"
  | .omegaMomentCore => "3\\mu_\\Lambda"
  | .fPiMeV => "f_\\pi=v/(\\Delta^2+\\Delta-\\chi)"
  | .fKMeV => "f_K=v/(\\Delta^2-\\nu^2)"
  | .wRatio => "\\sqrt{1-\\Delta/N_{sys}}"
  | .gaugeHyper => "129+5+16\\eta"
  | .gaugeColour => "12\\eta"
  | .zEq => "1075\\pi"
  | .darkRaw => "31/6"
  | .cLight => "c"
  | .vonKlitzing => "2\\pi c/\\alpha"
  | .planckChargeAtt => "\\sqrt{\\alpha^{-1}}"
  | .planckChargeRatio => "1/\\sqrt{\\alpha^{-1}}"
  | .planckMass => "E8Substrate.SIUnits.electronMassGeV / √(Depth.gravity E8Substrate.causalCoupling)"
  | .ckmS13 => "s_{13}"
  | .ckmS23 => "s_{23}"
  | .ckmVcb => "|V_{cb}|"
  | .wMassUnc => "\\sqrt{g^2}\\,v/2\\;(\\mathrm{uncorrected})"
  | .zMassUnc => "\\sqrt{g^2+g'^2}\\,v/2\\;(\\mathrm{uncorrected})"
  | .gWeak => "g"
  | .gPrime => "g'"
  | .electronClosure => "y_e v/(\\sqrt2\\,m_e)"
  | .vud => "|V_{ud}|=c_{12}c_{13}"
  | .bRes => "B_{res}=\\nu-\\chi/(\\sigma-\\chi)-\\alpha"
  | .rydbergEV => "R_\\infty=\\alpha^2 m_e c^2/2"
  | .bohrRadius => "a_0=\\hbar c/(\\alpha m_e c^2)"
  | .shell4 => "\\sum_{\\ell=0}^{n-1}2(2\\ell+1)=2n^2"
  | .generations => "|(\\mathbb{Z}_2)^2\\setminus\\{0\\}|=3"
  | .kaonPionRatio => "HadronTransitions.ChargedCurrentRate.kaonPionRatioRadiative"
  | .pionLifetimePredicted => "HadronTransitions.ChargedCurrentRate.pionMuLifetimeSeconds"
  | .kaonMuLifetimeSeconds => "HadronTransitions.ChargedCurrentRate.kaonMuLifetimeSeconds"
  | .neutronLifetimePredicted => "HadronTransitions.NeutronContinuum.neutronLifetimeContinuumCompleteSeconds"
  | .muonLifetimeSeconds => "\\tau_\\mu=192\\pi^3/(G_F^2 m_\\mu^5(f(r)+\\Delta q)(1+\\frac{3}{5}m_\\mu^2/M_W^2)),\\ \\Delta q=\\sum_{i=1}^3\\Delta q^{(i)}"
  | .fermi => "G_F=\\frac{1}{\\sqrt2\\,v^2}"
  | .hubbleLate => "H_0^{\\rm late}=67.4\\,\\mathcal L"
  | .clusteringLate => "S_8^{\\rm late}=0.832/\\mathcal L"
  | .hubbleSigma => "\\sigma_{H_0}=0.5\\,\\mathcal L"
  | .s8Sigma => "\\sigma_{S_8}=0.013/\\mathcal L"
  | .pionFiniteWidth => "HadronTransitions.pionFiniteWidth"
  | .pionFiniteLifetime => "HadronTransitions.pionFiniteLifetime"
  | .kaonFiniteWidth => "HadronTransitions.kaonFiniteWidth"
  | .kaonFiniteLifetime => "HadronTransitions.kaonFiniteLifetime"
  | .neutralPionFiniteWidth => "HadronTransitions.neutralPionFiniteWidth"
  | .neutralPionFiniteLifetime => "HadronTransitions.neutralPionFiniteLifetime"
  | .pionFiniteLifetimeSeconds => "HadronTransitions.pionFiniteLifetimeSeconds"
  | .kaonFiniteLifetimeSeconds => "HadronTransitions.kaonFiniteLifetimeSeconds"
  | .neutralPionFiniteLifetimeSeconds => "HadronTransitions.neutralPionFiniteLifetimeSeconds"

/-- Decay observable identity and approximation, separate from certified arithmetic bounds. -/
structure DecayInfo where
  observable : String
  channel : String
  correctionOrder : String
  normalization : String

/-- These describe the existing source formulas; they do not apply new corrections. -/
def Key.decayInfo : Key → Option DecayInfo
  | .muonLifetimeSeconds => some ⟨"total lifetime", "mu -> e nu nubar",
      "contact width, massive electron phase factor, radiative factor through three loops (H1 proved, running from RunningCoefficients, H2 photonic part supplied, tau loop, X3 = -18.3(1.6), muon loop at third order), orders 4-6 bounded, hadronic allowance, W propagator (E8 M_W)",
      "E8 G_F and the canonical muon row; hadronic terms are a model allowance, not an E8 input"⟩
  | .neutronLifetimePredicted => some ⟨"inclusive beta-channel lifetime approximation", "n -> p e nubar [gamma]",
      "continuum; full Fermi factor and electron outer radiative correction; axial EM matching and recoil omitted",
      "dressed q^2 V_ud^2 times (1 + Delta_R^V), Delta_R^V = 0.02467 supplied; g_A = 1.2843 from the carrier and its pion cloud (PionCloud); full Fermi factor and electron outer radiative correction included via the interval-certified supplied integral tools/neutron_rc_certificate.py"⟩
  | .pionFiniteWidth => some ⟨"muonic partial width", "pi+ -> mu+ nu",
      "two-body tree; all finite modes open", "no CKM or radiative factor; intermediate"⟩
  | .pionFiniteLifetime | .pionFiniteLifetimeSeconds => some ⟨"inverse muonic partial width", "pi+ -> mu+ nu",
      "two-body tree; all finite modes open", "no CKM or radiative factor; intermediate"⟩
  | .pionLifetimePredicted => some ⟨"inverse muonic partial width", "pi+ -> mu+ nu [gamma] comparison",
      "two-body tree times the full radiative correction (supplied delta_pi = 0.0176)",
      "E8 G_F; dressed CKM q^2|V_ud|^2 (q^2 = 515/516); each factor counted once"⟩
  | .kaonMuLifetimeSeconds => some ⟨"inverse muonic partial width", "K+ -> mu+ nu [gamma]",
      "two-body tree times the full radiative correction (supplied delta_K = 0.0107)",
      "E8 G_F; dressed CKM q^2|V_us|^2 (q^2 = 515/516); each factor counted once"⟩
  | .kaonFiniteWidth => some ⟨"muonic partial width", "K+ -> mu+ nu",
      "two-body tree; all finite modes open", "raw V_us squared; no radiative factor; intermediate"⟩
  | .kaonFiniteLifetime | .kaonFiniteLifetimeSeconds => some ⟨"inverse muonic partial width", "K+ -> mu+ nu",
      "two-body tree; all finite modes open", "raw V_us squared; no radiative factor; intermediate"⟩
  | .kaonPionRatio => some ⟨"ratio of muonic partial widths", "K_mu2 / pi_mu2 [gamma] comparison",
      "two-body tree ratio times (1 + delta_K)/(1 + delta_pi) (supplied)",
      "E8 V_us/V_ud; G_F and the dressing cancel; f_K/f_pi = 70/59"⟩
  | .neutralPionFiniteWidth => some ⟨"two-photon partial width", "pi0 -> gamma gamma",
      "leading anomaly formula; supplied triangle-loop normalization", "no Dalitz or other channels in this width"⟩
  | .neutralPionFiniteLifetime | .neutralPionFiniteLifetimeSeconds => some ⟨"inverse two-photon partial width", "pi0 -> gamma gamma",
      "leading anomaly formula; supplied triangle-loop normalization", "no Dalitz or other channels in this width"⟩
  | .tauBeUndressed | .tauBeDressed => some ⟨"electronic branching fraction", "tau -> e nu nubar / all",
      "massless pair dressing h, strange dimension-two correction, non-perturbative remainder",
      "undressed or uniformly dressed first-row CKM reading; B_mu/B_e from TauLeptonic"⟩
  | .rTauUndressed | .rTauDressed => some ⟨"inclusive hadronic width ratio", "tau -> hadrons / tau -> e nu nubar",
      "massless pair dressing h, strange dimension-two correction through the last known order, next term bounded, delta_NP interval",
      "undressed or uniformly dressed first-row CKM reading"⟩
  | .tauLifetimeUndressed | .tauLifetimeDressed => some ⟨"total lifetime", "tau -> all",
      "B_e from the inclusive hadronic width; E8 muon lifetime and tau/muon electronic-width ratio",
      "undressed or uniformly dressed first-row CKM reading"⟩
  | _ => none

/-- Known interpretation caveats shown alongside an audit row. -/
def Key.caveat : Key → String
  | .msOverMd | .msOverMud | .muOverMd => "colour rows compared only as ratios at one scale (ReadoutScale); u and d are template rows, d under the cited readings CoveringAtRest and ClosureByDown (FC LightPair)"
  | .wMassUnc => "uncorrected (tree-level); not scored, compare w_ratio"
  | .zMassUnc => "uncorrected (tree-level); not scored, compare w_ratio"
  | .electronYukawa => "closure value; repeats the vev comparison; no direct measurement of y_e exists"
  | .electronClosure => "Standard Model tree relation m = y v/√2; scheme-dependent (running electron mass ≈ 7% between m_e and m_H), so a 2.7e-4 gap is not a test of either derivation"
  | .darkRaw => "raw ratio before correction; not scored, compare omega_ratio"
  | .baryonPmJ => "Paper IV J; disagrees with Paper III (papers_disagree); not scored, compare baryon_pm3J"
  | .hubbleLate => "late-universe value; the CMB and BBN-calibrated DES references show the Hubble tension and are not scored"
  | .clusteringLate => "late-universe value; the CMB reference shows the S8 tension and is not scored"
  | .vud => "undressed; compare vud_dressed"
  | .muonRatio => "canonical row (RowTemplate); -2.3 sigma against CODATA (HFS with bound-state QED theory error, disputed), -0.2 sigma against the direct moment-ratio route (FC TODO)"
  | .tauRatio => "canonical row (RowTemplate), carried legs included"
  | .topRatio => "budget level v/sqrt2 times sqrt(169/172): the t reflects its three unfired colour-read cells (TopReserve); direct mass, pole ambiguity about 0.5 GeV"
  | .tauMuOverE => "common parent factors cancel; daughter W factors and loop series through three loops; orders 4-6 zero in the central value (TauLeptonic.muOverE_true)"
  | .tauUniversality => "direct loop series through three loops with named two-lepton threshold running; tau and muon W factors (DecayPremises)"
  | .tauBeUndressed => "supplied StrongDressing QCD coefficients and alpha_s(m_tau); undressed first-row CKM reading (|Vud|=c12 c13, |Vus|=s12 c13); includes m_s(m_tau) in [0.087,0.109] GeV, the dimension-two series 1+5.33a+46a^2 with c3 in [0,92], and delta_NP in [-0.010,0]; neither reading is canonical"
  | .tauBeDressed => "supplied StrongDressing QCD coefficients and alpha_s(m_tau); dressed first-row CKM reading (q|Vud|, q|Vus|, q^2=515/516); same strange and non-perturbative inputs as the undressed row; neither reading is canonical"
  | .rTauUndressed => "supplied StrongDressing QCD coefficients and alpha_s(m_tau); undressed first-row CKM reading; R_tau = 3h(|Vud|^2+|Vus|^2) + 3h|Vus|^2 delta_ms + delta_NP; h in [1.207,1.226]"
  | .rTauDressed => "supplied StrongDressing QCD coefficients and alpha_s(m_tau); dressed first-row CKM reading; same h, delta_ms and delta_NP as the undressed row; q^2=515/516"
  | .tauLifetimeUndressed => "supplied StrongDressing QCD coefficients and alpha_s(m_tau); undressed first-row CKM reading; tau_tau = B_e tau_mu / (Gamma(tau->e)/Gamma(mu->e)); comparison uses the tau lifetime, not the hadronic partial width"
  | .tauLifetimeDressed => "supplied StrongDressing QCD coefficients and alpha_s(m_tau); dressed first-row CKM reading; same E8 muon lifetime and universality ratio as the undressed row"
  | .bOverS | .cOverS | .bOverC => "colour rows compared only as ratios at one scale (ReadoutScale); c row uses one named reading (RowTemplate, FC TODO)"
  | .fKMeV => "FLAG 2024 lattice ~3.8σ low; assigned fK formula"
  | .fPiMeV => "FLAG 2024 lattice agrees"
  | .neutronSpectralFraction => "finite 3x3x3 channel; only lowest mode open; crude bounds"
  | .kaonPionRatio => "G_F, m_mu^2 and the dressing cancel; |V_us|^2/|V_ud|^2 and the supplied radiative difference (1 + delta_K)/(1 + delta_pi) = 0.9932 (arXiv:1509.02220); f_K/f_pi = 70/59 against FLAG 1.1934 is one input to the ratio; compare like partial widths"
  | .pionLifetimePredicted => "one charged-current normalization (HadronTransitions.ChargedCurrentRate): E8 G_F, f_pi = v/1890, dressed |V_ud| and the supplied full radiative correction delta_pi = 0.0176 (arXiv:1509.02220); the width tests the dressed product squared times (1 + delta_pi); pull excludes supplied radiative uncertainty; comparison uses tau_pi/BR(mu nu [gamma])"
  | .kaonMuLifetimeSeconds => "E8 G_F, f_K = v/1593 and dressed |V_us|; supplied full radiative correction delta_K = 0.0107 (arXiv:1509.02220); shares comparison inputs with the scored kaon/pion width ratio"
  | .muonLifetimeSeconds => "Tier Ladder muon: E8 G_F and muon row; corrections added to the phase factor through three loops; Dq1 with the massive electron (H1 = -(1/2) int F1 proved, electron-mass shift a mathematics value); Dq2 = H2 alpha_e^2 - 0.434 ppm + tau loop -0.0032 ppm; X3 = -18.3(1.6); muon loop +0.027 ppm; hadronic order-2 coefficient in [-0.0440,-0.0416] and order-3 in [0,0.054] ppm are a model allowance (needs the E8 hadron spectral function); orders 4-6 bounded; W factor within w_application"
  | .neutronLifetimePredicted => "continuum route: the emitted electron is not confined, so its modes are the continuum limit of the lattice; phase space as for the muon, full Fermi factor and electron outer radiative correction included (supplied integral certified by tools/neutron_rc_certificate.py); remaining gap is dominated by first-order g_A (PionCloud 1.2843 vs 1.2754) and low-energy axial matching"
  | .pionFiniteWidth | .pionFiniteLifetime | .pionFiniteLifetimeSeconds =>
      "raw muonic partial channel; no CKM or radiative factor; finite modes all open; broad intermediate enclosure"
  | .kaonFiniteWidth | .kaonFiniteLifetime | .kaonFiniteLifetimeSeconds =>
      "raw muonic partial channel, not total K lifetime; tree-level intermediate for kaon_muonic_partial_lifetime_s"
  | .neutralPionFiniteWidth | .neutralPionFiniteLifetime | .neutralPionFiniteLifetimeSeconds =>
      "gamma-gamma partial channel, not total pi0 lifetime; no Dalitz width; reference is the total-lifetime average divided by BR(gamma gamma)"
  | .rydbergEV | .bohrRadius => "atoms comparison; unit-sensitive"
  | .generations => "nonzero glue cosets of the aligned D4+D4 placement (exact count, no input); the total singlet is invisible (ProgramClasses.invisible_iff); N_nu counts light neutrinos (m < m_Z/2) only"
  | .lambda0MeV => "template only (hold plus covering), no rest term"
  | .gANucleon => "the Δ 9/2 lines = 310.6 MeV is derived (SpinFlip); cloud integrals supplied from tools/carrier_pion_cloud.py; first order (PionCloud)"
  | .lambdaMomentCore | .omegaMomentCore => "core only: each part read at the whole's share (MagneticShare); no kaon cloud"
  | _ => ""


/-- The Lean definition behind each key, as printed from Lean. `E8PConstantsProof` checks every
line against the definition (`#check_lean_formulas`); a stale or empty line fails the build and
the error prints the replacement lines. -/
def Key.leanFormula : Key → String
  | .inverseAlpha => "E8Substrate.capacityTerm E8Substrate.baseline + E8Substrate.mapTerm E8Substrate.baseline + E8Substrate.protocolTerm E8Substrate.baseline + E8Substrate.governorTerm E8Substrate.baseline + E8Substrate.tollTerm E8Substrate.baseline + E8Substrate.marginTerm E8Substrate.baseline"
  | .alpha => "1 / E8Substrate.geometricIndex"
  | .overhead => "↑(E8Substrate.E8Values.RM - 1) / ↑E8Substrate.E8Values.RM"
  | .footprint => "↑E8Substrate.E8Values.RM + ↑E8Substrate.E8Values.nu * overhead + ↑E8Substrate.E8Values.sigma"
  | .weakFraction => "↑E8Substrate.E8Values.Delta / footprint"
  | .scalar => "(↑E8Substrate.E8Values.sigma - ↑E8Substrate.E8Values.chi - 1 / ↑E8Substrate.E8Values.Delta) / (↑E8Substrate.E8Values.nu + ↑E8Substrate.E8Values.sigma + ↑E8Substrate.E8Values.chi)"
  | .scalarToll => "2 * selfCoupling"
  | .electronYukawa => "√2 / ElectroweakE8.vevRatio E8Substrate.causalCoupling"
  | .strong => "E8Substrate.causalCoupling * footprint / ColourChannels.colourLedger"
  | .vevRatio => "(↑E8Substrate.E8Values.chi * ↑E8Substrate.E8Values.Delta ^ 2 - (↑E8Substrate.E8Values.nu + ↑E8Substrate.E8Values.D * ↑E8Substrate.E8Values.Delta)) / Values.alpha * (1 + Values.alpha / ElectroweakE8.effectiveDimension) * (1 - ElectroweakE8.bareYukawa / (↑E8Substrate.E8Values.sigma - ↑E8Substrate.E8Values.chi))"
  | .electronMassInput => "OfScientific.ofScientific 51099895069 true 14"
  | .vev => "ElectroweakE8.vevRatio Values.alpha * Values.electronGeV"
  | .higgsMass => "√(2 * selfCoupling) * ElectroweakE8.vev Values.alpha Values.electronGeV"
  | .fermi => "1 / (√2 * ElectroweakE8.vev Values.alpha Values.electronGeV ^ 2)"
  | .jarlskog => "ParticleTransfer.CKM.c12 * ParticleTransfer.CKM.s12 * ParticleTransfer.CKM.c23 * ParticleTransfer.CKM.s23 * ParticleTransfer.CKM.c13 ^ 2 * ParticleTransfer.CKM.s13 * Real.sin ParticleTransfer.CKM.δ"
  | .load => "1 + 1 / 32 + 2 / 43 + 1 / 172"
  | .hubbleLate => "674 / 10 * PMCosmology.loadFactor"
  | .clusteringLate => "832 / 1000 / PMCosmology.loadFactor"
  | .protonRatio => "have base := (HadronConstants.CompositeTemplate.template HadronSubstrate.Composite.proton + if HadronAction.HadronForm.Closes HadronSubstrate.Composite.proton then 0 else HadronConstants.CompositeTemplate.lineCost HadronSubstrate.Composite.proton) + HadronConstants.CompositeTemplate.rest HadronSubstrate.Composite.proton (HadronConstants.CompositeTemplate.proposed HadronSubstrate.Composite.proton); match none with | none => base | some s => HadronConstants.CompositeTemplate.withSpin base (decide (HadronAction.HadronForm.Closes HadronSubstrate.Composite.proton)) s"
  | .neutronRatio => "have base := (HadronConstants.CompositeTemplate.template HadronSubstrate.Composite.neutron + if HadronAction.HadronForm.Closes HadronSubstrate.Composite.neutron then 0 else HadronConstants.CompositeTemplate.lineCost HadronSubstrate.Composite.neutron) + HadronConstants.CompositeTemplate.rest HadronSubstrate.Composite.neutron (HadronConstants.CompositeTemplate.proposed HadronSubstrate.Composite.neutron); match none with | none => base | some s => HadronConstants.CompositeTemplate.withSpin base (decide (HadronAction.HadronForm.Closes HadronSubstrate.Composite.neutron)) s"
  | .muonRatio => "ParticleConstants.RowTemplate.leptonRowValue ParticleConstants.RowTemplate.LeptonRow.mu"
  | .hubbleSigma => "1 / 2 * PMCosmology.loadFactor"
  | .s8Sigma => "13 / 1000 / PMCosmology.loadFactor"
  | .omegaRatio => "248 / (48 * (1 - 2 / 43 + 1 / E8Substrate.geometricIndex))"
  | .wolfLambda => "√(Complex.normSq (ParticleTransfer.Wolfenstein.matrix 0 1))"
  | .wolfA => "ParticleTransfer.Wolfenstein.mag ParticleTransfer.Wolfenstein.matrix 1 2 / ParticleTransfer.Wolfenstein.wLam ^ 2"
  | .wolfRho => "ParticleTransfer.CKM.c12 * ParticleTransfer.CKM.s13 * (ParticleTransfer.WolfensteinBar.P * Real.cos ParticleTransfer.CKM.δ + ParticleTransfer.WolfensteinBar.R) / (ParticleTransfer.CKM.s23 * ParticleTransfer.WolfensteinBar.apexDenominator)"
  | .wolfEta => "ParticleTransfer.CKM.c12 * ParticleTransfer.CKM.s13 * ParticleTransfer.WolfensteinBar.P * Real.sin ParticleTransfer.CKM.δ / (ParticleTransfer.CKM.s23 * ParticleTransfer.WolfensteinBar.apexDenominator)"
  | .sin2Theta12 => "![Real.pi / 10, (1 + Real.pi / 21) / 2, 3 / E8Substrate.geometricIndex] 0"
  | .sin2Theta23 => "![Real.pi / 10, (1 + Real.pi / 21) / 2, 3 / E8Substrate.geometricIndex] 1"
  | .sin2Theta13 => "![Real.pi / 10, (1 + Real.pi / 21) / 2, 3 / E8Substrate.geometricIndex] 2"
  | .pmnsJ => "(ParticleTransfer.PMNS.matrix 0 0 * ParticleTransfer.PMNS.matrix 1 1 * (starRingEnd ℂ) (ParticleTransfer.PMNS.matrix 0 1) * (starRingEnd ℂ) (ParticleTransfer.PMNS.matrix 1 0)).im"
  | .delta => "↑E8Substrate.E8Values.Delta"
  | .nu => "↑E8Substrate.E8Values.nu"
  | .sigma => "↑E8Substrate.E8Values.sigma"
  | .chi => "↑E8Substrate.E8Values.chi"
  | .dimD => "↑E8Substrate.E8Values.D"
  | .cap => "Real.pi * ↑E8Substrate.E8Values.Delta"
  | .mapT => "↑E8Substrate.E8Values.chi"
  | .protocol => "-(1 / (↑E8Substrate.E8Values.RM - ↑E8Substrate.E8Values.sigma))"
  | .governor => "-(↑E8Substrate.E8Values.chi / ↑E8Substrate.E8Values.Delta)"
  | .toll => "↑E8Substrate.E8Values.chi * (↑E8Substrate.E8Values.RM - ↑E8Substrate.E8Values.sigma) / (↑E8Substrate.E8Values.N ^ 3 * ↑E8Substrate.E8Values.sigma * ↑E8Substrate.E8Values.RM)"
  | .margin => "1 / (↑E8Substrate.E8Values.embeddingLoad * (↑E8Substrate.E8Values.sigma + 1) * ↑E8Substrate.E8Values.Delta ^ 2)"
  | .lIntrinsic => "↑E8Substrate.E8Values.intrinsicLoad"
  | .lEmbed => "↑E8Substrate.E8Values.embeddingLoad"
  | .lSubstrate => "↑E8Substrate.E8Values.substrateLoad"
  | .nSites => "↑E8Substrate.E8Values.N"
  | .rm => "↑E8Substrate.E8Values.RM"
  | .pm3J => "ParticleAction.Transfer.FlavorConstants.φ ^ 2 * (2 * (172 - 5) / (32 ^ 3 * 5 * 172)) * (171 / 172)"
  | .cabibbo => "Real.pi / 14"
  | .msOverMd => "ParticleConstants.RowTemplate.strangeRow / ParticleConstants.RowTemplate.downRow"
  | .msOverMud => "ParticleConstants.RowTemplate.strangeRow / ((ParticleConstants.RowTemplate.upRow + ParticleConstants.RowTemplate.downRow) / 2)"
  | .muOverMd => "ParticleConstants.RowTemplate.upRow / ParticleConstants.RowTemplate.downRow"
  | .nc => "↑(E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi)"
  | .weinbergGut => "↑(E8Substrate.E8Values.sigma - E8Substrate.E8Values.chi) / (2 * ↑E8Substrate.E8Values.D)"
  | .alphaG => "E8Constants.residual Values.alpha * Values.alpha ^ (↑E8Substrate.E8Values.Delta / ↑E8Substrate.E8Values.chi)"
  | .boundaryStorage => "↑E8Substrate.E8Values.chi / (↑E8Substrate.E8Values.sigma - ↑E8Substrate.E8Values.chi)"
  | .beta0 => "↑E8Substrate.E8Values.D + ↑E8Substrate.E8Values.sigma + ↑E8Substrate.E8Values.chi - ↑E8Substrate.E8Values.chi / (↑E8Substrate.E8Values.sigma - ↑E8Substrate.E8Values.chi) * ↑3"
  | .pmnsE11 => "Complex.normSq (ParticleTransfer.PMNS.matrix 0 0)"
  | .pmnsE12 => "Complex.normSq (ParticleTransfer.PMNS.matrix 0 1)"
  | .pmnsE13 => "Complex.normSq (ParticleTransfer.PMNS.matrix 0 2)"
  | .pmnsE21 => "Complex.normSq (ParticleTransfer.PMNS.matrix 1 0)"
  | .pmnsE22 => "Complex.normSq (ParticleTransfer.PMNS.matrix 1 1)"
  | .pmnsE23 => "Complex.normSq (ParticleTransfer.PMNS.matrix 1 2)"
  | .pmnsE31 => "Complex.normSq (ParticleTransfer.PMNS.matrix 2 0)"
  | .pmnsE32 => "Complex.normSq (ParticleTransfer.PMNS.matrix 2 1)"
  | .pmnsE33 => "Complex.normSq (ParticleTransfer.PMNS.matrix 2 2)"
  | .tauRatio => "ParticleConstants.RowTemplate.leptonRowValue ParticleConstants.RowTemplate.LeptonRow.tau"
  | .topRatio => "ParticleConstants.LinkBudget.linkBudget * 13 / √172"
  | .bOverS => "ParticleConstants.RowTemplate.bottomRow / ParticleConstants.RowTemplate.strangeRow"
  | .cOverS => "ParticleConstants.RowTemplate.charmRow / ParticleConstants.RowTemplate.strangeRow"
  | .bOverC => "ParticleConstants.RowTemplate.bottomRow / ParticleConstants.RowTemplate.charmRow"
  | .tauMuOverE => "(ParticleTransitions.MassiveWidth.phase ParticleTransitions.TauLeptonic.rMu * (1 + 2 * ParticleTransitions.TauLeptonic.tauEps * 0.30636 - 34e-7) + E8Action.LoopSeries.truncate (ParticleTransitions.TauLeptonic.tauCoeff 0.283) ParticleTransitions.TauLeptonic.tauAPi 6) / (ParticleTransitions.MassiveWidth.phase ParticleTransitions.TauLeptonic.rE * (1 + 2 * ParticleTransitions.TauLeptonic.tauEps * 0.3) + E8Action.LoopSeries.truncate (ParticleTransitions.TauLeptonic.tauCoeff 268e-7) ParticleTransitions.TauLeptonic.tauAPi 6)"
  | .tauUniversality => "(ParticleConstants.RowTemplate.tau / ParticleConstants.RowTemplate.muon) ^ 5 * (ParticleTransitions.MassiveWidth.phase ParticleTransitions.TauLeptonic.rE * ParticleTransitions.TauLeptonic.tauWFactor + E8Action.LoopSeries.truncate (ParticleTransitions.TauLeptonic.tauCoeff 268e-7) ParticleTransitions.TauLeptonic.tauAPi 6) / (ParticleTransitions.MuonDecay.phaseFactor * (ParticleTransitions.MuonDecay.radiativeFactor * ParticleTransitions.MuonDecay.wFactor))"
  | .protonRadius => "4 * ParticleAction.SharedUnits.hbarc / (HadronConstants.CompositeMasses.proton * ParticleAction.SharedUnits.me)"
  | .pion0MeV => "HadronConstants.CompositeMasses.pion0 * ParticleAction.SharedUnits.me"
  | .kaon0MeV => "HadronConstants.CompositeMasses.kaon0 * ParticleAction.SharedUnits.me"
  | .kaonPlusMeV => "HadronConstants.CompositeMasses.kaonPlus * ParticleAction.SharedUnits.me"
  | .baryonPmJ => "ParticleTransfer.Values.jarlskog / ↑E8Substrate.E8Values.nu / (Real.pi * ↑E8Substrate.E8Values.Delta * (↑E8Substrate.E8Values.intrinsicLoad + ↑E8Substrate.E8Values.chi / ↑E8Substrate.E8Values.D))"
  | .baryonPm3J => "ParticleTransfer.Values.jarlskogGeo / ↑E8Substrate.E8Values.nu / (Real.pi * ↑E8Substrate.E8Values.Delta * (↑E8Substrate.E8Values.intrinsicLoad + ↑E8Substrate.E8Values.chi / ↑E8Substrate.E8Values.D))"
  | .pionPlusMeV => "HadronConstants.CompositeMasses.pionPlus * ParticleAction.SharedUnits.me"
  | .lambda0MeV => "HadronConstants.CompositeTemplate.template HadronSubstrate.Composite.lambda0 * ParticleAction.SharedUnits.me"
  | .gANucleon => "4 * HadronTransitions.PionCloud.x0 * HadronTransitions.PionCloud.sigmaZ * (1 + 8 / (3 * HadronTransitions.PionCloud.fpiMeV ^ 2) / HadronTransitions.PionCloud.x0 * HadronTransitions.PionCloud.bracket)"
  | .lambdaMomentCore => "-(1 / 3) * (HadronConstants.CompositeMasses.proton / HadronConstants.MagneticShare.strangeShare)"
  | .omegaMomentCore => "-(HadronConstants.CompositeMasses.proton / HadronConstants.MagneticShare.strangeShare)"
  | .fPiMeV => "HadronTransitions.PionWidth.pionDecayConstantE8 * ParticleAction.SharedUnits.me"
  | .fKMeV => "HadronTransitions.KaonWidth.kaonDecayConstantE8 * ParticleAction.SharedUnits.me"
  | .wRatio => "√(1 - clockRatio)"
  | .gaugeHyper => "∑ r ∈ GaugeLedgers.reqY, GaugeLedgers.weight r"
  | .gaugeColour => "12 * overhead"
  | .zEq => "1075 * Real.pi"
  | .darkRaw => "248 / 48"
  | .cLight => "149896229 / 5000000"
  | .vonKlitzing => "2 * Real.pi * E8Substrate.speedOfLight * E8Substrate.geometricIndex"
  | .planckChargeAtt => "√E8Substrate.geometricIndex"
  | .planckChargeRatio => "1 / √E8Substrate.geometricIndex"
  | .planckMass => "E8Substrate.SIUnits.electronMassGeV / √(Depth.gravity E8Substrate.causalCoupling)"
  | .ckmS13 => "1 / (2 * E8Substrate.geometricIndex + Real.pi)"
  | .ckmS23 => "ParticleTransfer.CKM.vcb / ParticleTransfer.CKM.c13"
  | .ckmVcb => "(Real.pi + 2) / (E8Substrate.geometricIndex - 4 * Real.pi)"
  | .wMassUnc => "√(GaugeSpectrum.wMassSquared Values.alpha Values.electronGeV)"
  | .zMassUnc => "√(GaugeSpectrum.zMassSquared Values.alpha Values.electronGeV)"
  | .gWeak => "√Values.weakSquared"
  | .gPrime => "√Values.hyperchargeSquared"
  | .electronClosure => "ElectroweakE8.electronYukawa E8Substrate.causalCoupling * ElectroweakE8.vevRatio E8Substrate.causalCoupling / √2"
  | .vud => "ParticleTransfer.CKM.c12 * ParticleTransfer.CKM.c13"
  | .vudDressed => "√ParticleTransfer.CKMDressing.q2 * (ParticleTransfer.CKM.c12 * ParticleTransfer.CKM.c13)"
  | .bRes => "↑E8Substrate.E8Values.nu - ↑E8Substrate.E8Values.chi / (↑E8Substrate.E8Values.sigma - ↑E8Substrate.E8Values.chi) - Values.alpha"
  | .neutronSpectralFraction => "(1 * 1 * ∑ p ∈ ParticleTransitions.betaOpenModes HadronTransitions.neutronCube HadronTransitions.neutronCutoff, ParticleTransitions.betaSpectralWeight HadronTransitions.neutronCube (↑p.1 + 1) (↑p.2.1 + 1) (↑p.2.2 + 1)) / ∑ p, ParticleTransitions.betaSpectralWeight HadronTransitions.neutronCube (↑p.1 + 1) (↑p.2.1 + 1) (↑p.2.2 + 1)"
  | .muonLifetimeSeconds => "ParticleTransitions.MuonDecay.treeLifetimeSeconds / ((1 + ParticleTransitions.MuonDecay.deltaQ / ParticleTransitions.MuonDecay.phaseFactor) * ParticleTransitions.MuonDecay.wFactor)"
  | .neutronLifetimePredicted => "2 * (ParticleAction.PhysicalUnits.electronTime * Real.pi ^ 3) / (Values.fermi 1 ^ 2 * (HadronTransitions.NeutronContinuum.neutronNorm * HadronTransitions.NeutronContinuum.axialFactor * HadronTransitions.NeutronContinuum.neutronRadiativeIntegral))"
  | .pionLifetimePredicted => "HadronTransitions.ChargedCurrentRate.pionBaseSeconds / (ParticleTransfer.Values.q2 * ParticleTransfer.Values.vud ^ 2 * (1 + HadronTransitions.ChargedCurrentRate.deltaPi))"
  | .kaonMuLifetimeSeconds => "HadronTransitions.KaonWidth.kaonLifetimeE8 * ParticleAction.PhysicalUnits.electronTime / (ParticleTransfer.Values.q2 * (1 + HadronTransitions.ChargedCurrentRate.deltaK))"
  | .kaonPionRatio => "HadronTransitions.KaonPionRatio.kaonPionWidthRatio * ((1 + HadronTransitions.ChargedCurrentRate.deltaK) / (1 + HadronTransitions.ChargedCurrentRate.deltaPi))"
  | .pionFiniteWidth => "HadronTransitions.PionWidth.pionWidthE8 * HadronTransitions.pionSpectralFraction"
  | .pionFiniteLifetime => "HadronTransitions.PionWidth.pionLifetimeE8 / HadronTransitions.pionSpectralFraction"
  | .kaonFiniteWidth => "HadronTransitions.KaonWidth.kaonWidthE8 * HadronTransitions.kaonSpectralFraction"
  | .kaonFiniteLifetime => "HadronTransitions.KaonWidth.kaonLifetimeE8 / HadronTransitions.kaonSpectralFraction"
  | .neutralPionFiniteWidth => "HadronTransitions.NeutralPionWidth.neutralPionWidthE8 * HadronTransitions.neutralPionSpectralFraction"
  | .neutralPionFiniteLifetime => "HadronTransitions.NeutralPionWidth.neutralPionLifetimeE8 / HadronTransitions.neutralPionSpectralFraction"
  | .pionFiniteLifetimeSeconds => "HadronTransitions.pionFiniteLifetime * ParticleAction.PhysicalUnits.electronTime"
  | .kaonFiniteLifetimeSeconds => "HadronTransitions.kaonFiniteLifetime * ParticleAction.PhysicalUnits.electronTime"
  | .neutralPionFiniteLifetimeSeconds => "HadronTransitions.neutralPionFiniteLifetime * ParticleAction.PhysicalUnits.electronTime"
  | .tauBeUndressed => "1 / (1 + ParticleTransitions.TauLeptonic.muOverECorrected + HadronTransitions.TauHadronic.RtauUndressed)"
  | .tauBeDressed => "1 / (1 + ParticleTransitions.TauLeptonic.muOverECorrected + HadronTransitions.TauHadronic.RtauDressed)"
  | .rTauUndressed => "3 * HadronTransitions.TauHadronic.hMtau * (ParticleTransfer.Values.vud ^ 2 + ParticleTransfer.Values.vus ^ 2) + 3 * HadronTransitions.TauHadronic.hMtau * ParticleTransfer.Values.vus ^ 2 * HadronTransitions.TauHadronic.deltaMs HadronTransitions.TauHadronic.msOverMtauSq HadronTransitions.TauHadronic.aMtau 0 + HadronTransitions.TauHadronic.deltaNPMid"
  | .rTauDressed => "3 * HadronTransitions.TauHadronic.hMtau * (ParticleTransfer.Values.vudDressed ^ 2 + HadronTransitions.TauHadronic.vusDressed ^ 2) + 3 * HadronTransitions.TauHadronic.hMtau * HadronTransitions.TauHadronic.vusDressed ^ 2 * HadronTransitions.TauHadronic.deltaMs HadronTransitions.TauHadronic.msOverMtauSq HadronTransitions.TauHadronic.aMtau 0 + HadronTransitions.TauHadronic.deltaNPMid"
  | .tauLifetimeUndressed => "HadronTransitions.TauHadronic.BeUndressed * ParticleTransitions.MuonDecay.muonLifetimeSeconds / ParticleTransitions.TauLeptonic.universality"
  | .tauLifetimeDressed => "HadronTransitions.TauHadronic.BeDressed * ParticleTransitions.MuonDecay.muonLifetimeSeconds / ParticleTransitions.TauLeptonic.universality"
  | .rydbergEV => "Values.alpha ^ 2 * PMAtoms.electronMassEV / 2"
  | .bohrRadius => "PMAtoms.hbarCEVAngstrom / (Values.alpha * PMAtoms.electronMassEV)"
  | .shell4 => "↑(PMAtoms.shellCapacity 4)"
  | .generations => "↑(Fintype.card E8Substrate.Generation)"

end E8PConstants
