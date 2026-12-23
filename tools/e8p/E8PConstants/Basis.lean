import E8PConstants.Catalog

namespace E8PConstants

/-- Short readings for the checked Lean bodies. Matrix labels use one-based indices. -/
def Key.shortFormula : Key → String
  | .inverseAlpha => "Z = Capacity + Map + Protocol + Governor + Toll + Margin"
  | .alpha => "α = 1/Z"
  | .overhead => "η = (DΔ−1)/(DΔ)"
  | .footprint => "F = DΔ + νη + σ"
  | .weakFraction => "sin²θW = Δ/F"
  | .scalar => "λ = (σ−χ−1/Δ)/(ν+σ+χ)"
  | .scalarToll => "2λ"
  | .electronYukawa => "yₑ = √2/(v/mₑ)"
  | .strong => "αₛ = αF/(12η)"
  | .vevRatio => "v/mₑ = (χΔ²−ν−DΔ)(1+α/d_eff)(1−y₀/Nc)/α"
  | .electronMassInput => "mₑ in GeV"
  | .vev => "v = (v/mₑ)mₑ"
  | .higgsMass => "mH = √(2λ)v"
  | .fermi => "GF = 1/(√2 v²)"
  | .jarlskog => "J = c₁₂s₁₂c₂₃s₂₃c₁₃²s₁₃ sin δ"
  | .load => "L = 1 + 1/32 + 2/43 + 1/172"
  | .hubbleLate => "Hlate = H₀ L"
  | .clusteringLate => "S₈,late = S₈/L"
  | .protonRatio => "mₚ/mₑ = Δ²−πD−1/D+5T−Margin/2−α(D+1/D)"
  | .neutronRatio => "mₙ/mₑ = Δ²−πD−1/D+σ/2+3T−Margin"
  | .muonRatio => "mμ/mₑ = σΔ−χ−2π + 7α/(1−α) + rowMargin(1+σΔ)"
  | .hubbleSigma => "σ(Hlate) = σ(H₀)L"
  | .s8Sigma => "σ(S₈,late) = σ(S₈)/L"
  | .omegaRatio => "Ωdark/Ωb = (248/48)/(1−2/43+α)"
  | .wolfLambda => "λ = |Vus|"
  | .wolfA => "A = |Vcb|/λ²"
  | .wolfRho => "ρ̄ = Re(−Vud Vub*/(Vcd Vcb*))"
  | .wolfEta => "η̄ = Im(−Vud Vub*/(Vcd Vcb*))"
  | .sin2Theta12 => "sin²θ₁₂ = π/10"
  | .sin2Theta23 => "sin²θ₂₃ = (1+π/21)/2"
  | .sin2Theta13 => "sin²θ₁₃ = 3/Z"
  | .pmnsJ => "Jℓ = Im(Ue1 Uμ2 Ue2* Uμ1*)"
  | .delta => "Δ = 43"
  | .nu => "ν = 16"
  | .sigma => "σ = 5"
  | .chi => "χ = 2"
  | .dimD => "D = 4"
  | .cap => "Capacity = πΔ"
  | .mapT => "Map = χ"
  | .protocol => "Protocol = −1/(DΔ−σ)"
  | .governor => "Governor = −χ/Δ"
  | .toll => "T = χ(DΔ−σ)/(N³σDΔ)"
  | .margin => "Margin = 1/(Lembed(σ+1)Δ²)"
  | .lIntrinsic => "Lintrinsic = ν+σ+χ"
  | .lEmbed => "Lembed = 2D+χ+ν+σ"
  | .lSubstrate => "Lsubstrate = DΔ+ν"
  | .nSites => "N = 2ν"
  | .rm => "RM = DΔ"
  | .pm3J => "Jgeo = φ² T (171/172)"
  | .cabibbo => "s₁₂ = π/14"
  | .msOverMd => "s row / d row"
  | .msOverMud => "2 × s row / (u row + d row)"
  | .muOverMd => "u row / d row"
  | .nc => "Nc = σ−χ"
  | .weinbergGut => "sin²θGUT = Nc/(2D)"
  | .alphaG => "αG = residual(α) α^(Δ/χ)"
  | .boundaryStorage => "χ/Nc"
  | .beta0 => "β₀ = D+σ+χ−3χ/Nc"
  | .tauRatio => "mτ/mₑ = χΔ²−σΔ−χ−D + (7+Δ)α/(1−α) + rowMargin(1+σΔ+χΔ²)"
  | .topRatio => "mt/mₑ = link budget × 13/√172"
  | .bOverS => "b row / s row"
  | .cOverS => "c row / s row"
  | .bOverC => "b row / c row"
  | .tauMuOverE => "Γ(τ→μνν)/Γ(τ→eνν) with W and loop corrections"
  | .tauUniversality => "Γ(τ→eνν)/Γ(μ→eνν)"
  | .protonRadius => "rₚ = 4ℏc/(mₚc²)"
  | .pion0MeV => "mπ⁰ = (2Z−χσ+1/14)mₑ"
  | .kaon0MeV => "mK⁰ = (7Z−σ+Dσ−2π/14)mₑ"
  | .kaonPlusMeV => "mK⁺ = (7Z−σ+Dπ−1/√2−3α/2)mₑ"
  | .baryonPmJ => "J/[νπΔ(Lintrinsic+χ/D)]"
  | .baryonPm3J => "Jgeo/[νπΔ(Lintrinsic+χ/D)]"
  | .tauBeUndressed => "Bₑ = 1/(1+Γμ/Γₑ+Rτ)"
  | .tauBeDressed => "Bₑ = 1/(1+Γμ/Γₑ+Rτ,dressed)"
  | .rTauUndressed => "Rτ = 3h[|Vud|² + |Vus|²(1+δms)] + δNP"
  | .rTauDressed => "Rτ,dressed = q²(Rτ−δNP)+δNP"
  | .tauLifetimeUndressed => "ττ = Bₑ τμ / universality"
  | .tauLifetimeDressed => "ττ = Bₑ,dressed τμ / universality"
  | .pionPlusMeV => "mπ⁺ = mπ⁰ + (9−(σ−χ)α/χ)mₑ"
  | .lambda0MeV => "mΛ = (hold + covering)mₑ"
  | .gANucleon => "gA = 4x₀⟨Σz⟩(1 + cloud correction)"
  | .lambdaMomentCore => "μΛ/μN = −mₚ/(3 × strange share)"
  | .omegaMomentCore => "μΩ/μN = −mₚ/strange share"
  | .fPiMeV => "fπ = v/(Δ²+Δ−χ)"
  | .fKMeV => "fK = v/(Δ²−ν²) = v/1593"
  | .wRatio => "mW/mZ = √(1−Δ/F)"
  | .gaugeHyper => "sum of hypercharge requirement weights"
  | .gaugeColour => "12η"
  | .zEq => "zeq = 1075π"
  | .darkRaw => "248/48"
  | .cLight => "c in 10⁷ m/s"
  | .vonKlitzing => "2π c_scaled Z"
  | .planckChargeAtt => "√Z"
  | .planckChargeRatio => "1/√Z"
  | .planckMass => "mPl = mₑ/√αG"
  | .ckmS13 => "s₁₃ = 1/(2Z+π)"
  | .ckmS23 => "s₂₃ = |Vcb|/c₁₃"
  | .ckmVcb => "|Vcb| = (π+2)/(Z−4π)"
  | .wMassUnc => "mW = √(tree W mass²)"
  | .zMassUnc => "mZ = √(tree Z mass²)"
  | .gWeak => "g = √(weak coupling²)"
  | .gPrime => "g′ = √(hypercharge coupling²)"
  | .electronClosure => "yₑ(v/mₑ)/√2"
  | .vud => "|Vud| = c₁₂c₁₃"
  | .vudDressed => "q|Vud| = √(515/516)c₁₂c₁₃"
  | .bRes => "ν−χ/Nc−α"
  | .neutronSpectralFraction => "open β-mode weight / total weight"
  | .muonLifetimeSeconds => "τμ = τtree/[(1+Δq/f)W]"
  | .neutronLifetimePredicted => "τₙ = 2π³ tₑ/[GF(1)² × neutron normalization × axial factor × Iβ]"
  | .pionLifetimePredicted => "τπμ = τbase/[q²|Vud|²(1+δπ)]"
  | .kaonMuLifetimeSeconds => "τKμ = τK,tree/[q²(1+δK)]"
  | .kaonPionRatio => "ΓKμ/Γπμ = tree ratio × (1+δK)/(1+δπ)"
  | .rydbergEV => "Ry = α²mₑc²/2"
  | .bohrRadius => "a₀ = ℏc/(αmₑc²)"
  | .shell4 => "2 × 4²"
  | .generations => "number of nonzero glue cosets"
  | .pmnsE11 => "|Ue1|²"
  | .pmnsE12 => "|Ue2|²"
  | .pmnsE13 => "|Ue3|²"
  | .pmnsE21 => "|Uμ1|²"
  | .pmnsE22 => "|Uμ2|²"
  | .pmnsE23 => "|Uμ3|²"
  | .pmnsE31 => "|Uτ1|²"
  | .pmnsE32 => "|Uτ2|²"
  | .pmnsE33 => "|Uτ3|²"
  | .pionFiniteWidth => "Γ(π⁺→μν) = Γtree × open fraction"
  | .pionFiniteLifetime => "τ(π⁺→μν) = 1/Γfinite"
  | .pionFiniteLifetimeSeconds => "τ(π⁺→μν) = tₑ/Γfinite"
  | .kaonFiniteWidth => "Γ(K⁺→μν) = Γtree × open fraction"
  | .kaonFiniteLifetime => "τ(K⁺→μν) = 1/Γfinite"
  | .kaonFiniteLifetimeSeconds => "τ(K⁺→μν) = tₑ/Γfinite"
  | .neutralPionFiniteWidth => "Γ(π⁰→γγ) = Γtree × open fraction"
  | .neutralPionFiniteLifetime => "τ(π⁰→γγ) = 1/Γfinite"
  | .neutralPionFiniteLifetimeSeconds => "τ(π⁰→γγ) = tₑ/Γfinite"

/-- Immediate interpretation or external dependency. Upstream conditions still apply. -/
def Key.basis : Key → String
  | .delta => "derived given SCOPE.md#cited-readings · Clock reconstruction from the order"
  | .nu | .sigma | .chi | .dimD | .lIntrinsic | .lEmbed | .lSubstrate | .nSites | .rm | .nc | .boundaryStorage | .beta0 | .generations | .shell4 =>
    "derived"
  | .cap | .mapT | .governor =>
    "derived given SCOPE.md#e8 · Vacuum readings"
  | .protocol | .margin | .toll => "derived given SCOPE.md#e8 · Joint event exposure (uniform eligible claims)"
  | .inverseAlpha | .alpha | .planckChargeAtt | .planckChargeRatio =>
    "derived given SCOPE.md#e8 · Joint event exposure and Vacuum readings (electric comparison needs receiver calibration)"
  | .scalar | .scalarToll => "derived given SCOPE.md#e8 · Scalar repair account"
  | .higgsMass => "derived given SCOPE.md#e8 · Scalar repair account and VEV"
  | .footprint | .weakFraction | .strong | .gaugeHyper | .gaugeColour | .wRatio | .gWeak | .gPrime =>
    "derived given SCOPE.md#e8 · Gauge storage and scale, representation inventory"
  | .overhead | .weinbergGut =>
    "derived given SCOPE.md#e8 · Representation content and inventory"
  | .vevRatio | .electronYukawa | .vev | .fermi | .wMassUnc | .zMassUnc | .electronClosure =>
    "derived given SCOPE.md#e8 · Reference sampling and VEV, frame accounting"
  | .electronMassInput | .cLight =>
    "unit only · supplied input (SCOPE.md#outside-comparisons)"
  | .vonKlitzing =>
    "derived given SCOPE.md#e8 · Electric response calibration and SI readout"
  | .alphaG | .planckMass | .bRes =>
    "derived given SCOPE.md#e8 · Gravity handoff interpretation and frame accounting"
  | .zEq => "derived given SCOPE.md#cosmology · proposed equality redshift (Background)"
  | .load | .omegaRatio | .darkRaw =>
    "derived given SCOPE.md#cosmology · The cosmological load/response/continuity premises"
  | .hubbleLate | .clusteringLate | .hubbleSigma | .s8Sigma =>
    "supplied input scaled by model load (SCOPE.md#cosmology)"
  | .pm3J => "derived given ParticleTransfer.CKM.pm3J · proposed geometric alternative to CKM J"
  | .baryonPm3J =>
    "derived given SCOPE.md#cosmology · geometric J proposal"
  | .baryonPmJ =>
    "derived given SCOPE.md#cosmology · CKM J with the removal corner"
  | .cabibbo =>
    "derived given SCOPE.md#cited-readings · Coherent return interface"
  | .ckmVcb =>
    "derived given SCOPE.md#cited-readings · Signed promotion return"
  | .wolfRho | .wolfEta | .jarlskog =>
    "derived given SCOPE.md#particles · Quark transfer bookings, removal corner"
  | .wolfLambda | .wolfA | .ckmS13 | .ckmS23 | .vud | .vudDressed =>
    "derived given SCOPE.md#particles · Quark transfer bookings"
  | .sin2Theta12 => "derived given SCOPE.md#particles · Lepton 12 — whole-jump conductance (one half-turn across ten channels)"
  | .pmnsJ | .pmnsE11 | .pmnsE12 | .pmnsE21 | .pmnsE22 | .pmnsE31 | .pmnsE32 =>
    "derived given SCOPE.md#particles · Lepton 12 plus cited angles and column-one balance"
  | .sin2Theta13 | .pmnsE13 =>
    "derived given SCOPE.md#cited-readings · Lepton 13 (three outlets at 1/Z)"
  | .sin2Theta23 | .pmnsE23 | .pmnsE33 =>
    "derived given SCOPE.md#cited-readings · Lepton 23 (boundary strain over ν+σ channels)"
  | .bOverS | .bOverC | .cOverS => "derived given ParticleConstants.CoefficientPremises · carriedArea and returnCoordination"
  | .muonRatio | .tauRatio =>
    "derived given ParticleConstants.CoefficientPremises · perLeg and margin"
  | .msOverMd | .muOverMd | .msOverMud =>
    "derived given ParticleConstants.CoefficientPremises · holonomy and configuration"
  | .topRatio =>
    "derived given SCOPE.md#particles · Top read allocation"
  | .rydbergEV | .bohrRadius =>
    "derived given SCOPE.md#e8 · Electric response calibration"
  | .protonRatio | .neutronRatio | .lambdaMomentCore | .omegaMomentCore =>
    "derived given SCOPE.md#hadrons · Composite interface ownership and selected binding"
  | .protonRadius =>
    "derived given SCOPE.md#hadrons · The proton radius and selected binding"
  | .kaon0MeV | .kaonPlusMeV => "derived given SCOPE.md#hadrons · Composite interface ownership (proposed kaon content)"
  | .pion0MeV | .pionPlusMeV | .lambda0MeV =>
    "derived given SCOPE.md#hadrons · Composite interface ownership"
  | .fPiMeV =>
    "derived given EmissionSpace · cone plus surviving exits"
  | .fKMeV =>
    "derived given KaonWidth · assigned kaon count"
  | .gANucleon | .neutronLifetimePredicted =>
    "uses supplied calculations · PionCloud first order, assumed Δ gap 9/2 lines"
  | .tauMuOverE | .tauUniversality | .muonLifetimeSeconds =>
    "uses supplied calculations · QED (DecayPremises)"
  | .tauBeUndressed | .tauBeDressed | .rTauUndressed | .rTauDressed | .tauLifetimeUndressed | .tauLifetimeDressed =>
    "uses supplied calculations · TauHadronic and StrongDressing"
  | .pionLifetimePredicted | .kaonMuLifetimeSeconds | .kaonPionRatio =>
    "uses supplied calculations · ChargedCurrentRate, SCOPE.md#outside-comparisons"
  | .neutralPionFiniteWidth | .neutralPionFiniteLifetime | .neutralPionFiniteLifetimeSeconds =>
    "uses supplied calculations · NeutralPionWidth triangle normalization and finite channel"
  | .neutronSpectralFraction | .pionFiniteWidth | .pionFiniteLifetime | .pionFiniteLifetimeSeconds | .kaonFiniteWidth | .kaonFiniteLifetime | .kaonFiniteLifetimeSeconds =>
    "derived given finite channel choice · MesonFiniteChannels / NeutronPrediction"

/-- Numerical sources entering central values, independent of the experimental columns. -/
def Key.inputDetails (k : Key) : List String := Id.run do
  let mut xs := []
  if ["GeV","MeV","GeV^-2","s","fm","Å","eV"].contains k.unit || k == .gANucleon then
    xs := xs ++ ["mₑ=0.51099895069 MeV (CODATA 2022, SIUnits)"]
  if ["fm","Å","s"].contains k.unit then
    xs := xs ++ ["ℏc=197.3269804593024659 MeV fm (SIUnits)"]
  if k.unit == "s" || k == .cLight || k == .vonKlitzing then
    xs := xs ++ ["c=299792458 m/s (SI)"]
  let tauRatio := [.tauMuOverE,.tauBeUndressed,.tauBeDressed,.tauLifetimeUndressed,.tauLifetimeDressed].contains k
  let mu := [.muonLifetimeSeconds,.tauUniversality,.tauLifetimeUndressed,.tauLifetimeDressed].contains k
  if tauRatio || mu then
    xs := xs ++ ["Nir (12) · QED H₂=6.743 (van Ritbergen–Stuart), H₃=−18.3 (2607.02657), H₄–₆=0 (truncation)"]
  if mu then
    xs := xs ++ ["MuonDecay (2607.02657) e₂=−0.079159704, τ₂=−0.00058, μ₃=27e−9"]
  if [.rTauUndressed,.rTauDressed,.tauBeUndressed,.tauBeDressed,.tauLifetimeUndressed,.tauLifetimeDressed].contains k then
    xs := xs ++ ["FOPT₂–₅=(5.20232,26.3659,127.079,0) (PRL 101 012002 + truncation), strange=(5.33,46,0) (hep-ph/0412350 + truncation)",
      "TauHadronic midpoint αₛ(mτ)=0.313, (ms/mτ)²=0.003042, SEW=1.0197, δNP=−0.005"]
  if [.protonRatio,.protonRadius,.lambdaMomentCore,.omegaMomentCore,.neutronRatio,.neutronLifetimePredicted].contains k then
    let pairs := match k with
      | .neutronRatio => "n (3,1)"
      | .protonRadius | .protonRatio => "p (5,2)"
      | _ => "p (5,2), n (3,1)"
    xs := xs ++ [pairs ++ bindingSource]
  if k == .gANucleon || k == .neutronLifetimePredicted then
    xs := xs ++ ["Σz=0.826 (confined_carrier.py), JNN,ND,DD=(613.2,331.2,184.7) MeV² (carrier_pion_cloud.py)"]
  if k == .neutronLifetimePredicted then
    xs := xs ++ ["ΔRV=0.02467 (1807.10197), Iβ=1.717128983844162 (neutron_rc_certificate.py)"]
  if [.fKMeV,.kaonMuLifetimeSeconds,.kaonPionRatio,.kaonFiniteWidth,.kaonFiniteLifetime,.kaonFiniteLifetimeSeconds].contains k then
    xs := xs ++ ["kaon count=1593 (KaonWidth, assigned)"]
  if k == .pionLifetimePredicted || k == .kaonPionRatio then
    xs := xs ++ ["δπ=0.0176 (1509.02220)"]
  if k == .kaonMuLifetimeSeconds || k == .kaonPionRatio then
    xs := xs ++ ["δK=0.0107 (1509.02220)"]
  if [.neutralPionFiniteWidth,.neutralPionFiniteLifetime,.neutralPionFiniteLifetimeSeconds].contains k then
    xs := xs ++ ["triangle and phase space=1/(32π³) (NeutralPionWidth)"]
  return xs ++ match k with
    | .zEq => ["multiplier=1075 (Background.z_eq_bounds, proposed)"]
    | .hubbleLate => ["H₀=67.4 km/s/Mpc (e8p, CMB anchor)"]
    | .clusteringLate => ["S₈=0.832 (e8p, CMB anchor)"]
    | .hubbleSigma => ["σH=0.5 km/s/Mpc (e8p, CMB anchor)"]
    | .s8Sigma => ["σS=0.013 (e8p, CMB anchor)"]
    | .neutronSpectralFraction => ["cube side=3, cutoff=253/100 (NeutronPrediction)"]
    | .pionFiniteWidth | .pionFiniteLifetime | .pionFiniteLifetimeSeconds
    | .kaonFiniteWidth | .kaonFiniteLifetime | .kaonFiniteLifetimeSeconds
    | .neutralPionFiniteWidth | .neutralPionFiniteLifetime | .neutralPionFiniteLifetimeSeconds =>
      ["cube side=3 (MesonFiniteChannels)"]
    | _ => []
where
  bindingSource := " Toll legs and Margin divisor (CompositeTemplate.proposed, selected against data)"

end E8PConstants
