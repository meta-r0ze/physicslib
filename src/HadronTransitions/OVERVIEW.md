# HadronTransitions — overview of checked results

Hadron decays on the masses of [`HadronConstants`](../HadronConstants/OVERVIEW.md): the neutron, pion and kaon
widths and lifetimes, their channels, emission and matrix elements. Open work is in
[`TODO.md`](TODO.md). Downstream code (`PMAtoms`, `e8p`) imports `HadronTransitions.Values`: decay
constants, lifetimes and their bounds, the K/π ratio and the neutron margin.

The decay shape for a persisting composite is `PersistenceMechanics.Execution.CompositeTransition`
(a composite `before` whose whole is viable until the handoff); the lepton instance is Decay
`MuonTransition`. The failing pillar is Margin: every composite except the proton has a lighter
cohort with the same labels, and the lifetime class is the Protocol slot of the first open
channel (`ChannelClass`). The hadron
decays here are rate calculations; their transition instances are open (TODO).

## Modules

Several modules are labelled candidate or comparison in their headers; the neutron has one scored
route (`NeutronContinuum`, with `g_A` from `PionCloud`); `NeutronPrediction` holds the finite-cube
comparison.

### Emission

| Module | Checked result | Model inputs (E8 choices not yet derived) |
| --- | --- | --- |
| `Emission` | the composite emission overlap and width: `emissionOverlap` (composite configuration vs outgoing carrier — the SM comparison's `fπ`/`fK`), `emissionWidth = emissionWeight · \|overlap\|² · phaseSpace`, `emissionWidth_eq_partialWidth` (`= \|T\|²·phaseSpace` with `T = √emissionWeight·overlap`), positivity | the composite configuration (the overlap value) |
| `EmissionScale` | the emission configuration is the persistence-selected **uniform** law (`LawSelection.uniform_law`), so `fπ = v/\|Ω_π\|`; **no-go**: the emission mode count is **not** the occupancy (`occupancy_reading_excluded` — `fK/fπ > 1` while `χ/(σ+χ) = 2/7 < 1`); `pionModes = 1890 = causalCone + (Δ−χ)`, `kaonModes = 1593` | the emission mode space (separate from the occupancy) |
| `EmissionSpace` | the pion's emission space as a set: Margin's one-cycle cone plus the Governor's surviving phases, `pionEmission_card = 1890`; six candidate kaon rules (enumerated outside Lean) all miss FLAG `fK/fπ` | the kaon's rule (open) |
| `CubeScales` | the lepton cube (neutron final state, units `m_e`) and the carrier cube (confined carrier, units `ħc/a`) cannot share one spacing: `single_unit_rms_bound`, `two_units` (the carrier unit exceeds the lepton unit by more than `300`). In the carrier cube light goes over more than `10` links in a tick (`links_in_tick`) | the carrier rms radius `ρ = 1.354` (numerical) |

### Weak decays: charged current and normalization

| Module | Checked result | Model inputs (E8 choices not yet derived) |
| --- | --- | --- |
| `ChargedCurrentRate` | one charged-current normalization, each factor once: `Γ(P → μν(γ)) = G_F² \|qV\|² f_P² m_P m_μ²(1 − m_μ²/m_P²)²/(8π)·(1 + δ_P)` with ParticleTransfer's dressing `q² = 515/516` and the supplied full radiative correction (`δ_π = 0.0176`, `δ_K = 0.0107`); `pionMuLifetimeSeconds_bounds` `2.61592–2.61602×10⁻⁸ s`, `kaonMuLifetimeSeconds_bounds` `1.99692–1.99700×10⁻⁸ s`, `kaonPionRatioRadiative_bounds` `1.309978–1.309980`; the neutron is on the same normalization (`NeutronContinuum`) | `δ_P` (its short-distance part is `ShortDistanceRunning`'s `R`) |
| `ChannelMap` | the Map slot of a charged-current channel is `G ^ n` (`currentMap`): `n` records cross, each with the path conductance `G` (`HadronAction.EventPassages`); it is the square of Flavor's readout (`currentMap_readout`), `G²` for a quark and `G` for a lepton (`quark_map`, `lepton_map`); the Cabibbo current `s₁₂²` (`quark_12_map`), the solar current `sin²θ₁₂` (`lepton_12_map`); a same-generation current has Map `1` (`same_generation_map`), which is the muon channel's (`muon_map`) | — |
| `TauHadronic` | the tau inclusive width split as `Rτ = 3h\|Vud\|² + 3h\|Vus\|²(1+δms) + δNP`: `RtauUndressed` 3.599–3.671, `RtauDressed` 3.592–3.6642, `BeUndressed` 0.1771–0.1796, `BeDressed` 0.1771–0.1798, `tauLifetimeUndressedSeconds` 2.890–2.932×10⁻¹³ s, `tauLifetimeDressedSeconds` 2.890–2.936×10⁻¹³ s; both first-row CKM readings are named, neither canonical | `m_s(mτ) ∈ [0.087, 0.109] GeV` (tool output), `c₃ ∈ [0, 92]` (twice the last known dimension-two coefficient), `δNP ∈ [-0.010, 0]`; `h`, `μ*`, `c₅` and the `S_EW` remainder are the `StrongDressing` inputs |
| `ShortDistanceRunning` | the one-loop photon running of the weak contact from the E8 W scale to the E8 proton, `R = 1 + (3α/4π)(1+2Q̄) ln(m_Z²/m_p²)`: `runningFactor_bounds` `1.021178–1.021180`; the short-distance part of every channel's radiative correction (`δ_π`, `δ_K`, `Δ_R^V`) | matching and finite parts |
| `KaonPionRatio` | `Γ_K/Γ_π` with `\|V_us\|²` and `\|V_ud\|²` on the two widths, common factors cancelling: `1.318922…` (`kaonPionWidthRatio_bounds`), `fK/fπ = 1890/1593 = 70/59` | `fK` count |
| `PionWidth` | two-body `pionWidth(fπ)`, `pionLifetime(fπ)`; `pionDecayConstantE8 = v/(Δ²+Δ−χ)`, `pionWidthTo`, `pionWidthE8`, `pionElectronWidthE8`, `pionLifetimeE8` | `fπ` placeholder `v/(Δ²+Δ−χ)` until the carrier-emission overlap is computed |
| `KaonWidth` | `kaonWidthCKM`, `kaonDecayConstantE8=v/(Δ²−ν²)`, `vusE8=s₁₂c₁₃` (the `(u,s)` entry of `ParticleTransfer.CKM.ckm`: `vusE8_eq_ckm`), `kaonWidthE8`, `kaonLifetimeE8` | `fK` placeholder `v/(Δ²−ν²)` until the carrier-emission overlap is computed |
| `NeutralPionWidth` | `neutralPionWidthE8 = α²mπ⁰³/(32π³fπ²)`, `neutralPionLifetimeE8`; anomaly coefficient `A = N_c(Q_u²−Q_d²) = 1` from the three colour axes and the protocol charges (`anomalyCoefficient_eq_one`, `neutralPionWidthE8_anomaly`) | triangle-loop normalization `1/(32π³)` |
| `KaonSemileptonic` | leading-order `K_ℓ3` width `G_F²\|V_us\|² m_K⁵·½·(phase(z)/4)/(192π³)`, `z=(m_π⁰/m_K⁺)²` from the E8 mass ledgers, `f₊(0)=1`, `m_ℓ→0`; positivity (`kaonL3Width_pos`), with `l3Z_lt_charged_ratio` verifying the kinematic change | form factor `f₊(t)`, lepton masses, EW/isospin corrections |
| `MesonFiniteChannels` | minimal-cube finite channels for π⁺, K⁺, π⁰; `pion/kaon/neutralPion_openModes`, `*SpectralFraction_eq_one`, `*FiniteWidth`, `*FiniteLifetime`, `*FiniteLifetimeSeconds`, certified bounds | all modes open; finite equals continuum |

### Comparison-only inputs

The six τ rows (two current readings for each of Rτ, B_e and lifetime)
inherit supplied QCD coefficients and α_s(m_τ) through `StrongDressing`.
The two inclusive meson lifetimes and their ratio use supplied δ_π or δ_K.
See [SCOPE](../../SCOPE.md#outside-comparisons). The raw tree rows do not include these factors.

### Charged-current normalization audit

`PionWidth.pionWidth` is the bare two-body rate. `ChargedCurrentRate`
uses `ParticleTransfer.Values.vud = c₁₂ c₁₃`, then applies q² once.
`KaonWidth.kaonWidthCKM` already includes the bare us entry squared.
The common dressing cancels in K/π, as do G_F², the explicit muon mass
squared and the time conversion. The phase spaces still depend on the muon.
Each supplied inclusive correction includes the short-distance contribution.

`MuonDecay` uses the same E8 contact, muon row and electron time with
`m_μ⁵ (f(r) + Δq) W / (192π³)` multiplying G_F². It has no coloured leg.
The e8p LaTeX now includes the tree phase in this sum. This display change
leaves the evaluated rate unchanged.

`python3 tools/charged_current_normalization.py` checks the GeV conversion,
the two partial lifetimes and their ratio. The pion residual is +0.475%
at the evaluated inputs. Changing the mass and contact factors to the
frozen comparison values has a combined effect below 0.0002%. The inclusive
width constrains `(q |V_ud| f_π)² (1 + δ_π)`. The e8p pull uses experimental
errors alone. The supplied δ_π uncertainty separately corresponds to about
0.206% in lifetime. The residual cannot be uniquely attributed to f_π.

### Weak decays: the neutron

| Module | Checked result | Model inputs (E8 choices not yet derived) |
| --- | --- | --- |
| `NeutronContinuum` | the neutron on the continuum route (the emitted electron is not confined, so its modes are the lattice's continuum limit): `phase_integral` (closed-form `f`, proved as the integral), `coulomb_linear_integral`, `neutronContinuum_rate` (`Γ = G_F² q²\|V_ud\|²(1+Δ_R^V)(1+3g_A²)f/(2π³)`, `neutronNorm_bounds`, `Δ_R^V = 0.02467` supplied), `neutronRadiativeIntegral` (full Fermi factor and electron outer radiative correction, supplied integral with bounds certified by `tools/neutron_rc_certificate.py`), canonical complete lifetime `neutronLifetimeContinuumCompleteSeconds_bounds` (`852.7–853.1 s`); the no-Coulomb (`895.0–895.4 s`) and leading-Coulomb-only (`865.9–866.4 s`) lifetimes remain labelled intermediates | the supplied outer-radiative integral; the E8 neutron lifetime; see `src/ParticleTransitions/PolarMeasure.lean` |
| `PionCloud` | The nucleon's `g_A`: the `3³` carrier's `(5/3)⟨Σ_z⟩ = 1.377` times what its whole pion cloud leaves, `cloudKeeps` (static source, coupling through the on-site spin, `f_π = v/1890`, `m_π`); spin–flavor rationals `vNN`, `vND`, `vDD`, `nN`, `nD` (`norm_total = 57/16`, `degenerate_check`); `gA_bounds` `1.2979–1.2980` (measured `1.2754`) | `⟨Σ_z⟩` and `cloudKeeps` at `a = 0.701` fm (`tools/nucleon_cloud_exact.py`); `a` from the reading "`r_p` is the dressed proton's charge radius about its centre of mass"; Δ splitting derived (`SpinFlip.delta_minus_nucleon`), and not booked twice (`tools/nucleon_cloud_gap.py`) |
| `OnePlace` | a pair ends where both parts are together (`at_most`, `at_rest`); a label changes and the rest stays the same but for a second order (`second_order`) | the chance that the counts `1890` and `1593` stand for; the size of the second order |
| `PairToLight` | the pair as a turn of the hold ends as two waves of light, by a count of filled waves (`strength`, `two_waves`). It is the width of `NeutralPionWidth` (`width_is`) | that the pair is a turn of the hold |
| `NeutronPrediction` | the finite `3×3×3` neutron channel (comparison; PMAtoms' finite-cube instances use it): `neutronCube = 3`, `neutronCutoff`, `neutronCutoffExact`, `neutron_openModes`, `neutronMarginFactor = E8Margin.phaseMargin = 41/43` (used by PMAtoms); the earlier `41/43` corrected lifetime is removed | numerical fraction is external comparison |
| `BetaCalibration` | `weakAmplitudeSquared = G_F²`, `weakChannelCost = 1/(σ−χ) = 1/3`, `betaHazardE8 = weakAmplitudeSquared · weakChannelCost`, positivity; the three weak channels behind `/3` (`WeakChannel = Fin (σ−χ)`, `weakTransitionHazard_eq = G²/3`, the equal-weight carrier operator; formerly `WeakTransition`); `betaLifetimeFromFraction`, `betaNeutronLifetimeE8` | independent derivation/validation of the hazard |

### Transitions

| Module | Checked result | Model inputs (E8 choices not yet derived) |
| --- | --- | --- |
| `NeutronTransition` | neutron decay as a `PersistenceMechanics.Execution.CompositeTransition` (as the muon's, Decay `MuonTransition`): `before` the nucleon composite (`NucleonInterface.nucleon`), products the proton's record, the electron and the antineutrino; `built`, `built_holds`: the same with the neutron and the proton both built from one u and one d; `neutronTransition_holds`; the failing pillar is the whole's Margin; the channel is allowed (`Particle.neutron_beta`) and weak (`ChannelClass.neutron_beta_weak`) | the carry's weight (one channel) |
| `OpenChannel` | **The neutron and the proton with their ways out in the update.** The products have any momenta that sum to zero. The channel of the proton is closed, and there is a held state for each strength (`proton_held`). That of the neutron is open, and no state has one rate for the whole, below the top of the band (`neutron_not_held`). A part of it goes off as `p e ν̄` for good (`neutron_leaves`). Where the proton costs more than the neutron has to spare, the neutron is held (`kept_in_a_whole`) | the strength `f`, one number for all momenta and weak enough; the top of the band |
| `NeutronRate` | **The law of the decay and its rate, from the pulse.** What is left of the neutron goes to `exp(−2π F τ)` at the time `τ/f²`, as the coupling `f` goes to zero, with `F` the sum over the products at its bill (`decays_by`). For a free electron `F` is the phase integral of `NeutronContinuum` (`neutron_decays`). **With the pull of the proton the Fermi factor comes in by itself** (`pulled_is`, `pulled_decays`), and the neutron lives less than `881.68 s` (`pulled_seconds`). At the end nothing is left (`neutron_goes`). With the same strength it is the same rate (`same_rate`), so the `2π³` there is derived | the strength (`G_F`, `V_ud`, `Δ_R^V`, `g_A`); the pulled waves as products; a proton that is a point and stands; no light goes off; the limit of a weak coupling |
| `NeutronLight` | **The light of the electron among the products.** The law stays an exponential, and the neutrino gets what the electron and the light leave (`neutron_sheds`). Light only makes the phase integral smaller, by a bound with its mean bill in it (`shed_between`), so a great number of waves with a very small bill does nothing. To first order it gives the term `4(artanh β/β − 1)(ln 2D − 3/2)` of the supplied outer correction (`outer_term`), up to a number that does not depend on `D`. By number this term is `−0.17 %` of the `+1.505 %` | the size of the pull on light; an electron that does not recoil; a proton that stands; the shortest wave `Λ` |
| `NeutronPillars` | **The decay by its six pillars.** The lifetime times `1 + 3 g_A²` is one number with all pillars but Protocol in it (`one_number`), between `5161` and `5166 s` (`rest_is`). So a lifetime and a value of `g_A` are the same information (`reads`) | `g_A`; the supplied parts of the Toll |
| `PionTransition.pion_muon_chain` | π⁺ → μ⁺ν then μ⁺ → e⁺νν̄, with the same intermediate whole in `ChainHolds` and `HoldsUntil` and separate part viability | supplied lines, whole viability, spectator persistence and handoff times |
| `PionTransition` | π⁰ → e⁺e⁻ as a `CompositeTransition`: `before` the π⁰ composite (two lines, binding in their slack, `MesonLines`), products the electron and the positron; `pion0Transition_holds`; failing pillar the whole's Margin; allowed and electromagnetic (`ChannelClass.pion0_ee_allowed`, `pion0_ee_em`); π⁺ → e⁺ν (`pionPlusTransition_holds`, weak) | γγ needs the photon as a record |
| `KaonTransition` | K⁺ → e⁺ν as a `CompositeTransition`: the K⁺ composite (seven lines and one binding line) to the positron and the neutrino; `kaonPlusTransition_holds`; allowed and weak (`ChannelClass.kaonPlus_enu_allowed`, `kaonPlus_enu_weak`) | the dominant channels need decay chains |

**Fastest class.** `ChannelClass.rank` and `FastestClass` order allowed channels strong,
electromagnetic, weak. π⁰ is electromagnetic (`ChannelClass.pion0_fastest`, witness
`[γ, γ]`). The weak channels for π⁺, K⁺, K⁰, n and μ are allowed (`*_enu_allowed`,
`neutron_beta`, `muon_decay`), but excluding every faster strong or electromagnetic channel is
still open.

### Channel inventory and interfaces

| Module | Checked result | Model inputs (E8 choices not yet derived) |
| --- | --- | --- |
| `Particle` | species masses, conserved-label/lighter-final channels and stability within the supplied catalogue | dynamical channel admission and complete final catalogue |
| `ChannelClass` | channel classification from flavour/lepton labels and fastest-class statements | coupling/rate law; labels alone do not establish Margin failure |
| `ParticleChannels` | `ParticleChannel`, `RateStatus`, `totalRate`, `branching`, `totalLifetime`, `modeledLifetime`; concrete π/K inventories with provenance labels (μ/τ rebuilt in ParticleConstants); `K_ℓ3` at E8 leading order (`e8LeadingOrder`); nonleptonic kaon modes blocked on the bound-state matrix element | hadronic matrix elements |
| `CompositePhaseSpace` | `twoBodyPhaseSpace`, `kaonPionPhase` and its positivity (K⁺→π⁺π⁰ above threshold). |  |
| `HadronicMatrixElement` | `BoundStateMatrixElement` with supplied `value`; `kaonPionFinal`, `kaonPion`, `kaonPionRate`, `kaonPionRate_eq`, `kaonPionRate_nonneg`; explicit nonperturbative-input interface. |  |
| `BoundStateOverlap` | finite constituent `Wavefunction`, `overlap`, `toMatrixElement`, `rate_eq`; overlap as inner product. |  |


The pion and kaon muonic entries use the photon-inclusive partial rates from
`ChargedCurrentRate`. The two entries carry `.modelInput` because their
radiative terms are supplied. Their natural-unit rates use
`PhysicalUnits.electronTime / τ_seconds`, and the round-trip theorems recover
the same lifetimes that e8p reports.

`modeledLifetime` returns a value for a positive sum when every listed
channel has an assigned rate. It returns `none` for the current kaon list
because the nonleptonic entries are blocked. `totalRate` and `totalLifetime`
retain the arithmetic of the listed rates for partial-sum calculations.

The muon and tau inventories were retired with the legacy lepton ledger; they are rebuilt on the
Tier Ladder rows (ParticleTransitions `DecayPremises`).

## E8 decay checks at this level

Values as e8p reports them (`tools/e8p/e8p_output.txt`); a `σ` is a comparison, not an input.

| decay | E8 model | comparison | status |
|---|---:|---:|---|
| n → p e ν̄ | 852.7–853.1 s (`NeutronContinuum.neutronLifetimeContinuumCompleteSeconds_bounds`: continuum route, E8 `G_F`, `q²\|V_ud\|²(1+Δ_R^V)` with `Δ_R^V` supplied, `g_A = 1.2979` from `PionCloud`, `α`, `m_n − m_p`, full Fermi factor and electron outer radiative correction via the supplied certified integral `neutronRadiativeIntegral`) | 878.4 ± 0.5 s (PDG 2024; pull about −51σ) | the full Fermi factor and outer radiative correction are now included; the remaining miss is all in `g_A` (1.8% high, 2.9% in the lifetime). The cloud is whole, so it is in the spin that a held quark keeps, `⟨Σ_z⟩` |
| π⁺ → μ⁺ν | 2.61592–2.61602×10⁻⁸ s (`ChargedCurrentRate.pionMuLifetimeSeconds_bounds`: dressed `\|V_ud\|`, supplied `δ_π`) | 2.60362×10⁻⁸ s, the inclusive muonic partial (τ/BR); +0.47% | holding the dressed current and supplied correction fixed implies `130.58(13)` MeV against E8 `v/1890 = 130.275` (−0.24%) |
| K⁺ → μ⁺ν(γ) | 1.99692–1.99700×10⁻⁸ s (`ChargedCurrentRate.kaonMuLifetimeSeconds_bounds`, e8p `kaon_muonic_partial_lifetime_s`) | 1.9478×10⁻⁸ s from τ/BR (+2.5%) | at fixed dressed current and supplied correction, implied `156.50` MeV against E8 `v/1593 = 154.56` (−1.3%). e8p shows the lifetime for context alongside the scored K/π ratio, which shares its comparison inputs |
| `Γ_K/Γ_π` | 1.309978–1.309980 (`kaonPionRatioRadiative_bounds`, with `(1+δ_K)/(1+δ_π)`) | 1.3367 ± 0.0032 (−2.0%) | `fK/fπ = 70/59` against FLAG `1.1934` |
| π⁰ → γγ | 8.44–8.48×10⁻¹⁷ s (two-photon partial) | 8.530×10⁻¹⁷ s (τ/BR(γγ); −0.5σ) | E8 `fπ`; anomaly `A = 1` derived; triangle normalization supplied |
| K⁺ → π⁰ ℓ⁺ν | leading order (`kaonL3Width`) with E8 `m_π⁰` | — | numerical check: the neutral-pion assignment raises the massless phase factor by about 3.7% relative to the previous charged-pion assignment |
| τ → hadrons / τ → eνν̄ | `Rτ` undressed 3.599–3.671, dressed 3.592–3.6642 (`TauHadronic`) | PDG 2024 3.64(12); pulls −0.42 and −1.00 | the strange dimension-two series and `δNP` interval dominate the width; both first-row readings shown |
| τ → eνν̄ / all | `B_e` undressed 0.1771–0.1796, dressed 0.1771–0.1798 (`TauHadronic`) | PDG 2024 0.1782(4); pulls +0.50 | shares the `Rτ` inputs and `B_μ/B_e` from `TauLeptonic` |
| τ total lifetime | 2.890–2.932×10⁻¹³ s undressed, 2.890–2.936×10⁻¹³ s dressed (`TauHadronic.tauLifetime_bounds`) | PDG 2024 / HFLAV 290.3(5) fs; interval midpoints +1.4 to +1.8σ | E8 muon lifetime and tau/muon electronic-width ratio; the width interval is the dominant model spread |

The tau channel inventory now receives `B_e` from `TauHadronic`.
