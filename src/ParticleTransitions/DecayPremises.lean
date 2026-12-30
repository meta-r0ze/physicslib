import ParticleConstants.CoefficientPremises

/-!
# The decay registry: every factor of a lepton width and what it rests on

Decays are rebuilt on the Tier Ladder rows one at a time. This registry lists
each factor of the muon width and of the tau leptonic widths, its slot in the six-pillar channel
(`MuonDecay.muonChannel`, one slot convention for every library), and the premises behind it in the four classes of `CoefficientPremises`. A Standard
Model calculation supplies numerical or mathematical inputs. Applying it to
an E8 decay remains a separate `model` entry until that identification is derived.
The `model` premises form the decay work list (`workList`).

| Factor | Slot (`PersistenceMechanics.Decay.DecayChannel`), subsystem | State |
| --- | --- | --- |
| Fermi coupling `G_F` | Protocol, C (link) | derived from the reference (`MatterRunning.fermi_from_reference`) |
| parent and daughter masses | Capacity (rows) | `ParticleConstants.Values` |
| survival law and rate | all pillars (cost ledger) | tick survival derived (`DecayLaw`); channel family named |
| contact amplitude | Capacity (the spin sum is folded into the phase-space integral) | spin sum derived; external states named |
| phase-space measure and flux | Capacity | measure from the Lebesgue integral; state count from the torus (`E8Action.StateCounting`); flux and `1/(2E)` are the records' normalization (`RecordNormalization`) |
| massive daughter phase `f(r)` | Capacity | derived (`MassiveWidth`) |
| threshold | Margin | nearest cheaper final derived; record threshold derived for the electron (`ElectronThreshold`) |
| charged-current only | Governor | named premise (`SectorStability.ChargedCurrentOnly`) |
| lepton number | Map | label filter; vertex conservation derived (ParticleAction `CatalogueRecords`) |
| radiative (QED) factor | Margin | F1 integral and conditional convergence lemmas proved. The physical inclusive rate, subtraction and matching remain model premises. |
| running coupling at the parent mass | Margin (inside the radiative factor) | coefficient for the specified content rule in `E8Action.RunningCoefficients` (`MuonDecay.running_coefficient`) |
| W propagator | Protocol, C (link) | `MuonDecay.wFactor`: E8 M_W; 3/5 coefficient, truncation and the true-factor enclosure derived (`w_application`) |
| tau hadronic channel | B (colour) | parton count from E8; strong dressing supplied |

The legacy lepton ledger and the decay adapters built on it were retired (git history); the
generic machinery stays in ParticleAction-Decay with masses as parameters (`MuonRate`, `MassiveWidth`,
`MassiveDaughterSpectrum`, `ElectronMeasure`, `DecayLaw`, `RateModel`, `SectorStability`).
-/
namespace ParticleTransitions.DecayPremises
open ParticleAction
open ParticleConstants.CoefficientPremises

inductive Factor
 | fermi | masses | survival | amplitude | measure | massivePhase | threshold
 | chargedCurrentOnly | leptonNumber | radiative | runningCoupling | wPropagator | tauHadronic
 deriving DecidableEq, Repr

open PremiseClass in
/-- Premises behind each factor, with their classes. -/
def premisesOf : Factor → List Premise
 | .fermi =>
   [⟨"G_F = 1/(sqrt 2 v^2)", upstream, "E8Constants.MatterRunning.fermi_from_reference; E8Constants.Values.fermi"⟩,
    ⟨"contact limit and vertex factor g/(2 sqrt 2)", upstream,
      "E8Action.ContactMatching.contact_limit; E8Action.ChargedCurrent.vertex_coefficient"⟩]
 | .masses =>
   [⟨"parent and daughter masses are the canonical rows", upstream, "ParticleConstants.Values (RowTemplate)"⟩]
 | .survival =>
   [⟨"exact tick survival exp(-beta c n)", upstream,
      "ParticleTransitions.DecayLaw.ticks_exact; PersistenceMechanics.EventCount.survival_factorizes"⟩,
    ⟨"rate = beta x cost rate on the channel's event family", upstream, "ParticleTransitions.RateModel.channelRate_eq"⟩,
    ⟨"which transition family a decay channel uses: its final cohorts, one registered event per distinct final per tick", upstream, "PersistenceMechanics.TickRegistration.channel_events; RateModel"⟩]
 | .amplitude =>
   [⟨"spin-averaged contact amplitude 64 G^2 (p.kbar)(p_e.k)", upstream,
      "ParticleTransitions.SpinorRateBridge (bilinear spin sum); MuonRate.rest_frame"⟩,
    ⟨"on-shell external states: the products are mode records, on their ray every tick", upstream,
      "ExternalStates.mode_record_on_ray, persistent_on_shell; MuonTransition (products are MovingRecord.lightRecord)"⟩,
    ⟨"the external spinors are the native wall eigenmodes", upstream,
      "E8Action.NativeExternal.kernel_iff_eigen (ker(p-slash - m) = the wall block's p0 eigenmodes), native_current; the wall block is the aligned-root line's (ParticleSubstrate RootFermion.root_wall_block: momentum = the root kinetic vector, mass = scalar - m0)"⟩,
    ⟨"an orthonormal basis of a finite-dimensional eigenspace exists", mathematics,
      "standard linear algebra; AmplitudeTrace.Basis; the spin sum does not depend on the basis (SpinorCompleteness.completeness)"⟩]
 | .measure =>
   [⟨"daughter measure d^3p/((2 pi)^3 2E) from the R^3 Lebesgue integral", upstream,
      "ParticleTransitions.ElectronMeasure.width_from_lebesgue; PolarMeasure; PairShell.shell_integral"⟩,
    ⟨"pair average transported to every timelike q", upstream, "ParticleTransitions.PairTransport.timelike_pair"⟩,
    ⟨"the Lorentz-invariant measure counts substrate final states", upstream,
      "E8Action.StateCounting.boxDensity_tendsto (d^3p/(2pi)^3 from torus modes); RecordNormalization.rate_in_records (the 1/(2E))"⟩,
    ⟨"flux 1/(2m)", upstream, "RecordNormalization.rate_in_records (undoes the parent's 2E spinor normalization)"⟩]
 | .massivePhase =>
   [⟨"f(r) = 1 - 8r + 8r^3 - r^4 - 12 r^2 log r", upstream, "ParticleTransitions.MassiveWidth.closed_width, phase"⟩]
 | .threshold =>
   [⟨"nearest cheaper final with the same Q/B/L (Margin)", upstream,
      "ParticleTransitions.SectorStability.NearestGap; CatalogueSelection.threshold_forbids_decay"⟩,
    ⟨"all-final threshold over many-body states", upstream,
      "ParticleAction CatalogueSelection.negative_threshold (record level: a record spans its left and right channel); electron: ParticleTransitions.ElectronThreshold.electron_threshold_stable (ParticleConstants rows, E8 W)"⟩]
 | .chargedCurrentOnly =>
   [⟨"ChargedCurrentOnly decay operator", model,
      "ParticleTransitions.SectorStability (named; radiative_cheaper shows labels alone do not force it)"⟩]
 | .leptonNumber =>
   [⟨"joint Q/B/L conservation at each vertex", upstream,
      "WalkCharge.wall_charge_iff; ParticleAction CatalogueRecords.weak_vertex_allowed, colour_vertex_allowed, scalar_vertex_allowed"⟩]
 | .radiative =>
   [⟨"int_0^1 F1 = pi^2 - 25/4 for the closed-form candidate", upstream, "proved: RadiativeFactor.F1_integral"⟩,
    ⟨"defined regulated muon self-energy kernel is integrable; local term integrates to 1", upstream,
      "RadiativeIntegrals.muonSelfEnergyKernel_intervalIntegrable; muonSelfEnergy_local_integral (physical diagram identification remains model)"⟩,
    ⟨"finite Hermitian resolvent identity at nonzero smearing", upstream,
      "E8Action.InclusiveRate.optical_of_ne"⟩,
    ⟨"radiative dressing occupies Margin", definition,
      "PersistenceMechanics.Decay.DecayChannel.margin and rate, instantiated by MuonDecay.muonChannel and muonChannel_rate"⟩,
    ⟨"identify the charged decay operator, initial state and inclusive final channels with that resolvent", model,
      "InclusiveRate does not construct the dressed Hamiltonian or take the rate limit"⟩,
    ⟨"virtual correction from the charged line and the required subtraction", model,
      "SpinorVertex.propagator_ward and LoopWard.loop_ward constrain contractions. ShiftedZone.zone_shifted and SubstrateLimit.vertex_diff_tendsto bound supplied scalar kernels and numerators. Identify the actual diagrams and control the parameter integrals."⟩,
    ⟨"the unit that a charged hop writes on its link is one wave of light of LightMatter", model,
      "E8Transitions.Emission.recoil and vacuum_block have the amplitude for that wave. The part of the unit that stays as the field of the charge is not separated."⟩,
    ⟨"the weak operation and the hop that writes a link act on one charged record", model,
      "RadiativeDiagrams.emission puts the photon vertex on both sides of the weak operation. No common execution is constructed."⟩,
    ⟨"propagators between the two operations and the phase-space weights, for long waves", model,
      "RealEmission.substrate_rate_tendsto needs a sampled integrand and uniform estimates. D4Dispersion and RootFermion.charged_energy_uniform give separate pole and tuned-branch estimates."⟩,
    ⟨"inclusive soft cancellation and joint limit", model,
      "SoftRegion.soft_cut needs a zero-mode prescription and a uniform bound on the complete summand. Establish the split, hard limits and remaining hypotheses of joint_limit, including the massless limit used for F1."⟩,
    ⟨"identify the normalized inclusive spectrum with RadiativeFactor.F1", model,
      "RadiativeDiagrams.massivePhotonRate integrates over y at fixed regulator. Supply the normalization, regulated diagram identity and limit before using F1_integral."⟩,
    ⟨"two-loop matching of the subtracted charged diagrams", model,
      "ZoneReduction.reisz_conditions concerns a scalar symbol. RootFermion.fixed_no_doubler concerns the spatial branch. Check each graph and subgraph, subtraction, spectral sums and infrared limits. VertexParam.vertex_tendsto_param has a positive floor and bounded external momenta."⟩,
    ⟨"two-loop values: electron loops H2e = 3.22034, photonic 3.55877, muon loop -0.03649 (alpha_r = alpha_MSbar(m_mu))", mathematics,
      "values of defined continuum two-loop integrals: van Ritbergen-Stuart hep-ph/9812323 eq. 9; electron loop rebuilt from the one-loop massive-photon integrand and the spectral density, 3.22016 as m_e -> 0 (tools/radiative_h2_electron_loop.py); RadiativeDispersion defines the dispersive integral; in MuonDecay.twoLoop = 6.743; Lean proof optional"⟩,
    ⟨"use the supplied continuum corrections in the lepton widths", model,
      "The chosen normalization is algebraic once the corrections are supplied (MuonDecay.radiativeFactor = 1 + truncate MuonDecay.loopCoeff MuonDecay.aPiE 6 / f)"⟩,
    ⟨"three-loop coefficient X3 = −18.3 ± 1.6 (arXiv:2607.02657 eq. 10)", mathematics,
      "MuonDecay.threeLoop = -18.3; supplied interval X3 ∈ [-19.9,-16.7]; arXiv:2607.02657 eq. (10), superseding the earlier -15.3(2.3) of Fael-Schönwald-Steinhauser, PRD 104 (2021) 016003 (arXiv:2011.13654), which is retained as the earlier value"⟩,
    ⟨"orders 4-6 |c_n| ≤ 1000, beyond six loops below 1e-12", model,
      "orders four to six are unknown and enter through the shared E8Action.LoopSeries.loopTail_bound, then MuonDecay.radiativeFactor_true_bounds/muonLifetime_true and TauLeptonic.muOverE_true/universality_true; (alpha/pi)^4 ~ 3e-11"⟩,
    ⟨"massive-daughter shift h(0) − h(r)", mathematics,
      "Nir SLAC-PUB-4847 (12), van Ritbergen–Stuart hep-ph/9904240 (2.8). DaughterCorrection.shift includes the r^(3/2) term. Closed form supplied, enclosure proved."⟩,
    ⟨"two-loop electron-mass coefficient -0.079159704 (-0.434 ppm)", mathematics,
      "arXiv:2607.02657 eq. (9), at the paper's MS-bar coupling; MuonDecay.electronMassTwoLoop; Pak-Czarnecki, PRL 100 (2008) 241807 is the earlier value"⟩,
    ⟨"closed-tau-loop coefficient -0.00058 at two loops (-0.0032 ppm)", mathematics,
      "arXiv:2607.02657 after eq. (9); MuonDecay.tauLoopTwoLoop; value of the defined integral at the E8 tau row (m_tau/m_mu)"⟩,
    ⟨"closed-muon-loop contribution +0.027 ppm at three loops", mathematics,
      "arXiv:2607.02657; MuonDecay.muonLoopThreeLoop"⟩,
    ⟨"hadronic order-two coefficient c2_had in [-0.0440,-0.0416] and order-three allowance in [0,0.054] ppm", model,
      "arXiv:2607.02657 eqs. (13)-(16); model allowance in radiativeFactor_true_bounds/muonLifetime_true only, never in loopCoeff; replaced by the E8 hadron spectral function (HadronSubstrate)"⟩,
    ⟨"the coupling alpha_e(m_mu) = alpha/(1 - (alpha/3pi) L) + alpha^3 L/(4 pi^2)", model,
      "van Ritbergen-Stuart eq. 8, the convention of H1 and H2; E8Action.RunningCoefficients supplies the log coefficient. Matching the finite part to this scheme remains open; MuonDecay.aPiE"⟩]
 | .runningCoupling =>
   [⟨"one charged Dirac lepton gives b = -4/3 in bContent", upstream,
      "E8Action.RunningCoefficients.bContent 0 2 0 (one charged Dirac lepton); MuonDecay.running_coefficient"⟩,
    ⟨"signed response of charged modes gives the measured running coupling", model,
      "RunningResponse.pair_coefficient and LatticeOrbital.lattice_orbital_limit give response terms. Carrier parity alone does not derive the closed-loop sign or match a physical coupling."⟩,
    ⟨"tau threshold running and use of the shared higher-loop coefficients", model,
      "TauLeptonic.tauAlphaInv and tauCoeff. The scalar Decoupling.threshold_piece estimate does not match the full charged kernel to the chosen subtraction scheme."⟩,
    ⟨"two charged Dirac leptons give b = -8/3 in bContent", upstream,
      "TauLeptonic.tau_running_coefficient"⟩,
    ⟨"the tau daughters' W factors", upstream,
      "TauLeptonic.w_mu_daughter, w_e_daughter (WPropagator.w_interval at eps_tau)"⟩,
    ⟨"transverse moment and longitudinal contraction", mathematics,
      "DaughterMoments uses the contact Dalitz weight and longitudinal interference with the squared term, as in tools/w_factor_check.py"⟩,
    ⟨"massive-daughter shifts for both tau channels", mathematics,
      "DaughterCorrection.tauMuon and tauElectron evaluate Nir (12) on the corresponding rows"⟩,
    ⟨"completeness of the tau daughter corrections", model,
      "TauLeptonic.tauCoeff uses common second and third orders. muOverE_true varies orders four through six and the tails. It has no separate bound for omitted daughter-dependent lower orders or mixed QED and W terms."⟩]
 | .wPropagator =>
   [⟨"massless scalar propagator coefficient = 3/5", upstream,
      "WPropagator.recoil_exchange, momentum_transfer, coefficient, integrated_first_order; MuonAmplitude.amplitude_matches and the existing contact measure"⟩,
    ⟨"truncation of the squared propagator: second order, at most 12 (m/M_W)^4", upstream,
      "WPropagator.remainder_bounds (pointwise; integrated with F0 >= 0, int F0 = 1)"⟩,
    ⟨"the transverse W factor of any normalized spectrum lies in [1 + 2 eps m1, 1 + 2 eps m1 + 12 eps^2]", upstream,
      "WPropagator.transverse_bounds (any daughter masses: only q^2 <= m^2 is used); the exchange carries the massive link mode's polarization sum (TopWidth.polSum, ParticleAction GaugeModes.massive_polarizations) over q^2 - M_W^2"⟩,
    ⟨"massive-electron first moment m1 in [0.299, 0.301]; longitudinal q^mu q^nu / M_W^2 term |L| <= 1e-9 of the rate", mathematics,
      "values of defined continuum integrals over the massive contact spectrum: m1 = 0.30004, L = -8.4e-11 (E8 rows and tree M_W; interference, the q-slash currents give m_mu and m_e scalar currents), square 2e-19 (tools/w_factor_check.py)"⟩,
    ⟨"the true W factor and the lifetime enclosure", upstream,
      "MuonDecay.w_application: the true factor lies in (1.00000105, 1.0000011), containing wFactor; MuonDecay.muonLifetime_true: the lifetime enclosure holds for every factor there"⟩]
 | .tauHadronic =>
   [⟨"parton channel count: one contact process per colour", upstream, "E8Substrate.E8Values (colour axes); FinalChannels"⟩,
    ⟨"alpha_s^(nf=3)(m_tau) interval", mathematics,
      "value of the defined four-loop RGE flow from the E8 alpha_s(M_Z), E8 tree M_Z and E8 colour rows; tools/strong_running_check.py; HadronConstants.StrongDressing.asMtau_lo, asMtau_hi"⟩,
    ⟨"FOPT coefficients through order four: 1, 5.20232, 26.3659, 127.079", mathematics,
      "Baikov-Chetyrkin-Kuehn, PRL 101 (2008) 012002; HadronConstants.StrongDressing.rtauCoeff"⟩,
    ⟨"fifth-order bound c5 in [0, 2 x 283]", model,
      "Beneke-Jamin estimate c5 = 283 (JHEP 0809:044, eq. c51); HadronConstants.StrongDressing.c5Estimate, c5Max"⟩,
    ⟨"common colour read scale mu* in [m_tau, bottomRow]", model,
      "ParticleConstants.ReadoutScale: colour rows are MS-bar masses m_q(mu*) at one common scale; derive mu* on E8 (open)"⟩,
    ⟨"S_EW resummation allowance [0, 0.001]", model,
      "Erler hep-ph/0211345 quotes 1.0201; HadronConstants.StrongDressing.sEW_lo, sEW_hi"⟩,
    ⟨"strong dressing h of a quark pair at the tau mass", upstream,
      "derived interval: HadronConstants.StrongDressing.h_bounds, 1.207 < h < 1.226"⟩,
    ⟨"strange mass m_s(m_tau) in [0.087, 0.109] GeV", model,
      "HadronTransitions.TauHadronic.msMtau_lo, msMtau_hi; tools/strong_running_check.py runs the E8 strange row from the common colour scale mu* to m_tau with the same three-loop gamma_m, mu* and M_Z scan"⟩,
    ⟨"dimension-two strange coefficients 1, 5.33, 46.0", mathematics,
      "Pich-Prades hep-ph/9909244 eqs. (4.1), (4.6), (4.7); Baikov-Chetyrkin-Kuhn hep-ph/0412350 eq. (12); HadronTransitions.TauHadronic.deltaMsCoeff"⟩,
    ⟨"next dimension-two coefficient c3 in [0, 2 x 46]", model,
      "twice the last known coefficient; HadronTransitions.TauHadronic.deltaMsCubicMax"⟩,
    ⟨"non-perturbative remainder delta_NP in [-0.010, 0]", model,
      "HadronTransitions.TauHadronic.deltaNPMid and the interval in tauLifetime/Rtau; Davier et al. arXiv:1312.1501 quotes about -0.006, used only as the scale of the allowance"⟩,
    ⟨"two first-row CKM readings: undressed vud and uniformly dressed q vud", model,
      "ParticleTransfer.Values.vud, vudDressed and q2 = 515/516; both readings are reported, neither is canonical (ParticleTransfer TODO first-row readings)"⟩]

theorem premises_nonempty (f : Factor) : premisesOf f ≠ [] := by
 cases f <;> simp [premisesOf]

/-- Independent propagator/running tasks, radiative gaps, then the remaining premises. -/
def workOrder : List Factor :=
 [.wPropagator, .runningCoupling, .radiative, .fermi, .masses, .survival, .amplitude,
  .measure, .massivePhase, .threshold, .chargedCurrentOnly, .leptonNumber, .tauHadronic]

theorem workOrder_complete (f : Factor) : f ∈ workOrder := by
 cases f <;> simp [workOrder]

/-- The ordered list of open `model` premises behind the lepton widths. -/
def workList : List (Factor × Premise) :=
 workOrder.flatMap fun f =>
  ((premisesOf f).filter fun p => decide (p.cls = PremiseClass.model)).map fun p => (f, p)

end ParticleTransitions.DecayPremises
