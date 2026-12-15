import ParticleConstants.CoefficientPremises

/-!
# The decay registry: every factor of a lepton width and what it rests on

Decays are rebuilt on the Tier Ladder rows one at a time (ParticleConstants TODO, Decays). This registry lists
each factor of the muon width and of the tau leptonic widths, its slot in the six-pillar channel
(`MuonDecay.muonChannel`, one slot convention for every library), and the premises behind it in the four classes of `CoefficientPremises`. A Standard
Model formula is never `mathematics`: it stays `model` until its substrate counterpart is derived
or the factor is dropped. Once a substrate quantity is shown to be a defined continuum integral, the
value of that integral is `mathematics`. The `model` premises form the decay work list (`workList`).

| Factor | Slot (`PersistenceMechanics.Decay.DecayChannel`), subsystem | State |
| --- | --- | --- |
| Fermi coupling `G_F` | Protocol, C (link) | derived from the reference (`WeakMatching.fermi_from_reference`) |
| parent and daughter masses | Capacity (rows) | `ParticleConstants.Values` |
| survival law and rate | all pillars (cost ledger) | tick survival derived (`DecayLaw`); channel family named |
| contact amplitude | Capacity (the spin sum is folded into the phase-space integral) | spin sum derived; external states named |
| phase-space measure and flux | Capacity | measure from the Lebesgue integral; state count from the torus (`E8Action.StateCounting`); flux and `1/(2E)` are the records' normalization (`RecordNormalization`) |
| massive daughter phase `f(r)` | Capacity | derived (`MassiveWidth`) |
| threshold | Margin | nearest cheaper final derived; record threshold derived for the electron (`ElectronThreshold`) |
| charged-current only | Governor | named premise (`SectorStability.ChargedCurrentOnly`) |
| lepton number | Map | label filter; vertex conservation derived (ParticleAction `CatalogueRecords`) |
| radiative (QED) factor | Margin | `MuonDecay.radiativeFactor`: H1 proved (`F1_integral`); the inclusive rate is one forward quantity (`E8Action.InclusiveRate`); vertex kernels derived over the zone (`ShiftedZone`); the substrate-to-continuum rate is derived (vertex, real emission, soft share, joint limit; `RealEmission`, `SoftRegion`); the tree amplitude's bounds and continuum integral = F1 are mathematics; H2: substrate-to-continuum by Reisz's power-counting theorem with the D4 conditions proved (`ZoneReduction.reisz_conditions`), values mathematics; the charged-fermion line is the aligned-root line (upstream) |
| running coupling at the parent mass | Margin (inside the radiative factor) | coefficient from `E8Action.RunningCoefficients` (`MuonDecay.running_coefficient`) |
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
   [⟨"G_F = 1/(sqrt 2 v^2)", upstream, "ParticleTransitions.WeakMatching.fermi_from_reference; E8Constants.Values.fermi"⟩,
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
    ⟨"the inclusive rate is one finite forward quantity: virtual and real emission are pieces of one norm, no infrared regulator", upstream,
      "E8Action.InclusiveRate.optical, optical_im (exact on the finite substrate); replaces the photon-mass cancellation"⟩,
    ⟨"the substrate's one-loop rate is the continuum's", upstream,
      "derived: vertex kernels ParticleSubstrate RootVertex.fixed_ward_gap, SpinorVertex.propagator_ward, LoopWard.loop_ward (UV log), LeadingLog.leading_log, FiniteKernel.zone_finite, MassiveKernel.zone_massive, ShiftedKernel.feynman_three, shifted_gap, ShiftedZone.zone_shifted (combined vertex kernel over the zone, gap O(a^2 ln(1/(a^2 Delta)))); phase-space sums of continuous integrands, StateCounting.phaseSpace_tendsto; normalization RecordNormalization. Constant and linear numerators: SubstrateLimit.vertex_tendsto. Quadratic (UV) numerator as vertex minus self-energy: SubstrateLimit.vertex_diff_tendsto. Energies are the D4 symbol's pole in the time direction (D4Dispersion.poleCosh, energy_sq_uniform). Real emission above any photon cut: RealEmission.substrate_rate_tendsto (energy_uniform; joint limit StateCounting.phaseSpace_uniform). Soft share O(delta^2) at every torus: SoftRegion.soft_share_le (lattice sum inv_sum_le), photon floor photon_speed (D4Dispersion.photon_floor), eikonal_recoil. Spacing and volume together: SoftRegion.joint_limit"⟩,
    ⟨"bounds of the continuum tree amplitude: Lipschitz in the energies away from zero photon momentum; eikonal soft current |J| <= c/omega; Born rate Lipschitz in the recoil", mathematics,
      "properties of a defined continuum integrand (denominators p.k >= |k|(E - |p|) > 0 for massive lines); they enter RealEmission.substrate_rate_tendsto (K) and SoftRegion.eikonal_recoil (c, K)"⟩,
    ⟨"the continuum one-loop inclusive integral (virtual + real, m_e -> 0) equals F1(y)", mathematics,
      "an identity between two defined integrals (RadiativeDiagrams.massivePhotonRate and RadiativeFactor.F1); Kinoshita-Sirlin 1959, Jezabek-Kuhn hep-ph/9707321 eq. 1.66; checked numerically from the integrands, tools/muon_radiative_derivation.py, radiative_f1_from_integrands.py; Lean proof optional"⟩,
    ⟨"the substrate's one-loop integrand is the continuum's (vertex part)", upstream,
      "ParticleSubstrate RootVertex.fixed_ward_gap (the aligned-root vertex), SpinorVertex.propagator_ward and RootFermion.root_ward; LeadingLog.leading_log; FiniteKernel.shell_finite, zone_finite; MassiveKernel.zone_massive; ShiftedZone.zone_shifted"⟩,
    ⟨"the substrate's two-loop rate is the continuum's (electron loop, muon loop, photonic)", mathematics,
      "Reisz's lattice power-counting theorem (Commun. Math. Phys. 116 (1988) 81; 117 (1988) 639): a lattice Feynman integral with propagators of the scaling form, periodic, bounded below by the reduced momentum (no doublers) and with the continuum limit, and with its subdivergences subtracted, tends to the continuum integral. Its conditions for the D4 propagator are proved (E8Action ZoneReduction.reisz_conditions: scaling, symbol_periodic, symbol_reduce with ZoneBound.symbol_zone_lower, LeadingLog.symbol_gap); the subtraction is the exact substrate Ward identity (LoopWard.loop_ward, SpinorVertex.propagator_ward). The one-loop case is proved in Lean (vertex_tendsto, vertex_diff_tendsto, RealEmission, SoftRegion); the dressed photon is a positive sum of poles on the substrate (SpectralForm.dispersive_rate); moving parameters VertexParam.vertex_tendsto_param. Lean proof of the general theorem optional"⟩,
    ⟨"the substrate's charged-fermion line meets Reisz's conditions", upstream,
      "the line is the aligned-root Wilson Hamiltonian at the fixed rates (ParticleSubstrate WilsonRoots, FixedWalk); scaling and periodicity from its integer root displacements; no doublers on the whole zone, ParticleSubstrate RootFermion.fixed_no_doubler; continuum limit WilsonRoots' fourth-order bounds; Ward identity RootFermion.root_ward. The cubic sine model is its cubic restriction (WilsonRoots.cubic_restriction); the D4 symbol line of the scalar kernels meets them too (ZoneReduction.reisz_conditions)"⟩,
    ⟨"fermion energies in the real-emission readings are the aligned-root line's light branch", upstream,
      "ParticleSubstrate RootFermion.charged_energy_uniform, etaBound_tendsto: with the detuning detuneFor a mu (lightGap_detuneFor) the light branch's energy is within etaBound -> 0 of sqrt(|p|^2 + mu^2) on bounded momenta; these are RealEmission.substrate_rate_tendsto's readings for the charged lines (D4Dispersion's for the photon)"⟩,
    ⟨"two-loop values: electron loops H2e = 3.22034, photonic 3.55877, muon loop -0.03649 (alpha_r = alpha_MSbar(m_mu))", mathematics,
      "values of defined continuum two-loop integrals: van Ritbergen-Stuart hep-ph/9812323 eq. 9; electron loop rebuilt from the one-loop massive-photon integrand and the spectral density, 3.22016 as m_e -> 0 (tools/radiative_h2_electron_loop.py); RadiativeDispersion defines the dispersive integral; in MuonDecay.twoLoop = 6.743; Lean proof optional"⟩,
    ⟨"the radiative corrections add to the phase factor: width = Gamma_0 (f(r) + Dq)", upstream,
      "the substrate rate is the continuum's inclusive integral (bridge); the integral of tree plus corrections is additive (MuonDecay.radiativeFactor = 1 + truncate MuonDecay.loopCoeff MuonDecay.aPiE 6 / f)"⟩,
    ⟨"three-loop coefficient X3 = −18.3 ± 1.6 (arXiv:2607.02657 eq. 10)", mathematics,
      "MuonDecay.threeLoop = -18.3; true interval X3 ∈ [-19.9,-16.7]; arXiv:2607.02657 eq. (10), superseding the earlier -15.3(2.3) of Fael-Schönwald-Steinhauser, PRD 104 (2021) 016003 (arXiv:2011.13654), which is retained as the earlier value"⟩,
    ⟨"orders 4-6 |c_n| ≤ 1000, beyond six loops below 1e-12", model,
      "orders four to six are unknown and enter through the shared E8Action.LoopSeries.loopTail_bound, then MuonDecay.radiativeFactor_true_bounds/muonLifetime_true and TauLeptonic.muOverE_true/universality_true; (alpha/pi)^4 ~ 3e-11"⟩,
    ⟨"electron-mass shift of the one-loop function: g(r) - g(0) = -24 r (ln r + 17/6) + O(r^2 ln^2 r)", mathematics,
      "value of the defined continuum one-loop inclusive integral with a massive electron (Nir; van Ritbergen-Stuart eq. 2.8: Dq1 = -4233.7 ppm, reproduced by MuonDecay.oneLoopTerm); the remainder is below 1e-8"⟩,
    ⟨"two-loop electron-mass coefficient -0.079159704 (-0.434 ppm)", mathematics,
      "arXiv:2607.02657 eq. (9), at the paper's MS-bar coupling; MuonDecay.electronMassTwoLoop; Pak-Czarnecki, PRL 100 (2008) 241807 is the earlier value"⟩,
    ⟨"closed-tau-loop coefficient -0.00058 at two loops (-0.0032 ppm)", mathematics,
      "arXiv:2607.02657 after eq. (9); MuonDecay.tauLoopTwoLoop; value of the defined integral at the E8 tau row (m_tau/m_mu)"⟩,
    ⟨"closed-muon-loop contribution +0.027 ppm at three loops", mathematics,
      "arXiv:2607.02657; MuonDecay.muonLoopThreeLoop"⟩,
    ⟨"hadronic order-two coefficient c2_had in [-0.0440,-0.0416] and order-three allowance in [0,0.054] ppm", model,
      "arXiv:2607.02657 eqs. (13)-(16); model allowance in radiativeFactor_true_bounds/muonLifetime_true only, never in loopCoeff; replaced by the E8 hadron spectral function (HadronSubstrate)"⟩,
    ⟨"the coupling alpha_e(m_mu) = alpha/(1 - (alpha/3pi) L) + alpha^3 L/(4 pi^2)", upstream,
      "van Ritbergen-Stuart eq. 8, the convention of H1 and H2; the log from E8Action.RunningCoefficients, no constant (the electron-loop rebuild fixes the scheme); MuonDecay.aPiE"⟩]
 | .runningCoupling =>
   [⟨"alpha_r^-1 = alpha^-1 + (b/2 pi) ln(m/m_e), b = -4/3", upstream,
      "E8Action.RunningCoefficients.bContent 0 2 0 (one charged Dirac lepton); MuonDecay.running_coefficient"⟩,
    ⟨"tau threshold running: two charged Dirac leptons up to tau, each from its own mass", upstream,
      "TauLeptonic.tauAlphaInv; bContent 0 4 0 = -8/3 proved by tau_running_coefficient; the tau parent and daughters use the loop series through three loops (TauLeptonic.tauCoeff); the three-loop coefficient is common with the muon; decoupling on the substrate (E8Action Decoupling.lattice_light_runs, lattice_heavy_frozen, D4 kernel 1/(symbol+m^2)^2: a lepton runs above its mass, not below); the threshold leaves only a constant (Decoupling.threshold_piece, tending to -pi^2 (ln 2 + 1/2)), a scheme conversion"⟩,
    ⟨"continuous one-loop match at mu = m in the scheme of the radiative coefficients (MSbar)", mathematics,
      "one-loop MSbar decoupling at mu = m has no constant; H1 and H2 are quoted with alpha_r = alpha_MSbar(m) (van Ritbergen-Stuart), so the coupling is read in that scheme; the tau parent and daughters use the loop series through three loops, with the three-loop coefficient common; the substrate's momentum-shell reading differs by the constant of Decoupling.threshold_piece only"⟩,
    ⟨"the tau daughters' W factors", upstream,
      "TauLeptonic.w_mu_daughter, w_e_daughter (WPropagator.w_interval at eps_tau)"⟩,
    ⟨"daughter moments and longitudinal terms: mu m1 in [0.305, 0.308], L in [-5e-6, 0]; e m1 in [0.299, 0.301], |L| <= 1e-9", mathematics,
      "values of defined continuum integrals at the E8 rows and tree M_W: mu 0.30636, -3.4e-6; e 0.30000 (tools/w_factor_check.py)"⟩,
    ⟨"massive-daughter one-loop function g(x) - g(0): in [0.26, 0.30] at x = r_mu, in [0, 1e-4] at x = r_e", mathematics,
      "value of the defined continuum one-loop inclusive integral with a massive daughter: exact numerical 0.283 at r_mu, leading term -24 x (ln x + 17/6) = 0.239 at r_mu and 2.7e-5 at r_e (arXiv hep-ph/9507232)"⟩,
    ⟨"higher orders per daughter below 1e-5 of the width (two-loop daughter-mass dependence, O(alpha m^2/M_W^2) cross terms)", mathematics,
      "values of defined continuum integrals: the complete QED+W prediction of B_mu/B_e is 0.972564 +- 0.000010 (Pich, hep-ph/9612308), so all higher orders together move the ratio by at most about 1e-5; W-propagator corrections with radiation: Ferroglia et al. arXiv:1310.1081. TauLeptonic.muOverE_true carries free c4-c6 bounded by 1000 and a 1e-12 tail (below 1e-7 in the width); its interval (0.9725, 0.9730) contains 0.972564"⟩]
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
