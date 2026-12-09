import PMFermionConstants.CoefficientPremises

/-!
# The decay registry: every factor of a lepton width and what it rests on

Decays are rebuilt on the Tier Ladder rows one at a time (FC TODO, Decays). This registry lists
each factor of the muon width and of the tau leptonic widths, its slot in the six-pillar channel
(`MuonDecay.muonChannel`, one slot convention for every library), and the premises behind it in the four classes of `CoefficientPremises`. A Standard
Model formula is never `mathematics`: it stays `model` until its substrate counterpart is derived
or the factor is dropped. Once a substrate quantity is shown to be a defined continuum integral, the
value of that integral is `mathematics`. The `model` premises form the decay work list (`workList`).

| Factor | Slot (`PersistenceMechanics.Decay.DecayChannel`), subsystem | State |
| --- | --- | --- |
| Fermi coupling `G_F` | Protocol, C (link) | derived from the reference (`WeakMatching.fermi_from_reference`) |
| parent and daughter masses | Capacity (rows) | `PMFermionConstants.Values` |
| survival law and rate | all pillars (cost ledger) | tick survival derived (`DecayLaw`); channel family named |
| contact amplitude | Capacity (the spin sum is folded into the phase-space integral) | spin sum derived; external states named |
| phase-space measure and flux | Capacity | measure from the Lebesgue integral; state count from the torus (`PMAction.StateCounting`); flux and `1/(2E)` are the records' normalization (`RecordNormalization`) |
| massive daughter phase `f(r)` | Capacity | derived (`MassiveWidth`) |
| threshold | Margin | nearest cheaper final derived; record threshold derived for the electron (`ElectronThreshold`) |
| charged-current only | Governor | named premise (`SectorStability.ChargedCurrentOnly`) |
| lepton number | Map | label filter; vertex conservation derived (EP `CatalogueRecords`) |
| radiative (QED) factor | Margin | `MuonDecay.radiativeFactor`: H1 proved (`F1_integral`); the inclusive rate is one forward quantity (`PMAction.InclusiveRate`); vertex kernels derived over the zone (`ShiftedZone`); the substrate-to-continuum rate is derived (vertex, real emission, soft share, joint limit; `RealEmission`, `SoftRegion`); the tree amplitude's bounds and continuum integral = F1 are mathematics; H2 electron loops checked from the integrand, photonic part supplied |
| running coupling at the parent mass | Margin (inside the radiative factor) | coefficient from `PMAction.RunningCoefficients` (`MuonDecay.running_coefficient`) |
| W propagator | Protocol, C (link) | `MuonDecay.wFactor`: E8 M_W; massless scalar coefficient 3/5 proved, truncation/application named |
| tau hadronic channel | B (colour) | parton count from E8; strong dressing supplied |

The legacy lepton ledger and the decay adapters built on it were retired (git history); the
generic machinery stays in EP-Decay with masses as parameters (`MuonRate`, `MassiveWidth`,
`MassiveDaughterSpectrum`, `ElectronMeasure`, `DecayLaw`, `RateModel`, `SectorStability`).
-/
namespace PMElementaryParticlesDecay.DecayPremises
open PMElementaryParticles
open PMFermionConstants.CoefficientPremises

inductive Factor
 | fermi | masses | survival | amplitude | measure | massivePhase | threshold
 | chargedCurrentOnly | leptonNumber | radiative | runningCoupling | wPropagator | tauHadronic
 deriving DecidableEq, Repr

open PremiseClass in
/-- Premises behind each factor, with their classes. -/
def premisesOf : Factor → List Premise
 | .fermi =>
   [⟨"G_F = 1/(sqrt 2 v^2)", upstream, "PMElementaryParticlesDecay.WeakMatching.fermi_from_reference; PMConstants.Values.fermi"⟩,
    ⟨"contact limit and vertex factor g/(2 sqrt 2)", upstream,
      "PMAction.ContactMatching.contact_limit; PMAction.ChargedCurrent.vertex_coefficient"⟩]
 | .masses =>
   [⟨"parent and daughter masses are the canonical rows", upstream, "PMFermionConstants.Values (RowTemplate)"⟩]
 | .survival =>
   [⟨"exact tick survival exp(-beta c n)", upstream,
      "PMElementaryParticlesDecay.DecayLaw.ticks_exact; PersistenceMechanics.EventCount.survival_factorizes"⟩,
    ⟨"rate = beta x cost rate on the channel's event family", upstream, "PMElementaryParticlesDecay.RateModel.channelRate_eq"⟩,
    ⟨"which transition family a decay channel uses: its final cohorts, one registered event per distinct final per tick", upstream, "PersistenceMechanics.TickRegistration.channel_events; RateModel"⟩]
 | .amplitude =>
   [⟨"spin-averaged contact amplitude 64 G^2 (p.kbar)(p_e.k)", upstream,
      "PMElementaryParticlesDecay.SpinorRateBridge (bilinear spin sum); MuonRate.rest_frame"⟩,
    ⟨"on-shell external states: the products are mode records, on their ray every tick", upstream,
      "ExternalStates.mode_record_on_ray, persistent_on_shell; MuonTransition (products are MovingRecord.lightRecord)"⟩,
    ⟨"the external spinors are the native wall eigenmodes", upstream,
      "PMAction.NativeExternal.kernel_iff_eigen (ker(p-slash - m) = the wall block's p0 eigenmodes), wall_block, native_current"⟩,
    ⟨"an orthonormal basis of a finite-dimensional eigenspace exists", mathematics,
      "standard linear algebra; AmplitudeTrace.Basis; the spin sum does not depend on the basis (SpinorCompleteness.completeness)"⟩]
 | .measure =>
   [⟨"daughter measure d^3p/((2 pi)^3 2E) from the R^3 Lebesgue integral", upstream,
      "PMElementaryParticlesDecay.ElectronMeasure.width_from_lebesgue; PolarMeasure; PairShell.shell_integral"⟩,
    ⟨"pair average transported to every timelike q", upstream, "PMElementaryParticlesDecay.PairTransport.timelike_pair"⟩,
    ⟨"the Lorentz-invariant measure counts substrate final states", upstream,
      "PMAction.StateCounting.boxDensity_tendsto (d^3p/(2pi)^3 from torus modes); RecordNormalization.rate_in_records (the 1/(2E))"⟩,
    ⟨"flux 1/(2m)", upstream, "RecordNormalization.rate_in_records (undoes the parent's 2E spinor normalization)"⟩]
 | .massivePhase =>
   [⟨"f(r) = 1 - 8r + 8r^3 - r^4 - 12 r^2 log r", upstream, "PMElementaryParticlesDecay.MassiveWidth.closed_width, phase"⟩]
 | .threshold =>
   [⟨"nearest cheaper final with the same Q/B/L (Margin)", upstream,
      "PMElementaryParticlesDecay.SectorStability.NearestGap; CatalogueSelection.threshold_forbids_decay"⟩,
    ⟨"all-final threshold over many-body states", upstream,
      "EP CatalogueSelection.negative_threshold (record level: a record spans its left and right channel); electron: PMElementaryParticlesDecay.ElectronThreshold.electron_threshold_stable (FC rows, E8 W)"⟩]
 | .chargedCurrentOnly =>
   [⟨"ChargedCurrentOnly decay operator", model,
      "PMElementaryParticlesDecay.SectorStability (named; radiative_cheaper shows labels alone do not force it)"⟩]
 | .leptonNumber =>
   [⟨"joint Q/B/L conservation at each vertex", upstream,
      "WalkCharge.wall_charge_iff; EP CatalogueRecords.weak_vertex_allowed, colour_vertex_allowed, scalar_vertex_allowed"⟩]
 | .radiative =>
   [⟨"int_0^1 F1 = pi^2 - 25/4 for the closed-form candidate", upstream, "proved: RadiativeFactor.F1_integral"⟩,
    ⟨"defined regulated muon self-energy kernel is integrable; local term integrates to 1", upstream,
      "RadiativeIntegrals.muonSelfEnergyKernel_intervalIntegrable; muonSelfEnergy_local_integral (physical diagram identification remains model)"⟩,
    ⟨"the inclusive rate is one finite forward quantity: virtual and real emission are pieces of one norm, no infrared regulator", upstream,
      "PMAction.InclusiveRate.optical, optical_im (exact on the finite substrate); replaces the photon-mass cancellation"⟩,
    ⟨"the substrate's one-loop rate is the continuum's", upstream,
      "derived: vertex kernels SpinorVertex.ward_gap, propagator_ward, LoopWard.loop_ward (UV log), LeadingLog.leading_log, FiniteKernel.zone_finite, MassiveKernel.zone_massive, ShiftedKernel.feynman_three, shifted_gap, ShiftedZone.zone_shifted (combined vertex kernel over the zone, gap O(a^2 ln(1/(a^2 Delta)))); phase-space sums of continuous integrands, StateCounting.phaseSpace_tendsto; normalization RecordNormalization. Constant and linear numerators: SubstrateLimit.vertex_tendsto. Quadratic (UV) numerator as vertex minus self-energy: SubstrateLimit.vertex_diff_tendsto. Energies are the D4 symbol's pole in the time direction (D4Dispersion.poleCosh, energy_sq_uniform). Real emission above any photon cut: RealEmission.substrate_rate_tendsto (energy_uniform; joint limit StateCounting.phaseSpace_uniform). Soft share O(delta^2) at every torus: SoftRegion.soft_share_le (lattice sum inv_sum_le), photon floor photon_speed (D4Dispersion.photon_floor), eikonal_recoil. Spacing and volume together: SoftRegion.joint_limit"⟩,
    ⟨"bounds of the continuum tree amplitude: Lipschitz in the energies away from zero photon momentum; eikonal soft current |J| <= c/omega; Born rate Lipschitz in the recoil", mathematics,
      "properties of a defined continuum integrand (denominators p.k >= |k|(E - |p|) > 0 for massive lines); they enter RealEmission.substrate_rate_tendsto (K) and SoftRegion.eikonal_recoil (c, K)"⟩,
    ⟨"the continuum one-loop inclusive integral (virtual + real, m_e -> 0) equals F1(y)", mathematics,
      "an identity between two defined integrals (RadiativeDiagrams.massivePhotonRate and RadiativeFactor.F1); Kinoshita-Sirlin 1959, Jezabek-Kuhn hep-ph/9707321 eq. 1.66; checked numerically from the integrands, tools/muon_radiative_derivation.py, radiative_f1_from_integrands.py; Lean proof optional"⟩,
    ⟨"the substrate's one-loop integrand is the continuum's (vertex part)", upstream,
      "SpinorVertex.ward_gap, propagator_ward; LeadingLog.leading_log; FiniteKernel.shell_finite, zone_finite; MassiveKernel.zone_massive; ShiftedZone.zone_shifted"⟩,
    ⟨"two-loop electron loops H2e = 3.22034 (alpha_r = alpha_MSbar(m_mu))", model,
      "van Ritbergen-Stuart hep-ph/9812323 eq. 9; rebuilt from the substrate one-loop integrand with a massive photon and the electron-loop spectral density: 3.22016 as m_e -> 0 (tools/radiative_h2_electron_loop.py); numerical scheme check (no 1/(6 pi)); RadiativeDispersion defines the integral and proves spectral bounds/conditional convergence; spectral-density identification, absolute massive-rate envelope and scored enclosure remain open"⟩,
    ⟨"two-loop photonic 3.55877 and muon loop -0.03649", model,
      "van Ritbergen-Stuart hep-ph/9812323 (Standard Model, supplied); in MuonDecay.twoLoop = 6.743"⟩]
 | .runningCoupling =>
   [⟨"alpha_r^-1 = alpha^-1 + (b/2 pi) ln(m/m_e), b = -4/3", upstream,
      "PMAction.RunningCoefficients.bContent 0 2 0 (one charged Dirac lepton); MuonDecay.running_coefficient"⟩,
    ⟨"tau threshold running: continuous match at mu, two charged Dirac leptons up to tau", model,
      "TauLeptonic.tauAlphaInv; bContent 0 4 0 = -8/3 proved by tau_running_coefficient; decoupling proved on the substrate (PMAction Decoupling.lattice_light_runs, lattice_heavy_frozen, D4 kernel 1/(symbol+m^2)^2: a lepton runs above its mass, not below); the muon's threshold piece (massive_shell from m_mu) replaces the continuous match, open"⟩,
    ⟨"common massless one-loop and first-order W parent factors for the two tau daughters", model,
      "TauLeptonic.parentCorrection, common_parent_cancels; massive-daughter dependent radiative/W effects and higher orders not included"⟩]
 | .wPropagator =>
   [⟨"massless scalar propagator coefficient = 3/5", upstream,
      "WPropagator.recoil_exchange, momentum_transfer, coefficient, integrated_first_order; MuonAmplitude.amplitude_matches and the existing contact measure"⟩,
    ⟨"truncation of the squared propagator: second order, at most 12 (m/M_W)^4", upstream,
      "WPropagator.remainder_bounds (pointwise; integrated with F0 >= 0, int F0 = 1)"⟩,
    ⟨"use the first-order massless scalar propagator factor with the massive-daughter width", model,
      "MuonDecay.wFactor; WPropagator.squared_remainder is exact, but no integrated higher-order/longitudinal/massive-daughter error bound is supplied; E8 M_W: ElectroweakBounds.w_squared_bounds"⟩]
 | .tauHadronic =>
   [⟨"parton channel count: one contact process per colour", upstream, "PMSubstrate.E8Values (colour axes); FinalChannels"⟩,
    ⟨"strong dressing h of a quark pair at the tau mass", model, "supplied (about 1.213); belongs with PMHadrons"⟩]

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

end PMElementaryParticlesDecay.DecayPremises
