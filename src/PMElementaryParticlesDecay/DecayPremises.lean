import PMFermionConstants.CoefficientPremises

/-!
# The decay registry: every factor of a lepton width and what it rests on

Decays are rebuilt on the Tier Ladder rows one at a time (FC TODO, Decays). This registry lists
each factor of the muon width and of the tau leptonic widths, the pillar the EP conversion map
gives it, and the premises behind it in the four classes of `CoefficientPremises`. A Standard
Model formula is never `mathematics`: it stays `model` until its substrate counterpart is derived
or the factor is dropped. The `model` premises form the decay work list (`workList`).

| Factor | Pillar (conversion map) | State |
| --- | --- | --- |
| Fermi coupling `G_F` | C (link) | derived from the reference (`WeakMatching.fermi_from_reference`) |
| parent and daughter masses | Capacity (rows) | `PMFermionConstants.Values` |
| survival law and rate | all pillars (cost ledger) | tick survival derived (`DecayLaw`); channel family named |
| contact amplitude | Toll | spin sum derived; external states named |
| phase-space measure and flux | Protocol | measure from the Lebesgue integral; substrate state count open; flux supplied |
| massive daughter phase `f(r)` | Protocol | derived (`MassiveWidth`) |
| threshold | Margin | nearest cheaper final derived; all-final threshold open |
| charged-current only | Governor | named premise (`SectorStability.ChargedCurrentOnly`) |
| lepton number | Map | label filter; vertex conservation open |
| radiative (QED) factor | Toll | one loop in `MuonDecay` (integrand from the substrate, integral cited and checked); higher orders supplied |
| running coupling at the parent mass | Map | supplied law; its coefficient may follow from `PMAction.RunningCoefficients` |
| W propagator | C (link) | supplied Standard Model factor |
| tau hadronic channel | B (colour) | parton count from E8; strong dressing supplied |

The legacy lepton ledger and the decay adapters built on it were retired (git history); the
generic machinery stays in EP with masses as parameters (`MuonRate`, `MassiveWidth`,
`MassiveDaughterSpectrum`, `ElectronMeasure`, `DecayLaw`, `RateModel`, `SectorStability`).
-/
namespace PMElementaryParticlesDecay.DecayPremises
open PMFermionConstants.CoefficientPremises

inductive Factor
 | fermi | masses | survival | amplitude | measure | massivePhase | threshold
 | chargedCurrentOnly | leptonNumber | radiative | runningCoupling | wPropagator | tauHadronic
 deriving DecidableEq, Repr

open PremiseClass in
/-- Premises behind each factor, with their classes. -/
def premisesOf : Factor → List Premise
 | .fermi =>
   [⟨"G_F = 1/(sqrt 2 v^2)", upstream, "PMElementaryParticles.WeakMatching.fermi_from_reference; PMConstants.Values.fermi"⟩,
    ⟨"contact limit and vertex factor g/(2 sqrt 2)", upstream,
      "PMAction.ContactMatching.contact_limit; PMAction.ChargedCurrent.vertex_coefficient"⟩]
 | .masses =>
   [⟨"parent and daughter masses are the canonical rows", upstream, "PMFermionConstants.Values (RowTemplate)"⟩]
 | .survival =>
   [⟨"exact tick survival exp(-beta c n)", upstream,
      "PMElementaryParticles.DecayLaw.ticks_exact; PMSubstrate.NetCost.survival_factorizes"⟩,
    ⟨"rate = beta x cost rate on the channel's event family", upstream, "PMElementaryParticles.RateModel.channelRate_eq"⟩,
    ⟨"which transition family a decay channel uses", model, "PMElementaryParticles.RateModel"⟩]
 | .amplitude =>
   [⟨"spin-averaged contact amplitude 64 G^2 (p.kbar)(p_e.k)", upstream,
      "PMElementaryParticles.SpinorRateBridge (bilinear spin sum); MuonRate.rest_frame"⟩,
    ⟨"on-shell external states and complete kernel bases bound to the decay execution", model,
      "PMElementaryParticles.SpinorRateBridge hypotheses; ExternalStates (EP TODO)"⟩]
 | .measure =>
   [⟨"daughter measure d^3p/((2 pi)^3 2E) from the R^3 Lebesgue integral", upstream,
      "PMElementaryParticles.ElectronMeasure.width_from_lebesgue; PolarMeasure; PairShell.shell_integral"⟩,
    ⟨"pair average transported to every timelike q", upstream, "PMElementaryParticles.PairTransport.timelike_pair"⟩,
    ⟨"the Lorentz-invariant measure counts substrate final states", model,
      "PMElementaryParticles.WeakMatching; ContinuumPair (density from a substrate state count open)"⟩,
    ⟨"flux 1/(2m) (definition of a rate)", model, "PMElementaryParticles.MassiveDaughterSpectrum (supplied)"⟩]
 | .massivePhase =>
   [⟨"f(r) = 1 - 8r + 8r^3 - r^4 - 12 r^2 log r", upstream, "PMElementaryParticles.MassiveWidth.closed_width, phase"⟩]
 | .threshold =>
   [⟨"nearest cheaper final with the same Q/B/L (Margin)", upstream,
      "PMElementaryParticles.SectorStability; CatalogueSelection.threshold_forbids_decay"⟩,
    ⟨"all-final threshold over many-body states", model, "CatalogueSelection.ThresholdStable (EP TODO)"⟩]
 | .chargedCurrentOnly =>
   [⟨"ChargedCurrentOnly decay operator", model,
      "PMElementaryParticles.SectorStability (named; radiative_cheaper shows labels alone do not force it)"⟩]
 | .leptonNumber =>
   [⟨"joint Q/B/L conservation at each vertex", model, "WalkCharge.wall_charge_iff; CatalogueSelection (EP TODO)"⟩]
 | .radiative =>
   [⟨"one-loop integral int_0^1 F1 = pi^2 - 25/4 of the substrate's leading one-loop integrand", mathematics,
      "Jezabek-Kuhn hep-ph/9707321 eq. 1.66 (evaluation of a defined integral); F1(y) rebuilt from the vertex, self-energy and real-photon integrands to 5e-4 (tools/radiative_f1_from_integrands.py); int F1 to 30 digits (tools/radiative_factorization_check.py); Lean proof open (TODO c)"⟩,
    ⟨"the substrate's one-loop integrand is the continuum's", model,
      "bulk derived: SpinorVertex.ward_gap, propagator_ward; LeadingLog.leading_log; FiniteKernel.shell_finite (gap 4 (a mu)^2 ln(M/mu)). Open: continuum tail and the outer zone a^2|k|^2 > 6 (no doublers)"⟩,
    ⟨"terms beyond one loop: alpha running to the muon mass, two-loop 6.743 (alpha/pi)^2, W propagator", model,
      "van Ritbergen-Stuart hep-ph/9904240 (Standard Model, supplied); net about +5e-6 on the width"⟩]
 | .runningCoupling =>
   [⟨"alpha_r^-1 = alpha^-1 - (2/3 pi) ln(m/m_e)", model,
      "leptonic vacuum polarization (Standard Model, supplied); check PMAction.RunningCoefficients.bContent for one charged Dirac lepton"⟩]
 | .wPropagator =>
   [⟨"r_W = 1 + 3 m^2/(5 M_W^2)", model, "Marciano-Sirlin (Standard Model, supplied; E8 M_W uncorrected)"⟩]
 | .tauHadronic =>
   [⟨"parton channel count: one contact process per colour", upstream, "PMSubstrate.E8Values (colour axes); FinalChannels"⟩,
    ⟨"strong dressing h of a quark pair at the tau mass", model, "supplied (about 1.213); belongs with PMHadrons"⟩]

theorem premises_nonempty (f : Factor) : premisesOf f ≠ [] := by
 cases f <;> simp [premisesOf]

/-- Order of the decay work: the muon first, then what the tau adds. -/
def workOrder : List Factor :=
 [.fermi, .masses, .survival, .amplitude, .measure, .massivePhase, .threshold,
  .chargedCurrentOnly, .leptonNumber, .radiative, .runningCoupling, .wPropagator, .tauHadronic]

theorem workOrder_complete (f : Factor) : f ∈ workOrder := by
 cases f <;> simp [workOrder]

/-- The ordered list of open `model` premises behind the lepton widths. -/
def workList : List (Factor × Premise) :=
 workOrder.flatMap fun f =>
  ((premisesOf f).filter fun p => decide (p.cls = PremiseClass.model)).map fun p => (f, p)

end PMElementaryParticlesDecay.DecayPremises
