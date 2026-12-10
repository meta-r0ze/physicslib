# PMHadronsDecay — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises). Results are in
[OVERVIEW](OVERVIEW.md). Masses are in [PMHadrons](../PMHadrons/TODO.md).

## Connect to the rest of the tower (first)

- **Transitions.** The lepton decays are transitions (Decay `MuonTransition`: a
  `PersistenceMechanics.Execution.CompositeTransition` from the muon composite). In place: the
  neutron (`NeutronTransition`), π⁰ → e⁺e⁻ and π⁺ → e⁺ν (`PionTransition`), K⁺ → e⁺ν
  (`KaonTransition`): every channel whose products are stable. Open: products that decay in turn
  (π⁺ → μ⁺ν, K⁺ → π⁺π⁰, the Δ → N π): `CompositeTransition.Holds` asks every product to persist, so a
  decay chain needs a product that is viable until its own handoff (a design decision, not grunt
  work). Build the neutron, pion and kaon decays the same way once their composites exist
  (PMHadrons TODO): the composite whose
  whole is viable until the handoff, the products, the carry, the failing pillar (Margin against the
  lightest same-label cohort) and the channel class (PMHadrons `ChannelClass`). The Δ belongs here
  too: it fails Margin against N π (strong), so it is a transition, not a rest; PMHadrons TODO §4
  (N–Δ) waits on it.
- **The W.** The W propagator and the short-distance running (`ShortDistanceRunning`) use the W
  mass; the canonical relation is PMConstants `WZOnShell` (`mW` at `Delta r`; the tree value is
  `Delta r = 0`). `ShortDistanceRunning.mZ` is the tree `mZ` (89.57 against the on-shell 91.19):
  its log moves by about `0.018`, so `R` by about `8e-5`; recheck once `Delta r` is E8.

- **First open channel.** `PMHadrons.ChannelClass` gives a channel's class from labels; build on it
  the first open channel of each species (the lightest allowed channel and its class), and add the
  photon as a species so π⁰ → γγ is stated directly (today it is read through π⁰ → e⁺e⁻).

## Hadron decays

- Rebuild the pi, K and neutron decays on the same factor registry as the leptons
  (`PMElementaryParticlesDecay.DecayPremises`). The PMHadrons ledger is now organised by the three
  nested systems (`NucleonLedger`); read the composites from there.

## Weak widths and meson emission

In order: the normalization decision comes first because every rate below uses it.

- **Radiative corrections and decay constants.** Every rate is on one normalization
  (`ChargedCurrentRate`: `q²|V|²(1 + δ_X)`, the neutron with `Δ_R^V`). Open: derive `δ_π`, `δ_K` and
  `Δ_R^V` beyond their short-distance part (`ShortDistanceRunning`), and the emission counts for
  `f_π` and `f_K` (`1890` and `1593` targets).
- **Partial, inclusive and total rates.** Complete the physical channel sums
  before predicting total lifetimes. The pion electronic rate still needs
  inclusive radiative matching. Derive the pi-zero branch rates, including
  Dalitz and other open channels, rather than using the measured two-photon
  fraction as an E8 input. Keep the triangle-loop normalization in
  `NeutralPionWidth` identified as supplied until derived.
- **Kaon multibody kinematics and amplitudes.** Give the electron and muon modes
  distinct massive phase spaces in `ParticleChannels`. Derive the form-factor
  normalization and slope, radiative and isospin corrections, and bound-state
  amplitudes for the semileptonic and nonleptonic channels.
- **Neutron low-energy matching.** Derive the axial radiative shift, including the nucleon
  low-energy constants and counterterm. `g_A = 1.2857` is the carrier dressed by its pion cloud at
  first order (`PionCloud`); the axial radiative shift and electromagnetic effects are separate
  corrections on top of it. `PionCloud` takes the Δ 293 MeV above N in its intermediate states as a
  measured input (SCOPE). Formalize the full Fermi-factor and outer-radiative integrals
  already evaluated in `tools/neutron_rc_certificate.py`. The published 1.4–2.6% axial-shift
  estimate sets an unknown counterterm contribution to zero; its 871–889 s diagnostic band is not
  a parameter-free E8 lifetime prediction. Do not insert measured `g_A` as the derivation.
  Benchmark: [Cirigliano et al.](https://arxiv.org/pdf/2202.10439).
- **Meson emission and finite radiation.** Derive one emission-space rule for both mesons,
  reusing `EmissionSpace`'s pion cone-plus-survivors construction. Explain from line-carrier
  dynamics why kaon routing uses all nu channels and occupies the pion's surviving exits.
  Compute the charged/isospin and photon-inclusive matching in the same convention as the
  emission overlaps. Do not choose a nearby replacement for the count 1593 by matching data.
  Benchmark conventions: [PDG meson review](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-pseudoscalar-meson-decay-cons.pdf).
- **Tau inclusive hadronic factor (in place).** `TauHadronic` now composes the massless pair
  dressing `h`, the strange dimension-two series, `δNP` and both first-row CKM readings into
  `RtauUndressed`/`RtauDressed`, `BeUndressed`/`BeDressed` and the total lifetime; e8p reports the
  six rows. Open: pin the common colour scale `μ*` on E8 (which fixes `m_s(m_τ)` and `h` together),
  replace the twice-last-term `c₃` allowance by a computed coefficient, and derive `δNP` rather than
  carrying the `[-0.010, 0]` model interval (Davier et al. is used only as its scale). The target
  inferred from `B_e` is a falsification test, not a fitted value of `h`.

## Lean organization

- **Meson finite-cube rows.** e8p still lists the π⁺/K⁺/π⁰ finite-cube widths and lifetimes beside
  the charged-current rows (the π⁰ two-photon row is the scored one). Decide whether the charged
  finite-cube rows stay as labelled intermediates. Keep the finite-cube instances that PMAtoms uses.
