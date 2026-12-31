# HadronTransitions — open work

Repo-wide named premises are listed once in [SCOPE](../../SCOPE.md#named-premises). Results are in
[OVERVIEW](OVERVIEW.md). Masses are in [HadronConstants](../HadronConstants/TODO.md).

## Connect to the rest of the tower (first)

- **Decay chains.** Extend the finite-handoff construction to K⁺ → π⁺π⁰
  and Δ → Nπ. The Δ fails Margin against Nπ. The N–Δ work needs this transition.
- **The W.** The W propagator and the short-distance running (`ShortDistanceRunning`) use the W
  mass; the canonical relation is E8Constants `WZOnShell` (`mW` at `Delta r`; the tree value is
  `Delta r = 0`). `ShortDistanceRunning.mZ` is the tree `mZ` (89.57 against the on-shell 91.19):
  its log moves by about `0.018`, so `R` by about `8e-5`; recheck once `Delta r` is E8.


## Hadron decays

- Rebuild the pi, K and neutron decays on the same factor registry as the leptons
  (`ParticleTransitions.DecayPremises`). Read the composite masses from the canonical row
  (HadronConstants `CompositeTemplate.row`).

## Weak widths and meson emission

- **Inclusive pion matching.** Establish independently how the substrate
  emission overlap maps to the photon-inclusive muonic rate after the common
  E8 contact and dressed current are factored out. Separate the finite
  structure-dependent radiative contribution from the convention for f_π,
  or derive their product directly. The normalization audit in OVERVIEW
  leaves a +0.475% lifetime residual. A width alone cannot separate the two.
  This blocks attribution of the residual before the kaon count and
  neutron audit.
- **Radiative corrections and decay constants.** Every rate is on one normalization
  (`ChargedCurrentRate`: `q²|V|²(1 + δ_X)`, the neutron with `Δ_R^V`). Open: derive substrate counterparts of the supplied `δ_π`, `δ_K` and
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
- **Axial and spin-flavour currents (from HadronSubstrate).** Derive the current behind the
  finite `AxialCount` and `SpinFlavor` coefficients and its coupling to the shared carrier state (HadronAction `NucleonSpin`)
  before reading them as g_A inputs.
- **Neutron low-energy matching.** Derive the axial radiative shift, including the nucleon
  low-energy constants and counterterm. `g_A = 1.2979` is the carrier dressed by its whole pion cloud
  (`PionCloud`); the axial radiative shift and electromagnetic effects are separate
  corrections on top of it. The full Fermi factor and outer radiative correction are now in the
  scored route as the supplied interval-certified integral `neutronRadiativeIntegral`
  (`tools/neutron_rc_certificate.py`), giving `852.7–853.1 s`; the remaining lifetime miss is
  all in `g_A` (1.8% high, 2.9% in the lifetime), and the cloud can not mend it. The PM part is the bare count
  `(5/3)⟨Σ_z⟩ = 1.377`; what is left needs the whole's joint spin record (HadronConstants §2,
  ParticleSubstrate "Joint spin readout"). The published 1.4–2.6% axial-shift estimate sets an
  unknown counterterm contribution to zero; its 871–889 s diagnostic band is not a parameter-free
  E8 lifetime prediction. Do not insert measured `g_A` as the derivation.
  Benchmark: [Cirigliano et al.](https://arxiv.org/pdf/2202.10439).
- **Meson emission and finite radiation.** Derive one emission-space rule for both mesons,
  reusing `EmissionSpace`'s pion cone-plus-survivors construction. Explain from line-carrier
  dynamics why kaon routing uses all nu channels and occupies the pion's surviving exits.
  Compute the charged/isospin and photon-inclusive matching in the same convention as the
  emission overlaps. Do not choose a nearby replacement for the count 1593 by matching data.
  Benchmark conventions: [PDG meson review](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-pseudoscalar-meson-decay-cons.pdf).
- **Tau inclusive hadronic factor.** Pin the common colour scale `μ*` on E8 (which fixes
  `m_s(m_τ)` and `h` together), replace the twice-last-term `c₃` allowance by a computed
  coefficient, and derive `δNP` rather than carrying the `[-0.010, 0]` model interval (Davier
  et al. is used only as its scale). The target inferred from `B_e` is a falsification test, not
  a fitted value of `h`.

## Lean organization

- **Meson finite-cube rows.** e8p still lists the π⁺/K⁺/π⁰ finite-cube widths and lifetimes beside
  the charged-current rows (the π⁰ two-photon row is the scored one). Decide whether the charged
  finite-cube rows stay as labelled intermediates. Keep the finite-cube instances that PMAtoms uses.

## Channels and probes

- Supply complete channel admission and dynamics linking a lighter conserved final to failure
  of a specified whole pillar. Positive mass gaps and channel classification alone do not
  establish Margin failure or a nonzero coupling. Unify threshold statements when catalogue
  objects and composites share a physical final-state model.
- Derive neutral-meson annihilation/mixing, joint spin response and absolute pseudoscalar rests
  together. Avoid selecting an eta_s value by fitting eta/eta-prime.
- Derive pion/kaon cloud dressing, probe recoil and centre-of-mass response from the admitted
  transition and current. Replace supplied cloud integrals only with a controlled derivation.
- Construct the hadron spectral current and its residues before using it for vacuum running,
  hadronic loop terms or strong dressing. A list of mass poles does not select current weights.
  `tools/hadron_spectral_test.py` gives hadronic Δα = 0.0282 with measured pole residues; the vector
  residues are the missing input, and E8Constants `WZOnShell` needs the result.

## The test of a held record

- **The test of a held record.** In `PionTransition` and `KaonTransition` a record is an argument and is not built. For the neutron both nucleons are built (`NeutronTransition.built`), and `HadronAction.HeldNucleon` has them as held records.
- **What the pulse still leaves out of the neutron's rate.** `NeutronRate` has the exponential law and the phase integral from one pulse. Open:
  * The outer correction in `neutronRadiativeIntegral`. The light that goes off is in now (`NeutronLight`), and it is a small part. What is still supplied, by size (`tools/neutron_light.py`):
    - The very short waves, `3 ln(m_p/m_e) − 3/4`: `+2.53 %`. This is the largest. They do not go off. Say what the shortest wave is that the electron and the proton share, and connect it with `ShortDistanceRunning`, so that no wave is counted twice.
    - The other terms of the electron: `−0.89 %`. This is the change of its own wave by light that it gives and takes back.
    - Its recoil when light goes off: `+0.04 %`.
  * The sum over all waves in `NeutronLight` to all orders. `shed_between` has any number of waves, and `taken` has the sum to first order.
  * Certified bounds for `NeutronRate.pulledFactor`. Below is proved (`pulled_more`), above is open. By number it is `1.69167`.
  * The spin in the pull. `PulledWave.wave` leaves out the square of the pull and the spin. Both are of second order in `α`.
  * The recoil of the proton. `OpenChannel.bill` has it, and `NeutronRate.bill` does not.
  * How far the law is off at the real strength. `HowFast.near_law` has a bound for each coupling, by the mean of `W` less its end. Bound this mean.
  * The strength. It is taken from `NeutronContinuum`, and `OpenChannel.neutron_not_held` still asks that it is weak enough.
- **The inside of the nucleon.** In `OpenChannel` the nucleon is one state. Put the held state of `HadronAction.HeldNucleon` there, so that the way out is one d that turns to u.

## Borrowed terms to replace

Names are fine. Here a borrowed term did work that PM or E8 has to do. The operation that takes its place is named, and what is left of the borrowed one is in the last column.

| Borrowed | In its place | Left |
| --- | --- | --- |
| A pion couples to the axial current with one over two decay constants | `E8Transitions.WallTurn`: the pair is a turn of the hold of a quark. A hop reads its slope by the spin (`slope`), and with one half (`half`) | That the pair is such a turn. The price of a slope is the decay constant |
| Decay constants | `OnePlace.at_rest`: the chance that both parts are at one place | That the counts `1890` and `1593` are this chance. Take the pair from the total, as `HadronAction.PriceOut` does for three |
| The loop of a triangle for π⁰ to light | `PairToLight.width_is`: filled waves that go from one wall to the other, by count (`E8Transitions.OneWay.flow`). The same width, number for number | That the pair is a turn of the hold |
| Form factor of the kaon, set to one | `OnePlace.second_order`: what the rest of the whole has in common before and after. It is one but for a second order | The size of the second order, for an s and a u |
| Inner and outer corrections by light | The outer part for one electron by waves (`NeutronLight`) | **Still published numbers**: `NeutronContinuum.deltaRV`, `ChargedCurrentRate.deltaPi`, `deltaK` |
