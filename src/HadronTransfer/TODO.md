# HadronTransfer — open work

Results are in [OVERVIEW](OVERVIEW.md). Repo-wide named premises are in
[SCOPE](../../SCOPE.md#named-premises).

- **Two nucleons that overlap (first).** In this order:
  1. **How does the price fall with distance?** At one place six quarks cost more than two nucleons (`SpinFloor.included`), and the pairs add up as terms of one total (`HadronAction.SpinRate.rate_adds`). Two quarks of two nucleons exchange only where they meet. Find the bill for a part of the slots in common, and then how much is in common at a distance, from the orbit of a held nucleon. This gives how close two nucleons can get, and how many neighbours one can have.
  2. This waits on the total of one nucleon (HadronAction TODO, first item): the price of a link with colour. The price of a flip is not three lines (`HadronAction.ReturnRate`), so the bills of `Contact` and `SpinFloor` have to be done again with the price that the hop and the links give (HadronAction TODO, first item).
  Two things wait for it:
  * One pion. By number it can bind the pair with spins alike and not the other one, and only through the part that depends on direction. But the size of the binding follows from the closest distance: from `15` MeV to nothing between `0.40` and `0.55` fm. So this distance has to be derived. Do not choose it by the binding of the deuteron.
  * The nucleus. The cap of four links, the least of two links and the cubic block are assumptions in PMAtoms, and two of them do not agree (SCOPE, Nuclear coordination and Nuclear block geometry).
- **The pion vertex.** The strength at no momentum is `g_A` over the decay constant of the pion (`VertexStrength.strength`), so it waits on `g_A` ([HadronTransitions](../HadronTransitions/TODO.md)). By hand: `0.0769` against measured values from `0.075` to `0.077`. Derive the momentum dependence and the dressing of the axial step from the slots. Relate the charged and neutral radial weights with their own gaps.
- **Which mode of transfer it is.** Conduction, promotion or jump (`PersistenceMechanics.InformationTransfer`). The state between holds one more record than the two nucleons for a time. Say if this is what promotion means there.
- **Moving nucleons.** The nucleons stand still while the pion crosses. Let them take the momentum `k`.

## Borrowed terms to replace

Names are fine. Here a borrowed term did work that PM or E8 has to do. The operation that takes its place is named, and what is left of the borrowed one is in the last column.

| Borrowed | In its place | Left |
| --- | --- | --- |
| The coupling of a pion to a nucleon | The slope of the hold, read by the spin (`E8Transitions.WallTurn`). The same act as in the pion cloud | As in the table of HadronTransitions |
