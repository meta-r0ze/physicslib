# PMHadronConstants — open work

## Stage 2 (open)

- **EventPassages.** Reads composite colour-neutrality and ownership. Move it only after the composite predicates are expressed through an abstract owner interface or split off.
- **StrangeCarrier.** Reads meson occupancy (`MesonMasses`). Move the composite-free direction-register part first, or split its meson-mass touch.
- **TollGovernor.** Imports `Occupancy`, which imports `MesonMasses`. Move `Occupancy`'s composite-free part first.
- **SpinFlavor.** Imports `MesonMasses`; two theorems use `CompositeMasses`. Split those comparison theorems off.
- **StrongDressing.** Imports `CompositeMasses`; split the mass-dependent bounds or keep the coefficient in `PMHadrons`.
