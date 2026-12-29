# PMCosmology — overview

The arithmetic is proved. Each reading of a number as an amount of matter is a premise
([SCOPE](../../SCOPE.md#cosmology)).

| Result | Theorem | Status |
| --- | --- | --- |
| Dark count `248/48 = 31/6` | `Composition.darkRatio_eq` | Exact count. The reading as dark to ordinary matter is open. |
| Count without the active labels, `25/6` | `Composition.dark_count_check` | Exact. The choice between `31/6` and `25/6` is open. |
| Corrected dark count, `5.3775–5.3776` | `Composition.omegaRatio_bounds` | The correction `1 − χ/Δ + α` is assigned. |
| Ordinary matter is `6/37` of all matter | `Composition.baryon_fraction_of_cold_matter` | Follows from `31/6`. |
| Ordinary matter is `3/37` of the budget at equality | `Composition.baryon_fraction_at_equality` | Follows from `31/6`. |
| Matter overtakes light at `1 + z = ρ_m/ρ_r` | `Composition.equality_redshift` | Derived from the two thinning rates. |
| `z_eq = 1075π` | `Composition.z_eq_bounds` | Assigned. e8p shows it and does not score it. |
| Baryon excess `J/(16168π)` | `Primordial.baryon_ratio_reduced`, `baryon_windows` | Adopted formula. The matrix `J` gives `5.93×10⁻¹⁰`. The older geometric `J` gives `6.07×10⁻¹⁰`. |
| A kept baryon count never changes | `Primordial.conserved_baryon` | Derived. CP violation alone makes no excess. |

## What an observer sees

Parked until the libraries of PM on E8 are done ([TODO](TODO.md), item 4). The laws of growth that these modules read are in [E8Transitions](../E8Transitions/OVERVIEW.md#part-2-distances), on premises.

| Module | What it has |
| --- | --- |
| `LoadCurve` | Rate times age against slowing, as one curve with no free number. `e8p --growth` prints it |
| `Brightness`, `LoadedLight` | How bright a far light looks, with no load and with matter on the way |
| `Ruler`, `SeenByAtoms` | One length seen along and across, with things that move apart, and with a free share that falls |
| `OnePlace` | Things that keep their steps in an even sky started at one place |
| `Shares` | Which part of the budget wins as space grows |

## Against the data

Modules that are not in the table above are in E8Transitions or E8Action.

**The growth does not fit.** There are two kinds of test.

*Numbers that others fitted, with models that have dark energy* (`e8p --growth`). The slowing of the supernovae is below the range by `21` of its errors. This is an error of a fit with another model, and not a test of E8. A sky as flat as measured asks for the rate times the age `2/3` (`LoadCurve.flat_age`), and the measured value is near `0.95`.

*The measured distances themselves* (`tools/supernova_test.py`). A lower number is a better fit.

| | Supernovae, 1580 | Ruler of the galaxies, 13 | The same with no length, 6 |
| --- | --- | --- | --- |
| Standard model, one free number | `1386` | `11` | `6` |
| E8, empty sky | `1435` | `585` | `135` |
| E8, even matter, best amount | `1435`, with no matter | `232`, with `0.20` | `135`, with no matter |
| E8, best of every sky in which matter only pulls | `1418.5` | not done | not done |

* **For the supernovae the standard model is better by `48` with no matter or with even matter, and by `32` for the best arrangement that is allowed.** Matter helps by `16` at most, and not enough (`LoadedLight.never_up`, `falls_after`).
  * The best is the lowest value of the whole class: a knot at each measured shift, and each place of the widest `D`. An earlier value here, `1429`, was too high. It had `41` knots and did not let `D` fall.
  * **How sure is it?** The root of `32` is not a number of errors, since the two are not nested. So skies were made from the best allowed curve with the measured errors, and both were fitted. The gap was as large as the measured one in none of `1000`. It lies about `6` widths from their mean. With no matter it is about `7`.
  * **Taken alone the best curve is not a bad fit**: `1418` for `1580` numbers. The standard model is a much better one. This rests on the errors that the survey gives.
  * A drift of the brightness of the sources with age, by about a tenth of a magnitude, would remove the gap. If there is such a drift is disputed.
* **The ruler is the harder test, and it does not depend on what the ruler is.** The last column compares the ruler along and across at one shift. Its length drops out (`Ruler.length_drops_out`), also if it is not one length for all time. No brightness is used. With even matter E8 allows no less than `(K² − 1)/2` (`empty_ratio`, `matter_raises`). All six measured values are below this, by `1` to `8` errors.

**Where the misfit comes from.** The curve has no push because of `Horizon.no_even_push`. **That theorem is for a field at rest.** It says nothing on a change that is the same at all places and goes on in time (`Horizon.even_load_free`, `MovingPull.even_wave_free`). `EvenSky` has the law of such a change:

| A tick counts | Then the even sky obeys | Against the data |
| --- | --- | --- |
| Volume (`CountedEvents`). A cell keeps its number of events | `3H² = ρ + Λ` on flat slices, with `Λ` the kept bill (`EvenSky.volume_count`) | This is the law of the first row of the table above. It fits |
| Lines (`LoadedHop`). Rest needs one free site and a hop two | `3H² = ρ + C/a²`. No push (`line_count`) | With no matter these are the flat slices with even growth, `1491` and `194`. It does not fit |
| Nothing. Nodes move apart in a space that does not change (`OneLaw`) | `3H² = ρ + 3E/x²` | The other rows. It does not fit |

* The growth speeds up exactly if a tick counts more than lines (`EvenSky.pushes_iff`).
* A push that is even in time and the push of a field at rest are one thing in two sets of names (`same_push`). A full site at `1/h` belongs to the names that stand still.
* **So the claim "nothing pushes an even sky" was too wide.** It holds for fields at rest, for motion, and for a tick that counts lines.
* **This is no prediction of the push.** Its amount is a part of the start, as the amount of matter is. And the count is not derived: two readings of this library differ on it. `CountedEvents` was chosen for gravity near a mass, and `LoadedHop` for the bend of light. The sky was used for neither, and it is a test between them.
* **A weak point that is gone** (`EvenSky.lasts`, `far_enough`, `FreeShare`). If light goes at the free share of a site, and each refresh keeps a free service, the stretch is below `5.2` in all time. The measured distances need `3.33`, and then a site has `6` of its `688` services left at most today. Light that is older than `5.2` is seen. But the share is a chance, and then a refresh can be full and there is no such top.

**What an observer made of atoms sees** (`SeenByAtoms`), for a share that falls alike:

| Question | Answer | Theorem |
| --- | --- | --- |
| How does the line of an atom go with the share? | As `f²/(f + m/4)`. This is `f` for a light record. The part that differs is small only by what is measured: free fall limits `m` | `level_form`, `shift`, `shift_light`, `two_kinds` |
| What happens to light on the way? | Its turn from place to place and its units are kept, exactly, for each history of the share. A changing share is only another count of time for it | `light_goes`, `units_kept` |
| What is along over across? | `Δz/Δθ = H ∫ dK/H`. The size and the price of light drop out | `along`, `ratio_is` |
| With the law of lines and no load | `K log K`, with no free number | `lines_ratio` |
| With kept matter and light too, or any growth that only slows | Never below `K log K`. And no source is farther than in the coasting sky | `bound`, `kept_loads`, `distance_bound` |

Against the six ratios of DESI DR2 (`tools/seen_by_atoms.py`): `K log K` has `37`, the best of lines with matter and light `26`, and the best curve of any shape that obeys the bound `9`. So the ratios are against the law of lines, and by themselves not against each sky that only slows. The `1580` supernovae are: the best of **all** skies that only slow has `1490`, as the coasting one, and the law with a push has `1386`. **If the places stay and the share falls alike, the growth has to speed up, whatever its law is.**

**What others have guessed, against the rules of E8:**

| Guess | On E8 | Why |
| --- | --- | --- |
| Atoms shrink, and masses grow (Wetterich) | **In part.** On the two conditions above it gives what is seen. The price of the links has to follow, and nothing on E8 is known that drives it | `OneShare`, `FreeShare` |
| `Λ` wanders by one over the root of the volume (causal sets) | **Does not hold** | It needs a count of events that scatters. A lattice has a fixed count in each region. What is left of the bill is kept (`EvenSky.bill_kept`), so it does not wander |
| The gap between the count on a surface and in the bulk drives the growth (Padmanabhan) | **Adds nothing** | It is the usual law in other words, with `Λ` put in. A site of E8 has its own capacity, so the native count is that of the volume |
| Distance is minus the logarithm of shared information (Cao, Carroll, Michalakis) | **In part**, by number | In the full lower waves of matter it grows along a line far beyond the size of a record, so it is a ruler of matter. For light records it goes as the logarithm of the distance |
| Clocks in voids and in walls run apart (timescape) | **Not tested** | A load at rest gives depths of `10⁻⁶` to `10⁻³`, far too small. It would need the share to fall at different rates in different places |
| Even coasting (`R_h = ct`) | **It is what E8 gives with the count of lines** | `EvenSky.line_count` with no matter. The measured ruler is against it |
