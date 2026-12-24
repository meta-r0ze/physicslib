import ParticleConstants.RowRecord
import ParticleSubstrate.Timeline
import E8Action.WallDispersion

/-!
# Where each unit comes from

| Unit | Where it enters | Kind |
| --- | --- | --- |
| Light and heavy differ by `1` | the strength of the wall hop in the coin, `DomainWallSpectrum.hop`. `difference_is_hop`: with the strength `y` it is `y` | supplied: the walk is written with `y = 1` |
| Row of the electron, `1` | the first term of `RowTemplate.leptonProvision`, `UnitSubsumption.ElectronIsMarginFloor` | named reading |
| Unit taken from higher rows | `RowTemplate.row`, `UnitSubsumption.ConfigurationImpliesExistence` | named reading, the same unit as the electron's row by definition |
| One repair | `RootRepairRule.electron_one_event`, `PersistenceClosures.one_repair`: the least positive count | derived, a count |
| One registered event | `PersistenceMechanics.TickRegistration`: a distinct pair of type and landing | a count |
| Electron unit of time | `OccupancyCost.cost_oneEvent`, `ClockScale.mass_reading_iff`: one radian for each refresh is one event | convention |

**What is the same.** The electron's row and the unit taken from the higher rows are one definition. One radian for each refresh is one event, by convention. The light and heavy phase is one radian for each refresh
(`Timeline.beat_per_refresh`), if the hop has the strength one.

**What is not the same.**
* `not_the_row`: read as a gap of the walk, the row needs a coin. The difference of light and heavy does not. So they are two readings that agree in number at two coins.
* `heavy_is_no_reference`: the reference has no energy at rest, and the heavy state has at least one. So the heavy state is not the reference, and it does not do its work. No module books the heavy state.

**What a second state would cost.** `second_state_bill`: a record with the weight `q` in the heavy state has the mean energy `g + q`. `two_lines_bill`: two separate records have `2g + 1`. At the electron's coin the row `1` would become `1 + q`, or `3`. So
the clock of `RelativeClock` is not free. The ceiling of a line, `π Δ`, is far away. The bill is the change.
-/

noncomputable section
namespace ParticleConstants.UnitSources
open E8Action ParticleSubstrate ParticleSubstrate.FixedWalk ParticleSubstrate.WilsonRoots

/-- **The difference is the strength of the hop.** -/
theorem difference_is_hop (δ : ℝ) {y : ℝ} (hy : 0 < y) : √(WallDispersion.heavyGapSq δ y) - √(WallDispersion.lightGapSq δ y) = y := by
  obtain ⟨p, s, h, l⟩ := WallDispersion.branch_gap_squares δ y hy.ne'
  have a := Real.sq_sqrt h.le
  have b := Real.sq_sqrt l
  have m : √(WallDispersion.heavyGapSq δ y) * √(WallDispersion.lightGapSq δ y) = δ ^ 2 := by
    rw [← Real.sqrt_mul h.le, p, show δ ^ 4 = (δ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg δ)]
  have le : √(WallDispersion.lightGapSq δ y) ≤ √(WallDispersion.heavyGapSq δ y) := by
    refine Real.sqrt_le_sqrt ?_
    unfold WallDispersion.lightGapSq WallDispersion.heavyGapSq WallDispersion.rhoM WallDispersion.rhoP
    have : 0 ≤ WallDispersion.rr δ y := Real.sqrt_nonneg _
    linarith
  refine (pow_left_inj₀ (sub_nonneg.2 le) hy.le two_ne_zero).1 ?_
  linear_combination a + b - 2 * m + s

/-- **The row needs a coin and the difference does not.** -/
theorem not_the_row : RowTemplate.leptonProvision 0 = 1 ∧ (∀ m0 : ℝ, DetuningGap.lightGap (fixedWilsonPoint - m0) = 1 ↔ m0 = 1 ∨ m0 = 1 + 2 * √2) ∧
    ∀ δ : ℝ, Execution.MovingRecord.lightEnergy 0 (DetuningGap.lightGap δ + 1) - Execution.MovingRecord.lightEnergy 0 (DetuningGap.lightGap δ) = 1 :=
  ⟨by simp [RowTemplate.leptonProvision], fun m0 => ElectronCoin.unit_gap_iff m0, RelativeClock.pair_at_rest⟩

/-- **The heavy state is not the reference.** -/
theorem heavy_is_no_reference (δ : ℝ) : 1 ≤ Execution.MovingRecord.lightEnergy 0 (DetuningGap.lightGap δ + 1) := by
  have g := (DetuningGap.gap_le δ).1
  unfold Execution.MovingRecord.lightEnergy
  exact Real.one_le_sqrt.2 (by nlinarith)

/-- **One record with a second state.** `p` and `q` are the weights. -/
theorem second_state_bill (g : ℝ) {p q : ℝ} (h : p + q = 1) : p * g + q * (g + 1) = g + q := by linear_combination g * h

/-- **Two records.** -/
theorem two_lines_bill (g : ℝ) : g + (g + 1) = 2 * g + 1 := by ring

end ParticleConstants.UnitSources
