import E8Constants.Values

/-!
# The t row's reserve against the measured top mass (comparison leaf)

The t row is at the budget level: `m_t = y v/√2`, with `y` the transmission amplitude of the
interface (FC `MassInterface.coupling_bounds`: `y = 1` exactly when the interface is matched).
`v` is the E8 VEV (`E8Constants.Values.vev_bounds`). Against the measured top mass
172.57(29) GeV (PDG; ATLAS + CMS 172.52(33)):

* `zero_reserve_excluded`: `y = 1` (the retired zero reserve; the B-only reservation
  policy `ColourRecord.reserved` for an unread record) gives `v/√2 = 174.10`, more than `5σ` high.
* `three_cells_fit`: a reserve of three of the `D × Δ = 172` grid cells, `y² = 169/172`, gives
  `172.578`, inside `1σ`. A candidate reading, not adopted (FC TODO).
-/

noncomputable section
namespace E8PConstants.TopReserve
open E8Constants.Values

/-- The E8 budget level `v/√2` in GeV. -/
def budget : ℝ := E8Constants.ElectroweakE8.vev E8Substrate.causalCoupling electronGeV / Real.sqrt 2

/-- **Zero reserve is excluded**: the budget is more than five standard deviations above 172.57(29). -/
theorem zero_reserve_excluded : (172.57 : ℝ) + 5 * 0.29 < budget := by
  have hv := vev_bounds
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hs : Real.sqrt 2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold budget
  rw [lt_div_iff₀ hs0]
  nlinarith [hv.1]

/-- **Three reflected cells fit**: `y² = 169/172` puts the row inside one standard deviation. -/
theorem three_cells_fit :
    |E8Constants.ElectroweakE8.vev E8Substrate.causalCoupling electronGeV * 13 / Real.sqrt 344 - 172.57| < 0.29 := by
  have hv := vev_bounds
  have hq : 0 < Real.sqrt 344 := by positivity
  have hl : (18.5472 : ℝ) < Real.sqrt 344 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hu : Real.sqrt 344 < 18.5473 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : (172.28 : ℝ) < E8Constants.ElectroweakE8.vev E8Substrate.causalCoupling electronGeV * 13 / Real.sqrt 344 := by
    rw [lt_div_iff₀ hq]; nlinarith [hv.1]
  have h2 : E8Constants.ElectroweakE8.vev E8Substrate.causalCoupling electronGeV * 13 / Real.sqrt 344 < 172.86 := by
    rw [div_lt_iff₀ hq]; nlinarith [hv.2]
  rw [abs_sub_lt_iff]
  constructor <;> linarith

end E8PConstants.TopReserve
