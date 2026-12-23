import E8Constants.OnShell
import E8Constants.StableReadout
/-!
# At what scale a record's mass is read

One upstream rule, two cases. A read is taken at the mass of the mode that executes it, with no
matching log (`E8Constants.ReadScale.matching_log_zero_iff`, `exact_read_on_shell`). A persistent
normal mode has a frame-independent scale equal to its rest value (`E8Constants.OnShell.scale_at_rest`).

* `OnShell.scale_at_rest`: an isolated persistent record (a charged lepton) is read at its
  rest frequency: on shell.
* `ReadScale.exact_read_iff_same_scale`: a count that runs in log-scale with a nonzero slope returns the
  same value only at its own mass. So a colour-record count, which is not an isolated persistent mode
  (colour isolation premise), is read at `μ = m`.

Row assignment (comparison convention for `tools/e8p`, not a premise of any row):

| Row | Read | Why |
| --- | --- | --- |
| e, mu, tau | on shell | isolated persistent records |
| u, d, s, c, b | ratios at one common scale | colour counts run; their ratios persist |
| t | on shell | the budget level is the link budget (zero reserve), not a colour count |

`colour_count_read_at_own_mass`: a colour record is never read in isolation (colour isolation), only
through the colour channel, so its count is a function of colour's read. If that function is
injective (different colour reads give different counts), the count is read at its own mass: colour's
one-loop read moves at every scale (`E8Constants.StableReadout.colour_never_stationary`), so no other
scale returns the same count. No constant-slope assumption is needed. [Reading: the count is an
injective function of colour's read.] So a single colour count has no scale-free value: `m(m)` is
one choice among many. What persists is a ratio of two colour counts read at the same scale: every
colour count runs through the same channel, so the running factor cancels. [Reading: all colour
counts run by one common factor.] Colour rows are therefore compared as ratios at one common scale,
not one by one at their own masses. The top row is the link budget (`LinkBudget.linkBudget`, a function of the
reference alone): colour never reads it, because it decays before one colour read completes
(`TopReading.top_unread`), so it is read like a persistent record, on shell. No measured value enters here.
-/

noncomputable section
namespace ParticleConstants.ReadoutScale

/-- **A colour-record count is read at its own mass.** If the count is an injective function `g` of
colour's one-loop inverse coupling, it returns its own value only at `μ = m`: colour never stops
running. -/
theorem colour_count_read_at_own_mass (nf : ℕ) (inv0 μ0 : ℝ) (h0 : 0 < μ0) (g : ℝ → ℝ)
    (hg : Function.Injective g) (μ m : ℝ) (hμ : 0 < μ) (hm : 0 < m) :
    g (E8Constants.StableReadout.invRun inv0 (E8Action.RunningCoefficients.b0 3 nf 0) μ0 μ) =
        g (E8Constants.StableReadout.invRun inv0 (E8Action.RunningCoefficients.b0 3 nf 0) μ0 m) ↔
      μ = m := by
  constructor
  · intro h
    have h1 := hg h
    unfold E8Constants.StableReadout.invRun at h1
    have hb : (E8Action.RunningCoefficients.b0 3 nf 0 : ℝ) ≠ 0 := by
      exact_mod_cast E8Constants.StableReadout.colour_never_stationary nf
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hc : (E8Action.RunningCoefficients.b0 3 nf 0 : ℝ) / (2 * Real.pi) * Real.log (μ / μ0) =
        (E8Action.RunningCoefficients.b0 3 nf 0 : ℝ) / (2 * Real.pi) * Real.log (m / μ0) := by
      linarith
    have hl := mul_left_cancel₀ (div_ne_zero hb hpi.ne') hc
    have hq : μ / μ0 = m / μ0 :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos hμ h0)) (Set.mem_Ioi.mpr (div_pos hm h0)) hl
    exact (div_left_inj' h0.ne').mp hq
  · rintro rfl; rfl

end ParticleConstants.ReadoutScale
