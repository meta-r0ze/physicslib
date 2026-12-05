import PMConstants.OnShell
import PMConstants.StableReadout

/-!
# At what scale a record's mass is read

One upstream rule, two cases. A read is taken at the mass of the mode that executes it, with no
matching log (`PMConstants.ReadScale.matching_log_zero_iff`, `exact_read_on_shell`). A persistent
normal mode has a frame-independent scale equal to its rest value (`PMConstants.OnShell.scale_at_rest`).

* `persistent_record_read_at_rest`: an isolated persistent record (a charged lepton) is read at its
  rest frequency: on shell.
* `running_count_read_at_own_mass`: a count that runs in log-scale with a nonzero slope returns the
  same value only at its own mass. So a colour-record count, which is not an isolated persistent mode
  (colour isolation premise), is read at `μ = m`.

Row assignment (comparison convention for `tools/e8p`, not a premise of any row):

| Row | Read | Why |
| --- | --- | --- |
| e, mu, tau | on shell | isolated persistent records |
| c, b | at `μ = m` | colour-record counts run through the payload |
| t | on shell | the budget level is the link budget (zero reserve), not a colour count |
| u, d, s | through a composite | `μ = m` is outside the range where a single-quark read is defined |

`colour_count_read_at_own_mass`: a colour-record count is read through the payload, the same read
as the colour coupling, so it runs at a nonzero multiple of colour's slope `b₀/2π`; colour never stops
running (`PMConstants.StableReadout.colour_never_stationary`), so the count is read at its own mass.
[Reading: the count's log-scale rate is a nonzero multiple of colour's.] The top row is the link
budget (`Corrections.linkBudget`, a function of the reference alone): it carries no colour running,
so it is read like a persistent record, on shell. [Reading: the budget level is read on the link;
it rests on the `ZeroReserveIdentification` model premise.] No measured value enters here.
-/

noncomputable section
namespace PMFermionConstants.ReadoutScale

/-- **An isolated persistent record is read at rest.** Any frame-independent scale of an on-shell
mode equals its rest value. -/
theorem persistent_record_read_at_rest (σ : ℝ × ℝ → ℝ)
    (hσ : ∀ η p, σ (PMConstants.OnShell.boost η p) = σ p) (ω k m : ℝ) (hm : 0 < m) (hω : 0 < ω)
    (hshell : ω ^ 2 - k ^ 2 = m ^ 2) : σ (ω, k) = σ (m, 0) :=
  PMConstants.OnShell.scale_at_rest σ hσ ω k m hm hω hshell

/-- **A running count is read at its own mass.** If the count `f` runs in `log μ` with nonzero
slope `s`, the read at `μ` returns the value at `m` exactly when `μ = m`. -/
theorem running_count_read_at_own_mass (f : ℝ → ℝ) (s : ℝ) (hs : s ≠ 0)
    (hf : ∀ ℓ, HasDerivAt f s ℓ) (μ m : ℝ) (hμ : 0 < μ) (hm : 0 < m) :
    f (Real.log μ) = f (Real.log m) ↔ μ = m :=
  PMConstants.ReadScale.exact_read_iff_same_scale f s hs hf μ m hμ hm

/-- **A colour-record count is read at its own mass.** If the count runs at a nonzero multiple `k`
of colour's slope, it is read at `μ = m`: colour never stops running. -/
theorem colour_count_read_at_own_mass (nf : ℕ) (k : ℝ) (hk : k ≠ 0) (f : ℝ → ℝ)
    (hf : ∀ ℓ, HasDerivAt f (k * ((PMAction.RunningCoefficients.b0 3 nf 0 : ℝ) / (2 * Real.pi))) ℓ)
    (μ m : ℝ) (hμ : 0 < μ) (hm : 0 < m) :
    f (Real.log μ) = f (Real.log m) ↔ μ = m := by
  have hb : (PMAction.RunningCoefficients.b0 3 nf 0 : ℝ) ≠ 0 := by
    exact_mod_cast PMConstants.StableReadout.colour_never_stationary nf
  exact running_count_read_at_own_mass f _ (mul_ne_zero hk (div_ne_zero hb (by positivity))) hf μ m hμ hm

end PMFermionConstants.ReadoutScale
