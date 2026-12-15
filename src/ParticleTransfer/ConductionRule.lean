import ParticleTransfer.HalfTurnAperture
import ParticleTransfer.TransferGraph
import ParticleTransfer.CKM
import ParticleTransfer.PMNS
import ParticleTransfer.VubSeriesPath

/-!
# One rule for the in-cycle transfer in both sectors

`TransferGraph`: the in-cycle transfer is boundary conduction. `HalfTurnAperture` (candidate, premises
there) gives each type-preserving channel the conductance `π/N` of the half-turn aperture:
`N = 14` for quarks, `10` for leptons (`in_cycle_quark`, `in_cycle_lepton`).

How a conductance becomes a mixing observable is the rule the node crossings already use:
* a quark coupling is the admittance between the two generations, and that admittance is the mixing
  amplitude itself (`KronSeries`: the reduced coupling is the series admittance, no further function
  applied);
* a lepton-axis coupling is a conductance read as a probability (`E8Transfer.NodeElimination.one_leg`,
  Landauer).

Applied to the in-cycle share with no sine: `quark_rule`, `s₁₂ = π/14` (`= CKM.s12`), and
`lepton_rule`, `sin²θ₁₂ = π/10`.

`PMNS.sineSquared 0` is this share (`lepton_rule`). The finite-rotation reading `sin(π/N)` (which
gave the earlier solar form `sin(π/10) = 1/(2φ) = 0.3090`) is retired: on the quark side it gives
`sin(π/14) = 0.22252`, several sigma below `|V_us|`, while `π/14 = 0.22440` fits
(`E8PConstants.CandidateTests.quark_share_fits`, `rotation_excluded`). One rule for both sectors
then fixes `sin²θ₁₂ = π/10 = 0.3142` (JUNO first data `0.3092 ± 0.0087`, `+0.6σ`).

**One readout for both sectors (`readout`).** Every mixing input that is a path conductance `G` is
read the same way within a sector: a colour (off-axis) transfer has amplitude `G`, a lepton-axis
transfer has probability `G`, so amplitude `√G`. The rule fixes four entries from their paths:
`readout_quark_12` (in-cycle share, `π/14`), `readout_lepton_12` (`π/10`), `readout_quark_13` (two
node legs and the boundary in series, `VubSeriesPath`), `readout_lepton_13` (three one-leg channels in
parallel, `3α`). The split does not follow the node's leg count: the quark 13 path has two legs and
the lepton 13 path one, yet both read `G` directly. Candidate (`passages`, `readout_sq_passages`):
the readout is the number of records the event moves across the interface, each with probability
`G`. A lepton record is its own owner (one passage); a colour record runs inside a composite that
owns its closing path (two passages: runner and owner). Candidates tested for the split (2026-12-08), kept here as working notes. The data force it
(all-amplitude gives `sin²θ₁₂ = 0.099`, all-probability `|V_us| = 0.474`). It cannot be a channel
property (both sectors share the eight spinor channels), nor the node's leg count (the Kron series
rule gives `π/28`; the quark and lepton 13 paths have different leg counts yet each reads `G`
directly), nor the time-orientation count (the electron closes on both orientations, as d does), nor
a colour flip by the refresh (the refresh is the doublet sign on every axis). A gap-regime reading
needs a neutrino spectrum; GST (`|V_us| = √(m_d/m_s)`) moves the square into `m_d/m_s = (π/14)²`
without explaining it. The count itself is derived above, in
`HadronSubstrate.EventPassages.eventPassages_eq_passages` (colour neutrality); the owner's
passage has the runner's `G` by Closure (`EventPassages.event_probability`).

Premises: Closure's equal share and PM-4's interface-limited conduction across the unit boundary
(`HalfTurnAperture`, both cited readings; `in_cycle_share`). Open: that the quark/lepton
amplitude-versus-probability split of the node crossings applies to the in-cycle transfer. The
node rule splits by leg count (`NodeElimination`); the in-cycle transfer has no node, so the split
would have to come from the axis: a lepton-axis state passes through the reference's own conductor
(Landauer: probability), a colour state couples to its partner through a link admittance
(`KronSeries`: amplitude).
-/

noncomputable section
namespace ParticleTransfer.ConductionRule

/-- The in-cycle channel share for `N` channels. -/
def share (N : ℕ) : ℝ := Real.pi / N

/-- **Quark rule: the share is the mixing amplitude, `s₁₂ = π/14`.** -/
theorem quark_rule : share 14 = CKM.s12 := by
  unfold share CKM.s12; norm_num

/-- **Lepton rule: the share is the mixing probability, `sin²θ₁₂ = π/10`.** -/
theorem lepton_rule : share 10 = PMNS.sineSquared 0 := by
  unfold share; norm_num [PMNS.sineSquared]

/-- **The sector readout.** A path conductance `G` as a mixing amplitude: `G` itself for a colour
(off-axis) transfer, `√G` for a lepton-axis transfer (whose probability is `G`). -/
noncomputable def readout (onAxis : Bool) (G : ℝ) : ℝ := if onAxis then Real.sqrt G else G

theorem readout_quark_12 : readout false (share 14) = CKM.s12 := by
  simp [readout, quark_rule]

theorem readout_lepton_12 : readout true (share 10) = PMNS.sine 0 := by
  simp only [readout, ↓reduceIte]
  rw [lepton_rule]; rfl

theorem readout_quark_13 :
    readout false (VubSeriesPath.seriesAdmittance
      [E8Substrate.geometricIndex, E8Substrate.geometricIndex, Real.pi]) = CKM.s13 := by
  simp only [readout, Bool.false_eq_true, ↓reduceIte]
  exact VubSeriesPath.vub_is_path

/-- Three one-leg channels in parallel, each of admittance `α = 1/Z`. -/
theorem parallel_three :
    (∑ _i : Fin 3, 1 / E8Substrate.geometricIndex) = PMNS.sineSquared 2 := by
  simp [PMNS.sineSquared, div_eq_mul_inv]

theorem readout_lepton_13 :
    readout true (∑ _i : Fin 3, 1 / E8Substrate.geometricIndex) = PMNS.sine 2 := by
  simp only [readout, ↓reduceIte]
  rw [parallel_three]; rfl

/-- **Passages per event (candidate reading of the readout).** The records an event moves across
the interface: a lepton-axis record is its own owner, one passage; a colour record runs inside a
composite that owns its closing path (FC `BoundaryHolonomyOwnsPath`, `CoveringAtRest`: the runner
includes, the owner saves), so the event moves the runner and the owner, two passages. -/
def passages (onAxis : Bool) : ℕ := if onAxis then 1 else 2

/-- **The readout is the passage count.** With each passage of probability `G`, the event's
probability `G ^ passages` is the square of `readout`. -/
theorem readout_sq_passages (onAxis : Bool) {G : ℝ} (hG : 0 ≤ G) :
    readout onAxis G ^ 2 = G ^ passages onAxis := by
  cases onAxis
  · simp [readout, passages]
  · simp [readout, passages, Real.sq_sqrt hG]

end ParticleTransfer.ConductionRule
