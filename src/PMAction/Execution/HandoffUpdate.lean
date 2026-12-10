import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PMSubstrate.ClockScale

/-!
# The whole's record from the joint update

A composite with an open channel (a decaying parent) runs one joint update per tick on the parent
and the channel. Per tick the update keeps amplitude `a` on the parent and hands `b` to a fresh
channel slot, and it is an isometry: `|a|^2 + |b|^2 = 1` (`Split`). Handed amplitude does not come
back: each tick writes a new slot.

* `weight_conserved`: after `n` ticks the parent's weight plus the weights handed off is `1`.
* `parent_weight`: the parent's weight is `|a|^(2n)`.
* `whole_survival`: with `|a|^2 = exp(-c)` the parent's weight after `n` ticks is `exp(-c n)`, the
  decay law's survival at cost `c` per tick (Decay `DecayLaw.ticks_exact`).
* `ofCost`: for every cost `c >= 0` there is such a split, `a = exp(-c/2)`,
  `b = sqrt(1 - exp(-c))`; `ofWidth`: the cost of a width `Gamma` at the physical tick,
  `c = Gamma / Delta` (`ofWidth_survival`).
* `closed`: with no open channel (`b = 0`) the whole keeps its weight (`closed_persists`). The
  proton is this case; the neutron is `ofWidth` with its beta width (Hadrons Decay `NeutronContinuum`).

* `open_channel_drains`: with `b ≠ 0` the whole's weight falls every tick with the parts unchanged,
  so an open channel is a coordinate of the whole (Decay `MuonTransition.open_channel_not_persists`
  reads the same fact as a Margin failure). Each tick's handoff lands on a fresh slot, one registered
  event per tick (`PersistenceMechanics.TickRegistration.channel_events`).

So the whole's record is the parent component of the joint update: it carries the composite's
phase while its weight falls as the survival law, and the handed-off slots are the products' start.
The cost `c` itself is the channel's (Decay `MuonDecay.tickCost` for the muon).
-/

noncomputable section
namespace PMAction.Execution.HandoffUpdate

/-- One tick of the joint update: the parent keeps `a`, hands `b` to a fresh channel slot. -/
structure Split where
  a : ℂ
  b : ℂ
  isometry : Complex.normSq a + Complex.normSq b = 1

namespace Split
variable (s : Split)

/-- The parent's amplitude after `n` ticks. -/
def parent (n : ℕ) : ℂ := s.a ^ n

/-- The amplitude handed off at tick `k`. -/
def handed (k : ℕ) : ℂ := s.b * s.a ^ k

theorem parent_weight (n : ℕ) : Complex.normSq (s.parent n) = Complex.normSq s.a ^ n := by
  simp only [parent, map_pow]

/-- **The joint update conserves weight**: parent plus everything handed off is `1`. -/
theorem weight_conserved (n : ℕ) :
    Complex.normSq (s.parent n) + ∑ k ∈ Finset.range n, Complex.normSq (s.handed k) = 1 := by
  induction n with
  | zero => simp [parent]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : Complex.normSq (s.parent (n + 1)) =
        Complex.normSq s.a * Complex.normSq (s.parent n) := by
      simp only [parent, map_pow]
      ring
    have h2 : Complex.normSq (s.handed n) = Complex.normSq s.b * Complex.normSq (s.parent n) := by
      simp only [handed, parent, map_mul, map_pow]
    rw [h1, h2]
    linear_combination ih + Complex.normSq (s.parent n) * s.isometry

/-- **The whole's weight is the survival law**: with `|a|^2 = exp(-c)`, `exp(-c n)` after `n` ticks. -/
theorem whole_survival {c : ℝ} (hc : Complex.normSq s.a = Real.exp (-c)) (n : ℕ) :
    Complex.normSq (s.parent n) = Real.exp (-(c * n)) := by
  rw [parent_weight, hc, ← Real.exp_nat_mul]
  congr 1
  ring

/-- **The open channel sits in the whole.** With a nonzero handoff `b` (and a nonzero parent
amplitude) the whole's weight falls every tick, while nothing in the parts changes: the channel is
the whole's coordinate, not a line's or the binding's. -/
theorem open_channel_drains (ha : s.a ≠ 0) (hb : s.b ≠ 0) (n : ℕ) :
    Complex.normSq (s.parent (n + 1)) < Complex.normSq (s.parent n) := by
  have hb' : 0 < Complex.normSq s.b := Complex.normSq_pos.2 hb
  have hp : 0 < Complex.normSq (s.parent n) := by
    rw [parent_weight]; exact pow_pos (Complex.normSq_pos.2 ha) n
  have h1 : Complex.normSq (s.parent (n + 1)) = Complex.normSq s.a * Complex.normSq (s.parent n) := by
    simp only [parent, map_pow]; ring
  rw [h1]
  have := s.isometry
  nlinarith

end Split

/-- The split of a channel with cost `c >= 0` per tick. -/
def ofCost (c : ℝ) (hc : 0 ≤ c) : Split where
  a := (Real.exp (-c / 2) : ℂ)
  b := (Real.sqrt (1 - Real.exp (-c)) : ℂ)
  isometry := by
    have he : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith),
      ← Real.exp_add]
    ring_nf

theorem ofCost_survival (c : ℝ) (hc : 0 ≤ c) :
    Complex.normSq (ofCost c hc).a = Real.exp (-c) := by
  show Complex.normSq (Real.exp (-c / 2) : ℂ) = Real.exp (-c)
  rw [Complex.normSq_ofReal, ← Real.exp_add]
  ring_nf

/-- The split of a channel of width `Γ` (electron units) at the physical tick. -/
def ofWidth (Γ : ℝ) (hΓ : 0 ≤ Γ) : Split :=
  ofCost (Γ * PMSubstrate.ClockScale.recordTick.electronUnits)
    (mul_nonneg hΓ PMSubstrate.ClockScale.recordTick.positive.le)

/-- **A whole with width `Γ` survives `n` ticks with weight `exp(-Γ n/Delta)`.** -/
theorem ofWidth_survival (Γ : ℝ) (hΓ : 0 ≤ Γ) (n : ℕ) :
    Complex.normSq ((ofWidth Γ hΓ).parent n) =
      Real.exp (-(Γ * PMSubstrate.ClockScale.recordTick.electronUnits * n)) :=
  Split.whole_survival _ (ofCost_survival _ _) n

/-- No open channel: the parent keeps everything. -/
def closed : Split where
  a := 1
  b := 0
  isometry := by simp

/-- **A whole with no open channel persists** with its full weight. -/
theorem closed_persists (n : ℕ) : Complex.normSq (closed.parent n) = 1 := by
  simp [Split.parent, closed]

end PMAction.Execution.HandoffUpdate
