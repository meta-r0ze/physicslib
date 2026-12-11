import PersistenceMechanics.Rates
import PMSubstrate.NetCost
import PMSubstrate.E8Values
import PersistenceMechanics.DecayChannel
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The exponential decay law from Paper I's survival law

`TODO` item 3 asks for the decay law from the dynamics, distinguishing exact finite
updates from a continuum limit. `Rates` proves consequences of a supplied exponential law.

**Exact on the tick lattice.** Paper I prices persistence per cycle: surviving a cycle of net cost
`c` has probability `exp(−β c)`, and survival factorizes over pillars and cycles
(`PersistenceMechanics.EventCount.survival_factorizes`).

* `ticks_exact`: with the same per-tick cost `c` on every tick (a time-homogeneous update),
  survival after `n` ticks is exactly `exp(−β c n)`. This is `PersistenceMechanics.Rates.survive Γ (n τ)` with
  `Γ = β c / τ` (`ticks_are_survive`). No limit is taken.
* `hazard_pos_iff`: the hazard is nonzero exactly when the open decay channel has positive cost
  (`c > 0`). A cost-free channel never decays, as in `deterministic_state_can_remain`.

**Continuum limit.** If instead a per-tick decay probability `Γ t / n` is compounded over `n`
ticks of total time `t`, survival tends to `exp(−Γ t)` as the tick shrinks (`compounded_limit`).
Exact geometric survival on finite ticks and the exponential law are therefore distinct
statements, related by this limit.

The tick `τ` is derived (`PMSubstrate.ClockScale.recordTick`). For the muon the per-tick cost is
`MuonDecay.tickCost` (full width times the tick; `lifetime_from_ticks`). Still inputs: time
homogeneity of the update, and the cost per tick of other channels.
-/

noncomputable section
namespace PMElementaryParticlesDecay.DecayLaw

open Filter Topology

/-- **Survival over `n` homogeneous ticks is exactly exponential.** -/
theorem ticks_exact (β c : ℝ) (n : ℕ) :
    ∏ _i : Fin n, Real.exp (-β * c) = Real.exp (-β * (c * n)) := by
  have h := (PersistenceMechanics.EventCount.survival_factorizes β (fun _ : Fin n => c)).symm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h]
  ring_nf

/-- The same survival as `PersistenceMechanics.Rates.survive` with rate `β c / τ` at time `n τ`. -/
theorem ticks_are_survive (β c τ : ℝ) (hτ : τ ≠ 0) (n : ℕ) :
    ∏ _i : Fin n, Real.exp (-β * c) = PersistenceMechanics.Rates.survive (β * c / τ) (n * τ) := by
  rw [ticks_exact, PersistenceMechanics.Rates.survive_eq]
  congr 1
  field_simp

/-- **The hazard is nonzero exactly when the channel costs something.** -/
theorem hazard_pos_iff (β c τ : ℝ) (hβ : 0 < β) (hτ : 0 < τ) :
    0 < β * c / τ ↔ 0 < c := by
  constructor
  · intro h
    have := (div_pos_iff_of_pos_right hτ).mp h
    exact (pos_iff_pos_of_mul_pos this).mp hβ
  · intro h
    positivity

/-- **The continuum limit of compounded per-tick decay.** -/
theorem compounded_limit (Γ t : ℝ) :
    Tendsto (fun n : ℕ => (1 - Γ * t / n) ^ n) atTop (𝓝 (PersistenceMechanics.Rates.survive Γ t)) := by
  have h := Real.tendsto_one_add_div_pow_exp (-Γ * t)
  rw [PersistenceMechanics.Rates.survive_eq]
  convert h using 2 with n
  ring

/-! ## Six-pillar channel rates and the legacy whole-period conversion

The channel rate prices a supplied per-slot model. Its physical lifetime is
`tick * (1/rate)`, with a supplied physical slot duration. Delta=43 proves a
count of root updates, not that this count is a duration in electron units.
The theorem below is the unchanged exponential identity for steps of
length Delta. Its use as a physical clock is the legacy kappa=1 candidate:
a step in this formula is a WHOLE 43-update block. That block is one clock period
(`PMSubstrate.ClockScale.periodTime`). It is not a single RingReceiver update.

The physical tick is ClockScale.recordTick (1/Delta electron time units,
`mass_reading_iff`); the legacy kappa = 1 block fails that reading. No physical calibration follows from this
exponential identity, and no existing numerical value is changed.
-/

/-- Legacy whole-block survival identity; not a theorem fixing the physical root tick. -/
theorem substrate_ticks (Γ : ℝ) (n : ℕ) :
    ∏ _i : Fin n, Real.exp (-1 * (Γ * (PMSubstrate.E8Values.Delta : ℝ))) =
      PersistenceMechanics.Rates.survive Γ (n * (PMSubstrate.E8Values.Delta : ℝ)) := by
  rw [ticks_exact, PersistenceMechanics.Rates.survive_eq]
  congr 1
  ring

/-- Determinism of an update alone does not give a nonzero decay hazard. -/
theorem deterministic_state_can_remain :
    ∃ update : Bool → Bool, (∀ x, update x = x) ∧ ∀ n, update^[n] true = true := by
  refine ⟨id, fun _ => rfl, ?_⟩
  intro n
  simp

/-- The per-slot hazard is exactly the six-pillar channel rate. -/
theorem rate_eq_pillars (β : ℝ) (c : PersistenceMechanics.Decay.DecayChannel) :
    PersistenceMechanics.Decay.rate β c =
      β * c.toll * c.capacity * c.map * c.protocol * c.governor * c.margin *
        Real.exp (-c.action) := rfl

/-- **The physical lifetime is the tick times the per-slot lifetime `1/rate`.** -/
theorem physicalLifetime_eq_tick_mul (tick β : ℝ)
    (c : PersistenceMechanics.Decay.DecayChannel)
    (h : 0 < PersistenceMechanics.Decay.rate β c) :
    PersistenceMechanics.Decay.physicalLifetime tick β c h =
      tick * PersistenceMechanics.Decay.lifetime β c h := rfl

end PMElementaryParticlesDecay.DecayLaw
