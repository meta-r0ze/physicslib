import PersistenceMechanics.Execution.CompletedWord
import ParticleSubstrate.TollBooking
import ParticleSubstrate.ElectronAudit
import ParticleSubstrate.RelativeClock

/-!
# From a slot to the electron: one timeline

| Level | What happens | How often |
| --- | --- | --- |
| slot = tick | one root event at most (`E8Action.ClockRing`), one hop at most of a forward message (`E8Transitions.Space.one_hop`) | 43 in a refresh |
| pass | the 24 roots and the coin, each one registered occurrence | at most once in a refresh (`passes_fit`) |
| update of the walk | a completed pass (`CompletedWord.round_word`) | once for each pass |
| phase | booked for each update | one event is one radian for each refresh (`OccupancyCost.massEvents`, a convention) |

**Factors and registrations.**
* `passes_fit`, `passes_fit_with_reference`: if each factor is registered, a refresh has room for one pass and not for two, with or without the four reads of the reference. `too_many`: a pass at each tick
  asks for 1075 of 43.
* `PersistenceMechanics.TickRegistration` merges steps of one type and one landing only. The 24 roots have 24 addresses. So a pass in one tick is only possible if its factors are not registered, as parts of one
  coherent step. `PassReach` tests this by reach: a pass at the argument `1/43` moves an amplitude by more than one hop, in each order of the roots. So with a strict limit of one hop for an amplitude a pass is not one tick, registered or not. The pulse of E8 has no such limit (`E8Transitions.Reach.edge`).
* `RefreshCost.serialTick` at `recordTick` has a pass at each tick. It is the second reading. `TollBooking.ordered_count` is the first. **Both are in the repo, and they are two different operators.** One pass with the
  argument `1` is not 43 passes with the argument `1/43`. At the coin `1` the first gives the rest phase `0.8612` for each refresh and the second `0.9999` (`tools/serial_curvature.py`).

**An update and a hop.** The first row reads one update of a record as one hop of space at most. `HopsPerUpdate` keeps the two apart: `ρ` hops of light in an update. The row is the bound of `Space.one_hop` for forward messages, and it is no word on `ρ` for light on the silent roots.

**Space.** `pass_reach`: in a pass, 12 of the 24 roots have a part along each axis, each of one step. So a pass moves at most 12 steps along an axis, and a refresh of ticks at most 43. The mean speed of the massless state of
the Hamiltonian is one step for each unit of the argument, so one step for each refresh. The limit below is 43 times that. They are two speeds. On the exact pass with the argument `1` it is less, near a third of a
step, and not the same in all directions (numerical): `FixedWalk` has its rates from the Hamiltonian.

**What does not depend on the reading.** `pair_on_tick`: on the exact ordered product, for every coin and every argument `τ`, the light and the heavy state at rest differ by the phase `τ`. `beat_per_refresh`: this is one radian
for each refresh in both readings. The electron's own level is not so.

**Pass registration.** Whether the factors of a pass are registered, and how many passes a refresh has, are not settled here. Registration of each factor leaves one. A strict limit of one hop would leave one, two and three, but the pulse does not have it. The billing of the electron uses 43. No reading is changed here.
-/

noncomputable section
open Matrix
namespace ParticleSubstrate.Timeline
open E8Action.ChiralityConvention (exchange)
open AlignedRootWalk E8Substrate.E8Values SubstrateSchedule WilsonRoots E8Action E8Action.ConcreteFermion FixedWalk

/-! ## Counts -/

/-- **One pass fits in a refresh, and not two**, if each root and the coin is one registered occurrence. -/
theorem passes_fit (k : ℕ) : Nonempty (Fin (k * (order.length + 1)) ↪ Fin Delta) ↔ k ≤ 1 := by
  rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_fin, order_complete.1, Delta_eq]
  omega

/-- **The same beside the reference.** -/
theorem passes_fit_with_reference {o : Choice} (C : VectorChart o) (k : ℕ) :
    Nonempty (Fin (k * (order.length + 1)) ↪ ↥(remaining C.axisBooking)) ↔ k ≤ 1 := by
  rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_coe, C.residual, order_complete.1]
  omega

/-- A registered pass at each tick asks for this many. -/
theorem too_many : Delta * (order.length + 1) = 1075 ∧ Delta < Delta * (order.length + 1) := by
  rw [order_complete.1, Delta_eq]; decide

/-- **The reach of a pass.** -/
theorem pass_reach (j : Fin 3) : (order.filter fun r => displacement r j ≠ 0).length = 12 ∧ ∀ r ∈ order, |displacement r j| ≤ 1 := by
  revert j; decide +kernel

/-! ## The light and the heavy state on the exact product -/

/-- It takes one part of the state at rest to the other. The two parts are those of `ChiralityConvention.exchange`. -/
def swap : Matrix Sites Sites ℂ := fromBlocks beta 0 0 (-beta)

/-- Twice the coin, with the shift between the two parts taken out. -/
def core (m0 : ℝ) : Matrix Sites Sites ℂ := (2 : ℂ) • onsite m0 + exchange

theorem swap_exchange : swap * exchange = -(exchange * swap) := by
  simp [exchange, swap, fromBlocks_multiply, beta_square, fromBlocks_neg]

theorem beta_gamma_beta : beta * gamma * beta = -gamma := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [beta, gamma, Matrix.mul_apply, Fin.sum_univ_four]

theorem core_form (m0 : ℝ) : core m0 = fromBlocks (-(2 * m0 : ℂ) • beta) (-(beta * gamma)) (beta * gamma) (-(2 * m0 : ℂ) • beta) := by
  unfold core onsite exchange DomainWallSpectrum.hop DomainWallSpectrum.back DomainWallSpectrum.plus DomainWallSpectrum.minus
  rw [fromBlocks_smul, fromBlocks_add]
  congr 1 <;> ext i j <;> simp [Matrix.mul_add, Matrix.mul_sub, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply] <;> ring

theorem core_commutes (m0 : ℝ) : core m0 * exchange = exchange * core m0 ∧ core m0 * swap = swap * core m0 := by
  have a : beta * (beta * gamma) = gamma := by rw [← mul_assoc, beta_square, one_mul]
  rw [core_form]
  constructor
  · simp [exchange, fromBlocks_multiply, beta_square, beta_gamma_beta, a]
  · simp [swap, fromBlocks_multiply, beta_square, beta_gamma_beta, a]

theorem beta_commutes : WallCoin.beta8 * exchange = exchange * WallCoin.beta8 ∧ WallCoin.beta8 * swap = swap * WallCoin.beta8 := by
  simp [WallCoin.beta8, exchange, swap, fromBlocks_multiply]

/-- At rest each root factor is a turn about `beta8`. -/
theorem factor_rest (τ : ℝ) (r : AlignedRootWalk.Root) : ∃ x y : ℂ, RootTick.factor fixedRates 0 τ r = x • (1 : Matrix Sites Sites ℂ) + y • WallCoin.beta8 := by
  have s : RootTick.symbol 0 r = WallCoin.beta8 := by
    unfold RootTick.symbol
    rw [show character (rootKind r, displacement r) 0 = 1 by simp [character, datumPhase]]
    exact link_rest r
  have q : WallCoin.beta8 * WallCoin.beta8 = 1 := by simp [WallCoin.beta8, fromBlocks_multiply, beta_square]
  refine ⟨Real.cos (RootTick.angle fixedRates τ r), Complex.I * Real.sin (RootTick.angle fixedRates τ r), ?_⟩
  unfold RootTick.factor ConfinedCarrier.axisStep
  rw [s, q, sub_self, add_zero]

/-- What commutes with `beta8` commutes with the roots at rest. -/
theorem roots_commute (τ : ℝ) {A : Matrix Sites Sites ℂ} (h : WallCoin.beta8 * A = A * WallCoin.beta8) (l : List AlignedRootWalk.Root) :
    (l.map (RootTick.factor fixedRates 0 τ)).prod * A = A * (l.map (RootTick.factor fixedRates 0 τ)).prod := by
  induction l with
  | nil => simp
  | cons r l ih =>
    obtain ⟨x, y, e⟩ := factor_rest τ r
    have c : RootTick.factor fixedRates 0 τ r * A = A * RootTick.factor fixedRates 0 τ r := by
      rw [e, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h, one_mul, mul_one]
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc, c, mul_assoc]

/-- **On the exact ordered product the light and the heavy state differ by the argument.** For every coin `m0` and argument `τ`: a state of the first part with the factor `μ` has a partner with the factor `μ exp(−i τ)`. -/
theorem pair_on_tick (m0 τ : ℝ) (v : Sites → ℂ) (μ : ℂ) (hg : exchange *ᵥ v = v) (hv : RefreshCost.serialTick m0 0 τ *ᵥ v = μ • v) :
    exchange *ᵥ (swap *ᵥ v) = -(swap *ᵥ v) ∧ RefreshCost.serialTick m0 0 τ *ᵥ (swap *ᵥ v) = (μ * Complex.exp (-(Complex.I * τ))) • (swap *ᵥ v) := by
  have anti : exchange *ᵥ (swap *ᵥ v) = -(swap *ᵥ v) := by
    rw [mulVec_mulVec, show exchange * swap = -(swap * exchange) by rw [swap_exchange, neg_neg], neg_mulVec, ← mulVec_mulVec, hg]
  refine ⟨anti, ?_⟩
  set P := (order.map (RootTick.factor fixedRates 0 (2 * τ))).prod with hP
  set A : Matrix Sites Sites ℂ := (-Complex.I * (τ : ℂ) / 2) • core m0 with hA
  set B : Matrix Sites Sites ℂ := (Complex.I * (τ : ℂ) / 2) • exchange with hB
  have split : (-Complex.I * (τ : ℂ)) • onsite m0 = A + B := by
    rw [hA, hB, core, smul_add, smul_smul, add_assoc, ← add_smul]
    rw [show -Complex.I * (τ : ℂ) / 2 + Complex.I * τ / 2 = 0 by ring, zero_smul, add_zero]
    congr 1; ring
  have comm : Commute A B := by
    rw [hA, hB]; exact ((show Commute (core m0) exchange from (core_commutes m0).1).smul_left _).smul_right _
  have ex : Execution.ModeRecord.modeUpdate (onsite m0) τ = NormedSpace.exp A * NormedSpace.exp B := by
    unfold Execution.ModeRecord.modeUpdate
    rw [split, Matrix.exp_add_of_commute _ _ comm]
  have onB (w : Sites → ℂ) (s : ℂ) (hw : exchange *ᵥ w = s • w) : NormedSpace.exp B *ᵥ w = Complex.exp (Complex.I * τ / 2 * s) • w := by
    rw [hB]; exact AlignedRestPhase.exponential_eigenvector exchange w s _ hw
  have sA : NormedSpace.exp A * swap = swap * NormedSpace.exp A := by
    have : Commute A swap := by rw [hA]; exact (show Commute (core m0) swap from (core_commutes m0).2).smul_left _
    exact (this.exp_left).eq
  have sP : P * swap = swap * P := roots_commute _ beta_commutes.2 _
  have U (w : Sites → ℂ) : RefreshCost.serialTick m0 0 τ *ᵥ w = (P * NormedSpace.exp A) *ᵥ (NormedSpace.exp B *ᵥ w) := by
    unfold RefreshCost.serialTick; rw [ex, ← hP, ← mul_assoc, mulVec_mulVec]
  have h1 := onB v 1 (by rw [one_smul, hg])
  have h2 := onB (swap *ᵥ v) (-1) (by rw [neg_one_smul, anti])
  rw [U, h1, mulVec_smul] at hv
  rw [U, h2, mulVec_smul, mulVec_mulVec, mul_assoc, sA, ← mul_assoc, sP, mul_assoc, ← mulVec_mulVec]
  have base : (P * NormedSpace.exp A) *ᵥ v = (Complex.exp (-(Complex.I * τ / 2)) * μ) • v := by
    have : Complex.exp (-(Complex.I * τ / 2)) • (Complex.exp (Complex.I * τ / 2 * 1) • ((P * NormedSpace.exp A) *ᵥ v)) =
        Complex.exp (-(Complex.I * τ / 2)) • (μ • v) := by rw [hv]
    rwa [smul_smul, ← Complex.exp_add, smul_smul, mul_one, neg_add_cancel, Complex.exp_zero, one_smul] at this
  rw [base, mulVec_smul, smul_smul]
  congr 1
  rw [show -(Complex.I * (τ : ℂ)) = Complex.I * τ / 2 * -1 + -(Complex.I * τ / 2) by ring, Complex.exp_add]
  ring

/-- **One radian for each refresh, in both readings**: 43 passes with the argument `1/43`, or one with the argument `1`. -/
theorem beat_per_refresh : (Delta : ℝ) * E8Substrate.ClockScale.recordTick.electronUnits = 1 := E8Substrate.ClockScale.recordTick_period

end ParticleSubstrate.Timeline
