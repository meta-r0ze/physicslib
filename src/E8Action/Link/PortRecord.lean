import E8Action.Link.PortPrice
import PersistenceMechanics.RecordBounds

/-!
# Which record of a charge and its links lasts?

`PortPrice` leaves open what PM bounds. `PersistenceMechanics.CoherentRecord` and `RecordBounds` give the conditions and how they hang together. This module applies them.

**What owns what.**

| Thing | What it is here |
| --- | --- |
| A link number | A name of a configuration (`Charge X`). It owns nothing by itself |
| **The record** | **The amplitude on these configurations** (`Amplitude`). The tick keeps its norm and all angles between amplitudes, so no distinction is lost |
| A measured number | A reading with chances. The repo has no rule for it in the joint step |
| The price | A number of each configuration (`PortWorld.load`). It is not bounded, so a small error in the amplitude can read as any price (`RecordBounds.price_far`) |

**The coins that do not read the links.** For coins that do see `FiniteWorld`. Conditions from strong to weak: a budget for all configurations, a bounded mean, held.

| Coin | A budget | A bounded mean | Held |
| --- | --- | --- | --- |
| Bounce | Yes from one configuration (`PortPrice.bounce_range`) | Yes from one configuration | **Yes, each state** (`bounce_holds`) |
| Straight | No | No (`PortPrice.straight_price`) | **No, and not even a share** (`straight_keeps_nothing`) |
| `grover` | No (`PortPrice.no_finite_range`) | Open. By number it grows | Open |
| `grover` with a mass angle | No | Open. By number bounded for a large angle | Open |

* `straight_keeps_nothing` has the price of the numbers in it, as any phase of a configuration. With the squares too, `PortPrice.straight_price` says the same for each start with one total: each history is above each budget in the end.
* `both_exist`: the rules of the first two rows exist on these amplitudes.

**The far history.** `going_sizes`: the entry for going straight on has the size `1/3` for `grover` and `cos μ / 3` with the mass angle `μ`. `history_price`: the price of a history of `n` hops from empty links is at most `n²`. `far_moments`: so this history adds to **each** moment of the price an amount that goes to zero, and all of them together add a finite amount. **It shows that no budget holds, and nothing about the mean.** There are up to `6ⁿ` others, and how they add up is the open question.

**What is left.** By `CoherentRecord.held_iff_still` a mixing coin holds each state exactly if the states that only turn their phase span all. So the question for one coin is: **does the tick have any state at right angles to all of these?** The smallest case is one axis and one place: two ways and one whole number, the coin, a step of the number by one, and the phase `q n²/2`.

**A charge as a clock** (`charged_clock`). An even flux turns the phase of each hop by the same angle in each tick. Free light and the pattern of the links do not see it (`E8Action.FluxParts.light_blind`, `price_shift`). A charge does: at rest it has another phase afterwards. So no claim on clocks and rulers made of charged records is made until there is such a record.

**Premises.** Those of `E8Action.PortRegister`.
-/

noncomputable section
open Finset Filter Topology
open scoped InnerProductSpace
namespace E8Action.PortRecord
open JointStep PortCoin PortRegister PortWorld PortPrice PersistenceMechanics CoherentRecord RecordBounds

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (d : Fin 3 → X)

/-! ## The record -/

/-- Amplitudes on the states of a charge and its links, with a finite norm. -/
abbrev Amplitude (X : Type*) := lp (fun _ : Charge X => ℂ) 2

/-- The states themselves. -/
def states (X : Type*) : HilbertBasis (Charge X) ℂ (Amplitude X) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

omit [AddCommGroup X] [DecidableEq X] in
/-- **The price number is a price in the sense of `RecordBounds`**: not negative, and few states below each budget. So for each rule on these amplitudes a bounded mean makes the record held. -/
theorem price_holds (U : Amplitude X ≃ₗᵢ[ℂ] Amplitude X) {C : ℝ} {ψ : Amplitude X} (h : ∀ n, MeanLe (states X) load C (after U n ψ)) : Held (states X) U ψ :=
  held_of_mean _ U (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) load_finite h

/-! ## The two coins that are settled -/

/-- The straight rule, as a change of places. -/
def straightTurn : Equiv.Perm (Charge X) := Equiv.ofBijective _ (straight_bijective d)

/-- **The straight coin holds no record, not even a share of one**, with each phase that the numbers may give. This is for each start, also for each sum of starts. -/
theorem straight_keeps_nothing {U : Amplitude X ≃ₗᵢ[ℂ] Amplitude X} (h : Carries (states X) U (straightTurn d)) (ψ : Amplitude X) : (∀ F, Tendsto (fun n => share (states X) F (after U n ψ)) atTop (𝓝 0)) ∧ ¬Partly (states X) U ψ :=
  ⟨h.nothing_stays (fun s _ hn => straight_new d s hn) ψ, h.not_partly (fun s _ hn => straight_new d s hn) ψ⟩

omit [Fintype X] in
/-- **The bounce holds each record.** -/
theorem bounce_holds {U : Amplitude X ≃ₗᵢ[ℂ] Amplitude X} (h : Carries (states X) U (bounce d)) (ψ : Amplitude X) : Held (states X) U ψ :=
  h.all_held (fun s => ⟨2, by norm_num, bounce_returns d s⟩) ψ

omit [Fintype X] in
/-- Both rules exist on these amplitudes. -/
theorem both_exist : (∃ U : Amplitude X ≃ₗᵢ[ℂ] Amplitude X, Carries (states X) U (straightTurn d)) ∧ ∃ U : Amplitude X ≃ₗᵢ[ℂ] Amplitude X, Carries (states X) U (bounce d) :=
  ⟨⟨_, move_carries (states X) _⟩, ⟨_, move_carries (states X) (Function.Involutive.toPerm _ (bounce_returns d))⟩⟩

/-! ## The far history -/

/-- The entry of a coin for going straight on. -/
theorem going_on (u e o : ℂ) (c : Way) : PortCoin.coin u e o (JointStep.flip c) c = (u - e) / 6 + (e - o) / 2 := by
  have : ∀ c : Way, JointStep.flip c ≠ c := by decide
  simp only [PortCoin.coin, this, ite_false, ite_true, add_zero]

/-- For the coins that were looked at: `0` for the bounce, size one for the straight coin, `1/3` for `grover`, `2/3` for the other mixer, and `cos μ / 3` with the mass angle `μ`. -/
theorem going_sizes (c : Way) : (1 : Matrix Way Way ℂ) (JointStep.flip c) c = 0 ∧ ‖onward (JointStep.flip c) c‖ = 1 ∧ ‖grover (JointStep.flip c) c‖ = 1 / 3 ∧ ‖(onward * grover) (JointStep.flip c) c‖ = 2 / 3 ∧
    ∀ μ : ℝ, PortCoin.coin (Complex.exp (-(Complex.I * μ))) (-star (Complex.exp (-(Complex.I * μ)))) (-star (Complex.exp (-(Complex.I * μ)))) (JointStep.flip c) c = ((Real.cos μ / 3 : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_, fun μ => ?_⟩
  · rw [← coin_one, going_on]; norm_num
  · rw [onward_is, going_on]; norm_num
  · rw [grover_is, going_on]; norm_num
  · rw [onward_is, grover_is, coin_mul, going_on]; norm_num
  · rw [going_on, RCLike.star_def, ← Complex.exp_conj, Complex.ofReal_div, Complex.ofReal_cos, Complex.cos]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring_nf

/-- **The history that goes straight on adds nothing in the end to any moment of the price**, if the size of its entry is below one. Its price is at most `n²`, so the moment `k` gets at most this. -/
theorem far_moments {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (k : ℕ) : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2) ^ k * (t ^ n) ^ 2) atTop (𝓝 0) ∧ Summable fun n : ℕ => ((n : ℝ) ^ 2) ^ k * (t ^ n) ^ 2 := by
  have e : (fun n : ℕ => ((n : ℝ) ^ 2) ^ k * (t ^ n) ^ 2) = fun n : ℕ => (n : ℝ) ^ (2 * k) * (t ^ 2) ^ n := by
    funext n; rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm n 2]
  have s : Summable fun n : ℕ => (n : ℝ) ^ (2 * k) * (t ^ 2) ^ n := summable_pow_mul_geometric_of_norm_lt_one _ (by rw [Real.norm_of_nonneg (by positivity)]; nlinarith)
  rw [e]
  exact ⟨s.tendsto_atTop_zero, s⟩

/-- The price of a history from empty links is at most `n²`. -/
theorem history_price (p : ℕ → X × (Fin 3 → X → ℤ)) (start : bill (p 0).2 = 0) (step : ∀ n, ∃ a, p (n + 1) = go d a (p n)) (n : ℕ) : (bill (p n).2 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have r : √(bill (p n).2 : ℝ) ≤ n := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      obtain ⟨a, ha⟩ := step n
      rw [ha]; push_cast
      exact (root_grows d a (p n)).trans (by linarith)
  exact (Real.sqrt_le_left (Nat.cast_nonneg n)).1 r

/-! ## A charge that is a clock -/

/-- **An even change of the phases is seen by a charge.** A charge with a rest phase that rests has another phase after it. So what holds for free light and for neutral records does not hold for a charged clock. -/
theorem charged_clock {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ < Real.pi / 2) {θ : Fin 3 → ℝ} (hθ : ForwardStep.mean θ < 1) : ForwardStep.phase μ 0 < ForwardStep.phase μ (0 + θ) := by
  rw [zero_add]; exact ForwardStep.pair_rises h0 h1 hθ

end E8Action.PortRecord
