import E8Transitions.RootHop
import E8Transitions.MovingLight

/-!
# Forward hops beside the common tick, and the pair as one state

**1. Do forward and backward roots keep the clock?** A total with forward and backward roots does not keep the clock reading by itself. `ParticleSubstrate.WilsonRoots` has both, beside the silent roots. But all take the common tick `stillTick`. Beside it a forward hop `r` is the move `r − still`, and a backward hop is the move `still − r`.
* `beside_silent`: these twelve moves do not move the clock, and each has its opposite with it.
* `beside_space`: they go where the hops go, one hop along an axis.
* `mixed_step`: **so forward, backward and silent hops fit in one pulse beside the common tick.** The total is kept, nothing is lost, and the clock goes on by exactly one.
* `rates_equal`: this asks that a forward hop and the backward hop on the same line have the same price. The rates of `ParticleSubstrate.FixedWalk` have this: `1/12` and `1/12`.

**So the matter of the constants does not break the clock.** It is not excluded by it, and nor is the total with the silent roots alone. What tells them apart is the cost: `beside_cost`. A silent hop is one root, of cost 2. A hop beside the tick is two, of cost 4.

**2. Is the pair entangled?** (`entangled`) The two leave with the momenta `q` and `−q`. If two or more momenta `q` are in the packet, then the state is no product of a state of the one and a state of the other. `moving_entangled`: the packet of `MovingLight` is of this kind, wherever it is not zero.

**Premises.** Addresses modulo 43 for the step, only so that there are finitely many. That the internal part of an address is not read where a hop beside the tick is taken for a hop in space.
-/

noncomputable section
namespace E8Transitions.MixedStep
open Matrix E8Action ClockStep RootHop RestTicks
open E8Action.ClockAlignment (sliceRoots)
open E8Action.ClockRing (V clockReading)

/-! ## 1. Beside the common tick -/

/-- The moves of the six forward hops beside the common tick, and their opposites. -/
def besides : List V := spacetimeTicks.map (fun r => r - stillTick) ++ spacetimeTicks.map (fun r => stillTick - r)

/-- **They do not move the clock**, and each has its opposite. -/
theorem beside_silent : besides.length = 12 ∧ besides.Nodup ∧ ∀ d ∈ besides, clockReading d = 0 ∧ clock (cut d) = 0 ∧ -d ∈ besides ∧ cut d ≠ 0 := by decide +kernel

/-- **They go one hop along an axis.** A place counts half hops. -/
theorem beside_space : ∀ d ∈ besides, ∃ j : Fin 3, (Space.place d j = 2 ∨ Space.place d j = -2) ∧ ∀ i, i ≠ j → Space.place d i = 0 := by decide +kernel

/-- **They cost two roots**, and a silent root costs one. -/
theorem beside_cost : (∀ d ∈ besides, E8Substrate.Lattices.pairing d d = 4) ∧ ∀ d ∈ sliceRoots, E8Substrate.Lattices.pairing d d = 2 := by decide +kernel

/-- All moves: at a place, silent, and beside the tick. -/
def moves : Finset Address := insert 0 (silent ∪ (besides.map cut).toFinset)

/-- **Forward, backward and silent hops in one pulse.** `S` is what a move does inside. -/
theorem mixed_step {W : Type} [Fintype W] [DecidableEq W] (w : ℂ) (hw : w ^ 43 = 1) {S : Address → Matrix W W ℂ} (same : ∀ d ∈ moves, (S d)ᴴ = S (-d)) :
    let H := ∑ d ∈ moves, move d (S d); let U := ticked (move (cut stillTick) 1) H
    H * U = U * H ∧ Uᴴ * U = 1 ∧ reading (phase w) * U = w • (U * reading (phase w)) := by
  have z (d : Address) (h : d ∈ moves) : clock d = 0 := by
    rcases Finset.mem_insert.1 h with rfl | h
    · simp [clock]
    rcases Finset.mem_union.1 h with h | h
    · exact silent_clock h
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact (beside_silent.2.2 r hr).2.1
  refine on_addresses (fun x => by rw [phase_add hw, clock_is.1, show (1 : ZMod 43).val = 1 from rfl, pow_one]) (fun d hd x => by rw [phase_add hw, z d hd, ZMod.val_zero, pow_zero, one_mul]) (fun d hd => ?_) same
  rcases Finset.mem_insert.1 hd with rfl | h
  · simp [moves]
  refine Finset.mem_insert_of_mem ?_
  rcases Finset.mem_union.1 h with h | h
  · exact Finset.mem_union_left _ (silent_back d h)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨-r, (beside_silent.2.2 r hr).2.2.1, cut_neg r⟩))

/-- **The two prices on one line are the same.** A hop with the price `a` and the way back with the price `b` are a total only if `a = b`. -/
theorem rates_equal {W : Type} {S : Matrix W W ℂ} (ne : S ≠ 0) {a b : ℝ} (h : ((a : ℂ) • S)ᴴ = (b : ℂ) • Sᴴ) : a = b := by
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← sub_eq_zero, ← sub_smul] at h
  rcases smul_eq_zero.1 h with h | h
  · exact_mod_cast sub_eq_zero.1 h
  · exact absurd (conjTranspose_eq_zero.1 h) ne

/-! ## 2. The pair is one state -/

/-- The state of a pair with opposite momenta and the packet `g`. -/
def pairState (g : ℝ → ℂ) (q p : ℝ) : ℂ := if p = -q then g q else 0

/-- **The pair is entangled**: with two momenta in the packet it is no product. -/
theorem entangled {g : ℝ → ℂ} {q r : ℝ} (ne : q ≠ r) (hq : g q ≠ 0) (hr : g r ≠ 0) : ¬∃ u v : ℝ → ℂ, ∀ a b, pairState g a b = u a * v b := by
  rintro ⟨u, v, h⟩
  have a := h q (-q); have b := h r (-r); have c := h q (-r)
  rw [pairState, ite_eq_left rfl] at a b
  rw [pairState, ite_eq_right (fun e => ne (neg_injective e).symm)] at c
  rcases mul_eq_zero.1 c.symm with z | z
  · exact hq (by rw [a, z, zero_mul])
  · exact hr (by rw [b, z, mul_zero])

/-- **A smooth packet that is not zero is entangled.** -/
theorem moving_entangled {g : ℝ → ℂ} (smooth : Continuous g) {q : ℝ} (hq : g q ≠ 0) : ¬∃ u v : ℝ → ℂ, ∀ a b, pairState g a b = u a * v b := by
  have near := smooth.continuousAt.eventually_ne hq
  obtain ⟨r, hr, ne⟩ := ((near.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ r in nhdsWithin q {q}ᶜ, r ∈ ({q}ᶜ : Set ℝ))).exists
  exact entangled (fun e => ne e.symm) hq hr

end E8Transitions.MixedStep
