import ParticleSubstrate.PassReach
import PersistenceMechanics.Execution.UpdateReach

/-!
# The order of the root walk is supplied

**Where the order comes from.** `AlignedRootWalk.order` lists the forward, the backward and the silent roots, each in the order of the table of roots. No rule of PM, of E8 or of the clock gives it. Each order has the same 24 factors, is unitary
(`every_order_unitary`) and has the same place in the budget. So nothing in the repo selects one.

**What the order cannot change.** `rest_any_order`: at rest all root factors commute. So the rest phase, the coin at which the light state has no mass, and the light and heavy difference (`Timeline.pair_on_tick`) are the same for each order.

**What the order does change.** In motion the factors do not commute.
* `no_symmetric_order`: **no order has the spatial symmetry**, also if the round may start at any root and a root may change places with its opposite. `swap` and `swap'` are two clock-keeping reflections of space (`swaps_are_clock_symmetries`). They do not commute, and the symmetries of
  one cyclic order do. This is about the word. That the spectra differ too is numerical.
* Covariance is there for the set of all orders (`E8Action.AlignedWalk.word_covariant`): a reflection takes the walk of one order to the walk of the reflected order.

**Which error results apply.** `RootTick.root_tick_exp` is about the split pass (forward, coin, reverse, 49 factors). `RootTick.serial_tick_exp` is about the ordered pass. Each says: one pass differs from `exp(−iτH)` by at most `C τ²`, for `τ ≤ 1` and all momenta.
The constant is not evaluated. So they give a limit for small `τ` and say nothing of use at `τ = 1`. They do not say that the pass is the evolution. Numerically the error is `1.9 τ²` for the ordered pass and `0.7 τ³` for the split one.

**The Hamiltonian and order.** The Hamiltonian has the symmetry, and its rates are derived (`FixedWalk.fixed_unique`). The ordered pass is one of many realizations of it. The numbers of a moving state at a finite `τ` belong to the chosen order (`tools/pass_reach.py`).
-/

noncomputable section
open Matrix
namespace ParticleSubstrate.RootOrder
open AlignedRootWalk WilsonRoots E8Action.ConcreteFermion FixedWalk ClockSymmetry E8Action.ClockAlignment

/-- **Each order is unitary.** -/
theorem every_order_unitary (l : List AlignedRootWalk.Root) (k : Fin 3 → ℝ) (τ : ℝ) : (l.map (RootTick.factor fixedRates k τ)).prod ∈ unitary (Matrix Sites Sites ℂ) := by
  refine list_prod_mem fun x hx => ?_
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
  exact RootPropagator.factor_unitary _ _ _ _

/-- **At rest the order does not matter.** -/
theorem rest_any_order (τ : ℝ) {l l' : List AlignedRootWalk.Root} (h : l.Perm l') : (l.map (RootTick.factor fixedRates 0 τ)).prod = (l'.map (RootTick.factor fixedRates 0 τ)).prod := by
  refine (h.map _).prod_eq' (List.pairwise_of_forall_mem_list fun a ha b hb => ?_)
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hb
  obtain ⟨x, y, e⟩ := Timeline.factor_rest τ r
  obtain ⟨x', y', e'⟩ := Timeline.factor_rest τ s
  rw [e, e']
  exact (((Commute.one_left _).smul_left x).add_left (((Commute.one_right _).smul_right x' |>.add_right ((Commute.refl _).smul_right y')).smul_left y))

/-- Exchange of the first two directions. -/
def swap (v : Fin 3 → ℤ) : Fin 3 → ℤ := ![v 1, v 0, v 2]

/-- Exchange of the last two directions. -/
def swap' (v : Fin 3 → ℤ) : Fin 3 → ℤ := ![v 0, v 2, v 1]

/-- **Both keep the clock** and permute the 24 roots. -/
theorem swaps_are_clock_symmetries : (∃ g : Gplus, ∀ r, displacement (rootAction g r) = swap (displacement r) ∧ rootKind (rootAction g r) = rootKind r) ∧
    ∃ g : Gplus, ∀ r, displacement (rootAction g r) = swap' (displacement r) ∧ rootKind (rootAction g r) = rootKind r := by
  have a : ∃ a : ↥sliceRoots.toFinset, ∀ r, displacement (rootAction (slicePositive a) r) = swap (displacement r) ∧ rootKind (rootAction (slicePositive a) r) = rootKind r := by decide +kernel
  have b : ∃ a : ↥sliceRoots.toFinset, ∀ r, displacement (rootAction (slicePositive a) r) = swap' (displacement r) ∧ rootKind (rootAction (slicePositive a) r) = rootKind r := by decide +kernel
  exact ⟨⟨_, a.choose_spec⟩, ⟨_, b.choose_spec⟩⟩

/-- **No order has the symmetry.** `w` is a round of lines: a root and its opposite count as one. It has each line of the 24 roots, as often as it likes. -/
theorem no_symmetric_order (w : List (Finset (Fin 3 → ℤ))) (h : ∀ r, PassReach.line r ∈ w) :
    ¬ ((∃ m, w.map (Finset.image swap) = w.rotate m) ∧ ∃ n, w.map (Finset.image swap') = w.rotate n) := by
  rintro ⟨a, b⟩
  have ne : ∃ r, Finset.image swap (Finset.image swap' (PassReach.line r)) ≠ Finset.image swap' (Finset.image swap (PassReach.line r)) := by decide +kernel
  obtain ⟨r, hr⟩ := ne
  exact hr (PersistenceMechanics.Execution.UpdateReach.one_order_commutes w _ _ a b (h r))

end ParticleSubstrate.RootOrder
