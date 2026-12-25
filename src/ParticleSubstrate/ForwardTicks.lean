import ParticleSubstrate.PassReach
import E8Action.ForwardStep
import E8Action.StayStep
import E8Action.TwinSheets
import E8Transitions.RestTicks
import E8Transitions.Space
import E8Transitions.StepCharge

/-!
# What the root lattice does with the doubled waves

The coordinates of a spacetime root are its tick and its three steps in space.
* `roots_even`: they add up to an even number, for all 24 roots. So the places that the roots connect are one sheet: tick plus place is even.
* `one_twin_only`: change the sign of a wave with some of the four coordinates. No root sees the change exactly if all four are used, or none. **So the wave with `π` in time and in each direction of space is the same wave on the root lattice.** The others are different
  waves.
* `still_ticks`: of all 22 forward ticks of E8, exactly two do not move in space. One is `stillTick`, a root of the internal D₄, with the key of the spacetime roots. The other is `stillTick` less the clock vector.
* `clock_vector_silent`: the clock vector moves nothing in space and takes no tick, so the two look the same there. **So there is one way to stay for a tick, and it moves the internal address.**
* `only_hops_return`: two forward ticks end at the address of two opposite hops, up to the clock vector, only if they are opposite hops. Two stays do not. So a node that stayed twice can be told from one that went and came back, and the two do not interfere. By
  `E8Action.StayStep.addressed_iff` a unitary step cannot use the stay for a mass, if the internal address is kept.
* `half_hops`: eight other forward ticks move by half a hop on each axis. They change the key and are not used here.
* `six_ticks`: the forward roots go to the six neighbours, once each.

So `E8Action.ForwardStep.walk`, which has one massless wave and one twin, has one species on the root lattice.

**The corners of the Wilson walk are another matter.** `GenerationIndex` looks at `(π, π, π)` for a Hamiltonian. There the forward, the backward and the silent roots and the stay act at the same time, so the tick of a root is lost and the sheets are joined. `corner_detuned`: the
far corner has another detuning, and it is not a copy of rest.

**The Hamiltonian of the Wilson walk is not the start of a one-hop step.**
* `axis_line`: along an axis it has one hop, with the end `endPart`.
* `end_not_null`: the square of the end is not zero, since the Wilson strength is `(1 + 2√2)/3` and the speed is `1`.
* `no_family`: so no differentiable family of unitary steps of one hop, on these eight components and from the identity, has it as generator. This holds for each coin.
-/

noncomputable section
open Matrix
namespace ParticleSubstrate.ForwardTicks
open AlignedRootWalk WilsonRoots E8Action E8Action.ConcreteFermion E8Action.ClockRing FixedWalk OneHop
open E8Action.ClockAlignment (spacetimeRoots internalRoots glueKey)

/-- The tick and the three steps of a root. -/
def coordinate (r : V) (i : Fin 4) : ℤ := ClockSymmetry.chart r (Fin.castLE (by omega) i) / 2

theorem coordinate_space (r : AlignedRootWalk.Root) (j : Fin 3) : coordinate r.val j.succ = displacement r j := by fin_cases j <;> rfl

/-- **One place in space, two readings.** `Space.place` and the space part of `ClockSymmetry.chart` are the same three numbers, with the axes in opposite order. `coordinate` and `WilsonRoots.displacement` are half of them. -/
theorem place_is_chart (d : V) (i : Fin 3) : E8Transitions.Space.place d i = ClockSymmetry.chart d ⟨3 - i.val, by omega⟩ := by
  have p (w : V) : E8Substrate.Lattices.pairing d w = ∑ j, d j * E8Substrate.Lattices.gram.mulVec w j := rfl
  have q (j : Fin 8) (i : Fin 3) : E8Substrate.Lattices.gram.mulVec (E8Transitions.Space.axis i) j = ClockSymmetry.chartMatrix ⟨3 - i.val, by omega⟩ j := by revert i j; decide +kernel
  rw [E8Transitions.Space.place, p]
  refine (Finset.sum_congr rfl fun j _ => ?_ : _ = ∑ j, ClockSymmetry.chartMatrix ⟨3 - i.val, by omega⟩ j * d j)
  rw [q, mul_comm]

/-- **One sheet.** -/
theorem roots_even : ∀ r : AlignedRootWalk.Root, Even (∑ i, coordinate r.val i) := by decide +kernel

/-- **One twin only.** -/
theorem one_twin_only : ∀ b : Fin 4 → Bool, (∀ r : AlignedRootWalk.Root, Even (∑ i, if b i then coordinate r.val i else 0)) ↔ (∀ i, b i = false) ∨ ∀ i, b i = true := by decide +kernel

/-- **The clock vector takes no tick**, and does not move in space. -/
theorem clock_vector_silent : E8Substrate.ClockPlane.cu ∈ rootList ∧ clockReading E8Substrate.ClockPlane.cu = 0 ∧ ∀ j : Fin 3, coordinate E8Substrate.ClockPlane.cu j.succ = 0 := by decide +kernel

/-- **One way to stay for a tick**, up to the clock vector. -/
theorem still_ticks : ∀ r ∈ rootList, clockReading r = 1 → ((∀ j : Fin 3, ClockSymmetry.chart r ⟨j.val + 1, by omega⟩ = 0) ↔ r = E8Transitions.RestTicks.stillTick ∨ r = E8Transitions.RestTicks.stillTick - E8Substrate.ClockPlane.cu) := by decide +kernel

theorem still_internal : E8Transitions.RestTicks.stillTick ∈ internalRoots ∧ clockReading E8Transitions.RestTicks.stillTick = 1 ∧ glueKey E8Transitions.RestTicks.stillTick = 0 ∧ glueKey (E8Transitions.RestTicks.stillTick - E8Substrate.ClockPlane.cu) ≠ 0 := by decide +kernel

/-- **Only opposite hops come back.** `rest` is the sum of two opposite hops. -/
theorem only_hops_return : ∀ r ∈ rootList, clockReading r = 1 → ∀ s ∈ rootList, clockReading s = 1 → ∀ n : ℤ, r + s = E8Transitions.RestTicks.rest + n • E8Substrate.ClockPlane.cu → E8Transitions.Space.place r ≠ 0 ∧ E8Transitions.Space.place s = -E8Transitions.Space.place r := by
  have key : ∀ r ∈ rootList, clockReading r = 1 → ∀ s ∈ rootList, clockReading s = 1 → E8Transitions.Space.place r + E8Transitions.Space.place s = 0 →
      E8Substrate.Lattices.pairing r E8Transitions.StepCharge.kind0 + E8Substrate.Lattices.pairing s E8Transitions.StepCharge.kind0 = 0 → E8Transitions.Space.place r ≠ 0 := by decide +kernel
  intro r hr r1 s hs s1 n h
  have p := congrArg E8Transitions.Space.place h
  have pn : E8Transitions.Space.place (n • E8Substrate.ClockPlane.cu) = 0 := by
    funext i
    change E8Substrate.E8Unique.B E8Substrate.Lattices.gram (n • E8Substrate.ClockPlane.cu) _ = 0
    rw [E8Substrate.E8Unique.B_smul_left]
    have : E8Transitions.Space.place E8Substrate.ClockPlane.cu i = 0 := congrFun E8Transitions.Space.clock_invisible.1 i
    change n * E8Transitions.Space.place E8Substrate.ClockPlane.cu i = 0
    rw [this, mul_zero]
  rw [E8Transitions.Space.place_add, E8Transitions.Space.place_add, pn, E8Transitions.Space.clock_invisible.2.2.1, add_zero] at p
  have w0 : E8Substrate.Lattices.pairing E8Transitions.RestTicks.rest E8Transitions.StepCharge.kind0 = 0 ∧ E8Substrate.Lattices.pairing E8Substrate.ClockPlane.cu E8Transitions.StepCharge.kind0 = 0 := by decide +kernel
  have w : E8Substrate.Lattices.pairing r E8Transitions.StepCharge.kind0 + E8Substrate.Lattices.pairing s E8Transitions.StepCharge.kind0 = 0 := by
    rw [← pair_add_left, h, pair_add_left, w0.1, zero_add]
    change E8Substrate.E8Unique.B E8Substrate.Lattices.gram (n • E8Substrate.ClockPlane.cu) E8Transitions.StepCharge.kind0 = 0
    rw [E8Substrate.E8Unique.B_smul_left]
    change n * E8Substrate.Lattices.pairing E8Substrate.ClockPlane.cu E8Transitions.StepCharge.kind0 = 0
    rw [w0.2, mul_zero]
  exact ⟨key r hr r1 s hs s1 p w, eq_neg_of_add_eq_zero_right p⟩

/-- **The other forward ticks.** -/
theorem half_hops : (rootList.filter fun r => clockReading r = 1).length = 22 ∧
    (rootList.filter fun r => clockReading r = 1 ∧ ∀ j : Fin 3, ClockSymmetry.chart r ⟨j.val + 1, by omega⟩ = 1 ∨ ClockSymmetry.chart r ⟨j.val + 1, by omega⟩ = -1).length = 8 := by decide +kernel

/-- **The six forward ticks.** -/
theorem six_ticks : ∀ d : Fin 3 × Bool, (Finset.univ.filter fun r : AlignedRootWalk.Root => clockReading r.val = 1 ∧ displacement r = Pi.single d.1 (if d.2 then 1 else -1)).card = 1 := by decide +kernel

theorem six_ticks_all : (Finset.univ.filter fun r : AlignedRootWalk.Root => clockReading r.val = 1).card = 6 := by decide +kernel

/-! ## The Wilson walk -/

theorem corner_detuned : scalar fixedRates (corner fun _ => true) - W fixedRates = -2 := by
  rw [(corner_values fixedRates _).2]
  have : cornerCount (fun _ => true) = 3 := by decide
  rw [this]; norm_num [fixedRates]

/-- The end of the Hamiltonian along an axis, on one sector. -/
def endPart (j : Fin 3) : Spin := (((1 + 2 * √2) / 6 : ℝ) : ℂ) • beta + (Complex.I / 2) • alpha j

/-- **Along an axis the Hamiltonian has one hop.** -/
theorem axis_line (m0 : ℝ) (j : Fin 3) : ∃ H0 : Matrix Sites Sites ℂ, ∀ t, WilsonRoots.hamiltonian fixedRates m0 (Pi.single j t) = line (fromBlocks (endPart j) 0 0 (endPart j)) H0 (fromBlocks (endPart j) 0 0 (endPart j))ᴴ t := by
  refine ⟨DomainWallSpectrum.H 0 beta gamma ((2 + √2) / 3 - m0), fun t => ?_⟩
  have e : Complex.exp (Complex.I * t) = Real.cos t + Complex.I * Real.sin t := by rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have e' : Complex.exp (-(Complex.I * t)) = Real.cos t - Complex.I * Real.sin t := by
    rw [show -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have s : scalar fixedRates (Pi.single j t) = (1 + 2 * √2) / 3 * Real.cos t + (2 + √2) / 3 := by
    rw [RootFermion.scalar_fixed]
    fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
  have k : kinetic fixedRates (Pi.single j t) = (-(Real.sin t : ℂ)) • alpha j := by
    unfold kinetic PinAction.spatial
    simp only [RootFermion.vector_fixed]
    fin_cases j <;> simp [Fin.sum_univ_three] <;> congr 1 <;> ring
  unfold WilsonRoots.hamiltonian DomainWallSpectrum.H line
  rw [s, k, e, e', fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_smul, fromBlocks_add, fromBlocks_add]
  have h : (endPart j)ᴴ = (((1 + 2 * √2) / 6 : ℝ) : ℂ) • beta - (Complex.I / 2) • alpha j := by
    simp only [endPart, conjTranspose_add, conjTranspose_smul, beta_hermitian.eq, (alpha_hermitian j).eq, RCLike.star_def, Complex.conj_ofReal, map_div₀, Complex.conj_I, map_ofNat]; module
  rw [h, endPart]
  have r (x : ℝ) (M : Spin) : x • M = (x : ℂ) • M := by ext; simp
  simp only [r]
  congr 1
  · match_scalars
    · linear_combination (-(Complex.sin (t : ℂ))) * Complex.I_sq
    · ring
  · simp
  · simp
  · match_scalars
    · linear_combination (-(Complex.sin (t : ℂ))) * Complex.I_sq
    · ring

/-- **The end does not square to zero.** -/
theorem end_not_null (j : Fin 3) : endPart j * endPart j ≠ 0 := by
  intro h
  have c := clifford
  have := equal_strengths (b := (1 + 2 * √2) / 3) (v := 1) beta_square (α := alpha j) (by have := PinAction.spatial_square (Pi.single j 1); revert this; fin_cases j <;> simp [PinAction.spatial, Fin.sum_univ_three])
    (by fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [alpha, beta, Matrix.mul_apply, Fin.sum_univ_four])
    (by have e : endPart j = (((((1 + 2 * √2) / 3 : ℝ) : ℂ) / 2) • beta + (Complex.I * ((1 : ℝ) : ℂ) / 2) • alpha j) := by unfold endPart; push_cast; ring_nf
        rw [← e]; exact h)
  have r := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have p : (1 : ℝ) < √2 := by rw [Real.lt_sqrt] <;> norm_num
  nlinarith

/-- **No family of one-hop steps starts along the Wilson Hamiltonian.** -/
theorem no_family (j : Fin 3) (A B C : ℝ → Matrix Sites Sites ℂ) (h : ∀ τ t, (line (A τ) (B τ) (C τ) t)ᴴ * line (A τ) (B τ) (C τ) t = 1) (hA : A 0 = 0) (hC : C 0 = 0)
    (dA : ∀ x y, HasDerivAt (fun τ => A τ x y) ((-Complex.I • fromBlocks (endPart j) 0 0 (endPart j)) x y) 0)
    (dC : ∀ x y, HasDerivAt (fun τ => C τ x y) ((-Complex.I • (fromBlocks (endPart j) 0 0 (endPart j))ᴴ) x y) 0) : False := by
  have := generator_square A B C _ h hA hC dA dC
  rw [fromBlocks_multiply] at this
  refine end_not_null j ?_
  have t := congrArg toBlocks₁₁ this
  simp only [toBlocks_fromBlocks₁₁, mul_zero, add_zero] at t
  exact t

end ParticleSubstrate.ForwardTicks
