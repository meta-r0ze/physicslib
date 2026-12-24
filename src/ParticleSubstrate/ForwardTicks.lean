import ParticleSubstrate.PassReach
import E8Action.ForwardStep
import E8Action.TwinSheets

/-!
# What the root lattice does with the doubled waves

The coordinates of a spacetime root are its tick and its three steps in space.
* `roots_even`: they add up to an even number, for all 24 roots. So the places that the roots connect are one sheet: tick plus place is even.
* `one_twin_only`: change the sign of a wave with some of the four coordinates. No root sees the change exactly if all four are used, or none. **So the wave with `π` in time and in each direction of space is the same wave on the root lattice.** The others are different
  waves.
* `off_the_sheet`: a root that ticks and stays in space is there: the clock vector. It leaves the sheet, and it changes the sector key. So the second sheet is another key and not a second species.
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
open E8Action.ClockAlignment (spacetimeRoots glueKey)

/-- The tick and the three steps of a root. -/
def coordinate (r : V) (i : Fin 4) : ℤ := ClockSymmetry.chart r (Fin.castLE (by omega) i) / 2

theorem coordinate_space (r : AlignedRootWalk.Root) (j : Fin 3) : coordinate r.val j.succ = displacement r j := by fin_cases j <;> rfl

/-- **One sheet.** -/
theorem roots_even : ∀ r : AlignedRootWalk.Root, Even (∑ i, coordinate r.val i) := by decide +kernel

/-- **One twin only.** -/
theorem one_twin_only : ∀ b : Fin 4 → Bool, (∀ r : AlignedRootWalk.Root, Even (∑ i, if b i then coordinate r.val i else 0)) ↔ (∀ i, b i = false) ∨ ∀ i, b i = true := by decide +kernel

/-- **A tick that stays leaves the sheet and changes the key.** -/
theorem off_the_sheet : E8Substrate.ClockPlane.cu ∈ rootList ∧ (∀ j : Fin 3, coordinate E8Substrate.ClockPlane.cu j.succ = 0) ∧ coordinate E8Substrate.ClockPlane.cu 0 = 1 ∧
    ¬ Even (∑ i, coordinate E8Substrate.ClockPlane.cu i) ∧ glueKey E8Substrate.ClockPlane.cu ≠ 0 ∧ ∀ r ∈ spacetimeRoots, glueKey r = 0 := by decide +kernel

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
