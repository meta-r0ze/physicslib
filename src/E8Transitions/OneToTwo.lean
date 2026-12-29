import E8Transitions.JointEnds
import E8Action.Link.LightPrice
import E8Action.Execution.NodeBill

/-!
# Can one excitation become two?

**Two steps, and they are not one execution.** `different_steps`: the rest record uses `exp(−i τ Hw d 0)`, and `PairBirth` uses the walk `ForwardStep.pair μ k`. No change of the basis turns one into the other at rest: the first has a wave that does not turn, and the second has none. So a rate of the first is not to be added to a phase of the second.

## One carrier into two

**1. The rates have to match.** `resonance`: an update that keeps the generator takes the rate `E₀` to `E₁ + E₂` only if they are equal.
* `rest_none`: `Hw d 0` has the rates `±√(d² + 1)` and `0`. No positive one is the sum of two positive ones.
* `branches`: with equal detuning on both walls the rates are `m` and `m + 1`, with `m (m + 1) = δ²`. Only `m + 1 = m + m` can hold, and it asks for `δ² = 2`. The detuning is an input of the model, so no existing value supplies it.
* `matter_no_room`: **on the walk a free wave of matter never has the phase for two of its kind, at any momentum.** `matter_three`: and not for three, so it makes no pair either.

**2. A whole turn of phase does not help.** `no_wrap`: a tick keeps the phase only up to `2π`. With each phase in `(0, π]`, the capacity of a line, one into two has no such case. The bill (`OperationalBilling.priced_phase`) reads the phase that is not wrapped, so it does not allow it either.

**3. A full turn of space forbids it at every rate.** `one_never_two`: a full turn is `−1` on one carrier and `1` on two (`CarrierStatistics.two_pi_rotation`). An update that is the same after a full turn has no part from one to two. So no choice of a detuning helps.

## Two that are at one place already

`two_at_one_place`: one site has room for two rest records. Their wall pairs have no component in common, and their spins are the singlet. **But nothing here parts them.**
* `same_move`: a move that does not read the spin takes both to one and the same place wave.
* `Division.lines_never_part`: and the native machine sends its two lines to one place for each program.

If they part, these are two records that were there before.

## No free record stays at a place

`walk_not_at_a_place`, `wall_not_at_a_place`: a state with one place has all momenta with the same weight. The rate depends on the momentum, so it is no state with one rate, on the walk or on the two walls. **So the rest record is the wave with the momentum zero, and it is on all places alike.** `Hw d 0` is that block and has no hop in space. A record that lasts at one place needs something that holds it there, and no free step of the walk has this. In the ways of a node there is one: `E8Action.Circulation`.
`place_is_given`: the position in the reading of the rest record is the number `0`, for each amplitude. It is not read from the state.
-/

noncomputable section
namespace E8Transitions.OneToTwo
open Matrix E8Action E8Action.ForwardStep E8Action.LightPrice E8Action.ConcreteFermion E8Action.Execution E8Action.Execution.RestProtocol E8Action.Execution.JointRest

/-! ## Two steps -/

/-- **The rest update and the walk at rest are not the same step in another basis.** -/
theorem different_steps (d τ : ℝ) {μ : ℝ} (hμ : Real.cos μ ≠ 1) : ¬∃ S : Matrix Sites Sites ℂ, IsUnit S.det ∧ S * ModeRecord.modeUpdate (ReferenceDetuning.Hw d 0) τ = pair μ 0 * S := by
  rintro ⟨S, hS, e⟩
  let v : Sites → ℂ := Sum.elim (fun _ => 0) ![0, 0, 1, 0]
  have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h (Sum.inr 2)
  have still : ModeRecord.modeUpdate (ReferenceDetuning.Hw d 0) τ *ᵥ v = v := ModeRecord.stationary_fixed _ _ ((ReferenceDetuning.stationary_iff d 0 1 0 (.inl one_ne_zero)).2 rfl) τ
  have w : pair μ 0 *ᵥ (S *ᵥ v) = Complex.exp (-(Complex.I * (0 : ℝ))) • (S *ᵥ v) := by
    rw [mulVec_mulVec, ← e, ← mulVec_mulVec, still]; simp
  have ne : S *ᵥ v ≠ 0 := fun h => hv <| by
    have := congrArg (S⁻¹ *ᵥ ·) h
    simpa [mulVec_mulVec, nonsing_inv_mul _ hS] using this
  have := pair_wave μ 0 ne w
  rw [Real.cos_zero, show mean 0 = 1 by simp [mean]; norm_num, mul_one] at this
  exact hμ this.symm

/-! ## The rates -/

/-- **The condition on the rates.** -/
theorem resonance {A : Type*} [Fintype A] [DecidableEq A] {H U : Matrix A A ℂ} (comm : H * U = U * H) {ψ : A → ℂ} {E₀ E₁ E₂ : ℝ} (one : H *ᵥ ψ = (E₀ : ℂ) • ψ)
    (ne : U *ᵥ ψ ≠ 0) (two : H *ᵥ (U *ᵥ ψ) = ((E₁ + E₂ : ℝ) : ℂ) • (U *ᵥ ψ)) : E₀ = E₁ + E₂ :=
  Complex.ofReal_injective (PersistenceMechanics.JointParts.rate_kept comm one two ne)

/-- **At rest no rate is the sum of two.** `a` is a rate of `Hw d 0`, and `b` and `c` are positive ones. -/
theorem rest_none (d : ℝ) {a b c : ℝ} (ha : a = restEnergy d ∨ a = 0 ∨ a = -restEnergy d) (hb : b = restEnergy d ∨ b = 0 ∨ b = -restEnergy d) (hc : c = restEnergy d ∨ c = 0 ∨ c = -restEnergy d)
    (b0 : 0 < b) (c0 : 0 < c) : a ≠ b + c := by
  have := restEnergy_pos d
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> intro h <;> linarith

/-- **With equal detuning only the heavy rate can be twice the light one, and this asks for `δ² = 2`.** -/
theorem branches (δ : ℝ) {a b c : ℝ} (ha : a = DetuningGap.lightGap δ ∨ a = DetuningGap.lightGap δ + 1) (hb : b = DetuningGap.lightGap δ ∨ b = DetuningGap.lightGap δ + 1)
    (hc : c = DetuningGap.lightGap δ ∨ c = DetuningGap.lightGap δ + 1) (b0 : 0 < b) (c0 : 0 < c) (sum : a = b + c) : δ ^ 2 = 2 ∧ a = 2 ∧ b = 1 ∧ c = 1 := by
  have g := DetuningGap.gap_relation δ
  have p := (DetuningGap.gap_le δ).1
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> first
    | exact absurd sum (by intro h; linarith)
    | (have m : DetuningGap.lightGap δ = 1 := by linarith
       rw [m] at g ⊢; norm_num at g ⊢; linarith)

/-- **No room for two.** A free wave of matter with mass has less phase than two of its kind with the same momentum together. -/
theorem matter_no_room {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ Real.pi / 2) (k K : Fin 3 → ℝ) : phase μ k < phase μ K + phase μ (k - K) := by
  have c0 : 0 ≤ Real.cos μ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  have c1 : Real.cos μ < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1 h0
  have m := mean_le K
  have lt : Real.arccos (Real.cos μ ^ 2 * mean K + Real.sin μ ^ 2) < phase μ K := by
    have q : 0 < (1 - Real.cos μ) * (1 + Real.cos μ - Real.cos μ * mean K) := mul_pos (by linarith) (by nlinarith [m.1])
    refine Real.strictAntiOn_arccos ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> nlinarith [q, Real.sin_sq_add_cos_sq μ, sq_nonneg (Real.sin μ), sq_nonneg (Real.cos μ)]
  linarith [room μ k K]

/-- **No room for three**, and so for no pair beside the wave. -/
theorem matter_three {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ Real.pi / 2) (k K L : Fin 3 → ℝ) : phase μ k < phase μ K + phase μ L + phase μ (k - K - L) := by
  linarith [matter_no_room h0 h1 k K, matter_no_room h0 h1 (k - K) L]

/-- **A whole turn of phase is no way out.** -/
theorem no_wrap {a b c : ℝ} (a0 : 0 < a) (a1 : a ≤ Real.pi) (b0 : 0 < b) (b1 : b ≤ Real.pi) (c0 : 0 < c) (c1 : c ≤ Real.pi)
    (kept : Complex.exp (-(Complex.I * a)) = Complex.exp (-(Complex.I * (b + c : ℝ)))) : a = b + c := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 kept
  have e : b + c - a = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simp at this; linarith
  have pos := Real.pi_pos
  have lo : (-1 : ℝ) < n := by by_contra h; nlinarith [not_lt.1 h]
  have hi : (n : ℝ) < 1 := by by_contra h; nlinarith [not_lt.1 h]
  have : n = 0 := by
    have a : (-1 : ℤ) < n := by exact_mod_cast lo
    have b : n < (1 : ℤ) := by exact_mod_cast hi
    omega
  rw [this] at e; push_cast at e; linarith

/-- **So the walk never takes one wave of matter to two**, also with the phase kept only up to a whole turn. -/
theorem walk_never_two {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ Real.pi / 2) (k K : Fin 3 → ℝ) : Complex.exp (-(Complex.I * phase μ k)) ≠ Complex.exp (-(Complex.I * (phase μ K + phase μ (k - K) : ℝ))) := by
  have pos (k : Fin 3 → ℝ) : 0 < phase μ k := by
    refine Real.arccos_pos.2 ?_
    have c0 : 0 ≤ Real.cos μ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
    have c1 : Real.cos μ < 1 := by rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1 h0
    nlinarith [(mean_le k).1]
  intro h
  exact (matter_no_room h0 h1 k K).ne (no_wrap (pos _) (Real.arccos_le_pi _) (pos _) (Real.arccos_le_pi _) (pos _) (Real.arccos_le_pi _) h)

/-! ## The full turn -/

open Kronecker in
/-- **One carrier never becomes two.** `T` is the part of an update from one carrier to two. If the update is the same after a full turn, this part is zero, at each rate. -/
theorem one_never_two {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ) (T : Matrix (n × n) n ℂ)
    (turned : (CarrierStatistics.spinRotation S (2 * Real.pi) ⊗ₖ CarrierStatistics.spinRotation S (2 * Real.pi)) * T = T * CarrierStatistics.spinRotation S (2 * Real.pi)) : T = 0 := by
  have two : ((-1 : Matrix n n ℂ) ⊗ₖ (-1 : Matrix n n ℂ)) = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [kroneckerMap_apply, Matrix.neg_apply, neg_mul_neg, one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [CarrierStatistics.two_pi_rotation, two, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one] at turned
  ext i j
  have := congrFun (congrFun turned i) j
  simp only [Matrix.neg_apply] at this
  exact self_eq_neg.1 this

/-! ## Two at one place -/

/-- **Room for two at one site.** The two rest modes have no component in common, each has the rate of a rest record, and two carriers in them are a singlet. -/
theorem two_at_one_place (d : ℝ) : (∀ x, modes d x 0 * modes d x 1 = 0) ∧ ReferenceDetuning.Hw d 0 * modes d = (restEnergy d : ℂ) • modes d ∧ (joint d singlet)ᵀ = -joint d singlet := by
  refine ⟨fun x => ?_, modes_rate d, ?_⟩
  · rcases x with x | x <;> fin_cases x <;> simp [modes]
  · have : singletᵀ = -singlet := by ext i j; fin_cases i <;> fin_cases j <;> simp [singlet, Entanglement.singlet]
    simp only [joint, transpose_mul, transpose_transpose, this, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- **A move that does not read the spin keeps the two together.** Both were in the place wave `f`, and both are in `U f` after it. -/
theorem same_move {X : Type*} [Fintype X] (U : X → X → ℂ) (f : X → ℂ) (χ : Entanglement.State2) :
    Entanglement.move U (Entanglement.pair (fun a b => f a * f b) χ) = Entanglement.pair (fun a b => (∑ x, U a x * f x) * ∑ y, U b y * f y) χ := by
  rw [Entanglement.move_pair]
  congr 1; funext a b
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-! ## A place is not held -/

/-- **On the walk a state at one place has no one phase.** Its amplitude is the same `v` at each momentum. -/
theorem walk_not_at_a_place {μ : ℝ} (hc : Real.cos μ ≠ 0) {v : Sites → ℂ} (hv : v ≠ 0) (ω : ℝ) : ¬∀ k, pair μ k *ᵥ v = Complex.exp (-(Complex.I * ω)) • v := fun h => by
  have a := pair_wave μ 0 hv (h 0)
  have b := pair_wave μ (diagonal Real.pi) hv (h _)
  rw [mean_diagonal, Real.cos_pi] at b
  rw [show mean 0 = 1 by simp [mean]; norm_num] at a
  exact hc (by linarith)

/-- **On the two walls neither.** The rate depends on the momentum on each branch. -/
theorem wall_not_at_a_place (δ E : ℝ) {v : Sites → ℂ} (hv : v ≠ 0) : ¬∀ k, hamiltonian k δ *ᵥ v = E • v := fun h => by
  have b (k) := by
    obtain ⟨a, c, e⟩ := DomainWallSpectrum.kinetic_relations alpha beta gamma k clifford alpha_gamma
    exact DomainWallSpectrum.energy_branches (DomainWallSpectrum.momentum alpha k) beta gamma δ (DomainWallSpectrum.kineticNorm k) E beta_square gamma_square beta_gamma a c e v hv (h k)
  have s0 : DomainWallSpectrum.kineticNorm 0 = 0 := by simp [DomainWallSpectrum.kineticNorm]
  have s1 : DomainWallSpectrum.kineticNorm ![Real.pi / 2, 0, 0] = 1 := by simp [DomainWallSpectrum.kineticNorm, Fin.sum_univ_three]
  have s2 : DomainWallSpectrum.kineticNorm ![Real.pi / 2, Real.pi / 2, 0] = 2 := by simp [DomainWallSpectrum.kineticNorm, Fin.sum_univ_three]; norm_num
  have b0 := b 0
  have b1 := b ![Real.pi / 2, 0, 0]
  have b2 := b ![Real.pi / 2, Real.pi / 2, 0]
  rw [s0] at b0; rw [s1] at b1; rw [s2] at b2
  rcases b0 with x | x <;> rcases b1 with y | y <;> rcases b2 with z | z <;> linarith

/-- **The position in the reading is given and not read.** -/
theorem place_is_given (d : ℝ) (hd : d ≠ 0) (τ : ℝ) (hτ : 0 < τ) (s) : ((restRecord d hd τ hτ).read s).position = 0 := rfl

end E8Transitions.OneToTwo
