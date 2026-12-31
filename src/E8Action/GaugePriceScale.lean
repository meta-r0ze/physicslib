import E8Action.Execution.ModeRecord
import E8Action.LatticeGibbs

/-!
# The substrate's gauge price scale

PM prices a link configuration by the flags its readouts raise. Three results already in the
library fix the scale with no free parameter:

* `TollAmplitude`: a Toll is counted in expected registrations and survival is `exp(-T)`
  (`beta c_0 = 1`).
* `FlatPersistence.flat_iff`: detecting that a loop is flat needs every colour basis carrier as a
  probe; Economy reads each loop once per tick with that complete set.
* `CommonResponse.stateFlag`: probing a loop of holonomy `U` with carrier `phi` flags with
  probability `|phi - U phi|^2 / 4`.

`basis_flags`: the flags of all basis carriers on a unitary loop sum to `Re tr(1 - U) / 2`. So the
survival weight of a configuration is `exp(-(1/2) S)` with `S = sum Re tr(1 - U)` over the terms of
`LatticeGibbs.action`: `survival_is_gibbs`.

**How often is a triangle in that sum? Six times** (`D4Gauge.tri_card_sixfold`): it has three places to start and two ways
round. So there are two readings, and they are not the same strength.

| Reading | Weight for one triangle | `g²` with the normalization of `ClassicalYangMills` |
| --- | --- | --- |
| Each term is read once (`survival_is_gibbs`) | `3` | `1/3` (`coupling_each_term`) |
| Each triangle is read once (`survival_once`) | `1/2` | `2` (`coupling_once`) |

**The second holds** if what an event is has to be a reading that does not depend on the frame (`LoopReading.one_event`). That is for one set of readers. How many sets read a triangle in one step is supplied, and it sets the strength (`E8Transitions.Readers`). No value of the constants uses either. The usual formula for squares on a
cube, `g² = 4` at `1/2`, does not hold for the triangles of D4.
-/

noncomputable section
namespace E8Action.GaugePriceScale
open Matrix E8Action.CommonResponse

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A unitary matrix's columns have unit norm. -/
theorem column_normSq (U : Matrix n n ℂ) (hu : U ∈ unitary (Matrix n n ℂ)) (a : n) :
    ∑ i, Complex.normSq (U i a) = 1 := by
  have h : (Uᴴ * U) a a = 1 := by rw [show Uᴴ * U = 1 from hu.1, one_apply_eq]
  rw [mul_apply] at h
  have hre := congrArg Complex.re h
  simp only [conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_apply]
  simp [Complex.mul_re]

/-- **The flags of all basis carriers on a unitary loop sum to `Re tr(1 - U) / 2`.** -/
theorem basis_flags (U : Matrix n n ℂ) (hu : U ∈ unitary (Matrix n n ℂ)) :
    ∑ a, stateFlag U (Pi.single a 1) = (trace (1 - U)).re / 2 := by
  have hcol (a : n) : (Pi.single a 1 : n → ℂ) - U *ᵥ Pi.single a 1 = fun i => (1 - U) i a := by
    funext i
    simp [Pi.single_apply, Matrix.one_apply, Matrix.sub_apply]
  have hentry (a : n) : nsq (fun i => (1 - U) i a) =
      1 - 2 * (U a a).re + ∑ i, Complex.normSq (U i a) := by
    rw [Execution.ModeRecord.nsq_eq]
    rw [show (fun i => Complex.normSq ((1 - U) i a)) = fun i =>
        (if i = a then 1 - 2 * (U a a).re else 0) + Complex.normSq (U i a) by
      funext i
      by_cases h : i = a
      · subst h
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.one_re, Complex.one_im, ↓reduceIte]
        ring
      · simp [Matrix.sub_apply, h]]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have ht : (trace (1 - U)).re = ∑ a, (1 - (U a a).re) := by
    simp [Matrix.trace, Matrix.sub_apply, Complex.re_sum]
  unfold stateFlag
  simp only [hcol, hentry, column_normSq U hu]
  rw [ht, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Survival of a probed configuration is the Gibbs weight at `beta = 1/2`.** The Toll of a
triangle is the sum of its basis-carrier flags (each registration counted once, `beta c_0 = 1`). -/
theorem survival_is_gibbs {N : ℕ} (X : Finset (Fin 4 → ℝ))
    (U : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → Matrix (Fin N) (Fin N) ℂ) (h : ℝ)
    (hu : ∀ x (p : (Fin 4 → Fin 3) × (Fin 4 → Fin 3)),
      LinkConsistency.holonomy U x (VaryingFields.rv p.1) (VaryingFields.rv p.2) h ∈
        unitary (Matrix (Fin N) (Fin N) ℂ)) :
    Real.exp (-(∑ x ∈ X, ∑ p ∈ D4Gauge.tri, ∑ a, stateFlag
      (LinkConsistency.holonomy U x (VaryingFields.rv p.1) (VaryingFields.rv p.2) h)
      (Pi.single a 1))) = Real.exp (-(1 / 2) * LatticeGibbs.action X U h) := by
  congr 1
  have e : (∑ x ∈ X, ∑ p ∈ D4Gauge.tri, ∑ a, stateFlag
      (LinkConsistency.holonomy U x (VaryingFields.rv p.1) (VaryingFields.rv p.2) h)
      (Pi.single a 1)) = ∑ x ∈ X, ∑ p ∈ D4Gauge.tri,
      (trace (1 - LinkConsistency.holonomy U x (VaryingFields.rv p.1)
        (VaryingFields.rv p.2) h)).re / 2 :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => basis_flags _ (hu x p)
  rw [e, LatticeGibbs.action]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **Each triangle once.** The flags of the six terms of a triangle count as one reading. -/
theorem survival_once (S flags : ℝ) (h : flags = S / 2) : Real.exp (-(flags / 6)) = Real.exp (-(1 / 12) * S) := by
  rw [h]; congr 1; ring

/-- The bill of a place is the density of `LinkConsistency.linkDensity` at `β = 1/g²` on a cell of volume two. If it is `w` for each term of the sum, this gives `g²`. -/
theorem coupling_of_weight {g w S : ℝ} (hg : g ≠ 0) (hw : w ≠ 0) (hS : S ≠ 0) :
    2 * ((1 / g ^ 2) / 12 * S) = w * S ↔ g ^ 2 = 1 / (6 * w) := by
  have h2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]; field_simp; ring

theorem coupling_each_term {g S : ℝ} (hg : g ≠ 0) (hS : S ≠ 0) : 2 * ((1 / g ^ 2) / 12 * S) = 1 / 2 * S ↔ g ^ 2 = 1 / 3 := by
  rw [coupling_of_weight hg (by norm_num) hS]; norm_num

theorem coupling_once {g S : ℝ} (hg : g ≠ 0) (hS : S ≠ 0) : 2 * ((1 / g ^ 2) / 12 * S) = 1 / 12 * S ↔ g ^ 2 = 2 := by
  rw [coupling_of_weight hg (by norm_num) hS]; norm_num

end E8Action.GaugePriceScale
