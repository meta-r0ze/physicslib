import PMAction.ModeRecord
import PMAction.LatticeGibbs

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
survival weight of a configuration is `exp(-(1/2) S)` with `S = sum Re tr(1 - U)`, the D4 lattice
action (`LatticeGibbs.action`): `survival_is_gibbs`. The gauge coupling is `beta = 1/2` on
`Re tr(1 - U)`; in the usual normalization `beta_W (1 - Re tr U / N)` this is `beta_W = N / 2`
(`3/2` for colour). That is the strong-coupling side, where the Wilson-loop area law holds at
leading order of the character expansion; a proof of the area law at this `beta` is not here.
-/

noncomputable section
namespace PMAction.GaugePriceScale
open Matrix PMAction.CommonResponse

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
    simp [Matrix.mulVec_single_one, Matrix.transpose_apply, Pi.single_apply, Matrix.one_apply,
      Matrix.sub_apply]
  have hentry (a : n) : nsq (fun i => (1 - U) i a) =
      1 - 2 * (U a a).re + ∑ i, Complex.normSq (U i a) := by
    rw [ModeRecord.nsq_eq]
    rw [show (fun i => Complex.normSq ((1 - U) i a)) = fun i =>
        (if i = a then 1 - 2 * (U a a).re else 0) + Complex.normSq (U i a) by
      funext i
      by_cases h : i = a
      · subst h
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.one_re, Complex.one_im, ↓reduceIte]
        ring
      · simp [Matrix.sub_apply, Matrix.one_apply, h]]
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

end PMAction.GaugePriceScale
