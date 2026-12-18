import ParticleAction.Transfer.ExchangeConventions
import E8Constants.OnShell
import ParticleTransfer.GenerationBreaking
import PersistenceMechanics.SelectionSymmetry

/-!
# A conditional reference-pair balance

In omitted-class coordinates the reference exchange is
ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange. A state invariant under it has
v1 = v2 (`reference_omitted_invariant_iff`). The reference's state is invariant directly: it carries
only its axis, which the exchange fixes, and its neutral endpoint has no gauge response
(ParticleConstants `NeutralRows.gauge_fixed`). The cost route below (`reference_omitted_pair_balance`)
is an alternative that needs invariance and uniqueness as hypotheses. This
permutation is NOT the raw clock exchange. Keeping both clock and reference
rays fixes all ParticleAction keys instead (TrialityWalk.reference_ray_fixes_generations).

balanced_rows_of_reference_pair additionally takes a phased column relation
to the supplied matrix rows. On the omitted chart the exchanged rows are mu and tau
(`LeptonRoutes.reference_exchange_mu_tau`). Taking the reference column as nu2 is an
application input (neutral column labels: ParticleConstants TODO, "Neutrino rows"). No physical key ordering is
selected. ParticleAction.Transfer.ExchangeConventions.reference_transport gives the exact key pair.
The canonical all-time single-frequency theorem is E8Constants.OnShell.

column2_difference gives the standard-parameter balance equation; paper_on_rule
checks the defined PMNS matrix exactly. column2_difference_conj and
conjugate_cost_tie show that this equation and squared-entry costs do not
select a CP sign. The sign follows from the quark sign through the readout
(`FlavorCurrent.lepton_readout_reverses`). Neither this balance nor its CP branch derives a physical generator.
-/

noncomputable section
namespace ParticleTransfer.ReferenceFlavor
open Complex

/-- **`Z₂`-invariant generation states are `(x, y, y)`.** -/
theorem reference_omitted_invariant_iff (v : Fin 3 → ℂ) :
    (∀ i, v (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange i) = v i) ↔ v 1 = v 2 := by
  constructor
  · intro h; have := h 2; simpa [ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange] using this
  · intro h i; fin_cases i <;> simp [ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange,h, Equiv.swap_apply_of_ne_of_ne]

/-- **The μ–τ balance is forced by Economy.** If the reference's generation state `v` is the
unique least-cost state of a cost invariant under the residual `Z₂` (the generation swap
`1 ↔ 2`), then `v` is `Z₂`-fixed, `v 1 = v 2`, and hence `|U_μk| = |U_τk|` (`balanced_rows_of_reference_pair`).
This reduces the "the residual `Z₂` acts on the reference" premise to invariant-cost +
unique-minimizer (`PersistenceMechanics.SelectionSymmetry.unique_minimizer_fixed`) — a **discrete**
symmetry. Invariance and uniqueness are explicit inputs, not derived here. -/
theorem reference_omitted_pair_balance (cost : (Fin 3 → ℂ) → ℝ) (v : Fin 3 → ℂ)
    (hcost : ∀ w : Fin 3 → ℂ, cost (fun i => w (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange i)) = cost w)
    (hmin : ∀ w, cost v ≤ cost w)
    (huniq : ∀ w, (∀ u, cost w ≤ cost u) → w = v) :
    v 1 = v 2 := by
  have hfix : (fun i => v (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange i)) = v :=
    PersistenceMechanics.SelectionSymmetry.unique_minimizer_fixed cost
      (fun w : Fin 3 → ℂ => fun i => w (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange i)) hcost v hmin huniq
  exact (reference_omitted_invariant_iff v).mp (fun i => congrFun hfix i)

/-- **The reference column is μ–τ balanced.** -/
theorem balanced_rows_of_reference_pair (U : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 3) (v : Fin 3 → ℂ) (d : Fin 3 → ℂ)
    (hd : ∀ i, normSq (d i) = 1) (hcol : ∀ i, U i k = d i * v i) (hv : v 1 = v 2) :
    normSq (U 1 k) = normSq (U 2 k) := by
  rw [hcol, hcol, map_mul, map_mul, hd, hd, hv]

/-- **The column-2 difference.** -/
theorem column2_difference (c12 s12 c23 s23 s13 : ℝ) (u : ℂ) (hu : normSq u = 1) :
    normSq ((c12 : ℂ) * c23 - (s12 : ℂ) * s23 * s13 * u) -
        normSq (-(c12 : ℂ) * s23 - (s12 : ℂ) * c23 * s13 * u) =
      (c12 ^ 2 - s12 ^ 2 * s13 ^ 2) * (c23 ^ 2 - s23 ^ 2) - 4 * c12 * s12 * c23 * s23 * s13 * u.re := by
  rw [normSq_apply] at hu
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, neg_re, neg_im, ofReal_re,
    ofReal_im]
  linear_combination (s12 ^ 2 * s13 ^ 2 * (s23 ^ 2 - c23 ^ 2)) * hu

/-- **The persistence balance is blind to the CP sign.** The column-2 difference
`|U_μ2|² − |U_τ2|²` depends only on `u.re = cos δ`, so a phase `u` and its
conjugate (`δ ↦ −δ`) give the same value. The sum rule therefore fixes `cos δ`
(hence `|δ|`) and **cannot** select the `sin δ` branch: `selectedCPBranch` is a
substrate-orientation input, not a consequence of the reference balance. -/
theorem column2_difference_conj (c12 s12 c23 s23 s13 : ℝ) (u : ℂ) (hu : normSq u = 1) :
    normSq ((c12 : ℂ) * c23 - (s12 : ℂ) * s23 * s13 * star u) -
        normSq (-(c12 : ℂ) * s23 - (s12 : ℂ) * c23 * s13 * star u) =
      normSq ((c12 : ℂ) * c23 - (s12 : ℂ) * s23 * s13 * u) -
        normSq (-(c12 : ℂ) * s23 - (s12 : ℂ) * c23 * s13 * u) := by
  have hu' : normSq (star u) = 1 := by
    change normSq (starRingEnd ℂ u) = 1
    rw [Complex.normSq_conj, hu]
  rw [column2_difference c12 s12 c23 s23 s13 (star u) hu',
      column2_difference c12 s12 c23 s23 s13 u hu]
  have hre : (star u).re = u.re := RCLike.conj_re u
  rw [hre]

/-- **Every mixing probability is blind to the CP-sign flip.** Each `ckm` entry is
`A + B·u` (or `A + B·ū`) with real `A, B`, so its squared modulus depends only on
`Re u = cos δ`. Replacing `δ ↦ −δ` (i.e. `u ↦ ū`) leaves every `|V_ij|²` unchanged.
Only the Jarlskog (hence CP violation) changes sign. So no mixing probability can
select the branch; the branch is an orientation, not a fit. -/
theorem ckm_normSq_conj (c12 s12 c23 s23 c13 s13 : ℝ) (u : ℂ) (i j : Fin 3) :
    normSq (CKM.ckm c12 s12 c23 s23 c13 s13 (star u) i j) =
      normSq (CKM.ckm c12 s12 c23 s23 c13 s13 u i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [CKM.ckm, normSq_apply]

/-- **A mixing-based cost cannot select the CP branch.** Any cost that depends only on the
squared moduli of the mixing matrix is invariant under `u ↦ ū` (`ckm_normSq_conj`), so the two
CP branches tie: a conjugation-invariant cost has **no unique minimizer** and cannot pick a sign
(the same obstruction as `ReferenceSelection.invariant_cost_tie` on the link side).
A reference orientation needs a physical assignment to the ports of
`oriented_ports` to determine the sign. -/
theorem conjugate_cost_tie (cost : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (hcost : ∀ m m', (∀ i j, m i j = m' i j) → cost m = cost m')
    (c12 s12 c23 s23 c13 s13 : ℝ) (u : ℂ) :
    cost (fun i j => normSq (CKM.ckm c12 s12 c23 s23 c13 s13 u i j)) =
      cost (fun i j => normSq (CKM.ckm c12 s12 c23 s23 c13 s13 (star u) i j)) := by
  apply hcost
  intro i j
  exact (ckm_normSq_conj c12 s12 c23 s23 c13 s13 u i j).symm

/-- **The paper's PMNS matrix satisfies the rule exactly.** With `δ` fixed by the sum rule
(`PMNS.cosDelta`), `|U_μ2|² = |U_τ2|²`. -/
theorem paper_on_rule :
    normSq (PMNS.matrix 1 1) = normSq (PMNS.matrix 2 1) := by
  rw [PMNSIntervals.normSq_expected, PMNSIntervals.normSq_expected]
  simp only [PMNSIntervals.expected, PMNSIntervals.crossTerm_exact, PMNSIntervals.ruleNum]
  simp
  ring


/-- The difference between opposite quarter-turn comparisons reads the
oriented quartet. This needs a physical choice of which port is positive
and coherent access to both products. -/
theorem oriented_ports (V : Fin 3 → Fin 3 → ℂ) :
    let a := V 0 0 * V 1 1
    let b := V 0 1 * V 1 0
    normSq (a + I*b) - normSq (a - I*b) = 4 * CKM.jarlskog V := by
  simp [normSq_apply, CKM.jarlskog, mul_re, mul_im]
  ring

/-- Sector phases can be conjugated independently while preserving
all entry weights and the real part of the phase. -/
theorem reverse_branch (c s b t h j : ℝ) (u : ℂ) (hs : c^2+s^2=1) :
    let V := CKM.ckm c s b t h j
    (∀ i k, normSq (V (star u) i k) = normSq (V u i k)) ∧
    (star u).re = u.re ∧ CKM.jarlskog (V (star u)) = -CKM.jarlskog (V u) := by
  refine ⟨ckm_normSq_conj _ _ _ _ _ _ _ , by simp, ?_⟩
  rw [CKM.jarlskog_ckm _ hs, CKM.jarlskog_ckm _ hs]
  simp

end ParticleTransfer.ReferenceFlavor
