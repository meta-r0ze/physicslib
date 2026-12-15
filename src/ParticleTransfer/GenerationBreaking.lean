import ParticleAction.Transfer.ExchangeConventions
import ParticleAction.Transfer.GenerationLink
import ParticleTransfer.PMNSIntervals

/-!
# The reference-only class stabilizer and its conditional link form

A permutation fixing omitted class 0 is identity or the canonical reference
exchange (1 with 2). ChannelSymmetry.flip keeps the lepton axis while hada
moves its carrier to a spinor class. These facts concern the reference-only
internal action. They do not prove a residual symmetry of the joint clock
and reference background: the ParticleAction transported pair differs from the raw clock
pair, and retaining both rays fixes all keys.

z2_form, antisym_eigen and antisym_protected classify links that are assumed
invariant under the reference exchange. shared_state_zero proves the mixing
zero implied by a shared basis state. The supplied PMNS matrix has no zero
entries, so both links cannot share that protected state (pmns_no_shared_state).
These are conditional algebra and a comparison-form no-go, not a selected
mass hierarchy or a physical mu/tau identification.
-/

noncomputable section
namespace ParticleTransfer.GenerationBreaking
open Matrix

/-- **At most a `Z₂` fixes a class.** -/
theorem stabilizer_of_fixed :
    ∀ σ : Equiv.Perm (Fin 3), σ 0 = 0 → σ = 1 ∨ σ = ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange := by decide

/-- `flip` keeps the lepton axis. -/
theorem flip_keeps_axis :
    E8Substrate.ChannelSymmetry.flip ![2, 0, 0, 0] = ![-2, 0, 0, 0] := by decide

/-- `hada` takes the lepton carrier into a spinor class. -/
theorem hada_leaves_axis :
    E8Substrate.ChannelSymmetry.hada ![2, 0, 0, 0] = ![1, 1, 1, 1] ∧
      ![1, 1, 1, 1] ∈ E8Substrate.ChannelSymmetry.carriers 2 := by
  decide +kernel

variable {Y : Matrix (Fin 3) (Fin 3) ℂ}

/-- **The `Z₂`-invariant form.** -/
theorem z2_form (h : ∀ i j, Y (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange i) (ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange j) = Y i j) :
    Y 1 1 = Y 2 2 ∧ Y 0 1 = Y 0 2 ∧ Y 1 0 = Y 2 0 ∧ Y 1 2 = Y 2 1 := by
  have a := h 2 2
  have b := h 0 2
  have c := h 2 0
  have d := h 2 1
  simp [ParticleAction.Transfer.ExchangeConventions.referenceOmittedExchange,Equiv.swap_apply_of_ne_of_ne] at a b c d
  exact ⟨a, b, c, d⟩

/-- The antisymmetric vector `(0, 1, −1)`. -/
def anti : Fin 3 → ℂ := ![0, 1, -1]

theorem antisym_eigen (a b c d : ℂ) :
    !![a, b, b; b, c, d; b, d, c] *ᵥ anti = (c - d) • anti := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, anti] <;> ring

/-- **The antisymmetric state is protected.** -/
theorem antisym_protected (a b c d : ℂ) (v : Fin 3 → ℂ)
    (hdet : (a - (c - d)) * (c + d - (c - d)) - 2 * b ^ 2 ≠ 0)
    (hv : !![a, b, b; b, c, d; b, d, c] *ᵥ v = (c - d) • v) : v = v 1 • anti := by
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  simp [mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  -- q = v 0, p = v 1 + v 2
  have e1 : (a - (c - d)) * v 0 + b * (v 1 + v 2) = 0 := by linear_combination h0
  have e2 : 2 * b * v 0 + (c + d - (c - d)) * (v 1 + v 2) = 0 := by linear_combination h1 + h2
  have hq : (((a - (c - d)) * (c + d - (c - d)) - 2 * b ^ 2)) * v 0 = 0 := by
    linear_combination (c + d - (c - d)) * e1 - b * e2
  have hp : (((a - (c - d)) * (c + d - (c - d)) - 2 * b ^ 2)) * (v 1 + v 2) = 0 := by
    linear_combination (a - (c - d)) * e2 - 2 * b * e1
  have q0 := (mul_eq_zero.mp hq).resolve_left hdet
  have p0 := (mul_eq_zero.mp hp).resolve_left hdet
  ext i; fin_cases i
  · simp [anti, q0]
  · simp [anti]
  · simp [anti]; linear_combination p0

/-- **A shared state does not mix.** If `Ud`'s column `k'` is `c` times `Uu`'s column `k`, the
mixing matrix vanishes in column `k'` away from row `k`. -/
theorem shared_state_zero {n : Type*} [Fintype n] [DecidableEq n] (Uu Ud : Matrix n n ℂ)
    (hu : Uuᴴ * Uu = 1) (k k' : n) (c : ℂ) (hcol : ∀ i, Ud i k' = c * Uu i k) :
    ∀ i, i ≠ k → (Uuᴴ * Ud) i k' = 0 := by
  intro i hi
  have : (Uuᴴ * Ud) i k' = c * (Uuᴴ * Uu) i k := by
    simp only [mul_apply, hcol, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, hu, one_apply_ne hi, mul_zero]

/-- **Every PMNS entry is nonzero.** -/
theorem pmns_all_nonzero (i j : Fin 3) : PMNS.matrix i j ≠ 0 := by
  intro h
  have hb := (PMNSIntervals.squared_entry_bounds i j).1
  rw [h, Complex.normSq_zero] at hb
  fin_cases i <;> fin_cases j <;> norm_num [PMNSIntervals.lower] at hb

/-- **No-go: the supplied PMNS has no shared lepton state.** -/
theorem pmns_no_shared_state (Ue Uν : Matrix (Fin 3) (Fin 3) ℂ) (he : Ueᴴ * Ue = 1)
    (hmix : Ueᴴ * Uν = PMNS.matrix) (k k' : Fin 3) (c : ℂ) :
    ¬ ∀ i, Uν i k' = c * Ue i k := by
  intro hcol
  have hz := shared_state_zero Ue Uν he k k' c hcol (k + 1) (by fin_cases k <;> decide)
  rw [hmix] at hz
  exact pmns_all_nonzero _ _ hz

end ParticleTransfer.GenerationBreaking
