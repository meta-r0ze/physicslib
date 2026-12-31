import E8Substrate.Selection
import E8Substrate.Impedance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Function.Iterate

/-! Conditional physical bridges. Dynamics, observations, statistical weights,
and electromagnetic matching are separate inputs; none is inferred from the
word "persistence". These theorems do not construct a quantum field theory. -/
noncomputable section
open scoped BigOperators
namespace E8Substrate

/-- An autonomous reversible evolution preserves distinguishability at every
specified time. The specified time is essential: periodic states do not encode
how many cycles have elapsed. -/
theorem reversible_history {S : Type*} (U : Equiv.Perm S) (t : ℕ)
    {x y : S} (h : (U^[t]) x = (U^[t]) y) : x = y :=
  U.injective.iterate t h

/-- Conditional rank selection: rank minimization supplies the upper bound. The
divisibility hypothesis is discharged for even unimodular lattices by
`E8Substrate.RankEight.minimal_rank_eight_of_lattice`. -/
theorem minimal_rank_eight {n : ℕ} (hn : 0 < n) (hdiv : 8 ∣ n)
    (hminimal : n ≤ 8) : n = 8 := by
  obtain ⟨k, hk⟩ := hdiv
  omega

/-- Positive factorized weights give additive negative log weight. This is a
conditional identity, not a derivation of statistical independence. -/
theorem factorized_action {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) :
    -Real.log (∏ i, w i) = ∑ i, -Real.log (w i) := by
  rw [Real.log_prod (fun i _ => ne_of_gt (hw i))]
  simp only [Finset.sum_neg_distrib]

/-- The full six-term model can be realized by positive relative weights.
Weights exceeding one are allowed: these are not individual probabilities. -/
def pillarTerms (p : Parameters) : Fin 6 → ℝ :=
  ![capacityTerm p, mapTerm p, protocolTerm p, governorTerm p, tollTerm p, marginTerm p]

theorem pillar_sum (p : Parameters) : (∑ i, pillarTerms p i) = impedance p := by
  simp [pillarTerms, Fin.sum_univ_succ, impedance]
  ring

/-- Counts for an explicit uniform three-leg trial sample space. Selecting
this sample space and event is a modelling choice, not a consequence of triality. -/
abbrev TollSampleSpace := Fin 32 × Fin 32 × Fin 32 × Fin 5 × Fin 172
abbrev TollBoundaryWitness := Fin 2 × Fin 167

def embedTollBoundary (v : TollBoundaryWitness) : TollSampleSpace :=
  (0, 0, ⟨v.1.val, by omega⟩, 0, ⟨v.2.val + 5, by omega⟩)

theorem embedTollBoundary_injective : Function.Injective embedTollBoundary := by
  intro a b h
  have h1 := congrArg (fun x : TollSampleSpace => x.2.2.1.val) h
  have h2 := congrArg (fun x : TollSampleSpace => x.2.2.2.2.val) h
  apply Prod.ext
  · apply Fin.ext
    exact h1
  · apply Fin.ext
    dsimp [embedTollBoundary] at h2
    omega

def tollBoundaryEvent : Finset TollSampleSpace := Finset.univ.image embedTollBoundary

theorem toll_event_card : tollBoundaryEvent.card = 334 := by
  rw [tollBoundaryEvent, Finset.card_image_of_injective _ embedTollBoundary_injective]
  simp

/-- Uniform mass of the specified event equals the baseline Toll term. -/
theorem uniform_toll :
    (tollBoundaryEvent.card : ℝ) / Fintype.card TollSampleSpace = tollTerm baseline := by
  rw [toll_event_card]
  norm_num [TollSampleSpace, tollTerm, baseline, Parameters.nodeCapacity, Parameters.resolution]

/-- In rationalized natural units, the Maxwell coefficient is g⁻².
Matching Zgeo = 4π/g² implies α⁻¹ = Zgeo when α = g²/(4π).
Both the Maxwell normalization and the matching equation are hypotheses. -/
theorem electromagnetic_matching (gSquared Z : ℝ) (_hg : 0 < gSquared)
    (hmatch : 4 * Real.pi / gSquared = Z) :
    (gSquared / (4 * Real.pi))⁻¹ = Z := by
  rw [inv_div]
  exact hmatch

/-- A general matching coefficient is not fixed by positivity. -/
theorem matching_coefficient (gSquared Z C : ℝ) (hg : 0 < gSquared)
    (hZ : 0 < Z) (hmatch : Z = C / gSquared) :
    (gSquared / (4 * Real.pi))⁻¹ = (4 * Real.pi / C) * Z := by
  have hC : C ≠ 0 := by
    intro hc
    rw [hc, zero_div] at hmatch
    linarith
  rw [hmatch, inv_div]
  field_simp

/-- **The infrared electromagnetic response does not fix the coupling.** The substrate
*computes* the optical response — the local index `n = ν/(ν−K)`, i.e. the reciprocal clock
speed (`E8Action.SpatialResponse.localIndex_eq_inv_clock`) — but converting a response into the
physical coupling `α` needs a matching coefficient, which positivity leaves free
(`matching_coefficient`). For every positive geometric index `Z` and coupling `gSquared` there is
a coefficient `C` with `Z = C / gSquared`, so no response computation alone pins `α`: the
normalized response (the Maxwell matching law) is a **model input**. -/
theorem response_leaves_matching_free (gSquared Z : ℝ) (_hg : 0 < gSquared) :
    ∃ C : ℝ, Z = C / gSquared :=
  ⟨Z * gSquared, by field_simp⟩

/-- Given the electromagnetic matching postulate, the physical inverse
coupling inherits the already verified numerical enclosure. -/
theorem physical_inverse_coupling_bounds (gSquared : ℝ) (hg : 0 < gSquared)
    (hmatch : 4 * Real.pi / gSquared = geometricIndex) :
    (137.035999212381397211 : ℝ) < (gSquared / (4 * Real.pi))⁻¹ ∧
    (gSquared / (4 * Real.pi))⁻¹ < (137.035999212381397213 : ℝ) := by
  rw [electromagnetic_matching gSquared geometricIndex hg hmatch]
  exact geometricIndex_bounds

end E8Substrate
