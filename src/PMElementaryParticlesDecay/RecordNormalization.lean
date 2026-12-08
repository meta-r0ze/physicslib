import PMAction.AmplitudeTrace

/-!
# The flux and the invariant measure are the records' normalization (bridge task B2)

A record has unit norm (PMAction `Execution.ModeRecord`: the feedback reads the norm relative to the
start; `AmplitudeTrace.Basis`: an orthonormal family). The amplitude of `MuonRate` is written with
the relativistic spinors `√(2p₀) e` (`AmplitudeTrace.norm`). The two differ by a real factor per
external state:

* `amp_norm`: the amplitude of the `2E` spinors is `√(2E_k)√(2E_p)√(2E_e)√(2E_b)` times the amplitude
  of the unit (record) spinors, for every spin label;
* `normSq_amp_norm`: so its square carries `(2E_k)(2E_p)(2E_e)(2E_b)`;
* `rate_in_records`: dividing the relativistic spin sum by the parent's `2m` (the flux, at rest
  `E_p = m`) and by each daughter's `2E` (the invariant measure `d³p/((2π)³ 2E)`) gives exactly the
  spin sum of the record amplitude.

So the flux `1/(2m)` and the `1/(2E)` of each daughter measure are not inputs: they undo the `2E`
normalization of the spinors, and a rate written in records has none of them. What stays is the
counting `d³p/(2π)³` of the final momenta (`PMAction.StateCounting`, bridge task B1).
-/

noncomputable section
namespace PMElementaryParticlesDecay.RecordNormalization
open PMAction PMAction.AmplitudeTrace

variable {ιk ιp ιe ιb : Type*} [Fintype ιk] [Fintype ιp] [Fintype ιe] [Fintype ιb]

/-- The product of the four square-root normalizations. -/
def scale (pk pp pe pb : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (2 * pk 0) * Real.sqrt (2 * pp 0) * Real.sqrt (2 * pe 0) * Real.sqrt (2 * pb 0)

omit [Fintype ιk] [Fintype ιp] [Fintype ιe] [Fintype ιb] in
/-- **The `2E` amplitude is the record amplitude times the four normalizations.** -/
theorem amp_norm (G : ℝ) (pk pp pe pb : Fin 4 → ℝ) (ek : ιk → Fin 4 → ℂ) (ep : ιp → Fin 4 → ℂ)
    (ee : ιe → Fin 4 → ℂ) (eb : ιb → Fin 4 → ℂ) (x : (ιk × ιp) × (ιe × ιb)) :
    amp G (norm pk ek) (norm pp ep) (norm pe ee) (norm pb eb) x =
      (scale pk pp pe pb : ℂ) * amp G ek ep ee eb x := by
  unfold amp AmplitudeTrace.norm bar scale
  simp only [star_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_vecMul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  push_cast
  ring

omit [Fintype ιk] [Fintype ιp] [Fintype ιe] [Fintype ιb] in
/-- **The square carries `(2E_k)(2E_p)(2E_e)(2E_b)`.** -/
theorem normSq_amp_norm (G : ℝ) (pk pp pe pb : Fin 4 → ℝ) (hk : 0 ≤ pk 0) (hp : 0 ≤ pp 0)
    (he : 0 ≤ pe 0) (hb : 0 ≤ pb 0) (ek : ιk → Fin 4 → ℂ) (ep : ιp → Fin 4 → ℂ)
    (ee : ιe → Fin 4 → ℂ) (eb : ιb → Fin 4 → ℂ) (x : (ιk × ιp) × (ιe × ιb)) :
    Complex.normSq (amp G (norm pk ek) (norm pp ep) (norm pe ee) (norm pb eb) x) =
      (2 * pk 0) * (2 * pp 0) * (2 * pe 0) * (2 * pb 0) *
        Complex.normSq (amp G ek ep ee eb x) := by
  rw [amp_norm, Complex.normSq_mul, Complex.normSq_ofReal]
  have h1 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * pk 0 by linarith)
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * pp 0 by linarith)
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * pe 0 by linarith)
  have h4 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 * pb 0 by linarith)
  unfold scale
  rw [show Real.sqrt (2 * pk 0) * Real.sqrt (2 * pp 0) * Real.sqrt (2 * pe 0) *
      Real.sqrt (2 * pb 0) * (Real.sqrt (2 * pk 0) * Real.sqrt (2 * pp 0) * Real.sqrt (2 * pe 0) *
        Real.sqrt (2 * pb 0)) =
      (Real.sqrt (2 * pk 0) * Real.sqrt (2 * pk 0)) * (Real.sqrt (2 * pp 0) * Real.sqrt (2 * pp 0)) *
        (Real.sqrt (2 * pe 0) * Real.sqrt (2 * pe 0)) * (Real.sqrt (2 * pb 0) * Real.sqrt (2 * pb 0))
      by ring, h1, h2, h3, h4]

/-- **The rate in records.** The relativistic spin sum over the flux `2E_p` and the three daughter
measures `2E` is the record spin sum. -/
theorem rate_in_records (G : ℝ) (pk pp pe pb : Fin 4 → ℝ) (hk : 0 < pk 0) (hp : 0 < pp 0)
    (he : 0 < pe 0) (hb : 0 < pb 0) (ek : ιk → Fin 4 → ℂ) (ep : ιp → Fin 4 → ℂ)
    (ee : ιe → Fin 4 → ℂ) (eb : ιb → Fin 4 → ℂ) :
    (∑ x, Complex.normSq (amp G (norm pk ek) (norm pp ep) (norm pe ee) (norm pb eb) x)) /
        ((2 * pp 0) * ((2 * pk 0) * (2 * pe 0) * (2 * pb 0))) =
      ∑ x, Complex.normSq (amp G ek ep ee eb x) := by
  simp only [normSq_amp_norm G pk pp pe pb hk.le hp.le he.le hb.le, ← Finset.mul_sum]
  have h : (2 * pp 0) * ((2 * pk 0) * (2 * pe 0) * (2 * pb 0)) ≠ 0 := by positivity
  rw [div_eq_iff h]
  ring

end PMElementaryParticlesDecay.RecordNormalization
