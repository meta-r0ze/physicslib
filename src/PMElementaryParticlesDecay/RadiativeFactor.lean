import PMElementaryParticlesDecay.MuonRate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The muon's rate over the neutrino-pair mass

The photon touches only the mu-e line: the neutrino pair is neutral. So the radiative factor is
computed at fixed pair mass `q`, then integrated over `q` (`PairTransport.timelike_pair`: the pair
average depends only on `q`). This module gives the tree level of that split.

With `y = q^2/m^2` and a massless electron, `q^2 = m^2 - 2 m E`, so `E = m (1 - y)/2` and
`dE = (m/2) dy`.

* `rate_in_pair_mass`: `MuonRate.rate` in the variable `y` is `G^2 m^5/(192 pi^3) * F0 y`, with
  `F0 y = 2 (1 - y)^2 (1 + 2 y)`: the tree weight of the vector of mass^2 `y`, uniform in `y`
  (the Fermi contact has a constant propagator).
* `F0_integral`: `int_0^1 F0 = 1`, the `192 pi^3` normalization in the new variable.

At one loop the weight becomes `F0 - (alpha/2 pi) F1` with the abelian heavy-to-light function
`F1`; `int_0^1 F1 = pi^2 - 25/4` (`tools/radiative_factorization_check.py`). Deriving `F1` on the
substrate is open (TODO, radiative factor).
-/

noncomputable section
namespace PMElementaryParticlesDecay.RadiativeFactor
open PMElementaryParticles

/-- Tree weight of `mu -> e + (vector of mass^2 y m^2)`, V-A, massless electron. -/
def F0 (y : ℝ) : ℝ := 2 * (1 - y) ^ 2 * (1 + 2 * y)

/-- **The muon's electron spectrum in the pair-mass variable.** -/
theorem rate_in_pair_mass (G m y : ℝ) :
    MuonRate.rate G m (m * (1 - y) / 2) * (m / 2) =
      G ^ 2 * m ^ 5 / (192 * Real.pi ^ 3) * F0 y := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold MuonRate.rate F0
  first | (field_simp; ring) | field_simp | ring

/-- **The tree weight integrates to one.** -/
theorem F0_integral : ∫ y in (0 : ℝ)..1, F0 y = 1 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => 2 * y - 2 * y ^ 3 + y ^ 4) (F0 x) x := by
    intro x _
    have h := (((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 3 x).const_mul 2)).add
      (hasDerivAt_pow 4 x)
    convert h using 1
    unfold F0
    first | ring | (norm_num; ring) | norm_num | (simp; ring)
  have hc : Continuous F0 := by unfold F0; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
  norm_num

end PMElementaryParticlesDecay.RadiativeFactor
