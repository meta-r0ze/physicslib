import PMFermionConstants.SectorCapacity
import PMFermionConstants.ColourRecord
import PersistenceMechanics.ImpedanceMatching
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PMAction.RestorationResponse
/-!
# Subsystem C: transmission amplitude and the coupling readout

`amplitude`, `amplitude_sq`, `amplitude_bounds`: the power-normalized transmission amplitude of the
Rule 3 ledger (`Pr^2 + PT = P`). `CouplingReadout`, `coupling_from_response`: the coupling `y` is
that amplitude. `ZeroReserveIdentification`, `zero_reserve_unit`, `zero_reserve_readout`: a zero
reserve gives `y = 1` (a t-row `model` premise). `admissible_coupling`, `coupling_bounds`: `0 < y <= 1`.
-/
noncomputable section
namespace PMFermionConstants.MassInterface
open PMElementaryParticles
open PersistenceMechanics PMSubstrate
open ImpedanceMatching

/-- Power-normalized amplitude, not the unnormalized voltage coefficient. -/
def amplitude (source load : ℝ) : ℝ := 2*Real.sqrt (source*load)/(source+load)

theorem amplitude_sq {s l : ℝ} (hs : 0<s) (hl : 0<l) : amplitude s l^2=transmission s l := by
 rw [transmission_formula hs hl]
 unfold amplitude
 rw [div_pow,mul_pow,Real.sq_sqrt (mul_pos hs hl).le]
 ring

theorem amplitude_bounds {s l : ℝ} (hs : 0<s) (hl : 0<l) :
 0<amplitude s l ∧ amplitude s l≤1 := by
 have hp : 0<amplitude s l := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hs hl))) (add_pos hs hl)
 have hb := (transmission_bounds hs hl).2
 rw [← amplitude_sq hs hl] at hb
 exact ⟨hp,by nlinarith⟩

theorem amplitude_one_iff {s l : ℝ} (hs : 0<s) (hl : 0<l) : amplitude s l=1 ↔ s=l := by
 have ha := amplitude_bounds hs hl
 have hsq := amplitude_sq hs hl
 have ht := perfect_matching_iff hs hl
 constructor
 · intro h; have := ht.1 (by rw [←hsq,h]; norm_num); exact this.symm
 · intro h; have := ht.2 h.symm; nlinarith

/-- Link-to-interface readout. A consequence of the response law: see
`coupling_from_response`. It selects no Yukawa value by itself. -/
def CouplingReadout (y source load : ℝ) : Prop := y=amplitude source load

/-- **The coupling is the amplitude that carries the transmitted power.** Rule 3 gives
the transmitted power fraction `T`. Paper II's response scaling (`response_smul`, the
same law `PMConstants.ReflectionCharge.reflected_response` uses for the reflected part)
says a field `y * psi` has `y^2` times the response of `psi`. The mass law `m = y v / sqrt 2`
makes `y` the amplitude factor. So a nonnegative `y` that carries exactly the transmitted
response is `amplitude s l`: `CouplingReadout` is a consequence, not a premise. -/
theorem coupling_from_response {ι : Type*} [Fintype ι] [DecidableEq ι]
 (U : Matrix ι ι ℂ) (ψ : ι → ℂ) {y s l : ℝ} (hs : 0<s) (hl : 0<l) (hy0 : 0≤y)
 (hψ : PMAction.CommonResponse.stateFlag U ψ≠0)
 (hT : PMAction.CommonResponse.stateFlag U ((y:ℂ)•ψ)=transmission s l*PMAction.CommonResponse.stateFlag U ψ) :
 CouplingReadout y s l := by
 rw [PMAction.RestorationResponse.response_smul,Complex.normSq_ofReal] at hT
 have hsq : y*y=transmission s l := mul_right_cancel₀ hψ hT
 have ha := amplitude_bounds hs hl
 have h2 := amplitude_sq hs hl
 have h3 : (y-amplitude s l)*(y+amplitude s l)=0 := by linear_combination hsq-h2
 change y=amplitude s l
 rcases mul_eq_zero.1 h3 with h | h
 · linarith
 · exfalso; linarith [ha.1]

theorem coupling_bounds {y s l : ℝ} (hs : 0<s) (hl : 0<l) (hy : CouplingReadout y s l) :
 0<y ∧ y≤1 ∧ (y=1 ↔ s=l) := by
 change y=amplitude s l at hy
 rw [hy]
 exact ⟨(amplitude_bounds hs hl).1,(amplitude_bounds hs hl).2,amplitude_one_iff hs hl⟩

theorem zero_reserve_unit {P y s l : ℝ} (hP : 0<P) (hs : 0<s) (hl : 0<l)
 (hy : CouplingReadout y s l) (had : Admissible P 0 s l) : s=l ∧ y=1 := by
 have hm := zero_reserve_matched hP hs hl had
 exact ⟨hm.symm,(coupling_bounds hs hl hy).2.2.2 hm.symm⟩

/-- Named physical premise: no resource is reserved for reflected load. -/
def ZeroReserveIdentification (reserve : ℝ) : Prop := reserve=0

theorem zero_reserve_readout {P reserve y s l : ℝ} (hP : 0<P) (hs : 0<s) (hl : 0<l)
 (hy : CouplingReadout y s l) (hz : ZeroReserveIdentification reserve)
 (had : Admissible P reserve s l) : s=l ∧ y=1 := by
 change reserve=0 at hz
 rw [hz] at had
 exact zero_reserve_unit hP hs hl hy had

theorem admissible_coupling {P B y s l : ℝ} (hP : 0<P) (hs : 0<s) (hl : 0<l)
 (hy : CouplingReadout y s l) : Admissible P B s l ↔ Real.sqrt (1-B/P)≤y := by
 change y=amplitude s l at hy
 rw [Admissible,reflected,admissible_iff_transmission hP]
 rw [Real.sqrt_le_left ((coupling_bounds hs hl hy).1.le),hy,amplitude_sq hs hl]

end PMFermionConstants.MassInterface
