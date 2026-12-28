import E8Transitions.SecondOrder
import HadronConstants.CompositeMasses

/-!
# What can cross between two nucleons

A proton and a neutron are near each other. A record leaves one and enters the other. What can it be, and with what amplitude?

**1. What crosses has no colour** (`crosses_colourless`). If the nucleon that is left has no colour, then what left has none. So one quark can not cross (`quark_stays`), but a quark and an antiquark of one colour can.

**2. The least that makes a proton a neutron** (`one_slot`, `charge_crosses`). The two differ in one slot only: a u in the place of a d. So a proton becomes a neutron if a u and an anti-d of that colour leave it. This pair has no colour, the charge `1`, and no baryon and no lepton number. These are the labels of `π⁺`.

**3. It can not leave for good** (`not_open`). A neutron and a `π⁺` cost more than a proton. So the crossing has a state between, which is off its bill.

**4. The amplitude** (`crossing`). One step out and one step in are two steps of one unit, so `E8Transitions.SecondOrder` has the coupling. There are two orders: the proton gives a `π⁺`, or the neutron gives a `π⁻`. Their gaps are `ω + δ` and `ω − δ`, with `ω` the bill of the pion and `δ` that by which the neutron costs more. The two together are `−2 v² ω/(ω² − δ²)`.

**5. The range** (`as_range`). Let the pion move as a free wave, `ω² = k² + M²`, with the usual weight of one unit in a wave, `v² = f²/2ω`. Then the coupling is `−f²/(k² + M² − δ²)`. **This falls off over the distance `1/√(M² − δ²)`**, a little longer than one over the mass of the pion. `range_real`: this is real, since `δ` is far below `M`.

**Limits.** The nucleons do not move while the pion crosses. The size `f` is not derived, and neither is how it depends on the spins and on `k`. The two names `v² = f²/2ω` and `ω² = k² + M²` are premises. The masses are the rows of HadronConstants. It is not said which of the three modes of `PersistenceMechanics.InformationTransfer` this is.
-/

noncomputable section
namespace HadronTransfer.NucleonExchange
open HadronSubstrate HadronSubstrate.Composite HadronConstants Matrix

/-! ## 1. Colour -/

theorem colour_adds (x y : Composite) (k : Fin 3) : colourCount (x ++ y) k = colourCount x k + colourCount y k := by simp [colourCount]

/-- **What crosses has no colour**: `x` leaves, and `y` stays. -/
theorem crosses_colourless {x y : Composite} (whole : ColourNeutral (x ++ y)) (stays : ColourNeutral y) : ColourNeutral x := fun k k' => by
  have a := whole k k'
  have b := stays k k'
  rw [colour_adds, colour_adds] at a
  omega

/-- **One quark can not cross**, of any kind. -/
theorem quark_stays (g : E8Substrate.Generation) (s : Fin 2) (c : Fin 3) (anti : Bool) : ¬ColourNeutral [quark g s c anti] := fun h => by
  have := h c (c + 1)
  have ne : c ≠ c + 1 := by fin_cases c <;> decide
  cases anti <;> simp [colourCount, colourOn, quark, ne] at this

/-! ## 2. The least that crosses -/

/-- **The proton and the neutron differ in one slot.** -/
theorem one_slot (i : Fin 3) : Nucleon.content .proton i ≠ Nucleon.content .neutron i ↔ i = 1 := by fin_cases i <;> decide

/-- The u of this slot, and an anti-d of its colour. -/
def crossing_pair : Composite := [u 1, dbar 1]

/-- **The pair has no colour, and the labels of `π⁺`.** They are what the proton has more than the neutron. -/
theorem charge_crosses : ColourNeutral crossing_pair ∧ crossing_pair.electric = pionPlus.electric ∧ crossing_pair.baryon = pionPlus.baryon ∧ crossing_pair.lepton = pionPlus.lepton ∧
    crossing_pair.electric = Composite.proton.electric - Composite.neutron.electric ∧ crossing_pair.baryon = Composite.proton.baryon - Composite.neutron.baryon := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## 3. The state between -/

/-- What a neutron costs more than a proton. -/
def more : ℝ := CompositeMasses.neutron - CompositeMasses.proton

theorem more_small : 0 < more ∧ more < 3 := by
  have := CompositeMasses.proton_value; have := CompositeMasses.neutron_value
  unfold more; constructor <;> linarith

/-- **The proton can not give off a pion for good**, and the neutron can not either. -/
theorem not_open : CompositeMasses.proton < CompositeMasses.neutron + CompositeMasses.pionPlus ∧ CompositeMasses.neutron < CompositeMasses.proton + CompositeMasses.pionPlus := by
  have := CompositeMasses.proton_value; have := CompositeMasses.neutron_value; have := CompositeMasses.pionPlus_value
  constructor <;> linarith

/-! ## 4. The amplitude -/

/-- Four states: proton and neutron, neutron and proton, two neutrons with a `π⁺`, two protons with a `π⁻`. -/
def bill (p n ω : ℝ) : Fin 4 → ℂ := fun i => ((![p + n, n + p, n + n + ω, p + p + ω] i : ℝ) : ℂ)

/-- One step: a pion goes out or comes in, with the amplitude `v`. -/
def oneStep (v : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, v, v; 0, 0, v, v; v, v, 0, 0; v, v, 0, 0]

theorem step_both (v : ℝ) : (oneStep v)ᴴ = oneStep v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [oneStep]

/-- **The proton and the neutron change places**, by one pion. Both orders count. -/
theorem crossing {p n ω v : ℝ} (off : |n - p| < ω) : E8Transitions.SecondOrder.second (bill p n ω) (oneStep v) 0 1 0 = ((-(2 * v ^ 2 * ω / (ω ^ 2 - (n - p) ^ 2)) : ℝ) : ℂ) := by
  obtain ⟨a, b⟩ := abs_lt.1 off
  have h1 : ω + (n - p) ≠ 0 := by linarith
  have h2 : ω - (n - p) ≠ 0 := by linarith
  have h3 : ω ^ 2 - (n - p) ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero h1 h2
  rw [E8Transitions.SecondOrder.on_bill _ _ (by simp [bill, add_comm])]
  have e1 : p + n - (n + n + ω) = -(ω + (n - p)) := by ring
  have e2 : p + n - (p + p + ω) = -(ω - (n - p)) := by ring
  have r : (∑ m, oneStep v 1 m * oneStep v m 0 / (bill p n ω 0 - bill p n ω m)) = ((v * v / (p + n - (n + n + ω)) + v * v / (p + n - (p + p + ω)) : ℝ) : ℂ) := by
    simp [Fin.sum_univ_four, oneStep, bill]
  rw [r, Matrix.zero_apply, add_zero, e1, e2]
  congr 1
  field_simp
  ring

/-! ## 5. The range -/

/-- The pion of any momentum is far enough off its bill. -/
theorem off_bill {k ω : ℝ} (hω : 0 < ω) (free : ω ^ 2 = k ^ 2 + CompositeMasses.pionPlus ^ 2) : |more| < ω := by
  have m := more_small; have := CompositeMasses.pionPlus_value
  rw [abs_of_pos m.1]
  refine lt_of_pow_lt_pow_left₀ 2 hω.le ?_
  nlinarith [sq_nonneg k]

/-- **The coupling as a function of the momentum that crosses.** -/
theorem as_range {k ω f : ℝ} (hω : 0 < ω) (free : ω ^ 2 = k ^ 2 + CompositeMasses.pionPlus ^ 2) :
    E8Transitions.SecondOrder.second (bill CompositeMasses.proton CompositeMasses.neutron ω) (oneStep (f / Real.sqrt (2 * ω))) 0 1 0 = ((-(f ^ 2 / (k ^ 2 + (CompositeMasses.pionPlus ^ 2 - more ^ 2))) : ℝ) : ℂ) := by
  rw [crossing (off_bill hω free), div_pow, Real.sq_sqrt (by positivity), free]
  congr 2
  unfold more
  rw [show k ^ 2 + CompositeMasses.pionPlus ^ 2 - (CompositeMasses.neutron - CompositeMasses.proton) ^ 2 = k ^ 2 + (CompositeMasses.pionPlus ^ 2 - (CompositeMasses.neutron - CompositeMasses.proton) ^ 2) by ring]
  congr 1
  field_simp

/-- One over the range, squared. In the units of the electron. It is within `9` of the square of the mass of the pion. -/
theorem range_real : CompositeMasses.pionPlus ^ 2 - 9 < CompositeMasses.pionPlus ^ 2 - more ^ 2 ∧ 0 < CompositeMasses.pionPlus ^ 2 - more ^ 2 := by
  have m := more_small; have := CompositeMasses.pionPlus_value
  constructor <;> nlinarith

end HadronTransfer.NucleonExchange
