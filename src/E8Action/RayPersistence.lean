import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
# Distinct frequencies cannot persist on one complex ray

This is a continuous-time diagonal phase statement, independent of any
substrate, particle interpretation or reference choice.

* `beats`, `persistent_single_frequency`: a state that stays on its ray has one frequency on its
  support.
* `Persists`, `persists_iff_single_energy`: a nonzero state persists exactly when its support lies
  in one energy eigenspace (degeneracy permits superpositions; it selects no basis vector);
  `simple_spectrum_single_slot`, `full_support_iff_constant`.
* `sampled_aliasing`: tick samples alone can alias (energies `0` and `2 pi`).
  `one_tick_iff_of_band`: within one principal band (`|E tick| < pi`) one tick of persistence is
  continuous persistence. At the physical tick a record within one line is in that band
  (`Execution.ModeRecord.single_line_iff`), so its tick-sampled persistence selects one eigenspace.

**Preparation.** For a record this is what persistence forces about the occupied mode: one
eigenspace, one energy (so one branch sign); a zero-energy mode is fixed by the update and is the
vacuum cell's background (`ModeRecord.stationary_fixed`, `VacuumCell.reference_persists`), and a
moving two-wall record needs nonzero exchange at unequal drives (`MovingRecord.null_mode_decoheres`),
which in motion can be momentum dependent, so it is not a rest-mass floor. Which nonzero
eigenspace is occupied is not selected by persistence; the creating transition's carry lands it
(Decay `MuonTransition.carry_lands_on_a_branch`).

`persists_smul`: persistence is a property of the ray, so the carry's overall phase (and scale) is
not selected and is not observable.
-/
noncomputable section
namespace E8Action.RayPersistence
open Complex

theorem beats (a b : ℂ) (ω₁ ω₂ : ℝ) (hω : ω₁ ≠ ω₂) :
    (∀ t : ℝ, ∃ c : ℂ, a * exp (-((ω₁ * t : ℝ) : ℂ) * I) = c * a ∧
        b * exp (-((ω₂ * t : ℝ) : ℂ) * I) = c * b) ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_contra hab
    push Not at hab
    obtain ⟨ha, hb⟩ := hab
    have hd : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hω
    obtain ⟨c, h1, h2⟩ := h (Real.pi / (ω₁ - ω₂))
    have e1 : exp (-((ω₁ * (Real.pi / (ω₁ - ω₂)) : ℝ) : ℂ) * I) = c :=
      mul_left_cancel₀ ha (by rw [h1, mul_comm])
    have e2 : exp (-((ω₂ * (Real.pi / (ω₁ - ω₂)) : ℝ) : ℂ) * I) = c :=
      mul_left_cancel₀ hb (by rw [h2, mul_comm])
    have hq : exp (-((ω₁ * (Real.pi / (ω₁ - ω₂)) : ℝ) : ℂ) * I -
        -((ω₂ * (Real.pi / (ω₁ - ω₂)) : ℝ) : ℂ) * I) = 1 := by
      rw [Complex.exp_sub, e1, e2, div_self]
      rintro rfl
      exact Complex.exp_ne_zero _ e1
    have harg : -((ω₁ * (Real.pi / (ω₁ - ω₂)) : ℝ) : ℂ) * I -
        -((ω₂ * (Real.pi / (ω₁ - ω₂)) : ℝ) : ℂ) * I = -(Real.pi * I) := by
      have : ω₁ * (Real.pi / (ω₁ - ω₂)) - ω₂ * (Real.pi / (ω₁ - ω₂)) = Real.pi := by
        field_simp
      have hc : ((ω₁ * (Real.pi / (ω₁ - ω₂)) : ℝ) : ℂ) - ((ω₂ * (Real.pi / (ω₁ - ω₂)) : ℝ) : ℂ) =
          (Real.pi : ℂ) := by exact_mod_cast this
      linear_combination (-I) * hc
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I] at hq
    norm_num at hq
  · rintro (rfl | rfl) t
    · exact ⟨exp (-((ω₂ * t : ℝ) : ℂ) * I), by simp, by ring⟩
    · exact ⟨exp (-((ω₁ * t : ℝ) : ℂ) * I), by ring, by simp⟩

/-- **A persisting state has one frequency.** A state evolving by diagonal phases stays on its
ray for all times only if all its nonzero components share one frequency (`beats`). -/
theorem persistent_single_frequency {n : Type*} (ω : n → ℝ) (v : n → ℂ)
    (h : ∀ t : ℝ, ∃ c : ℂ, ∀ i, v i * exp (-((ω i * t : ℝ) : ℂ) * I) = c * v i)
    (i j : n) (hi : v i ≠ 0) (hj : v j ≠ 0) : ω i = ω j := by
  by_contra hne
  have := (beats (v i) (v j) (ω i) (ω j) hne).mp
    (fun t => let ⟨c, hc⟩ := h t; ⟨c, hc i, hc j⟩)
  tauto

def Persists {n : Type*} (energy : n → ℝ) (v : n → ℂ) : Prop :=
  ∀ t : ℝ, ∃ c : ℂ, ∀ i,
    v i * exp (-((energy i * t : ℝ) : ℂ) * I) = c * v i

/-- A nonzero state persists exactly iff its support lies in one energy eigenspace.
In particular, degeneracy permits superpositions; it does not select a basis vector. -/
theorem persists_iff_single_energy {n : Type*} (energy : n → ℝ) (v : n → ℂ)
    (hv : v ≠ 0) :
    Persists energy v ↔ ∃ E : ℝ, ∀ i, v i ≠ 0 → energy i = E := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hv (funext hn)
    exact ⟨energy j, fun i hi => persistent_single_frequency energy v h i j hi hj⟩
  · rintro ⟨E, hE⟩ t
    refine ⟨exp (-((E * t : ℝ) : ℂ) * I), fun i => ?_⟩
    by_cases hi : v i = 0
    · simp [hi]
    · rw [hE i hi, mul_comm]

/-- For a simple spectrum a persisting nonzero state occupies exactly one slot. -/
theorem simple_spectrum_single_slot {n : Type*} [DecidableEq n]
    (energy : n → ℝ) (hs : Function.Injective energy) (v : n → ℂ)
    (hv : v ≠ 0) (h : Persists energy v) :
    ∃ j, v j ≠ 0 ∧ v = v j • Pi.single j 1 := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hv (funext hn)
  refine ⟨j, hj, ?_⟩
  ext i
  by_cases hij : i = j
  · subst i; simp
  · have hi : v i = 0 := by
      by_contra hi
      exact hij (hs (persistent_single_frequency energy v h i j hi hj))
    simp [hij, hi]

/-- A fully populated state persists iff all energies coincide. -/
theorem full_support_iff_constant {n : Type*} [Nonempty n]
    (energy : n → ℝ) (v : n → ℂ) (hv : ∀ i, v i ≠ 0) :
    Persists energy v ↔ ∃ E, ∀ i, energy i = E := by
  have hn : v ≠ 0 := by
    intro h
    exact hv (Classical.arbitrary n) (congrFun h _)
  rw [persists_iff_single_energy energy v hn]
  constructor
  · rintro ⟨E, hE⟩
    exact ⟨E, fun i => hE i (hv i)⟩
  · rintro ⟨E, hE⟩
    exact ⟨E, fun i _ => hE i⟩

/-- A sufficient no-aliasing condition closes the sampled-to-continuous bridge.
The occupied tick phases must lie in one principal energy band. This band is
an explicit hypothesis, not a consequence of finiteness or unitarity. -/
theorem one_tick_iff_of_band {n : Type*} (energy : n → ℝ) (v : n → ℂ)
    (hv : v ≠ 0) (tick : ℝ) (ht : tick ≠ 0)
    (hband : ∀ i, v i ≠ 0 → -Real.pi ≤ energy i * tick ∧ energy i * tick < Real.pi) :
    (∃ c : ℂ, ∀ i, v i * exp (-((energy i * tick : ℝ) : ℂ) * I) = c * v i) ↔
      Persists energy v := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hv (funext hn)
    apply (persists_iff_single_energy energy v hv).mpr
    refine ⟨energy j, fun i hi => ?_⟩
    have ei : exp (-((energy i * tick : ℝ) : ℂ) * I) = c :=
      mul_left_cancel₀ hi (by rw [hc i, mul_comm])
    have ej : exp (-((energy j * tick : ℝ) : ℂ) * I) = c :=
      mul_left_cancel₀ hj (by rw [hc j, mul_comm])
    have bi := hband i hi
    have bj := hband j hj
    have hz := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (x := -((energy i * tick : ℝ) : ℂ) * I)
      (y := -((energy j * tick : ℝ) : ℂ) * I)
      (by simpa using (neg_lt_neg bi.2)) (by simpa using (neg_le_neg bi.1))
      (by simpa using (neg_lt_neg bj.2)) (by simpa using (neg_le_neg bj.1))
      (ei.trans ej.symm)
    have hm := congrArg Complex.im hz
    have he : energy i * tick = energy j * tick := by simpa using congrArg Neg.neg hm
    exact mul_right_cancel₀ ht he
  · intro h
    exact h tick

/-- Tick samples alone do not justify single-frequency selection: energies 0 and
`2π` agree in phase at every integer tick, although their superposition beats
between ticks. The unit tick here is just a choice of time units. -/
theorem sampled_aliasing :
    (∀ t : ℤ, ∃ c : ℂ, ∀ i : Fin 2,
      exp (-(((![0, 2 * Real.pi] : Fin 2 → ℝ) i * (t : ℝ) : ℝ) : ℂ) * I) = c) ∧
    ¬ Persists (![0, 2 * Real.pi] : Fin 2 → ℝ) (fun _ => (1 : ℂ)) := by
  constructor
  · intro t
    refine ⟨1, fun i => ?_⟩
    fin_cases i
    · simp
    · change exp (-(((2 * Real.pi) * (t : ℝ) : ℝ) : ℂ) * I) = 1
      have he : -(((2 * Real.pi) * (t : ℝ) : ℝ) : ℂ) * I =
          ((-t : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
      rw [he, exp_int_mul, exp_two_pi_mul_I, one_zpow]
  · intro h
    have he := persistent_single_frequency
      (![0, 2 * Real.pi] : Fin 2 → ℝ) (fun _ => (1 : ℂ)) h 0 1 one_ne_zero one_ne_zero
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at he
    linarith [Real.pi_pos]

/-- **The overall phase is free.** A persisting start persists after any scalar factor. -/
theorem persists_smul {n : Type*} (energy : n → ℝ) (v : n → ℂ) (a : ℂ)
    (h : Persists energy v) : Persists energy (a • v) := by
  intro t
  obtain ⟨c, hc⟩ := h t
  refine ⟨c, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, hc i]
  ring

end E8Action.RayPersistence
