import E8Transitions.OneShare
import E8Transitions.Alike
import PersistenceMechanics.Pillars

/-!
# What limits a share that falls alike, and what governs the push

`OneShare` puts an even stretch into one number, the free share `f` of all sites, with the wait `w = 1/f`. This module asks what stands against it on a fixed set of sites. (`f` is no frequency. In the demand `c K f` of `PersistenceMechanics.OperationalClock` the letter is the number of updates in a unit of time.)

**1. The pull far away drifts, if the price of the links is kept.** The vacuum of matter weakens the pull, by the logarithm of the mass in prices of a hop (`TwoStrengths`). A record has the rate `m f` and a hop `f²`, so this mass is `m w`: it grows with the wait.
* `far_drifts`: then `1/α` far away changes by `-s log (w'/w)`, with `s = 2/3π` for each light kind of one unit of charge.
* `price_follows`: the pull far away stays exactly if the price of the links changes by the opposite amount.
* By number, for one kind: a relative change of `α` of `1.5 · 10⁻³` for each unit of depth, and of `1.2 · 10⁻³` since the light of redshift `1.15` left. Measured: `10⁻⁸` and `10⁻⁶`. **So the rule for hops, a fixed price on the links, and this flow do not go together.** The rule for hops is not the one to drop, since the bend of light asks for it (`FreeShare.bend_or_mass`). If the flow is right, the number that is the same everywhere is the one far away. This holds at rest near a load as well, and not only for the sky. It agrees with the reading `α_far = 1/Z`. What makes the price of the links follow is not derived.

**2. The share has a floor.** `whole_top`: a site that has at least one of its `688` services free in each refresh has a wait of `688` at most. So the whole stretch is less than `688`, and the oldest light is red by about `1090`. **But the share is a chance and no count in one refresh** (`FreeShare`). A refresh can then be full, and this is no top. A mean alone does not help, if each refresh keeps a service (`FreeShare.floor_stays`).

**3. A site has to keep the number.** `comes_back`: if a site has finitely many contents and nothing is lost, an even world comes back, and the share too. `needs_contents`: a wait that grows for `T` ticks needs more than `T` contents at a site. In digits this is little: for the age of the sky, about `10⁴⁰` ticks (`E8Substrate.ClockScale.recordTick`), some `134` bits. So it is no bar for a long time, but it is one for all time. **This is for sites that are exactly alike, or a pattern that repeats.** A world that is even only on average is not covered (`FreeShare`, `tools/even_on_average.py`).

**4. What governs the push.** The rate of the stretch, for the two counts of a tick (`EvenSky`), as the matter thins out:
* `settles`: if a tick counts volume, the rate goes to one number, from each start with the same bill. **So the push needs no further Governor for its rate.**
* `fades`: if a tick counts lines, the rate goes to zero.
* `no_top`: but with a steady rate the stretch itself passes each bound. A thing that a site has to hold can not do this (`Pillars.runaway`). **So a push for all time is not a content of a site in an exactly even world.** What else can hold it, such as a mean over many sites or a distance, is not shown.

**So in an exactly even world with finite contents the share can stretch for a time and not for ever.** This is against the reading of `OneShare` as what a single site holds. It is not against an even stretch as such.

**Premises.** Those of `OneShare`. The flow of the pull is by number (`tools/link_screening.py`), not proved.
-/

noncomputable section
namespace E8Transitions.ShareLimits
open Filter Topology

/-! ## 1. The pull far away -/

/-- One over the pull far away, for the price part `β` of the links, a lattice number `c₀`, and light matter of the mass `m w` in prices of a hop. -/
def farInverse (β c₀ s m w : ℝ) : ℝ := β + c₀ + s * Real.log (1 / (m * w))

/-- **With a kept price of the links the pull far away drifts.** -/
theorem far_drifts {β c₀ s m w w' : ℝ} (hm : 0 < m) (hw : 0 < w) (hw' : 0 < w') : farInverse β c₀ s m w' - farInverse β c₀ s m w = -s * Real.log (w' / w) := by
  unfold farInverse
  rw [Real.log_div one_ne_zero (by positivity), Real.log_div one_ne_zero (by positivity), Real.log_mul hm.ne' hw'.ne', Real.log_mul hm.ne' hw.ne', Real.log_div hw'.ne' hw.ne']
  ring

/-- **It stays exactly if the price of the links follows.** -/
theorem price_follows {β β' c₀ s m w w' : ℝ} (hm : 0 < m) (hw : 0 < w) (hw' : 0 < w') : farInverse β' c₀ s m w' = farInverse β c₀ s m w ↔ β' = β + s * Real.log (w' / w) := by
  have d := far_drifts (β := β) (c₀ := c₀) (s := s) hm hw hw'
  have e : farInverse β' c₀ s m w' = farInverse β c₀ s m w' + (β' - β) := by unfold farInverse; ring
  constructor <;> intro h <;> linarith

/-! ## 2. The floor of the share -/

/-- **The wait is at most the number of services**, if at least one of them is free. -/
theorem whole_top {free : ℕ} (some_free : 1 ≤ free) : 1 / ((free : ℝ) / ((E8Substrate.E8Values.nu : ℝ) * E8Substrate.E8Values.Delta)) ≤ 688 := by
  have n : (E8Substrate.E8Values.nu : ℝ) * E8Substrate.E8Values.Delta = 688 := by simp [E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.Delta]; try norm_num
  have h : (1 : ℝ) ≤ free := by exact_mod_cast some_free
  rw [n, one_div_div]
  exact div_le_self (by norm_num) h

/-! ## 3. The contents of a site -/

/-- **An even world of finite sites comes back, and its share with it.** -/
theorem comes_back {d L : ℕ} {A : Type*} [Finite A] (hL : 0 < L) (step : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (keep : Function.Injective step)
    (same : ∀ s w, step (fun x => s (x + w)) = fun x => step s (x + w)) (share : A → ℝ) (a : A) (x : Fin d → ℤ) :
    ∃ n, 0 < n ∧ share (step^[n] (fun _ => a) x) = share a := by
  obtain ⟨n, h, e⟩ := Alike.pattern_returns hL step keep same (fun _ => a) fun _ _ => rfl
  exact ⟨n, h, by rw [e]⟩

/-- **A wait that grows for `T` ticks needs more than `T` contents.** -/
theorem needs_contents {A : Type*} [Fintype A] (wait : A → ℝ) (s : ℕ → A) (T : ℕ) (grows : ∀ i j, i < j → j ≤ T → wait (s i) < wait (s j)) : T + 1 ≤ Fintype.card A := by
  have inj : Function.Injective fun i : Fin (T + 1) => s i := fun i j h => by
    by_contra ne
    rcases lt_or_gt_of_ne ne with l | l
    · exact (grows i j l (by omega)).ne (congrArg wait h)
    · exact (grows j i l (by omega)).ne (congrArg wait h.symm)
  simpa using Fintype.card_le_of_injective _ inj

/-! ## 4. What governs the push -/

/-- **A tick that counts volume: the rate goes to one number.** -/
theorem settles {ρ v : ℝ → ℝ} {C : ℝ} (kept : ∀ a, 0 < a → EvenSky.bill (fun a => 1 / a ^ 3) ρ a (v a) = -C) (thins : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun a => EvenSky.rate (fun a => 1 / a ^ 3) a (v a) ^ 2) atTop (𝓝 (C / 3)) := by
  have h : Tendsto (fun a => (ρ a + C) / 3) atTop (𝓝 ((0 + C) / 3)) := (thins.add_const C).div_const 3
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have := EvenSky.volume_count ha (kept a ha)
  linarith

/-- **A tick that counts lines: the rate goes to zero.** -/
theorem fades {ρ v : ℝ → ℝ} {C : ℝ} (kept : ∀ a, 0 < a → EvenSky.bill (fun a => 1 / a) ρ a (v a) = -C) (thins : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun a => EvenSky.rate (fun a => 1 / a) a (v a) ^ 2) atTop (𝓝 0) := by
  have p : Tendsto (fun a : ℝ => C / a ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h : Tendsto (fun a => (ρ a + C / a ^ 2) / 3) atTop (𝓝 ((0 + 0) / 3)) := (thins.add p).div_const 3
  simp only [add_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have := EvenSky.line_count ha (kept a ha)
  linarith

/-- **With a steady rate the wait passes each bound.** -/
theorem no_top {h w₀ : ℝ} (hh : 0 < h) (hw : 0 < w₀) (B : ℝ) : ∃ n : ℕ, B < Real.exp h ^ n * w₀ :=
  PersistenceMechanics.Pillars.runaway (x := fun n => Real.exp h ^ n * w₀) (Real.one_lt_exp_iff.2 hh) (by simpa using hw) (fun t => by ring) B

end E8Transitions.ShareLimits
