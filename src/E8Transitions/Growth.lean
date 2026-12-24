import E8Action.CountedEvents

/-!
# How the substrate grows

Every site is alike, so a growing substrate has one clock and one length factor `a`. `CountedEvents`
gives gravity's rule: events are counted, not named. This module applies it to `a`.

* `einstein_growing`: the curvature of a flat space stretched by `a`.
* `traceFree_growing`: the rule fixes only how the rate `H = a'/a` changes, `H' = -(ρ + p)/2`.
* `expansion_law`: with a conserved load that is `3H² = ρ + Λ`, with one constant `Λ` for all time.
  Dark energy is the constant the count leaves free.
* `vacuum_price_drops`: a constant price of the vacuum does not enter the rule, so it cannot set `Λ`.
* `empty_rate`: with no load the rate never changes.
* `speeds_up_iff`, `balanced_iff`: growth speeds up once `Λ` holds more than a third of the budget,
  and coasts at exactly a third.
* `count_kept_iff`: a cell keeps its number of events only if a tick is worth `1/a³` as much time.
* `volume_per_tick`, `steady_record`: in those ticks each tick adds the volume `3H`. So a record that grows by
  the same amount every tick is exactly a constant `Λ`.

Units `8πG = 1`. **Premises:** the start is alike at every site (`Alike` gives the metric below); the rule at a site
is linear in second differences (`E8Action.FreeFall`). The value of `Λ` is open (TODO).
-/

noncomputable section
namespace E8Transitions.Growth
open Finset Filter Topology E8Action.CapacityMetric E8Action.CountedEvents

/-- Every site alike, one clock, lengths stretched by `a`. -/
def growing (a : ℝ → ℝ) : Fin 4 → Point → ℝ :=
  ![fun _ => -1, fun x => a (x 0) ^ 2, fun x => a (x 0) ^ 2, fun x => a (x 0) ^ 2]

theorem pd_time (i : Fin 4) (F : ℝ → ℝ) (x : Point) :
    pd i (fun y => F (y 0)) x = if i = 0 then deriv F (x 0) else 0 := by
  unfold pd
  by_cases h : i = 0
  · subst h; simp
  · rw [ite_eq_right h]
    have : (fun s => F (Function.update x i s 0)) = fun _ => F (x 0) := by
      funext s; rw [Function.update_of_ne (Ne.symm h)]
    rw [this, deriv_const]

theorem pd_near {F G : Point → ℝ} {x : Point} (i : Fin 4) (h : ∀ᶠ y in 𝓝 x, F y = G y) :
    pd i F x = pd i G x := by
  unfold pd
  refine Filter.EventuallyEq.deriv_eq ?_
  have hc : ContinuousAt (fun s => Function.update x i s) (x i) :=
    (continuous_const.update i continuous_id).continuousAt
  have h' : ∀ᶠ y in 𝓝 (Function.update x i (x i)), F y = G y := by
    rwa [Function.update_eq_self i x]
  exact hc.eventually h'

/-- The connection: `a a'` and `a'/a`. -/
def conn (a a₁ : ℝ → ℝ) (i j k : Fin 4) (t : ℝ) : ℝ :=
  if i = 0 then (if j = k ∧ j ≠ 0 then a t * a₁ t else 0)
  else if (i = j ∧ k = 0) ∨ (i = k ∧ j = 0) then a₁ t / a t else 0

theorem christoffel_growing {a a₁ : ℝ → ℝ} {y : Point} (ha : a (y 0) ≠ 0)
    (h : HasDerivAt a (a₁ (y 0)) (y 0)) (i j k : Fin 4) :
    christoffel (growing a) i j k y = conn a a₁ i j k (y 0) := by
  have hd : deriv (fun s => a s ^ 2) (y 0) = 2 * a (y 0) * a₁ (y 0) := by
    simpa using (h.fun_pow 2).deriv
  have h0 (l : Fin 4) : pd l (growing a 0) y = 0 := by
    have := pd_time l (fun _ => (-1 : ℝ)) y
    simpa [growing] using this
  have hs (l m : Fin 4) (hm : m ≠ 0) :
      pd l (growing a m) y = if l = 0 then 2 * a (y 0) * a₁ (y 0) else 0 := by
    have e : growing a m = fun y => (fun s => a s ^ 2) (y 0) := by
      fin_cases m <;> first | exact absurd rfl hm | rfl
    rw [e]; exact (pd_time l (fun s => a s ^ 2) y).trans (by rw [hd])
  have g0 : growing a 0 y = -1 := rfl
  have gs (m : Fin 4) (hm : m ≠ 0) : growing a m y = a (y 0) ^ 2 := by
    fin_cases m <;> first | exact absurd rfl hm | rfl
  unfold christoffel conn
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [h0, hs, g0, gs] <;> field_simp

/-- `G⁰₀ = -3H²` and `Gⁱᵢ = -(2a''/a + H²)`. -/
theorem einstein_growing {a a₁ : ℝ → ℝ} {a₂ : ℝ} {x : Point} (ha : a (x 0) ≠ 0)
    (h1 : ∀ᶠ s in 𝓝 (x 0), HasDerivAt a (a₁ s) s) (h2 : HasDerivAt a₁ a₂ (x 0)) (i j : Fin 4) :
    einstein (growing a) i j x = if i = j then
      (if i = 0 then -3 * (a₁ (x 0) / a (x 0)) ^ 2
        else -(2 * a₂ / a (x 0) + (a₁ (x 0) / a (x 0)) ^ 2)) else 0 := by
  have hx : HasDerivAt a (a₁ (x 0)) (x 0) := h1.self_of_nhds
  have hcont : ContinuousAt (fun y : Point => y 0) x := (continuous_apply 0).continuousAt
  have near : ∀ᶠ y in 𝓝 x, ∀ i j k,
      christoffel (growing a) i j k y = conn a a₁ i j k (y 0) := by
    filter_upwards [hcont.eventually h1,
      hcont.eventually (hx.continuousAt.eventually_ne ha)] with y hy hy' i j k
    exact christoffel_growing hy' hy i j k
  have here (i j k : Fin 4) : christoffel (growing a) i j k x = conn a a₁ i j k (x 0) :=
    near.self_of_nhds i j k
  have p (l i j k : Fin 4) : pd l (christoffel (growing a) i j k) x =
      if l = 0 then deriv (conn a a₁ i j k) (x 0) else 0 := by
    rw [pd_near l (near.mono fun y hy => hy i j k), pd_time]
  have d0 : deriv (fun s => a s * a₁ s) (x 0) = a₁ (x 0) ^ 2 + a (x 0) * a₂ := by
    rw [(hx.fun_mul h2).deriv]; ring
  have d1 : deriv (fun s => a₁ s / a s) (x 0) = a₂ / a (x 0) - (a₁ (x 0) / a (x 0)) ^ 2 := by
    rw [(h2.fun_div hx ha).deriv]; field_simp
  have dc (i j k : Fin 4) : deriv (conn a a₁ i j k) (x 0) =
      if i = 0 then (if j = k ∧ j ≠ 0 then a₁ (x 0) ^ 2 + a (x 0) * a₂ else 0)
      else if (i = j ∧ k = 0) ∨ (i = k ∧ j = 0) then a₂ / a (x 0) - (a₁ (x 0) / a (x 0)) ^ 2
        else 0 := by
    by_cases hi : i = 0
    · by_cases hj : j = k ∧ j ≠ 0
      · have : conn a a₁ i j k = fun s => a s * a₁ s := by
          funext s; rw [conn, ite_eq_left hi, ite_eq_left hj]
        rw [this, d0, ite_eq_left hi, ite_eq_left hj]
      · have : conn a a₁ i j k = fun _ => 0 := by funext s; simp only [conn, hi, hj]; simp
        rw [this, deriv_const]; simp [hi, hj]
    · by_cases hj : (i = j ∧ k = 0) ∨ (i = k ∧ j = 0)
      · have : conn a a₁ i j k = fun s => a₁ s / a s := by funext s; simp only [conn, hi, hj]; simp
        rw [this, d1]; simp [hi, hj]
      · have : conn a a₁ i j k = fun _ => 0 := by funext s; simp only [conn, hi, hj]; simp
        rw [this, deriv_const]; simp [hi, hj]
  have R (b c : Fin 4) : ricci (growing a) b c x = if b = c then
      (if b = 0 then -3 * a₂ / a (x 0) else a (x 0) * a₂ + 2 * a₁ (x 0) ^ 2) else 0 := by
    unfold ricci
    simp only [here, p, dc, Fin.sum_univ_four]
    fin_cases b <;> fin_cases c <;> simp [conn] <;> field_simp <;> ring
  have g0 : growing a 0 x = -1 := rfl
  have g1 : growing a 1 x = a (x 0) ^ 2 := rfl
  have g2 : growing a 2 x = a (x 0) ^ 2 := rfl
  have g3 : growing a 3 x = a (x 0) ^ 2 := rfl
  unfold einstein
  simp only [R, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [g0, g1, g2, g3] <;> field_simp <;> ring

/-- Load at rest: density `ρ`, pressure `p`. Units `8πG = 1`. -/
def restLoad (ρ p : ℝ) (i j : Fin 4) : ℝ := if i = j then (if i = 0 then -ρ else p) else 0

/-- **The trace-free equation fixes only how the rate changes**: `H' = -(ρ + p)/2`. -/
theorem traceFree_growing {a a₁ : ℝ → ℝ} {a₂ ρ p : ℝ} {x : Point} (ha : a (x 0) ≠ 0)
    (h1 : ∀ᶠ s in 𝓝 (x 0), HasDerivAt a (a₁ s) s) (h2 : HasDerivAt a₁ a₂ (x 0)) :
    (∀ i j, einstein (growing a) i j x - (if i = j then (∑ k, einstein (growing a) k k x) / 4 else 0) =
      restLoad ρ p i j - (if i = j then (∑ k, restLoad ρ p k k) / 4 else 0)) ↔
    a₂ / a (x 0) - (a₁ (x 0) / a (x 0)) ^ 2 = -(ρ + p) / 2 := by
  have E := einstein_growing ha h1 h2
  constructor
  · intro H
    have := H 0 0
    simp [E, restLoad, Fin.sum_univ_four] at this
    linear_combination (2/3 : ℝ) * this
  · intro H i j
    simp only [E, restLoad, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (3/2 : ℝ) * H
    all_goals linear_combination (-1/2 : ℝ) * H

/-- **A price of the vacuum drops out.** A constant `v` added to the density, with the pressure `-v` that keeps it
constant, leaves the trace-free load unchanged. So no price per cell sets `Λ`. -/
theorem vacuum_price_drops (ρ p v : ℝ) (i j : Fin 4) :
    restLoad (ρ + v) (p - v) i j - (if i = j then (∑ k, restLoad (ρ + v) (p - v) k k) / 4 else 0) =
      restLoad ρ p i j - (if i = j then (∑ k, restLoad ρ p k k) / 4 else 0) := by
  simp only [restLoad, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Dark energy is what the count leaves free.** If the rate obeys the trace-free equation and the load is
conserved, then `3H² = ρ + Λ` with one constant `Λ` for all time. -/
theorem expansion_law {H ρ p : ℝ → ℝ} {t₀ : ℝ}
    (hH : ∀ t ∈ Set.Ioi t₀, HasDerivAt H (-(ρ t + p t) / 2) t)
    (hρ : ∀ t ∈ Set.Ioi t₀, HasDerivAt ρ (-3 * H t * (ρ t + p t)) t) :
    ∃ Λ : ℝ, ∀ t ∈ Set.Ioi t₀, 3 * H t ^ 2 = ρ t + Λ := by
  have hd (t : ℝ) (ht : t ∈ Set.Ioi t₀) : HasDerivAt (fun s => 3 * H s ^ 2 - ρ s) 0 t := by
    convert (((hH t ht).fun_pow 2).const_mul 3).fun_sub (hρ t ht) using 1
    ring
  have hm : t₀ + 1 ∈ Set.Ioi t₀ := by simp
  refine ⟨3 * H (t₀ + 1) ^ 2 - ρ (t₀ + 1), fun t ht => ?_⟩
  have := (convex_Ioi t₀).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_eq_fderiv (isOpen_Ioi.uniqueDiffWithinAt hs) (hd s hs).differentiableAt]
      ext; simp [(hd s hs).deriv]) ht hm
  linarith

/-- With no load the rate is constant. -/
theorem empty_rate {H : ℝ → ℝ} {t₀ : ℝ} (hH : ∀ t ∈ Set.Ioi t₀, HasDerivAt H 0 t) :
    ∃ H₀, ∀ t ∈ Set.Ioi t₀, H t ^ 2 = H₀ ^ 2 := by
  obtain ⟨Λ, h⟩ := expansion_law (ρ := fun _ => 0) (p := fun _ => 0)
    (fun t ht => by simpa using hH t ht) (fun t _ => by simpa using hasDerivAt_const t (0:ℝ))
  exact ⟨H (t₀ + 1), fun t ht => by have := h t ht; have := h (t₀+1) (by simp); nlinarith⟩

/-- Speeding up starts when the constant part holds one third: `a''/a = H² + H'`. -/
theorem speeds_up_iff {H ρ Λ : ℝ} (h : 3 * H ^ 2 = ρ + Λ) (hp : 0 < ρ + Λ) :
    0 < H ^ 2 + -ρ / 2 ↔ 1 / 3 < Λ / (ρ + Λ) := by
  rw [lt_div_iff₀ hp]; constructor <;> intro _ <;> linarith

/-- **Where the events come from.** A cell keeps its count while lengths stretch by `a` only if a tick
is worth `1/a³` as much time. If a tick keeps its worth, the cell gains events as `a³`. -/
theorem count_kept_iff {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (x : Point) :
    events
      (![fun _ => -c ^ 2, fun _ => a ^ 2, fun _ => a ^ 2, fun _ => a ^ 2]) x = 1 ↔ c = 1 / a ^ 3 := by
  have h : events
      (![fun _ => -c ^ 2, fun _ => a ^ 2, fun _ => a ^ 2, fun _ => a ^ 2]) x = c * a ^ 3 := by
    unfold events
    rw [Fin.prod_univ_four]
    simp only [Matrix.cons_val]
    rw [show -c ^ 2 * a ^ 2 * a ^ 2 * a ^ 2 = -((c * a ^ 3) ^ 2) by ring, abs_neg, abs_sq,
      Real.sqrt_sq (by positivity)]
  rw [h, eq_div_iff (by positivity)]

/-- Growth neither speeds up nor slows (`a'' = 0`) exactly when `Λ` holds a third: `ρ = 2Λ`, the balance a
closed lattice at rest needs (`CapacityMetric.closed_background`). -/
theorem balanced_iff {H ρ Λ : ℝ} (h : 3 * H ^ 2 = ρ + Λ) (hp : 0 < ρ + Λ) :
    H ^ 2 + -ρ / 2 = 0 ↔ Λ / (ρ + Λ) = 1 / 3 := by
  rw [div_eq_iff hp.ne']; constructor <;> intro _ <;> linarith

/-- **Volume added per tick.** Count ticks so that a cell keeps its events (`count_kept_iff`: a tick is worth
`1/a³`). Then each tick adds the volume `3H`. -/
theorem volume_per_tick {a τ : ℝ → ℝ} {a₁ n : ℝ} (ha : HasDerivAt a a₁ (τ n))
    (hτ : HasDerivAt τ (1 / a (τ n) ^ 3) n) (h0 : a (τ n) ≠ 0) :
    HasDerivAt (fun m => a (τ m) ^ 3) (3 * (a₁ / a (τ n))) n := by
  refine ((ha.comp n hτ).fun_pow 3).congr_deriv ?_
  simp only [Function.comp]
  field_simp
  push_cast
  ring

/-- **A record that grows by the same amount each tick is a constant part.** If volume is `V₀ + c n` after `n`
ticks, the rate is `c/3` at every time, as in an empty substrate with `Λ = c²/3`. -/
theorem steady_record {a τ : ℝ → ℝ} {a₁ n V₀ c : ℝ} (ha : HasDerivAt a a₁ (τ n))
    (hτ : HasDerivAt τ (1 / a (τ n) ^ 3) n) (h0 : a (τ n) ≠ 0)
    (hV : ∀ m, a (τ m) ^ 3 = V₀ + c * m) :
    a₁ / a (τ n) = c / 3 ∧ 3 * (a₁ / a (τ n)) ^ 2 = c ^ 2 / 3 := by
  have h := volume_per_tick ha hτ h0
  simp only [hV] at h
  have h2 := h.unique (((hasDerivAt_id' n).const_mul c).const_add V₀)
  have h3 : a₁ / a (τ n) = c / 3 := by linarith
  refine ⟨h3, ?_⟩
  rw [h3]; ring

end E8Transitions.Growth
