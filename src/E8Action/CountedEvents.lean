import E8Action.CapacityMetric
import E8Action.LinearGravity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Events are counted, not named

One principle stands behind both gravity premises. **The lattice counts its events and gives them no
names.** PM's Closure says the second half (no outside label), and Conservation the first (a load neither
adds nor removes events).

**No names.** A cost is a sum over events.
* `keeps_every_sum_iff`: a relabelling leaves every such sum alone exactly when it is a bijection, that is,
  when it keeps the count. `names_are_free`: then a cost of links is unchanged too.
* `count_first_order`: to first order a shift `ξ` keeps the count when its divergence `shiftCount` is zero.
* `counted_cost_unique`: these shifts alone leave one cost on the ripples that keep the count: Einstein's.
* `traceFree_iff`: its equation is the trace-free Einstein equation. For every wave that is the full one.

**The count is fixed.** The volume of a cell is its number of events.
* `count_iff_equal_shares`: a round load leaves the count in every shell alone exactly when clocks slow by
  the factor by which lengths stretch. That was the premise "equal shares".
* `metric_of_count`: with radial light at the free share, the metric is `CapacityMetric.capacityMetric`.
* `round_load`: the trace-free equation then leaves `K/ν = ρ/r + Λ r²/3` and nothing else. The mass `ρ` and
  the cosmological constant `Λ` are its two constants of integration.

**Premises.** (1) The volume of a cell counts its events, and a load does not change the count in the shell
`(dt, dr)`, with `r` read from the shell's area. (2) A smooth shift that keeps volume stands for a
permutation of sites. (3) In a strong field the equation is the trace-free Einstein one; the uniqueness
proof covers small ripples only.
-/

noncomputable section
namespace E8Action.CountedEvents
open Finset

/-! ## No names -/

/-- **Free relabellings are the ones that keep the count.** A map of the sites leaves every sum over sites
unchanged exactly when it is a bijection. -/
theorem keeps_every_sum_iff {X : Type*} [Fintype X] (f : X → X) :
    (∀ c : X → ℝ, ∑ x, c (f x) = ∑ x, c x) ↔ Function.Bijective f := by
  classical
  constructor
  · intro h
    refine Finite.surjective_iff_bijective.mp fun y => ?_
    by_contra hy
    have := h fun x => if x = y then 1 else 0
    rw [sum_eq_zero fun x _ => ite_eq_right fun e => hy ⟨x, e⟩] at this
    simp at this
  · exact fun h c => h.sum_comp c

/-- A cost read from the links between sites does not see their names. -/
theorem names_are_free {X L : Type*} [Fintype X] (link : X → X → L) (price : L → ℝ)
    (σ : Equiv.Perm X) :
    ∑ x, ∑ y, price (link (σ x) (σ y)) = ∑ x, ∑ y, price (link x y) := by
  rw [← Equiv.sum_comp σ fun x => ∑ y, price (link x y)]
  exact sum_congr rfl fun x _ => Equiv.sum_comp σ fun y => price (link (σ x) y)

/-- The size of a cell changes, to first order, by the trace of what is done to it. -/
theorem count_first_order (M : Matrix (Fin 4) (Fin 4) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  have h := (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det.hasDerivAt 0
  rw [Matrix.derivative_det_one_add_X_smul] at h
  convert h using 1
  funext t
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij] <;> ring

section Ripples
open LinearGravity

/-- The divergence of a shift: how much it changes the count. -/
def shiftCount (s p ξ : Vector) : ℝ := ∑ i, s i * p i * ξ i

/-- `shiftCount` is the first-order change of a cell under `x ↦ x + ξ`. -/
theorem shiftCount_eq (s p ξ : Vector) :
    HasDerivAt (fun t : ℝ => (1 + t • Matrix.of fun i j => p i * (s j * ξ j)).det)
      (shiftCount s p ξ) 0 := by
  convert count_first_order _ using 1
  simp only [shiftCount, Matrix.trace, Matrix.diag, Matrix.of_apply]
  exact sum_congr rfl fun _ _ => by ring

/-- A ripple keeps the count when its trace is zero. A shift that keeps the count keeps that. -/
theorem trace_shift (s p ξ : Vector) (h : Ripple) (hξ : shiftCount s p ξ = 0) :
    trace s (relabel p ξ h) = trace s h := by
  simp only [shiftCount, Fin.sum_univ_four] at hξ
  simp only [trace, relabel, Fin.sum_univ_four]
  linear_combination 2 * hξ

/-- Unchanged by every shift that keeps the count, on ripples that keep the count. -/
def CountInvariant (C : Vector → Ripple → ℝ) : Prop :=
  ∀ h : Ripple, LinearGravity.Symmetric h → trace (fun _ => 1) h = 0 → ∀ p ξ : Vector,
    shiftCount (fun _ => 1) p ξ = 0 → C p (relabel p ξ h) = C p h

private theorem counted_ratio {k : Fin 9 → ℝ} (H : CountInvariant (symmetricCost k)) :
    k 6 = 0 ∧ k 8 = -2 * k 7 ∧ k 3 = k 0 + k 1 ∧ k 4 = k 1 - k 7 ∧ k 5 = 2 * k 7 + k 2 / 2 := by
  have w1 := H ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by simp [trace, Fin.sum_univ_four])
    ![0, 0, 0, 1] ![0, 0, 1, 0] (by simp [shiftCount, Fin.sum_univ_four])
  have w2 := H ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by simp [trace, Fin.sum_univ_four])
    ![0, -1, 1, 0] ![0, 0, 0, 1] (by simp [shiftCount, Fin.sum_univ_four])
  have w3 := H ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by simp [trace, Fin.sum_univ_four])
    ![0, -1, 1, 0] ![0, 1, 1, 0] (by simp [shiftCount, Fin.sum_univ_four])
  have w4 := H ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by simp [trace, Fin.sum_univ_four])
    ![-1, 1, 0, -1] ![1, 0, 0, -1] (by simp [shiftCount, Fin.sum_univ_four])
  have w5 := H ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by simp [trace, Fin.sum_univ_four])
    ![-1, -1, 1, 0] ![-1, 0, -1, 0] (by simp [shiftCount, Fin.sum_univ_four])
  simp (decide := true) [symmetricCost, symCost0, symCost1, symCost2, symCost3, symCost4, symCost5,
    symCost6, symCost7, symCost8, relabel, Fin.sum_univ_four] at w1 w2 w3 w4 w5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Counting alone leaves Einstein's cost.** A quadratic cost with the lattice's symmetry that ignores
every count-keeping shift is, on ripples that keep the count, the Einstein cost up to its size. -/
theorem counted_cost_unique {C : Vector → Ripple → ℝ} (hC : Biquadratic C) (hL : LatticeSymmetric C)
    (hR : CountInvariant C) :
    ∃ a, ∀ p h, LinearGravity.Symmetric h → trace (fun _ => 1) h = 0 →
      C p h = cost a (-2 * a) (2 * a) (-a) (fun _ => 1) p h := by
  obtain ⟨k, hk⟩ := lattice_cost_eq hC hL
  have H : CountInvariant (symmetricCost k) := fun h hh ht p ξ hξ => by
    have hr : LinearGravity.Symmetric (relabel p ξ h) := fun i j => by simp only [relabel]; rw [hh i j]; ring
    rw [← hk p _ hr, ← hk p h hh]; exact hR h hh ht p ξ hξ
  obtain ⟨h6, h8, h3, h4, h5⟩ := counted_ratio H
  refine ⟨k 7, fun p h hh ht => ?_⟩
  rw [hk p h hh]
  simp only [trace, one_mul, Fin.sum_univ_four] at ht
  simp (decide := true) [symmetricCost, h3, h4, h5, h6, h8, symCost0, symCost1, symCost2, symCost3,
    symCost4, symCost5, symCost7, symCost8, cost, pSq, hSq, trace, pMul, pHp, Fin.sum_univ_four,
    hh 1 0, hh 2 0, hh 3 0, hh 2 1, hh 3 1, hh 3 2]
  linear_combination ((k 0 - k 1) * (h 0 0 * p 0 ^ 2 + h 1 1 * p 1 ^ 2 + h 2 2 * p 2 ^ 2 +
      h 3 3 * p 3 ^ 2) +
    k 1 * (h 0 0 + h 1 1 + h 2 2 + h 3 3) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) +
    k 2 * (h 0 1 * p 0 * p 1 + h 0 2 * p 0 * p 2 + h 0 3 * p 0 * p 3 + h 1 2 * p 1 * p 2 +
      h 1 3 * p 1 * p 3 + h 2 3 * p 2 * p 3)) * ht

/-- The trace-free Einstein equation, which is what a cost on count-keeping ripples can ask for. -/
def TraceFree (s : Vector) (H : Axis → Axis → Ripple) : Prop :=
  ∀ i j, ricci s H i j = if i = j then s i * (∑ k, s k * ricci s H k k) / 4 else 0

/-- **For every wave the trace-free equation is the full one.** What it drops is a uniform background. -/
theorem traceFree_iff {s : Vector} (hs : ∀ i, s i ^ 2 = 1) {p : Vector} (hp : p ≠ 0) {h : Ripple}
    (hh : LinearGravity.Symmetric h) : TraceFree s (second p h) ↔ SourceFree s (second p h) := by
  rw [sourceFree_iff hs]
  constructor
  · intro H
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
    have hj : p j ≠ 0 := hj
    -- the divergence of the Ricci tensor is half the slope of its trace
    have bianchi : ∑ i, s i * p i * ricci s (second p h) i j =
        p j * (∑ k, s k * ricci s (second p h) k k) / 2 := by
      have e (k) : h k j = h j k := hh k j
      simp only [ricci, second, Fin.sum_univ_four, hh 1 0, hh 2 0, hh 3 0, hh 2 1, hh 3 1, hh 3 2]
      fin_cases j <;> simp [hh 1 0, hh 2 0, hh 3 0, hh 2 1, hh 3 1, hh 3 2] <;> ring
    have R0 : ∑ k, s k * ricci s (second p h) k k = 0 := by
      have e : ∑ i, s i * p i * ricci s (second p h) i j =
          p j * (∑ k, s k * ricci s (second p h) k k) / 4 := by
        rw [sum_congr rfl fun i _ => by rw [H i j]]
        simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
        linear_combination (p j * (∑ k, s k * ricci s (second p h) k k) / 4) * hs j
      rw [bianchi] at e
      have : p j * ∑ k, s k * ricci s (second p h) k k = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hj
    intro i j
    rw [H i j, R0]; simp
  · intro H i j
    simp [H]

end Ripples

/-! ## The count is fixed -/

section Load
open CapacityMetric WeakField Filter Topology

/-- A round static metric with clock factor `A` and radial factor `B`. The coordinate `r` is read from the
area of the shell. -/
def roundMetric (A B : ℝ) : Fin 4 → Point → ℝ :=
  ![fun _ => -A, fun _ => B, fun x => x 1 ^ 2 / (1 - x 2 ^ 2), fun x => x 1 ^ 2 * (1 - x 2 ^ 2)]

/-- Events per coordinate cell: the volume of the cell. -/
def events (g : Fin 4 → Point → ℝ) (x : Point) : ℝ := √|∏ a, g a x|

theorem events_round {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (x : Point) (hu : 1 - x 2 ^ 2 ≠ 0) :
    events (roundMetric A B) x = √(A * B) * x 1 ^ 2 := by
  have : ∏ a, roundMetric A B a x = -(A * B * (x 1 ^ 2) ^ 2) := by
    simp only [Fin.prod_univ_four, roundMetric]
    simp
    field_simp
  rw [events, this, abs_neg, abs_of_nonneg (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

/-- **A load keeps the count of events exactly when time and radius take equal shares.** -/
theorem count_iff_equal_shares {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (x : Point) (hr : x 1 ≠ 0)
    (hu : 1 - x 2 ^ 2 ≠ 0) :
    events (roundMetric A B) x = events (roundMetric 1 1) x ↔ A * B = 1 := by
  rw [events_round hA hB x hu, events_round one_pos one_pos x hu, mul_left_inj' (pow_ne_zero 2 hr),
    one_mul, Real.sqrt_one, Real.sqrt_eq_one]

/-- **Counting and the light cone fix the metric.** Radial light at the free share `(ν - K)/ν`, and an
unchanged count, give the capacity metric. -/
theorem metric_of_count {A B ν : ℝ} {K : ℝ → ℝ} (hA : 0 < A) (hB : 0 < B) (x : Point) (hr : x 1 ≠ 0)
    (hu : 1 - x 2 ^ 2 ≠ 0) (hf : 0 < clockSpeed ν (K (x 1)))
    (light : A = clockSpeed ν (K (x 1)) ^ 2 * B)
    (count : events (roundMetric A B) x = events (roundMetric 1 1) x) (a : Fin 4) :
    roundMetric A B a x = capacityMetric ν K a x := by
  obtain ⟨rfl, rfl⟩ := metric_forced hA hB hf light
    ((count_iff_equal_shares hA hB x hr hu).mp count)
  fin_cases a <;> rfl

private theorem const_beyond {R : ℝ} {F : ℝ → ℝ} (h : ∀ r ∈ Set.Ioi R, HasDerivAt F 0 r) :
    ∀ r ∈ Set.Ioi R, ∀ s ∈ Set.Ioi R, F r = F s := by
  intro r hr s hs
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht => (h t ht).hasDerivWithinAt) (fun t _ => by simp) (convex_Ioi R) hs hr
  simpa [sub_eq_zero] using this

/-- For a round load the trace-free equation says that the time and angle parts agree, which is
`r² K'' = 2 K`. -/
theorem traceFree_load (ν : ℝ) (hν : ν ≠ 0) (K K₁ : ℝ → ℝ) (K₂ : ℝ) (x : Point) (hr : x 1 ≠ 0)
    (hu : 1 - x 2 ^ 2 ≠ 0) (hf : clockSpeed ν (K (x 1)) ≠ 0)
    (h1 : ∀ᶠ s in 𝓝 (x 1), HasDerivAt K (K₁ s) s) (h2 : HasDerivAt K₁ K₂ (x 1)) :
    (∀ a b, einstein (capacityMetric ν K) a b x =
      if a = b then (∑ c, einstein (capacityMetric ν K) c c x) / 4 else 0) ↔
      x 1 ^ 2 * K₂ = 2 * K (x 1) := by
  have e := einstein_of_load ν hν K K₁ K₂ x hr hu hf h1 h2
  have t : ∑ c, einstein (capacityMetric ν K) c c x =
      2 * (-(K (x 1) + x 1 * K₁ (x 1)) / (ν * x 1 ^ 2)) +
        2 * (-(K₂ + 2 * K₁ (x 1) / x 1) / (2 * ν)) := by
    simp (decide := true) only [Fin.sum_univ_four, e, ite_true, ite_false]
    ring
  constructor
  · intro H
    have := H 0 0
    rw [t, e] at this
    simp only [true_or, ite_true] at this
    field_simp at this
    linarith
  · intro H a b
    rw [t, e]
    have k : K₂ = 2 * K (x 1) / x 1 ^ 2 := by field_simp; linarith
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, k]
      split_ifs <;> field_simp <;> ring
    · simp [hab]

/-- **A round load is a mass and a cosmological constant, and nothing else.** If the trace-free equation
holds everywhere outside `R`, then `K/ν = ρ/r + Λ r²/3` there. Both numbers are constants of
integration. By `CapacityMetric.point_load` the Einstein tensor is then `-Λ`. -/
theorem round_load (ν R : ℝ) (hν : ν ≠ 0) (hR : 0 ≤ R) (K K₁ K₂ : ℝ → ℝ)
    (h1 : ∀ r ∈ Set.Ioi R, HasDerivAt K (K₁ r) r) (h2 : ∀ r ∈ Set.Ioi R, HasDerivAt K₁ (K₂ r) r)
    (H : ∀ r ∈ Set.Ioi R, r ^ 2 * K₂ r = 2 * K r) :
    ∃ ρ Λ : ℝ, ∀ r ∈ Set.Ioi R, K r = ν * (ρ / r + Λ * r ^ 2 / 3) := by
  have pos {r : ℝ} (hr : r ∈ Set.Ioi R) : r ≠ 0 := (hR.trans_lt hr).ne'
  have id' (r : ℝ) := hasDerivAt_id' r
  have mass := const_beyond (F := fun r => (2 * K r - r * K₁ r) * r) (R := R) fun r hr => by
    refine ((((h1 r hr).const_mul 2).sub ((id' r).mul (h2 r hr))).mul (id' r)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination -H r hr
  have vac := const_beyond (F := fun r => (K r + r * K₁ r) * (r ^ 2)⁻¹) (R := R) fun r hr => by
    refine (((h1 r hr).add ((id' r).mul (h2 r hr))).mul
      (((id' r).pow 2).inv (pow_ne_zero 2 (pos hr)))).congr_deriv ?_
    have := pos hr
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply]
    field_simp
    linear_combination r * H r hr
  have hs : R + 1 ∈ Set.Ioi R := by simp
  refine ⟨(2 * K (R + 1) - (R + 1) * K₁ (R + 1)) * (R + 1) / (3 * ν),
    (K (R + 1) + (R + 1) * K₁ (R + 1)) * ((R + 1) ^ 2)⁻¹ / ν, fun r hr => ?_⟩
  have m := mass r hr _ hs
  have v := vac r hr _ hs
  rw [← m, ← v]
  have := pos hr
  field_simp
  ring

end Load

end E8Action.CountedEvents
