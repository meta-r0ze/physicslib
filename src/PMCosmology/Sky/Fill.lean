import PMCosmology.Sky.Growth
import E8Substrate.ChannelSymmetry
import E8Substrate.Selection
import PersistenceMechanics.Service
import E8Action.Machine.OpenReferenceFlow

/-!
# Empty space does not stretch

A region where every site is alike has one clock factor `N` and one length factor `b`.

* `clock_and_length`: the count fixes `N b³ = 1`. If light also moves at the free share `f`, then `b⁴ f = 1` and
  `N⁴ = f³`. `null_speed`: `N = v b` is the light cone for the speed `v`.
* `empty_unit`: with no load `N = b = 1`. So empty space grows as more addresses come into use, and not by a stretch.
* `kept_share`: more general, **the length of a step changes only if the free share changes.** On the links light goes a fixed part of a cell for each tick (`E8Transitions.RoundLight.flux_ratio`), so a sky whose nodes keep their places and their load does not grow at all.
* `stretch_has_top`: to stretch, the capacity in use has to rise everywhere. A site with one service left in a refresh, of `16 · 43`, is stretched by less than `5.2`. This holds if each refresh keeps a free service. The used capacity is a reading that no operation of the machine gives (`LoadedSite`), so this alone does not say that a sky grows by motion.
* `load_sets_length`: a loaded site has a volume between `1` and `1 + 2K/ν`, up to half load.
* `events_are_volume`: a region has `V` events per unit of its own time, however it is divided into sites.

**Does light move at the free share?** Open. `sector_share`: the free share is the share of service that is left.
`speed_iff`: a signal that uses all sixteen services of a sector moves at the free share exactly when every spare
service advances it. `tagged_crossing`: a signal with a channel of its own is not slowed. `empty_unit` needs only the unloaded speed.
-/

noncomputable section
namespace PMCosmology.Fill
open E8Action.WeakField E8Action.CountedEvents

/-- For a direction with unit spatial norm, the isotropic null equation
has the same positive coordinate speed in every direction. -/
theorem null_speed {N b v : ℝ} (hN : 0 < N) (hb : 0 < b) (hv : 0 ≤ v) :
    -(N ^ 2) + b ^ 2 * v ^ 2 = 0 ↔ N = v * b := by
  constructor
  · intro h
    have e : (N - v*b) * (N + v*b) = 0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))
  · intro h
    rw [h]
    ring

/-- **The clock and length of an alike region.** -/
theorem clock_and_length {N b f : ℝ} (hN : 0 < N) (hb : 0 < b) (x : E8Action.CapacityMetric.Point)
    (count : events (![fun _ => -N ^ 2, fun _ => b ^ 2, fun _ => b ^ 2, fun _ => b ^ 2]) x = 1)
    (light : N = f * b) : b ^ 4 * f = 1 ∧ N ^ 4 = f ^ 3 := by
  have h := (Growth.count_kept_iff hb hN x).mp count
  have h1 : N * b ^ 3 = 1 := by rw [h]; field_simp
  have h2 : b ^ 4 * f = 1 := by rw [light] at h1; linear_combination h1
  refine ⟨h2, ?_⟩
  have : f ^ 3 * (b ^ 4 * f) = f ^ 3 := by rw [h2, mul_one]
  rw [light]; linear_combination this

/-- **Load sets the length of a step.** If `K` counts the load and nothing else, a step is worth `1` in empty space, and
the volume of a site exceeds one by at most twice the used share. So volume is the number of sites, up to that. -/
theorem load_sets_length {ν K b : ℝ} (hν : 0 < ν) (hb : 0 < b) (h0 : 0 ≤ K) (half : K ≤ ν / 2)
    (h : b ^ 4 * clockSpeed ν K = 1) : 1 ≤ b ^ 3 ∧ b ^ 3 ≤ 1 + 2 * (K / ν) := by
  have e : clockSpeed ν K = 1 - K / ν := by unfold clockSpeed; field_simp
  have x0 : 0 ≤ K / ν := by positivity
  have x1 : K / ν ≤ 1 / 2 := by rw [div_le_iff₀ hν]; linarith
  rw [e] at h
  have hb1 : 1 ≤ b := by
    by_contra hc
    push Not at hc
    have : b ^ 4 < 1 := pow_lt_one₀ hb.le hc (by norm_num)
    nlinarith [pow_pos hb 4]
  have up : b ^ 3 ≤ b ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
  refine ⟨one_le_pow₀ hb1, up.trans ?_⟩
  have : 1 ≤ (1 + 2 * (K / ν)) * (1 - K / ν) := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith

/-- **Empty space does not stretch.** With no load a step and a tick are worth one. It can only grow by new sites. -/
theorem empty_unit {N b ν : ℝ} (hν : ν ≠ 0) (hb : 0 < b) (count : N * b ^ 3 = 1)
    (light : N = clockSpeed ν 0 * b) : N = 1 ∧ b = 1 := by
  have f1 : clockSpeed ν 0 = 1 := by simp [clockSpeed, hν]
  rw [f1, one_mul] at light
  have : b ^ 4 = 1 := by rw [light] at count; linear_combination count
  have : b = 1 := (pow_eq_one_iff_of_nonneg hb.le (by norm_num)).mp this
  exact ⟨light.trans this, this⟩

/-- **The same free share, the same length.** -/
theorem kept_share {b b' f : ℝ} (hb : 0 < b) (hb' : 0 < b') (h : b ^ 4 * f = 1) (h' : b' ^ 4 * f = 1) : b = b' := by
  have f0 : f ≠ 0 := by rintro rfl; simp at h
  exact (pow_left_inj₀ hb.le hb'.le four_ne_zero).1 (mul_right_cancel₀ f0 (h.trans h'.symm))

/-- **A stretch has a top.** The least free share is one service in a refresh. -/
theorem stretch_has_top {b f : ℝ} (hb : 0 < b) (h : b ^ 4 * f = 1) (least : 1 ≤ f * (E8Substrate.E8Values.nu * E8Substrate.E8Values.Delta)) :
    b ^ 4 ≤ E8Substrate.E8Values.nu * E8Substrate.E8Values.Delta ∧ b < 26 / 5 := by
  have p : 0 < b ^ 4 := by positivity
  have t : b ^ 4 ≤ E8Substrate.E8Values.nu * E8Substrate.E8Values.Delta := by
    calc b ^ 4 = b ^ 4 * 1 := (mul_one _).symm
      _ ≤ b ^ 4 * (f * (E8Substrate.E8Values.nu * E8Substrate.E8Values.Delta)) := mul_le_mul_of_nonneg_left least p.le
      _ = _ := by rw [← mul_assoc, h, one_mul]
  refine ⟨t, ?_⟩
  by_contra c
  have := pow_le_pow_left₀ (by norm_num) (not_lt.1 c) 4
  have n : (E8Substrate.E8Values.nu : ℝ) * E8Substrate.E8Values.Delta = 688 := by simp [E8Substrate.E8Values.nu_eq, E8Substrate.E8Values.Delta]; try norm_num
  rw [n] at t
  norm_num at this
  linarith

/-- **Events are volume.** `n` sites tick `1/N` times each in a unit of their own time. That is `V` events, for
every division of the region into sites. -/
theorem events_are_volume {N b : ℝ} (hN : N ≠ 0) (count : N * b ^ 3 = 1) (n : ℝ) : n / N = n * b ^ 3 := by
  rw [div_eq_iff hN]; linear_combination -n * count

section Transport
open E8Substrate E8Substrate.ChannelSymmetry Finset

/-- Unloaded weights invariant under the lattice generators give the free
fraction of one sector. This is the share of service, before identifying any
signal velocity. The mask need not be symmetric. -/
theorem sector_share (p : Bool × V4 → ℝ)
    (symm : ∀ i, ∀ x ∈ channels, p (gen i x) = p x)
    (unit : ∑ x ∈ channels, p x = 1) (side : Bool)
    (used : Finset V4) (fits : used ⊆ carriers 1 ∪ carriers 2) :
    2 * (∑ x ∈ (carriers 1 ∪ carriers 2) \ used, p (side, x)) =
      clockSpeed E8Values.nu used.card := by
  have size : (carriers 1 ∪ carriers 2).card = 16 := by
    have := channels_card
    rw [channels, card_product, card_univ, Fintype.card_bool] at this
    omega
  have bound := card_le_card fits
  rw [sum_congr rfl (g := fun _ => (1 : ℝ) / 32)
    (fun x hx => invariant_uniform p symm unit (side, x)
      (by simpa [channels] using (mem_sdiff.mp hx).1)),
    sum_const, nsmul_eq_mul, card_sdiff_of_subset fits, Nat.cast_sub bound, size]
  norm_num [clockSpeed]
  ring

/-- If one hop demands a sector's work, bounded debt forces its rate.
The free share is attained exactly when every residual service advances
that same stream. Nonnegative slack includes stalls and unrelated traffic. -/
theorem speed_iff {q : ℕ → Fin (E8Values.Delta + 1) → ℝ}
    {demand served spare : Fin E8Values.Delta → ℝ} {v B K : ℝ}
    (advance : ∀ n t, q n t.succ = q n t.castSucc + v*demand t - served t)
    (link : ∀ n, q (n+1) 0 = q n (Fin.last _))
    (bounded : ∀ n, 0 ≤ q n 0 ∧ q n 0 ≤ B)
    (hop : ∑ t, demand t = (E8Values.nu : ℝ))
    (budget : ∑ t, spare t = (E8Values.nu : ℝ) - K)
    (fit : ∀ t, served t ≤ spare t) :
    (E8Values.nu : ℝ) * (clockSpeed E8Values.nu K - v) =
      ∑ t, (spare t - served t) ∧
    v ≤ clockSpeed E8Values.nu K ∧
      (v = clockSpeed E8Values.nu K ↔ ∀ t, served t = spare t) := by
  have h := PersistenceMechanics.Service.persistent_cycle_service q demand served v B
    advance link bounded
  rw [hop] at h
  refine ⟨?_, ?_⟩
  · rw [sum_sub_distrib, budget, h]
    norm_num [clockSpeed]
    ring
  have le := sum_le_sum (s := univ) (fun t _ => fit t)
  have eq := sum_eq_sum_iff_of_le (s := univ) (fun t _ => fit t)
  simp only [mem_univ, forall_const, h, budget, E8Values.nu_eq] at le eq
  norm_num [clockSpeed] at le eq ⊢
  exact ⟨by linarith, (show v = (16 - K) / 16 ↔ v * 16 = 16 - K from
    eq_div_iff (by norm_num)).trans eq⟩

open E8Action.OpenReferenceFlow

/-- A competing execution on any labelled refresh. A tagged channel shifts
its two streams at its own slot. Other labels have separate registers.
The shift is reversible and agrees with the unexchanged walk stencil. -/
theorem tagged_crossing {active : Finset (Fin E8Values.Delta)}
    (label : ↥channels ≃ ↥active) (tag : ↥channels) {V : Type*}
    (s : State ℤ V) :
    let gate := fun t : Fin E8Values.Delta =>
      if t = (label tag).val then shiftEquiv (V := V) line else Equiv.refl _
    ∃ out : Fin (E8Values.Delta + 1) → State ℤ V,
      out 0 = s ∧ (∀ t, out t.succ = gate t (out t.castSucc)) ∧
      ∀ x : ℤ, (out (Fin.last _) x).2 = (s (x+1)).2 := by
  intro gate
  let j := (label tag).val
  refine ⟨fun i => if j.val < i.val then streamShift line s else s, by simp, ?_, ?_⟩
  · intro t
    by_cases h : t = j
    · subst t
      simp [gate, j, shiftEquiv]
    · have ne := mt Fin.ext h
      have same : j.val < t.val + 1 ↔ j.val < t.val := by omega
      simp only [gate, show (label tag).val = j from rfl, h, ↓reduceIte,
        Equiv.refl_apply, Fin.val_succ, Fin.val_castSucc, same]
  · intro x
    simp only [Fin.val_last, j.isLt, ↓reduceIte]
    rfl

end Transport

end PMCosmology.Fill
