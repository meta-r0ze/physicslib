import E8Transitions.Growth
import E8Substrate.ChannelSymmetry
import E8Substrate.Selection
import PersistenceMechanics.Service
import E8Action.Machine.OpenReferenceFlow

/-!
# Conditional capacity bounds in a homogeneous region

Count fixes N b³ = 1. The isotropic null cone fixes speed N/b in lattice
coordinates. Identifying that speed with unused bandwidth is an extra
transport law: `E8Action.LightShare` proves it for the mode spread equally over a
sector. Even the static `CountedEvents.metric_of_count` takes light as a hypothesis. PM-2 §7 reads K as expected structural complexity of the load.

If K is the load alone, empty space does not stretch (`empty_unit`), and
volume is the number of sites up to the load (`load_sets_length`).
`continuous_budget` allows arbitrary stretch. `stretch_limit` needs a
minimum free bandwidth. `events_are_volume` is a rate identity at fixed
volume and supplies no update between configurations.
-/

noncomputable section
namespace E8Transitions.Fill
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

/-- Effective deficit if propagation reads the free share. -/
theorem stretch_fills {ν K b : ℝ} (hν : 0 < ν) (hb : 0 < b) (h : b ^ 4 * clockSpeed ν K = 1) :
    K = ν * (1 - 1 / b ^ 4) := by
  unfold clockSpeed at h
  field_simp at h ⊢
  linear_combination -h

/-- **One doubling uses all channels but one.** -/
theorem one_doubling {K : ℝ} (h : (2 : ℝ) ^ 4 * clockSpeed (E8Substrate.E8Values.nu : ℝ) K = 1) : K = 15 := by
  rw [stretch_fills (by norm_num [E8Substrate.E8Values.nu]) two_pos h]
  norm_num [E8Substrate.E8Values.nu]

/-- Every stretch at least one fits a positive real free share. -/
theorem continuous_budget {b : ℝ} (hb : 1 ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ K < 16 ∧ b ^ 4 * clockSpeed 16 K = 1 := by
  have hp : 1 ≤ b ^ 4 := one_le_pow₀ hb
  have h : 0 < b ^ 4 := by linarith
  refine ⟨16 - 16 / b ^ 4, sub_nonneg.mpr ((div_le_iff₀ h).mpr (by linarith)),
    sub_lt_self _ (by positivity), ?_⟩
  unfold clockSpeed
  field_simp
  ring

/-- If matter reserves M separately from the deficit K read by light,
one further free unit requires b⁴(1+M) ≤ 16. -/
theorem separate_reserve {b K M : ℝ} (budget : K + M + 1 ≤ 16)
    (h : b ^ 4 * clockSpeed 16 K = 1) : b ^ 4 * (1 + M) ≤ 16 := by
  unfold clockSpeed at h
  have e : b ^ 4 * (16 - K) = 16 := by linarith
  exact (mul_le_mul_of_nonneg_left (by linarith : 1 + M ≤ 16 - K)
    (show 0 ≤ b ^ 4 by positivity)).trans e.le

/-- A running clock alone gives strict positivity. A free unit gives the bound. -/
theorem stretch_limit {K b : ℝ} (hb : 0 < b) (h0 : 0 ≤ K) (hK : K ≤ 15)
    (h : b ^ 4 * clockSpeed (E8Substrate.E8Values.nu : ℝ) K = 1) : 1 ≤ b ∧ b ≤ 2 := by
  have e : b ^ 4 * (16 - K) = 16 := by
    have : clockSpeed (E8Substrate.E8Values.nu : ℝ) K = (16 - K) / 16 := by
      norm_num [clockSpeed, E8Substrate.E8Values.nu]
    rw [this] at h; linarith
  have p : 0 < b ^ 4 := by positivity
  constructor
  · by_contra hc
    push Not at hc
    have : b ^ 4 < 1 := pow_lt_one₀ hb.le hc (by norm_num)
    nlinarith
  · by_contra hc
    push Not at hc
    have : (2 : ℝ) ^ 4 < b ^ 4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    nlinarith

/-- **Sites follow volume.** A region of `n` sites has volume `V = n b³`. -/
theorem sites_follow_volume {K b n : ℝ} (hb : 0 < b) (hn : 0 ≤ n)
    (h0 : 0 ≤ K) (free : K ≤ 15)
    (h : b ^ 4 * clockSpeed (E8Substrate.E8Values.nu : ℝ) K = 1) :
    n * b ^ 3 / 8 ≤ n ∧ n ≤ n * b ^ 3 := by
  obtain ⟨h1, h2⟩ := stretch_limit hb h0 free h
  have a1 : 1 ≤ b ^ 3 := one_le_pow₀ h1
  have a2 : b ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hb.le h2 3
  constructor <;> nlinarith

/-- **Events are volume.** `n` sites tick `1/N` times each in a unit of their own time. That is `V` events, for
every division of the region into sites. -/
theorem events_are_volume {N b : ℝ} (hN : N ≠ 0) (count : N * b ^ 3 = 1) (n : ℝ) : n / N = n * b ^ 3 := by
  rw [div_eq_iff hN]; linear_combination -n * count

section Transport
open E8Substrate E8Substrate.ChannelSymmetry Finset

/-- The two D₄ sectors fit the clock with one visit per label.
The equivalence leaves their order free. -/
theorem labelled_clock :
    ∃ active : Finset (Fin E8Values.Delta),
      NoAdjacentIdle (finRotate E8Values.Delta) active ∧ Nonempty (↥channels ≃ ↥active) := by
  obtain ⟨a, ha, gap⟩ := baseline_schedule_exists
  exact ⟨a, gap, ⟨Fintype.equivOfCardEq (by simp [channels_card, ha])⟩⟩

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

/-- A positive integral number of advancing services in each refresh
forces the free-unit condition even if the load is fractional. -/
theorem service_floor {K : ℝ} {moves : ℕ} (runs : 0 < moves)
    (fit : (moves : ℝ) + K ≤ E8Values.nu) : K ≤ 15 := by
  have h : (1 : ℝ) ≤ moves := by exact_mod_cast runs
  norm_num at fit
  linarith

/-- The one-unit lower bound on progress alone suffices for doubling
as an upper bound. It need not exhaust the available services. -/
theorem progress_limit {b v : ℝ} (count_light : b ^ 4 * v = 1)
    (moves : 1 ≤ (E8Values.nu : ℝ) * v) : b ≤ 2 := by
  norm_num at moves
  by_contra! h
  have more : (2 : ℝ)^4 < b^4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  nlinarith [mul_lt_mul_of_pos_right more (show 0 < v by linarith)]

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

/-- Whole services and bounded debt permit one registration every m refreshes.
The residual phase stays below one service. The longer cycle requires a
retained phase label, so this tests balance alone. -/
theorem sparse_service (m : ℕ) (hm : 1 < m) :
    (0 : ℝ) < 1 / (m : ℝ) ∧ 1 / (m : ℝ) < 1 ∧
    ∀ n : ℕ, (n : ℝ) / m - (↑(n / m) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
  have big : (1 : ℝ) < m := by exact_mod_cast hm
  have pos : (0 : ℝ) < m := by linarith
  refine ⟨by positivity, (div_lt_iff₀ pos).mpr (by linarith), fun n => ?_⟩
  have ident : (↑(n % m) : ℝ) + (m : ℝ) * (↑(n / m) : ℝ) = n := by
    exact_mod_cast Nat.mod_add_div n m
  have small : (↑(n % m) : ℝ) < m := by exact_mod_cast Nat.mod_lt n (by omega : 0 < m)
  have lo : (0 : ℝ) ≤ ↑(n % m) := by positivity
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ pos).mpr (by linarith)),
    sub_lt_iff_lt_add.mpr ((div_lt_iff₀ pos).mpr (by linarith))⟩

end Transport

end E8Transitions.Fill
