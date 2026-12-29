import E8Transitions.TickSpeeds
import E8Transitions.Space

/-!
# What the kept square of the step is

`Space.charge`: one address `hop` overlaps each of the 22 ticks by the square of its step in space (`far`, four times the square in hops).

**It counts ticks of three kinds.** In space a tick stands still, goes `√3/2` of a hop, or goes one hop. `kinds`: each kind has an address that overlaps
its own ticks by `1` and the others by `0`. `hop_from_kinds`: `hop` is `3` times the second and `4` times the third, up to `AlignedSectors.q`.
* `kinds_kept`: if ticks go in and ticks come out with the same sum, then the number of ticks of each kind is kept. The kept square is one reading of this.
* The law behind it is only that the sum of the steps is kept in E8. An address reads that sum. Nothing new is kept.

**The address.**
* `freedom`: the addresses that do this are `hop + n still`, and no others. `cost`: such an address costs `98 + 2 n²`. `least`: so `hop` is the only one of least cost.
* `parts`: it has no part in space. It is `2 rest` in the spacetime D₄ and an address of cost `82` in the internal D₄, with the trivial glue key. It overlaps
  `cu` by `0`.
* `spacetime_only_forward`: of the 24 roots of the spacetime D₄, on which records walk, it works for the six forward ticks only. There it is the clock step.
  `few_roots`: of all 240 roots it works for 38.

**Histories.**
* `charge_sum`: it reads the sum of the squares of the steps, from the end of the path alone. `repeat_step`: the square of the sum is another thing: `n²` against `n`.
* `parting`: the two differ by all the cross terms. `n` times the charge less the square of the sum is the sum of `far` over all pairs of steps, each once.
  `parting_kept`: so a meeting of any number of ticks keeps the total rate of parting. `square_le`: the square of the sum is at most `n` times the charge.

**What it is not.**
* `blind`: for a word of spacetime ticks it is `4` for each tick, at rest and at every speed. So it does not read the motion of a record.
* `same_motion`: two ticks can have the same step in space, one with no internal part and one with one. So motion does not fix the internal part.
* `split_cost`: the cost of a tick is its square in space and a rest. That is the theorem of Pythagoras for the norm `2`. It gives the rest no clock.
* `grows`, `pairs_cancel`: along a path it grows in proportion to the ticks, as the missing ledger of `PMCosmology.TwoAccounts` must. But the states are differences, and
  over all differences of a collection it adds up to zero, as every address does. Only a zero of the address, given from outside, makes it a total. It has also no price.
-/

noncomputable section
open Matrix Finset
namespace E8Transitions.StepCharge
open E8Substrate E8Substrate.Lattices E8Substrate.E8Unique E8Action.ClockRing E8Action.ClockAlignment TickCount Space TickSpeeds

/-! ## Three kinds -/

def kind0 : V := ![0, 1, 0, 0, 0, 0, 0, 0]
def kind3 : V := ![0, 1, 0, 1, 1, 0, 0, 0]
def kind4 : V := ![1, 2, 2, 2, 1, 0, 0, 0]

/-- **Each kind has an address that counts it.** -/
theorem kinds : ∀ r ∈ ticks, pairing r kind0 = (if far r = 0 then 1 else 0) ∧ pairing r kind3 = (if far r = 3 then 1 else 0) ∧
    pairing r kind4 = (if far r = 4 then 1 else 0) := by decide +kernel

theorem hop_from_kinds : hop = (3 : ℤ) • kind3 + (4 : ℤ) • kind4 + (2 : ℤ) • E8Action.AlignedSectors.q ∧ count = kind0 + kind3 + kind4 + E8Action.AlignedSectors.q := by decide +kernel

theorem sum_pair (L : List V) (q : V) : pairing L.sum q = (L.map fun r => pairing r q).sum := by
  induction L with
  | nil => simp [pairing]
  | cons a L ih => rw [List.sum_cons, pair_add_left, ih, List.map_cons, List.sum_cons]

theorem count_kind (L : List V) (q : V) (p : V → Prop) [DecidablePred p] (h : ∀ r ∈ L, pairing r q = if p r then 1 else 0) :
    pairing L.sum q = (L.filter p).length := by
  rw [sum_pair]
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih fun r hr => h r (List.mem_cons_of_mem _ hr), h a List.mem_cons_self, List.filter_cons]
    by_cases c : p a <;> simp [c]; ring

/-- **What a meeting of ticks keeps.** The number of ticks, the number of each kind, and the sum of the squares of the steps. -/
theorem kinds_kept {L L' : List V} (h : ∀ r ∈ L, r ∈ ticks) (h' : ∀ r ∈ L', r ∈ ticks) (s : L.sum = L'.sum) :
    L.length = L'.length ∧ (L.filter fun r => far r = 0).length = (L'.filter fun r => far r = 0).length ∧
      (L.filter fun r => far r = 3).length = (L'.filter fun r => far r = 3).length ∧
      (L.filter fun r => far r = 4).length = (L'.filter fun r => far r = 4).length ∧ (L.map far).sum = (L'.map far).sum := by
  have k (q : V) (n : ℤ) (e : ∀ r ∈ ticks, pairing r q = if far r = n then 1 else 0) :
      (L.filter fun r => far r = n).length = (L'.filter fun r => far r = n).length := by
    have a := count_kind L q (fun r => far r = n) fun r hr => e r (h r hr)
    have b := count_kind L' q (fun r => far r = n) fun r hr => e r (h' r hr)
    rw [s, b] at a
    exact_mod_cast a.symm
  have f (M : List V) (hM : ∀ r ∈ M, r ∈ ticks) : (M.map far).sum = pairing M.sum hop := by
    rw [sum_pair]
    exact congrArg List.sum (List.map_congr_left fun r hr => charge r (mem_ticks.1 (hM r hr)).1 (mem_ticks.1 (hM r hr)).2)
  refine ⟨?_, k kind0 0 fun r hr => (kinds r hr).1, k kind3 3 fun r hr => (kinds r hr).2.1, k kind4 4 fun r hr => (kinds r hr).2.2, ?_⟩
  · have a := TickCount.ticks L fun r hr => mem_ticks.1 (h r hr)
    have b := TickCount.ticks L' fun r hr => mem_ticks.1 (h' r hr)
    rw [s, b] at a
    exact_mod_cast a.symm
  · rw [f L h, f L' h', s]

/-! ## The address -/

def row (r : V) (j : Fin 8) : ℤ := ∑ i, r i * Lattices.gram i j

theorem pair_explicit (r q : V) : pairing r q = row r 0 * q 0 + row r 1 * q 1 + row r 2 * q 2 + row r 3 * q 3 + row r 4 * q 4 +
    row r 5 * q 5 + row r 6 * q 6 + row r 7 * q 7 := by
  have e : pairing r q = ∑ j, row r j * q j := by
    simp only [pairing, row, dotProduct, mulVec, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [e, Fin.sum_univ_eight]

/-- **The whole freedom.** -/
theorem freedom (q : V) : (∀ r ∈ rootList, clockReading r = 1 → pairing r q = far r) ↔ ∃ n : ℤ, q = hop + n • E8Action.AlignedSectors.q := by
  constructor
  · intro h
    have h0 : (-1) * q 0 + (1) * q 4 + (-1) * q 5 = 3 := by
      have a := h ![-2, -2, -3, -4, -3, -3, -2, -1] (by decide +kernel) (by decide +kernel)
      rw [show far ![-2, -2, -3, -4, -3, -3, -2, -1] = 3 by decide +kernel, pair_explicit] at a
      have k : row ![-2, -2, -3, -4, -3, -3, -2, -1] = ![-1, 0, 0, 0, 1, -1, 0, 0] := by decide +kernel
      rw [k] at a
      simpa using a
    have h1 : (1) * q 0 + (-1) * q 2 + (1) * q 4 + (-1) * q 5 = 3 := by
      have a := h ![-1, -2, -3, -4, -3, -3, -2, -1] (by decide +kernel) (by decide +kernel)
      rw [show far ![-1, -2, -3, -4, -3, -3, -2, -1] = 3 by decide +kernel, pair_explicit] at a
      have k : row ![-1, -2, -3, -4, -3, -3, -2, -1] = ![1, 0, -1, 0, 1, -1, 0, 0] := by decide +kernel
      rw [k] at a
      simpa using a
    have h2 : (-1) * q 0 + (1) * q 2 + (-1) * q 6 = 4 := by
      have a := h ![-1, -1, -1, -2, -2, -2, -2, -1] (by decide +kernel) (by decide +kernel)
      rw [show far ![-1, -1, -1, -2, -2, -2, -2, -1] = 4 by decide +kernel, pair_explicit] at a
      have k : row ![-1, -1, -1, -2, -2, -2, -2, -1] = ![-1, 0, 1, 0, 0, 0, -1, 0] := by decide +kernel
      rw [k] at a
      simpa using a
    have h3 : (-1) * q 0 + (1) * q 2 + (-1) * q 5 + (1) * q 6 + (-1) * q 7 = 4 := by
      have a := h ![-1, -1, -1, -2, -2, -2, -1, -1] (by decide +kernel) (by decide +kernel)
      rw [show far ![-1, -1, -1, -2, -2, -2, -1, -1] = 4 by decide +kernel, pair_explicit] at a
      have k : row ![-1, -1, -1, -2, -2, -2, -1, -1] = ![-1, 0, 1, 0, 0, -1, 1, -1] := by decide +kernel
      rw [k] at a
      simpa using a
    have h4 : (-1) * q 0 + (1) * q 2 + (-1) * q 5 + (1) * q 7 = 4 := by
      have a := h ![-1, -1, -1, -2, -2, -2, -1, 0] (by decide +kernel) (by decide +kernel)
      rw [show far ![-1, -1, -1, -2, -2, -2, -1, 0] = 4 by decide +kernel, pair_explicit] at a
      have k : row ![-1, -1, -1, -2, -2, -2, -1, 0] = ![-1, 0, 1, 0, 0, -1, 0, 1] := by decide +kernel
      rw [k] at a
      simpa using a
    have h5 : (-1) * q 0 + (1) * q 1 + (-1) * q 4 + (1) * q 5 = 0 := by
      have a := h ![-1, 0, -1, -1, -1, 0, 0, 0] (by decide +kernel) (by decide +kernel)
      rw [show far ![-1, 0, -1, -1, -1, 0, 0, 0] = 0 by decide +kernel, pair_explicit] at a
      have k : row ![-1, 0, -1, -1, -1, 0, 0, 0] = ![-1, 1, 0, 0, -1, 1, 0, 0] := by decide +kernel
      rw [k] at a
      simpa using a
    have h6 : (-1) * q 0 + (1) * q 4 + (-1) * q 6 = 3 := by
      have a := h ![0, 1, 1, 2, 2, 1, 0, 0] (by decide +kernel) (by decide +kernel)
      rw [show far ![0, 1, 1, 2, 2, 1, 0, 0] = 3 by decide +kernel, pair_explicit] at a
      have k : row ![0, 1, 1, 2, 2, 1, 0, 0] = ![-1, 0, 0, 0, 1, 0, -1, 0] := by decide +kernel
      rw [k] at a
      simpa using a
    refine ⟨q 3 - 13, ?_⟩
    have r (i : Fin 8) : (hop + (q 3 - 13) • E8Action.AlignedSectors.q) i = hop i + (q 3 - 13) * E8Action.AlignedSectors.q i := rfl
    funext i
    rw [r]
    fin_cases i
    · change q 0 = 4 + (q 3 - 13) * 0
      omega
    · change q 1 = 11 + (q 3 - 13) * 0
      omega
    · change q 2 = 8 + (q 3 - 13) * 0
      omega
    · change q 3 = 13 + (q 3 - 13) * 1
      omega
    · change q 4 = 7 + (q 3 - 13) * 0
      omega
    · change q 5 = 0 + (q 3 - 13) * 0
      omega
    · change q 6 = 0 + (q 3 - 13) * 0
      omega
    · change q 7 = 0 + (q 3 - 13) * 0
      omega
  · rintro ⟨n, rfl⟩ r hr hc
    have e : pairing r (hop + n • E8Action.AlignedSectors.q) = pairing r hop + n * pairing r E8Action.AlignedSectors.q := by
      change B _ _ _ = B _ _ _ + _ * B _ _ _
      rw [B_add_right, B_smul_right]
    have z : pairing r E8Action.AlignedSectors.q = 0 := by exact (B_comm hyp_gram _ _).trans (untouched_right_angle.2.1 r hr hc)
    rw [e, z, mul_zero, add_zero, charge r hr hc]

theorem cost (n : ℤ) : pairing (hop + n • E8Action.AlignedSectors.q) (hop + n • E8Action.AlignedSectors.q) = 98 + 2 * n ^ 2 := by
  have a : B Lattices.gram hop hop = 98 := by decide +kernel
  have b : B Lattices.gram hop E8Action.AlignedSectors.q = 0 := by decide +kernel
  have b' : B Lattices.gram E8Action.AlignedSectors.q hop = 0 := by decide +kernel
  have c : B Lattices.gram E8Action.AlignedSectors.q E8Action.AlignedSectors.q = 2 := by decide +kernel
  change B Lattices.gram _ _ = _
  simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, a, b, b', c]
  ring

/-- **`hop` is the only address of least cost.** -/
theorem least {q : V} (h : ∀ r ∈ rootList, clockReading r = 1 → pairing r q = far r) : 98 ≤ pairing q q ∧ (pairing q q = 98 → q = hop) := by
  obtain ⟨n, rfl⟩ := (freedom q).1 h
  rw [cost]
  refine ⟨by nlinarith [sq_nonneg n], fun e => ?_⟩
  have : n = 0 := by nlinarith [sq_nonneg n]
  rw [this, zero_smul, add_zero]

/-- The internal part. -/
def inside : V := ![0, 9, 4, 9, 5, 0, 0, 0]

/-- **No part in space, a part in each D₄.** -/
theorem parts : hop = (2 : ℤ) • RestTicks.rest + inside ∧ (∀ r ∈ spacetimeRoots, pairing inside r = 0) ∧
    (∀ r ∈ internalRoots, pairing RestTicks.rest r = 0) ∧ place hop = 0 ∧ pairing inside inside = 82 ∧ glueKey hop = 0 ∧
    pairing hop ClockPlane.cu = 0 ∧ pairing hop ClockPlane.cv = -18 ∧ pairing hop count = 36 ∧ pairing hop E8Action.AlignedSectors.q = 0 := by decide +kernel

/-- **On the spacetime D₄ it is the clock step**, and agrees with the square of the motion for the forward ticks alone. -/
theorem spacetime_only_forward : ∀ r ∈ spacetimeRoots, (clockReading r = 1 ∧ pairing r hop = 4 ∧ far r = 4) ∨
    (clockReading r = -1 ∧ pairing r hop = -4 ∧ far r = 4) ∨ (clockReading r = 0 ∧ pairing r hop = 0 ∧ far r = 8) := by decide +kernel

theorem few_roots : (rootList.filter fun r => far r = pairing r hop).length = 38 := by decide +kernel

/-! ## Histories -/

/-- **The sum of the squares of the steps is read from the end of the path.** -/
theorem charge_sum (L : List V) (h : ∀ r ∈ L, r ∈ ticks) : pairing L.sum hop = (L.map far).sum := by
  rw [sum_pair]
  exact congrArg List.sum (List.map_congr_left fun r hr => (charge r (mem_ticks.1 (h r hr)).1 (mem_ticks.1 (h r hr)).2).symm)

/-- **The square of the sum is another thing.** -/
theorem repeat_step {r : V} (hr : r ∈ ticks) (n : ℕ) : pairing (n • r) hop = n * far r ∧ far (n • r) = n ^ 2 * far r := by
  constructor
  · rw [charge r (mem_ticks.1 hr).1 (mem_ticks.1 hr).2, ← natCast_zsmul]; exact B_smul_left _ _ _
  · simp only [far, place_nsmul, Pi.smul_apply, smul_eq_mul]; ring

theorem place_sum {n : ℕ} (x : Fin n → V) : place (∑ i, x i) = ∑ i, place (x i) := by
  let f : V →+ (Fin 3 → ℤ) := ⟨⟨place, by funext i; simp [place, pairing]⟩, place_add⟩
  exact map_sum f x _

/-- **All the cross terms.** For any steps, the squares of all relative steps add up to this. -/
theorem parting {n : ℕ} (x : Fin n → V) : ∑ i, ∑ j, far (x i - x j) = 2 * (n * ∑ i, far (x i) - far (∑ i, x i)) := by
  have one (y : Fin n → ℤ) : ∑ i, ∑ j, (y i - y j) ^ 2 = 2 * (n * ∑ i, y i ^ 2 - (∑ i, y i) ^ 2) := by
    have e : ∀ i j, (y i - y j) ^ 2 = y i ^ 2 + y j ^ 2 - 2 * (y i * y j) := fun i j => by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  simp only [far, place_sub, place_sum, Pi.sub_apply, Finset.sum_apply, sum_add_distrib, one]
  ring

theorem charge_fin {n : ℕ} (x : Fin n → V) (h : ∀ i, x i ∈ ticks) : ∑ i, far (x i) = pairing (∑ i, x i) hop := by
  let f : V →+ ℤ := ⟨⟨fun v => pairing v hop, by simp [pairing]⟩, fun a b => pair_add_left a b hop⟩
  rw [show pairing (∑ i, x i) hop = ∑ i, pairing (x i) hop from map_sum f x _]
  exact sum_congr rfl fun i _ => charge _ (mem_ticks.1 (h i)).1 (mem_ticks.1 (h i)).2

/-- **A meeting of any number of ticks keeps the total rate of parting.** -/
theorem parting_kept {n : ℕ} (x y : Fin n → V) (hx : ∀ i, x i ∈ ticks) (hy : ∀ i, y i ∈ ticks) (s : ∑ i, x i = ∑ i, y i) :
    ∑ i, ∑ j, far (x i - x j) = ∑ i, ∑ j, far (y i - y j) := by
  rw [parting, parting, charge_fin x hx, charge_fin y hy, s]

theorem square_le {n : ℕ} (x : Fin n → V) (h : ∀ i, x i ∈ ticks) : far (∑ i, x i) ≤ n * pairing (∑ i, x i) hop := by
  have p := parting x
  rw [charge_fin x h] at p
  have : 0 ≤ ∑ i, ∑ j, far (x i - x j) := sum_nonneg fun i _ => sum_nonneg fun j _ => far_nonneg _
  linarith

/-! ## What it is not -/

/-- **It does not see how fast a word of spacetime ticks goes.** -/
theorem blind (L : List V) (h : ∀ r ∈ L, r ∈ RestTicks.spacetimeTicks) : pairing L.sum hop = 4 * L.length := by
  have f : ∀ r ∈ RestTicks.spacetimeTicks, pairing r hop = 4 := by decide +kernel
  rw [sum_pair, List.map_congr_left (g := fun _ => (4 : ℤ)) fun r hr => f r (h r hr)]
  simp [mul_comm]

/-- **One motion, two internal parts.** -/
theorem same_motion : ∃ r ∈ ticks, ∃ s ∈ ticks, place r = place s ∧ r ≠ s ∧ (∀ i ∈ internalRoots, pairing r i = 0) ∧
    ∃ i ∈ internalRoots, pairing s i ≠ 0 := by decide +kernel

theorem split_cost : ∀ r ∈ ticks, 4 * pairing r r = far r + pairing r ((8 : ℤ) • count - hop) ∧ 4 ≤ pairing r ((8 : ℤ) • count - hop) := by
  decide +kernel

/-- Along a path of one repeated tick the reading grows in proportion to the ticks. It depends on the address `x` at the start. -/
theorem grows (x : V) {r : V} (hr : r ∈ ticks) (n : ℕ) : pairing (x + n • r) hop = pairing x hop + n * far r := by
  rw [pair_add_left, (repeat_step hr n).1]

/-- **Over all differences of a collection every address adds up to zero.** -/
theorem pairs_cancel {n : ℕ} (x : Fin n → V) (q : V) : ∑ i, ∑ j, pairing (x i - x j) q = 0 := by
  have e (a b : V) : pairing (a - b) q = pairing a q - pairing b q := by rw [sub_eq_add_neg, pair_add_left, pair_neg_left]; rfl
  simp only [e, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

end E8Transitions.StepCharge
