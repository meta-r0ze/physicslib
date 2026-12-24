import PersistenceMechanics.Distinguishability
import PersistenceMechanics.Requirements
import PersistenceMechanics.Selection

/-!
# Growth: the other side of decay

**Selection does not see growth.** `survivor_common`: a cost shared by every candidate drops out of the
shares, whatever its sign. So the selection mathematics is the same for a family that dies and for one that
multiplies. It says who wins and not whether the whole grows.

**Repeat or grow.** The whole update is a bijection (`PMRequirements.bijective`).
* `repeat_or_grow`: a history returns exactly to its start, or its cost passes every bound.
* `decay_grows`: if one part is lost for good, the whole grows. A finite whole gets every part back
  (`Distinguishability.returns`), so a lasting decay needs a rest of the world without bound.
* `age_grows`: a system that can tell its age grows. PM does not ask for this: Causality tells ticks apart
  within a cycle only (`Distinguishability.ticks_repeat`).

**Growth against a limit.** Two different rules are called logistic.
* `smooth`: the logistic equation read once per tick. Odds are multiplied by `R`. `smooth_iterate`: `n` ticks
  multiply them by `Rⁿ`. It never overshoots.
* `late`: the logistic map `x ↦ r x (1 - x)`. It answers one tick late. `late_error`: near its rest point it
  is a correction with gain `r - 1`. `late_holds_iff`: the correction holds exactly for `1 < r < 3`. Beyond
  that the correction overshoots, which is where the period doublings and chaos of the map begin.
-/

noncomputable section
namespace PersistenceMechanics.Growth
open Filter Topology Requirements Selection

/-- **Selection does not see a shared rate.** -/
theorem survivor_common {ι : Type*} [Fintype ι] (p : ι → ℝ) (β : ℝ) (S : ι → ℝ) (f : ℝ) :
    survivor p β (fun i => S i + f) = survivor p β S := by
  funext i
  have e (j : ι) : p j * Real.exp (-β * (S j + f)) = p j * Real.exp (-β * S j) * Real.exp (-β * f) := by
    rw [mul_add, Real.exp_add]; ring
  simp only [survivor, e, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

/-! ## Repeat or grow -/

section Whole
variable {S : Type*} (r : PMRequirements S) (s : S)

/-- **Repeat or grow.** Under PM's three requirements a history returns to its start, or its cost passes
every bound. -/
theorem repeat_or_grow :
    (∃ n, 0 < n ∧ r.step^[n] s = s) ∨ Tendsto (fun n => r.cost (r.step^[n] s)) atTop atTop := by
  by_cases h : ∃ n, 0 < n ∧ r.step^[n] s = s
  · exact .inl h
  refine .inr (tendsto_atTop.2 fun c => ?_)
  have key : ∀ m n, m < n → r.step^[m] s ≠ r.step^[n] s := fun m n hmn e => by
    refine h ⟨n - m, by omega, r.conservation.iterate m ?_⟩
    rw [← Function.iterate_add_apply, show m + (n - m) = n by omega, e]
  have inj : Function.Injective fun n => r.step^[n] s := by
    intro m n e
    rcases lt_trichotomy m n with hl | hl | hl
    · exact (key m n hl e).elim
    · exact hl
    · exact (key n m hl e.symm).elim
  have fin := (r.finiteness c).preimage (inj.injOn (s := Set.univ).mono (Set.subset_univ _))
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [fin.compl_mem_cofinite] with n hn
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hn
  exact hn.le

/-- **A lasting decay makes the whole grow.** If something true at the start is lost and stays lost, the cost
of the whole passes every bound. -/
theorem decay_grows (alive : S → Prop) (h0 : alive s) (N : ℕ)
    (lost : ∀ n, N ≤ n → ¬ alive (r.step^[n] s)) :
    Tendsto (fun n => r.cost (r.step^[n] s)) atTop atTop := by
  refine (repeat_or_grow r s).resolve_left ?_
  rintro ⟨n, hn, e⟩
  have back : r.step^[n * N] s = s := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed e N
  refine lost (n * N) (Nat.le_mul_of_pos_left N hn) ?_
  rwa [back]

/-- **A system that can tell its age grows.** -/
theorem age_grows (age : S → ℕ) (h : ∀ n, age (r.step^[n] s) = n) :
    Tendsto (fun n => r.cost (r.step^[n] s)) atTop atTop :=
  decay_grows r s (fun x => age x = 0) (h 0) 1 fun n hn => by rw [h]; omega

/-- Reverse the closed update with exactly the same cost and finite sublevels. -/
def reverse : PMRequirements S :=
  let e := (Equiv.ofBijective r.step r.bijective).symm
  ⟨e, r.cost, r.finiteness, e.injective, e.surjective⟩

/-- A nonreturning orbit escapes every cost bound in both time directions. -/
theorem both_ends (h : ¬ ∃ n, 0 < n ∧ r.step^[n] s = s) :
    Tendsto (fun n => r.cost (r.step^[n] s)) atTop atTop ∧
    Tendsto (fun n => r.cost ((reverse r).step^[n] s)) atTop atTop := by
  refine ⟨(repeat_or_grow r s).resolve_left h, (repeat_or_grow (reverse r) s).resolve_left ?_⟩
  rintro ⟨n, hn, he⟩
  have inv : Function.LeftInverse r.step (reverse r).step :=
    (Equiv.ofBijective r.step r.bijective).right_inv
  exact h ⟨n, hn, by simpa only [he] using inv.iterate n s⟩

/-- Every two-sided orbit has a least-cost state. Ties are allowed. -/
theorem orbit_minimum :
    let orbit := Set.range (fun n : ℕ => r.step^[n] s) ∪
      Set.range (fun n : ℕ => (reverse r).step^[n] s)
    ∃ x ∈ orbit, ∀ y ∈ orbit, r.cost x ≤ r.cost y := by
  intro orbit
  have hs : s ∈ orbit := Or.inl ⟨0, rfl⟩
  obtain ⟨x, hx, low⟩ := Set.exists_min_image (orbit ∩ {y | r.cost y ≤ r.cost s})
    r.cost ((r.finiteness _).subset Set.inter_subset_right) ⟨s, hs, le_refl (r.cost s)⟩
  refine ⟨x, hx.1, fun y hy => ?_⟩
  rcases le_total (r.cost y) (r.cost s) with h | h
  · exact low y ⟨hy, h⟩
  · exact le_trans (show r.cost x ≤ r.cost s from hx.2) h

/-- Even allowing idle ticks, a globally nonshrinking closed rule can only cycle. -/
theorem nonshrinking_returns (mono : ∀ x, r.cost x ≤ r.cost (r.step x)) :
    ∃ n, 0 < n ∧ r.step^[n] s = s := by
  by_contra h
  obtain ⟨n, hn⟩ := ((both_ends r s h).2.eventually (eventually_gt_atTop (r.cost s))).exists
  refine hn.not_ge ?_
  clear hn
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have inv : Function.LeftInverse r.step (reverse r).step :=
      (Equiv.ofBijective r.step r.bijective).right_inv
    exact le_trans (by simpa only [inv _] using mono ((reverse r).step ((reverse r).step^[n] s))) ih

end Whole

/-! ## Growth against a limit -/

/-- The logistic equation read once per tick: the odds are multiplied by `R`. -/
def smooth (R x : ℝ) : ℝ := R * x / (1 + (R - 1) * x)

/-- `n` ticks multiply the odds by `Rⁿ`. -/
theorem smooth_iterate {R x : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x) (n : ℕ) :
    (smooth R)^[n] x = smooth (R ^ n) x := by
  induction n with
  | zero => simp [smooth]
  | succ n ih =>
    have h1 : 1 ≤ R ^ n := one_le_pow₀ hR
    have a : 0 < 1 + (R ^ n - 1) * x := by nlinarith
    have b : 0 < 1 + (R ^ n - 1) * x + (R - 1) * (R ^ n * x) := by
      have : 0 ≤ (R - 1) * (R ^ n * x) := by
        apply mul_nonneg (by linarith); positivity
      linarith
    have c : 0 < 1 + (R * R ^ n - 1) * x := by nlinarith
    rw [Function.iterate_succ_apply', ih, pow_succ']
    unfold smooth
    set A := 1 + (R ^ n - 1) * x with hA
    have b' : 1 + (R - 1) * (R ^ n * x / A) = (A + (R - 1) * (R ^ n * x)) / A := by
      field_simp
    have c' : 1 + (R * R ^ n - 1) * x = A + (R - 1) * (R ^ n * x) := by rw [hA]; ring
    rw [b', c', ← mul_div_assoc, div_div_div_cancel_right₀ a.ne', mul_assoc]

/-- The logistic map: growth that feels its limit one tick late. -/
def late (r x : ℝ) : ℝ := r * x * (1 - x)

/-- **The map is a correction with gain `r - 1`** about its rest point `1 - 1/r`. -/
theorem late_error {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    late r x - (1 - 1 / r) = (1 - (r - 1)) * (x - (1 - 1 / r)) - r * (x - (1 - 1 / r)) ^ 2 := by
  unfold late; field_simp; ring

/-- **The correction shrinks small errors exactly for `1 < r < 3`.** -/
theorem late_holds_iff (r : ℝ) : |1 - (r - 1)| < 1 ↔ 1 < r ∧ r < 3 := by
  rw [abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end PersistenceMechanics.Growth
