import PersistenceMechanics.PillarNecessity
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.LinearCombination

/-!
# An uncorrected angle leaves every proper set of directions

A record coordinate that is an angle (measured in turns), advanced by a fixed step `xi` per tick and
never corrected (no Map signal), wanders. If `xi` is irrational, its forward orbit comes within any
`epsilon` of every angle (`forward_orbit_near`, from Dirichlet's approximation
`Real.exists_nat_abs_mul_sub_round_le`). So it leaves any set of angles that misses an arc
(`wander_leaves`), and a record whose viable set misses an arc does not persist
(`uncorrected_angle_not_persists`).

The remaining case is a viable set that contains every angle: then the record's identity does not
read the angle. For colour (KA `ColourMap`): a non-singlet's colour orientation costs nothing to
rotate (`symmetric_move_free`) and has no colour reference to correct it
(`vacuum_reference_not_persistent`); if its identity reads its colour, it does not persist isolated.
Substrate-independent. A rational step has a finite orbit and is not covered by the angle result; it is covered by
`leaves_viable_not_persists` once one reached state is not viable;
`robust_set_is_univ` needs no step at all: a record robust to every small uncorrected move on a
connected group reads no label of it.
-/

namespace PersistenceMechanics.UncorrectedWander

/-- **The forward orbit of an irrational step comes near every angle.** -/
theorem forward_orbit_near (ξ : ℝ) (hξ : Irrational ξ) (x ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ m : ℤ, |(n : ℝ) * ξ - m - x| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  obtain ⟨k, hk0, -, hk⟩ := Real.exists_nat_abs_mul_sub_round_le ξ hNpos
  set δ : ℝ := (k : ℝ) * ξ - round ((k : ℝ) * ξ) with hδ
  have hsmall : |δ| < ε := by
    refine lt_of_le_of_lt hk ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  have hne : δ ≠ 0 := by
    intro h0
    rw [hδ] at h0
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    apply (irrational_iff_ne_rational ξ).mp hξ (round ((k : ℝ) * ξ)) k (by exact_mod_cast hk0.ne')
    push_cast
    rw [eq_div_iff hk']
    linarith
  set r : ℤ := round ((k : ℝ) * ξ)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- step backward by `-delta` per `k` ticks
    set d := -δ with hd
    have hd0 : 0 < d := by linarith
    have hdε : d < ε := by rw [abs_of_neg hneg] at hsmall; linarith
    set y := 1 - Int.fract x with hy
    have hy0 : 0 ≤ y := by linarith [Int.fract_lt_one x]
    set q : ℕ := ⌊y / d⌋₊
    have hq1 : (q : ℝ) ≤ y / d := Nat.floor_le (div_nonneg hy0 hd0.le)
    have hq2 : y / d < q + 1 := Nat.lt_floor_add_one _
    refine ⟨k * q, q * r - 1 - ⌊x⌋, ?_⟩
    have e : ((k * q : ℕ) : ℝ) * ξ - ((q * r - 1 - ⌊x⌋ : ℤ) : ℝ) - x = y - q * d := by
      rw [hy, hd, hδ]
      push_cast
      linear_combination Int.floor_add_fract x
    rw [e, abs_of_nonneg (by rw [le_div_iff₀ hd0] at hq1; linarith)]
    rw [div_lt_iff₀ hd0] at hq2
    linarith
  · -- step forward by `delta` per `k` ticks
    set y := Int.fract x with hy
    have hy0 : 0 ≤ y := Int.fract_nonneg x
    set q : ℕ := ⌊y / δ⌋₊
    have hq1 : (q : ℝ) ≤ y / δ := Nat.floor_le (div_nonneg hy0 hpos.le)
    have hq2 : y / δ < q + 1 := Nat.lt_floor_add_one _
    have hδε : δ < ε := by rw [abs_of_pos hpos] at hsmall; exact hsmall
    refine ⟨k * q, q * r - ⌊x⌋, ?_⟩
    have e : ((k * q : ℕ) : ℝ) * ξ - ((q * r - ⌊x⌋ : ℤ) : ℝ) - x = -(y - q * δ) := by
      rw [hy, hδ]
      push_cast
      linear_combination Int.floor_add_fract x
    rw [e, abs_neg, abs_of_nonneg (by rw [le_div_iff₀ hpos] at hq1; linarith)]
    rw [div_lt_iff₀ hpos] at hq2
    linarith

/-- **An uncorrected angle leaves any set of angles that misses an arc.** The set is a set of
angles: invariant under whole turns. -/
theorem wander_leaves (ξ : ℝ) (hξ : Irrational ξ) (θ₀ : ℝ) (V : Set ℝ)
    (hV : ∀ θ (m : ℤ), θ ∈ V ↔ θ + m ∈ V) (x ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ y, |y - x| < ε → y ∉ V) : ∃ n : ℕ, θ₀ + n * ξ ∉ V := by
  obtain ⟨n, m, hnm⟩ := forward_orbit_near ξ hξ (x - θ₀) ε hε
  refine ⟨n, fun hin => hgap (θ₀ + n * ξ - m) ?_ ?_⟩
  · have : θ₀ + n * ξ - m - x = n * ξ - m - (x - θ₀) := by ring
    rw [this]; exact hnm
  · have := (hV (θ₀ + n * ξ - m) m).mpr
    simp only [sub_add_cancel] at this
    exact this hin

/-- **An uncorrected angle record whose viable set misses an arc does not persist.** -/
theorem uncorrected_angle_not_persists {P : Type*} [PillarNecessity.ProtocolReading P]
    (m : PillarNecessity.Model ℝ P) (ξ : ℝ) (hξ : Irrational ξ) (θ₀ : ℝ)
    (htrace : ∀ t : ℕ, (m.trace t).position = θ₀ + t * ξ)
    (hV : ∀ θ (k : ℤ), θ ∈ m.viable ↔ θ + k ∈ m.viable) (x ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ y, |y - x| < ε → y ∉ m.viable) : ¬ PillarNecessity.Persists m := by
  intro hp
  obtain ⟨n, hn⟩ := wander_leaves ξ hξ θ₀ m.viable hV x ε hε hgap
  have h := (PillarNecessity.viable_at m hp n).2.1
  rw [htrace] at h
  exact hn h

/-- **A finite orbit that reaches a non-viable state.** The angle result needs an irrational step.
A finite-order disturbance (a rational step, or a permutation of labels) needs only one reached state
outside the viable set: a persisting record is viable at every tick. -/
theorem leaves_viable_not_persists {P : Type*} [PillarNecessity.ProtocolReading P]
    (m : PillarNecessity.Model ℝ P) (n : ℕ) (hn : (m.trace n).position ∉ m.viable) :
    ¬ PillarNecessity.Persists m :=
  fun hp => hn (PillarNecessity.viable_at m hp n).2.1

/-! ## Robust to every small move on a connected group

The angle result needs a fixed irrational step. Robustness needs less. Let the record's label live
in a connected topological group `G` (a symmetry group: every label costs the same), and let the
admitted disturbances be every move by an element of a symmetric neighbourhood `U` of `1` (small
symmetry moves, uncorrected: a moved record is again the record). A viable set robust to every such
move from every viable label (`hstep`) contains every label (`robust_set_is_univ`): the subgroup
generated by `U` is open, hence closed, hence all of `G`. So a record robust to small uncorrected
symmetry moves reads no label of the group. For colour: a connected colour group, gauge fluctuations
as the small moves, no colour reference to correct them. -/

section Robust
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **A set of labels robust to every small move is closed under the identity component.** No
connectedness of `G` is assumed. -/
theorem robust_set_component (U : Set G) (hU : U ∈ nhds (1 : G)) (hsymm : ∀ u ∈ U, u⁻¹ ∈ U)
    (V : Set G) (hstep : ∀ g ∈ V, ∀ u ∈ U, g * u ∈ V) :
    ∀ g ∈ V, ∀ h ∈ connectedComponent (1 : G), g * h ∈ V := by
  set H := Subgroup.closure U
  have hopen : IsOpen (H : Set G) :=
    Subgroup.isOpen_of_mem_nhds H (Filter.mem_of_superset hU Subgroup.subset_closure)
  have hcomp : connectedComponent (1 : G) ⊆ (H : Set G) :=
    IsClopen.connectedComponent_subset ⟨Subgroup.isClosed_of_isOpen H hopen, hopen⟩ H.one_mem
  have key : ∀ h ∈ H, ∀ g ∈ V, g * h ∈ V := by
    intro h hh
    induction hh using Subgroup.closure_induction_right with
    | one => intro g hg; simpa using hg
    | mul_right x _ y hy ih =>
      intro g hg
      rw [← mul_assoc]
      exact hstep _ (ih g hg) y hy
    | mul_inv_cancel x _ y hy ih =>
      intro g hg
      rw [← mul_assoc]
      exact hstep _ (ih g hg) y⁻¹ (hsymm y hy)
  exact fun g hg h hh => key h (hcomp hh) g hg

/-- **A set of labels robust to every small move is everything** (connected `G`). -/
theorem robust_set_is_univ [ConnectedSpace G] (U : Set G) (hU : U ∈ nhds (1 : G))
    (hsymm : ∀ u ∈ U, u⁻¹ ∈ U) (V : Set G) (hne : V.Nonempty)
    (hstep : ∀ g ∈ V, ∀ u ∈ U, g * u ∈ V) : V = Set.univ := by
  obtain ⟨g₀, hg₀⟩ := hne
  refine Set.eq_univ_of_forall fun g => ?_
  have hm : g₀⁻¹ * g ∈ connectedComponent (1 : G) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ _
  simpa using robust_set_component U hU hsymm V hstep g₀ hg₀ _ hm

/-- **Robust labels are invariant along every continuous symmetry path from `1`** (for colour: the
rotations `exp(i t B)` of each colour generator `B`). -/
theorem robust_set_path (U : Set G) (hU : U ∈ nhds (1 : G)) (hsymm : ∀ u ∈ U, u⁻¹ ∈ U)
    (V : Set G) (hstep : ∀ g ∈ V, ∀ u ∈ U, g * u ∈ V) (γ : ℝ → G) (hγ : Continuous γ)
    (h0 : γ 0 = 1) : ∀ g ∈ V, ∀ t, g * γ t ∈ V := by
  intro g hg t
  have hsub : Set.range γ ⊆ connectedComponent (1 : G) :=
    (isPreconnected_range hγ).subset_connectedComponent ⟨0, h0⟩
  exact robust_set_component U hU hsymm V hstep g hg _ (hsub ⟨t, rfl⟩)

end Robust

end PersistenceMechanics.UncorrectedWander
