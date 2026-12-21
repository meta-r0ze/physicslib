import HadronAction.HadronForm
import PersistenceMechanics.FluxShells
import HadronSubstrate.Composite

/-! # Electric comparisons at a composite boundary

The whole reads the sum of the catalogue labels. The shell equation fixes
net flux. It does not specify the demand of a local registration. -/

namespace HadronAction.ElectricReader
open HadronSubstrate HadronSubstrate.Composite HadronAction.HadronForm

/-- At fixed baryon number the signed content switch cannot vary independently
of charge. This uses the quark catalogue only, including conjugate slots. -/
theorem quark_balance (x : Composite)
    (h : ∀ o ∈ x, ∃ (g : E8Substrate.Generation) (s : Fin 2) (c : Fin 3) (a : Bool),
      o = quark g s c a) :
    x.electric + (downContent x : ℚ) = 2 * x.baryon := by
  induction x with
  | nil => simp [electric, downContent, baryon]
  | cons o xs ih =>
    have ht := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    obtain ⟨g, s, c, a, rfl⟩ := h o (by simp)
    have hs : electric [quark g s c a] + (downContent [quark g s c a] : ℚ) =
        2 * baryon [quark g s c a] := by
      change electric [quark light s c a] + (downContent [quark light s c a] : ℚ) =
        2 * baryon [quark light s c a]
      clear h
      revert a c s
      decide +kernel
    simp only [electric, downContent, baryon, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Int.cast_add] at hs ht ⊢
    linarith

/-- Even a nonlinear open-row price on these two labels gives equal shifts.
A separate additive line hold cancels within each pair. -/
theorem meson_read_tie (f : ℚ → ℤ → ℝ) :
    f pionPlus.electric (downContent pionPlus) - f pion0.electric (downContent pion0) =
    f kaonPlus.electric (downContent kaonPlus) - f kaon0.electric (downContent kaon0) := by
  rcases downContent_catalogue with ⟨_, _, h0, h1, k0, k1, _⟩
  rw [pionPlus_labels.1, pion0_labels.1, kaonPlus_labels.1, kaon0_labels.1, h0, h1, k0, k1]

/-- PM-5 boundary routing, conditional on the gauge balance of a shell.
Both the open pion and the closed proton require net compensating flux −1
on such a shell, irrespective of its population or lifetime. -/
theorem shell_reading (x : Composite) {ι κ : Type*} (inner : Finset ι) (shell : Finset κ)
    (a : ι → ℚ) (bdry : κ → ℚ)
    (hinv : x.electric + ∑ i ∈ inner, (a i - a i) + ∑ l ∈ shell, bdry l = 0) :
    ∑ l ∈ shell, bdry l = -x.electric := by
  simp only [sub_self, Finset.sum_const_zero, add_zero] at hinv
  linarith

/-- A bound on aggregate shell demand cannot identify an event price.
Every discount preserves that bound with the same flux and the same links.
This concerns demand alone, before specifying compulsory unit events. -/
theorem shell_discount {κ : Type*} (cost : κ → ℝ) (hn : ∀ l, 0 ≤ cost l)
    (links : Finset κ) (budget t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∑ l ∈ links, cost l ≤ budget) :
    (∀ l, 0 ≤ t * cost l) ∧ ∑ l ∈ links, t * cost l ≤ budget := by
  exact ⟨fun l => mul_nonneg ht.1 (hn l),
    le_trans (Finset.sum_le_sum fun l _ => mul_le_of_le_one_left (hn l) ht.2) h⟩

/-- **No single slot determines the whole's charge.** For each slot there are two contents that
agree on that slot and differ in total charge. A part's update depends only on its own state
(PersistenceMechanics `CompositeExecution.joint_tick_local`), and a single part reads no label of
the others (`single_part_reads_nothing`). So no part operation can re-establish the whole's
electric reading, and the whole owns no operation (`coarse_work_by_local_owner`): the charged
returns (`HadronConstants.CompositeTemplate.chargedReturns`) are interface operations. -/
theorem total_charge_not_partwise (i : Fin 3) :
    ∃ x y : Fin 3 → HadronSubstrate.Quark, x i = y i ∧
      (∑ j, HadronSubstrate.Quark.charge (x j)) ≠ ∑ j, HadronSubstrate.Quark.charge (y j) := by
  refine ⟨fun _ => .up, fun j => if j = i then .up else .down, by simp, ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

end HadronAction.ElectricReader
