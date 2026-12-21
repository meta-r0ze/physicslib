import HadronAction.NucleonAllocation
import ParticleSubstrate.SubstrateSchedule

/-! # A gross nucleon refresh on the calibrated clock

A work unit is divisible. A local update is indivisible at the resolution of
this inventory. The cone is the held region, not a list of mode applications.
-/
noncomputable section
namespace HadronAction.NucleonInventory
open HadronSubstrate NucleonInterface E8Action.Execution.MovingRecord
open PersistenceMechanics.OperationalBilling ParticleSubstrate.WallRestPhase

/-- Data of one feasible stationary realization. The bound on each mode and
the cone partition are explicit. Marker work is shared as in binding_headroom.
No particular split or physical identity of the interface modes is assumed. -/
structure Gross (n : Nucleon) where
  q : Quark → LightParams
  f : Fin 11 → ℝ
  partBound : ∀ i, (slotParts n q (1/43) (by norm_num) i).model.demand ≤ Real.pi
  fit : ∀ j, 0 ≤ f j ∧ f j ≤ Real.pi
  partition : (∑ i, (slotParts n q (1/43) (by norm_num) i).model.demand) + ∑ j, f j = 43

namespace Gross
variable {n : Nucleon}

/-- Every admissible part total has a witness. Equal division here serves
only as an existence proof and never selects a row coefficient. -/
theorem exists_for (q : Quark → LightParams)
    (hb : ∀ i, (slotParts n q (1/43) (by norm_num) i).model.demand ≤ Real.pi)
    (hl : 43 - 11*Real.pi ≤ ∑ i, (slotParts n q (1/43) (by norm_num) i).model.demand) :
    ∃ g : Gross n, g.q = q := by
  let S := ∑ i, (slotParts n q (1/43) (by norm_num) i).model.demand
  have hu : S ≤ 3*Real.pi := by
    simpa [S] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  have hp : 0 < 43 - S := by linarith [Real.pi_lt_d2]
  have h : ⌈(43 - S) / Real.pi⌉₊ ≤ 11 := by
    rw [Nat.ceil_le, div_le_iff₀ Real.pi_pos]
    change 43 - 11*Real.pi ≤ S at hl
    norm_num
    linarith
  obtain ⟨f,hf,hs⟩ := (line_fit _ hp 11).mpr h
  exact ⟨⟨q,f,hb,hf,by rw [hs]; unfold S; ring⟩,rfl⟩

/-- Consistency witness for both catalogues, with the same quark parameters.
A scaled 3-4-5 triangle puts three units on each part per tick, inside
the allowed interval. This example assigns no quark mass in the ledger. -/
theorem joint_witness :
    ∃ q : Quark → LightParams, ∀ n : Nucleon, ∃ g : Gross n, g.q = q := by
  let q : Quark → LightParams := fun _ => ⟨129*3/5,129*4/5,by norm_num,by norm_num⟩
  have he : lightEnergy (129*3/5) (129*4/5) = 129 := by
    unfold lightEnergy
    rw [show (129*3/5 : ℝ)^2 + (129*4/5)^2 = 129^2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨q, ?_⟩
  intro n
  have h (i : Fin 3) : (slotParts n q (1/43) (by norm_num) i).model.demand = 3 := by
    change lightEnergy (129*3/5) (129*4/5) * (1/43) = 3
    rw [he]
    norm_num
  apply exists_for q
  · intro i
    rw [h]
    linarith [Real.pi_gt_d2]
  · simp_rw [h]
    norm_num
    linarith [Real.pi_gt_d2]

variable (g : Gross n)

/-- Reuse the canonical part, marker and interface accounts with their
original tick tags. The binding traversal has zero incremental price. -/
def book : Cycle (Core ⊕ Fin 43 × Fin 11) Owner 43 :=
  (core n g.q (1/43) (by norm_num) (fun _ => 0) (fun _ => le_rfl)).append
    (interfaceLines g.f (fun j => (g.fit j).1))

/-- Each occurrence updates only its owner's local state. The interface
has eleven independently addressable scalar modes. -/
def Payload : Owner → Type
  | .inl _ => ℕ × (Fin 2 → ℂ)
  | .inr false => Ports
  | .inr true => Fin 11 → Fin 1 → ℂ

def update : (op : Core ⊕ Fin 43 × Fin 11) →
    Payload (g.book.owner op) → Payload (g.book.owner op)
  | .inl (.inl (_,i)) => (slotParts n g.q (1/43) (by norm_num) i).tick
  | .inl (.inr _) => step (HadronForm.coverBinding n.toComposite).marker
  | .inr (_,j) => fun z => Function.update z j
      (Complex.exp ((-(g.f j) : ℂ) * Complex.I) • z j)

/-- One part tick is the actual transition between the two inventory snapshots. -/
theorem part_step (t : Fin 43) (i : Fin 3) :
    g.update (.inl (.inl (t,i))) (atTick n g.q (1/43) (by norm_num) t.val i) =
      atTick n g.q (1/43) (by norm_num) (t.val+1) i := by
  unfold atTick
  rw [Function.iterate_succ_apply']
  rfl

/-- The interface owner changes just the addressed mode. -/
theorem line_step (t : Fin 43) (j : Fin 11) (z : Fin 11 → Fin 1 → ℂ) :
    let next : Fin 11 → Fin 1 → ℂ := g.update (.inr (t,j)) z
    next j = Complex.exp ((-(g.f j) : ℂ) * Complex.I) • z j ∧
      ∀ k, k ≠ j → next k = z k := by
  change (Function.update z j _ j = _) ∧ ∀ k, k ≠ j → Function.update z j _ k = _
  exact ⟨Function.update_self .., fun _ h => Function.update_of_ne h ..⟩

theorem per_tick (t : Fin 43) : g.book.workAt t = 43 := by
  unfold book
  rw [owned_work, add_zero]
  exact g.partition

/-- 645 local updates, 1849 event units. No whole account is created. -/
theorem refresh :
    Fintype.card (Core ⊕ Fin 43 × Fin 11) = 645 ∧
    (∑ a, g.book.accountWork a) = (CausalCone.causalCone : ℝ) := by
  constructor
  · simp [Fintype.card_sum, Fintype.card_prod]
  rw [Cycle.accounts_total, ← Cycle.workAt_total, CausalCone.causalCone_eq]
  norm_num [per_tick]

/-- No intact interface visit is a unit reference or electric event.
The binding itself pays zero. An owner-preserving cover removal therefore
requires a finer record of the work displaced in the gross baseline. -/
theorem owner_obstruction (t : Fin 43) (j : Fin 11) :
    2 < g.book.price (.inr (t,j)) ∧ g.book.price (.inl (.inr t)) = 0 := by
  have hu : (∑ i, (slotParts n g.q (1/43) (by norm_num) i).model.demand) ≤ 3*Real.pi := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => g.partBound i)
  have h := occupied_line_floor g.f (fun i => (g.fit i).2) _ hu g.partition j
  exact ⟨lt_of_lt_of_le h.1 h.2, rfl⟩

open ParticleSubstrate.RestWorkload

theorem marker_step (t : Fin 43) :
    let m := (HadronForm.coverBinding n.toComposite).marker
    g.update (.inl (.inr t)) (arcState 43 m t.val).1 =
      (arcState 43 m (t.val+1)).1 := by
  have hc : HadronForm.Closes n.toComposite := by
    cases n
    · exact HadronForm.proton_closes
    · exact HadronForm.neutron_closes
  exact ((cover_word n hc).1 t).1

/-- Even aggregating many unit events at a single visit cannot realize
these prices. If all interface visits were integral, each would cost at
most three and the three remaining lines could not supply ten. -/
theorem fractional_visit :
    ∃ j, ∀ k : ℕ, g.f j ≠ (k : ℝ) := by
  by_contra! h
  have b (j : Fin 11) : g.f j ≤ 3 := by
    obtain ⟨k,hk⟩ := h j
    have lt : (k : ℝ) < 4 := by linarith [(g.fit j).2, Real.pi_lt_d2]
    have lt' : k < 4 := by exact_mod_cast lt
    rw [hk]
    exact_mod_cast (show k ≤ 3 by omega)
  have hf : (∑ j, g.f j) ≤ 33 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => b j)
    norm_num at h
    exact h
  have hu : (∑ i, (slotParts n g.q (1/43) (by norm_num) i).model.demand) ≤ 3*Real.pi := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => g.partBound i)
  linarith [g.partition, Real.pi_lt_d2]

open E8Substrate.PersistenceCounts ParticleSubstrate.SubstrateSchedule

/-- Pointwise billing at native cone times disagrees with the stationary
word except at the middle tick. Even a whole substrate refresh has only
32 active services, fewer than the final slice alone. -/
theorem slice_test (R : Refresh) (t : Fin 43) :
    (((Finset.Icc (-(t.val : ℤ)) (t.val : ℤ)).card : ℝ) = g.book.workAt t ↔
      t.val = 21) ∧ R.active.card < (Finset.Icc (-42 : ℤ) 42).card := by
  rw [g.per_tick, slice_card, (refresh_counts R).1]
  constructor
  · norm_cast
    omega
  · decide +kernel

/-- If work may be prepaid, the exact outstanding balance after t
ticks is 43t−t². This does not implement a buffer or permit a late
slice of 85 indivisible updates on fourteen phase lines. -/
theorem prepaid (t : ℕ) (ht : t ≤ 43) :
    (∑ s ∈ Finset.range t, (Finset.Icc (-(s : ℤ)) s).card) ≤ 43*t ∧
    (∑ _s ∈ Finset.range t, (43 : ℕ)) -
      (∑ s ∈ Finset.range t, (Finset.Icc (-(s : ℤ)) s).card) = t*(43-t) ∧
    t*(43-t) ≤ 462 ∧ (t*(43-t) = 462 ↔ t = 21 ∨ t = 22) := by
  rw [causal_cone_card, Finset.sum_const, Finset.card_range, smul_eq_mul]
  interval_cases t <;> decide

end Gross
end HadronAction.NucleonInventory
