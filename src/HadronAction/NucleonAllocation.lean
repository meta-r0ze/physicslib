import HadronAction.NucleonOperations

/-! # What the eleven occupied nucleon lines can identify -/
noncomputable section
namespace HadronAction.NucleonInventory

/-- Even if the other ten lines and all three parts are full, the
remaining line needs more than two events per tick. Thus the singlet's
one held return per refresh cannot be the sole reason for reserving
any of the eleven lines. Its incremental cost is a separate question. -/
theorem occupied_line_floor (f : Fin 11 → ℝ) (hf : ∀ i, f i ≤ Real.pi)
    (S : ℝ) (hs : S ≤ 3 * Real.pi) (h : S + ∑ i, f i = 43) (i : Fin 11) :
    2 < 43 - 13 * Real.pi ∧ 43 - 13 * Real.pi ≤ f i := by
  have b := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hf j)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  norm_num at b
  exact ⟨by linarith [Real.pi_lt_d2], by linarith⟩

/-- A single already occupied line can accommodate a one-event subcharge
on any visit, or none, at the same total. Allocation does not exhibit
a shared electric update. -/
theorem electric_split (f : Fin 11 → ℝ) (hf : ∀ i, f i ≤ Real.pi)
    (S : ℝ) (hs : S ≤ 3 * Real.pi) (h : S + ∑ i, f i = 43)
    (i : Fin 11) (t : Fin 43) (e : ℝ) (he : e ∈ Set.Icc (0 : ℝ) 1) :
    ∀ s : Fin 43, ∃ rest : ℝ, 0 < rest ∧ rest + (if s = t then e else 0) = f i := by
  obtain ⟨ha,hb⟩ := occupied_line_floor f hf S hs h i
  intro s
  exact ⟨f i - (if s = t then e else 0), by split <;> linarith [he.2], sub_add_cancel _ _⟩

/-- A boundary stream costs π per refresh (u_to_d_stream_cost), whereas
shared_part_floor is per tick. The full interval from zero through two
streams fits BOTH eleven-line budgets. This witnesses feasibility only. -/
theorem stream_split_fits (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    ∃ u d : ℝ, u ∈ Set.Ioc (0 : ℝ) Real.pi ∧ d ∈ Set.Ioc (0 : ℝ) Real.pi ∧
      43 * (d-u) = x ∧
      ∀ S ∈ ({2*u+d, u+2*d} : Set ℝ),
        ∃ f : Fin 11 → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ Real.pi) ∧ ∑ i, f i = 43-S := by
  obtain ⟨ha,hb⟩ := hx
  refine ⟨Real.pi-x/43, Real.pi, ⟨by linarith [Real.pi_pos], by linarith⟩,
    ⟨Real.pi_pos, le_rfl⟩, by ring, ?_⟩
  intro S hS
  rcases Set.mem_insert_iff.mp hS with rfl | hS
  · apply (line_fit _ (by linarith [Real.pi_lt_d2]) 11).mpr
    rw [Nat.ceil_le, div_le_iff₀ Real.pi_pos]
    norm_num
    linarith [Real.pi_gt_d2]
  · rw [Set.mem_singleton_iff] at hS
    apply (line_fit _ (by linarith [Real.pi_lt_d2]) 11).mpr
    rw [Nat.ceil_le, div_le_iff₀ Real.pi_pos]
    norm_num
    linarith [Real.pi_gt_d2]

/-- If the part price rises by x per refresh, the uncorrected cone
removes exactly x from the interface. Neither location alone generates
a net neutron content term. -/
theorem cone_reallocation {u d p n : ℝ}
    (hp : 2*u+d+p = 43) (hn : u+2*d+n = 43) :
    43 * (n-p) = -(43 * (d-u)) := by linarith

end HadronAction.NucleonInventory
