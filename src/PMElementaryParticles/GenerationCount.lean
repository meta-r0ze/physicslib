import PMElementaryParticles.SliceBoundary

/-!
# Generation-count test: geometric budget bounds, not an admission theorem

Three disjoint inscribed spacetime blocks certify at least 178456 events
in each three-spatial-dimensional 43-tick cone. Twice that exceeds the
existing scalar-link budget bound. A two-spatial-dimensional cone, with
multiplier one, fits below that budget for either shape.

The requested exact generation count does not follow. SliceBoundary distinguishes the named Euler-net price from
positive reference-union pricing. Even with NerveReading, the additional
ZeroNetNotPriced coordinate contract would not turn
empty admitted coordinates into empty recurring execution: the existing
Economy contract prices empty EVENT sets. Saturation fixes a budget mass,
not its generation label (SubsystemAudit). No tau/bottom derivation status
or top generation is upgraded by these independent geometric bounds.
-/
set_option autoImplicit false
noncomputable section
namespace PMElementaryParticles.GenerationCount
open Finset PMSubstrate PMSubstrate.E8Values PMSubstrate.PersistencePremises CausalCones

/-- An inscribed integer cube, using the existing recursive coordinates. -/
def cube (r : ℕ) : Finset (Coordinates 3) :=
 Icc (-(r:ℤ)) r ×ˢ (Icc (-(r:ℤ)) r ×ˢ (Icc (-(r:ℤ)) r ×ˢ {()}))

def block (a b r : ℕ) : Finset (ℕ × Coordinates 3) := Icc a b ×ˢ cube r

private theorem cube_radius (s : Shape) {r : ℕ} {x : Coordinates 3} (hx : x∈cube r) :
 radius s x≤3*r := by
 rcases x with ⟨x,y,z,u⟩
 have hm := hx
 simp only [cube,mem_product,mem_Icc,mem_singleton] at hm
 have hx' : x.natAbs≤r := by omega
 have hy' : y.natAbs≤r := by omega
 have hz' : z.natAbs≤r := by omega
 cases s <;> simp only [radius] <;> omega

private theorem block_subset (s : Shape) {a b r : ℕ} (ha : 3*r≤a) (hb : b<Delta) :
 block a b r⊆cone s 3 Delta := by
 rintro ⟨t,x⟩ h
 rcases mem_product.mp h with ⟨ht,hx⟩
 rcases mem_Icc.mp ht with ⟨hat,htb⟩
 exact (mem_cone s 3 Delta t x).2 ⟨lt_of_le_of_lt htb hb,
   le_trans (cube_radius s hx) (le_trans ha hat)⟩

private theorem blocks_disjoint {a b r c d q : ℕ} (hbc : b<c) :
 Disjoint (block a b r) (block c d q) := by
 apply disjoint_left.mpr
 intro x hx hy
 have h1 := (mem_Icc.mp (mem_product.mp hx).1).2
 have h2 := (mem_Icc.mp (mem_product.mp hy).1).1
 omega

/-- Lower bound from t=21..23,r=7; t=24..35,r=8; t=36..42,r=12.
Each cube lies in BOTH norm balls because its L1 radius is at most 3r. -/
theorem cone_three_lower (s : Shape) : 178456≤(cone s 3 Delta).card := by
 let p := block 21 23 7 ∪ block 24 35 8 ∪ block 36 42 12
 have hs : p⊆cone s 3 Delta := by
   exact union_subset (union_subset
     (block_subset s (by norm_num) (by norm_num [E8Values.Delta_eq]))
     (block_subset s (by norm_num) (by norm_num [E8Values.Delta_eq])))
     (block_subset s (by norm_num) (by norm_num [E8Values.Delta_eq]))
 have hd1 : Disjoint (block 21 23 7) (block 24 35 8) := blocks_disjoint (by norm_num)
 have hd2 : Disjoint (block 21 23 7 ∪ block 24 35 8) (block 36 42 12) :=
   disjoint_union_left.mpr ⟨blocks_disjoint (by norm_num),blocks_disjoint (by norm_num)⟩
 have hp : p.card=178456 := by
   rw [card_union_of_disjoint hd2,card_union_of_disjoint hd1]
   norm_num [block,cube,card_product,Int.card_Icc]
 rw [←hp]
 exact card_le_card hs

theorem tier_four_over_budget (s : Shape) :
 Corrections.linkBudget<(E8Values.chi:ℝ)*((cone s 3 Delta).card:ℝ) := by
 have hl : (178456:ℝ)≤((cone s 3 Delta).card:ℝ) := by exact_mod_cast cone_three_lower s
 have hb := Corrections.link_budget_bounds.2
 norm_num [E8Values.chi_eq] at ⊢
 linarith

/-- Under b0=1 the two-dimensional cone fits: budget alone does not exclude it. -/
theorem component_one_funded (s : Shape) :
 ((cone s 2 Delta).card:ℝ)<Corrections.linkBudget := by
 have h := delta_counts s
 have hb := Corrections.link_budget_bounds.1
 cases s
 · rw [h.2.2.1]; norm_num at ⊢; linarith
 · rw [h.2.2.2]; norm_num at ⊢; linarith

/-- [Named coordinate-admission premise] This says nothing about recurring
executed events, workloads, or a physical generation-to-family map. -/
def ZeroNetNotPriced (net : ℕ → ℤ) (fresh : ℕ → Finset ℕ) : Prop :=
 ∀ n,net n=0 → fresh n=∅

/-- Even with zero-net coordinates and event-Economy, positive recurring
execution remains possible. This is the missing bridge in step 5. -/
theorem zero_net_does_not_exclude_paid_execution :
 ZeroNetNotPriced (fun _ => 0) (fun _ => ∅) ∧
 RegulationForcing.EconomyUnpricedEmpty (fun n : ℕ => {n}) (fun _ => 1) ∧
 (1:ℝ)>0 := by
 refine ⟨?_,?_,by norm_num⟩
 · intro n _; rfl
 · intro n h; simp at h

/-- If a uniform per-level floor already exceeds the budget, even one
such paid level violates the existing depth inequality. -/
theorem overbudget_depth_zero {budget floor : ℝ} (hb : 0≤budget) (hf : budget<floor)
 {depth : ℕ} (h : (depth:ℝ)*floor≤budget) : depth=0 := by
 by_contra hn
 have hd : (1:ℝ)≤depth := by exact_mod_cast (show 1≤depth by omega)
 have hp : 0<floor := lt_of_le_of_lt hb hf
 nlinarith

theorem channel_number_only : (E8Values.sigma:ℕ)-E8Values.chi=3 := by
 norm_num [E8Values.sigma_eq,E8Values.chi_eq]

end PMElementaryParticles.GenerationCount
