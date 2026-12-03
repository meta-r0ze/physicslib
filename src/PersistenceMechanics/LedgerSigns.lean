import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Tactic

/-!
# Net ledger signs are relative to a named baseline

PM-2 paper/3_entropic_lagrangian.tex, Candidate Additive Structure, separates
primitive coordination costs from savings relative to an uncoordinated
baseline. Primitive expenditures are nonnegative. Entry stores provision and
saving magnitudes separately; its net contribution can have either sign.
A physical total also needs savings <= baseline+provisions. There is no
universal positive/negative sign attached to a pillar name alone.

Finite inclusion-exclusion accounts for shared structure once, for any
valuation additive on disjoint finite parts. Alternating graded cell counts
are an Euler-characteristic READING when the cells describe a suitable finite
cell complex. Alternating weights are bookkeeping, not negative primitive
expenditures. Neither this identity nor a sign chooses a particle's baseline,
shared cell complex, coordination event or pillar assignment.
-/
namespace PersistenceMechanics.LedgerSigns

inductive Role | provision | sharedSaving | coordinationSaving | leak
 deriving DecidableEq, Repr

def Role.signed (r : Role) (amount : ℝ) : ℝ := match r with
 | .provision | .leak => amount
 | .sharedSaving | .coordinationSaving => -amount

structure Entry where
 provision : ℝ
 saving : ℝ
 provision_nonneg : 0≤provision
 saving_nonneg : 0≤saving

def Entry.net (e : Entry) : ℝ := e.provision-e.saving

structure Ledger (ι : Type*) [Fintype ι] where
 baselineName : String
 baseline : ℝ
 baseline_nonneg : 0≤baseline
 entry : ι → Entry

def Ledger.value {ι : Type*} [Fintype ι] (l : Ledger ι) : ℝ :=
 l.baseline + ∑ i, (l.entry i).provision - ∑ i, (l.entry i).saving

theorem any_entry_sign (x : ℝ) : ∃ e : Entry, e.net=x := by
 by_cases hx : 0≤x
 · exact ⟨⟨x,0,hx,le_rfl⟩, by simp [Entry.net]⟩
 · exact ⟨⟨0,-x,le_rfl,by linarith⟩, by simp [Entry.net]⟩

theorem primitive_total_nonneg {ι : Type*} [Fintype ι] (l : Ledger ι)
    (h : (∑ i, (l.entry i).saving) ≤ l.baseline + ∑ i, (l.entry i).provision) :
    0≤l.value := sub_nonneg.mpr h

theorem provision_adds (x : ℝ) (hx : 0≤x) : 0≤Role.signed .provision x := hx

theorem sharing_subtracts (x : ℝ) (hx : 0≤x) : Role.signed .sharedSaving x≤0 := by
 change -x≤0
 linarith

theorem coordination_subtracts (x : ℝ) (hx : 0≤x) : Role.signed .coordinationSaving x≤0 := by
 change -x≤0
 linarith

section FiniteParts
variable {α G : Type*} [DecidableEq α] [AddCommGroup G]

/-- Every finitely additive valuation on finite parts is the sum of its
singleton values; positivity is a separate property of primitive costs. -/
theorem additive_repr (c : Finset α → G) (h0 : c ∅=0)
    (ha : ∀ A B, Disjoint A B → c (A∪B)=c A+c B) (s : Finset α) :
    c s=∑ a∈s, c {a} := by
 induction s using Finset.induction_on with
 | empty => simpa using h0
 | @insert a s hn ih =>
   have hd : Disjoint ({a} : Finset α) s := Finset.disjoint_singleton_left.mpr hn
   have hc := ha {a} s hd
   rw [Finset.singleton_union] at hc
   rw [hc,ih,Finset.sum_insert hn]

/-- Shared parts are counted once; negative overlap is relative to adding
both piece costs, not a negative primitive shared-structure expenditure. -/
theorem union_cost (c : Finset α → G) (h0 : c ∅=0)
    (ha : ∀ A B, Disjoint A B → c (A∪B)=c A+c B) (A B : Finset α) :
    c (A∪B)=c A+c B-c (A∩B) := by
 have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun a => c {a})
 simp only [←additive_repr c h0 ha] at h
 exact eq_sub_of_add_eq h

/-- Full finite inclusion-exclusion, not just a two-piece formula. -/
theorem finite_inclusion_exclusion {ι : Type*} [DecidableEq ι]
    (c : Finset α → G) (h0 : c ∅=0)
    (ha : ∀ A B, Disjoint A B → c (A∪B)=c A+c B)
    (s : Finset ι) (parts : ι → Finset α) :
    c (s.biUnion parts)=∑ t : s.powerset.filter (·.Nonempty),
      (-1:ℤ)^(t.val.card+1) • c (t.val.inf' (Finset.mem_filter.mp t.property).2 parts) := by
 have h := Finset.inclusion_exclusion_sum_biUnion s parts (fun a => c {a})
 simpa only [←additive_repr c h0 ha] using h
end FiniteParts

/-- Alternating finite graded cell counts. Identification with a topological
Euler characteristic requires the supplied cells to be a cell complex. -/
def eulerCells {α : Type*} (degree : α → ℕ) (cells : Finset α) : ℤ :=
 ∑ a∈cells, (-1:ℤ)^(degree a)

theorem euler_union {α : Type*} [DecidableEq α] (degree : α → ℕ) (A B : Finset α) :
    eulerCells degree (A∪B)=eulerCells degree A+eulerCells degree B-eulerCells degree (A∩B) := by
 have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun a => (-1:ℤ)^(degree a))
 exact eq_sub_of_add_eq h

/-- The two-dimensional cell-count reading is vertices - edges + faces;
all three primitive cardinalities are nonnegative. -/
theorem euler_two_dimensional (vertices edges faces : ℕ) :
    (vertices:ℤ)-(edges:ℤ)+(faces:ℤ)=
      (∑ i : Fin 3, (-1:ℤ)^i.val * (![vertices,edges,faces] i : ℕ)) := by
 simp [Fin.sum_univ_three]
 ring

end PersistenceMechanics.LedgerSigns
