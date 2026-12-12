import Mathlib.Tactic

/-!
# State identity: which returns preserve a record

A transition preserves a record when it returns the configuration to the reference up to what the
record cannot see (PM-1 Toll). What a record can see is what it holds: the readings that some
persisting component re-establishes every refresh. So the valid returns are the candidate
configurations that agree with the reference on every held reading (`validReturns`).

* `involution_orbit_card`: under one invisible involution with no fixed point at the reference,
  exactly two configurations are indistinguishable from it.
* `whole_reading_singleton`: a record that reads its whole configuration has one valid return.
* `no_reading_all`: a record that reads nothing about the candidates accepts all of them.
* `finer_fewer`, `adding_component`: a finer reading (another persisting component) never adds
  a valid return.

Generic: the configuration space, the candidates and the readings are inputs.
-/
namespace PersistenceMechanics.StateIdentity
open Finset

variable {C H : Type*} [DecidableEq H]

/-- Valid returns: candidates that agree with the reference `r` on the held reading. -/
def validReturns (held : C → H) (cands : Finset C) (r : C) : Finset C :=
  cands.filter fun c => held c = held r

/-- **One invisible involution gives two.** The configurations indistinguishable from `r` under
an involutive symmetry `ι` with no fixed point at `r` are exactly two. -/
theorem involution_orbit_card [DecidableEq C] (ι : C → C) (r : C) (hr : ι r ≠ r) :
    ({r, ι r} : Finset C).card = 2 := by
  rw [card_pair hr.symm]

theorem ref_mem (held : C → H) (cands : Finset C) (r : C) (hr : r ∈ cands) :
    r ∈ validReturns held cands r :=
  mem_filter.2 ⟨hr, rfl⟩

/-- **Reading the whole configuration leaves one valid return.** -/
theorem whole_reading_singleton [DecidableEq C] (cands : Finset C) (r : C) (hr : r ∈ cands) :
    validReturns id cands r = {r} := by
  ext c
  simp only [validReturns, mem_filter, id, mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩

/-- **Reading nothing accepts every candidate.** -/
theorem no_reading_all (cands : Finset C) (r : C) :
    validReturns (fun _ => ()) cands r = cands := by
  ext c
  simp [validReturns]

/-- **A reading that does not tell the candidates apart accepts all of them.** -/
theorem constant_reading_all {C H : Type*} [DecidableEq C] [DecidableEq H] (held : C → H)
    (cands : Finset C) (r : C) (hr : r ∈ cands) (hconst : ∀ c ∈ cands, held c = held r) :
    validReturns held cands r = cands := by
  have _ : r ∈ cands := hr
  ext c
  simp only [validReturns, mem_filter]
  exact ⟨fun h => h.1, fun hc => ⟨hc, hconst c hc⟩⟩

/-- **A finer reading never adds a valid return.** If `h₁` is a function of `h₂`, every return
valid for `h₂` is valid for `h₁`. -/
theorem finer_fewer {H₂ : Type*} [DecidableEq H₂] (h₁ : C → H) (h₂ : C → H₂) (f : H₂ → H)
    (hf : ∀ c, h₁ c = f (h₂ c)) (cands : Finset C) (r : C) :
    validReturns h₂ cands r ⊆ validReturns h₁ cands r := by
  intro c hc
  simp only [validReturns, mem_filter] at hc ⊢
  exact ⟨hc.1, by rw [hf, hf, hc.2]⟩

/-- **Another persisting component never adds a valid return.** -/
theorem adding_component {K : Type*} [DecidableEq K] (h : C → H) (k : C → K) (cands : Finset C)
    (r : C) : validReturns (fun c => (h c, k c)) cands r ⊆ validReturns h cands r :=
  finer_fewer h (fun c => (h c, k c)) Prod.fst (fun _ => rfl) cands r

end PersistenceMechanics.StateIdentity
