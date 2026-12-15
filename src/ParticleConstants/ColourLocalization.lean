import ParticleConstants.Localization
import ParticleAction.ColourConfinement
/-!
# Colour's regulation fills its held cone

The Tier Ladder's subsystems share one chart. A's held cones are spacetime cones of one cycle
(`Localization.held`: point, worldline, area, volume; `PersistenceCounts.CausalCones`), and B's
colour record is the same cone carried by each of the `D` colour axes: at tier 1 the colour
provision is `D·Δ` (`Localization.colour_row`), which is the frame grid `R_M = D·Δ` of
`ColourRecord`. This module places A's cones in the D4 lattice and derives the colour case of
`LocalizationByBoundary` with no owned boundary.

* `embed`: an event `(t, x, y)` of the held cone is the lattice site `(t, x, y, 0)`.
* `Admissible`: a colour field's support meets every sup-norm level (Gauss on the D4 shells,
  ParticleAction `ColourConfinement.coloured_gauss`).
* `every_site_admissible`: every site lies in some admissible field (the site together with a
  field line along the last axis).
* `colour_spread`: the record regulates wherever an admissible field can sit, because the field's
  position is not a reading it holds (ParticleSubstrate `ColourMap`: a lone colour has no invariant readout;
  `PersistenceMechanics.StateIdentity`: unheld readings leave every configuration valid). So the
  regulation region covers every event of the held cone.
* `colour_localization`: with the region a held cone no later than its tier, colour is regulated on
  the whole held cone: `LocalizationByBoundary` with no boundary.
-/

noncomputable section
namespace ParticleConstants.ColourLocalization
open ParticleConstants.Localization E8Substrate.PersistenceCounts.CausalCones
open ParticleAction.ColourConfinement

/-- A held-cone event as a D4 lattice site: time on the first axis, the cone's two coordinates on
the next two. -/
def embed (e : Event) : Site := ![(e.1 : ℤ), e.2.1, e.2.2.1, 0]

/-- A colour field's support is admissible when it meets every sup-norm level (Gauss). -/
def Admissible (S : Set Site) : Prop := ∀ n : ℕ, ∃ s ∈ S, supNorm s = n

/-- The field line along the last axis. -/
def axisLine : Set Site := Set.range fun k : ℕ => fun i : Fin 4 => if i = 3 then (k : ℤ) else 0

theorem supNorm_axis (k : ℕ) : supNorm (fun i : Fin 4 => if i = 3 then (k : ℤ) else 0) = k := by
  unfold supNorm
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    by_cases h : i = 3 <;> simp [h]
  · have h := Finset.le_sup (f := fun i : Fin 4 => (if i = 3 then (k : ℤ) else 0).natAbs)
      (Finset.mem_univ (3 : Fin 4))
    refine le_trans ?_ h
    simp

theorem axisLine_admissible : Admissible axisLine := fun n => ⟨_, ⟨n, rfl⟩, supNorm_axis n⟩

/-- **Every site lies in some admissible field.** -/
theorem every_site_admissible (p : Site) : ∃ S : Set Site, Admissible S ∧ p ∈ S :=
  ⟨insert p axisLine, fun n => by
    obtain ⟨s, hs, h⟩ := axisLine_admissible n
    exact ⟨s, Set.mem_insert_of_mem p hs, h⟩, Set.mem_insert p _⟩

/-- **Colour's regulation covers its held cone.** If the record regulates every event where an
admissible field can sit (`hcover`), its region contains the whole held cone. -/
theorem colour_spread {C : Type*} (shape : Shape) (reg : C → Tier → Finset Event)
    (hcover : ∀ c n (S : Set Site), Admissible S → ∀ e ∈ held shape n, embed e ∈ S → e ∈ reg c n)
    (c : C) (n : Tier) : held shape n ⊆ reg c n := by
  intro e he
  obtain ⟨S, hS, hp⟩ := every_site_admissible (embed e)
  exact hcover c n S hS e he hp

/-- **Colour is regulated on the whole held cone** (`LocalizationByBoundary` with no boundary). -/
theorem colour_localization {C : Type*} (shape : Shape) (reg : C → Tier → Finset Event)
    (hrule : ∀ c n, ∃ k, k ≤ n ∧ reg c n = held shape k)
    (hcover : ∀ c n (S : Set Site), Admissible S → ∀ e ∈ held shape n, embed e ∈ S → e ∈ reg c n) :
    LocalizationByBoundary shape none (fun _ : C => 0) reg :=
  delocalized_of_unconfined shape (fun _ => 0) reg
    (fun _ n h => absurd (by simp : (0 : Tier) ≤ n) h)
    (fun c n _ => hrule c n)
    (fun c n _ => colour_spread shape reg hcover c n)

end ParticleConstants.ColourLocalization
