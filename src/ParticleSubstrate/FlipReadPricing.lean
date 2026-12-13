import E8Action.LightSpectrum
import E8Action.Machine.RefreshSchedule
import E8Constants.VevEntry
import E8Constants.ColourWallCrossing

/-!
# Conditional flip schedules priced by internal-register reads

A read is an explicit required operation, not a consequence of a diagonal
matrix. The pricing contract below holds the non-read cost fixed for schedules
that realize the same spectra. It charges one positive toll per executed read.
For a supplied shared flip, a species is compatible exactly when its target
spectrum has an admitted carrier realization with that flip. Feasibility of
independent replacements and the physical read implementation remain inputs.

Under this contract Economy omits every optional read and performs every
required event read once. It therefore uses a species-blind schedule when all
types are compatible, and conditions exactly the incompatible events otherwise.
This does not select the spectra, their carriers, a shared flip or the event
count. Positive read price alone cannot order total costs with different
non-read bills (`other_cost_counterexample`). Colour equivariance independently
requires weights constant on colour orbits; it does not require lepton/colour
or up/down equality. The conjugate up-type link is an open candidate for a
separate flip, not a derived need.
-/
noncomputable section
namespace ParticleSubstrate.FlipReadPricing
open E8Action

variable {R : Type*} [DecidableEq R]

/-- Existing expected-event pricing: a read occurs with positive probability.
No numerical rate is assigned. -/
theorem positive_read_price (toll p : ℝ) (htoll : toll=1) (hp : 0<p) :
 0<toll*p := PersistenceSelection.event_price_pos toll p htoll hp

/-- This is the same positive-per-read rule used for vacuum insertions.
It counts executions, not just distinct predicates or matrix support. -/
def bill (baseline η : ℝ) (L : List R) :=
 baseline+RefreshSchedule.cost (fun _ : R=>η) L

/-- The spectra and non-read bill are held fixed. Required reads are supplied
by the compatibility/implementation contract. Duplicate or optional reads
cannot be selected by Economy at positive price. -/
theorem cheapest_iff_exact_reads (baseline η : ℝ) (hη : 0<η)
 (required : Finset R) (L : List R) (hL : RefreshSchedule.admissible required L) :
 (∀ L',RefreshSchedule.admissible required L'→bill baseline η L≤bill baseline η L') ↔
 L.Nodup ∧ L.toFinset=required := by
 constructor
 · intro h
   by_contra hx
   have hs := RefreshSchedule.strict_if_extra (fun _ : R=>η) (fun _=>hη) required L hL hx
   have hm := h required.toList (RefreshSchedule.minimal_attained (fun _ : R=>η) required).1
   have he := (RefreshSchedule.minimal_attained (fun _ : R=>η) required).2
   unfold bill at hm
   rw [he] at hm
   linarith
 · rintro ⟨hnd,he⟩ L' hL'
   have hl : RefreshSchedule.cost (fun _ : R=>η) L=∑r∈required,η := by
    unfold RefreshSchedule.cost
    rw [← List.sum_toFinset _ hnd,he]
   have hb := RefreshSchedule.admissible_cost_ge (fun _ : R=>η) (fun _=>hη.le) required L' hL'
   unfold bill
   rw [hl]
   linarith

/-- A nonempty conditioned-read schedule is strictly more expensive than
an accessible shared implementation with the same non-read bill. -/
theorem shared_strictly_cheaper (baseline η : ℝ) (hη : 0<η) (L : List R) (hL : L≠[]) :
 bill baseline η ([] : List R)<bill baseline η L := by
 have hs := RefreshSchedule.strict_if_extra (fun _ : R=>η) (fun _=>hη) ∅ L
   (by simp [RefreshSchedule.admissible]) (by
     intro h
     have : L=[] := by simpa using h.2
     exact hL this)
 simpa [bill,RefreshSchedule.cost] using hs

omit [DecidableEq R] in
/-- Positive reads alone do not select a cheaper total implementation.
This exact threshold states the additional non-read-cost comparison needed. -/
theorem total_cost_threshold (blind other η : ℝ) (L : List R) :
 bill blind η ([] : List R)<bill other η L ↔
 blind-other<RefreshSchedule.cost (fun _ : R=>η) L := by
 simp only [bill,RefreshSchedule.cost,List.map_nil,List.sum_nil,add_zero]
 constructor <;> intro h <;> linarith

theorem other_cost_counterexample :
 (0:ℝ)<1 ∧ ¬bill (R:=Unit) 2 1 []<bill 0 1 [()] := by
 norm_num [bill,RefreshSchedule.cost]

/-- Connect the read theorem to actual same-spectrum implementations.
The supplied family equivalence is the independent-replacement/admission
contract; the cost equality holds the rest of the bill fixed. Neither follows
from the spectrum or from Economy monotonicity alone. -/
theorem spectrum_contract_selection (realizes : List R→Prop) (cost : List R→ℝ)
 (required : Finset R) (baseline η : ℝ) (hη : 0<η)
 (hfamily : ∀L,realizes L↔RefreshSchedule.admissible required L)
 (hprice : ∀L,realizes L→cost L=bill baseline η L)
 (L : List R) (hL : realizes L) :
 (∀L',realizes L'→cost L≤cost L') ↔ L.Nodup ∧ L.toFinset=required := by
 rw [← cheapest_iff_exact_reads baseline η hη required L ((hfamily L).mp hL)]
 constructor
 · intro h L' hL'
   have hr := (hfamily L').mpr hL'
   rw [← hprice L hL,← hprice L' hr]
   exact h L' hr
 · intro h L' hL'
   rw [hprice L hL,hprice L' hL']
   exact h L' ((hfamily L').mp hL')

/-- With positive survival hazard the same conditional optimum is the most
persistent schedule, by the existing Economy/survival theorem. -/
theorem persistence_selects_reads (baseline η β : ℝ) (hη : 0<η) (hβ : 0<β)
 (required : Finset R) (L : List R) (hL : RefreshSchedule.admissible required L) :
 (∀L',RefreshSchedule.admissible required L'→
   Real.exp (-β*bill baseline η L')≤Real.exp (-β*bill baseline η L)) ↔
 L.Nodup ∧ L.toFinset=required := by
 rw [← cheapest_iff_exact_reads baseline η hη required L hL]
 exact forall_congr' fun L'=>imp_congr_right fun _=>
   (PersistenceSelection.survival_strictAnti β hβ).le_iff_ge

/-- Event-by-event required reads for types which cannot realize the target
with the supplied shared flip. Compatibility is supplied, not fitted. -/
def requiredReads {I E : Type*} [DecidableEq I] [DecidableEq E]
 (events : Finset (I×E)) (compatible : I→Prop) [DecidablePred compatible] :=
 events.filter (fun e=>¬compatible e.1)

theorem required_iff {I E : Type*} [DecidableEq I] [DecidableEq E]
 (events : Finset (I×E)) (compatible : I→Prop) [DecidablePred compatible] (e : I×E) :
 e∈requiredReads events compatible ↔ e∈events ∧ ¬compatible e.1 := by
 simp [requiredReads]

theorem selected_conditions_exactly {I E : Type*} [DecidableEq I] [DecidableEq E]
 (events : Finset (I×E)) (compatible : I→Prop) [DecidablePred compatible]
 (baseline η : ℝ) (hη : 0<η) (L : List (I×E))
 (hL : RefreshSchedule.admissible (requiredReads events compatible) L)
 (hmin : ∀ L',RefreshSchedule.admissible (requiredReads events compatible) L'→
   bill baseline η L≤bill baseline η L') :
 L.Nodup ∧ ∀e,e∈L↔e∈events ∧ ¬compatible e.1 := by
 obtain ⟨hnd,he⟩ := (cheapest_iff_exact_reads baseline η hη _ L hL).mp hmin
 refine ⟨hnd,fun e=>?_⟩
 rw [← List.mem_toFinset,he,required_iff]

/-- Required reads specialized to the actual exact one-type spectrum.
Each finite event slot belongs to a species; no event rate is chosen. -/
def spectrumRequired {I E : Type*} [DecidableEq I] [DecidableEq E]
 (events : Finset (I×E)) (orientation : I→Bool) (shared : ℂ) (second third : I→ℝ) : Finset (I×E) := by
 classical
 exact requiredReads events (fun i=>LightSpectrum.Compatible (orientation i) shared (second i) (third i))

theorem spectrum_required_iff {I E : Type*} [DecidableEq I] [DecidableEq E]
 (events : Finset (I×E)) (orientation : I→Bool) (shared : ℂ) (second third : I→ℝ) (e : I×E) :
 e∈spectrumRequired events orientation shared second third ↔
 e∈events ∧ ¬LightSpectrum.Compatible (orientation e.1) shared (second e.1) (third e.1) := by
 classical
 simp [spectrumRequired,requiredReads]

/-- For admitted same-spectrum schedules, Economy conditions exactly the
incompatible type-events, once each. The family and price contracts are
explicit hypotheses, including freedom to replace each compatible branch. -/
theorem type_spectrum_selection {I E : Type*} [DecidableEq I] [DecidableEq E]
 (events : Finset (I×E)) (orientation : I→Bool) (shared : ℂ) (second third : I→ℝ)
 (realizes : List (I×E)→Prop) (cost : List (I×E)→ℝ)
 (baseline η : ℝ) (hη : 0<η)
 (hfamily : ∀L,realizes L↔RefreshSchedule.admissible
   (spectrumRequired events orientation shared second third) L)
 (hprice : ∀L,realizes L→cost L=bill baseline η L)
 (L : List (I×E)) (hL : realizes L) :
 (∀L',realizes L'→cost L≤cost L') ↔
 L.Nodup ∧ ∀e,e∈L↔e∈events ∧
   ¬LightSpectrum.Compatible (orientation e.1) shared (second e.1) (third e.1) := by
 classical
 rw [spectrum_contract_selection realizes cost _ baseline η hη hfamily hprice L hL]
 constructor
 · rintro ⟨hnd,he⟩
   refine ⟨hnd,fun e=>?_⟩
   rw [← List.mem_toFinset,he,spectrum_required_iff]
 · rintro ⟨hnd,he⟩
   refine ⟨hnd,?_⟩
   ext e
   rw [List.mem_toFinset,spectrum_required_iff]
   exact he e

/-- Canonical colour test reused without identifying independent internal
species. The price theorem still needs this admission check for its controls. -/
theorem colour_control_iff (w : E8Action.GenerationWalls.WallNative→ℂ) :
 (∀a b p,E8Constants.ColourWallCrossing.weighted w (E8Constants.ColourWallCrossing.relabel a b p)=
   (E8Constants.ColourWallCrossing.relabel a b (E8Constants.ColourWallCrossing.weighted w p).1,
     (E8Constants.ColourWallCrossing.weighted w p).2)) ↔
 ∀a b p,w (E8Constants.ColourWallCrossing.relabel a b p)=w p :=
 E8Constants.ColourWallCrossing.weighted_equivariant_iff w

end ParticleSubstrate.FlipReadPricing
