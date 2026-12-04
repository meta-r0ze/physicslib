import PMFermionConstants.BoundaryCredits

/-!
# Clock consolidation is not a derivation of a geometric saving

P1's pi per refresh and P2's 2*pi per TWO refreshes have equal average.
A boundary Protocol price still needs the structural-phase/baseline admission
from CorrectionsII. Retaining a lower record does not itself prove disjoint
Protocol primitive work; keeping/addition and parent-funded/replacement are
separate named execution readings.

state_identity_card is generic: it does not designate boundary orientation
as the ONLY invisible symmetry. A colour permutation has a two-element orbit
without an owned boundary. Zero colour Protocol therefore additionally needs
BoundaryOnlyProtocol (no other admitted priced symmetry), not merely no S^2.
No actual nonzero colour phase credit is derived either. Without a bound on
additional symmetry prices, no finite complete mass interval follows.
-/
noncomputable section
namespace PMFermionConstants.BoundaryCredits
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency SupportDimension
open CorrectionsII PersistenceMechanics

theorem P1_P2_same_clock :
 PMKAutomaton.WallRestPhase.periodPhase 43=
 (2*PMKAutomaton.WallRestPhase.periodPhase 43)/2 ∧
 (2*PMKAutomaton.WallRestPhase.periodPhase 43)/2=Real.pi := by
 exact ⟨by ring,wall_two_refreshes.2⟩

theorem P3_fresh_two : earliest 2=boundaries := by decide +kernel

theorem boundary_fresh_from_forcing {dim : Invariant → ℕ} {held : ℕ → ℕ}
 {surface : ℕ → Option PMSubstrate.ImpedanceTerms.ClosedSurface} {increment admitted : Increment}
 (ht : SupportTyping dim) (hd : ConeDimensionIdentification held) (hs : SupportRule dim held surface increment)
 (ha : RegulationForcing.SupportedDisplaceable dim held admitted)
 (hp : RegulationForcing.TierPersistence channels increment admitted) : fresh channels increment 2=boundaries := by
 rw [RegulationForcing.fresh_eq_earliest ht hd hs ha hp]
 exact P3_fresh_two

/-- [Named structural price/execution identification] The wall clock does
not establish the geometric origin, removed-work baseline or non-overlap. -/
structure BoundaryProtocolPricing (path boundary : ℝ) : Prop where
 path_price : path=Real.pi
 boundary_price : boundary=Real.pi*(chi:ℝ)

/-- True means lower path work is retained and its DISTINCT credit belongs
to this payer; false means parent-funded lower work is excluded here. -/
def isolatedProtocol (n : Fin 3) (keepPath : Bool) : ℝ :=
 if n=0 then 0 else if n=1 then Real.pi else
 (if keepPath then Real.pi else 0)+Real.pi*(chi:ℝ)

theorem protocol_rows :
 isolatedProtocol 0 true=0 ∧ isolatedProtocol 1 true=Real.pi ∧
 isolatedProtocol 2 true=Real.pi+Real.pi*(chi:ℝ) ∧
 isolatedProtocol 2 false=Real.pi*(chi:ℝ) := by simp [isolatedProtocol]

theorem prices_add_when_separate {p b : ℝ} (h : BoundaryProtocolPricing p b) :
 isolatedProtocol 2 true=p+b ∧ isolatedProtocol 2 false=b := by
 rw [h.path_price,h.boundary_price]
 exact ⟨protocol_rows.2.2.1,protocol_rows.2.2.2⟩

/-- [Additional named symmetry exhaustiveness] All admitted priced mergers
are supplied by the owned-boundary mechanism; this is not state_identity_card. -/
def BoundaryOnlyProtocol {Sym : Type*} [DecidableEq Sym]
 (owned : Bool) (admitted : Finset Sym) : Prop := ∀ symmetry∈admitted,owned=true

def mergerCredit {Sym : Type*} (admitted : Finset Sym) (price : Sym → ℝ) : ℝ :=
 ∑ symmetry∈admitted,price symmetry

theorem colour_protocol_zero {Sym : Type*} [DecidableEq Sym] {admitted : Finset Sym}
 (h : BoundaryOnlyProtocol false admitted) (price : Sym → ℝ) : mergerCredit admitted price=0 := by
 have he : admitted=∅ := by
   apply eq_empty_iff_forall_notMem.2
   intro symmetry hs
   have hh := h symmetry hs
   contradiction
 rw [he]
 simp [mergerCredit]

theorem colour_protocol_with_ownership {Sym : Type*} [DecidableEq Sym]
 {isolated : Catalogue.Object → Prop}
 {own : Catalogue.Object → Option PMSubstrate.ImpedanceTerms.ClosedSurface}
 (hc : Catalogue.IsolatedColourPremise isolated)
 (hb : SupportIsolation.BoundaryOwnershipIdentification isolated own)
 {o : Catalogue.Object} (ho : ¬Catalogue.colourSinglet o) {admitted : Finset Sym}
 (only : BoundaryOnlyProtocol (own o).isSome admitted) (price : Sym → ℝ) : mergerCredit admitted price=0 := by
 have hn := SupportIsolation.colour_no_owned_boundary hc hb ho
 apply colour_protocol_zero (price := price)
 simpa only [hn,Option.isSome_none] using only

/-- A colour-label permutation and a constant readout coexist with no
owned boundary. Its existence alone assigns no phase-event price. -/
theorem no_boundary_not_no_symmetry :
 ∃ flip : Fin 3 → Fin 3,
 ({(0:Fin 3),flip 0}:Finset (Fin 3)).card=2 ∧
 (fun _ : Fin 3 => ()) (flip 0)=(fun _ : Fin 3 => ()) 0 := by
 refine ⟨Equiv.swap 0 1,?_,rfl⟩
 exact PersistencePremises.state_identity_card _ _ (by decide +kernel)

/-- An unconstrained additional credit destroys every proposed finite lower
bound. A finite colour interval needs a named cap/exhaustiveness contract. -/
theorem unbounded_unknown_credit (base proposedLower : ℝ) :
 ∃ credit : ℝ,0≤ credit ∧ base-credit<proposedLower := by
 refine ⟨max 0 (base-proposedLower+1),le_max_left _ _,?_⟩
 have h := le_max_right (0:ℝ) (base-proposedLower+1)
 linarith

theorem no_boundary_P3 (path : Prop) (n : ℕ) : ¬ProtocolEligible false path n .P3 := colour_no_P3 path n

def fillBoundaryProtocol (owner : Subsystem) (n : Fin 3) (keepPath : Bool)
 (other : Subsystem → Pillar → SourcedEntry) : Subsystem → Pillar → SourcedEntry :=
 fillProtocol owner (isolatedProtocol n keepPath)
   (by fin_cases n <;> cases keepPath <;> simp [isolatedProtocol] <;> positivity) other

/-- Actual Localization lower account includes the held unit. -/
def lowerRecord : ℝ := 1+(sigma:ℝ)*Delta

def upperRecord : ℝ := 1+(sigma:ℝ)*Delta+(chi:ℝ)*Delta^2

theorem full_record_separate_credit_width :
 (upperRecord+lowerRecord)-(upperRecord-lowerRecord)=2*(1+(sigma:ℝ)*Delta) ∧
 (upperRecord+lowerRecord)-(upperRecord-lowerRecord)≠2*(sigma:ℝ)*Delta := by
 unfold upperRecord lowerRecord
 constructor
 · ring
 · ring_nf; norm_num

theorem raw_credit_width : upperRecord-(upperRecord-lowerRecord)=lowerRecord := by ring

/-- Wire-only plus/minus accounts have the requested width ONLY if the unit is
already paid once and the billed lower execution excludes that unit. -/
def wireLower : ℝ := (sigma:ℝ)*Delta

def areaBase : ℝ := 1+(chi:ℝ)*Delta^2

theorem wire_only_width : (areaBase+wireLower)-(areaBase-wireLower)=2*(sigma:ℝ)*Delta := by
 unfold wireLower
 ring

theorem wire_credit_below_uncompensated_floor : areaBase-wireLower<upperRecord := by
 norm_num [areaBase,wireLower,upperRecord,sigma_eq,Delta_eq,chi_eq]

end PMFermionConstants.BoundaryCredits
