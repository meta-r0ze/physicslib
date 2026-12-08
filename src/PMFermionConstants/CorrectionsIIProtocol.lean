import PMFermionConstants.CorrectionsII
import PMKAutomaton.WallRestPhase

/-!
# Protocol tests: identity, phase origin and geometric support

DynamicalPricing is a NAMED baseline decomposition: provision includes the
structural phase and its coordinationSaving removes that part, leaving the
dynamical price. It does not subtract a structural phase twice from an
already dynamical account. merging_lowers proves count reduction only; it
supplies no phase-to-removed-work price or actual baseline identification.

The wall fundamental mode has pi per refresh; its full signed return has
2*pi over TWO refreshes. State identity with an orientation orbit of two
admits either a projective or signed readout, without selecting one. Charging
2*pi every ONE refresh contradicts that same fundamental-mode phase/clock;
a different priced cycle or mode would require a named identification.
No theorem says the wall eigenphase is a structural rather than dynamical phase.

GaussBonnet and SpinHalfHolonomy are scalar rate/geometry identifications.
DegreeOneBoundaryCovering connects curvature to solid angle. Actual covering
support still needs CoveringSupportIdentification to the existing boundary
invariant. SupportRule then requires two parameters and an owned surface;
it excludes P3 at tier one. The finite cone has no topological embedding
that proves this identification. A scalar curvature equation alone has none.
-/
noncomputable section
namespace PMFermionConstants.CorrectionsII
open PMElementaryParticles
open Finset PMSubstrate PMSubstrate.E8Values SectorCurrency SupportDimension
open PersistenceMechanics PMSubstrate.ImpedanceTerms

/-- [Named pricing contract] Structural phase is included once in the
uncoordinated baseline and saved once; only dynamical phase remains priced. -/
def DynamicalPricing (dynamic structural : ℝ) (entry : LedgerSigns.Entry) : Prop :=
 entry.provision=dynamic+structural ∧ entry.saving=structural

theorem dynamical_price {d g : ℝ} {entry : LedgerSigns.Entry} (h : DynamicalPricing d g entry) :
 entry.net=d ∧ LedgerSigns.Role.signed .coordinationSaving g= -g := by
 simp [LedgerSigns.Entry.net,h.1,h.2,LedgerSigns.Role.signed]

/-- Merging bounds removed attempts; the price-to-phase identification is
separate. No numerical phase follows from this inequality. -/
theorem merged_saving_nonnegative {T U : Type*} [DecidableEq U]
 (attempts : Finset T) (merge : T → U) (price : ℝ) (hp : 0≤price) :
 0≤price*((attempts.card:ℝ)-((attempts.image merge).card:ℝ)) := by
 have hc := PersistencePremises.merging_lowers attempts merge
 have hr : ((attempts.image merge).card:ℝ)≤attempts.card := by exact_mod_cast hc
 exact mul_nonneg hp (sub_nonneg.2 hr)

theorem orientation_identity : ({false,!false} : Finset Bool).card=2 :=
 PersistenceMechanics.StateIdentity.involution_orbit_card not false (by decide +kernel)

theorem identity_readouts :
 (fun _ : Bool => ()) (!false)=(fun _ : Bool => ()) false ∧
 (!false : Bool)≠false ∧ !!false=false := by decide +kernel

theorem wall_refresh_currency :
 OccupancyCost.massEvents (PMKAutomaton.WallRestPhase.gap 43)=Real.pi := by
 rw [OccupancyCost.massEvents_eq,Delta_eq]
 exact PMKAutomaton.WallRestPhase.one_period_phase

/-- The existing branch-aware mass bridge prices this selected wall mode.
Its spectral origin has not been reclassified as a geometric credit. -/
theorem wall_dynamical_price :
 OccupancyCost.massEvents (PMAction.AlignedRestPhase.eigenphase
   (Complex.exp (-Complex.I*(PMKAutomaton.WallRestPhase.gap 43:ℂ))))=Real.pi := by
 have h := PMAction.MassCurrency.principal_energy_events
   (PMKAutomaton.WallRestPhase.gap 43) 0
   (by simpa using PMKAutomaton.WallRestPhase.one_gap_is_smallest.1.le)
   (by simpa using PMKAutomaton.WallRestPhase.one_gap_is_smallest.2.1)
 simp only [sub_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero,star_one,mul_one] at h
 rw [←OccupancyCost.massEvents_eq,wall_refresh_currency] at h
 exact h

theorem wall_two_refreshes :
 2*PMKAutomaton.WallRestPhase.periodPhase 43=2*Real.pi ∧
 (2*PMKAutomaton.WallRestPhase.periodPhase 43)/2=Real.pi := by
 rw [PMKAutomaton.WallRestPhase.one_period_phase]
 constructor <;> ring

theorem fundamental_sign_and_return :
 Complex.exp ((Real.pi:ℂ)*Complex.I)= -1 ∧
 Complex.exp (((2*Real.pi:ℝ):ℂ)*Complex.I)=1 := by
 exact ⟨Complex.exp_pi_mul_I,by simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I⟩

theorem full_return_not_one_refresh :
 PMKAutomaton.WallRestPhase.periodPhase 43≠2*Real.pi := by
 rw [PMKAutomaton.WallRestPhase.one_period_phase]
 linarith [Real.pi_pos]

/-- [Named split pricing] `DynamicalPricing` across two levels: the structural phase is included
in the parts' entry (the records that cover) and saved in the whole's entry (the composite that owns
the path, `BoundaryHolonomyOwnsPath`). -/
def SplitPricing (dPart dWhole structural : ℝ) (part whole : LedgerSigns.Entry) : Prop :=
 part.provision=dPart+structural ∧ part.saving=0 ∧ whole.provision=dWhole ∧ whole.saving=structural

/-- Two entries booked as one. -/
def mergeEntries (a b : LedgerSigns.Entry) : LedgerSigns.Entry :=
 ⟨a.provision+b.provision,a.saving+b.saving,add_nonneg a.provision_nonneg b.provision_nonneg,
  add_nonneg a.saving_nonneg b.saving_nonneg⟩

/-- **Split pricing is `DynamicalPricing` of the merged ledger**: the structural phase is still
included once and saved once. -/
theorem split_merges {dP dW g : ℝ} {part whole : LedgerSigns.Entry}
 (h : SplitPricing dP dW g part whole) : DynamicalPricing (dP+dW) g (mergeEntries part whole) := by
 obtain ⟨h1,h2,h3,h4⟩ := h
 unfold DynamicalPricing
 refine ⟨?_,?_⟩ <;> simp only [mergeEntries,h1,h2,h3,h4] <;> ring

/-- The parts carry the structural phase; the whole saves it. -/
theorem split_nets {dP dW g : ℝ} {part whole : LedgerSigns.Entry}
 (h : SplitPricing dP dW g part whole) : part.net=dP+g ∧ whole.net=dW-g := by
 obtain ⟨h1,h2,h3,h4⟩ := h
 exact ⟨by simp [LedgerSigns.Entry.net,h1,h2],by simp [LedgerSigns.Entry.net,h3,h4]⟩

/-- Endpoint phase does not specify its dynamical/geometric decomposition. -/
theorem phase_origin_not_identified :
 Real.pi+0=Real.pi ∧ 0+Real.pi=Real.pi ∧ (Real.pi:ℝ)≠0 := by
 exact ⟨add_zero _,zero_add _,Real.pi_ne_zero⟩

/-- [Named Gauss-Bonnet identification] Curvature of the supplied closed
surface. This equation alone is not a covering or its dimension theorem. -/
def GaussBonnet (surface : ClosedSurface) (curvature : ℝ) : Prop :=
 curvature=2*Real.pi*(surface.euler:ℝ)

def SpinHalfHolonomy (solidAngle phase : ℝ) : Prop := phase=solidAngle/2

/-- [Named covering identification] No Gauss map or embedding is inferred
from a finite cone or Euler count. -/
def DegreeOneBoundaryCovering (degree : ℤ) (solidAngle curvature : ℝ) : Prop :=
 degree=1 ∧ solidAngle=curvature

theorem boundary_phase {surface : ClosedSurface} {curvature angle phase : ℝ} {degree : ℤ}
 (hg : GaussBonnet surface curvature) (hc : DegreeOneBoundaryCovering degree angle curvature)
 (hs : SpinHalfHolonomy angle phase) : phase=Real.pi*(surface.euler:ℝ) := by
 rw [hs,hc.2,hg]
 ring

theorem spherical_phase {surface : ClosedSurface} {curvature angle phase : ℝ} {degree : ℤ}
 (hb : Derived.BoundaryPostulate surface) (hg : GaussBonnet surface curvature)
 (hc : DegreeOneBoundaryCovering degree angle curvature) (hs : SpinHalfHolonomy angle phase) :
 phase=Real.pi*(chi:ℝ) := by
 rw [boundary_phase hg hc hs,(Derived.boundary_sphere hb).2,chi_eq]
 norm_num

/-- [Named support link] An actual boundary covering uses a boundary
coordinate of the admitted restoration record. Scalar phase data do not say so. -/
def CoveringSupportIdentification (cover : ℕ → Prop) (increment : Increment) : Prop :=
 ∀ n,cover n → ∃ c∈increment n,kind c=.boundary

theorem covering_requires_two {cover : ℕ → Prop} {increment : Increment}
 {held : ℕ → ℕ} {surface : ℕ → Option ClosedSurface}
 (hi : CoveringSupportIdentification cover increment)
 (hr : SupportRule geometricDimension held surface increment) {n : ℕ} (hc : cover n) :
 2≤held n ∧ (surface n).isSome=true := by
 obtain ⟨c,hm,hk⟩ := hi n hc
 exact ⟨((hr n c hm).2 hk).2,((hr n c hm).2 hk).1⟩

theorem P3_not_tier_one {cover : ℕ → Prop} {increment : Increment}
 {held : ℕ → ℕ} {surface : ℕ → Option ClosedSurface}
 (hi : CoveringSupportIdentification cover increment) (hd : ConeDimensionIdentification held)
 (hr : SupportRule geometricDimension held surface increment) : ¬cover 1 := by
 intro hc
 have hh := (covering_requires_two hi hr hc).1
 rw [hd 1] at hh
 omega

theorem path_support_check {held : ℕ → ℕ} {surface : ℕ → Option ClosedSurface}
 {increment : Increment} (hr : SupportRule geometricDimension held surface increment)
 {n : ℕ} {c : Coordinate} (hm : c∈increment n) (hk : kind c=.configuration) : 1≤held n := by
 have h := (hr n c hm).1
 simpa [hk,geometricDimension] using h

/-- A numerical Gauss/holonomy equation can be attached to dimension one;
it is not a geometric covering. This exposes the missing support link. -/
theorem scalar_data_do_not_force_dimension :
 ∃ dim : ℕ,dim=1 ∧
 GaussBonnet (.orientable 0) (4*Real.pi) ∧
 DegreeOneBoundaryCovering 1 (4*Real.pi) (4*Real.pi) ∧
 SpinHalfHolonomy (4*Real.pi) (2*Real.pi) := by
 refine ⟨1,rfl,?_,⟨rfl,rfl⟩,?_⟩
 · change 4*Real.pi=2*Real.pi*2
   ring
 · unfold SpinHalfHolonomy; ring

theorem angle_branch_ambiguity (angle : ℝ) :
 Complex.exp ((((angle+4*Real.pi)/2:ℝ):ℂ)*Complex.I)=
 Complex.exp (((angle/2:ℝ):ℂ)*Complex.I) ∧
 (angle+4*Real.pi)/2≠angle/2 := by
 have he : ((angle+4*Real.pi)/2:ℝ)=angle/2+2*Real.pi := by ring
 rw [he]
 constructor
 · rw [Complex.ofReal_add,add_mul,Complex.exp_add,fundamental_sign_and_return.2,mul_one]
 · linarith [Real.pi_pos]

/-- A full endpoint return need not have zero unwrapped tick price. -/
theorem full_endpoint_vs_unwrapped :
 Complex.exp (((2*Real.pi:ℝ):ℂ)*Complex.I)=1 ∧
 OccupancyCost.massEvents (2*Real.pi/(Delta:ℝ))=2*Real.pi := by
 refine ⟨fundamental_sign_and_return.2,?_⟩
 rw [OccupancyCost.massEvents_eq,Delta_eq]
 ring

inductive ProtocolCandidate | P1 | P2 | P3 deriving DecidableEq

/-- [Named support admission] Path candidates require a realized path, and
P3 an owned covering; support eligibility does not construct either. -/
def ProtocolEligible (owned : Bool) (pathRealized : Prop) (n : ℕ) : ProtocolCandidate → Prop
 | .P1 | .P2 => pathRealized ∧ 1≤n
 | .P3 => owned=true ∧ 2≤n

theorem P3_support_eligible_at_two : ProtocolEligible true True 2 .P3 := by
 simp [ProtocolEligible]

theorem electron_no_candidate (owned : Bool) (path : Prop) (p : ProtocolCandidate) :
 ¬ProtocolEligible owned path 0 p := by cases p <;> simp [ProtocolEligible]

theorem colour_no_P3 (path : Prop) (n : ℕ) : ¬ProtocolEligible false path n .P3 := by
 simp [ProtocolEligible]

theorem colour_path_options :
 ProtocolEligible false True 1 .P1 ∧ ¬ProtocolEligible false False 1 .P1 := by
 simp [ProtocolEligible]

/-- Structural credit supplied by a physical phase/pricing/baseline contract.
This helper chooses neither a candidate nor its frequency/owner. -/
def protocolCredit (saving : ℝ) (hs : 0≤saving) : SourcedEntry :=
 ⟨.native ⟨0⟩,.native ⟨saving⟩,le_rfl,hs⟩

theorem protocol_credit (saving : ℝ) (hs : 0≤saving) :
 (protocolCredit saving hs).events.net= -saving := by
 simp [protocolCredit,SourcedEntry.events,Entry.net,EventSource.events]

/-- Pricing alone admits no saving, pi, or 2*pi relative to the SAME funded
baseline. This does not make them identical one-refresh wall phases. -/
theorem funded_candidate_accounts (g : ℝ) (hg : g=0 ∨ g=Real.pi ∨ g=2*Real.pi) :
 ∃ entry : LedgerSigns.Entry,DynamicalPricing (2*Real.pi-g) g entry ∧ 0≤entry.net := by
 have h0 : 0≤g := by rcases hg with h|h|h <;> rw [h] <;> positivity
 have h1 : g≤2*Real.pi := by rcases hg with h|h|h <;> rw [h] <;> nlinarith [Real.pi_pos]
 refine ⟨⟨2*Real.pi,g,by positivity,h0⟩,?_,?_⟩
 · constructor
   · change 2*Real.pi=2*Real.pi-g+g; ring
   · rfl
 · change 0≤2*Real.pi-g
   linarith

/-- At tier two an overlap or independence contract is needed: union of
the same correction saves once, disjoint executed corrections can add. -/
theorem Protocol_composition_unselected :
 (Real.pi+Real.pi*(chi:ℝ))≠Real.pi*(chi:ℝ) := by linarith [Real.pi_pos]

end PMFermionConstants.CorrectionsII
