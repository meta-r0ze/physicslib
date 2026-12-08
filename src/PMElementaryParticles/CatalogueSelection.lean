import PMConstants.CarrierChannels
import PMElementaryParticles.Catalogue

/-!
# Label selection rules and conditional stability

Allowed means allowed by the specified additive labels and fermion parity.
It does not assert a nonzero vertex, colour-singlet tensor contraction,
kinematic admission, or a decay rate. Charge, B and L conservation for the
interacting walk remain commutator obligations. B and L are pointwise
invariants of the named weak/colour packet operations, not consequences of
reversibility alone. Generation is deliberately absent from Allowed: key-zero
root steps conserve it, but glue events can change it, with no proved small
rate. Approximate conservation alone gives no lifetime bound.

The catalogue is finite. The final-state list space is not: arbitrarily many
neutral photons pass these label tests. allowedFinals is an exact finite
interface only after an explicit arity is supplied. Two and three are useful
comparison arities, not a new physical bound.

Stability requires energy conservation and a threshold against all destructive
final states. Being lightest among single-particle entries of one sector is
insufficient when a many-body state can have smaller energy. ThresholdStable
states the missing condition without a mass ordering or measured input.
-/
noncomputable section
namespace PMElementaryParticles.CatalogueSelection
open Catalogue PMConstants PMConstants.PacketGaugeActions

inductive Field | electric | baryon | lepton
  deriving DecidableEq

instance : Fintype Field := ⟨{.electric,.baryon,.lepton}, by intro f; cases f <;> simp⟩

def readLabel (f : Field) (o : Object) : ℚ := match f with
  | .electric => (labels o).electric
  | .baryon => (labels o).baryon
  | .lepton => (labels o).lepton

def matterNumber (o : Object) : ℕ := if o.isLeft then 1 else 0

def Allowed (p : Object) (final : List Object) : Prop :=
  (∀ f, (final.map (readLabel f)).sum=readLabel f p) ∧
    (final.map matterNumber).sum % 2=matterNumber p % 2
instance (p : Object) (final : List Object) : Decidable (Allowed p final) :=
  inferInstanceAs (Decidable ((∀ f, (final.map (readLabel f)).sum=readLabel f p) ∧
    (final.map matterNumber).sum % 2=matterNumber p % 2))

def allowedFinals (arity : ℕ) (p : Object) : Finset (Fin arity → Object) :=
  Finset.univ.filter fun final => Allowed p (List.ofFn final)

theorem mem_allowedFinals (n : ℕ) (p : Object) (final : Fin n → Object) :
    final ∈ allowedFinals n p ↔ Allowed p (List.ofFn final) := by simp [allowedFinals]

def photon : Object := .inr (.inl (.inl 0))
def zDirection : Object := .inr (.inl (.inl 1))
def chargedLepton (g : PMSubstrate.Generation) (anti : Bool := false) : Object :=
  .inl (anti,g,.inr (.inr (.inl 1)))
def neutrino (g : PMSubstrate.Generation) (anti : Bool := false) : Object :=
  .inl (anti,g,.inr (.inr (.inl 0)))

theorem photon_neutral : ∀ f, readLabel f photon=0 := by decide +kernel +revert

theorem append_photons (p : Object) (final : List Object) (h : Allowed p final) (n : ℕ) :
    Allowed p (final ++ List.replicate n photon) := by
  rcases h with ⟨hc,hp⟩
  constructor
  · intro f
    simp [List.map_append,List.sum_append,photon_neutral,hc f]
  · simpa [matterNumber,photon] using hp

/-- No flavour ordering is used: this is a necessary-label template only. -/
theorem leptonic_template (g h : PMSubstrate.Generation) :
    Allowed (chargedLepton g) [chargedLepton h,neutrino g,neutrino h true] := by
  decide +kernel +revert

/-- Q/B/L alone do not suppress inter-generation radiative transitions. -/
theorem radiative_template (g h : PMSubstrate.Generation) :
    Allowed (chargedLepton g) [chargedLepton h,photon] := by decide +kernel +revert

/-- The neutral gauge directions permit a conjugate charged-lepton pair by labels. -/
theorem neutral_pair (g : PMSubstrate.Generation) :
    Allowed zDirection [chargedLepton g,chargedLepton g true] := by decide +kernel +revert

theorem lepton_flipWeak : ∀ c : Channels,
    BaryonNumber.lepton (flipWeak c)=BaryonNumber.lepton c := by decide +kernel +revert

theorem lepton_permuteColour : ∀ (a b : Fin 3) (c : Channels),
    BaryonNumber.lepton (permuteColour a b c)=BaryonNumber.lepton c := by decide +kernel +revert

/-- Weak steps preserve B and L, but their electric change needs the charged gauge direction. -/
theorem weak_not_electric :
    PMConstants.CarrierChannels.electric (flipWeak (.inr (.inr (.inl 0)))) ≠
      PMConstants.CarrierChannels.electric (.inr (.inr (.inl 0))) := by decide +kernel +revert

/-- A lightest single entry in an exact Q/B/L sector can have a lighter two-body final state.
This rational toy energy is a logical counterexample, not a physical energy assignment. -/
theorem single_sector_minimum_insufficient (g : PMSubstrate.Generation) :
    let p := chargedLepton g
    let energy : Object → ℚ := fun o => if labels o=labels p then 3 else 1
    (∀ o, labels o=labels p → energy p ≤ energy o) ∧
      Allowed p [neutrino g,.inr (.inl (.inr (.inl 1)))] ∧
      energy (neutrino g)+energy (.inr (.inl (.inr (.inl 1)))) < energy p := by
  decide +kernel +revert

def finalRestEnergy (energy : Object → ℝ) (final : List Object) : ℝ :=
  (final.map energy).sum

/-- A condition on all allowed final lists, not just on the single-particle ordering. -/
def ThresholdStable (energy : Object → ℝ) (p : Object) : Prop :=
  ∀ final, Allowed p final → p ∉ final → energy p < finalRestEnergy energy final

/-- The stable set is a function of an unselected energy assignment. -/
def stableCandidates (energy : Object → ℝ) : Set Object :=
  {p | p ∈ isolatedCandidates ∧ ThresholdStable energy p}

/-- A lifetime class additionally needs a supplied or derived hazard, not just a label. -/
def longLivedCandidates (hazard : Object → ℝ) (maximumRate : ℝ) : Set Object :=
  {p | p ∈ isolatedCandidates ∧ 0 < hazard p ∧ hazard p ≤ maximumRate}

/-- The energy inequality allows kinetic energy in the final state. -/
theorem threshold_forbids_decay (energy : Object → ℝ) (p : Object)
    (hs : ThresholdStable energy p) (final : List Object) (ha : Allowed p final)
    (hd : p ∉ final) (he : finalRestEnergy energy final ≤ energy p) : False :=
  (not_lt_of_ge he) (hs final ha hd)

/-- A counterexample to inferring stability from a single-particle minimum alone. -/
theorem neutral_radiation_unbounded (p : Object) (n : ℕ) :
    Allowed p ([p] ++ List.replicate n photon) := by
  apply append_photons p [p]
  constructor
  · intro f; simp
  · simp

end PMElementaryParticles.CatalogueSelection
