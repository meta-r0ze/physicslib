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

ThresholdStable is stated for a record, not a chiral component. A catalogue
entry is one chiral component; a record spans its left and right channel,
which share the carrier (`sameRecord`). At component level `e_L -> e_R` is
allowed by labels, so a component condition would need `m(e_L) < m(e_R)` and
the reverse: it holds for no energy. The finals are isolated objects (colour
singlets): a persisting object is a colour singlet (`IsolatedColour`,
ColourConfinement), so coloured finals are composites (Hadrons).
`negative_threshold`: a negatively charged record below every other negative
colour-singlet record is ThresholdStable.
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

/-- Two catalogue entries belong to one record: same conjugation, generation and carrier (axis and
sign); a record spans its left and right channel. -/
def sameRecord : Object → Object → Prop
  | .inl (b, g, c), .inl (b', g', c') =>
      b = b' ∧ g = g' ∧ CarrierChannels.axis c = CarrierChannels.axis c' ∧
        CarrierChannels.positiveSign c = CarrierChannels.positiveSign c'
  | _, _ => False

instance instDecidableSameRecord : (a b : Object) → Decidable (sameRecord a b)
  | .inl (b, g, c), .inl (b', g', c') =>
      inferInstanceAs (Decidable (b = b' ∧ g = g' ∧ CarrierChannels.axis c = CarrierChannels.axis c' ∧
        CarrierChannels.positiveSign c = CarrierChannels.positiveSign c'))
  | .inl _, .inr _ => isFalse fun h => h
  | .inr _, _ => isFalse fun h => h

/-- **Record threshold**: every allowed isolated final that does not contain the parent's record
weighs more than the parent. A condition on all final lists, not on a single-particle ordering. -/
def ThresholdStable (energy : Object → ℝ) (p : Object) : Prop :=
  ∀ final, Allowed p final → (∀ o ∈ final, colourSinglet o) → (∀ o ∈ final, ¬ sameRecord o p) →
    energy p < finalRestEnergy energy final

/-- The stable set is a function of an unselected energy assignment. -/
def stableCandidates (energy : Object → ℝ) : Set Object :=
  {p | p ∈ isolatedCandidates ∧ ThresholdStable energy p}

/-- A lifetime class additionally needs a supplied or derived hazard, not just a label. -/
def longLivedCandidates (hazard : Object → ℝ) (maximumRate : ℝ) : Set Object :=
  {p | p ∈ isolatedCandidates ∧ 0 < hazard p ∧ hazard p ≤ maximumRate}

/-- The energy inequality allows kinetic energy in the final state. -/
theorem threshold_forbids_decay (energy : Object → ℝ) (p : Object)
    (hs : ThresholdStable energy p) (final : List Object) (ha : Allowed p final)
    (hcol : ∀ o ∈ final, colourSinglet o) (hrec : ∀ o ∈ final, ¬ sameRecord o p)
    (he : finalRestEnergy energy final ≤ energy p) : False :=
  (not_lt_of_ge he) (hs final ha hcol hrec)

/-- **A negatively charged record below every other negative colour-singlet record is
ThresholdStable**: `Allowed` conserves charge, so some final object is negative; it is heavier than
the parent and the rest weigh nonnegatively. -/
theorem negative_threshold (energy : Object → ℝ) (p : Object) (hp : (labels p).electric < 0)
    (hnn : ∀ o, 0 ≤ energy o)
    (hlight : ∀ o, colourSinglet o → (labels o).electric < 0 → ¬ sameRecord o p → energy p < energy o) :
    ThresholdStable energy p := by
  intro final ha hcol hrec
  have hsum : (final.map (readLabel .electric)).sum < 0 := by
    rw [ha.1 .electric]
    exact hp
  have hneg : ∃ o ∈ final, (labels o).electric < 0 := by
    by_contra hno
    push Not at hno
    have : 0 ≤ (final.map (readLabel .electric)).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
      exact hno o ho
    linarith
  obtain ⟨o, ho, hoq⟩ := hneg
  have h1 := hlight o (hcol o ho) hoq (hrec o ho)
  have h2 : energy o ≤ finalRestEnergy energy final := by
    unfold finalRestEnergy
    apply List.single_le_sum
    · intro x hx
      obtain ⟨o', _, rfl⟩ := List.mem_map.mp hx
      exact hnn o'
    · exact List.mem_map_of_mem ho
  linarith

/-- A counterexample to inferring stability from a single-particle minimum alone. -/
theorem neutral_radiation_unbounded (p : Object) (n : ℕ) :
    Allowed p ([p] ++ List.replicate n photon) := by
  apply append_photons p [p]
  constructor
  · intro f; simp
  · simp

end PMElementaryParticles.CatalogueSelection
