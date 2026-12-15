import HadronConstants.CompositeMasses
import HadronSubstrate.Units
import HadronSubstrate.ChannelShares

/-!
# Six proposed composite rests in one coefficient structure

Every proposed composite ledger is `template x + (rest x).value` (`HadronForm`). The template holds
the closed/open room and the covering switch; the kaon identities also include `strangeStep`. The rest records remaining proposed coefficients:

`Rest.value r = r.unit + r.tollLegs·Toll + r.marginShare·Margin + r.chargeLoad·α + r.other`,

with `Toll = E8Substrate.tollTerm baseline` and `Margin = E8Substrate.marginTerm baseline`.
`other` collects the closed-form terms that are not one of those four named charges.
-/

noncomputable section
open HadronSubstrate
namespace HadronConstants.HadronRest
open E8Substrate.E8Values
open HadronSubstrate.Units

/-- Coefficients of a proposed residual in the substrate's currency. Field names do not
establish a six-pillar execution or locate the physical owner of the work. -/
structure Rest where
  unit : ℝ
  tollLegs : ℝ
  marginShare : ℝ
  chargeLoad : ℝ
  other : ℝ

/-- Price a rest with the canonical Toll, Margin and α. -/
def Rest.value (r : Rest) : ℝ :=
  r.unit + r.tollLegs * E8Substrate.tollTerm E8Substrate.baseline +
    r.marginShare * E8Substrate.marginTerm E8Substrate.baseline +
      r.chargeLoad * E8Constants.Values.alpha + r.other

/-- Proton charge load coefficient `−(D + 1/D)` multiplying `α`. -/
def protonChargeLoad : ℝ := -((D : ℝ) + 1 / (D : ℝ))

/-- Neutron's `σ/2` symmetry share. -/
def neutronSymmetry : ℝ := (sigma : ℝ) / 2

/-- Pion topological product `−χσ`. -/
def pionTopologicalRest : ℝ := -((chi : ℝ) * (sigma : ℝ))

/-- Chiral leak: one unit share over the 14 type-preserving quark channels. -/
def chiralLeak : ℝ := HadronSubstrate.ChannelShares.unitShare

theorem chiralLeak_eq : chiralLeak = 1 / ((nu : ℝ) - (chi : ℝ)) := by
  unfold chiralLeak HadronSubstrate.ChannelShares.unitShare
  rw [HadronSubstrate.ChannelShares.quarkChannels_eq]

/-- Pion's `σ` symmetry share. -/
def pionSymmetryShare : ℝ := (sigma : ℝ)

/-- Pion's `D` spacetime anchor. -/
def pionAnchorShare : ℝ := (D : ℝ)

/-- Kaon's `−σ` term. -/
def kaonSigmaShare : ℝ := -(sigma : ℝ)

/-- Kaon's `Dσ` term. -/
def kaonDSigmaShare : ℝ := (D : ℝ) * (sigma : ℝ)

/-- Kaon's double chiral leak: `−χ` half-turn shares over the quark channels. -/
def kaonDoubleLeak : ℝ :=
  -(chi : ℝ) * HadronSubstrate.ChannelShares.halfTurnShare

theorem kaonDoubleLeak_eq : kaonDoubleLeak = -2 * Real.pi / ((nu : ℝ) - (chi : ℝ)) := by
  unfold kaonDoubleLeak HadronSubstrate.ChannelShares.halfTurnShare
  rw [HadronSubstrate.ChannelShares.quarkChannels_eq, chi_eq]
  ring

theorem kaonDoubleLeak_eq_s12 :
    kaonDoubleLeak = -(chi : ℝ) * ParticleTransfer.CKM.s12 := by
  rw [kaonDoubleLeak, HadronSubstrate.ChannelShares.halfTurnShare_eq_s12]

/-- Charged kaon's `Dπ` term. -/
def kaonDPiShare : ℝ := (D : ℝ) * Real.pi

/-- Charged kaon's octet term `−1/√2`. -/
def kaonOctetShare : ℝ := -1 / Real.sqrt 2

/-- Charge-load coefficient `−(σ−χ)/χ` multiplying `α`. -/
def chargeLoadCoeff : ℝ := -(((sigma : ℝ) - (chi : ℝ)) / (chi : ℝ))

/-- Proton rest. -/
def restProton : Rest :=
  { unit := inverseD
    tollLegs := (sigma : ℝ)
    marginShare := -(1 / (chi : ℝ))
    chargeLoad := protonChargeLoad
    other := 0 }

/-- Neutron rest. -/
def restNeutron : Rest :=
  { unit := inverseD
    tollLegs := (sigma : ℝ) - (chi : ℝ)
    marginShare := -1
    chargeLoad := 0
    other := neutronSymmetry }

/-- Neutral-pion rest. -/
def restPion0 : Rest :=
  { unit := 0
    tollLegs := 0
    marginShare := 0
    chargeLoad := 0
    other := pionTopologicalRest + chiralLeak }

/-- Charged-pion rest. -/
def restPionPlus : Rest :=
  { unit := 0
    tollLegs := 0
    marginShare := 0
    chargeLoad := chargeLoadCoeff
    other := pionTopologicalRest + chiralLeak + pionSymmetryShare + pionAnchorShare }

/-- Neutral-kaon rest. -/
def restKaon0 : Rest :=
  { unit := 0
    tollLegs := 0
    marginShare := 0
    chargeLoad := 0
    other := kaonSigmaShare + kaonDSigmaShare + kaonDoubleLeak }

/-- Charged-kaon rest. -/
def restKaonPlus : Rest :=
  { unit := 0
    tollLegs := 0
    marginShare := 0
    chargeLoad := chargeLoadCoeff
    other := kaonSigmaShare + kaonDPiShare + kaonOctetShare }


theorem restProton_value :
    restProton.value = inverseD + (sigma : ℝ) * E8Substrate.tollTerm E8Substrate.baseline -
      (1 / (chi : ℝ)) * E8Substrate.marginTerm E8Substrate.baseline +
        protonChargeLoad * E8Constants.Values.alpha := by
  simp [restProton, Rest.value]
  ring


theorem restNeutron_value :
    restNeutron.value = inverseD +
      ((sigma : ℝ) - (chi : ℝ)) * E8Substrate.tollTerm E8Substrate.baseline -
        E8Substrate.marginTerm E8Substrate.baseline + neutronSymmetry := by
  simp [restNeutron, Rest.value]
  ring


theorem restPion0_value :
    restPion0.value = pionTopologicalRest + chiralLeak := by
  simp [restPion0, Rest.value]

theorem restPionPlus_value :
    restPionPlus.value = pionTopologicalRest + chiralLeak + pionSymmetryShare +
      pionAnchorShare + chargeLoadCoeff * E8Constants.Values.alpha := by
  simp [restPionPlus, Rest.value]
  ring


theorem restKaon0_value :
    restKaon0.value = kaonSigmaShare + kaonDSigmaShare + kaonDoubleLeak := by
  simp [restKaon0, Rest.value]

theorem restKaonPlus_value :
    restKaonPlus.value = kaonSigmaShare + kaonDPiShare + kaonOctetShare +
      chargeLoadCoeff * E8Constants.Values.alpha := by
  simp [restKaonPlus, Rest.value]
  ring


end HadronConstants.HadronRest
