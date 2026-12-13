import E8Action.ClassAdmission
import E8Constants.CarrierActions
import E8Constants.ReferenceAxis
import E8Action.Machine.CarrierTriality

/-! Internal-carrier axis/sign/type/charge readout and antipodal geometry. The carrier-to-spacetime-spin embedding and its induced mass/conflict records are deleted. TypedModes supplies the canonical independent factors. -/
noncomputable section
namespace ParticleSubstrate.SectorCharge
open Matrix E8Action E8Constants CarrierRepresentation
def toVector : (c : Fin 3) → CarrierEvents.Carrier c ≃ V :=
 Fin.cases (Equiv.refl _) (Fin.cases
  ((CarrierTriality.carrierTriality 1).trans (CarrierTriality.carrierTriality 2))
  (Fin.cases (CarrierTriality.carrierTriality 2) (fun i=>Fin.elim0 i)))

def axis (c : Fin 3) (v : CarrierEvents.Carrier c) : Fin 4 := CarrierActions.axis (toVector c v)

def sign (c : Fin 3) (v : CarrierEvents.Carrier c) : Bool := positive (toVector c v)

def type (c : Fin 3) (v : CarrierEvents.Carrier c) : RequirementTable.Ty := rightType (toVector c v)

def charge (c : Fin 3) (v : CarrierEvents.Carrier c) : ℚ :=
 RequirementTable.packetHypercharge carrierStandard (type c v)/2

theorem carried_table (c : Fin 3) (v : CarrierEvents.Carrier c) :
 bl (toVector c v)+2*t3 (toVector c v)=
   RequirementTable.packetHypercharge carrierStandard (type c v) :=
 (charges_from_carriers _).2

theorem toVector_antipode : ∀ (c : Fin 3) (v : CarrierEvents.Carrier c),
 toVector c (CarrierParity.antipode c v)=CarrierParity.antipode 0 (toVector c v) := by
 decide +kernel

theorem antipodal_readout : ∀ (c : Fin 3) (v : CarrierEvents.Carrier c),
 axis c (CarrierParity.antipode c v)=axis c v ∧
 sign c (CarrierParity.antipode c v)= !(sign c v) ∧
 type c (CarrierParity.antipode c v)≠type c v ∧
 charge c (CarrierParity.antipode c v)≠charge c v := by
 intro c v
 unfold axis sign charge type
 rw [toVector_antipode]
 have h : ∀ w : V,
  CarrierActions.axis (CarrierParity.antipode 0 w)=CarrierActions.axis w ∧
  positive (CarrierParity.antipode 0 w)= !(positive w) ∧
  rightType (CarrierParity.antipode 0 w)≠rightType w ∧
  RequirementTable.packetHypercharge carrierStandard (rightType (CarrierParity.antipode 0 w))/2≠
   RequirementTable.packetHypercharge carrierStandard (rightType w)/2 := by decide +kernel
 exact h _

theorem pure_type_odd_zero (c : Fin 3) (ψ : CarrierEvents.Carrier c → ℂ)
 (ho : ∀v,ψ (CarrierParity.antipode c v)= -ψ v) (t : RequirementTable.Ty)
 (ht : ∀v,type c v≠t → ψ v=0) : ψ=0 := by
 ext v
 by_cases hv : type c v=t
 · have hh := ht (CarrierParity.antipode c v) (by rw [← hv]; exact (antipodal_readout c v).2.2.1)
   rw [ho] at hh
   simpa using hh
 · exact ht v hv

def nu : V := ⟨![4,2,2,2],by decide +kernel⟩

def electron : V := CarrierParity.antipode 0 nu

theorem lepton_pair : type 0 nu=.n ∧ type 0 electron=.e ∧
 charge 0 nu=0 ∧ charge 0 electron= -1 ∧
 axis 0 nu=0 ∧ axis 0 electron=0 ∧ sign 0 nu=true ∧ sign 0 electron=false := by
 decide +kernel

theorem charge_odd_iff_zero (c : Fin 3) (ψ : CarrierEvents.Carrier c → ℂ)
 (ho : ∀v,ψ (CarrierParity.antipode c v)= -ψ v) :
 (∀v,(charge c (CarrierParity.antipode c v):ℂ)*ψ (CarrierParity.antipode c v)=
   -((charge c v:ℂ)*ψ v)) ↔ ψ=0 := by
 constructor
 · intro h
   ext v
   have he := h v
   rw [ho] at he
   have hz : ((charge c (CarrierParity.antipode c v):ℂ)-(charge c v:ℂ))*ψ v=0 := by
    linear_combination -he
   have hn : (charge c (CarrierParity.antipode c v):ℂ)-(charge c v:ℂ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (antipodal_readout c v).2.2.2
   exact (mul_eq_zero.mp hz).resolve_left hn
 · rintro rfl
   simp

def left (c : Fin 3) (v : CarrierEvents.Carrier c) := leftType (toVector c v)

theorem full_carrier_table (c : Fin 3) (v : CarrierEvents.Carrier c) :
 bl (toVector c v)=RequirementTable.packetHypercharge carrierStandard (left c v) ∧
 bl (toVector c v)+2*t3 (toVector c v)=
   RequirementTable.packetHypercharge carrierStandard (type c v) :=
 charges_from_carriers _

theorem electric_from_carriers (c : Fin 3) (v : CarrierEvents.Carrier c) :
 charge c v=t3 (toVector c v)+bl (toVector c v)/2 := by
 unfold charge
 rw [← carried_table c v]
 ring

theorem reserved_axis_table : ∀ (c : Fin 3) (v : CarrierEvents.Carrier c),
 (axis c v=0 ↔ left c v=.L) ∧
 (axis c v=0 ↔ type c v=.n ∨ type c v=.e) := by
 intro c v
 have h : ∀ w : V,
  (CarrierActions.axis w=0 ↔ leftType w=.L) ∧
  (CarrierActions.axis w=0 ↔ rightType w=.n ∨ rightType w=.e) := by decide +kernel
 exact h _

theorem vector_class_admitted (S : Finset (Fin 3))
 (hsym : ∀σ : Equiv.Perm (Fin 3),S.map σ.toEmbedding=S) (hne : S.Nonempty) :
 (0:Fin 3)∈S := by
 rw [ClassAdmission.all_classes_admitted S hsym hne]
 simp

end ParticleSubstrate.SectorCharge
