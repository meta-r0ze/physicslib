import PMConstants.CarrierChannels
import PMElementaryParticles.Catalogue
import PMElementaryParticles.WalkCharge
import PMConstants.PacketTraceForm
import PMConstants.ReferenceStabilizer

/-!
# Gauge generator coordinates used by the catalogue

The colour directions are a coordinate basis of the complex traceless
three-by-three matrices: six off-diagonal entries and two diagonal entries.
The weak algebra has two off-diagonal entries and one diagonal entry.
These are generator counts, not counts of polarizations or a proof of gauge
particle persistence. The real Hermitian generators have these complexifications.
The neutral reference leaves the electric direction unbroken upstream.
W charges below are adjoint charges of the actual packet generators.
-/
noncomputable section
namespace PMElementaryParticles.CatalogueGauge
open Matrix PMConstants PMConstants.PacketGaugeActions
open Catalogue

/-- Explicit eight-coordinate traceless colour matrix, with no literal eight-dimensional input. -/
def colourMatrix (a : ColourDirection → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
  if h : i=j then (![a (.inr 0),-a (.inr 0)+a (.inr 1),-a (.inr 1)] : Fin 3 → ℂ) i
  else a (.inl ⟨(i,j),h⟩)

def colourCoordinates (A : Matrix (Fin 3) (Fin 3) ℂ) : ColourDirection → ℂ
  | .inl p => A p.val.1 p.val.2
  | .inr i => if i=0 then A 0 0 else -A 2 2

theorem colour_trace (a : ColourDirection → ℂ) : (colourMatrix a).trace=0 := by
  simp [Matrix.trace,colourMatrix,Fin.sum_univ_three]

theorem colour_coordinates_inverse (a : ColourDirection → ℂ) : colourCoordinates (colourMatrix a)=a := by
  funext i
  cases i with
  | inl p => simp [colourCoordinates,colourMatrix,p.property]
  | inr j => fin_cases j <;> simp [colourCoordinates,colourMatrix]

theorem colour_matrix_inverse (A : Matrix (Fin 3) (Fin 3) ℂ) (h : A.trace=0) :
    colourMatrix (colourCoordinates A)=A := by
  have ht : A 0 0+A 1 1+A 2 2=0 := by simpa [Matrix.trace,Fin.sum_univ_three] using h
  ext i j
  by_cases hij : i=j
  · subst j
    fin_cases i <;> simp [colourMatrix,colourCoordinates]
    linear_combination -ht
  · simp [colourMatrix,colourCoordinates,hij]

/-- A complete coordinate equivalence, so the eight labels are neither missing nor redundant. -/
def colourCoordinatesEquiv : (ColourDirection → ℂ) ≃ {A : Matrix (Fin 3) (Fin 3) ℂ // A.trace=0} where
  toFun a := ⟨colourMatrix a,colour_trace a⟩
  invFun A := colourCoordinates A.val
  left_inv := colour_coordinates_inverse
  right_inv A := Subtype.ext (colour_matrix_inverse A.val A.property)

theorem colour_adjoint_closed (V : unitary (Matrix (Fin 3) (Fin 3) ℂ))
    (A : Matrix (Fin 3) (Fin 3) ℂ) (h : A.trace=0) : (V.val*A*V.valᴴ).trace=0 := by
  have hl : V.valᴴ*V.val=1 := V.property.1
  rw [Matrix.trace_mul_comm (V.val*A),← Matrix.mul_assoc,hl,one_mul,h]

/-- Three complex coordinates for the weak adjoint. -/
def weakMatrix (a : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a 0,a 1;a 2,-a 0]

theorem weak_trace (a : Fin 3 → ℂ) : (weakMatrix a).trace=0 := by
  simp [weakMatrix,Matrix.trace,Fin.sum_univ_two]

def weakCoordinatesEquiv : (Fin 3 → ℂ) ≃ {A : Matrix (Fin 2) (Fin 2) ℂ // A.trace=0} where
  toFun a := ⟨weakMatrix a,weak_trace a⟩
  invFun A := ![A.val 0 0,A.val 0 1,A.val 1 0]
  left_inv a := by funext i; fin_cases i <;> simp [weakMatrix]
  right_inv A := by
    apply Subtype.ext
    have ht : A.val 0 0+A.val 1 1=0 := by simpa [Matrix.trace,Fin.sum_univ_two] using A.property
    ext i j
    fin_cases i <;> fin_cases j <;> simp [weakMatrix]
    linear_combination -ht

/-- The packet colour action is faithful on its generator coordinates. -/
theorem colour_generator_injective : Function.Injective PacketTraceForm.colourGen := by
  intro A B h
  ext i j
  have he := congrArg (fun M : M => M (.inl (i,0)) (.inl (j,0))) h
  simpa [PacketTraceForm.colourGen,block,Matrix.kroneckerMap_apply] using he

def chargedWeak (s : Fin 2) : M := PacketTraceForm.weakGen
  (Matrix.single (if s=0 then 0 else 1) (if s=0 then 1 else 0) 1)

set_option maxHeartbeats 5000000 in
/-- The two charged weak directions carry the derived doublet charge difference. -/
theorem charged_weak_grade (s : Fin 2) :
    WalkCharge.charge*chargedWeak s-chargedWeak s*WalkCharge.charge=
      (if s=0 then (1 : ℂ) else -1) • chargedWeak s := by
  ext c d
  simp only [WalkCharge.charge,diagonal_mul,mul_diagonal,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases s <;> fin_cases c <;> fin_cases d <;>
    norm_num [chargedWeak,PacketTraceForm.weakGen,block,Matrix.single,
      Matrix.kroneckerMap_apply,PMConstants.CarrierChannels.electric,PMConstants.CarrierChannels.axis,
      PMConstants.CarrierChannels.positiveSign,Hypercharge.electric,CarrierRepresentation.blAxis,
      CarrierRepresentation.t3Sign]

set_option maxHeartbeats 5000000 in
/-- Colour generators have zero electric adjoint charge. -/
theorem colour_electric_neutral (A : Matrix (Fin 3) (Fin 3) ℂ) :
    WalkCharge.charge*PacketTraceForm.colourGen A=PacketTraceForm.colourGen A*WalkCharge.charge := by
  ext c d
  simp only [WalkCharge.charge,diagonal_mul,mul_diagonal]
  fin_cases c <;> fin_cases d <;>
    norm_num [PacketTraceForm.colourGen,block,Matrix.kroneckerMap_apply,
      PMConstants.CarrierChannels.electric,PMConstants.CarrierChannels.axis,PMConstants.CarrierChannels.positiveSign,
      Hypercharge.electric,CarrierRepresentation.blAxis,CarrierRepresentation.t3Sign] <;> ring

end PMElementaryParticles.CatalogueGauge
