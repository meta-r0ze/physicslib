import PMAction.ClassAdmission
import PMConstants.CarrierActions
import PMConstants.ReferenceAxis
import PMKAutomaton.Machine.CarrierVacuumSector
import PMKAutomaton.Machine.CarrierTriality
import PMAction.OtherWallFlipEvent

import PMKAutomaton.FixedWalk

/-!
# Sector charge: the carrier table fails on the chosen odd light space

The existing carrier table labels individual minimal vectors by axis and sign.
`toVector` uses the already constructed cyclic triality to read every class in
one vector-class frame (`ChannelSymmetry.class_to_vector` also certifies the
availability of vector frames). This chooses no physical generation map or rate.
Left types are Q/L; right types are u/d/nu/e. Charges reuse the forced table.

A light spin vector is not one such carrier. `CarrierVacuumSector.embedding`
is the antipodal-odd coordinate isometry: a nonzero amplitude at a carrier has
an opposite amplitude at its antipode. The carried antipodes have the same
axis, opposite signs and different right types and electric charges. Thus no
nonzero embedded right mode has a single right type. Multiplication by the
raw carrier charge does not preserve the odd subspace (`charge_odd_iff_zero`).
This obstructs the requested charge intertwiner, before an Economy flip is
selected. An independent charge fibre would be new physical data.

The generation-only scalar mass block also fails the native support test.
Its two ends use opposite light chiralities: WallSeesaw.ix 0 on the other
wall and WallSeesaw.ix 1 on the reference wall. The spectator spin index is
PMAction's existing one (`WallSeesaw.beta_reduced`). For a vector-class
other-wall input, the reference class is 1 or 2 in the two balanced incidence
conventions (`reference_incidence`). A reference carrier carried to colour
axis 1 has cross-wall kernel entry -1/4 against the positive lepton-axis
input. The induced entry is -d[g]*delta/4. It is nonzero exactly when both
factors are nonzero, including the generic Economy resonance. It changes the
required left-partner type L to Q and electric charge 0 to 2/3. No compensating
triality spin transport or charged spectator factor has been inserted.

`induced` is the isometric zero-complement push-forward of that scalar mass
block, not a claim that the physical KA coin has been derived. No completion
on unobserved modes is chosen to repair its charge law. Independently of
that completion, the odd-space charge-closure obstruction remains.

We stop at step 1. DetunedWire's untyped determinant zero is not a theorem
that every charged species has a massless generation. The reference-axis
classification remains valid as a raw-carrier table; it is not an identification
of ReferenceDetuning's spin state with that axis. An axis label alone supplies
neither wall-asymmetric kappa nor a LightSplit bound.
-/

noncomputable section
namespace PMKAutomaton.SectorCharge
open Matrix PMAction PMConstants CarrierRepresentation

/-- The existing cyclic triality, iterated to the vector class. No carrier
weights or new identification of a glue key with a carrier are selected. -/
def toVector : (c : Fin 3) → CarrierEvents.Carrier c ≃ V :=
 Fin.cases (Equiv.refl _) (Fin.cases
  ((CarrierTriality.carrierTriality 1).trans (CarrierTriality.carrierTriality 2))
  (Fin.cases (CarrierTriality.carrierTriality 2) (fun i=>Fin.elim0 i)))

def axis (c : Fin 3) (v : CarrierEvents.Carrier c) : Fin 4 := CarrierActions.axis (toVector c v)
def sign (c : Fin 3) (v : CarrierEvents.Carrier c) : Bool := positive (toVector c v)
def type (c : Fin 3) (v : CarrierEvents.Carrier c) : RequirementTable.Ty := rightType (toVector c v)
/-- Electric charge is right hypercharge/2, equivalently left T3 plus left
hypercharge/2 (`electric_from_carriers`). -/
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

/-- The supplied carrier embedding makes amplitudes odd in each wall. -/
theorem embedding_odd (c : Fin 3) (x : ConcreteFermion.Sites → ℂ)
 (v : CarrierEvents.Carrier c) :
 (CarrierVacuumSector.embedding c*ᵥx) (.inl (CarrierParity.antipode c v))=
   -(CarrierVacuumSector.embedding c*ᵥx) (.inl v) := by
 simp [CarrierVacuumSector.embedding,CarrierParity.embedding,CarrierParity.antipode_vector,
  Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_four]
 <;> ring

/-- No nonzero antipodal-odd right amplitude has just one of u,d,nu,e.
This is a support obstruction, before selecting any Economy rates. -/
theorem pure_type_odd_zero (c : Fin 3) (ψ : CarrierEvents.Carrier c → ℂ)
 (ho : ∀v,ψ (CarrierParity.antipode c v)= -ψ v) (t : RequirementTable.Ty)
 (ht : ∀v,type c v≠t → ψ v=0) : ψ=0 := by
 ext v
 by_cases hv : type c v=t
 · have hh := ht (CarrierParity.antipode c v) (by rw [← hv]; exact (antipodal_readout c v).2.2.1)
   rw [ho] at hh
   simpa using hh
 · exact ht v hv

/-- The actual vector-class carrier on the positive reserved axis. -/
def nu : V := ⟨![4,2,2,2],by decide +kernel⟩
def electron : V := CarrierParity.antipode 0 nu

theorem lepton_pair : type 0 nu=.n ∧ type 0 electron=.e ∧
 charge 0 nu=0 ∧ charge 0 electron= -1 ∧
 axis 0 nu=0 ∧ axis 0 electron=0 ∧ sign 0 nu=true ∧ sign 0 electron=false := by
 decide +kernel

/-- Restrict the existing two-wall isometry to the first wall's positive
chirality coordinates; these are precisely FixedWalk.polarize's two slots. -/
def lightEmbedding (c : Fin 3) : Matrix (CarrierEvents.Carrier c) (Fin 2) ℂ :=
 fun v i => CarrierVacuumSector.embedding c (.inl v) (.inl (WallSeesaw.ix 0 i))

/-- Vector class on the other wall, with its paired reference-wall class
in each of GenerationIndex's two balanced incidence conventions. -/
def referenceClass (rev : Bool) : Fin 3 := if rev then 2 else 1

def referenceCarrier : (rev : Bool) → CarrierEvents.Carrier (referenceClass rev)
 | false => ⟨![3,3,1,1],by decide +kernel⟩
 | true => ⟨![3,3,1,3],by decide +kernel⟩

theorem reference_pair : ∀ rev : Bool,
 axis (referenceClass rev) (referenceCarrier rev)=1 ∧
 leftType (toVector (referenceClass rev) (referenceCarrier rev))=.Q ∧
 charge (referenceClass rev) (referenceCarrier rev)=2/3 := by decide +kernel

/-- Opposite light chirality on the reference wall uses slots 2,3 of the
existing ConcreteFermion.zeroState, rather than the other wall's slots 0,1. -/
def referenceEmbedding (c : Fin 3) : Matrix (CarrierEvents.Carrier c) (Fin 2) ℂ :=
 fun v i=>CarrierVacuumSector.embedding c (.inr v) (.inr (WallSeesaw.ix 1 i))

def crossKernel (rev : Bool) := referenceEmbedding (referenceClass rev)*(lightEmbedding 0)ᴴ

theorem cross_kernel : ∀ rev : Bool,
 crossKernel rev (referenceCarrier rev) nu= -1/4 := by
 intro rev
 have he : crossKernel rev (referenceCarrier rev) nu=
     -2*(star CarrierParity.scale*CarrierParity.scale) := by
  cases rev
  · change (∑ i : Fin 2,
     (CarrierParity.scale*((![1,1,-1,-1] : Fin 4 → ℤ) (WallSeesaw.ix 1 i):ℂ))*
       star (CarrierParity.scale*((![2,0,0,0] : Fin 4 → ℤ) (WallSeesaw.ix 0 i):ℂ))) = _
    simp [Fin.sum_univ_two,WallSeesaw.ix]
    <;> ring
  · change (∑ i : Fin 2,
     (CarrierParity.scale*((![1,1,-1,1] : Fin 4 → ℤ) (WallSeesaw.ix 1 i):ℂ))*
       star (CarrierParity.scale*((![2,0,0,0] : Fin 4 → ℤ) (WallSeesaw.ix 0 i):ℂ))) = _
    simp [Fin.sum_univ_two,WallSeesaw.ix]
    <;> ring
 rw [he,CarrierParity.scale_sq]
 norm_num

/-- A cross-wall block E_reference (M tensor I_2) E_other^H. The identity
on spin polarization is precisely the generation-only scalar extension tested
here; no charged spectator factor or compensating triality spin action is added.
The two embeddings use the actual opposite light chiralities. -/
def induced (M : Matrix (Fin 3) (Fin 3) ℂ) (g : Fin 3) (rev : Bool) :=
 M g g • crossKernel rev

theorem wire_diagonal (δ : ℂ) (d k : Fin 3 → ℂ) (g : Fin 3) :
 DetunedWire.detunedWireOperator δ d k g g=d g*δ := by
 fin_cases g <;> simp [DetunedWire.detunedWireOperator,ReferenceWallRotation.X,CyclicSeesaw.cyc,
  Matrix.diagonal_mul]

theorem wire_changes_axis (δ : ℂ) (d k : Fin 3 → ℂ) (g : Fin 3) (rev : Bool) :
 induced (DetunedWire.detunedWireOperator δ d k) g rev (referenceCarrier rev) nu= -(d g*δ)/4 := by
 rw [induced,Matrix.smul_apply,cross_kernel,wire_diagonal]
 ring

/-- The untyped generation-only scalar extension changes the required
left-partner type (L to Q), the axis (0 to 1), and electric charge (0 to 2/3)
on its nonzero native support. This is not a charge-compatible mass operator. -/
theorem economy_type_mixing (δ : ℂ) (d k : Fin 3 → ℂ) (g : Fin 3) (rev : Bool)
 (hd : d g≠0) (hk : k 0*k 1*k 2≠0) (hδ : δ^3= -(k 0*k 1*k 2)) :
 leftType (toVector (referenceClass rev) (referenceCarrier rev))≠leftType (toVector 0 nu) ∧
 charge (referenceClass rev) (referenceCarrier rev)≠charge 0 nu ∧
 induced (DetunedWire.detunedWireOperator δ d k) g rev (referenceCarrier rev) nu≠0 := by
 have hδ0 := OtherWallStationary.flip_nonzero k hk δ hδ
 refine ⟨?_,?_,?_⟩
 · rw [(reference_pair rev).2.1]
   change RequirementTable.Ty.Q≠RequirementTable.Ty.L
   decide +kernel
 · rw [(reference_pair rev).2.2,lepton_pair.2.2.1]
   norm_num
 · rw [wire_changes_axis]
   exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hd hδ0)) (by norm_num)

/-- Exact degeneracy of the displayed witness, not an iff for all entries. -/
theorem wire_entry_zero_iff (δ : ℂ) (d k : Fin 3 → ℂ) (g : Fin 3) (rev : Bool) :
 induced (DetunedWire.detunedWireOperator δ d k) g rev (referenceCarrier rev) nu=0 ↔
 d g=0 ∨ δ=0 := by
 rw [wire_changes_axis]
 simp

/-- Multiplying by the existing diagonal charge leaves the odd subspace
only for the zero amplitude. An independent gauge fibre would be extra data. -/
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

/-- No finite type refinement has been supplied by the coordinate
embedding: every nonzero first-wall amplitude has both sign partners. -/
theorem embedding_type_obstruction (c : Fin 3) (x : ConcreteFermion.Sites → ℂ)
 (hne : (fun v=> (CarrierVacuumSector.embedding c*ᵥx) (.inl v))≠0)
 (t : RequirementTable.Ty) :
 ¬∀v,type c v≠t → (CarrierVacuumSector.embedding c*ᵥx) (.inl v)=0 := by
 intro ht
 apply hne
 apply pure_type_odd_zero c _ (embedding_odd c x) t ht


/-- The left table retains Q/L; its weak sign component still contributes
to electric charge. The right table splits that component into four types. -/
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

/-- The designated lepton axis is exactly the n/e pair's axis; the other
three axes are Q/u/d. This is an axis label, not a carrier-rate inequality. -/
theorem reserved_axis_table : ∀ (c : Fin 3) (v : CarrierEvents.Carrier c),
 (axis c v=0 ↔ left c v=.L) ∧
 (axis c v=0 ↔ type c v=.n ∨ type c v=.e) := by
 intro c v
 have h : ∀ w : V,
  (CarrierActions.axis w=0 ↔ leftType w=.L) ∧
  (CarrierActions.axis w=0 ↔ rightType w=.n ∨ rightType w=.e) := by decide +kernel
 exact h _


/-- The established class-admission premises cannot exclude the obstructed
vector class while retaining a nonempty class-symmetric admission set. -/
theorem vector_class_admitted (S : Finset (Fin 3))
 (hsym : ∀σ : Equiv.Perm (Fin 3),S.map σ.toEmbedding=S) (hne : S.Nonempty) :
 (0:Fin 3)∈S := by
 rw [ClassAdmission.all_classes_admitted S hsym hne]
 simp


/-- The actual FixedWalk light spin vector, mapped by the existing carrier
isometry. This is a superposition of carrier labels, not a single carrier. -/
def mode (c : Fin 3) (z : Fin 3 → ℂ) (p : Fin 2 → ℂ) (g : Fin 3) :=
 CarrierVacuumSector.embedding c*ᵥ FixedWalk.polarize z p g

theorem fixed_mode_type_obstruction (c : Fin 3) (z : Fin 3 → ℂ)
 (p : Fin 2 → ℂ) (g : Fin 3)
 (hne : (fun v=>mode c z p g (.inl v))≠0) (t : RequirementTable.Ty) :
 ¬∀v,type c v≠t → mode c z p g (.inl v)=0 :=
 embedding_type_obstruction c _ hne t

theorem fixed_mode_charge_obstruction (c : Fin 3) (z : Fin 3 → ℂ)
 (p : Fin 2 → ℂ) (g : Fin 3)
 (hne : (fun v=>mode c z p g (.inl v))≠0) :
 ¬∀v,(charge c (CarrierParity.antipode c v):ℂ)*mode c z p g (.inl (CarrierParity.antipode c v))=
   -((charge c v:ℂ)*mode c z p g (.inl v)) := by
 intro h
 exact hne ((charge_odd_iff_zero c _ (embedding_odd c _)).mp h)


/-- The tested cross-wall block joins the same incidence label in either
balanced convention; the native classes at its ends are different. -/
theorem reference_incidence : ∀ rev : Bool,
 GenerationIndex.incidence rev false (referenceClass rev)=
   GenerationIndex.incidence rev true 0 := by decide +kernel

/-- Both incidence conventions contain the vector-to-reference-class
obstruction; neither convention is selected to obtain it. -/
theorem incidence_type_mixing (δ : ℂ) (d k : Fin 3 → ℂ)
 (hd : ∀i,d i≠0) (hk : k 0*k 1*k 2≠0) (hδ : δ^3= -(k 0*k 1*k 2)) :
 ∀ rev : Bool,
 induced (DetunedWire.detunedWireOperator δ d k)
   (GenerationIndex.incidence rev true 0) rev (referenceCarrier rev) nu≠0 := by
 intro rev
 exact (economy_type_mixing δ d k _ rev (hd _) hk hδ).2.2

end PMKAutomaton.SectorCharge
