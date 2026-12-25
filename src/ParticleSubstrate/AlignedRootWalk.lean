import ParticleSubstrate.AlignedAmplitude
import ParticleSubstrate.ClockSymmetryGenerators
import E8Action.RootLinkSymbol

/-!
# The 24-root ordered walk and generation sectors

The finite construction uses the actual integral E8 root addresses reduced
modulo an arbitrary positive even period. This is a periodic mathematical
region, not selection of a physical boundary. Every root translation keeps
the glue key. Thus every completed factor and their product keep generation,
for arbitrary projector-supported nilpotent links, rates and an on-site payload matrix.

The full-lattice formula below is translation invariant. Translation gives
an invertible relabelling between any two glue-key supports and intertwines
every factor. This is the identical-domain degeneracy contract. A retained
reference, a boundary or a different admitted state family need not respect
that translation. Class-blind scalar weights alone do not prove equivalence
of such restricted sectors.

The geometric root action is the existing Gplus action, not a new group.
Its permutation representation on root labels is unitary. It is not by
itself an intertwiner to the native four-mode spinor coefficients. That
carrier/geometry representation and its coefficient covariance remain an
explicit obligation; no extra carrier space is identified with a particle.
-/
noncomputable section
namespace ParticleSubstrate.AlignedRootWalk
open Matrix E8Action.ClockRing E8Action.ClockAlignment ClockSymmetry E8Action.AlignedWalk
open scoped Kronecker

abbrev Root := ↥spacetimeRoots.toFinset

def roots : List Root := spacetimeRoots.attach.map fun r =>
  ⟨r.val,List.mem_toFinset.mpr r.property⟩

def order : List Root :=
  roots.filter (fun r => clockReading r.val=1) ++
    roots.filter (fun r => clockReading r.val= -1) ++
    roots.filter (fun r => clockReading r.val=0)

theorem order_complete : order.length=24 ∧ order.Nodup ∧ ∀ r : Root, r ∈ order := by
  decide +kernel

def rootAction (w : Gplus) : Equiv.Perm Root where
  toFun r := ⟨w.val.val r.val,List.mem_toFinset.mpr
    (maps_spacetime w.val w.property.1 r.val (List.mem_toFinset.mp r.property))⟩
  invFun r := ⟨w.val.val.symm r.val,List.mem_toFinset.mpr
    (maps_spacetime w.val⁻¹ (w⁻¹).property.1 r.val (List.mem_toFinset.mp r.property))⟩
  left_inv r := Subtype.ext (w.val.val.symm_apply_apply r.val)
  right_inv r := Subtype.ext (w.val.val.apply_symm_apply r.val)

def action : Gplus →* Equiv.Perm Root where
  toFun := rootAction
  map_one' := by ext r; rfl
  map_mul' w v := by ext r; rfl

/-- Canonical geometric representation. This is not an assumed native spin lift. -/
def representation : Gplus →* unitary (Matrix Root Root ℂ) where
  toFun w := ⟨((action w)⁻¹).permMatrix ℂ, by
    constructor
    · change (((action w)⁻¹).permMatrix ℂ)ᴴ*((action w)⁻¹).permMatrix ℂ=1
      simp [conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    · change ((action w)⁻¹).permMatrix ℂ*(((action w)⁻¹).permMatrix ℂ)ᴴ=1
      simp [conjTranspose_permMatrix, ← Matrix.permMatrix_mul]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' w v := by
    apply Subtype.ext
    simp only [map_mul, _root_.mul_inv_rev, Matrix.permMatrix_mul]
    rfl

/-! ## Closure orbits and the coefficient family -/

def rootKind (r : Root) : Fin 3 :=
  if clockReading r.val=1 then 0 else if clockReading r.val= -1 then 1 else 2

def seed (i : Fin 3) : Root :=
  ⟨(![ClockTickWeights.f0,ClockTickWeights.b0,sliceRoots.headD 0] : Fin 3 → V) i,
    by fin_cases i <;> decide +kernel⟩

theorem root_kind_membership : ∀ r : Root,
    (rootKind r=0 → r.val ∈ E8Transitions.RestTicks.spacetimeTicks) ∧
    (rootKind r=1 → r.val ∈ ClockTickWeights.backwardRoots) ∧
    (rootKind r=2 → r.val ∈ sliceRoots) := by decide +kernel

theorem root_kind_counts : ∀ i : Fin 3,
    (Finset.univ.filter fun r : Root => rootKind r=i).card = (![6,6,12] : Fin 3 → ℕ) i := by
  decide +kernel

def sliceElement (a : ↥sliceRoots.toFinset) : Weyl :=
  liftRoot ⟨a.val,rootList_roots _
    (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp a.property)).1).1⟩

theorem slice_element_checks : ∀ a : ↥sliceRoots.toFinset,
    (∀ j, (sliceElement a).val (sectorProjection (basis j))=
      sectorProjection ((sliceElement a).val (basis j))) ∧
    (sliceElement a).val E8Substrate.ClockPlane.cu=E8Substrate.ClockPlane.cu := by decide +kernel

def slicePositive (a : ↥sliceRoots.toFinset) : Gplus :=
  ⟨sliceElement a,commutes_of_basis _ (slice_element_checks a).1,
    Or.inl (slice_element_checks a).2⟩

theorem slice_two_transitive : ∀ r ∈ sliceRoots, ∀ s ∈ sliceRoots,
    ∃ a ∈ sliceRoots, ∃ b ∈ sliceRoots,
      E8Action.SubstrateWeylRoots.reflectIn b (E8Action.SubstrateWeylRoots.reflectIn a r)=s := by
  decide +kernel

/-- Each root is reached from its orbit seed by an existing clock-fixing Weyl word. -/
theorem orbit_hit (r : Root) : ∃ g : Gplus, rootAction g (seed (rootKind r))=r := by
  have hc := root_kind_membership r
  by_cases hf : clockReading r.val=1
  · have hk : rootKind r=0 := by rw [rootKind, ite_eq_left hf]
    obtain ⟨a,ha,b,hb,he⟩ := ClockTickWeights.forward_one_orbit r.val (hc.1 hk)
    refine ⟨slicePositive ⟨b,List.mem_toFinset.mpr hb⟩*slicePositive ⟨a,List.mem_toFinset.mpr ha⟩,?_⟩
    apply Subtype.ext
    change E8Action.SubstrateWeylRoots.reflectIn b
      (E8Action.SubstrateWeylRoots.reflectIn a (seed (rootKind r)).val)=r.val
    rw [hk]
    exact he
  · by_cases hb : clockReading r.val= -1
    · have hk : rootKind r=1 := by rw [rootKind, ite_eq_right hf, ite_eq_left hb]
      obtain ⟨a,ha,b,hb',he⟩ := ClockTickWeights.backward_one_orbit r.val (hc.2.1 hk)
      refine ⟨slicePositive ⟨b,List.mem_toFinset.mpr hb'⟩*slicePositive ⟨a,List.mem_toFinset.mpr ha⟩,?_⟩
      apply Subtype.ext
      change E8Action.SubstrateWeylRoots.reflectIn b
        (E8Action.SubstrateWeylRoots.reflectIn a (seed (rootKind r)).val)=r.val
      rw [hk]
      exact he
    · have hk : rootKind r=2 := by rw [rootKind, ite_eq_right hf, ite_eq_right hb]
      have hs : sliceRoots.headD 0 ∈ sliceRoots := by decide +kernel
      obtain ⟨a,ha,b,hb',he⟩ := slice_two_transitive _ hs r.val (hc.2.2 hk)
      refine ⟨slicePositive ⟨b,List.mem_toFinset.mpr hb'⟩*slicePositive ⟨a,List.mem_toFinset.mpr ha⟩,?_⟩
      apply Subtype.ext
      change E8Action.SubstrateWeylRoots.reflectIn b
        (E8Action.SubstrateWeylRoots.reflectIn a (seed (rootKind r)).val)=r.val
      rw [hk]
      exact he

theorem reading_pair : ∀ r : Root,
    clockReading r.val=(E8Substrate.Lattices.pairing r.val E8Substrate.ClockPlane.cu : ZMod 43) := by
  decide +kernel

theorem root_kind_invariant (g : Gplus) (r : Root) : rootKind (rootAction g r)=rootKind r := by
  have hp := weyl_pair g.val r.val E8Substrate.ClockPlane.cu
  rw [positive_clock g] at hp
  have hc : clockReading (rootAction g r).val=clockReading r.val := by
    rw [reading_pair,reading_pair]
    exact congrArg (fun x : ℤ => (x : ZMod 43)) hp
  simp only [rootKind,hc]

/-- Exact three-orbit result for Gplus on the spacetime roots. -/
theorem same_orbit_iff (r s : Root) :
    (∃ g : Gplus, rootAction g r=s) ↔ rootKind r=rootKind s := by
  constructor
  · rintro ⟨g,rfl⟩; exact (root_kind_invariant g r).symm
  · intro h
    obtain ⟨g,hg⟩ := orbit_hit r
    obtain ⟨v,hv⟩ := orbit_hit s
    refine ⟨v*g⁻¹,?_⟩
    have hi : rootAction g⁻¹ r=seed (rootKind r) := by
      change (action g).symm r=seed (rootKind r)
      exact (Equiv.symm_apply_eq (action g)).mpr hg.symm
    change rootAction v (rootAction g⁻¹ r)=s
    rw [hi,h]
    exact hv

/-- The complete coefficient constraint set for a supplied carrier representation.
The geometric representation above exists; its native-spin realization is not inferred. -/
def CoefficientFamily {I : Type*} [Fintype I] [DecidableEq I]
    (rho : Gplus →* unitary (Matrix I I ℂ)) :=
  {c : Root → Matrix I I ℂ //
    (∀ g r, (rho g).val*c r=c (rootAction g r)*(rho g).val) ∧
    (∀ r, c r*c r=0) ∧ (∀ r, E8Action.RootLinkSymbol.support (c r)*E8Action.RootLinkSymbol.support (c r)=E8Action.RootLinkSymbol.support (c r))}

/-- Every allowed family is determined by three seed matrices and transporters. -/
theorem three_seed_formula {I : Type*} [Fintype I] [DecidableEq I]
    (rho : Gplus →* unitary (Matrix I I ℂ)) (c : CoefficientFamily rho) (r : Root) :
    ∃ g : Gplus, rootAction g (seed (rootKind r))=r ∧
      c.val r=(rho g).val*c.val (seed (rootKind r))*(rho g).valᴴ := by
  obtain ⟨g,hg⟩ := orbit_hit r
  refine ⟨g,hg,?_⟩
  calc
    c.val r=c.val (rootAction g (seed (rootKind r))) := by rw [hg]
    _ = _ := by
      rw [c.property.1,Matrix.mul_assoc,
        show (rho g).val*(rho g).valᴴ=1 from (rho g).property.2,mul_one]

/-- Rates are exactly three real scalars when they are Closure invariant. -/
theorem invariant_rates_iff (rate : Root → ℝ) :
    (∀ g r, rate (rootAction g r)=rate r) ↔ ∃ a : Fin 3 → ℝ, ∀ r, rate r=a (rootKind r) := by
  constructor
  · intro h
    refine ⟨fun i => rate (seed i),?_⟩
    intro r
    obtain ⟨g,hg⟩ := orbit_hit r
    simpa only [hg] using h g (seed (rootKind r))
  · rintro ⟨a,h⟩ g r
    rw [h,h,root_kind_invariant]

abbrev Site (q : ℕ) := Fin 8 → ZMod q

def reduce (q : ℕ) (r : V) : Site q := fun i => (r i : ZMod q)

def shift (q : ℕ) (r : V) : Equiv.Perm (Site q) := Equiv.addRight (reduce q r)

def grade (q : ℕ) (hq : 2 ∣ q) (x : Site q) : E8Substrate.Glue :=
  (ZMod.castHom hq (ZMod 2) (x 5), ZMod.castHom hq (ZMod 2) (x 0+x 5))

theorem grade_add (q : ℕ) (hq : 2 ∣ q) (x : Site q) (r : V) :
    grade q hq (x+reduce q r)=grade q hq x+glueKey r := by
  rw [key_coordinates]
  ext <;> simp [grade, reduce, map_add]; ring

theorem grade_shift (q : ℕ) (hq : 2 ∣ q) (r : Root) (x : Site q) :
    grade q hq (shift q r.val x)=grade q hq x := by
  change grade q hq (x+reduce q r.val)=_
  rw [grade_add, sector_root_keys.1 r.val (List.mem_toFinset.mp r.property), add_zero]

section Finite
variable (q : ℕ) [NeZero q]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The explicit periodic root shift and supplied projector-supported carrier link. -/
def hop (c : Root → Matrix I I ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, E8Action.RootLinkSymbol.support (c r)*E8Action.RootLinkSymbol.support (c r)=E8Action.RootLinkSymbol.support (c r)) (r : Root) : Hop (Site q × I) :=
  E8Action.RootLinkSymbol.periodicHop (shift q r.val) (c r) (h0 r) (h1 r)

def walk (c : Root → Matrix I I ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, E8Action.RootLinkSymbol.support (c r)*E8Action.RootLinkSymbol.support (c r)=E8Action.RootLinkSymbol.support (c r))
    (rate : Root → ℝ) (Q : ℝ → Matrix (Site q × I) (Site q × I) ℂ) (t : ℝ) :=
  tick (hop q c h0 h1) rate order Q t

theorem walk_unitary (c : Root → Matrix I I ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, E8Action.RootLinkSymbol.support (c r)*E8Action.RootLinkSymbol.support (c r)=E8Action.RootLinkSymbol.support (c r))
    (rate : Root → ℝ) (Q : ℝ → Matrix (Site q × I) (Site q × I) ℂ)
    (hQ : ∀ t, Q t ∈ unitary (Matrix (Site q × I) (Site q × I) ℂ)) (t : ℝ) :
    walk q c h0 h1 rate Q t ∈ unitary (Matrix (Site q × I) (Site q × I) ℂ) :=
  tick_unitary _ _ _ _ hQ t

omit [NeZero q] in
/-- Root shifts have no matrix entry between different generation readouts. -/
theorem shift_support (hq : 2 ∣ q) (r : Root) (x y : Site q)
    (h : grade q hq x ≠ grade q hq y) : (shift q r.val).permMatrix ℂ x y=0 := by
  have hn : shift q r.val x ≠ y := by
    intro he
    exact h ((grade_shift q hq r x).symm.trans (congrArg (grade q hq) he))
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hn]

def projector (hq : 2 ∣ q) (k : E8Substrate.Glue) : Matrix (Site q × I) (Site q × I) ℂ :=
  diagonal fun x => if grade q hq x.1=k then 1 else 0

theorem hop_support (hq : 2 ∣ q) (c : Root → Matrix I I ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, E8Action.RootLinkSymbol.support (c r)*E8Action.RootLinkSymbol.support (c r)=E8Action.RootLinkSymbol.support (c r))
    (r : Root) (x y : Site q) (i j : I) (h : grade q hq x ≠ grade q hq y) :
    (hop q c h0 h1 r).matrix (x,i) (y,j)=0 := by
  simp only [hop, E8Action.RootLinkSymbol.periodicHop_matrix, E8Action.ConfinedWalk.truncHop, Matrix.add_apply, kronecker_apply,
    conjTranspose_apply]
  rw [shift_support q hq r x y h, shift_support q hq r y x (Ne.symm h)]
  simp

theorem hop_commutes (hq : 2 ∣ q) (c : Root → Matrix I I ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, E8Action.RootLinkSymbol.support (c r)*E8Action.RootLinkSymbol.support (c r)=E8Action.RootLinkSymbol.support (c r)) (r : Root) (k : E8Substrate.Glue) :
    projector (I := I) q hq k*(hop q c h0 h1 r).matrix =
      (hop q c h0 h1 r).matrix*projector q hq k := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [projector, diagonal_mul, mul_diagonal]
  by_cases h : grade q hq x=grade q hq y
  · simp [h, mul_comm]
  · rw [hop_support q hq c h0 h1 r x y i j h]; simp

theorem walk_preserves_generation (hq : 2 ∣ q) (c : Root → Matrix I I ℂ)
    (h0 : ∀ r, c r*c r=0) (h1 : ∀ r, E8Action.RootLinkSymbol.support (c r)*E8Action.RootLinkSymbol.support (c r)=E8Action.RootLinkSymbol.support (c r))
    (rate : Root → ℝ) (coin : ℝ → Matrix I I ℂ) (t : ℝ) (k : E8Substrate.Glue) :
    projector q hq k * walk q c h0 h1 rate (fun t => (1 : Matrix (Site q) _ ℂ) ⊗ₖ coin t) t =
      walk q c h0 h1 rate (fun t => (1 : Matrix (Site q) _ ℂ) ⊗ₖ coin t) t * projector q hq k := by
  apply tick_commutes
  · intro r _; exact hop_commutes q hq c h0 h1 r k
  · intro t
    ext ⟨x,i⟩ ⟨y,j⟩
    simp only [projector, diagonal_mul, mul_diagonal, kronecker_apply]
    by_cases h : x=y
    · subst y; simp [mul_comm]
    · simp [Matrix.one_apply_ne h]

/-- Spatial translation of the full spin/payload amplitude space. -/
def translation (v : V) : Matrix (Site q × I) (Site q × I) ℂ :=
  (shift q v).permMatrix ℂ ⊗ₖ (1 : Matrix I I ℂ)

theorem translation_unitary (v : V) :
    translation (I := I) q v ∈ unitary (Matrix (Site q × I) (Site q × I) ℂ) := by
  constructor
  · change (translation (I := I) q v)ᴴ*translation q v=1
    simp [translation, conjTranspose_kronecker, ← mul_kronecker_mul, ← Matrix.permMatrix_mul]
  · change translation (I := I) q v*(translation q v)ᴴ=1
    simp [translation, conjTranspose_kronecker, ← mul_kronecker_mul, ← Matrix.permMatrix_mul]

omit [NeZero q] in
theorem shifts_commute (v w : V) : shift q v*shift q w=shift q w*shift q v := by
  ext x i
  simp [shift, add_assoc, add_comm, add_left_comm]

theorem shift_matrices_commute (v w : V) :
    (shift q v).permMatrix ℂ*(shift q w).permMatrix ℂ=
      (shift q w).permMatrix ℂ*(shift q v).permMatrix ℂ := by
  rw [← Matrix.permMatrix_mul, shifts_commute, Matrix.permMatrix_mul]

omit [NeZero q] in
theorem shift_inverse (v : V) : (shift q v)⁻¹=shift q (-v) := by
  ext x i
  simp [shift, reduce]

theorem translation_hop (c : Root → Matrix I I ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, E8Action.RootLinkSymbol.support (c r)*E8Action.RootLinkSymbol.support (c r)=E8Action.RootLinkSymbol.support (c r)) (v : V) (r : Root) :
    translation q v*(hop q c h0 h1 r).matrix =
      (hop q c h0 h1 r).matrix*translation q v := by
  simp only [translation, hop, E8Action.RootLinkSymbol.periodicHop_matrix, E8Action.ConfinedWalk.truncHop,
    mul_add, add_mul, ← mul_kronecker_mul, one_mul, mul_one,
    conjTranspose_permMatrix, shift_inverse, shift_matrices_commute]

theorem homogeneous_walk_commutes (c : Root → Matrix I I ℂ) (h0 : ∀ r, c r*c r=0)
    (h1 : ∀ r, E8Action.RootLinkSymbol.support (c r)*E8Action.RootLinkSymbol.support (c r)=E8Action.RootLinkSymbol.support (c r)) (rate : Root → ℝ)
    (coin : ℝ → Matrix I I ℂ) (t : ℝ) (v : V) :
    translation q v*walk q c h0 h1 rate (fun t => (1 : Matrix (Site q) _ ℂ) ⊗ₖ coin t) t =
      walk q c h0 h1 rate (fun t => (1 : Matrix (Site q) _ ℂ) ⊗ₖ coin t) t*translation q v := by
  apply tick_commutes
  · intro r _; exact translation_hop q c h0 h1 v r
  · intro t
    simp only [translation, ← mul_kronecker_mul, one_mul, mul_one]

theorem translation_sector (hq : 2 ∣ q) (k l : E8Substrate.Glue) (v : V)
    (hv : glueKey v=k-l) :
    projector (I := I) q hq l*translation q v=translation q v*projector q hq k := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [projector, diagonal_mul, mul_diagonal, translation, kronecker_apply]
  by_cases hs : shift q v x=y
  · have hg : grade q hq y=grade q hq x+(k-l) := by
      rw [← hs]
      change grade q hq (x+reduce q v)=_
      rw [grade_add, hv]
    have he : grade q hq y=k ↔ grade q hq x=l := by
      rw [hg]
      constructor
      · intro h
        apply add_right_cancel (b := k-l)
        exact h.trans (by abel)
      · intro h; rw [h]; abel
    simp [he, hs, mul_comm]
  · have hz : (shift q v).permMatrix ℂ x y=0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hs]
    simp [hs]

end Finite

/-! ## Homogeneous full-lattice sectors -/
variable {I : Type*} [Fintype I]
abbrev Field (I : Type*) := V → I → ℂ

def translate (v : V) (psi : Field I) : Field I := fun z => psi (z-v)

def rootHop (c : Matrix I I ℂ) (r : V) (psi : Field I) : Field I := fun z =>
  c *ᵥ psi (z+r) + cᴴ *ᵥ psi (z-r)

def rootStep (c : Matrix I I ℂ) (r : V) (theta : ℝ) (psi : Field I) : Field I :=
  (Real.cos theta : ℂ) • rootHop c r (rootHop c r psi) +
    (Complex.I*Real.sin theta) • rootHop c r psi + (psi-rootHop c r (rootHop c r psi))

/-- A lattice character, used as a plane wave. No physical momentum slice is chosen. -/
def plane (chi : V → ℂ) (v : I → ℂ) : Field I := fun z => chi z • v

def characterSymbol (chi : V → ℂ) (c : Matrix I I ℂ) (r : V) : Matrix I I ℂ :=
  chi r • c + chi (-r) • cᴴ

/-- Exact Fourier symbol of the root hop for any multiplicative lattice character. -/
theorem hop_plane (chi : V → ℂ) (hc : ∀ x y, chi (x+y)=chi x*chi y)
    (c : Matrix I I ℂ) (r : V) (v : I → ℂ) :
    rootHop c r (plane chi v)=plane chi (characterSymbol chi c r *ᵥ v) := by
  funext z
  simp only [rootHop,plane,sub_eq_add_neg,hc,Matrix.mulVec_smul,
    characterSymbol,Matrix.add_mulVec,Matrix.smul_mulVec,smul_add,smul_smul]

/-- The same exact symbol passes through the completed cubic polynomial. -/
theorem step_plane [DecidableEq I] (chi : V → ℂ) (hc : ∀ x y, chi (x+y)=chi x*chi y)
    (c : Matrix I I ℂ) (r : V) (theta : ℝ) (v : I → ℂ) :
    rootStep c r theta (plane chi v)=plane chi
      (E8Action.ConfinedCarrier.axisStep (characterSymbol chi c r)
        (Real.cos theta) (Complex.I*Real.sin theta) *ᵥ v) := by
  simp only [rootStep,hop_plane chi hc]
  funext z i
  simp [plane,E8Action.ConfinedCarrier.axisStep,Matrix.add_mulVec,Matrix.sub_mulVec,
    Matrix.smul_mulVec,Matrix.mulVec_mulVec,smul_eq_mul]
  ring

theorem hop_translate (c : Matrix I I ℂ) (r v : V) (psi : Field I) :
    rootHop c r (translate v psi)=translate v (rootHop c r psi) := by
  funext z
  simp only [rootHop, translate]
  congr 2 <;> congr 1 <;> abel

theorem step_translate (c : Matrix I I ℂ) (r v : V) (theta : ℝ) (psi : Field I) :
    rootStep c r theta (translate v psi)=translate v (rootStep c r theta psi) := by
  simp only [rootStep, hop_translate]
  rfl

def run (c : Root → Matrix I I ℂ) (theta : Root → ℝ) (rs : List Root) (psi : Field I) : Field I :=
  rs.foldr (fun r p => rootStep (c r) r.val (theta r) p) psi

theorem run_translate (c : Root → Matrix I I ℂ) (theta : Root → ℝ) (rs : List Root)
    (v : V) (psi : Field I) : run c theta rs (translate v psi)=translate v (run c theta rs psi) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [run, List.foldr_cons] at *; rw [ih, step_translate]

/-- Exact fixed-character symbol of every root-factor word. -/
theorem run_plane [DecidableEq I] (chi : V → ℂ)
    (hc : ∀ x y, chi (x+y)=chi x*chi y) (c : Root → Matrix I I ℂ)
    (theta : Root → ℝ) (rs : List Root) (v : I → ℂ) :
    run c theta rs (plane chi v)=plane chi
      ((rs.map fun r => E8Action.ConfinedCarrier.axisStep (characterSymbol chi (c r) r.val)
        (Real.cos (theta r)) (Complex.I*Real.sin (theta r))).prod *ᵥ v) := by
  induction rs with
  | nil => simp [run]
  | cons r rs ih =>
    simp only [run,List.foldr_cons] at *
    rw [ih,step_plane chi hc]
    simp only [List.map_cons,List.prod_cons,Matrix.mulVec_mulVec]

/-- Every key has an actual lattice representative in the existing integral basis. -/
def keyRepresentative (k : E8Substrate.Glue) : V :=
  ((k.1+k.2).val : ℤ) • basis 0 + (k.1.val : ℤ) • basis 5

theorem representative_key : ∀ k, glueKey (keyRepresentative k)=k := by decide +kernel

theorem translate_key (v z : V) : glueKey (z-v)=glueKey z-glueKey v := by
  have h := glueKey_add (z-v) v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

def Supported (k : E8Substrate.Glue) (psi : Field I) : Prop := ∀ z, glueKey z ≠ k → psi z=0

omit [Fintype I] in
theorem translated_sector (k l : E8Substrate.Glue) (psi : Field I) (h : Supported k psi) :
    Supported l (translate (keyRepresentative (l-k)) psi) := by
  intro z hz
  apply h
  rw [translate_key, representative_key]
  intro he
  apply hz
  exact (sub_eq_iff_eq_add.mp he).trans (by abel)

/-- Eigenstates transport between homogeneous sectors, with no sector-dependent coefficients. -/
theorem homogeneous_eigen_transport (c : Root → Matrix I I ℂ) (theta : Root → ℝ)
    (rs : List Root) (k l : E8Substrate.Glue) (psi : Field I) (h : Supported k psi)
    (lam : ℂ) (he : run c theta rs psi=lam • psi) :
    Supported l (translate (keyRepresentative (l-k)) psi) ∧
      run c theta rs (translate (keyRepresentative (l-k)) psi)=
        lam • translate (keyRepresentative (l-k)) psi := by
  refine ⟨translated_sector k l psi h,?_⟩
  rw [run_translate, he]
  rfl

section SectorSpectra
variable (q : ℕ) [NeZero q] (hq : 2 ∣ q)
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Actual unitary intertwiner, for identical periodic domains and homogeneous inputs.
It holds for all four keys, hence for the three nonzero generation keys. -/
theorem unitary_sector_intertwiner (c : Root → Matrix J J ℂ)
    (h0 : ∀ r, c r*c r=0) (h1 : ∀ r, E8Action.RootLinkSymbol.support (c r)*E8Action.RootLinkSymbol.support (c r)=E8Action.RootLinkSymbol.support (c r))
    (rate : Root → ℝ) (coin : ℝ → Matrix J J ℂ) (t : ℝ)
    (k l : E8Substrate.Glue) :
    let U := walk q c h0 h1 rate (fun t => (1 : Matrix (Site q) _ ℂ) ⊗ₖ coin t) t
    ∃ T : unitary (Matrix (Site q × J) (Site q × J) ℂ),
      T.val*U=U*T.val ∧ projector q hq l*T.val=T.val*projector q hq k := by
  refine ⟨⟨translation q (keyRepresentative (k-l)), translation_unitary q _⟩,?_,?_⟩
  · exact homogeneous_walk_commutes q c h0 h1 rate coin t _
  · exact translation_sector q hq k l _ (representative_key _)

/-- Complete algebraic multiplicities agree after the same ambient zero padding.
The preceding theorem also identifies the sector projectors unitarily. -/
theorem homogeneous_sector_charpoly (c : Root → Matrix J J ℂ)
    (h0 : ∀ r, c r*c r=0) (h1 : ∀ r, E8Action.RootLinkSymbol.support (c r)*E8Action.RootLinkSymbol.support (c r)=E8Action.RootLinkSymbol.support (c r))
    (rate : Root → ℝ) (coin : ℝ → Matrix J J ℂ) (t : ℝ)
    (k l : E8Substrate.Glue) :
    let U := walk q c h0 h1 rate (fun t => (1 : Matrix (Site q) _ ℂ) ⊗ₖ coin t) t
    (projector q hq k*U*projector q hq k).charpoly=
      (projector q hq l*U*projector q hq l).charpoly := by
  dsimp only
  obtain ⟨T,hU,hP⟩ := unitary_sector_intertwiner q hq c h0 h1 rate coin t k l
  let U := walk q c h0 h1 rate (fun t => (1 : Matrix (Site q) _ ℂ) ⊗ₖ coin t) t
  have hi : T.val*(projector q hq k*U*projector q hq k)=
      (projector q hq l*U*projector q hq l)*T.val := by
    calc
      _ = (T.val*projector q hq k)*U*projector q hq k := by noncomm_ring
      _ = (projector q hq l*T.val)*U*projector q hq k := by rw [← hP]
      _ = projector q hq l*(T.val*U)*projector q hq k := by noncomm_ring
      _ = projector q hq l*(U*T.val)*projector q hq k := by rw [hU]
      _ = projector q hq l*U*(T.val*projector q hq k) := by noncomm_ring
      _ = projector q hq l*U*(projector q hq l*T.val) := by rw [← hP]
      _ = _ := by noncomm_ring
  exact E8Action.AlignedWalk.equivalent_blocks _ _ T hi

end SectorSpectra

end ParticleSubstrate.AlignedRootWalk
