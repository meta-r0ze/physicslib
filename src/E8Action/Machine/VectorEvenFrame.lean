import E8Action.Machine.CarrierWeyl

/-!
# The four even modes of the actual vector-class carriers

The eight vector carriers have four antipodal pairs. Their normalized pair sums
form the complete even sector. Coordinate swaps are implemented by the existing
D4 simple-root words. This supplies a possible record space; its physical bank,
preparation and class-dependent gate admission are not selected here.
-/
noncomputable section
namespace E8Action.VectorEvenFrame
open Matrix CarrierEvents

/-! ## Pair sums of one carrier class -/

def scale : ℂ := 2 * CarrierParity.scale

theorem scale_sq : star scale * scale = (1/2 : ℂ) := by
  calc
    _ = 4 * (star CarrierParity.scale * CarrierParity.scale) := by simp [scale]; ring
    _ = _ := by rw [CarrierParity.scale_sq]; norm_num

section Frame
variable {c : Fin 3} {ind : Carrier c → Fin 4 → ℤ}

/-- The normalized pair sums, for the marks `ind` of the four antipodal pairs. -/
def frame (ind : Carrier c → Fin 4 → ℤ) : Matrix (Carrier c) (Fin 4) ℂ := fun v i => scale * (ind v i : ℂ)

theorem isometry_of (pair : ∀ i j : Fin 4, (∑ v : Carrier c, ind v i * ind v j) = if i = j then 2 else 0) : (frame ind)ᴴ * frame ind = 1 := by
  ext i j
  have hg := congrArg (fun z : ℤ => (z : ℂ)) (pair i j)
  push_cast at hg
  have he (v : Carrier c) : star (frame ind v i) * frame ind v j =
      (1/2 : ℂ) * ((ind v i : ℂ) * (ind v j : ℂ)) := by
    simp only [frame, star_mul, star_intCast]
    calc
      _ = (star scale * scale) * ((ind v i : ℂ) * (ind v j : ℂ)) := by ring
      _ = _ := by rw [scale_sq]
  simp only [mul_apply, conjTranspose_apply]
  simp_rw [he]
  rw [← Finset.mul_sum, hg]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem projector_of (gram : ∀ v w : Carrier c, (∑ i, ind v i * ind w i) = (if v = w then 1 else 0) + (if CarrierParity.antipode c v = w then 1 else 0)) : frame ind * (frame ind)ᴴ =
    (1/2 : ℂ) • (1 + (CarrierParity.antipode c).permMatrix ℂ) := by
  ext v w
  have hg := congrArg (fun z : ℤ => (z : ℂ)) (gram v w)
  push_cast at hg
  have he (i : Fin 4) : frame ind v i * star (frame ind w i) =
      (1/2 : ℂ) * ((ind v i : ℂ) * (ind w i : ℂ)) := by
    simp only [frame, star_mul, star_intCast]
    calc
      _ = (star scale * scale) * ((ind v i : ℂ) * (ind w i : ℂ)) := by ring
      _ = _ := by rw [scale_sq]
  simp only [mul_apply, conjTranspose_apply]
  simp_rw [he]
  rw [← Finset.mul_sum, hg]
  by_cases hv : v = w
  · subst w
    norm_num [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, CarrierParity.no_fixed_antipode]
  · by_cases ha : CarrierParity.antipode c v = w <;>
      norm_num [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hv, ha]

theorem odd_orthogonal_of (contrast : ∀ i j : Fin 4, (∑ v : Carrier c, vector v i * ind v j) = 0) : (CarrierParity.embedding c)ᴴ * frame ind = 0 := by
  ext i j
  have hg := congrArg (fun z : ℤ => (z : ℂ)) (contrast i j)
  push_cast at hg
  simp only [mul_apply, conjTranspose_apply, CarrierParity.embedding, frame, star_mul,
    star_intCast, Matrix.zero_apply]
  have he (v : Carrier c) : (vector v i : ℂ) * star CarrierParity.scale *
      (scale * (ind v j : ℂ)) =
      (star CarrierParity.scale * scale) * ((vector v i : ℂ) * (ind v j : ℂ)) := by ring
  simp_rw [he]
  rw [← Finset.mul_sum, hg, mul_zero]

end Frame

/-! ## The vector class -/

abbrev C := Carrier 0

def indicator (v : C) (i : Fin 4) : ℤ := if vector v i = 0 then 0 else 1

lemma pair_gram : ∀ i j : Fin 4,
    (∑ v : C, indicator v i * indicator v j) = if i = j then 2 else 0 := by
  decide +kernel

lemma carrier_gram : ∀ v w : C,
    (∑ i, indicator v i * indicator w i) =
      (if v = w then 1 else 0) + (if CarrierParity.antipode 0 v = w then 1 else 0) := by
  decide +kernel

lemma contrast_gram : ∀ i j : Fin 4,
    (∑ v : C, vector v i * indicator v j) = 0 := by
  decide +kernel

lemma indicator_even : ∀ (v : C) (i : Fin 4),
    indicator (CarrierParity.antipode 0 v) i = indicator v i := by
  decide +kernel

def embedding : Matrix C (Fin 4) ℂ := frame indicator

theorem isometry : embeddingᴴ * embedding = 1 := isometry_of pair_gram

theorem projector : embedding * embeddingᴴ =
    (1/2 : ℂ) • (1 + (CarrierParity.antipode 0).permMatrix ℂ) := projector_of carrier_gram

theorem even_image (x : Fin 4 → ℂ) :
    (CarrierParity.antipode 0).permMatrix ℂ *ᵥ (embedding *ᵥ x) = embedding *ᵥ x := by
  rw [permMatrix_mulVec]
  ext v
  simp [embedding, frame, mulVec, dotProduct, indicator_even]

theorem range_iff_even (ψ : C → ℂ) :
    (∃ x, embedding *ᵥ x = ψ) ↔ (CarrierParity.antipode 0).permMatrix ℂ *ᵥ ψ = ψ := by
  constructor
  · rintro ⟨x,rfl⟩; exact even_image x
  · intro h
    refine ⟨embeddingᴴ *ᵥ ψ,?_⟩
    rw [mulVec_mulVec, projector, smul_mulVec, add_mulVec, one_mulVec, h]
    module

/-- The even coordinate field may sit in either independent record-bank summand.
No spacetime Dirac matrix acts on these internal record coordinates. -/
def bankState (s : Bool) (x : Fin 4 → ℂ) : (C ⊕ C) → ℂ :=
  if s then Sum.elim (fun _ => 0) (embedding *ᵥ x)
  else Sum.elim (embedding *ᵥ x) (fun _ => 0)

theorem bank_even (s : Bool) (x : Fin 4 → ℂ) :
    fromBlocks ((CarrierParity.antipode 0).permMatrix ℂ) 0 0 ((CarrierParity.antipode 0).permMatrix ℂ) *ᵥ bankState s x = bankState s x := by
  have hz : (CarrierParity.antipode 0).permMatrix ℂ *ᵥ (fun _ : C => (0 : ℂ)) =
      (fun _ : C => (0 : ℂ)) := by
    ext v
    simp [mulVec, dotProduct]
  cases s <;> simp only [bankState, Bool.false_eq_true, ↓reduceIte,
     fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    hz, zero_mulVec, add_zero, zero_add, even_image]

/-- The record modes are orthogonal to all four carrier-coordinate contrasts. -/
theorem odd_orthogonal : (CarrierParity.embedding 0)ᴴ * embedding = 0 := odd_orthogonal_of contrast_gram

/-- A normalized antipodal-pair marker. -/
def marker (i : Fin 4) : C → ℂ := embedding *ᵥ Pi.single i 1

lemma marker_apply (i : Fin 4) (v : C) : marker i v = scale * (indicator v i : ℂ) := by
  simp [marker, Matrix.col_apply, embedding, frame]

/-- Axis transpositions act on the actual eight carrier labels. -/
def axisSwap (i : Fin 4) : Equiv.Perm C := permute 0 (Equiv.swap 0 i)

lemma axis_swap_twice : ∀ i : Fin 4, Function.Involutive (axisSwap i) := by
  unfold Function.Involutive
  decide +kernel

/-- Palindromic words in the existing D4 simple-root reflections.
These are implementation certificates, not minimum-price claims. -/
def word : Fin 4 → List (Fin 4) := ![[], [0], [0,1,0], [0,1,2,1,0]]

theorem root_word : ∀ (i : Fin 4) (v : C),
    ((word i).map (CarrierWeyl.simple 0)).prod v = axisSwap i v := by
  decide +kernel

lemma indicator_swap : ∀ (i : Fin 4) (v : C),
    indicator (axisSwap i v) 0 = indicator v i := by
  decide +kernel

/-- Root words write any marker from the reference-axis blank marker. -/
theorem write_marker (i : Fin 4) : (axisSwap i).permMatrix ℂ *ᵥ marker 0 = marker i := by
  rw [permMatrix_mulVec]
  ext v
  change marker 0 (axisSwap i v) = marker i v
  simp only [marker_apply, indicator_swap]

/-- The stabilizer of the reference axis has exactly its singleton and three spatial axes.
This describes the action on the even pair labels, not a selected particle interpretation. -/
theorem axis_orbits : ∀ i j : Fin 4,
    (∃ p : Equiv.Perm (Fin 4), p 0 = 0 ∧ p i = j) ↔ (i = 0 ↔ j = 0) := by
  decide +kernel

end E8Action.VectorEvenFrame
