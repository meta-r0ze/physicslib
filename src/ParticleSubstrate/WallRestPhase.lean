import ParticleSubstrate.RestWorkload
import E8Action.CyclicSpectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
import E8Action.Machine.CarrierResponse
import Mathlib.Logic.Equiv.Bool
import PersistenceMechanics.PillarNecessity
import Mathlib.Data.Fintype.EquivFin
/-!
# Static reflecting walls: exact phase and turn normalizations

Use the existing finite-ring shifts and the TwoStreamDispersion flip, with
no additional reflection phase. The one-marker pushforward is unitarily
conjugate to the 86-cycle. Its exact eigenphases are 2*pi*k/86. The smallest
nonzero principal magnitude is pi/43 per tick and pi per Delta ticks.
The zero-phase uniform mode remains; no physical nonzero mode is selected.

`refresh_reverses`: after one refresh (`43` ticks) every port runs in the opposite direction.
`no_marker_returns`: without the marker a refresh returns every port. So the marker's reflection is
what couples the two direction streams into one double cover: `StreamBinding` is that coupling as a
Protocol reading (coherent needs present, `stream_binding_necessary`).

The classical static marker has one turn per Delta updates. The fundamental
nonzero phase therefore contributes pi radians per unit classical workload,
not one. At the wall the local turn probability is one, outside the Kac
p<1/2 hypotheses. Averaging to p=1/43 satisfies the numeric bridge hypotheses,
but its homogeneous centred phase is strictly below the wall mode phase.
The upstream capacityTerm is the line budget pi*Delta.
It is a maximum budget, Delta times this fundamental mode's period phase.

Two markers separate the full walk into cycles of lengths 2w and 2(43-w).
The width-w invariant arc has spacing pi/w and the sharp raw-phase product
periodPhase*width = pi*Delta. Applying that spacing to the entire two-wall
operator would omit its complementary arc. Marker maintenance and physical
mode admission remain open, as in RestWorkload and NoGo.mirror43_not_robust.
-/
noncomputable section
namespace ParticleSubstrate.WallRestPhase
open Matrix Module.End ClassicalLimit RestWorkload Fin.NatCast E8Action.CyclicSpectrum


/-- False is forward and true is backward, matching ClassicalLimit and the existing direction chart. -/
abbrev Ports := Fin 43 × Bool

/-- Assemble the existing forward/backward rotations, in the incoming-port chart. -/
def stream : Equiv.Perm Ports :=
  ((Equiv.prodComm (Fin 43) Bool).trans
    (Equiv.prodCongrRight fun d : Bool => if d then (finRotate 43).symm else finRotate 43)).trans
    (Equiv.prodComm Bool (Fin 43))

def coin (m : Fin 43 → Bool) : Equiv.Perm Ports :=
  Equiv.prodCongrRight fun x => if m x then Equiv.boolNot else Equiv.refl Bool

def step (m : Fin 43 → Bool) : Equiv.Perm Ports := (coin m).trans stream

/-- Push amplitudes along the native scattering-then-streaming permutation. -/
def walk (m : Fin 43 → Bool) : Matrix Ports Ports ℂ := Equiv.Perm.permMatrix ℂ (step m).symm

theorem walk_unitary (m : Fin 43 → Bool) : walk m ∈ unitary (Matrix Ports Ports ℂ) :=
  E8Action.CarrierResponse.perm_unitary _

private theorem stream_apply (p : Ports) : stream p = (move p.1 p.2,p.2) := by
  rcases p with ⟨x,d⟩; cases d <;> rfl

theorem step_apply (m : Fin 43 → Bool) (p : Ports) :
    step m p = (move p.1 (xor p.2 (m p.1)),xor p.2 (m p.1)) := by
  rcases p with ⟨x,d⟩
  change stream (coin m (x,d)) = _
  rw [stream_apply]
  cases hm : m x <;> cases d <;> simp [coin,hm]

/-- Exact restriction of the existing classical static-marker packet rule. -/
theorem step_classical (m : Fin 43 → Bool) (p : Ports) :
    step m p = (packetStep (explicitRule 0 false) (p,m)).1 := by
  rw [step_apply,packet_formula]
  simp [turns]

def directionChart : E8Action.TwoStreamDispersion.Directions ≃ Bool :=
  E8Action.TwoStreamDispersion.e2.trans finTwoEquiv

/-- The reflecting coin is precisely the existing TwoStreamDispersion flip. -/
theorem reflecting_coin_matrix :
    Matrix.reindex directionChart.symm directionChart.symm
      (Equiv.boolNot.permMatrix ℂ) = E8Action.TwoStreamDispersion.flip := by
  ext (i | i) (j | j) <;> cases i <;> cases j <;>
    simp [directionChart,E8Action.TwoStreamDispersion.e2,finTwoEquiv,
      Matrix.reindex_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,
      E8Action.TwoStreamDispersion.flip]

def forwardPath (w : ℕ) (t : Fin (2*w)) : Ports := (arcState w (arcMarkers w) t.val).1

def path (w : ℕ) (t : Fin (2*w)) : Ports := forwardPath w (-t)

private theorem forward_step (w : ℕ) (hw : 0 < w) (hw43 : w ≤ 43) (t : Fin (2*w)) :
    step (arcMarkers w) (forwardPath w t) = forwardPath w (finRotate (2*w) t) := by
  have : NeZero (2*w) := ⟨by omega⟩
  have hm := arc_markers_word w hw hw43
  have ht : t.val ≤ 2*w := Nat.le_of_lt t.isLt
  have hnext : t.val+1 ≤ 2*w := by omega
  have hstate : packetStep (explicitRule 0 false) (arcState w (arcMarkers w) t.val) =
      arcState w (arcMarkers w) (t.val+1) := by
    rw [← arc_trace w t.val _ false hw hm ht]
    rw [← Function.iterate_succ_apply' (packetStep (explicitRule 0 false)) t.val
      (arcState w (arcMarkers w) 0)]
    exact arc_trace w (t.val+1) _ false hw hm hnext
  have hmarks : (arcState w (arcMarkers w) t.val) = (forwardPath w t,arcMarkers w) := rfl
  rw [step_classical,← hmarks,hstate]
  unfold forwardPath
  have hr : (finRotate (2*w) t).val = (t.val+1)%(2*w) := rotate_value (2*w) t
  rw [hr]
  by_cases hlast : t.val+1=2*w
  · rw [hlast,Nat.mod_self]
    have hc := arc_return w (arcMarkers w) false hw hm
    rw [arc_trace w (2*w) _ false hw hm (by omega)] at hc
    exact congrArg Prod.fst hc
  · rw [Nat.mod_eq_of_lt (by omega : t.val+1<2*w)]

/-- Amplitude pullback reverses the port cycle; the path chart accounts for that sign. -/
theorem path_step (w : ℕ) (hw : 0 < w) (hw43 : w ≤ 43) (t : Fin (2*w)) :
    (step (arcMarkers w)).symm (path w t) = path w (finRotate (2*w) t) := by
  have : NeZero (2*w) := ⟨by omega⟩
  apply (step (arcMarkers w)).injective
  rw [Equiv.apply_symm_apply]
  unfold path
  rw [forward_step w hw hw43]
  have h : finRotate (2*w) (-(finRotate (2*w) t)) = -t := by
    simp only [finRotate_apply]
    abel
  rw [h]

private theorem forward_injective (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) :
    Function.Injective (forwardPath w) := by
  intro i j hij
  have hi : i.val < 2*w := i.isLt
  have hj : j.val < 2*w := j.isLt
  have hpi : arcPosition w i.val ≤ w := by unfold arcPosition; split <;> omega
  have hpj : arcPosition w j.val ≤ w := by unfold arcPosition; split <;> omega
  have hpos := congrArg (fun p : Ports => p.1.val) hij
  have hdir := congrArg (fun p : Ports => p.2) hij
  change ((arcPosition w i.val : Fin 43)).val = ((arcPosition w j.val : Fin 43)).val at hpos
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hpos
  change arcDirection w i.val = arcDirection w j.val at hdir
  simp only [arcDirection,decide_eq_decide] at hdir
  apply Fin.ext
  unfold arcPosition at hpos
  split_ifs at hpos <;> omega

theorem path_injective (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) : Function.Injective (path w) := by
  have : NeZero (2*w) := ⟨by omega⟩
  intro i j h
  exact neg_injective ((forward_injective w hw hw42) h)

private theorem one_path_bijective : Function.Bijective (path 43) := by
  decide +kernel

def oneChart : Fin 86 ≃ Ports := Equiv.ofBijective (path 43) one_path_bijective

def oneWall : Matrix Ports Ports ℂ := walk (arcMarkers 43)

theorem one_marker_word : arcMarkers 43 = oneMarker 0 := by
  funext x
  simp only [arcMarkers,oneMarker,decide_eq_decide]
  have hx := x.isLt
  constructor
  · rintro (h|h)
    · exact Fin.ext h
    · omega
  · intro h; subst x; simp

theorem one_free_stream (p : Ports) (hx : p.1 ≠ 0) :
    step (arcMarkers 43) p = (move p.1 p.2,p.2) := by
  rw [step_apply,one_marker_word]
  simp [oneMarker,hx]

theorem one_reflection (d : Bool) :
    step (arcMarkers 43) (0,d) = (move 0 (!d),!d) := by
  rw [step_apply,one_marker_word]
  simp [oneMarker]

private instance neZero86 : NeZero (2*43) := ⟨by norm_num⟩

private theorem forward_iterate (k : ℕ) (t : Fin (2*43)) :
    (step (arcMarkers 43))^[k] (forwardPath 43 t) = forwardPath 43 (t + (k : Fin (2*43))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, forward_step 43 (by norm_num) le_rfl]
    simp only [finRotate_apply, Nat.cast_succ, add_assoc]

private theorem arc_direction_shift : ∀ t : Fin (2*43),
    arcDirection 43 (t + ((43 : ℕ) : Fin (2*43))).val = !arcDirection 43 t.val := by
  decide +kernel

/-- **One refresh reverses every port's direction.** After `43` ticks every port of the one-marker
wall walk runs in the opposite direction: one refresh is one reversal of orientation. -/
theorem refresh_reverses (p : Ports) : ((step (arcMarkers 43))^[43] p).2 = !p.2 := by
  obtain ⟨s, hs⟩ := one_path_bijective.2 p
  have hp : forwardPath 43 (-s) = p := hs
  rw [← hp, forward_iterate]
  exact arc_direction_shift (-s)

private theorem free_forward (k : ℕ) (x : Fin 43) :
    (step (fun _ => false))^[k] (x, false) = (x + (k : Fin 43), false) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step_apply]
    simp [move, Nat.cast_succ, add_assoc]

private theorem free_backward (k : ℕ) (x : Fin 43) :
    (step (fun _ => false))^[k] (x, true) = (x - (k : Fin 43), true) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step_apply]
    simp [move, finRotate_symm_apply, Nat.cast_succ, sub_sub]

/-- **Without the marker a refresh returns every port.** The two direction streams are then two
uncoupled 43-cycles: no port reverses, so no half-turn (compare `refresh_reverses`). -/
theorem no_marker_returns (p : Ports) : (step (fun _ => false))^[43] p = p := by
  obtain ⟨x, d⟩ := p
  have h0 : ((43 : ℕ) : Fin 43) = 0 := by decide
  cases d
  · rw [free_forward, h0, add_zero]
  · rw [free_backward, h0, sub_zero]

/-- **The stream binding.** A marker word couples the two direction streams by reflection. It is a
Protocol reading: coherent when one refresh reverses every port (the streams locked into one double
cover), present when some site carries the marker. Coherence needs presence (`no_marker_returns`). -/
structure StreamBinding where
  marker : Fin 43 → Bool

/-- The trivial stream binding (no marker); coherent bindings are separate and nonzero. -/
def StreamBinding.trivial : StreamBinding := ⟨fun _ => false⟩

def StreamBinding.Coherent (b : StreamBinding) : Prop :=
  ∀ p : Ports, ((step b.marker)^[43] p).2 = !p.2

def StreamBinding.Present (b : StreamBinding) : Prop := b.marker ≠ fun _ => false

theorem stream_binding_necessary (b : StreamBinding) (h : b.Coherent) : b.Present := by
  intro hm
  have h1 := h (0, false)
  rw [hm, no_marker_returns] at h1
  exact absurd h1 (by decide)

instance : PersistenceMechanics.PillarNecessity.ProtocolReading StreamBinding where
  Coherent := StreamBinding.Coherent
  Present := StreamBinding.Present
  necessary := stream_binding_necessary

/-- The one-marker binding is coherent: one refresh reverses every port. -/
theorem one_marker_binding_coherent : (StreamBinding.mk (arcMarkers 43)).Coherent :=
  refresh_reverses

/-- **A refresh-reversed direction is not held.** A held reading is re-established every refresh
(PersistenceMechanics `StateIdentity`). Under a coherent stream binding every refresh reverses every
port, so a reading of the port's direction that the refresh leaves unchanged takes one value on both
directions: the two directions are one state. -/
theorem coherent_held_const {H : Type*} (b : StreamBinding) (hb : b.Coherent) (h : Bool → H)
    (hinv : ∀ p : Ports, h ((step b.marker)^[43] p).2 = h p.2) (x y : Bool) : h x = h y := by
  have hf : ∀ z : Bool, h (!z) = h z := fun z => by
    have e := hinv (0, z)
    rw [hb (0, z)] at e
    exact e
  cases x <;> cases y
  · rfl
  · exact (hf false).symm
  · exact hf false
  · rfl

/-- **A relative direction is held.** Under a coherent binding the refresh reverses every port
together, so the direction of one port relative to another is unchanged. With
`coherent_held_const`: a record cannot hold an absolute direction, but it holds a direction
relative to its own port, with no parity count. -/
theorem coherent_relative_held (b : StreamBinding) (hb : b.Coherent) (p q : Ports) :
    Bool.xor ((step b.marker)^[43] p).2 ((step b.marker)^[43] q).2 = Bool.xor p.2 q.2 := by
  rw [hb p, hb q]
  rcases p with ⟨_, x⟩
  rcases q with ⟨_, y⟩
  cases x <;> cases y <;> rfl

/-- **Without the marker every direction reading is re-established**: the refresh returns every
port (`no_marker_returns`), so the direction itself can be held. -/
theorem no_marker_direction_held {H : Type*} (h : Bool → H) (p : Ports) :
    h ((step (fun _ => false))^[43] p).2 = h p.2 := by
  rw [no_marker_returns]

/-- Genuine similarity by a permutation basis, not just equality of eigenvalue counts. -/
theorem one_conjugacy : Matrix.reindex oneChart.symm oneChart.symm oneWall = cycleMatrix 86 := by
  ext i j
  have hs := path_step 43 (by omega) (by omega) i
  simp [oneWall,walk,Matrix.reindex_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,
    oneChart,hs,(one_path_bijective.1).eq_iff,cycleMatrix]

/-- The selected arc of the full two-wall unitary, not the entire 86-state spectrum. -/
def arcWalk (w : ℕ) : Matrix (Fin (2*w)) (Fin (2*w)) ℂ :=
  (walk (arcMarkers w)).submatrix (path w) (path w)

theorem arc_conjugacy (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) : arcWalk w = cycleMatrix (2*w) := by
  have : NeZero (2*w) := ⟨by omega⟩
  ext i j
  have hs := path_step w hw (by omega) i
  simp [arcWalk,walk,Matrix.submatrix_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,
    hs,(path_injective w hw hw42).eq_iff,cycleMatrix]

private theorem move_add (x a : Fin 43) (d : Bool) :
    move (x+a) d = move x d+a := by
  cases d <;> simp only [move,Bool.false_eq_true,ite_false,ite_true,finRotate_apply,finRotate_symm_apply]
  all_goals abel

def translate (a : Fin 43) : Equiv.Perm Ports := Equiv.prodCongr (Equiv.addRight a) (Equiv.refl Bool)

@[simp] private theorem translate_apply (a : Fin 43) (p : Ports) :
    translate a p = (p.1+a,p.2) := rfl

private theorem complementary_markers : ∀ (a x : Fin 43), a ≠ 0 →
    arcMarkers a.val (x+a) = arcMarkers (43-a.val) x := by
  decide +kernel

private theorem translate_step (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) (p : Ports) :
    step (arcMarkers w) (translate (w : Fin 43) p) =
      translate (w : Fin 43) (step (arcMarkers (43-w)) p) := by
  have ha : (w : Fin 43).val = w := by simp [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : w<43)]
  have hn : (w : Fin 43) ≠ 0 := by
    intro h; have h' := congrArg Fin.val h; simp only [ha,Fin.val_zero] at h'; omega
  have hm := complementary_markers (w : Fin 43) p.1 hn
  rw [ha] at hm
  simp only [translate_apply,step_apply]
  rw [hm,move_add]

private theorem translate_inverse_step (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) (p : Ports) :
    (step (arcMarkers w)).symm (translate (w : Fin 43) p) =
      translate (w : Fin 43) ((step (arcMarkers (43-w))).symm p) := by
  apply (step (arcMarkers w)).injective
  rw [Equiv.apply_symm_apply,translate_step w hw hw42,Equiv.apply_symm_apply]

private theorem path_bounds (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) (t : Fin (2*w)) :
    if (path w t).2 then (path w t).1.val < w
    else 0 < (path w t).1.val ∧ (path w t).1.val ≤ w := by
  have ht : (-t).val < 2*w := (-t).isLt
  have hq : arcPosition w (-t).val ≤ w := by unfold arcPosition; split <;> omega
  change if arcDirection w (-t).val then
    ((arcPosition w (-t).val : Fin 43)).val < w else
    0 < ((arcPosition w (-t).val : Fin 43)).val ∧ ((arcPosition w (-t).val : Fin 43)).val ≤ w
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : arcPosition w (-t).val<43)]
  unfold arcDirection arcPosition
  split_ifs <;> simp_all <;> omega

def complementPath (w : ℕ) (t : Fin (2*(43-w))) : Ports := translate (w : Fin 43) (path (43-w) t)

private theorem complement_bounds (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) (t : Fin (2*(43-w))) :
    if (complementPath w t).2 then w ≤ (complementPath w t).1.val
    else (complementPath w t).1.val = 0 ∨ w < (complementPath w t).1.val := by
  have h := path_bounds (43-w) (by omega) (by omega) t
  have hx := (path (43-w) t).1.isLt
  have ha : (w : Fin 43).val = w := by simp [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : w<43)]
  change if (path (43-w) t).2 then w ≤ ((path (43-w) t).1+(w : Fin 43)).val
    else ((path (43-w) t).1+(w : Fin 43)).val = 0 ∨ w < ((path (43-w) t).1+(w : Fin 43)).val
  rw [Fin.val_add,ha]
  by_cases hd : (path (43-w) t).2 = true
  · simp only [hd,ite_true] at h ⊢; omega
  · have hd0 : (path (43-w) t).2 = false := Bool.eq_false_iff.mpr hd
    simp only [hd0,Bool.false_eq_true,ite_false] at h ⊢
    omega

private theorem paths_disjoint (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42)
    (i : Fin (2*w)) (j : Fin (2*(43-w))) : path w i ≠ complementPath w j := by
  intro he
  have hl := path_bounds w hw hw42 i
  have hr := complement_bounds w hw hw42 j
  rw [← he] at hr
  by_cases hd : (path w i).2 = true
  · simp only [hd,ite_true] at hl hr; omega
  · have hd0 : (path w i).2 = false := Bool.eq_false_iff.mpr hd
    simp only [hd0,Bool.false_eq_true,ite_false] at hl hr
    omega

def bothPaths (w : ℕ) : Fin (2*w) ⊕ Fin (2*(43-w)) → Ports := Sum.elim (path w) (complementPath w)

private theorem both_injective (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) : Function.Injective (bothPaths w) := by
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (path_injective w hw hw42 he)
  · exact False.elim (paths_disjoint w hw hw42 i j he)
  · exact False.elim (paths_disjoint w hw hw42 j i he.symm)
  · apply congrArg Sum.inr
    apply path_injective (43-w) (by omega) (by omega)
    exact (translate (w : Fin 43)).injective he

def bothChart (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) :
    (Fin (2*w) ⊕ Fin (2*(43-w))) ≃ Ports :=
  Equiv.ofBijective (bothPaths w) ((Fintype.bijective_iff_injective_and_card (bothPaths w)).mpr
    ⟨both_injective w hw hw42,by simp [Ports]; omega⟩)

private theorem both_step (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42)
    (t : Fin (2*w) ⊕ Fin (2*(43-w))) :
    (step (arcMarkers w)).symm (bothPaths w t) =
      bothPaths w ((Equiv.sumCongr (finRotate (2*w)) (finRotate (2*(43-w)))) t) := by
  cases t with
  | inl t => exact path_step w hw (by omega) t
  | inr t =>
    change (step (arcMarkers w)).symm (translate (w : Fin 43) (path (43-w) t)) = _
    rw [translate_inverse_step w hw hw42,path_step (43-w) (by omega) (by omega)]
    rfl

/-- The full two-wall operator is a direct sum of two cycles, not a single 2w-cycle. -/
theorem two_wall_conjugacy (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) :
    Matrix.reindex (bothChart w hw hw42).symm (bothChart w hw hw42).symm (walk (arcMarkers w)) =
      Equiv.Perm.permMatrix ℂ (Equiv.sumCongr (finRotate (2*w)) (finRotate (2*(43-w)))) := by
  ext i j
  simp [walk,Matrix.reindex_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,
    bothChart,both_step w hw hw42,(both_injective w hw hw42).eq_iff]

private theorem one_spectrum_cycle : spectrum ℂ oneWall = spectrum ℂ (cycleMatrix 86) := by
  have h := AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ oneChart.symm) oneWall
  change spectrum ℂ (Matrix.reindex oneChart.symm oneChart.symm oneWall) = _ at h
  rw [one_conjugacy] at h
  exact h.symm

/-- All 86 roots, including the zero-phase uniform mode. -/
theorem one_spectrum (z : ℂ) : z ∈ spectrum ℂ oneWall ↔ ∃ k : Fin 86, z = modeValue 86 k := by
  rw [one_spectrum_cycle,cycle_phases]

theorem oneWall_unitary : oneWall ∈ unitary (Matrix Ports Ports ℂ) := walk_unitary _

theorem arc_unitary (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) :
    arcWalk w ∈ unitary (Matrix (Fin (2*w)) (Fin (2*w)) ℂ) := by
  rw [arc_conjugacy w hw hw42]
  exact E8Action.CarrierResponse.perm_unitary _

theorem arc_spectrum (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) (z : ℂ) :
    z ∈ spectrum ℂ (arcWalk w) ↔ ∃ k : Fin (2*w), z = modeValue (2*w) k := by
  have : NeZero (2*w) := ⟨by omega⟩
  rw [arc_conjugacy w hw hw42,cycle_phases]

/-- Directly read from the proved cycle eigenphases. -/
def gap (w : ℕ) : ℝ := 2*Real.pi/(2*(w : ℝ))

def periodPhase (w : ℕ) : ℝ := 43*gap w

theorem gap_eq (w : ℕ) (hw : 0 < w) : gap w = Real.pi/(w : ℝ) := by
  have h : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  unfold gap
  field_simp

/-- The first nonzero principal phase, not selection of a physical eigenmode. -/
theorem one_gap_is_smallest :
    0 < gap 43 ∧ gap 43 ≤ Real.pi ∧
    Complex.exp ((gap 43 : ℂ)*Complex.I) ∈ spectrum ℂ oneWall ∧
    ∀ theta : ℝ, theta ≠ 0 →
      Complex.exp ((theta : ℂ)*Complex.I) ∈ spectrum ℂ oneWall → gap 43 ≤ |theta| := by
  have h := cycle_gap_attained 86 (by norm_num)
  have hg : gap 43 = 2*Real.pi/86 := by norm_num [gap]
  rw [hg]
  refine ⟨h.1,h.2.1,?_,?_⟩
  · rw [one_spectrum_cycle]
    exact h.2.2
  · intro theta ht he
    rw [one_spectrum_cycle] at he
    exact cycle_phase_lower 86 theta ht he

theorem one_period_phase : periodPhase 43 = Real.pi := by
  rw [periodPhase,gap_eq 43 (by norm_num)]
  ring

/-- This is also the existing centred principal-rest-phase reading. -/
theorem one_principal_rest_phase :
    43*E8Action.TwoStreamDispersion.restPhase (gap 43) = Real.pi := by
  rw [E8Action.TwoStreamDispersion.rest_phase_eq _ one_gap_is_smallest.1.le one_gap_is_smallest.2.1]
  exact one_period_phase

theorem classical_one_average :
    average (nativeReversals (explicitRule 0 false) mirror43 86) 86 = 1 :=
  (one_static_marker false).2.2.2.1

/-- Fundamental nonzero mode: pi radians of period phase per unit classical turn workload. -/
theorem one_turn_to_phase : periodPhase 43 = Real.pi *
    (average (nativeReversals (explicitRule 0 false) mirror43 86) 86 : ℝ) := by
  rw [classical_one_average,one_period_phase]
  simp

theorem phase_is_not_turn_count : periodPhase 43 ≠
    (average (nativeReversals (explicitRule 0 false) mirror43 86) 86 : ℝ) := by
  rw [classical_one_average,one_period_phase]
  norm_num
  linarith [Real.pi_gt_three]

/-- The wall event has probability one, outside the local Kac p<1/2 domain. -/
theorem wall_kac_hypothesis_fails :
    (turnCount (explicitRule 0 false) mirror43 : ℝ) = 1 ∧
    ¬ (turnCount (explicitRule 0 false) mirror43 : ℝ) < 1/2 := by
  have h : turnCount (explicitRule 0 false) mirror43 = 1 := by decide +kernel
  rw [h]
  norm_num

/-- Spatial averaging has the numeric Kac hypotheses, but defines a different homogeneous account. -/
theorem averaged_kac_bounds :
    0 ≤ (1/43 : ℝ) ∧ (1/43 : ℝ) < 1/2 ∧
    1 ≤ 43*E8Action.RestPhaseBridge.centeredRate (1/43) ∧
    43*E8Action.RestPhaseBridge.centeredRate (1/43) ≤ 43/41 := by
  have h := E8Action.RestPhaseBridge.frame_kac_error (1/43) (by norm_num) (by norm_num) 43
  rw [E8Action.RestPhaseBridge.mean_event_cost] at h
  norm_num at h ⊢
  constructor <;> linarith

/-- Applying the homogeneous bridge to the averaged rate does not reproduce the wall gap. -/
theorem averaged_kac_disagrees :
    43*E8Action.RestPhaseBridge.centeredRate (1/43) < periodPhase 43 := by
  rw [one_period_phase]
  have h := averaged_kac_bounds.2.2.2
  linarith [Real.pi_gt_three]

/-- The upstream capacityTerm is the canonical line budget. This is a maximum budget,
43 times the fundamental mode's period phase, not its ground-mode value. -/
theorem capacity_comparison :
    E8Substrate.capacityTerm E8Substrate.baseline = 43*periodPhase 43 ∧
    periodPhase 43 < E8Substrate.capacityTerm E8Substrate.baseline := by
  rw [one_period_phase]
  norm_num [E8Substrate.capacityTerm,E8Substrate.baseline]
  constructor <;> linarith [Real.pi_pos]

/-- The wall walk retains a zero-phase mode despite the positive classical turn workload. -/
theorem zero_mode_disagreement :
    (1 : ℂ) ∈ spectrum ℂ oneWall ∧
    average (nativeReversals (explicitRule 0 false) mirror43 86) 86 = 1 := by
  refine ⟨?_,classical_one_average⟩
  rw [one_spectrum_cycle,cycle_spectrum]
  simp

theorem arc_gap_is_smallest (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) :
    0 < gap w ∧ gap w ≤ Real.pi ∧
    Complex.exp ((gap w : ℂ)*Complex.I) ∈ spectrum ℂ (arcWalk w) ∧
    ∀ theta : ℝ, theta ≠ 0 →
      Complex.exp ((theta : ℂ)*Complex.I) ∈ spectrum ℂ (arcWalk w) → gap w ≤ |theta| := by
  have : NeZero (2*w) := ⟨by omega⟩
  have h := cycle_gap_attained (2*w) (by omega)
  have heq : 2*Real.pi/((2*w : ℕ) : ℝ) = gap w := by simp [gap]
  rw [heq] at h
  rw [arc_conjugacy w hw hw42]
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  intro theta ht he
  rw [← heq]
  exact cycle_phase_lower (2*w) theta ht he

/-- The pi conversion holds for the whole sharp classical arc family. -/
theorem arc_turn_to_phase (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) :
    periodPhase w = Real.pi *
      (average (nativeReversals (explicitRule 0 false) (arcState w (arcMarkers w) 0) (2*w)) (2*w) : ℝ) := by
  rw [arc_average w (arcMarkers w) false hw (arc_markers_word w hw (by omega))]
  simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  rw [periodPhase,gap_eq w hw]
  ring

/-- In raw phase units the sharp product is pi*Delta; the weaker >=Delta follows since pi>1. -/
theorem phase_workload_width (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) (theta : ℝ)
    (ht : theta ≠ 0) (he : Complex.exp ((theta : ℂ)*Complex.I) ∈ spectrum ℂ (arcWalk w)) :
    Real.pi*43 ≤ (43*|theta|)*(w : ℝ) ∧
    (43 : ℝ) ≤ (43*|theta|)*(w : ℝ) := by
  have h := (arc_gap_is_smallest w hw hw42).2.2.2 theta ht he
  rw [gap_eq w hw] at h
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hmul := (div_le_iff₀ hwr).mp h
  constructor <;> nlinarith [Real.pi_gt_three]

theorem fundamental_phase_width (w : ℕ) (hw : 0 < w) :
    periodPhase w*(w : ℝ) = Real.pi*43 := by
  rw [periodPhase,gap_eq w hw]
  have hwr : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp

private theorem matrix_eigen_iff {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ ∃ v : I → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  rw [← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    exact ⟨v,hv.2,by simpa only [Matrix.toLin'_apply] using hv.apply_eq_smul⟩
  · rintro ⟨v,hv,he⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    exact ⟨Module.End.mem_eigenspace_iff.mpr (by simpa only [Matrix.toLin'_apply] using he),hv⟩

private theorem sum_spectrum {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (a : Equiv.Perm I) (b : Equiv.Perm J) (z : ℂ) :
    z ∈ spectrum ℂ (Equiv.Perm.permMatrix ℂ (Equiv.sumCongr a b)) ↔
      z ∈ spectrum ℂ (a.permMatrix ℂ) ∨ z ∈ spectrum ℂ (b.permMatrix ℂ) := by
  rw [matrix_eigen_iff,matrix_eigen_iff,matrix_eigen_iff]
  constructor
  · rintro ⟨v,hv,he⟩
    rw [Matrix.permMatrix_mulVec] at he
    by_cases hl : (fun i => v (Sum.inl i)) = 0
    · right
      refine ⟨fun j => v (Sum.inr j),?_,?_⟩
      · intro hr
        apply hv
        funext i
        cases i with
        | inl i => exact congrFun hl i
        | inr j => exact congrFun hr j
      · rw [Matrix.permMatrix_mulVec]
        funext j
        exact congrFun he (Sum.inr j)
    · left
      refine ⟨fun i => v (Sum.inl i),hl,?_⟩
      rw [Matrix.permMatrix_mulVec]
      funext i
      exact congrFun he (Sum.inl i)
  · rintro (⟨v,hv,he⟩ | ⟨v,hv,he⟩)
    · refine ⟨Sum.elim v (fun _ => 0),?_,?_⟩
      · intro h
        apply hv
        funext i
        exact congrFun h (Sum.inl i)
      · rw [Matrix.permMatrix_mulVec] at he ⊢
        funext i
        cases i with
        | inl i => exact congrFun he i
        | inr j => simp
    · refine ⟨Sum.elim (fun _ => 0) v,?_,?_⟩
      · intro h
        apply hv
        funext j
        exact congrFun h (Sum.inr j)
      · rw [Matrix.permMatrix_mulVec] at he ⊢
        funext i
        cases i with
        | inl i => simp
        | inr j => exact congrFun he j

/-- Exact spectrum of the full two-wall operator: both arcs, with their separate spacings. -/
theorem two_wall_spectrum (w : ℕ) (hw : 0 < w) (hw42 : w ≤ 42) (z : ℂ) :
    z ∈ spectrum ℂ (walk (arcMarkers w)) ↔
      (∃ k : Fin (2*w), z = modeValue (2*w) k) ∨
      (∃ k : Fin (2*(43-w)), z = modeValue (2*(43-w)) k) := by
  have : NeZero (2*w) := ⟨by omega⟩
  have : NeZero (2*(43-w)) := ⟨by omega⟩
  have h := AlgEquiv.spectrum_eq
    (Matrix.reindexAlgEquiv ℂ ℂ (bothChart w hw hw42).symm) (walk (arcMarkers w))
  change spectrum ℂ (Matrix.reindex (bothChart w hw hw42).symm (bothChart w hw hw42).symm
    (walk (arcMarkers w))) = _ at h
  rw [two_wall_conjugacy w hw hw42] at h
  rw [← h,sum_spectrum]
  change (z ∈ spectrum ℂ (cycleMatrix (2*w)) ∨ z ∈ spectrum ℂ (cycleMatrix (2*(43-w)))) ↔ _
  rw [cycle_phases,cycle_phases]

end ParticleSubstrate.WallRestPhase
