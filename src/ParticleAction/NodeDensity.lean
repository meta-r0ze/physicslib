import ParticleAction.DensityGrain
import ParticleAction.NodeLaws
import PersistenceMechanics.Execution.StationaryParts

/-!
# A local scalar-service induced node

Each service supplies one class amplitude, evolving by its own unit phase. The derived
three-class update is diagonal. This is a valid restricted family, not a claim that arbitrary
independent qutrit services or mixing passages have this assembly. The physical read model,
local primitive work and its identification remain visible inputs.
-/
noncomputable section
namespace ParticleAction.NodeDensity
open Matrix PersistenceMechanics PersistenceMechanics.Execution
open CompositeExecution ReversibleEncoding DensityGrain PillarNecessity

variable {E : Type} [NormedAddCommGroup E] {P Q : Type}

def amplitudes (part : Fin 3 → AdmittedExecution E P)
    (amp : ∀ i, (part i).Sub → ℂ) (s : JointState part) : Fin 3 → ℂ := fun i => amp i (s i)

def raw (part : Fin 3 → AdmittedExecution E P) (amp : ∀ i, (part i).Sub → ℂ) :=
  fun s => density (amplitudes part amp s)

abbrev Observed (part : Fin 3 → AdmittedExecution E P) (amp : ∀ i, (part i).Sub → ℂ) :=
  Set.range (raw part amp)

def coarse (part : Fin 3 → AdmittedExecution E P) (amp : ∀ i, (part i).Sub → ℂ)
    (s : JointState part) : Observed part amp := ⟨raw part amp s, ⟨s,rfl⟩⟩

theorem coarse_onto (part : Fin 3 → AdmittedExecution E P) (amp : ∀ i, (part i).Sub → ℂ) :
    Function.Surjective (coarse part amp) := by
  rintro ⟨ρ,⟨s,hs⟩⟩
  exact ⟨s,Subtype.ext hs⟩

theorem raw_step (part : Fin 3 → AdmittedExecution E P) (amp : ∀ i, (part i).Sub → ℂ)
    (phase : Fin 3 → ℂ) (hlocal : ∀ i x, amp i ((part i).tick x) = phase i * amp i x)
    (s : JointState part) :
    raw part amp (jointTick part s) = conjugateStep (Matrix.diagonal phase) (raw part amp s) := by
  have h : amplitudes part amp (jointTick part s) = Matrix.diagonal phase *ᵥ amplitudes part amp s := by
    funext i
    simp [amplitudes, jointTick, hlocal, Matrix.mulVec_diagonal]
  unfold raw
  rw [h, density_update]

theorem local_lumpable (part : Fin 3 → AdmittedExecution E P) (amp : ∀ i, (part i).Sub → ℂ)
    (phase : Fin 3 → ℂ) (hlocal : ∀ i x, amp i ((part i).tick x) = phase i * amp i x) :
    Lumpable (jointTick part) (coarse part amp) := by
  intro x y h
  apply Subtype.ext
  change raw part amp (jointTick part x) = raw part amp (jointTick part y)
  rw [raw_step part amp phase hlocal, raw_step part amp phase hlocal]
  exact congrArg (conjugateStep (Matrix.diagonal phase)) (congrArg Subtype.val h)

theorem diagonal_unitary (phase : Fin 3 → ℂ) (hu : ∀ i, star (phase i) * phase i = 1) :
    Matrix.diagonal phase ∈ unitary (Matrix (Fin 3) (Fin 3) ℂ) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (Matrix.diagonal phase)ᴴ * Matrix.diagonal phase = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have h : (fun i => star (phase i) * phase i) = (fun _ => (1 : ℂ)) := funext hu
  calc
    _ = Matrix.diagonal (fun _ : Fin 3 => (1 : ℂ)) := congrArg Matrix.diagonal h
    _ = 1 := Matrix.diagonal_one

theorem fixed_reference (phase : Fin 3 → ℂ) (hu : ∀ i, star (phase i) * phase i = 1)
    (r : Fin 3) (hr : phase r = 1) : NodeLaws.OneClassNode (Matrix.diagonal phase) r := by
  refine ⟨diagonal_unitary phase hu, ?_⟩
  rw [Matrix.mulVec_single_one]
  funext i
  by_cases h : i = r
  · subst i; simp [Matrix.diagonal, hr]
  · simp [Matrix.diagonal, h]

/-- With one reference fixed throughout the admitted family, its relative phase against
its complement is invisible to every future Born probe. This grain is smaller than rho. -/
def referenceGrain (r : Fin 3) (v : Fin 3 → ℂ) :=
  (Complex.normSq (v r), density (fun j : Fin 2 => v (r.succAbove j)))

theorem reference_amplitude (U : Matrix (Fin 3) (Fin 3) ℂ) (r : Fin 3)
    (h : NodeLaws.OneClassNode U r) (v : Fin 3 → ℂ) : (U *ᵥ v) r = v r := by
  have hr := (NodeLaws.one_class_node U r h).2.1
  simp [Matrix.mulVec, dotProduct, hr]

theorem complement_update (U : Matrix (Fin 3) (Fin 3) ℂ) (r : Fin 3)
    (h : NodeLaws.OneClassNode U r) (v : Fin 3 → ℂ) :
    (fun j : Fin 2 => (U *ᵥ v) (r.succAbove j)) =
      NodeLaws.referenceBlock U r *ᵥ (fun j : Fin 2 => v (r.succAbove j)) := by
  have hc := (NodeLaws.one_class_node U r h).1
  funext j
  change (∑ k, U (r.succAbove j) k * v k) = _
  rw [Fin.sum_univ_succAbove _ r]
  simp [hc, Fin.succAbove_ne, NodeLaws.referenceBlock, Matrix.mulVec, dotProduct]

theorem referenceGrain_lumpable (U : Matrix (Fin 3) (Fin 3) ℂ) (r : Fin 3)
    (h : NodeLaws.OneClassNode U r) : Lumpable (fun v => U *ᵥ v) (referenceGrain r) := by
  intro v w heq
  change referenceGrain r (U *ᵥ v) = referenceGrain r (U *ᵥ w)
  apply Prod.ext
  · change Complex.normSq ((U *ᵥ v) r) = Complex.normSq ((U *ᵥ w) r)
    rw [reference_amplitude U r h, reference_amplitude U r h]
    exact congrArg Prod.fst heq
  · change density (fun j : Fin 2 => (U *ᵥ v) (r.succAbove j)) =
      density (fun j : Fin 2 => (U *ᵥ w) (r.succAbove j))
    rw [complement_update U r h, complement_update U r h, density_update, density_update]
    exact congrArg (conjugateStep (NodeLaws.referenceBlock U r)) (congrArg Prod.snd heq)

/-- An actual stationary reference amplitude and its own reserve/clock state. -/
def referenceRealization (r : Fin 3) : StationaryRealization NodeLaws.reference :=
  StationaryRealization.frozen NodeLaws.reference ((Pi.single r (1 : ℂ) : Fin 3 → ℂ))

theorem reference_tick_fixed (r : Fin 3) (x : (referenceRealization r).Sub) :
    ((referenceRealization r).tick x).2 = x.2 := rfl

/-- The first specialized ofCoarse path: scalar local services, a proved density quotient,
and the canonical stationary attachment. No generator is chosen. The remaining physical
read model/trace is supplied, not inferred from unitarity. Its demand must read local work. -/
def node (part : Fin 3 → AdmittedExecution E P) (amp : ∀ i, (part i).Sub → ℂ)
    (phase : Fin 3 → ℂ) (_hu : ∀ i, star (phase i)*phase i=1)
    (hlocal : ∀ i x, amp i ((part i).tick x)=phase i*amp i x)
    (r : Fin 3) (_hr : phase r = 1)
    (binding : Q) (interface : Interface 3 (ZMod 3))
    (read : Observed part amp → State E) (model : Model E P)
    (htrace : ∀ t, model.trace t = read (coarse part amp ((jointTick part)^[t] (jointStart part)))) :
    WithStationaryParts E P Q 3 1 (ZMod 3) :=
  NodeLaws.withReference (ofCoarse part binding interface (coarse part amp) (coarse_onto part amp)
    (local_lumpable part amp phase hlocal) read model htrace)

theorem node_linked (part : Fin 3 → AdmittedExecution E P) (amp : ∀ i, (part i).Sub → ℂ)
    (phase : Fin 3 → ℂ) (hu : ∀ i, star (phase i)*phase i=1)
    (hlocal : ∀ i x, amp i ((part i).tick x)=phase i*amp i x)
    (r : Fin 3) (hr : phase r = 1)
    (binding : Q) (interface : Interface 3 (ZMod 3))
    (read : Observed part amp → State E) (model : Model E P)
    (htrace : ∀ t, model.trace t = read (coarse part amp ((jointTick part)^[t] (jointStart part)))) :
    (node part amp phase hu hlocal r hr binding interface read model htrace).host.WholeLinked :=
  ofCoarse_linked part binding interface (coarse part amp) (coarse_onto part amp)
    (local_lumpable part amp phase hlocal) read model htrace

/-- Joining the physical stationary substrate preserves the host's derived whole: the
reference evolves locally and is not read by another part. The whole observes the services. -/
theorem attach_reference_linked (host : CompositeExecution E P Q 3 (ZMod 3))
    (h : host.WholeLinked) (r : Fin 3) :
    let c := NodeLaws.withReference host
    let realize : ∀ i, StationaryRealization (c.stationary i) := fun _ => referenceRealization r
    ∃ q : c.JointState realize → host.whole.Sub,
      Function.Surjective q ∧ q (c.jointStart realize) = host.whole.start ∧
      ∀ x, host.whole.tick (q x) = q (c.jointTick realize x) := by
  obtain ⟨q, honto, hstart, hstep⟩ := h
  refine ⟨fun x => q x.1, ?_, hstart, fun x => hstep x.1⟩
  intro y
  obtain ⟨x,hx⟩ := honto y
  exact ⟨(x,fun _ => (referenceRealization r).start),hx⟩
end ParticleAction.NodeDensity
