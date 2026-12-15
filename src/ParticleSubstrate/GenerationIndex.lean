import ParticleSubstrate.GenerationClock
import ParticleSubstrate.WilsonRoots
import E8Action.GenerationWalls
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Generation-index constraints and Wilson-root rate diagnostics

Carrier class c, omitted packet class o, and aligned address key are separate
indices. In ParticleAction's placement order g, o=g-1 and the key is E8Substrate.Generation.key g.
The native-class internal-key map is key(c+1), so the omitted class has the
packet key; an occupied component does not. A carrier lies in two packets
(GenerationEncoding.fibre_card). Bijections of three-element index sets do
not identify these different state inventories.

ParticleAction's existing placement, carrier and charge theorems are packaged downstream
in ParticleAction.GenerationIndexBridge; ParticleSubstrate imports no later paper.
The tests here use the supplied address/class sector and the actual spin
matrices. ReferenceFixed is an inventory support test: the reference internal
class key is not silently identified with the key of an occupied joint packet. They do not admit a new tensor-product physical mode or identify
ReferenceDetuning's spin vector with a carrier/address preparation.

C1 asks for three values. C2 has two readings which must be kept explicit:
all ordered root factors conserve the tested labels; the full tick preserves
a label exactly when its on-site coin does. C3 asks whether the on-site wall
hop changes the label on its nonzero matrix support. C4 asks for one fixed
label on the supplied second-wall reference, using the existing reference
class 0 and reference internal key (1,0), not an arbitrary address choice.

Key-only and class-only candidates fail C3. Both balanced wall/class incidence
conventions satisfy the root-only four support tests, and are related by
wall-name exchange. C4 fixes label 1 in one convention and 2 in the other;
it does not specify which number must be the reference. For every supplied full tick the two incidence readouts pass or fail
conservation together, so no particular tick phase can select just one.
The full Hamiltonian instead conserves only the key/class readouts: both incidence readouts mix
under the actual hop. Thus neither reading yields a unique surviving index.
The conditional Economy-mode identification is not made. No charge or
reference-background identity follows from these index constraints.

Rates remain real inputs. All nonzero corners are gapped exactly when B,
B+2a2 and B+4a2 are nonzero, where B=a0+a1. On B>=0,a2>=0 this reduces to
B>0. Reversal symmetry is precisely a0=a1; unit speed is the existing
2B+4sqrt(2)a2=1. None is an unproved choice of rates.

The exact third sine and fourth cosine derivatives certify the root moment
jets. Dirac cubic isotropy requires sqrt(2)a2=B, while Wilson scalar quartic
isotropy requires 2a2=B. Under reversal these are a2=sqrt(2)a0 and a2=a0.
They agree only at zero B,a2 and hence cannot both hold at unit speed.
This is not a no-go for leading light-branch isotropy: at the Wilson point
the light mass term is order eight on every ray, so its fourth-order jet is
the squared Dirac jet. A nonnegative unit-speed algebraic witness has
(a0,a1,a2)=(1/12,1/12,sqrt(2)/12). This is a conditional witness, not a
physical-rate selection. Away from the Wilson point the nonradial quartic
condition includes the derivative of the squared light gap, stated by
light_jet_isotropy_iff; no detuning is selected to cancel it. These are additive
Hamiltonian-symbol jets, not phases of an arbitrary ordered unitary tick.
-/


noncomputable section
namespace ParticleSubstrate.GenerationIndex
open Matrix E8Action ConcreteFermion
open ParticleSubstrate.ClockSymmetry

/-- The placed packet omits native class g-1. This is a map of index sets. -/

theorem index_table : ∀ g : Fin 3,
    (E8Substrate.Generation.key g).val=(![(0,1),(1,0),(1,1)] : Fin 3 → E8Substrate.Glue) g ∧
    E8Substrate.Generation.omittedIndex g=(![2,0,1] : Fin 3 → Fin 3) g ∧
    GenerationEncoding.occupiedClasses (E8Substrate.Generation.omittedIndex g)=
      (![({0,1}:Finset (Fin 3)),{1,2},{0,2}] : Fin 3 → Finset (Fin 3)) g ∧
    E8Substrate.Generation.packetToKey (E8Substrate.Generation.omittedIndex g)=E8Substrate.Generation.key g := by decide +kernel

theorem index_bijections : Function.Bijective E8Substrate.Generation.omittedIndex ∧ Function.Bijective E8Substrate.Generation.packetToKey := by
  decide +kernel

/-- An occupied component has a different class from the packet's omitted class. -/
theorem occupied_key_ne_packet (g c : Fin 3) (h : c≠E8Substrate.Generation.omittedIndex g) :
    E8Substrate.Generation.packetToKey c≠E8Substrate.Generation.key g := by
  intro he
  exact h (index_bijections.2.1 (he.trans (index_table g).2.2.2.symm))

/-- Index-set bijections do not identify a carrier with a packet: its fibre has two modes. -/
theorem carrier_has_two_packets (u : GenerationEncoding.Native) :
    Fintype.card {m : GenerationEncoding.Mode // GenerationEncoding.forget m=u}=2 :=
  GenerationEncoding.fibre_card u

/-- First outer wall is true, the reference's second outer wall is false. -/
def wall : Sites → Bool := Sum.elim (fun _ => true) (fun _ => false)

/-- The two balanced conventions, related by exchanging wall names. -/
def incidence (reverse : Bool) (b : Bool) (c : Fin 3) : Fin 3 :=
  GenerationWalls.omitted (Bool.xor reverse b) c

/-- 0: address key; 1: carrier class; 2,3: balanced wall/class incidence.
The address and class coordinates are supplied independently; no physical
intertwiner between the inventories is asserted by this support test. -/
def readout (candidate : Fin 4) (key c : Fin 3) (s : Sites) : Fin 3 :=
  if candidate=0 then key else if candidate=1 then c else incidence (decide (candidate=3)) (wall s) c

def Three (f : Fin 3 → Fin 3 → Sites → Fin 3) : Prop :=
  ∀ g, ∃ key c s, f key c s=g

/-- Conservation is tested on matrix support, in each supplied address/class sector. -/
def Preserves (f : Fin 3 → Fin 3 → Sites → Fin 3) (A : Matrix Sites Sites ℂ) : Prop :=
  ∀ key c i j, f key c i ≠ f key c j → A i j=0

def RootConserved (candidate : Fin 4) : Prop :=
  ∀ r, Preserves (readout candidate) (WilsonRoots.link r)

def hop : Matrix Sites Sites ℂ := DomainWallSpectrum.H 0 beta gamma 0

def ChangesHop (candidate : Fin 4) : Prop := ¬Preserves (readout candidate) hop

/-- Fixed-label test using the existing reference key (1,0), native class 0,
and ReferenceDetuning's second-wall spin state. The downstream bridge checks
these three separate pieces of inventory; it does not admit their tensor product. -/
def ReferenceFixed (candidate : Fin 4) : Prop :=
  ∃ g, ∀ (r : Fin 2 → ℂ) s,
    ChiralityConvention.physicalBackground r s ≠ 0 → readout candidate 1 0 s=g

theorem three_values : ∀ c : Fin 4, Three (readout c) := by
  unfold Three readout incidence
  decide +kernel

theorem roots_preserve_all (candidate : Fin 4) : RootConserved candidate := by
  intro r key c i j h
  fin_cases candidate <;> rcases i with i|i <;> rcases j with j|j <;>
    simp_all [readout,wall,WilsonRoots.link]


private theorem preserves_one (f : Fin 3 → Fin 3 → Sites → Fin 3) : Preserves f 1 := by
  intro key c i j h
  have hij : i≠j := by intro he; subst j; exact h rfl
  simp [hij]

private theorem preserves_add {f : Fin 3 → Fin 3 → Sites → Fin 3} {A B : Matrix Sites Sites ℂ}
    (hA : Preserves f A) (hB : Preserves f B) : Preserves f (A+B) := by
  intro key c i j h
  simp [hA key c i j h,hB key c i j h]

private theorem preserves_smul {f : Fin 3 → Fin 3 → Sites → Fin 3} {A : Matrix Sites Sites ℂ}
    (z : ℂ) (hA : Preserves f A) : Preserves f (z • A) := by
  intro key c i j h
  simp [hA key c i j h]

private theorem preserves_mul {f : Fin 3 → Fin 3 → Sites → Fin 3} {A B : Matrix Sites Sites ℂ}
    (hA : Preserves f A) (hB : Preserves f B) : Preserves f (A*B) := by
  intro key c i j h
  simp only [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases he : f key c i=f key c l
  · rw [hB key c l j (fun hh => h (he.trans hh)),mul_zero]
  · rw [hA key c i l he,zero_mul]

private theorem preserves_adjoint {f : Fin 3 → Fin 3 → Sites → Fin 3} {A : Matrix Sites Sites ℂ}
    (hA : Preserves f A) : Preserves f Aᴴ := by
  intro key c i j h
  simp [Matrix.conjTranspose_apply,hA key c j i (Ne.symm h)]

/-- C2 holds for the complete ordered root tick with an identity coin, not
only for its link entries. The independent class-sector reading still needs
its native-mode intertwiner before being called a physical label. -/
theorem kinetic_tick_preserves (candidate : Fin 4)
    (phase : SpinRootFamily.Root → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : SpinRootFamily.Root → ℝ) (t : ℝ) :
    Preserves (readout candidate)
      (SpinRootFamily.symbol WilsonRoots.family phase hp rate (fun _ => 1) t) := by
  let N := fun r => RootLinkSymbol.hop (WilsonRoots.family.link r)
    (WilsonRoots.family.nilpotent r) (WilsonRoots.family.support_projector r) (phase r) (hp r)
  have hm r : Preserves (readout candidate) (N r).matrix :=
    preserves_add (preserves_smul _ (roots_preserve_all candidate r))
      (preserves_smul _ (preserves_adjoint (roots_preserve_all candidate r)))
  have hr r u : Preserves (readout candidate) (AlignedWalk.rotate (N r) u) := by
    exact preserves_add (preserves_add (preserves_smul _ (preserves_mul (hm r) (hm r)))
      (preserves_smul _ (hm r))) (by
        simpa [sub_eq_add_neg] using preserves_add (preserves_one _) (preserves_smul (-1) (preserves_mul (hm r) (hm r))))
  have hw (rs : List SpinRootFamily.Root) (u : ℝ) :
      Preserves (readout candidate) (AlignedWalk.word N rate rs u) := by
    induction rs with
    | nil => exact preserves_one _
    | cons r rs ih => exact preserves_mul (hr r _) ih
  exact preserves_mul (preserves_mul (hw _ _) (preserves_one _)) (hw _ _)


/-- Root factors cannot restore conservation lost in the supplied on-site coin.
This is an exact ordered-tick statement at arbitrary momentum and rates. -/
theorem full_tick_preserves_iff_coin (candidate : Fin 4)
    (phase : SpinRootFamily.Root → ℂ) (hp : ∀ r, phase r*star (phase r)=1)
    (rate : SpinRootFamily.Root → ℝ) (coin : ℝ → Matrix Sites Sites ℂ) (t : ℝ) :
    Preserves (readout candidate)
      (SpinRootFamily.symbol WilsonRoots.family phase hp rate coin t) ↔
      Preserves (readout candidate) (coin t) := by
  let N := fun r => RootLinkSymbol.hop (WilsonRoots.family.link r)
    (WilsonRoots.family.nilpotent r) (WilsonRoots.family.support_projector r) (phase r) (hp r)
  have hm r : Preserves (readout candidate) (N r).matrix :=
    preserves_add (preserves_smul _ (roots_preserve_all candidate r))
      (preserves_smul _ (preserves_adjoint (roots_preserve_all candidate r)))
  have hr r u : Preserves (readout candidate) (AlignedWalk.rotate (N r) u) := by
    exact preserves_add (preserves_add (preserves_smul _ (preserves_mul (hm r) (hm r)))
      (preserves_smul _ (hm r))) (by
        simpa [sub_eq_add_neg] using preserves_add (preserves_one _) (preserves_smul (-1) (preserves_mul (hm r) (hm r))))
  have hw (rs : List SpinRootFamily.Root) (u : ℝ) :
      Preserves (readout candidate) (AlignedWalk.word N rate rs u) := by
    induction rs with
    | nil => exact preserves_one _
    | cons r rs ih => exact preserves_mul (hr r _) ih
  let U := AlignedWalk.word N rate AlignedRootWalk.order (t/2)
  let V := AlignedWalk.word N rate AlignedRootWalk.order.reverse (t/2)
  have hU : Preserves (readout candidate) U := hw _ _
  have hV : Preserves (readout candidate) V := hw _ _
  have hu : Uᴴ*U=1 := (AlignedWalk.word_unitary N rate _ _).1
  have hv : V*Vᴴ=1 := (AlignedWalk.word_unitary N rate _ _).2
  change Preserves (readout candidate) (U*coin t*V) ↔ _
  constructor
  · intro h
    have h' := preserves_mul (preserves_mul (preserves_adjoint hU) h) (preserves_adjoint hV)
    have he : Uᴴ*(U*coin t*V)*Vᴴ=coin t := by
      calc
        _ = (Uᴴ*U)*coin t*(V*Vᴴ) := by noncomm_ring
        _ = coin t := by rw [hu,hv]; simp
    rw [he] at h'
    exact h'
  · intro h
    exact preserves_mul (preserves_mul hU h) hV

private theorem hop_entry : hop (.inl 2) (.inr 0)= -1 := by
  norm_num [hop,DomainWallSpectrum.H,DomainWallSpectrum.hop,DomainWallSpectrum.plus,
    beta,gamma,mul_apply,vecMul,dotProduct,Fin.sum_univ_four]

theorem changes_hop_iff (candidate : Fin 4) : ChangesHop candidate ↔ candidate=2 ∨ candidate=3 := by
  fin_cases candidate
  · simp [ChangesHop,Preserves,readout]
  · simp [ChangesHop,Preserves,readout]
  · constructor
    · intro _; simp
    · intro _ h
      have hz := h 0 0 (.inl 2) (.inr 0) (by decide +kernel)
      rw [hop_entry] at hz
      norm_num at hz
  · constructor
    · intro _; simp
    · intro _ h
      have hz := h 0 0 (.inl 2) (.inr 0) (by decide +kernel)
      rw [hop_entry] at hz
      norm_num at hz

theorem reference_fixed_all (candidate : Fin 4) : ReferenceFixed candidate := by
  refine ⟨readout candidate 1 0 (.inr 0), ?_⟩
  intro r s hs
  rcases s with i|i
  · have hz : ChiralityConvention.physicalBackground r (.inl i)=0 := by
      rw [ReferenceDetuning.physical_form]; rfl
    exact False.elim (hs hz)
  · rfl

theorem reference_labels : readout 0 1 0 (.inr 0)=1 ∧ readout 1 1 0 (.inr 0)=0 ∧
    readout 2 1 0 (.inr 0)=1 ∧ readout 3 1 0 (.inr 0)=2 := by decide +kernel

def RootSurvivor (c : Fin 4) : Prop :=
  Three (readout c) ∧ RootConserved c ∧ ChangesHop c ∧ ReferenceFixed c

theorem root_survivors (c : Fin 4) : RootSurvivor c ↔ c=2 ∨ c=3 := by
  simp only [RootSurvivor,three_values,roots_preserve_all,reference_fixed_all,true_and,and_true,
    changes_hop_iff]

theorem no_unique_root_survivor : ¬∃! c, RootSurvivor c := by
  rintro ⟨c,h,hunique⟩
  have h2 := hunique 2 ((root_survivors 2).mpr (Or.inl rfl))
  have h3 := hunique 3 ((root_survivors 3).mpr (Or.inr rfl))
  exact (by decide +kernel : (2 : Fin 4)≠3) (h2.trans h3.symm)

/-- Either balanced convention partitions each class sector into the same two
outer-wall supports. Any matrix therefore preserves both readouts or neither. -/
theorem balanced_preservation_iff (A : Matrix Sites Sites ℂ) :
    Preserves (readout 2) A ↔ Preserves (readout 3) A := by
  have h : ∀ (key c : Fin 3) (i j : Sites),
      readout 2 key c i ≠ readout 2 key c j ↔ readout 3 key c i ≠ readout 3 key c j := by
    unfold readout incidence wall
    decide +kernel
  unfold Preserves
  constructor <;> intro hA key c i j hij
  · exact hA key c i j ((h key c i j).mpr hij)
  · exact hA key c i j ((h key c i j).mp hij)

/-- An exact tick can alias a nontrivial generator. No phase is chosen here:
the no-unique-selection statement holds for every supplied tick matrix. -/
def TickSurvivor (A : Matrix Sites Sites ℂ) (c : Fin 4) : Prop :=
  Three (readout c) ∧ Preserves (readout c) A ∧ ChangesHop c ∧ ReferenceFixed c

theorem tick_survivors (A : Matrix Sites Sites ℂ) (c : Fin 4) :
    TickSurvivor A c ↔ (c=2 ∨ c=3) ∧ Preserves (readout 2) A := by
  fin_cases c <;>
    simp [TickSurvivor,three_values,reference_fixed_all,changes_hop_iff,balanced_preservation_iff]

theorem no_unique_tick_survivor (A : Matrix Sites Sites ℂ) : ¬∃! c, TickSurvivor A c := by
  rintro ⟨c,hc,hu⟩
  have hp := ((tick_survivors A c).mp hc).2
  have h2 := hu 2 ((tick_survivors A 2).mpr ⟨Or.inl rfl,hp⟩)
  have h3 := hu 3 ((tick_survivors A 3).mpr ⟨Or.inr rfl,hp⟩)
  exact (by decide +kernel : (2 : Fin 4)≠3) (h2.trans h3.symm)

theorem wall_exchange_symmetry (key c : Fin 3) (s : Sites) :
    readout 3 key c s=readout 2 key c (Sum.swap s) := by
  rcases s with i|i <;> rfl

theorem balanced_choices (p : GenerationWalls.Incidence → Bool) :
    GenerationWalls.Balanced p ↔ p=GenerationWalls.policy ∨ p=fun i => !(GenerationWalls.policy i) :=
  GenerationWalls.balanced_classification p


/-- If C2 includes the on-site hop, incidence is not conserved. The actual
Hamiltonian has this off-wall entry for every rate, momentum and detuning. -/
theorem full_hamiltonian_preserves_iff (candidate : Fin 4) (a : Fin 3 → ℝ)
    (m0 : ℝ) (k : Fin 3 → ℝ) :
    Preserves (readout candidate) (WilsonRoots.rootHamiltonian a m0 k) ↔ candidate=0 ∨ candidate=1 := by
  rw [WilsonRoots.root_hamiltonian_eq]
  have he : WilsonRoots.hamiltonian a m0 k (.inl 2) (.inr 0)= -1 := hop_entry
  fin_cases candidate
  · simp [Preserves,readout]
  · simp [Preserves,readout]
  · constructor
    · intro h
      have hz := h 0 0 (.inl 2) (.inr 0) (by decide +kernel)
      rw [he] at hz; norm_num at hz
    · simp
  · constructor
    · intro h
      have hz := h 0 0 (.inl 2) (.inr 0) (by decide +kernel)
      rw [he] at hz; norm_num at hz
    · simp

theorem no_full_survivor (c : Fin 4) (a : Fin 3 → ℝ) (m0 : ℝ) (k : Fin 3 → ℝ) :
    ¬(Preserves (readout c) (WilsonRoots.rootHamiltonian a m0 k) ∧ ChangesHop c) := by
  rw [full_hamiltonian_preserves_iff,changes_hop_iff]
  fin_cases c <;> simp

/-! ## Rate constraints -/
def Axial (a : Fin 3 → ℝ) : ℝ := a 0+a 1

def CornersGapped (a : Fin 3 → ℝ) : Prop :=
  ∀ b, 1≤WilsonRoots.cornerCount b →
    0<DetuningGap.lightGap (WilsonRoots.scalar a (WilsonRoots.corner b)-WilsonRoots.W a)

private theorem gap_pos_iff (d : ℝ) : 0<DetuningGap.lightGap d ↔ d ≠ 0 := by
  have hz := WilsonRoots.massless_iff (fun _ => 0) (-d)
  simp only [WilsonRoots.W,mul_zero,add_zero,zero_sub,neg_neg,neg_eq_zero] at hz
  have hn := (DetuningGap.gap_le d).1
  constructor
  · intro h he; subst d; rw [DetuningGap.light_gap_zero] at h; exact (lt_irrefl _ h)
  · intro h
    have he : DetuningGap.lightGap d ≠ 0 := fun he => h (hz.mp he)
    exact lt_of_le_of_ne hn (Ne.symm he)

private theorem fin3_univ : (Finset.univ : Finset (Fin 3))={0,1,2} := by decide +kernel

private theorem count_le_three (b : Fin 3 → Bool) : WilsonRoots.cornerCount b≤3 := by
  simpa [WilsonRoots.cornerCount] using Finset.card_le_card
    (Finset.filter_subset (fun j : Fin 3 => b j=true) Finset.univ)

theorem corner_gap_exact (a : Fin 3 → ℝ) : CornersGapped a ↔
    Axial a ≠ 0 ∧ Axial a+2*a 2 ≠ 0 ∧ Axial a+4*a 2 ≠ 0 := by
  constructor
  · intro h
    have h1 := (gap_pos_iff _).mp (h (![true,false,false]) (by decide +kernel))
    have h2 := (gap_pos_iff _).mp (h (![true,true,false]) (by decide +kernel))
    have h3 := (gap_pos_iff _).mp (h (fun _ => true) (by decide +kernel))
    rw [(WilsonRoots.corner_values a _).2] at h1 h2 h3
    norm_num [WilsonRoots.cornerCount,fin3_univ,Finset.filter_insert,Finset.filter_singleton] at h1 h2 h3
    dsimp [Axial]
    constructor
    · intro he; apply h3; linarith
    · constructor
      · intro he; apply h2; nlinarith
      · intro he; apply h1; nlinarith
  · rintro ⟨h0,h2,h4⟩ b hb
    apply (gap_pos_iff _).mpr
    rw [(WilsonRoots.corner_values a b).2]
    have hn := count_le_three b
    have ht : WilsonRoots.cornerCount b=1 ∨ WilsonRoots.cornerCount b=2 ∨ WilsonRoots.cornerCount b=3 := by omega
    dsimp [Axial] at h0 h2 h4
    rcases ht with ht|ht|ht <;> rw [ht] <;> norm_num <;> intro he
    · apply h4; nlinarith
    · apply h2; nlinarith
    · apply h0; nlinarith

theorem corner_gap_nonnegative (a : Fin 3 → ℝ) (hB : 0≤Axial a) (hS : 0≤a 2) :
    CornersGapped a ↔ 0<Axial a := by
  rw [corner_gap_exact]
  constructor
  · intro h; exact lt_of_le_of_ne hB (Ne.symm h.1)
  · intro h; exact ⟨ne_of_gt h,ne_of_gt (by linarith),ne_of_gt (by linarith)⟩

theorem signed_rate_counterexample : CornersGapped (![-1,0,0]) ∧ ¬0<Axial (![-1,0,0]) := by
  norm_num [corner_gap_exact,Axial]

theorem reversal_constraint (a : Fin 3 → ℝ) :
    (∀ r, a (AlignedRootWalk.rootKind (SpinRootFamily.negative r))=a (AlignedRootWalk.rootKind r)) ↔ a 0=a 1 :=
  SpinRootFamily.reversal_rates a

theorem unit_speed_constraint (a : Fin 3 → ℝ) : WilsonRoots.velocity a=1 ↔
    2*(a 0+a 1)+4*Real.sqrt 2*a 2=1 := Iff.rfl

end ParticleSubstrate.GenerationIndex
noncomputable section
namespace ParticleSubstrate.GenerationIndex
open Matrix

def normSq (k : Fin 3 → ℝ) := k 0^2+k 1^2+k 2^2
def pure4 (k : Fin 3 → ℝ) := k 0^4+k 1^4+k 2^4
def mixed4 (k : Fin 3 → ℝ) := k 0^2*k 1^2+k 0^2*k 2^2+k 1^2*k 2^2

/-- The fourth cosine coefficient of the complete root stencil. -/
def wilson4 (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) : ℝ :=
  (WilsonRoots.rootData.map fun d => a d.1*(WilsonRoots.datumPhase d k)^4/24).sum

/-- The cubic coefficient of the complete Dirac sine stencil. -/
def dirac3 (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  (WilsonRoots.rootData.map fun d =>
    a d.1*((d.2 j : ℝ)/WilsonRoots.datumLength d)*(WilsonRoots.datumPhase d k)^3/6).sum

theorem wilson4_formula (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) :
    wilson4 a k=((a 0+a 1)/12+a 2/3)*pure4 k+a 2*mixed4 k := by
  norm_num [wilson4,WilsonRoots.rootData,WilsonRoots.datumPhase,Fin.sum_univ_three,pure4,mixed4]
  ring

theorem dirac3_formula (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) (j : Fin 3) :
    dirac3 a k j=WilsonRoots.velocity a/6*k j^3+
      Real.sqrt 2*a 2*k j*(normSq k-k j^2) := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hi : (Real.sqrt 2)⁻¹=Real.sqrt 2/2 := by
    have hn := ne_of_gt (Real.sqrt_pos.2 (show (0:ℝ)<2 by norm_num))
    field_simp
    nlinarith
  fin_cases j <;>
    norm_num [dirac3,WilsonRoots.rootData,WilsonRoots.datumPhase,WilsonRoots.datumLength,
      Fin.sum_univ_three,normSq,WilsonRoots.velocity,div_eq_mul_inv,hi] <;> ring

def WilsonIsotropic (a : Fin 3 → ℝ) : Prop := ∃ q : ℝ, ∀ k, wilson4 a k=q*(normSq k)^2
def DiracIsotropic (a : Fin 3 → ℝ) : Prop := ∃ q : ℝ, ∀ k j, dirac3 a k j=q*k j*normSq k

theorem wilson_isotropic_iff (a : Fin 3 → ℝ) : WilsonIsotropic a ↔ 2*a 2=a 0+a 1 := by
  constructor
  · rintro ⟨q,h⟩
    have hx := h (![1,0,0])
    have hxy := h (![1,1,0])
    rw [wilson4_formula] at hx hxy
    norm_num [normSq,pure4,mixed4] at hx hxy
    linarith
  · intro h
    refine ⟨(a 0+a 1)/12+a 2/3,?_⟩
    intro k
    rw [wilson4_formula]
    dsimp [normSq,pure4,mixed4]
    have he : a 0=2*a 2-a 1 := by linarith
    rw [he]
    ring

theorem dirac_isotropic_iff (a : Fin 3 → ℝ) : DiracIsotropic a ↔ Real.sqrt 2*a 2=a 0+a 1 := by
  constructor
  · rintro ⟨q,h⟩
    have hx := h (![1,0,0]) 0
    have hxy := h (![1,1,0]) 0
    rw [dirac3_formula] at hx hxy
    norm_num [normSq,WilsonRoots.velocity] at hx hxy
    linarith
  · intro h
    refine ⟨WilsonRoots.velocity a/6,?_⟩
    intro k j
    rw [dirac3_formula]
    have hv : WilsonRoots.velocity a/6=Real.sqrt 2*a 2 := by dsimp [WilsonRoots.velocity]; linarith
    rw [hv]
    ring

theorem simultaneous_isotropy (a : Fin 3 → ℝ) :
    DiracIsotropic a ∧ WilsonIsotropic a ↔ a 0+a 1=0 ∧ a 2=0 := by
  rw [dirac_isotropic_iff,wilson_isotropic_iff]
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hn : Real.sqrt 2 ≠ 2 := by intro h; rw [h] at hs; norm_num at hs
  constructor
  · rintro ⟨hd,hw⟩
    have he : (Real.sqrt 2-2)*a 2=0 := by nlinarith
    have hz : a 2=0 := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
    exact ⟨by simpa [hz] using hw.symm,hz⟩
  · rintro ⟨hb,hs⟩; simp [hb,hs]

theorem unit_speed_not_simultaneously_isotropic (a : Fin 3 → ℝ) (hv : WilsonRoots.velocity a=1) :
    ¬(DiracIsotropic a ∧ WilsonIsotropic a) := by
  rw [simultaneous_isotropy]
  rintro ⟨hB,hS⟩
  simp [WilsonRoots.velocity,hB,hS] at hv

theorem reversal_ratios (a : Fin 3 → ℝ) (h : a 0=a 1) :
    (DiracIsotropic a ↔ a 2=Real.sqrt 2*a 0) ∧
    (WilsonIsotropic a ↔ a 2=a 0) := by
  rw [dirac_isotropic_iff,wilson_isotropic_iff]
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  constructor
  · constructor
    · intro he
      have hm := congrArg (fun z : ℝ => Real.sqrt 2*z) he
      rw [← mul_assoc,← pow_two,hs,← h] at hm
      linarith
    · intro he
      rw [he,← mul_assoc,← pow_two,hs]
      linarith
  · constructor <;> intro he <;> linarith

/-- The fourth-order term of the squared Dirac symbol, at the Wilson point. -/
def kinetic4 (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) : ℝ :=
  -2*WilsonRoots.velocity a*∑ j, k j*dirac3 a k j

theorem kinetic4_formula (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) :
    kinetic4 a k= -(WilsonRoots.velocity a)^2/3*pure4 k-
      4*WilsonRoots.velocity a*Real.sqrt 2*a 2*mixed4 k := by
  simp only [kinetic4,dirac3_formula,Fin.sum_univ_three,normSq,pure4,mixed4]
  ring

theorem kinetic4_isotropic_iff (a : Fin 3 → ℝ) (hv : WilsonRoots.velocity a≠0) :
    (∃ q : ℝ, ∀ k, kinetic4 a k=q*(normSq k)^2) ↔ DiracIsotropic a := by
  rw [dirac_isotropic_iff]
  constructor
  · rintro ⟨q,h⟩
    have hx := h (![1,0,0]); have hxy := h (![1,1,0])
    rw [kinetic4_formula] at hx hxy
    norm_num [pure4,mixed4,normSq] at hx hxy
    have he : WilsonRoots.velocity a*(WilsonRoots.velocity a-6*Real.sqrt 2*a 2)=0 := by nlinarith
    have he' := (mul_eq_zero.mp he).resolve_left hv
    dsimp [WilsonRoots.velocity] at he'
    linarith
  · intro h
    refine ⟨-(WilsonRoots.velocity a)^2/3,?_⟩
    intro k
    rw [kinetic4_formula]
    have hv' : WilsonRoots.velocity a=6*Real.sqrt 2*a 2 := by dsimp [WilsonRoots.velocity]; linarith
    rw [hv']
    dsimp [pure4,mixed4,normSq]
    ring

/-- The leading squared-Dirac anisotropy can vanish at unit speed. These
rates are a conditional algebraic witness, not a selected physical law. -/
theorem unit_dirac_witness :
    let a : Fin 3 → ℝ := ![1/12,1/12,Real.sqrt 2/12]
    a 0=a 1 ∧ WilsonRoots.velocity a=1 ∧ DiracIsotropic a ∧ ¬WilsonIsotropic a := by
  dsimp only
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  refine ⟨rfl,?_,?_,?_⟩
  · dsimp [WilsonRoots.velocity]
    nlinarith
  · rw [dirac_isotropic_iff]
    norm_num
    nlinarith
  · rw [wilson_isotropic_iff]
    norm_num
    intro h
    have he : Real.sqrt 2=1 := by linarith
    rw [he] at hs
    norm_num at hs

/-- The derivative of the existing squared light gap; this is not a fitted weight. -/
def gapSlope (d : ℝ) : ℝ := 2*E8Action.DetuningGap.lightGap d*d/Real.sqrt (d^2+1/4)

/-- Nonradial fourth-order light-branch jet. The other chain-rule term is
radial, since the scalar quadratic Wilson term is proportional to |k|². -/
def lightAnisotropic4 (a : Fin 3 → ℝ) (d : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  kinetic4 a k+gapSlope d*wilson4 a k

theorem light_jet_isotropy_iff (a : Fin 3 → ℝ) (d : ℝ) :
    (∃ q : ℝ, ∀ k, lightAnisotropic4 a d k=q*(normSq k)^2) ↔
      8*WilsonRoots.velocity a*((a 0+a 1)-Real.sqrt 2*a 2)+
        gapSlope d*(2*a 2-(a 0+a 1))=0 := by
  constructor
  · rintro ⟨q,h⟩
    have hx := h (![1,0,0]); have hxy := h (![1,1,0])
    simp only [lightAnisotropic4,kinetic4_formula,wilson4_formula] at hx hxy
    norm_num [pure4,mixed4,normSq] at hx hxy
    dsimp [WilsonRoots.velocity] at hx hxy ⊢
    linear_combination 6*hxy-24*hx
  · intro he
    refine ⟨-(WilsonRoots.velocity a)^2/3+gapSlope d*((a 0+a 1)/12+a 2/3),?_⟩
    intro k
    simp only [lightAnisotropic4,kinetic4_formula,wilson4_formula,normSq,pure4,mixed4]
    dsimp [WilsonRoots.velocity] at he ⊢
    linear_combination (k 0^2*k 1^2+k 0^2*k 2^2+k 1^2*k 2^2)/6*he

theorem wilson_point_light_isotropy (a : Fin 3 → ℝ) (hv : WilsonRoots.velocity a≠0) :
    (∃ q : ℝ, ∀ k, lightAnisotropic4 a 0 k=q*(normSq k)^2) ↔ DiracIsotropic a := by
  simpa [lightAnisotropic4,gapSlope,E8Action.DetuningGap.light_gap_zero] using kinetic4_isotropic_iff a hv

end ParticleSubstrate.GenerationIndex
noncomputable section
namespace ParticleSubstrate.GenerationIndex

private theorem cos_four_derivative (A B : ℝ) :
    iteratedDeriv 4 (fun t => A*Real.cos (B*t)) 0=A*B^4 := by
  change iteratedDeriv 4 (fun t => A • Real.cos (B*t)) 0=_
  rw [iteratedDeriv_fun_const_smul_field,iteratedDeriv_comp_const_mul Real.contDiff_cos]
  norm_num [show (4:ℕ)=2*2 by decide,Real.iteratedDeriv_even_cos]

private theorem sin_three_derivative (A B : ℝ) :
    iteratedDeriv 3 (fun t => A*Real.sin (B*t)) 0= -A*B^3 := by
  change iteratedDeriv 3 (fun t => A • Real.sin (B*t)) 0=_
  rw [iteratedDeriv_fun_const_smul_field,iteratedDeriv_comp_const_mul Real.contDiff_sin]
  norm_num [show (3:ℕ)=2*1+1 by decide,Real.iteratedDeriv_odd_sin]

private theorem list_cos_contDiff (xs : List (ℝ × ℝ)) :
    ContDiff ℝ (4:ℕ) (fun t => (xs.map fun d => d.1*Real.cos (d.2*t)).sum) := by
  induction xs with
  | nil => simp; fun_prop
  | cons d xs ih => simpa using (by fun_prop : ContDiff ℝ (4:ℕ) (fun t => d.1*Real.cos (d.2*t)) ).add ih

private theorem list_cos_derivative (xs : List (ℝ × ℝ)) :
    iteratedDeriv 4 (fun t => (xs.map fun d => d.1*Real.cos (d.2*t)).sum) 0=
      (xs.map fun d => d.1*d.2^4).sum := by
  induction xs with
  | nil => simp
  | cons d xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [iteratedDeriv_fun_add (by fun_prop) (list_cos_contDiff xs).contDiffAt,
      cos_four_derivative,ih]

private theorem list_sin_contDiff (xs : List (ℝ × ℝ)) :
    ContDiff ℝ (3:ℕ) (fun t => (xs.map fun d => d.1*Real.sin (d.2*t)).sum) := by
  induction xs with
  | nil => simp; fun_prop
  | cons d xs ih => simpa using (by fun_prop : ContDiff ℝ (3:ℕ) (fun t => d.1*Real.sin (d.2*t)) ).add ih

private theorem list_sin_derivative (xs : List (ℝ × ℝ)) :
    iteratedDeriv 3 (fun t => (xs.map fun d => d.1*Real.sin (d.2*t)).sum) 0=
      -(xs.map fun d => d.1*d.2^3).sum := by
  induction xs with
  | nil => simp
  | cons d xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [iteratedDeriv_fun_add (by fun_prop) (list_sin_contDiff xs).contDiffAt,
      sin_three_derivative,ih]
    ring

private theorem phase_scale (d : WilsonRoots.Datum) (k : Fin 3 → ℝ) (t : ℝ) :
    WilsonRoots.datumPhase d (fun j => t*k j)=WilsonRoots.datumPhase d k*t := by
  simp [WilsonRoots.datumPhase,Fin.sum_univ_three]
  ring

theorem cosine_jet (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) :
    iteratedDeriv 4 (fun t => WilsonRoots.scalar a (fun j => t*k j)) 0=24*wilson4 a k := by
  have he : (fun t => WilsonRoots.scalar a (fun j => t*k j))=
      (fun t => ((WilsonRoots.rootData.map fun d => (a d.1,WilsonRoots.datumPhase d k)).map
        fun d => d.1*Real.cos (d.2*t)).sum) := by
    funext t
    simp [WilsonRoots.scalar,List.map_map,phase_scale,Function.comp_def]
  rw [he,list_cos_derivative]
  simp only [List.map_map,wilson4]
  have h (xs : List WilsonRoots.Datum) :
      (xs.map fun d => a d.1*WilsonRoots.datumPhase d k^4).sum=
        24*(xs.map fun d => a d.1*WilsonRoots.datumPhase d k^4/24).sum := by
    induction xs with
    | nil => simp
    | cons d xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  exact h _

theorem sine_jet (a : Fin 3 → ℝ) (k : Fin 3 → ℝ) (j : Fin 3) :
    iteratedDeriv 3 (fun t => WilsonRoots.vector a (fun i => t*k i) j) 0=6*dirac3 a k j := by
  have he : (fun t => WilsonRoots.vector a (fun i => t*k i) j)=
      -(fun t => ((WilsonRoots.rootData.map fun d =>
        (a d.1*((d.2 j : ℝ)/WilsonRoots.datumLength d),WilsonRoots.datumPhase d k)).map
          fun d => d.1*Real.sin (d.2*t)).sum) := by
    funext t
    simp [WilsonRoots.vector,List.map_map,phase_scale,Function.comp_def]
  rw [he,iteratedDeriv_neg,list_sin_derivative,neg_neg]
  simp only [List.map_map,dirac3]
  have h (xs : List WilsonRoots.Datum) :
      (xs.map fun d => a d.1*((d.2 j : ℝ)/WilsonRoots.datumLength d)*WilsonRoots.datumPhase d k^3).sum=
        6*(xs.map fun d => a d.1*((d.2 j : ℝ)/WilsonRoots.datumLength d)*WilsonRoots.datumPhase d k^3/6).sum := by
    induction xs with
    | nil => simp
    | cons d xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  exact h _
end ParticleSubstrate.GenerationIndex

noncomputable section
namespace ParticleSubstrate.GenerationIndex

/-- An explicit nonnegative quadratic bound, built from all root phases. -/
def rayBound (a k : Fin 3 → ℝ) : ℝ :=
  (WilsonRoots.rootData.map fun d => |a d.1| *(WilsonRoots.datumPhase d k)^2/2).sum

private theorem cosine_bound (t : ℝ) : |Real.cos t-1|≤t^2/2 := by
  have hs := Real.sin_sq_le_sq (x:=t/2)
  have hc := Real.cos_two_mul (t/2)
  have hsc := Real.sin_sq_add_cos_sq (t/2)
  rw [show 2*(t/2)=t by ring] at hc
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one t))]
  nlinarith

theorem scalar_ray_bound (a k : Fin 3 → ℝ) (t : ℝ) :
    |WilsonRoots.scalar a (fun j => t*k j)-WilsonRoots.W a|≤rayBound a k*t^2 := by
  have hz : (WilsonRoots.rootData.map fun d => a d.1).sum=WilsonRoots.W a := by
    simpa [WilsonRoots.scalar,WilsonRoots.datumPhase] using WilsonRoots.scalar_axis a 0 0
  have he (xs : List WilsonRoots.Datum) :
      (xs.map fun d => a d.1*Real.cos (WilsonRoots.datumPhase d (fun j => t*k j))).sum-
        (xs.map fun d => a d.1).sum=
      (xs.map fun d => a d.1*(Real.cos (WilsonRoots.datumPhase d k*t)-1)).sum := by
    induction xs with
    | nil => simp
    | cons d xs ih => simp only [List.map_cons,List.sum_cons,phase_scale] at ih ⊢; linarith
  have hb (d : WilsonRoots.Datum) :
      |a d.1*(Real.cos (WilsonRoots.datumPhase d k*t)-1)|≤
        (|a d.1| *WilsonRoots.datumPhase d k^2/2)*t^2 := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left (cosine_bound (WilsonRoots.datumPhase d k*t)) (abs_nonneg (a d.1))
    convert h using 1; ring
  have hs (xs : List WilsonRoots.Datum) :
      |(xs.map fun d => a d.1*(Real.cos (WilsonRoots.datumPhase d k*t)-1)).sum|≤
        (xs.map fun d => |a d.1| *WilsonRoots.datumPhase d k^2/2).sum*t^2 := by
    induction xs with
    | nil => simp
    | cons d xs ih =>
      simp only [List.map_cons,List.sum_cons]
      calc
        _ ≤ |a d.1*(Real.cos (WilsonRoots.datumPhase d k*t)-1)|+
          |(xs.map fun d => a d.1*(Real.cos (WilsonRoots.datumPhase d k*t)-1)).sum| := abs_add_le _ _
        _ ≤ (|a d.1| *WilsonRoots.datumPhase d k^2/2)*t^2+
          (xs.map fun d => |a d.1| *WilsonRoots.datumPhase d k^2/2).sum*t^2 := add_le_add (hb d) ih
        _ = _ := by ring
  rw [← hz]
  change |(WilsonRoots.rootData.map fun d => a d.1*Real.cos (WilsonRoots.datumPhase d (fun j => t*k j))).sum-
    (WilsonRoots.rootData.map fun d => a d.1).sum|≤_
  rw [he]
  exact hs _

/-- At the Wilson point the light mass term is order eight on every ray;
it therefore contributes no fourth-order anisotropy. -/
theorem wilson_mass_ray_order_eight (a k : Fin 3 → ℝ) (t : ℝ) :
    E8Action.DetuningGap.lightGap (WilsonRoots.scalar a (fun j => t*k j)-WilsonRoots.W a)^2≤
      (rayBound a k)^4*t^8 := by
  let d := WilsonRoots.scalar a (fun j => t*k j)-WilsonRoots.W a
  have hg := E8Action.DetuningGap.gap_le d
  have hgap : E8Action.DetuningGap.lightGap d^2≤d^4 := by
    have h := pow_le_pow_left₀ hg.1 hg.2 2
    convert h using 1; ring
  have h := pow_le_pow_left₀ (abs_nonneg d) (scalar_ray_bound a k t) 4
  have ha : |d|^4=d^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs]; ring
  rw [ha] at h
  calc
    _ ≤ d^4 := hgap
    _ ≤ (rayBound a k*t^2)^4 := h
    _ = _ := by ring

end ParticleSubstrate.GenerationIndex

namespace ParticleSubstrate.GenerationIndex

/-- Reversal, unit axial speed and the Dirac quartic condition select one
rate tuple. These constraints are the premises; this is not a vacuum law. -/
theorem rate_constraints_unique (a : Fin 3 → ℝ) (hR : a 0=a 1)
    (hV : 2*(a 0+a 1)+4*Real.sqrt 2*a 2=1)
    (hI : a 2=Real.sqrt 2*a 0) :
    a=![1/12,1/12,Real.sqrt 2/12] := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  rw [← hR,hI] at hV
  ring_nf at hV
  rw [hs] at hV
  have h0 : a 0=1/12 := by linarith
  ext i
  fin_cases i <;> simp [h0,← hR,hI,div_eq_mul_inv]

/-- Fixing the reference wall leaves two crossing directions. The step is
computed from the existing balanced incidence label, not assigned a weight. -/
theorem reference_crossing_direction : ∀ (rev ref : Bool) (c : Fin 3),
    incidence rev (!ref) c=
      if Bool.xor rev ref then incidence rev ref c-1 else incidence rev ref c+1 := by
  decide +kernel

end ParticleSubstrate.GenerationIndex
