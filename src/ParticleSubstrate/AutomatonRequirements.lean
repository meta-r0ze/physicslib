import ParticleSubstrate.VertexTicks
import ParticleSubstrate.LineCount
import ParticleSubstrate.SectorToll
import E8Action.Machine.CarrierWeyl
import Mathlib.NumberTheory.Real.Irrational
import E8Action.ConfinedAxialCurrent
import ParticleSubstrate.RestReversal
import ParticleSubstrate.ClockAxis
import Mathlib.RingTheory.RootsOfUnity.Complex
import ParticleSubstrate.SpinRootFamily
import PersistenceMechanics.ReversibleEncoding
import ParticleSubstrate.SubstrateSchedule
import PersistenceMechanics.Requirements

/-!
# What the aligned walk forces

Paper I §4 serializes orthogonal payload states by time alone.
Applying that test to matrix factors requires that their occurrences
are separately registered. Lane labels cannot repair temporal aliasing.
-/
noncomputable section
namespace ParticleSubstrate.AutomatonRequirements
open PersistenceMechanics.Requirements E8Substrate.E8Values AlignedRootWalk

theorem causal_pair : Pillar.toll.requirement = .causality ∧
    Pillar.governor.requirement = .causality := ⟨rfl,rfl⟩

/-- Toll in serial slots for one ordered pass or the symmetric split.
Count the central coin once if it is a separately registered event.
This is the exact cutoff for addressability, independent of pricing. -/
theorem serial_iff (slots : ℕ) :
    (Nonempty (Fin (order.length + 1) ↪ Fin slots) ↔ 25 ≤ slots) ∧
    (Nonempty (Fin ((order ++ order.reverse).length + 1) ↪ Fin slots) ↔ 49 ≤ slots) := by
  simp [Function.Embedding.nonempty_iff_card_le,
    order_complete.1]

/-- No reassignment of lane names can shorten a strictly ordered
dependency chain. The clock projection itself must be injective. -/
theorem ordered_depth {slots : ℕ}
    (time : Fin ((order ++ order.reverse).length + 1) → Fin slots)
    (h : StrictMono time) : 49 ≤ slots :=
  (serial_iff slots).2.mp ⟨⟨time,h.injective⟩⟩

/-- Relaxed address count only, with the coin isolated between passes.
Each pass has 24 occurrences. Independent lane labels allow two per
slot in the address count. This relaxation fails serial_candidates
for distinct payloads and proves no commutation theorem. -/
theorem barrier_width (lanes : ℕ) :
    (∃ left right : ℕ, left + 1 + right ≤ Delta ∧
      Nonempty (Fin order.length ↪ Fin left × Fin lanes) ∧
      Nonempty (Fin order.reverse.length ↪ Fin right × Fin lanes)) ↔
      2 ≤ lanes := by
  simp only [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin,
    Fintype.card_prod, List.length_reverse, order_complete.1, Delta_eq]
  constructor
  · rintro ⟨l,r,h,hl,hr⟩
    by_contra! hn
    interval_cases lanes <;> simp_all; omega
  · intro h
    exact ⟨12,12,by decide,by omega,by omega⟩

/-- Within a full serial refresh, an ordered pass and a separately
registered coin leave 18 addresses. A symmetric pass exceeds it by
six. These are differences against a budget, not idle counts. -/
theorem serial_balance :
    Delta - (order.length + 1) = 18 ∧
    (order ++ order.reverse).length + 1 - Delta = 6 := by
  rw [RestSchedule.root_factor_inventory, order_complete.1, Delta_eq]
  decide

/-- Even a one-component payload is allowed by the unitary word
interface. Surjectivity by itself cannot require two walls. -/
theorem both_words {n : Type} [Fintype n] [DecidableEq n]
    (N : Root → E8Action.AlignedWalk.Hop n) (rate : Root → ℝ)
    (Q : ℝ → Matrix n n ℂ) (hq : ∀ t, Q t ∈ unitary (Matrix n n ℂ)) (t : ℝ) :
    E8Action.AlignedWalk.word N rate order t * Q t ∈ unitary (Matrix n n ℂ) ∧
    E8Action.AlignedWalk.tick N rate order Q t ∈ unitary (Matrix n n ℂ) :=
  ⟨(unitary _).mul_mem (E8Action.AlignedWalk.word_unitary _ _ _ _) (hq t),
   E8Action.AlignedWalk.tick_unitary _ _ _ _ hq t⟩


theorem conservation_pair : Pillar.map.requirement = .conservation ∧
    Pillar.protocol.requirement = .conservation := ⟨rfl,rfl⟩

/-- Three orbit tags are necessary and rootKind attains this minimum
(same_orbit_iff). They do not recover individual roots. -/
theorem map_bound {A : Type} [Fintype A] (tag : Root → A)
    (h : ∀ r s, tag r = tag s → rootKind r = rootKind s) :
    3 ≤ Fintype.card A := by
  have hi : Function.Injective (fun i => tag (seed i)) := by
    intro i j hij
    simpa only [SpinRootFamily.seed_kind] using h _ _ hij
  simpa using Fintype.card_le_of_injective _ hi

/-- Sharp extra alphabet for retaining direction alongside the orbit.
Index within each fibre, reusing indices across different fibres. -/
theorem direction_iff (m : ℕ) :
    (∃ tag : Root → Fin m, Function.Injective
      (PersistenceMechanics.ReversibleEncoding.encode rootKind tag)) ↔ 12 ≤ m := by
  constructor
  · rintro ⟨tag,h⟩
    have hb := PersistenceMechanics.ReversibleEncoding.fiber_card_le rootKind tag h 2
    rw [root_kind_counts, Fintype.card_fin] at hb
    exact hb
  · intro hm
    let S := fun i : Fin 3 => Finset.univ.filter fun r : Root => rootKind r = i
    have he : ∀ i, Nonempty (↥(S i) ↪ Fin m) := by
      intro i
      rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_coe]
      unfold S
      rw [root_kind_counts]
      fin_cases i <;> norm_num <;> omega
    let e := fun i => Classical.choice (he i)
    refine ⟨fun r => e (rootKind r) ⟨r,by simp [S]⟩, ?_⟩
    intro r s h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    have eq (x : Root) (i : Fin 3) (hx : rootKind x = i) :
        e (rootKind x) ⟨x,by simp [S]⟩ = e i ⟨x,by simp [S,hx]⟩ := by
      subst i
      rfl
    change rootKind r = rootKind s at a
    dsimp only at b
    rw [eq r _ a] at b
    exact congrArg Subtype.val ((e _).injective b)

open Matrix

/-- Conservation and causal coverage on amplitudes, before imposing
any finite encoding. The adjoint works in both directions. -/
theorem reversible {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (h : U ∈ unitary (Matrix n n ℂ)) :
    Function.Bijective (fun x => U *ᵥ x) := by
  have hl : Function.LeftInverse (fun x => Uᴴ *ᵥ x) (fun x => U *ᵥ x) := by
    intro x
    dsimp
    rw [mulVec_mulVec, show Uᴴ * U = 1 from h.1, one_mulVec]
  have hr : Function.RightInverse (fun x => Uᴴ *ᵥ x) (fun x => U *ᵥ x) := by
    intro x
    dsimp
    rw [mulVec_mulVec, show U * Uᴴ = 1 from h.2, one_mulVec]
  exact ⟨hl.injective,hr.surjective⟩

theorem protocol (F : SpinRootFamily.Family) (q : ℕ) [NeZero q] (hq : 2 ∣ q)
    (rate : Root → ℝ) (coin : ℝ → SpinRootFamily.Mat)
    (hc : ∀ t, coin t ∈ unitary SpinRootFamily.Mat) (t : ℝ) :
    let U := SpinRootFamily.walk F q rate coin t
    Function.Bijective (fun x => U *ᵥ x) ∧
      ∀ k : E8Substrate.Glue, projector q hq k * U = U * projector q hq k :=
  ⟨reversible _ (SpinRootFamily.walk_unitary F q rate coin hc t),
    walk_preserves_generation q hq F.link F.nilpotent F.support_projector rate coin t⟩


theorem finite_pair : Pillar.capacity.requirement = .finiteness ∧
    Pillar.margin.requirement = .finiteness := ⟨rfl,rfl⟩

/-- A finite alphabet permits every real configuration price, even
with the same update. These requirements alone do not price a tick. -/
def finite_register {ι : Type} [Fintype ι] (e : Equiv.Perm ι) (cost : ι → ℝ) :
    PMRequirements ι :=
  ⟨e,cost,fun _ => Set.toFinite _,e.injective,e.surjective⟩

/-- If every amplitude vector is a configuration, even a single
node contains a real line. No real price has finite sublevels there.
The argument applies equally to any continuum of distinct records. -/
theorem no_continuum {S : Type} (f : ℝ → S) (hf : Function.Injective f)
    (P : PMRequirements S) : False := by
  have hc : (Set.univ : Set S).Countable := by
    refine Set.Countable.mono ?_ (Set.countable_iUnion fun n : ℕ =>
      (P.finiteness (n : ℝ)).countable)
    intro x _
    obtain ⟨n,hn⟩ := exists_nat_gt (P.cost x)
    exact Set.mem_iUnion.mpr ⟨n,hn.le⟩
  let := Set.countable_univ_iff.mp hc
  exact Set.not_countable_univ (Set.countable_univ_iff.mpr hf.countable)

theorem full_node_excluded (P : PMRequirements (E8Action.ConcreteFermion.Sites → ℂ)) :
    False := by
  apply no_continuum (fun x _ => (x : ℂ)) _ P
  intro x y h
  exact Complex.ofReal_injective (congrFun h (.inl 0))

/-- Binary embedding margin at fixed address task. The basis label
and the incident direction require different widths, even locally. -/
theorem address_bits (b : ℕ) :
    (Nonempty (E8Action.ConcreteFermion.Sites ↪ (Fin b → Bool)) ↔ 3 ≤ b) ∧
    (Nonempty (Root ↪ (Fin b → Bool)) ↔ 5 ≤ b) := by
  have hr : Fintype.card Root = 24 := by
    rw [← Finset.card_univ, show (Finset.univ : Finset Root) = order.toFinset from
      by ext x; simp [order_complete.2.2 x], List.toFinset_card_of_nodup order_complete.2.1]
    exact order_complete.1
  simp only [Function.Embedding.nonempty_iff_card_le, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, hr, E8Action.ConcreteFermion.Sites,
    Fintype.card_sum]
  by_cases h : 5 ≤ b
  · have hp : 2^5 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) h
    omega
  · interval_cases b <;> decide

/-- Finite budget and lossless evolution force an exact return within
the sublevel cardinal. Apply this to a retained clock register only
when its entire forward orbit stays inside the budget. A return of
that register does not count repair attempts. -/
theorem bounded_return {S : Type} (P : PMRequirements S) (x : S) (c : ℝ)
    (hb : ∀ i : ℕ, P.cost (P.step^[i] x) ≤ c) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Nat.card {s : S // P.cost s ≤ c} ∧ P.step^[n] x = x := by
  let A := {s : S // P.cost s ≤ c}
  let _ : Fintype A := (P.finiteness c).fintype
  let f : Fin (Fintype.card A + 1) → A := fun i => ⟨_, hb i⟩
  have hn : ¬ Function.Injective f := by
    intro hi
    have hh := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin] at hh
    omega
  have aux (i j : Fin (Fintype.card A + 1)) (h : i < j) (he : f i = f j) :
      ∃ n : ℕ, 0 < n ∧ n ≤ Nat.card A ∧ P.step^[n] x = x := by
    rw [Nat.card_eq_fintype_card]
    refine ⟨j.val - i.val, by omega, by omega, P.conservation.iterate i.val ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (show i.val ≤ j.val from h.le)]
    exact congrArg Subtype.val he.symm
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,he,hne⟩ := hn
  exact (lt_or_gt_of_ne hne).elim (fun h => aux i j h he) (fun h => aux j i h he.symm)


/-- On a finite node or torus, a finite codebook of amplitudes needs
only forward closure. Conservation then supplies causal coverage on
the codebook itself. No inverse-closure or pricing law is assumed. -/
def closed_register {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hu : U ∈ unitary (Matrix n n ℂ))
    (A : Finset (n → ℂ)) (closed : ∀ x ∈ A, U *ᵥ x ∈ A)
    (cost : ↥A → ℝ) : PMRequirements ↥A := by
  let step : ↥A → ↥A := fun x => ⟨_,closed x x.property⟩
  have hi : Function.Injective step := by
    intro x y h
    exact Subtype.ext ((reversible U hu).1 (congrArg Subtype.val h))
  exact finite_register (Equiv.ofBijective step ⟨hi,Finite.surjective_of_injective hi⟩) cost

/-- The retained observable follows the original walk exactly. -/
theorem closed_step {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hu : U ∈ unitary (Matrix n n ℂ))
    (A : Finset (n → ℂ)) (closed : ∀ x ∈ A, U *ᵥ x ∈ A)
    (cost : ↥A → ℝ) (x : ↥A) :
    ((closed_register U hu A closed cost).step x).val = U *ᵥ x.val := rfl


open E8Substrate E8Action.ConcreteFermion SubstrateSchedule
open scoped Kronecker

/-- Paper I, Node Hardware. Real dimensions of one spin fibre and
two copies. Equality of widths does not identify wall and sector. -/
theorem hardware :
    Module.finrank ℝ (Sites → ℂ) = Channels.nu ∧
    Module.finrank ℝ (Fin 2 × Sites → ℂ) = Fintype.card Service ∧
    (AlignedRootWalk.order.map (fun r => ClockAxis.d4Root r.val)).toFinset =
      E8Action.D4Gauge.roots := by
  refine ⟨?_,?_,ClockAxis.roots_match.2.2.1⟩ <;>
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Sites,
      Channels.nu_eq, Channels.channel_capacity.1]

/-- All three carrier classes cannot be simultaneous addresses
of a single sector. The selected pair is coded by class_card. -/
theorem carrier_overflow :
    ¬ Nonempty ((Σ c : Fin 3, E8Action.CarrierEvents.Carrier c) ↪ Fin Channels.nu) := by
  simp [Function.Embedding.nonempty_iff_card_le, Fintype.card_sigma,
    E8Action.CarrierEvents.carrier_card, Channels.nu_eq]

/-- A single allowed relative phase demands arbitrarily long orbits.
One component rotates, the opposite wall stays fixed. The witness
uses zero hop rates to isolate the coin, not a transport claim. -/
theorem phase_orbit (F : SpinRootFamily.Family) (q : ℕ) [NeZero q]
    (n : ℕ) (hn : n ≠ 0) :
    ∃ coin : ℝ → SpinRootFamily.Mat, (∀ t, coin t ∈ unitary SpinRootFamily.Mat) ∧
    ∀ (A : Type) [Fintype A] (step : A → A) (v : A → Site q × Sites → ℂ)
      (x : A) (p : Site q), v x (p,.inl 0) ≠ 0 →
      (∀ a, v (step a) = SpinRootFamily.walk F q (fun _ => 0) coin 1 *ᵥ v a) →
      n ≤ Fintype.card A := by
  let lam : Sites → ℝ := fun i => if i = .inl 0 then 2 * Real.pi / n else 0
  refine ⟨E8Action.LinkExpansion.phaseDiag lam,
    E8Action.HermitianTransport.diagonal_unitary lam, ?_⟩
  intro A _ step v x p hx h
  let z := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn
  have hr (a : A) : v (step a) (p,.inl 0) = z * v a (p,.inl 0) := by
    rw [h, RestReversal.walk_zero_rates, E8Action.LinkExpansion.phaseDiag,
      ← diagonal_one, diagonal_kronecker_diagonal, mulVec_diagonal]
    simp [lam,z,div_mul_eq_mul_div]
  have hi (k : ℕ) : v (step^[k] x) (p,.inl 0) = z^k * v x (p,.inl 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',hr,ih,pow_succ',mul_assoc]
  have inj : Function.Injective (fun i : Fin n => step^[i.val] x) := by
    intro i j e
    apply Fin.ext
    apply hz.pow_inj i.isLt j.isLt
    apply mul_right_cancel₀ hx
    rw [← hi,← hi,show step^[i.val] x = step^[j.val] x from e]
  simpa using Fintype.card_le_of_injective _ inj


/-- The 32 services cannot code the full family, even allowing an
arbitrary decoding and an arbitrary (possibly irreversible) update.
The order is just the first integer larger than the proposed bound. -/
theorem service_obstruction (F : SpinRootFamily.Family) (q : ℕ) [NeZero q] :
    ∃ coin : ℝ → SpinRootFamily.Mat, (∀ t, coin t ∈ unitary SpinRootFamily.Mat) ∧
    ∀ (step : Service → Service) (v : Service → Site q × Sites → ℂ)
      (x : Service) (p : Site q), v x (p,.inl 0) ≠ 0 →
      ¬ ∀ a, v (step a) = SpinRootFamily.walk F q (fun _ => 0) coin 1 *ᵥ v a := by
  obtain ⟨coin,hc,h⟩ := phase_orbit F q (Fintype.card Service + 1) (by omega)
  exact ⟨coin,hc,fun step v x p hx he =>
    Nat.not_succ_le_self _ (h Service step v x p hx he)⟩


/-- If the retained state really is one service address, a reversible
update returns within N steps. This is independent of the 43-slot clock. -/
theorem service_return (e : Equiv.Perm Service) (x : Service) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Channels.channelTotal ∧ e^[n] x = x := by
  obtain ⟨n,hn,hle,he⟩ := bounded_return (finite_register e (fun _ => 0)) x 0
    (fun _ => le_rfl)
  refine ⟨n,hn,?_,he⟩
  rw [← service_card]
  exact hle.trans (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _)

open E8Action.LocalUnitary SpinRootFamily E8Action.ConfinedAxialCurrent

/-- At rest the wall factors in either order collapse by rotation_word.
For half-pass A, fusing the passes across the coin is legitimate
exactly when the coin commutes with A. -/
theorem fuse_iff (a : ℝ) (Q : Mat) :
    let A := rotation wallInvolution a
    A * Q * A = rotation wallInvolution (a+a) * Q ↔ Commute Q A := by
  let A := rotation wallInvolution a
  have hu : A ∈ unitary Mat := rotation_unitary _ _
    (by simp [Matrix.IsHermitian,wallInvolution,conjTranspose_add,add_comm])
    wallInvolution_square
  change A * Q * A = _ ↔ Commute Q A
  rw [← E8Action.RotationAlgebra.rotation_add _ wallInvolution_square]
  change A * Q * A = A * A * Q ↔ Commute Q A
  rw [mul_assoc,mul_assoc A A]
  constructor
  · intro h
    have he := congrArg (fun B => Aᴴ * B) h
    rw [← mul_assoc Aᴴ A (Q * A),← mul_assoc Aᴴ A (A * Q),show Aᴴ * A = 1 from hu.1,one_mul,one_mul] at he
    exact he
  · exact fun h => congrArg (fun B => A * B) h.eq

/-- A unitary on-site sign already obstructs the ordered replacement
at a quarter turn per half. This tests the rest symbol alone. -/
theorem slice_blocks_fusion :
    sliceSign ∈ unitary Mat ∧
    ¬ Commute sliceSign (rotation wallInvolution (Real.pi/2)) := by
  constructor
  · constructor <;> change _ = (1 : Mat) <;>
      simp [sliceSign, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
        fromBlocks_multiply, Matrix.fromBlocks_one]
  · intro h
    have he := congrArg (fun B : Mat => B (.inl 0) (.inr 0)) h.eq
    simp [rotation,wallInvolution_blocks,sliceSign,fromBlocks_multiply] at he
    exact absurd (congrArg Complex.im he) (by norm_num)


/-- The address width saturates exactly five bits. This counts a
single service index, not a configuration of 32 occupied bits. -/
theorem service_bits (b : ℕ) :
    Nonempty (Service ↪ (Fin b → Bool)) ↔ 5 ≤ b := by
  rw [Function.Embedding.nonempty_iff_card_le, service_card, Channels.channel_total,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  by_cases h : 5 ≤ b
  · exact iff_of_true (Nat.pow_le_pow_right (n := 2) (by decide) h) h
  · interval_cases b <;> decide


open E8Action E8Action.WallCoin

/-- A genuinely internal operator commutes with every lifted hop.
The actual coin acts on Sites and leaves the internal factor alone.
Sharing a site with the hop does not imply zero exchange pairing. -/
theorem coin_sector (c : Fin 3) (coin : ℝ → Mat) (t : ℝ)
    (H : Mat) (B : Matrix (TypedModes.InternalCarrier c) (TypedModes.InternalCarrier c) ℂ) :
    TypedModes.coinLift c coin t =
      (coin t ⊗ₖ (1 : Matrix Generation Generation ℂ)) ⊗ₖ
        (1 : Matrix (TypedModes.InternalCarrier c) (TypedModes.InternalCarrier c) ℂ) ∧
    Commute (TypedModes.liftInternal c H) ((1 : Mat) ⊗ₖ B) :=
  ⟨rfl,TypedModes.lift_commutes c H B⟩

/-- Even at zero momentum the Wilson on-site generator and every
root generator fail to commute, independently of the mass parameter.
This concerns generators. Special pulse durations can still commute. -/
theorem onsite_not_internal (r : AlignedRootWalk.Root) (m : ℝ) :
    ¬ Commute (WilsonRoots.onsite m) (RootLinkSymbol.matrix (WilsonRoots.link r) 1) := by
  rw [WilsonRoots.link_rest]
  intro h
  have he := congrArg (fun B : Mat => B (.inl 0) (.inr 0)) h.eq
  norm_num [WilsonRoots.onsite,beta8,fromBlocks_multiply,DomainWallSpectrum.hop,
    DomainWallSpectrum.plus,Matrix.mul_apply,Fin.sum_univ_succ,beta,gamma] at he
  norm_num [Matrix.vecMul,dotProduct,Matrix.one_apply,Fin.sum_univ_succ] at he

/-- For the ordered word the negative-time identity requires exactly
this intertwining of the reversed and original words. Unitarity by
itself gives an inverse in the reverse order. -/
theorem ordered_reverse_iff (N : AlignedRootWalk.Root → AlignedWalk.Hop Sites)
    (rate : AlignedRootWalk.Root → ℝ) (Q : ℝ → Mat) (hq : ∀ t, (Q t)ᴴ = Q (-t)) (t : ℝ) :
    (AlignedWalk.word N rate order t * Q t)ᴴ =
      AlignedWalk.word N rate order (-t) * Q (-t) ↔
    Q (-t) * AlignedWalk.word N rate order.reverse (-t) =
      AlignedWalk.word N rate order (-t) * Q (-t) := by
  rw [conjTranspose_mul,hq,AlignedWalk.word_adjoint]

/-- One Wilson rest rotation followed by the chiral involution is
unitary, yet running the same order at negative time is not inversion.
The coin is constant and self-adjoint, as required by tick_reverse. -/
theorem ordered_counterexample :
    let Q := WallChiralCurrent.chirality
    Qᴴ = Q ∧ Q ∈ unitary Mat ∧
    (WallCoin.rotation (Real.pi/2) * Q)ᴴ ≠ WallCoin.rotation (-(Real.pi/2)) * Q := by
  have hq : WallChiralCurrent.chiralityᴴ = WallChiralCurrent.chirality := by
    simp [WallChiralCurrent.chirality,fromBlocks_conjTranspose,gamma_hermitian.eq]
  refine ⟨hq,⟨?_,?_⟩,?_⟩
  · exact (congrArg (fun x => x * WallChiralCurrent.chirality) hq).trans
      WallChiralCurrent.chirality_square
  · exact (congrArg (fun x => WallChiralCurrent.chirality * x) hq).trans
      WallChiralCurrent.chirality_square
  · intro h
    rw [conjTranspose_mul,hq,WallCoin.rotation,RotationAlgebra.rotation_adjoint _ beta8_hermitian] at h
    have he := congrArg (fun B : Mat => B (.inl 0) (.inl 2)) h
    simp [WallCoin.rotation,LocalUnitary.rotation,WallChiralCurrent.chirality,beta8,
      Matrix.mul_apply,Fin.sum_univ_succ,gamma,beta] at he
    exact absurd (congrArg Complex.im he) (by norm_num)


/-- A common exponent for Wilson rotations forces commensurable
angles. The (0,2) entry of beta on the first wall reads the sine. -/
private theorem rotation_period (a : ℝ) (n : ℕ)
    (h : (WallCoin.rotation a)^n = 1) :
    ∃ k : ℤ, (k : ℝ) * Real.pi = (n : ℝ) * a := by
  rw [WallCoin.rotation, RotationAlgebra.rotation_nsmul _ beta8_square] at h
  have he := congrArg (fun B : Mat => B (.inl 0) (.inl 2)) h
  apply Real.sin_eq_zero_iff.mp
  simpa [LocalUnitary.rotation,beta8,beta,Matrix.one_apply,-Complex.ofReal_sin] using congrArg Complex.im he

/-- The forward and silent half-pulses have irrational rate ratio.
No nonzero common duration works, including after a change of units.
The fixed rates are conditional on FixedWalk's isotropy requirements. -/
theorem no_common_period (t : ℝ) (ht : t ≠ 0) (n : ℕ) (hn : 0 < n)
    (h : ∀ i : Fin 3, (WallCoin.rotation (FixedWalk.fixedRates i * (t/2)))^n = 1) :
    False := by
  obtain ⟨k,hk⟩ := rotation_period _ n (h 0)
  obtain ⟨l,hl⟩ := rotation_period _ n (h 2)
  norm_num [FixedWalk.fixedRates] at hk hl
  have hk0 : (k : ℝ) ≠ 0 := by
    intro he
    rw [he,zero_mul] at hk
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hne : (n : ℝ) * (1 / 12 * (t / 2)) ≠ 0 :=
      mul_ne_zero hn0 (mul_ne_zero (by norm_num) (div_ne_zero ht (by norm_num)))
    exact hne hk.symm
  apply irrational_sqrt_two.ne_rational l k
  apply (eq_div_iff hk0).mpr
  apply mul_right_cancel₀ Real.pi_pos.ne'
  rw [mul_assoc,hk,hl]
  ring

/-- No representation of any finite group contains every elementary
fixed Wilson factor, already on the constant (zero-momentum) block.
This includes all groups generated by permutations of finite carrier
or maintenance registers. It does not rule out linear combinations
of permutations, or cancellations in an entire product. -/
theorem fixed_factors_outside {G : Type*} [Group G] [Fintype G] (ρ : G →* Mat)
    (t : ℝ) (ht : t ≠ 0) :
    ¬ ∀ r : AlignedRootWalk.Root, ∃ g : G, ρ g =
      AlignedWalk.rotate (RootLinkSymbol.hop (WilsonRoots.family.link r)
        (WilsonRoots.family.nilpotent r) (WilsonRoots.family.support_projector r)
        1 (by simp)) (FixedWalk.fixedRates (rootKind r) * (t/2)) := by
  intro h
  apply no_common_period t ht (Fintype.card G) Fintype.card_pos
  intro i
  obtain ⟨g,hg⟩ := h (seed i)
  have hs : RootLinkSymbol.support (WilsonRoots.family.link (seed i)) = 1 :=
    (WilsonRoots.link_relations _).2
  rw [RootLinkSymbol.factor_normalized _ _ _ hs,
    SpinRootFamily.seed_kind] at hg
  change ρ g = LocalUnitary.rotation (RootLinkSymbol.matrix (WilsonRoots.link _) 1) _ at hg
  rw [WilsonRoots.link_rest] at hg
  rw [WallCoin.rotation,← hg,← map_pow,pow_card_eq_one,map_one]


/-- Positive counterpart: Wilson's zero-momentum factor is the
restriction of a coherent identity-plus-root-word sum on two copies
of any carrier class. The angle remains an input to that sum.
These copies encode spin contrasts, not the spectator in coinLift. -/
theorem coherent_rest_factor (c : Fin 3) (a : ℝ) :
    let P := (CarrierWeyl.lookup c 0).permMatrix ℂ
    let E := CarrierParity.embedding c
    LocalUnitary.rotation (fromBlocks P 0 0 P) a * fromBlocks E 0 0 E =
      fromBlocks E 0 0 E * WallCoin.rotation a := by
  have h := CarrierWeyl.intertwining c 0
  rw [CarrierWeyl.beta_eq] at h
  dsimp only
  simp only [WallCoin.rotation,LocalUnitary.rotation,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,beta8,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    add_zero,zero_add,h]


/-- The obstruction also holds before taking any momentum symbol.
Periodic shifts keep the normalized Wilson links involutive. -/
theorem periodic_factors_outside (q : ℕ) [NeZero q] {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Matrix (Site q × Sites) (Site q × Sites) ℂ)
    (t : ℝ) (ht : t ≠ 0) :
    ¬ ∀ r : AlignedRootWalk.Root, ∃ g : G, ρ g =
      AlignedWalk.rotate (AlignedRootWalk.hop q WilsonRoots.family.link
        WilsonRoots.family.nilpotent WilsonRoots.family.support_projector r)
        (FixedWalk.fixedRates (rootKind r) * (t/2)) := by
  intro h
  apply no_common_period t ht (Fintype.card G) Fintype.card_pos
  intro i
  let r := seed i
  let H := AlignedRootWalk.hop q WilsonRoots.family.link
    WilsonRoots.family.nilpotent WilsonRoots.family.support_projector r
  have hs : H.matrix * H.matrix = 1 := by
    let d := (shift q r.val).permMatrix ℂ ⊗ₖ WilsonRoots.link r
    have hd : d*d = 0 := by
      simp [d, ← mul_kronecker_mul, (WilsonRoots.link_relations r).1]
    have hu : RootLinkSymbol.support d =
        (1 : Matrix (Site q) (Site q) ℂ) ⊗ₖ RootLinkSymbol.support (WilsonRoots.link r) := by
      simp [RootLinkSymbol.support,d,conjTranspose_kronecker,← mul_kronecker_mul,
        conjTranspose_permMatrix,← Matrix.permMatrix_mul,← kronecker_add]
    change RootLinkSymbol.matrix d 1 * RootLinkSymbol.matrix d 1 = 1
    rw [RootLinkSymbol.square d hd 1 (by simp),hu,(WilsonRoots.link_relations r).2,
      one_kronecker_one]
  obtain ⟨g,hg⟩ := h r
  let a := FixedWalk.fixedRates i * (t/2)
  have hrot : ρ g = LocalUnitary.rotation H.matrix a := by
    rw [hg,show rootKind r = i from SpinRootFamily.seed_kind i]
    exact AlignedWalk.rotate_of_square H hs _
  have hp : (LocalUnitary.rotation H.matrix a)^Fintype.card G = 1 := by
    rw [← hrot,← map_pow,pow_card_eq_one,map_one]
  rw [RotationAlgebra.rotation_nsmul _ hs] at hp
  let b := (Fintype.card G : ℝ) * a
  have he : LocalUnitary.rotation H.matrix b = LocalUnitary.rotation H.matrix (-b) := by
    rw [← RotationAlgebra.rotation_adjoint _ H.hermitian]
    exact hp.trans (by rw [show LocalUnitary.rotation H.matrix b = 1 from hp,conjTranspose_one])
  simp only [LocalUnitary.rotation,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,
    mul_neg,neg_smul,add_right_inj] at he
  have nz : H.matrix ≠ 0 := fun hz => by rw [hz,zero_mul] at hs; exact zero_ne_one hs
  have hz : Real.sin b = 0 := by
    rw [← neg_smul] at he
    have him := congrArg Complex.im (smul_left_injective ℂ nz he)
    simp [-Complex.ofReal_sin] at him
    linarith
  change (WallCoin.rotation a) ^ Fintype.card G = 1
  rw [WallCoin.rotation, RotationAlgebra.rotation_nsmul _ beta8_square]
  have hc : Real.cos b = 1 := by
    change LocalUnitary.rotation H.matrix b = 1 at hp
    have hi := congrArg (fun B : Matrix (Site q × Sites) (Site q × Sites) ℂ =>
      B (0,.inl 0) (0,.inl 0)) hp
    simpa [LocalUnitary.rotation,hz,-Complex.ofReal_cos] using congrArg Complex.re hi
  change LocalUnitary.rotation beta8 b = 1
  simp [LocalUnitary.rotation,hc,hz]


/-- Paper I §4 projects onto time alone. Auxiliary lane labels cannot
separate two payloads at one time. If occurrences are those payloads,
only the ordered candidate fits in one refresh, even with extra lanes. -/
theorem serial_candidates (lanes : ℕ) [NeZero lanes] :
    (∃ f : Fin (order.length + 1) → Fin Delta × Fin lanes,
      Function.Injective (fun i => (f i).1)) ∧
    ¬ ∃ f : Fin ((order ++ order.reverse).length + 1) → Fin Delta × Fin lanes,
      Function.Injective (fun i => (f i).1) := by
  obtain ⟨e⟩ := (serial_iff Delta).1.mpr (by rw [Delta_eq]; decide)
  refine ⟨⟨fun i => (e i,0), e.injective⟩, ?_⟩
  rintro ⟨f,h⟩
  have := (serial_iff Delta).2.mp ⟨⟨_,h⟩⟩
  rw [Delta_eq] at this
  omega

/-- Every active slot already names exactly one service. A separate
registration per ordered occurrence can use distinct active addresses
only by booking existing services. There is room for an injection but
no room for a disjoint additional payload, even using the idle slots. -/
theorem service_budget (R : Refresh) :
    Nonempty (Fin (order.length + 1) ↪ ↥R.active) ∧
    R.active.card - (order.length + 1) = 7 ∧
    ¬ Nonempty ((Service ⊕ Fin (order.length + 1)) ↪ Fin Delta) := by
  rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_coe,
    Function.Embedding.nonempty_iff_card_le, Fintype.card_sum, service_card,
    Channels.channel_total, (refresh_counts R).1, order_complete.1, Delta_eq]
  simp

/-- A time-only serial assignment to active slots is equivalently
an injective service assignment. The schedule supplies the unique
owner of each proposed slot, not the operation performed there. -/
theorem service_assignment {ι : Type} (R : Refresh) (time : ι ↪ ↥R.active) :
    ∃! owner : ι ↪ Service, ∀ i, R.label (owner i) = time i := by
  refine ⟨time.trans R.label.symm.toEmbedding, fun i => R.label.apply_symm_apply _, ?_⟩
  intro owner h
  apply Function.Embedding.ext
  intro i
  exact R.label.injective ((h i).trans (R.label.apply_symm_apply _).symm)


/-- The ordered full pulses have the same obstruction as the split
half-pulses. No coefficient is supplied beyond the kinetic conditions
of fixed_unique. Speed one is the ceiling-saturating light branch. -/
theorem ordered_factors_outside (q : ℕ) [NeZero q] {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Matrix (Site q × Sites) (Site q × Sites) ℂ)
    (a : Fin 3 → ℝ) (hR : a 0 = a 1) (hV : WilsonRoots.velocity a = 1)
    (hI : GenerationIndex.DiracIsotropic a) (t : ℝ) (ht : t ≠ 0) :
    ¬ ∀ r : AlignedRootWalk.Root, ∃ g : G, ρ g =
      AlignedWalk.rotate (AlignedRootWalk.hop q WilsonRoots.family.link
        WilsonRoots.family.nilpotent WilsonRoots.family.support_projector r)
        (a (rootKind r) * t) := by
  rw [FixedWalk.fixed_unique a hR hV hI]
  simpa only [mul_div_cancel_right₀ t (by norm_num : (2 : ℝ) ≠ 0)] using
    periodic_factors_outside q ρ (t * 2) (mul_ne_zero ht (by norm_num))

open Finset PersistenceMechanics PersistenceMechanics.EventCount

/-- The weaker clock symmetry alone gives three orbit prices.
Both the ordered root total and the coin charge are independent
of the traffic convention. Uniform pricing is a special case. -/
theorem orbit_bill (w : AlignedRootWalk.Root → ℝ) (coin : ℝ)
    (inv : ∀ g r, w (rootAction g r) = w r) :
    (order.map w).sum + coin =
      6*w (seed 0) + 6*w (seed 1) + 12*w (seed 2) + coin := by
  have he : w = (fun r => w (seed (rootKind r))) := by
    funext r
    obtain ⟨g,hg⟩ := orbit_hit r
    exact (congrArg w hg.symm).trans (inv g _)
  conv_lhs => rw [he]
  exact congrArg (· + coin) (SpinRootFamily.rate_sum (fun i => w (seed i)))

/-- The 25 booked occurrences cannot replace the 32 leg labels:
any set closed under refresh reversal has even cardinality. -/
theorem word_not_closed (W : Finset Service) (hw : W.card = 25) :
    ∃ s ∈ W, VertexTicks.flipAddr s ∉ W := by
  by_contra! h
  have he : (W.filter fun s => s.2.1 ≠ 0) =
      (W.filter fun s => s.2.1 = 0).image VertexTicks.flipAddr := by
    ext ⟨a,i,k⟩
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hs,hi⟩
      have hi' : i ≠ 0 := hi
      fin_cases i
      · contradiction
      · exact ⟨_,mem_filter.mpr ⟨h _ hs,rfl⟩,rfl⟩
    · rintro ⟨⟨b,j,l⟩,hx,hx'⟩
      obtain ⟨hm,hj⟩ := mem_filter.mp hx
      change j = 0 at hj
      subst j
      rw [← hx']
      exact ⟨h _ hm,by change (1 : Fin 2) ≠ 0; decide⟩
  have hi : Function.Injective VertexTicks.flipAddr := by
    have hh : Function.Involutive VertexTicks.flipAddr := by
      rintro ⟨s,i,c⟩
      simp [VertexTicks.flipAddr]
    exact hh.injective
  have hsum := card_filter_add_card_filter_not (s := W) (fun s => s.2.1 = 0)
  rw [he,card_image_of_injective _ hi] at hsum
  omega

/-- A root step starting in the nonzero reference class stays
eligible for the direct route. In every root orbit this is a
counterexample to inferring a mandatory node leg from the hop label. -/
theorem direct_at_reference (k : Glue) (hk : k ≠ 0) (r : AlignedRootWalk.Root) :
    E8Transfer.ReferenceRouting.Direct k (k + E8Action.ClockAlignment.glueKey r.val) := by
  rw [LineCount.update_preserves_key]
  exact (E8Transfer.ReferenceRouting.direct_iff k k hk hk).mpr rfl

private theorem root_count : Fintype.card AlignedRootWalk.Root = 24 := by
    rw [← card_univ, show (univ : Finset AlignedRootWalk.Root) = order.toFinset by
      ext r; simp [order_complete.2.2 r], List.toFinset_card_of_nodup order_complete.2.1,
      order_complete.1]

/-- Sampling uniformly before or after forgetting the auxiliary
label changes the silent frequency. Both events respect the clock.
Closure on a specified alphabet cannot choose the trial alphabet. -/
theorem silent_trials :
    (∀ g r, rootKind (rootAction g r) = rootKind r) ∧
    prob (univ.filter fun r : AlignedRootWalk.Root => rootKind r = 2) = 1/2 ∧
    prob ({2} : Finset (Fin 3)) = 1/3 := by
  refine ⟨root_kind_invariant, ?_, by norm_num [prob]⟩
  rw [prob, root_kind_counts, root_count]
  change (↑(12 : ℕ) : ℝ) / ↑(24 : ℕ) = _
  norm_num

/-- Uniform offers on the smallest rectangular direction register
leave one third invalid. Sampling the ordered roots instead never
offers an invalid code. Spare codes alone imply no repair charge. -/
theorem code_occupancy (aux : AlignedRootWalk.Root → Fin 12)
    (h : Function.Injective (ReversibleEncoding.encode rootKind aux)) :
    prob (univ.image (ReversibleEncoding.encode rootKind aux)) = 2/3 := by
  rw [prob, card_image_of_injective _ h, card_univ, root_count]
  norm_num [Fintype.card_prod]

/-- The nonorigin corners covered by FixedWalk.fixed_doublers_gapped
occupy seven of eight Boolean addresses. -/
theorem corner_offers :
    let B := univ.filter fun b : Fin 3 → Bool => 1 ≤ WilsonRoots.cornerCount b
    B.card = 7 ∧ prob B = 7/8 := by
  intro B
  have h : B.card = 7 := by decide +kernel
  refine ⟨h, ?_⟩
  rw [prob, h]
  norm_num [Fintype.card_fun]

end ParticleSubstrate.AutomatonRequirements
