import ParticleSubstrate.SubstrateSchedule
import ParticleSubstrate.SpinRootFamily
import E8Constants.ReferenceLink
import E8Constants.TableConsequences
import E8Constants.CarrierChannels

/-!
# Direction and ownership in the ordered tick

Paper I distinguishes input and output per sector. A common traffic
orientation across sectors is additional to the local class ordering.
Paper V's singlet channel, a reserved cell and a visit are different
objects. Count visits only after the proposed identification.
-/
noncomputable section
namespace ParticleSubstrate.TollBooking
open SubstrateSchedule AlignedRootWalk E8Constants E8Constants.CarrierRepresentation
open Finset

/-- Even independently renaming the two local directions in each
sector gives sixteen addresses per traffic direction. -/
theorem traffic (name : Fin 2 → Equiv.Perm (Fin 2)) (d : Fin 2) :
    (univ.filter fun x : Service => name x.1 x.2.1 = d).card = 16 := by
  let f : Fin 2 × Fin E8Substrate.Channels.channelCapacity → Service :=
    fun x => (x.1,(name x.1).symm d,x.2)
  have he : (univ.filter fun x : Service => name x.1 x.2.1 = d) = univ.image f := by
    ext ⟨s,i,k⟩
    simp [f, eq_comm]
    rw [Equiv.eq_symm_apply,eq_comm]
  have hi : Function.Injective f := fun x y h =>
    congrArg (fun z : Service => (z.1,z.2.2)) h
  rw [he,card_image_of_injective _ hi]
  simp [E8Substrate.Channels.channel_capacity.1]

variable {o : Choice}

/-- The vector class is the least non-omitted class. Both sectors
therefore use address zero for it in the canonical local ordering. -/
theorem vector_first (C : VectorChart o) (s : Fin 2) : C.dir s = 0 := by
  have h := C.vectorClass s ⟨0, by rw [E8Substrate.Channels.channel_capacity.1]; decide⟩
  unfold serviceClass at h
  change (finSuccAboveEquiv (o s) (C.dir s)).val = 0 at h
  generalize o s = i at h
  generalize C.dir s = j at *
  fin_cases i <;> fin_cases j <;> revert h <;> decide

/-- Two visits per sector. Their traffic directions depend exactly
on where the two local zero addresses are sent. -/
theorem axis_traffic (C : VectorChart o) (name : Fin 2 → Equiv.Perm (Fin 2))
    (d : Fin 2) :
    (C.axisBooking.filter fun x => name x.1 x.2.1 = d).card =
      (if name 0 0 = d then 2 else 0) + (if name 1 0 = d then 2 else 0) := by
  rw [VectorChart.axisBooking,filter_image,card_image_of_injective _ C.inj]
  simp only [VectorChart.key,vector_first]
  rw [filter_product_left (p := fun s => name s 0 = d),card_product,lepton_axis_split.2]
  rw [Finset.card_filter]
  rw [Fin.sum_univ_two]
  simp [add_mul,ite_mul]

/-- No clock-preserving invariant orientation of opposite silent roots.
Opposites in one clock orbit have equal invariant labels or weights.
Closure needs no transitivity claim across different root kinds. -/
theorem silent_obstruction {α : Type*} (side : Root → α)
    (inv : ∀ g r, side (rootAction g r) = side r) :
    ∀ r, rootKind r = 2 → side (SpinRootFamily.negative r) = side r := by
  intro r hr
  obtain ⟨g,hg⟩ := (same_orbit_iff r (SpinRootFamily.negative r)).mpr
    (by rw [SpinRootFamily.negative_kind,hr]; rfl)
  rw [← hg,inv]


/-- Any chosen separation of antipodes has equal halves. The clock
alone cannot supply such a separation by silent_obstruction. -/
theorem paired_halves (side : Root → Fin 2)
    (opp : ∀ r, side (SpinRootFamily.negative r) ≠ side r) (d : Fin 2) :
    (univ.filter fun r => side r = d).card = 12 := by
  have hi : Function.Involutive SpinRootFamily.negative := by
    intro r
    apply Subtype.ext
    exact neg_neg _
  have he : (univ.filter fun r => side r ≠ d) =
      (univ.filter fun r => side r = d).image SpinRootFamily.negative := by
    ext r
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      exact ⟨SpinRootFamily.negative r,by have := opp r; omega,hi r⟩
    · rintro ⟨s,hs,rfl⟩
      rw [← hs]; exact opp s
  have h := card_filter_add_card_filter_not (s := univ) (fun r => side r = d)
  have hc : (univ : Finset Root).card = 24 := by
    rw [show (univ : Finset Root) = order.toFinset by ext r; simp [order_complete.2.2 r],
      List.toFinset_card_of_nodup order_complete.2.1, order_complete.1]
  rw [he,card_image_of_injective _ hi.injective,hc] at h
  omega

open ReferenceStabilizer PacketTraceForm ReferenceLink

/-- A tone required to be fixed by every gauge generator can only
use channel 16. Its payload job survives. This says nothing about
whether an extra visit is needed or how many copies of the table run. -/
theorem pilot (P : TableConsequences.Premises) (c : PacketGaugeActions.Channels)
    (fixed : ∀ A B, Fixes (weakGen A) c ∧ Fixes (colourGen B) c ∧ Fixes hyperGen c) :
    PacketGaugeActions.channelIndex c = 15 ∧ CarrierChannels.wall c = false ∧
    RequirementTable.ty (PacketGaugeActions.channelIndex c) = .n ∧
    P.f (.payload (PacketGaugeActions.channelIndex c)) = .hyper ∧
    ReferenceEconomy.extraCost .L < ReferenceEconomy.extraCost .n := by
  rw [sterile_unique c fixed]
  refine ⟨rfl,rfl,rfl,TableConsequences.sterile_included P,?_⟩
  have h := ReferenceEconomy.overhead_pos
  norm_num [ReferenceEconomy.extraCost,ReferenceEconomy.servedCount]
  linarith

/-- On the vector service chart the positive axis sign is already
booked. Interpreting it as the right packet role overlaps the sterile
slot. On the left both signs instead have the reserved L type. -/
theorem axis_role (C : VectorChart o) (s : Fin 2) (v : V)
    (ha : onLepton v = true) (hp : positive v = true) :
    C.key (s,v) ∈ C.axisBooking ∧ leftType v = .L ∧ rightType v = .n := by
  exact ⟨(C.booked s v).mpr ha,by simp [leftType,ha],by simp [rightType,ha,hp]⟩


/-- Raw directions give 4/0. A 2/2 split requires and suffices for
opposite traffic conventions across the two sectors. -/
theorem balanced_iff (C : VectorChart o) (name : Fin 2 → Equiv.Perm (Fin 2)) :
    (∀ d, (C.axisBooking.filter fun x => name x.1 x.2.1 = d).card = 2) ↔
      name 0 0 ≠ name 1 0 := by
  simp_rw [axis_traffic]
  generalize name 0 0 = a
  generalize name 1 0 = b
  fin_cases a <;> fin_cases b <;> decide

/-- With shared local numbering the vector side is full after
twelve roots and the four axis services. A disjoint tone cannot
fit there. The sole additional coin would have to use side one. -/
theorem raw_budget (C : VectorChart o) (side : Root → Fin 2)
    (opp : ∀ r, side (SpinRootFamily.negative r) ≠ side r) (coin : Fin 2) :
    (∀ d : Fin 2, (univ.filter fun r => side r = d).card +
      (C.axisBooking.filter fun x => x.2.1 = d).card +
      (if coin = d then 1 else 0) ≤ 16) ↔ coin = 1 := by
  have ha (d : Fin 2) : (C.axisBooking.filter fun x => x.2.1 = d).card =
      (if (0 : Fin 2) = d then 2 else 0) + (if (0 : Fin 2) = d then 2 else 0) :=
    axis_traffic C (fun _ => Equiv.refl _) d
  simp_rw [paired_halves side opp,ha]
  fin_cases coin <;> decide

/-- Even granting one separate tone per direction and a balanced
axis split, a single coin leaves one address on the opposite side. -/
theorem balanced_residue (C : VectorChart o) (name : Fin 2 → Equiv.Perm (Fin 2))
    (flip : name 0 0 ≠ name 1 0) (side : Root → Fin 2)
    (opp : ∀ r, side (SpinRootFamily.negative r) ≠ side r) (coin d : Fin 2) :
    (univ.filter fun x : Service => name x.1 x.2.1 = d).card -
      ((univ.filter fun r => side r = d).card +
       (C.axisBooking.filter fun x => name x.1 x.2.1 = d).card +
       1 + (if coin = d then 1 else 0)) = if coin = d then 0 else 1 := by
  rw [traffic,paired_halves side opp, (balanced_iff C name).mpr flip d]
  split <;> decide


/-- Antipodes can be separated once an arbitrary ordering is supplied.
The six forward roots take side zero and the six backward roots take
side one. Only silent pairs use the ordering. -/
theorem orientation_exists : ∃ side : Root → Fin 2,
    (∀ r, side (SpinRootFamily.negative r) ≠ side r) ∧
    (∀ r, rootKind r = 0 → side r = 0) ∧ (∀ r, rootKind r = 1 → side r = 1) := by
  let e := Fintype.equivFin Root
  have hn : ∀ r : Root, SpinRootFamily.negative r ≠ r := by decide +kernel
  refine ⟨fun r => if rootKind r = 0 then 0 else if rootKind r = 1 then 1 else
      if e r < e (SpinRootFamily.negative r) then 0 else 1, ?_,
      fun r h => by simp [h], fun r h => by simp [h]⟩
  intro r
  have hi : SpinRootFamily.negative (SpinRootFamily.negative r) = r :=
    Subtype.ext (neg_neg _)
  have hd := e.injective.ne (hn r)
  simp only [SpinRootFamily.negative_kind,hi]
  generalize rootKind r = k
  fin_cases k <;> norm_num
  split_ifs <;> omega

/-- With common local names, *every* side-one address can host the
sole coin as far as counts go. After removing it and the axis booking,
the root injections have codomain sizes 12 and 15 respectively.
Thus side zero is exhausted and three addresses on side one remain.
No matrix-to-service action is assumed or inferred by an embedding. -/
theorem coin_freedom (C : VectorChart o) (side : Root → Fin 2)
    (opp : ∀ r, side (SpinRootFamily.negative r) ≠ side r)
    (coin : Service) (hc : coin.2.1 = 1) (d : Fin 2) :
    let free := ((univ.filter fun x : Service => x.2.1 = d) \
      C.axisBooking).erase coin
    free.card = (if d = 0 then 12 else 15) ∧
      Nonempty (↥(univ.filter fun r => side r = d) ↪ ↥free) := by
  let S := fun j : Fin 2 => univ.filter fun x : Service => x.2.1 = j
  have hs (j) : (S j).card = 16 := traffic (fun _ => Equiv.refl _) j
  have sub : C.axisBooking ⊆ S 0 := by
    intro x hx
    obtain ⟨⟨s,v⟩,_,rfl⟩ := mem_image.mp hx
    simp [S,VectorChart.key,vector_first]
  have hz : coin ∉ S 0 := by simp [S,hc]
  have h0 : ((S 0 \ C.axisBooking).erase coin).card = 12 := by
    rw [erase_eq_of_notMem (fun h => hz (mem_sdiff.mp h).1),
      card_sdiff_of_subset sub,hs,C.axis_card,E8Substrate.E8Values.D_eq]
  have h1 : ((S 1 \ C.axisBooking).erase coin).card = 15 := by
    have he : S 1 \ C.axisBooking = S 1 := by
      ext x
      rw [mem_sdiff,and_iff_left_iff_imp]
      intro hx ha
      have h := sub ha
      simp [S] at hx h
      omega
    rw [he,card_erase_of_mem (by simp [S,hc]),hs]
  dsimp only
  rw [Function.Embedding.nonempty_iff_card_le,Fintype.card_coe,Fintype.card_coe,
    paired_halves side opp]
  fin_cases d
  · exact ⟨h0,le_of_eq h0.symm⟩
  · exact ⟨h1,le_trans (by decide : 12 ≤ 15) (le_of_eq h1.symm)⟩




/-- Count the ordered word once per refresh with one coin and separate
axis visits. The residual admits the word and every injection gives
the same Toll and slack, with no choice of a distinguished address. -/
theorem ordered_count (C : VectorChart o) :
    (∀ side : Root → Fin 2, (∀ r, side (SpinRootFamily.negative r) ≠ side r) →
      ∀ d, (univ.filter fun r => side r = d).card = 12) ∧
    C.axisBooking.card = 4 ∧
    Nonempty (Fin (order.length + 1) ↪ ↥(remaining C.axisBooking)) ∧
    ∀ f : Fin (order.length + 1) ↪ ↥(remaining C.axisBooking),
      (univ.map f).card = 25 ∧ (univ \ univ.map f).card = 3 := by
  refine ⟨paired_halves, C.axis_card.trans E8Substrate.E8Values.D_eq, ?_, ?_⟩
  · rw [Function.Embedding.nonempty_iff_card_le,Fintype.card_fin,Fintype.card_coe,
      C.residual,order_complete.1]
    decide
  · intro f
    rw [card_sdiff_of_subset (subset_univ _),card_map,card_univ,card_univ,
      Fintype.card_fin,Fintype.card_coe,C.residual,order_complete.1]
    decide


/-- Bare ChannelSymmetry.gen 9 swaps sectors with the carrier
unchanged. Requiring the same direction label under this swap is
equivalent to agreeing on the vector stream, since there are only
two directions. The aligned clock group preserves each sector. -/
theorem swap_test (name : Fin 2 → Equiv.Perm (Fin 2)) :
    (∀ i, name 0 i = name 1 i) ↔ name 0 0 = name 1 0 := by
  refine ⟨fun h => h 0, fun h i => ?_⟩
  by_cases hi : i = 0
  · exact hi.symm ▸ h
  · have a := (name 0).injective.ne hi
    have b := (name 1).injective.ne hi
    omega

/-- Normalize sector A's vector direction to zero. The two relative
conventions both exist. Only the first preserves the label under the
bare sector swap. -/
theorem both_names :
    ∀ b : Fin 2, ∃ name : Fin 2 → Equiv.Perm (Fin 2),
      name 0 0 = 0 ∧ name 1 0 = b := by
  intro b
  exact ⟨fun s => if s = 0 then Equiv.refl _ else Equiv.swap 0 b,
    rfl,by simp⟩

/-- No second debit for a pilot. An admissible count leaves three
services in total, distributed according to the relative convention.
The coin is forced to side one only in the shared convention. -/
theorem directional_residue (C : VectorChart o) (name : Fin 2 → Equiv.Perm (Fin 2))
    (ha : name 0 0 = 0) (coin : Fin 2) :
    let used := fun d : Fin 2 => 12 +
      (C.axisBooking.filter fun x => name x.1 x.2.1 = d).card +
      (if coin = d then 1 else 0)
    (∀ d, used d ≤ 16) ↔
      (name 1 0 = 0 ∧ coin = 1 ∧ 16 - used 0 = 0 ∧ 16 - used 1 = 3) ∨
      (name 1 0 = 1 ∧ ∀ d, 16 - used d = if coin = d then 1 else 2) := by
  dsimp only
  simp_rw [axis_traffic,ha]
  generalize name 1 0 = b
  fin_cases b <;> fin_cases coin <;> decide

end ParticleSubstrate.TollBooking
