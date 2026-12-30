import HadronAction.HeldNucleon
import E8Constants.CarrierChannels

/-!
# The slots of one nucleon and of two

* `same`: two quarks have one packet label exactly if they have the same colour and are both u or both d.
* `fixed`: in the order of the catalogue a proton and a neutron share two labels. `rival`: another order of the colours of the same neutron shares none. **So the catalogue order does not say if two nucleons meet in a slot.**
* `opposite`, `test`, `erases`: exchange the colours of the two alike quarks. The slots that are full stay the same and the singlet changes its sign, so a sum over the orders with equal weights is zero. `retained`: with the part numbers nothing is lost. The way with no part numbers is `HadronSubstrate.ColourNames`.
-/
noncomputable section
namespace HadronTransfer.OverlapSlots
open HadronAction.HeldNucleon HadronSubstrate Nucleon E8Constants PacketGaugeActions

/-- Equality of the packet labels, without any comparison of sites or spins. -/
theorem same (i j : Fin 3) (u v : Quark) :
    channelEquiv (slotChannel i u) = channelEquiv (slotChannel j v) ↔ i = j ∧ u = v := by
  rw [channelEquiv.injective.eq_iff]
  cases u <;> cases v <;> simp [slotChannel, Quark.sign]

theorem fixed : ∀ i j : Fin 3,
    slotChannel i (content .proton i) = slotChannel j (content .neutron j) ↔
      i = j ∧ i ≠ 1 := by decide +kernel

/-- The label of each part for an order of the colours. That the colours of the singlet are read so is supplied: the
catalogue has one fixed order. -/
def labels (n : Nucleon) (x : Colours) (i : Fin 3) : Channels :=
  slotChannel (![x.1,x.2.1,x.2.2] i) (content n i)

/-- Exchange the colours on the two parts with the same flavour. -/
def swapLike (n : Nucleon) (x : Colours) : Colours :=
  match n with
  | .proton => (x.2.1,x.1,x.2.2)
  | .neutron => (x.1,x.2.2,x.2.1)

/-- Keeping the part indices separates the two orders. Forgetting them
and reading only the occupied channels gives identical bits. -/
theorem test (n : Nucleon) :
    (labels n (0,1,2) ≠ labels n (swapLike n (0,1,2))) ∧
    ∀ x : Colours, ∀ j : Channels,
      (∃ i, labels n x i = j) ↔ (∃ i, labels n (swapLike n x) i = j) := by
  constructor
  · cases n
    · exact fun h => (by decide +kernel : labels .proton (0,1,2) 0 ≠ labels .proton (swapLike .proton (0,1,2)) 0) (congrFun h 0)
    · exact fun h => (by decide +kernel : labels .neutron (0,1,2) 1 ≠ labels .neutron (swapLike .neutron (0,1,2)) 1) (congrFun h 1)
  · intro x j
    cases n <;> simp only [Fin.exists_fin_succ, Fin.exists_fin_zero] <;>
      simp [labels, content, swapLike] <;> tauto

theorem opposite (n : Nucleon) (x : Colours) : singlet (swapLike n x) = -singlet x := by
  obtain ⟨a,b,c⟩ := x
  cases n <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [singlet,swapLike,E8Action.ColourSinglet.eps3]

/-- Any equal-weight sum over orders with the same readout erases the singlet. -/
theorem erases (n : Nucleon) (w : Colours → ℂ) (h : ∀ x, w (swapLike n x) = w x) :
    ∑ x, w x * singlet x = 0 := by
  have inv : Function.Involutive (swapLike n) := by intro x; cases n <;> rfl
  have e := Equiv.sum_comp (inv.toPerm) (fun x => w x * singlet x)
  change ∑ x, w (swapLike n x) * singlet (swapLike n x) = ∑ x, w x * singlet x at e
  simp only [h, opposite, mul_neg, Finset.sum_neg_distrib] at e
  linear_combination -e / 2

/-- Retaining the three addresses separates all orders. -/
theorem retained (n : Nucleon) : Function.Injective (labels n) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  have i := congrFun h 0
  have j := congrFun h 1
  have k := congrFun h 2
  simp [labels, slotChannel] at i j k
  exact Prod.ext i (Prod.ext j k)

/-- Both orders occur in the neutron singlet. Only one gives a
channel in common with the displayed proton order. -/
theorem rival :
    singlet (0,1,2) = 1 ∧ singlet (2,0,1) = 1 ∧
    labels .proton (0,1,2) 0 = labels .neutron (0,1,2) 0 ∧
    ∀ i j, labels .proton (0,1,2) i ≠ labels .neutron (2,0,1) j := by
  refine ⟨?_,?_,rfl,?_⟩
  · norm_num [singlet,E8Action.ColourSinglet.eps3]
  · norm_num [singlet,E8Action.ColourSinglet.eps3]
  · decide +kernel

end HadronTransfer.OverlapSlots
