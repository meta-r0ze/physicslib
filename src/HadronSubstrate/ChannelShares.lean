import ParticleAction.Transfer.HalfTurnMixing
import ParticleTransfer.CKM
import PersistenceMechanics.CapacityPartitioning
import E8Substrate.E8Values

/-!
# Shares over the type-preserving quark channels

The 14 type-preserving quark channels are derived in Flavor: 6 colour carriers plus 8 spinor
carriers (`quarkChannels_count`). One unit shared over them gives `1/14` each (`unitShare`); the
half-turn shared over them gives `π/14 = s₁₂` (`halfTurnShare`).

Readings, not derived here: the pion's rest carries one unit share; the K⁰'s rest carries `−χ`
half-turn shares.
-/

noncomputable section
namespace HadronSubstrate.ChannelShares
open E8Substrate.E8Values

/-- The type-preserving quark channels: 6 colour carriers plus 8 spinor carriers. -/
def quarkChannels : ℕ := 14

theorem quarkChannels_count :
    (Finset.univ.filter fun v => E8Constants.CarrierRepresentation.onLepton v = false).card
      + Fintype.card (E8Action.CarrierEvents.Carrier 1) = quarkChannels := by
  simpa [quarkChannels] using ParticleAction.Transfer.HalfTurnMixing.quark_channels

theorem quarkChannels_eq : (quarkChannels : ℝ) = (nu : ℝ) - (chi : ℝ) := by
  norm_num [quarkChannels, nu, chi]

/-- One unit shared over the 14 quark channels. -/
def unitShare : ℝ := 1 / (quarkChannels : ℝ)

theorem unitShare_symmetric (f : Fin quarkChannels → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin quarkChannels), ∀ i, f (σ i) = f i)
    (htot : ∑ i, f i = 1) (i : Fin quarkChannels) : f i = unitShare := by
  simpa [unitShare] using
    PersistenceMechanics.CapacityPartitioning.symmetric_share_unit
      (N := quarkChannels) (by norm_num [quarkChannels]) f hsym htot i

/-- The half-turn shared over the 14 quark channels. -/
def halfTurnShare : ℝ := Real.pi / (quarkChannels : ℝ)

theorem halfTurnShare_symmetric (f : Fin quarkChannels → ℝ)
    (hsym : ∀ σ : Equiv.Perm (Fin quarkChannels), ∀ i, f (σ i) = f i)
    (htot : ∑ i, f i = Real.pi) (i : Fin quarkChannels) : f i = halfTurnShare := by
  have h := PersistenceMechanics.CapacityPartitioning.symmetric_share
    (N := quarkChannels) (by norm_num [quarkChannels]) f Real.pi hsym htot i
  simpa [halfTurnShare] using h

theorem halfTurnShare_eq_s12 : halfTurnShare = ParticleTransfer.CKM.s12 := by
  simp [halfTurnShare, ParticleTransfer.CKM.s12, quarkChannels]

end HadronSubstrate.ChannelShares
