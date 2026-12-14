import ParticleAction.VacancyProjection
import E8Constants.ReferenceStabilizer
import E8Action.ChargedCurrent

/-! Test the stipulated packet representation against the inventory.
The generator acts on active doublets. The vacancy is on the static wall. -/
namespace ParticleAction.PacketCurrent
open Matrix E8Constants E8Constants.PacketGaugeActions PacketTraceForm
open E8Action.ChargedCurrent ProtocolInventory VacancyProjection

/-- One active colour copy has the same raising coefficient as the
active lepton pair. Different colours do not mix at this vertex. -/
theorem charged_entries (a b : Fin 3) :
    weakGen Tp (.inl (a,0)) (.inl (b,1)) = (if a = b then 1 else 0) ∧
    weakGen Tp (ReferenceAnchor.lepton 0) (ReferenceAnchor.lepton 1) = 1 ∧
    weakGen Tp (.inr (.inl (a,0))) (.inr (.inl (b,1))) = 0 ∧
    weakGen Tp (.inr (.inr (.inr 0))) (.inr (.inr (.inr 1))) = 0 := by
  rw [ReferenceStabilizer.weak_lepton, raising_entries.1]
  simp [weakGen, block, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Compression to the occupied channels leaves the entire weak generator
unchanged. Deleting the sterile slot alone cannot generate a lepton factor. -/
theorem vacancy_invisible (A : Matrix (Fin 2) (Fin 2) ℂ) :
    occupied * weakGen A * occupied = weakGen A := by
  rw [occupied_eq_inventory]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases i with i | i | i | i <;> rcases j with j | j | j | j <;>
    simp [weakGen, block, baseProtocol]
  fin_cases i <;> fin_cases j <;> simp

end ParticleAction.PacketCurrent
