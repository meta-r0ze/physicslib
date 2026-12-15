import HadronAction.ClosedHold

open HadronSubstrate HadronAction HadronAction.ClosedHold
open ParticleConstants.SupportDimension ParticleConstants.RegulationForcing

-- The old global admission hypothesis really is impossible.
example (x : Composite) :
    ¬ SupportedDisplaceable geometricDimension (heldDim x) (admitted x) := by
  intro h
  have he : Sum.inl () ∈ eligible geometricDimension (heldDim x) (topTier x + 1) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simp [heldDim, kind, geometricDimension]⟩
  have hm := h (topTier x + 1) he
  simp [admitted] at hm

-- The remaining premise has an explicit witness for every composite.
example (x : Composite) : TierPersistence channels (regulates x) (admitted x) := by
  intro n
  apply (restores_iff_coverage _ _).2
  intro c hc
  by_cases hn : n ≤ topTier x
  · have hdim : geometricDimension (kind c) ≤ n := by
      simpa [admitted, hn] using hc
    have htop : n ≤ 2 := by
      have : topTier x ≤ 2 := by unfold topTier; split_ifs <;> omega
      omega
    rcases c with u | c
    · cases u
      by_cases h0 : n = 0
      · subst n
        apply Finset.mem_union_right
        simp [regulates, unitCoordinates]
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        exact ⟨0, by simp; omega, by simp [regulates, unitCoordinates]⟩
    · rcases c with c | w | b
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        simp [channels, ParticleConstants.LeadingMultiplicity.channelLabels]
      · have h1 : 1 ≤ n := by simpa [kind, geometricDimension] using hdim
        by_cases hnow : n = 1
        · subst n
          apply Finset.mem_union_right
          simp [regulates, configurations, ParticleConstants.LeadingMultiplicity.wireLabels]
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          apply Finset.mem_biUnion.mpr
          refine ⟨1, by simp; omega, ?_⟩
          simp [regulates, configurations, ParticleConstants.LeadingMultiplicity.wireLabels]
      · have h2 : n = 2 := by simp [kind, geometricDimension] at hdim; omega
        subst n
        have hx : HadronForm.Closes x := by
          by_contra hx
          simp [topTier, hx] at hn
        apply Finset.mem_union_right
        fin_cases b <;>
          simp [regulates, hx, boundaries, ParticleConstants.LeadingMultiplicity.boundaryLabels]
  · simp [admitted, hn] at hc

#print axioms ParticleConstants.RegulationForcing.forced_fresh_bounded
#print axioms HadronAction.ClosedHold.regulates_forced
