import PMKAutomaton.SpinRootFamily
import PMAction.WallExchange

/-!
# The graded root family does not force the domain-wall Hamiltonian form

This bridge stops at the first test. A homogeneous zero-momentum symbol is
an ordered palindromic product of link rotations around an arbitrary on-site
coin. It is a finite-tick unitary, not a supplied Hermitian Hamiltonian.
The seed transport is the canonical graded transport in SpinRootFamily.

Even the explicit normalized constant member does not force WallExchange.H2.
With identity coin its exact rest path is rotation of wallInvolution, with
angle (6*a0+6*a1+12*a2)*t. This supplies a stronger obstruction than comparing
a unitary with a Hamiltonian: any nonzero real multiple of that rest generator
has a same-chirality inter-wall entry. H2 has zero in that entry for every
link Y and either detuning. Adding a scalar identity offset does not repair
it. The one-flavour comparison below merely aligns the eight existing
coordinates; it does not choose a flavour or generation placement.

Thus covariance alone does not select the beta factor that converts the
canonical wall coefficient into the domain-wall rest hop. The exact map
is recorded in LinkCrossing.domainwall_hop_map. There is no derived Y,
its generation index, detuning or finite list of free Y parameters here.
The 6/6/12 root counts weight a common rest rotation; they do not assign
entries of a flavour matrix. The on-site coin remains an arbitrary path.

Accordingly this module does not identify NativeDetuning's stochastic beta
attempt probability with a classical turn count or apply WallSeesaw.seesaw
and the economy detuning selection to the KA family. Those are conditional
results for their stated domain-wall inputs. A proved kinetic/generator and
mode identification is needed before that application, then a schedule and
action calibration for a workload identification. No kappa_O is fixed by
the graded representation. The maintained 1D reflector in WallRestPhase is
a separate construction and is unchanged.
-/
noncomputable section
namespace PMKAutomaton.WallBridge
open Matrix PMAction ConcreteFermion SpinRootFamily

/-- The actual generic form, with the canonical graded seed transport. -/
theorem rest_product (F : Family) (rate : Root → ℝ) (coin : ℝ → Mat) (t : ℝ) :
    symbol F (fun _ => 1) (fun _ => by simp) rate coin t =
      (AlignedRootWalk.order.map fun r => LocalUnitary.rotation
        (F.link r+(F.link r)ᴴ) (rate r*(t/2))).prod * coin t *
      (AlignedRootWalk.order.reverse.map fun r => LocalUnitary.rotation
        (F.link r+(F.link r)ᴴ) (rate r*(t/2))).prod :=
  rest_matrix F rate coin t

/-- The three orbit rates only weight one common generator in this member. -/
theorem constant_rest (a : Fin 3 → ℝ) (t : ℝ) :
    symbol wallFamily (fun _ => 1) (fun _ => by simp)
      (fun r => a (AlignedRootWalk.rootKind r)) (fun _ => 1) t =
      LocalUnitary.rotation wallInvolution ((6*a 0+6*a 1+12*a 2)*t) := by
  rw [wall_rest, rate_sum]

/-- Reindex a single spectator flavour, without adding any degrees of freedom. -/
def unitIndex : Sites → (Fin 4 × Unit) ⊕ (Fin 4 × Unit) :=
  Sum.map (fun i => (i,())) (fun i => (i,()))

def oneFlavorH2 (delta1 delta2 : ℝ) (Y : Matrix Unit Unit ℂ) : Mat :=
  (WallExchange.H2 0 delta1 delta2 Y).submatrix unitIndex unitIndex

/-- All H2 links have zero same-chirality inter-wall matrix elements. -/
theorem h2_same_chirality_zero {f : Type*} [Fintype f] [DecidableEq f]
    (delta1 delta2 : ℝ) (Y : Matrix f f ℂ) (j k : f) :
    WallExchange.H2 0 delta1 delta2 Y (.inl (0,j)) (.inr (0,k)) = 0 := by
  simp [WallExchange.H2, WallExchange.hop]

/-- The generator of an admitted constant-family rest path is outside H2,
even allowing arbitrary detunings, link and scalar energy offset. -/
theorem weighted_generator_not_h2 (r : ℝ) (hr : r ≠ 0) (offset : ℂ)
    (delta1 delta2 : ℝ) (Y : Matrix Unit Unit ℂ) :
    (r : ℂ) • wallInvolution ≠ offset • (1 : Mat) + oneFlavorH2 delta1 delta2 Y := by
  intro h
  have he := congrArg (fun A : Mat => A (.inl 0) (.inr 0)) h
  have hz : (r : ℂ) = 0 := by
    simpa [wallInvolution_blocks, oneFlavorH2, unitIndex, WallExchange.H2,
      WallExchange.hop] using he
  exact hr (Complex.ofReal_eq_zero.mp hz)

/-- Literal finite-tick equality fails already for the admitted idle unitary. -/
theorem idle_rest_not_h2 (delta1 delta2 : ℝ) (Y : Matrix Unit Unit ℂ) (t : ℝ) :
    symbol wallFamily (fun _ => 1) (fun _ => by simp)
      (fun _ => 0) (fun _ => 1) t ≠ oneFlavorH2 delta1 delta2 Y := by
  rw [wall_zero_rates]
  intro h
  have he := congrArg (fun A : Mat => A (.inl 0) (.inl 0)) h
  norm_num [oneFlavorH2, unitIndex, WallExchange.H2, WallExchange.diag,
    WallExchange.K, beta] at he

end PMKAutomaton.WallBridge
