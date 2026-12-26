import CriticalEmbedding.Feedback.Neon2TwoPartitionDetPricing

noncomputable section
set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

open CriticalEmbedding.Phase1 CriticalEmbedding.Reference CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint CriticalEmbedding.Coefficients.FlagStarRows.Equatorial CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint CriticalEmbedding.Coefficients.AngularPolynomial CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection CriticalEmbedding.Incidence.ActualCopies CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget

universe u

theorem twoPartition_nested_finset_bound {L : Type*} [Fintype L]
    {R : L → Bool → Type*} (rooms : ∀ i s, Finset (R i s))
    {C : ∀ i s, rooms i s → Type*} (centers : ∀ i s r, Finset (C i s r))
    {P : ∀ i s (r : rooms i s), centers i s r → ℝ → Prop}
    (hmono : ∀ i s r c x y, x ≤ y → P i s r c x → P i s r c y)
    (hcell : ∀ i s r c, ∃ fee : ℝ, 1 ≤ fee ∧ P i s r c fee) :
    ∃ conversion : ℝ, 0 ≤ conversion ∧ ∀ i s r c, P i s r c conversion := by
  choose cost one hP using hcell
  have hnn : ∀ i s r c, 0 ≤ cost i s r c := fun i s r c => zero_le_one.trans (one i s r c)
  let Br := fun i s (r : rooms i s) => ∑ c ∈ (centers i s r).attach, cost i s r c
  let Bs := fun i s => ∑ r ∈ (rooms i s).attach, Br i s r
  have hBr : ∀ i s r, 0 ≤ Br i s r := fun i s r => Finset.sum_nonneg fun c _ => hnn i s r c
  have hBs : ∀ i s, 0 ≤ Bs i s := fun i s => Finset.sum_nonneg fun r _ => hBr i s r
  refine ⟨∑ i : L, (Bs i false + Bs i true),
    Finset.sum_nonneg fun i _ => add_nonneg (hBs i false) (hBs i true), fun i s r c => ?_⟩
  have h1 : cost i s r c ≤ Br i s r := Finset.single_le_sum (fun x _ => hnn i s r x) (Finset.mem_attach _ c)
  have h2 : Br i s r ≤ Bs i s := Finset.single_le_sum (fun x _ => hBr i s x) (Finset.mem_attach _ r)
  have h3 : Bs i s ≤ Bs i false + Bs i true := by
    cases s
    · exact le_add_of_nonneg_right (hBs i true)
    · exact le_add_of_nonneg_left (hBs i false)
  have h4 : Bs i false + Bs i true ≤ ∑ j : L, (Bs j false + Bs j true) :=
    Finset.single_le_sum (fun j _ => add_nonneg (hBs j false) (hBs j true)) (Finset.mem_univ i)
  exact hmono i s r c _ _ (((h1.trans h2).trans h3).trans h4) (hP i s r c)

theorem twoPartition_convert_single_cell_of_eq
    {n m h N : ℕ} {M : Type u} {A : Type*} {S : Type} {F : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → CriticalEmbedding.E N} {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N - n))}
    {B : Set A} {mat : A → M}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (E n)}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (m + 1) × CriticalEmbedding.E N)}
    {angular : A → E n →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m + 1) × CriticalEmbedding.E N)}
    {σ : A → S} {sg : A → ℝ} {r r' : ℝ}
    {laws : B → ∀ d, Measure (NativeMarkSource 96 d)} {bodies : B → ∀ d, Set (NativeMarkSource 96 d)}
    {room : ReferenceOutputRoom f B mat names}
    {T : ReferenceOutputRoom.SamplingTemplate room j₀ met eb packet angular σ sg laws bodies r}
    {TH : ReferenceOutputRoom.SamplingTemplate room j₀ met eb packet angular σ sg laws bodies r'}
    {hr' : 0 < r'} {hle : r' ≤ r} (hT : TH = T.smaller r' hr' hle)
    (win : T.QuadraticWindows) (smoothShape : ContinuousOn packet B)
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ F)
    (c : TH.centers) (regDual : Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (rowBasis : Basis (Fin n) ℝ (TH.nominatedShape c).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ TH.window c,
      ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E h),
        ‖B₁ - outputOrbitShape (room.shape packet) w‖ ≤ r / 2 →
        Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
        |(nativeRegisteredPencilMatrix j₀ regDual
          (fun l => rankQKernelGraph (TH.nominatedShape c) B₁ (rowBasis l)) ξ).det| ≤
          fee * |(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
  subst hT
  have hcont : ContinuousOn (outputOrbitShape (room.shape packet))
      (room.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)) := by
    apply continuous_snd.continuousOn.clm_comp
    apply (room.continuousCarrier.clm_comp (smoothShape.mono room.subset)).comp continuous_fst.continuousOn
    exact fun _ hz => hz.1
  by_cases full : Function.Surjective (T.nominatedShape c)
  · have hprice := twoPartition_registered_material_center_price T win c full hcont dual regDual basis rowBasis
    apply Exists.elim hprice; intro fee hfee
    exact ⟨fee, hfee.1, fun w hw B₁ close _ => hfee.2 w hw B₁ close⟩
  · exact ⟨1, le_rfl, fun _ _ _ _ onto frame _ =>
      (full (twoPartition_nominal_onto_of_live_kernel rowBasis basis frame onto)).elim⟩

end CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
