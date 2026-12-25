import CriticalEmbedding.Feedback.Neon2TwoPartitionDetPricing

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 20000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open scoped AtlasParameterInstances

private theorem exists_finset_upper_mp {α : Type*} (s : Finset α) (f : s → ℝ)
    (hf : ∀ x : s, 0 ≤ f x) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : s, f x ≤ B :=
  ⟨∑ x ∈ s.attach, f x,
   Finset.sum_nonneg fun x _ => hf x,
   fun x => Finset.single_le_sum (fun y _ => hf y) (Finset.mem_attach s x)⟩

universe u v

/-- Abstract finite-family material-center determinant conversion over arbitrary rooms and
sampling templates (completely decoupled from `OriginalTerminalTemplates` / `nominalUnitChartCore`),
parameterized directly for the shrunken template `(tmpl i side room).smaller r' hr' hle` while
retaining the full `r / 2` closeness radius of `tmpl`. -/
theorem twoPartition_abstract_convert_cell_bound
    {n m h N : ℕ} {M : Type u} {L : Type v} {A : Type*} {S : Type} {F : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → CriticalEmbedding.E N} {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N - n))}
    {B : L → Set A} {mat : L → A → M}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Basis (Fin n) ℝ (E n)}
    {packet : L → A → S →L[ℝ] (CriticalEmbedding.E (m + 1) × CriticalEmbedding.E N)}
    {angular : L → A → E n →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m + 1) × CriticalEmbedding.E N)}
    {σ : L → A → S} {sg : L → Bool → A → ℝ} {r r' : ℝ}
    {laws : ∀ i : L, B i → ∀ d, Measure (NativeMarkSource 96 d)}
    {bodies : ∀ i : L, B i → ∀ d, Set (NativeMarkSource 96 d)}
    (rooms : ∀ i : L, Bool → Finset (ReferenceOutputRoom f (B i) (mat i) names))
    (tmpl : ∀ (i : L) (side : Bool) (room : rooms i side),
      ReferenceOutputRoom.SamplingTemplate room.val j₀ met eb
        (packet i) (angular i) (σ i) (sg i side) (laws i) (bodies i) r)
    (hr' : 0 < r') (hle : r' ≤ r)
    (windows : ∀ i side room, (tmpl i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packet i) (B i))
    (dual : Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Basis (Fin n) ℝ F)
    (registeredDual : (Σ i : L, Σ side : Bool, Σ room : rooms i side,
        ((tmpl i side room).smaller r' hr' hle).centers) →
      Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (rows : (u : Σ i : L, Σ side : Bool, Σ room : rooms i side,
        ((tmpl i side room).smaller r' hr' hle).centers) →
      Basis (Fin n) ℝ (((tmpl u.1 u.2.1 u.2.2.1).smaller r' hr' hle).nominatedShape u.2.2.2).ker) :
    ∃ conversion : ℝ, 0 ≤ conversion ∧
      ∀ (i : L) (side : Bool) (room : rooms i side)
        (c : ((tmpl i side room).smaller r' hr' hle).centers),
        ∀ w ∈ ((tmpl i side room).smaller r' hr' hle).window c,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E h),
          ‖B₁ - outputOrbitShape (room.val.shape (packet i)) w‖ ≤ r / 2 →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
          |(nativeRegisteredPencilMatrix j₀ (registeredDual ⟨i, side, room, c⟩)
            (fun l => rankQKernelGraph
              (((tmpl i side room).smaller r' hr' hle).nominatedShape c) B₁
              (rows ⟨i, side, room, c⟩ l)) ξ).det| ≤
            conversion * |(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
  let Idx := Σ i : L, Σ side : Bool, Σ room : rooms i side,
    ((tmpl i side room).smaller r' hr' hle).centers
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ ((tmpl u.1 u.2.1 u.2.2.1).smaller r' hr' hle).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E h),
          ‖B₁ - outputOrbitShape (u.2.2.1.val.shape (packet u.1)) w‖ ≤ r / 2 →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ (E n),
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l => rankQKernelGraph
              (((tmpl u.1 u.2.1 u.2.2.1).smaller r' hr' hle).nominatedShape u.2.2.2) B₁
              (rows u l)) ξ).det| ≤
            fee * |(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    let T := tmpl u.1 u.2.1 u.2.2.1
    let c : T.centers := u.2.2.2
    have hcont : ContinuousOn (outputOrbitShape (u.2.2.1.val.shape (packet u.1)))
        (u.2.2.1.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)) := by
      apply continuous_snd.continuousOn.clm_comp
      apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
        continuous_fst.continuousOn
      exact fun _ hz => hz.1
    by_cases full : Function.Surjective (T.nominatedShape c)
    · have hprice := twoPartition_registered_material_center_price T (windows u.1 u.2.1 u.2.2.1) c
        full hcont dual (registeredDual u) basis (rows u)
      apply Exists.elim hprice; intro fee hfee
      exact ⟨fee, hfee.1, fun w hw B₁ close _ => hfee.2 w hw B₁ close⟩
    · exact ⟨1, le_rfl, fun _ _ _ _ onto frame _ =>
        (full (twoPartition_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  have costNN (i : L) (s : Bool) (room : rooms i s)
      (c : ((tmpl i s room).smaller r' hr' hle).centers) :
      0 ≤ cost ⟨i, s, room, c⟩ := zero_le_one.trans (one ⟨i, s, room, c⟩)
  have hRoom (i : L) (s : Bool) (room : rooms i s) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ c : ((tmpl i s room).smaller r' hr' hle).centers,
        cost ⟨i, s, room, c⟩ ≤ B :=
    exists_finset_upper_mp (((tmpl i s room).smaller r' hr' hle).centers)
      (fun c => cost ⟨i, s, room, c⟩) (costNN i s room)
  choose B_room hB_room_nn hB_room using hRoom
  have hSide (i : L) (s : Bool) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ room : rooms i s, B_room i s room ≤ B :=
    exists_finset_upper_mp (rooms i s) (B_room i s) (hB_room_nn i s)
  choose B_side hB_side_nn hB_side using hSide
  let B_chart (i : L) : ℝ := max (B_side i false) (B_side i true)
  have hB_chart_nn (i : L) : 0 ≤ B_chart i := le_trans (hB_side_nn i false) (le_max_left _ _)
  let conversion : ℝ := 1 + ∑ i : L, B_chart i
  have nn : 0 ≤ conversion :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hB_chart_nn i)
  refine ⟨conversion, nn, ?_⟩
  intro i s room c w hw B₁ hclose onto frame ξ
  have h1 : cost ⟨i, s, room, c⟩ ≤ B_room i s room := hB_room i s room c
  have h2 : B_room i s room ≤ B_side i s := hB_side i s room
  have h3 : B_side i s ≤ B_chart i := by
    cases s
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h4 : B_chart i ≤ ∑ j : L, B_chart j :=
    Finset.single_le_sum (fun j _ => hB_chart_nn j) (Finset.mem_univ i)
  have hle : cost ⟨i, s, room, c⟩ ≤ conversion :=
    (((h1.trans h2).trans h3).trans h4).trans (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1))
  exact (comparison ⟨i, s, room, c⟩ w hw B₁ hclose onto frame ξ).trans
    (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

end CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
