import CriticalEmbedding.Installation.TerminalActiveSignedWindows
import CriticalEmbedding.Installation.TerminalSignedTemplates
import CriticalEmbedding.Installation.TerminalPhysicalOwnerWindows
import CriticalEmbedding.Installation.TerminalPairedParameters
import CriticalEmbedding.Installation.TerminalFrameTransport
import CriticalEmbedding.Installation.TerminalPerturbedShell
import CriticalEmbedding.Installation.TerminalParameterMasks
import CriticalEmbedding.Installation.TerminalSignedCells
import CriticalEmbedding.Installation.TerminalChartExtensions
import CriticalEmbedding.Installation.TerminalStressMetric
import CriticalEmbedding.Installation.TerminalFundedDomains
import CriticalEmbedding.Installation.TerminalPlacedStrain
import CriticalEmbedding.Installation.TerminalNormalRoomJets
import CriticalEmbedding.Installation.TerminalNominalMeanCharts
import CriticalEmbedding.Installation.TerminalSynthesisJetBudget
import CriticalEmbedding.Installation.TerminalNominalTensorFloor
import CriticalEmbedding.Installation.TerminalNormalShapeRecovery
import CriticalEmbedding.Installation.TerminalAppliedMeanChart
import CriticalEmbedding.Installation.TerminalPerformedReference
import CriticalEmbedding.Installation.TerminalPhysicalSampling
import CriticalEmbedding.Installation.TerminalShapeSamplingEstimates
import CriticalEmbedding.Installation.TerminalSampleGauge
import CriticalEmbedding.Coefficients.NativeBufferedGaussianData
import CriticalEmbedding.Coefficients.NativeEmbeddedInitialMetric
import CriticalEmbedding.Coefficients.NativeInstalledEndpointData
import CriticalEmbedding.Coefficients.NativeGaussianFullShapeGroup
import CriticalEmbedding.Installation.GroupedTerminalMarkAtlas
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows
import CriticalEmbedding.Coefficients.NativeMeasuredShapeInputs
import CriticalEmbedding.Coefficients.NativeFundedLowShapeColumns
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers
import CriticalEmbedding.Convergence.PhysicalInstalledJetBalance
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Endpoint.NativeAngularGround
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import GlobalEmbedding.Paper.FinitePositiveSpanStability
import Mathlib.Data.Set.Sigma
import Upgrade.RankQSchurRank

/-!
# Angular energy and spatial quadrature on terminal rooms

Standalone abstract angular-ground positivity, supported mean covers,
radial column quadrature, and fixed-site forcing constructions extracted
from `TerminalSampledShape.lean` to eliminate outer section-variable bloat.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms MeasureTheory
open scoped Classical BigOperators ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace TensorProduct Bundle MeasureTheory NNReal ENNReal Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation _root_.CriticalEmbedding.Endpoint
  CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
  CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
  CriticalEmbedding.SignedPencils SignedPencilScratch Module GlobalEmbedding.Upgrade

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

private local instance angularEnergyFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

section AngularEnergy

open CriticalEmbedding.NewBatch06
open scoped ComplexOrder MatrixOrder

variable {k : ℕ} {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {Fbar : M→CriticalEmbedding.E (criticalDim n)}
  {scale : ℝ} (N : NormalMeanChart Fibre k Fbar ep scale)

private theorem native_ground_coefficient_zero {y : Model} (hy : y∈N.domain)
    (f : StrongDual ℝ (CriticalEmbedding.E k))
    (off : N.frame y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm f)=0) : f=0 := by
  have orthogonal (a : CriticalEmbedding.E (criticalDim n)) : f ((N.frame y).adjoint a)=0 := calc
    _ = inner ℝ ((N.frame y).adjoint a) ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm f) :=
      ((real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply).symm
    _ = inner ℝ a (N.frame y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm f)) :=
      (N.frame y).adjoint_inner_left _ a
    _ = 0 := by rw [off,inner_zero_right]
  let read := f.toLinearMap.comp ((N.row y).toLinearMap.comp N.stress.symm.toLinearMap)
  have vanishes : read=0 := by
    apply (symmetricSquareRelations Model).linearMap_qext
    apply TensorProduct.ext'
    intro v w
    change f (N.row y (N.stress.symm (symmetricSquareProduct Model v w)))=0
    rw [N.shape y hy v w,map_smul,orthogonal,smul_zero]
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨q,rfl⟩ := N.onto y hy a
  have h := DFunLike.congr_fun vanishes (N.stress q)
  change f (N.row y (N.stress.symm (N.stress q)))=0 at h
  simpa only [LinearEquiv.symm_apply_apply, ContinuousLinearMap.zero_apply] using h

/-- The positive phase Gram forces some real ground vector to survive in the
actual normal frame. Its square therefore contributes strictly positive mass. -/
theorem native_angular_ground_energy_pos
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] {basis : Module.Basis (Fin n) ℝ Model}
    {ξ : Model×Z→StrongDual ℝ Model} {anchor : Model×Z}
    (G : NativeAngularField N basis (fderiv ℝ N.row) ξ anchor)
    (p : Model×Z) (hp : p∈G.guard) : 0<N.groundEnergy p.1 (ξ p) (G.right p 0) (G.right p 1) := by
  by_contra! small
  change ‖G.realGround 0 p‖^2+‖G.realGround 1 p‖^2≤0 at small
  have off (b : Fin 2) : G.realGround b p=0 := by
    by_contra h
    have pos := sq_pos_of_pos (norm_pos_iff.mpr h)
    fin_cases b
    · exact absurd small (not_le.mpr (add_pos_of_pos_of_nonneg pos (sq_nonneg _)))
    · exact absurd small (not_le.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) pos))
  have zeroCoeff (b : Fin 2) : metricRowCoefficient (N.metric p.1) (N.row p.1)
      (mixedStressCovector N.stress (ξ p) (G.right p b))=0 :=
    native_ground_coefficient_zero N (G.inDomain p hp) _ (off b)
  let pair := nativePhysicalPair N.stress (N.metric p.1) basis (N.row p.1) (fderiv ℝ N.row p.1)
    (ξ p) (G.right p) (G.left p)
  have last : pair.2=0 := by
    ext i a
    simp [pair,nativePhysicalPair,fullShapeJetTable,fullShapeJetTableFor,zeroCoeff,
      openedRightTable,physicalRightColumns,columnsOfRealImag,Fintype.linearCombination_apply_single]
    rfl
  have positive : (phaseRowGram pair.1 pair.2).PosDef := (G.physical p hp).2.2.2.2.2.2.1
  have diag := positive.diag_pos (i:=(0:Fin 2))
  simpa [last,phaseRowGram] using diag

/-- Positive weights for the actual finite columns. The unit offset keeps
every selected column present while the moment equation sets its target. -/
theorem native_exact_positive_node_weights {T V : Type*} [Fintype T] [Nonempty T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (v : T → V) (signed : ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v i) u)
    (target : V) :
    let aim := target - ∑ i, v i
    let z := matrixExponentialMomentInverse v aim
    let w := fun i => 1 + Real.exp (inner ℝ (v i) z)
    (∀ i, 1 < w i) ∧ (∑ i, w i • v i) = target ∧ ∀ i, w i ≤ ∑ t, w t := by
  classical
  intro aim z w
  have full : (∑ i, Real.exp (inner ℝ (v i) z) • v i) = aim := by
    change matrixExponentialMoment v (matrixExponentialMomentInverse v aim) = aim
    rw [matrixExponentialMomentInverse_moment v signed]
  have positive (i : T) : 1 < w i := lt_add_of_pos_right _ (Real.exp_pos _)
  refine ⟨positive,?_,fun i => Finset.single_le_sum
    (fun t _ => zero_le_one.trans (positive t).le) (Finset.mem_univ i)⟩
  simp only [w,add_smul,one_smul,Finset.sum_add_distrib,full,aim]
  abel

theorem native_kernel_metric_test {y : Model} (hy : y∈N.domain)
    {dim : ℕ} (coordinates : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (a : CriticalEmbedding.E dim) (ha : a≠0) :
    ∃ v : (N.row y).ker,(v:Fibre)≠0 ∧
      ∀ w : (N.row y).ker,N.metric y w v=inner ℝ a (coordinates w) := by
  let K := (N.row y).ker
  let T : K →L[ℝ] StrongDual ℝ K :=
    (metricRowTranspose K.subtypeL).comp ((N.metric y).toContinuousLinearMap.flip.comp K.subtypeL)
  have inj : Injective T := by
    change Injective T.toLinearMap
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).2
    intro v hv
    by_contra nz
    have nv : (v:Fibre)≠0 := fun h => nz (Subtype.ext h)
    have eq := DFunLike.congr_fun (show T v=0 from hv) v
    exact (N.positive y hy v nv).ne' eq
  have dimEq : Module.finrank ℝ K=Module.finrank ℝ (StrongDual ℝ K) := by
    calc
      _ = Module.finrank ℝ (Module.Dual ℝ K) := Subspace.dual_finrank_eq.symm
      _ = _ := (LinearMap.toContinuousLinearMap : Module.Dual ℝ K ≃ₗ[ℝ] StrongDual ℝ K).finrank_eq
  let target := (InnerProductSpace.toDual ℝ _ a).comp coordinates.toContinuousLinearMap
  obtain ⟨v,hv⟩ := (T.toLinearMap.linearEquivOfInjective inj dimEq).surjective target
  have eval (w : K) : N.metric y w v=inner ℝ a (coordinates w) := DFunLike.congr_fun hv w
  refine ⟨v,?_,eval⟩
  intro zero
  have e := eval (coordinates.symm a)
  rw [zero,map_zero,coordinates.apply_symm_apply] at e
  exact (real_inner_self_pos.mpr ha).ne e

private theorem native_tagged_source_embedding {T : Type*} {B : T→Type*}
    [∀ t,MeasurableSpace (B t)] (t:T) : MeasurableEmbedding (@Sigma.mk T B t) := by
  classical
  refine ⟨sigma_mk_injective,Measurable.of_le_map (iInf_le _ t),?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro i
  change MeasurableSet ((Sigma.mk i) ⁻¹' (Sigma.mk t '' s))
  by_cases eq : i=t
  · subst i
    simpa only [sigma_mk_injective.preimage_image] using hs
  · rw [Set.preimage_image_sigmaMk_of_ne eq s]
    exact MeasurableSet.empty

/-- On the tagged union, every selected component retains its original measure,
mark and integrated column. All coefficients refer to that common-source menu. -/
abbrev NativeTaggedMeanMenu {T : Type*} [Fintype T] {B : T→Type*}
    [∀ t,MeasurableSpace (B t)] {y:Model} (hy:y∈N.domain) {dim:ℕ}
    (coordinates:(N.row y).ker≃L[ℝ]CriticalEmbedding.E dim)
    (menu:∀ t,PhysicalMeanMenu N y hy (B t)) (slot:∀ t,Fin (menu t).count) : Prop :=
  ∃ Q : PhysicalMeanMenu N y hy (Σ t,B t),Q.count=Fintype.card T ∧
    Q.dim=dim ∧ HEq Q.coordinates coordinates ∧ ∃ index : Fin Q.count ≃ T,
      (∀ j,Q.law j=Measure.map (Sigma.mk (index j)) ((menu (index j)).law (slot (index j)))) ∧
      (∀ j (s:Set (B (index j))),Q.law j (Sigma.mk (index j) '' s)=(menu (index j)).law (slot (index j)) s) ∧
      (∀ j (θ:B (index j)),Q.mark j ⟨index j,θ⟩=(menu (index j)).mark (slot (index j)) θ) ∧
      (∀ j,Q.column j=(menu (index j)).column (slot (index j))) ∧ Q.Signed ∧
      (∑ j,Q.positiveWeight j • Q.vector j=0) ∧
      ∀ v:CriticalEmbedding.E Q.dim,∑ j,Q.gramCoefficient v j • Q.vector j=v

theorem native_tagged_menu_of_signed_columns {T : Type*} [Fintype T] [Nonempty T]
    {B:T→Type*} [∀ t,MeasurableSpace (B t)] {y:Model} (hy:y∈N.domain)
    {dim:ℕ} (coordinates:(N.row y).ker≃L[ℝ]CriticalEmbedding.E dim)
    (menu:∀ t,PhysicalMeanMenu N y hy (B t)) (slot:∀ t,Fin (menu t).count)
    (signed:∀ x:CriticalEmbedding.E dim,x≠0 → ∃ t,
      0 < inner ℝ x (coordinates (N.projectMean y hy ((menu t).column (slot t))))) :
    NativeTaggedMeanMenu N hy coordinates menu slot := by
  classical
  let index := (Fintype.equivFin T).symm
  let mark := fun p:Σ t,B t => (menu p.1).mark (slot p.1) p.2
  let Q : PhysicalMeanMenu N y hy (Σ t,B t) :=
    { count := Fintype.card T
      count_pos := Fintype.card_pos
      dim := dim
      coordinates := coordinates
      law := fun j=>Measure.map (Sigma.mk (index j)) ((menu (index j)).law (slot (index j)))
      mark := fun _=>mark
      integrable := fun j=>(native_tagged_source_embedding (index j)).integrable_map_iff.mpr
        ((menu (index j)).integrable (slot (index j))) }
  have same (j:Fin Q.count) : Q.column j=(menu (index j)).column (slot (index j)) :=
    (native_tagged_source_embedding (index j)).integral_map (fun p=>N.primaryIntegrand y (mark p))
  have measureRead (j:Fin Q.count) (s:Set (B (index j))) :
      Q.law j (Sigma.mk (index j) '' s)=(menu (index j)).law (slot (index j)) s := by
    change (Measure.map (Sigma.mk (index j)) _) (Sigma.mk (index j) '' s)=_
    rw [(native_tagged_source_embedding (index j)).map_apply,sigma_mk_injective.preimage_image]
  have sign : Q.Signed := by
    intro x nx
    obtain ⟨t,hit⟩ := signed x nx
    refine ⟨index.symm t,?_⟩
    change 0 < inner ℝ (coordinates (N.projectMean y hy (Q.column (index.symm t)))) x
    rw [same,index.apply_symm_apply,real_inner_comm]
    exact hit
  exact ⟨Q,rfl,rfl,HEq.rfl,index,fun _=>rfl,measureRead,fun _ _=>rfl,same,sign,
    Q.positiveWeight_moment sign,Q.gramCoefficient_moment sign⟩

/-- A common physical cover for the named sites preserves each component measure,
mark, complete integrated column, coordinates and exponential/Gram intensities. -/
abbrev NativeSupportedMeanCover {Site:Type*} [Fintype Site] {B:Site→Type*}
    [∀ s,MeasurableSpace (B s)] {x:Model} (hx:x∈N.domain)
    (Q:∀ s,PhysicalMeanMenu N x hx (B s)) (mask gate:Site→ℝ) : Prop :=
  ∃ A:PhysicalMeanCover N x hx (Σ s,B s),A.count=Fintype.card Site ∧
    ∃ index:Fin A.count≃Site,
      (∀ i,A.mask i=mask (index i) ∧ A.guard i=gate (index i) ∧
        (A.menu i).dim=(Q (index i)).dim ∧ HEq (A.menu i).coordinates (Q (index i)).coordinates ∧
        ∃ eq:(A.menu i).count=(Q (index i)).count,∀ j,
          (A.menu i).law j=Measure.map (Sigma.mk (index i)) ((Q (index i)).law (Fin.cast eq j)) ∧
          (∀ U:Set (B (index i)),(A.menu i).law j (Sigma.mk (index i) '' U)=(Q (index i)).law (Fin.cast eq j) U) ∧
          (∀ θ:B (index i),(A.menu i).mark j ⟨index i,θ⟩=(Q (index i)).mark (Fin.cast eq j) θ) ∧
          (A.menu i).column j=(Q (index i)).column (Fin.cast eq j) ∧
          ∀ b m target,(A.menu i).intensity b m target j=(Q (index i)).intensity b m target (Fin.cast eq j)) ∧
      ∀ order C target,
        A.leading (A.selected order C target)=
          ∑ s,(Q s).fullMean ((Q s).intensity (if order=0 then C*(gate s)^2 else 0) (mask s) target) ∧
        ∀ v∈(N.row x).ker,A.leading (A.selected order C target) v=target v

theorem native_supported_mean_cover {Site:Type*} [Fintype Site] {B:Site→Type*}
    [∀ s,MeasurableSpace (B s)] {x:Model} (hx:x∈N.domain)
    (Q:∀ s,PhysicalMeanMenu N x hx (B s)) (signed:∀ s,(Q s).Signed)
    (mask gate:Site→ℝ) (partition:(∑ s,(mask s)^2)=1) :
    NativeSupportedMeanCover N hx Q mask gate := by
  classical
  let index := (Fintype.equivFin Site).symm
  let mark (s:Site) (j:Fin (Q s).count) (p:Σ t,B t) :=
    if h:p.1=s then (Q p.1).mark (Fin.cast (congrArg (fun t=>(Q t).count) h.symm) j) p.2
    else (Q p.1).mark ⟨0,(Q p.1).count_pos⟩ p.2
  have own (s:Site) (j:Fin (Q s).count) (θ:B s) : mark s j ⟨s,θ⟩=(Q s).mark j θ := by simp [mark]
  let lifted (s:Site) : PhysicalMeanMenu N x hx (Σ t,B t) :=
    { count := (Q s).count
      count_pos := (Q s).count_pos
      dim := (Q s).dim
      coordinates := (Q s).coordinates
      law := fun j=>Measure.map (Sigma.mk s) ((Q s).law j)
      mark := mark s
      integrable := fun j=>(native_tagged_source_embedding s).integrable_map_iff.mpr (by
        simpa only [Function.comp_def,own] using (Q s).integrable j) }
  have column (s:Site) (j:Fin (Q s).count) : (lifted s).column j=(Q s).column j := by
    change (∫ p,N.primaryIntegrand x (mark s j p) ∂(Measure.map (Sigma.mk s) ((Q s).law j)))=
      ∫ θ,N.primaryIntegrand x ((Q s).mark j θ) ∂((Q s).law j)
    rw [(native_tagged_source_embedding s).integral_map]
    simp only [Function.comp_apply,own]
  have vector (s:Site) : (lifted s).vector=(Q s).vector := by
    funext j
    exact congrArg (fun H=>(Q s).coordinates (N.projectMean x hx H)) (column s j)
  have intensity (s:Site) (b m:ℝ) (target:StrongDual ℝ Fibre) (j:Fin (Q s).count) :
      (lifted s).intensity b m target j=(Q s).intensity b m target j := by
    simp only [PhysicalMeanMenu.intensity,PhysicalMeanMenu.positiveWeight,PhysicalMeanMenu.gramCoefficient,vector] <;> rfl
  let A : PhysicalMeanCover N x hx (Σ s,B s) :=
    { count := Fintype.card Site
      menu := fun i=>lifted (index i)
      signed := fun i=>by simpa only [PhysicalMeanMenu.Signed,vector] using signed (index i)
      mask := fun i=>mask (index i)
      «guard» := fun i=>gate (index i)
      partition := (index.sum_comp (fun s=>(mask s)^2)).trans partition }
  refine ⟨A,rfl,index,?_,?_⟩
  · intro i
    let s := index i
    refine ⟨rfl,rfl,rfl,HEq.rfl,rfl,?_⟩
    intro j
    refine ⟨rfl,?_,own s j,column s j,fun b m target=>intensity s b m target j⟩
    intro U
    change (Measure.map (Sigma.mk s) _) (Sigma.mk s '' U)=_
    rw [(native_tagged_source_embedding s).map_apply,sigma_mk_injective.preimage_image]
    rfl
  · intro order C target
    let b := fun s=>if order=0 then C*(gate s)^2 else 0
    refine ⟨?_,A.selected_reading order C target⟩
    calc
      A.leading (A.selected order C target) =
        ∑ i,(Q (index i)).fullMean ((Q (index i)).intensity (b (index i)) (mask (index i)) target) := by
          change (∑ i,(lifted (index i)).fullMean ((lifted (index i)).intensity (b (index i)) (mask (index i)) target))=_
          apply Finset.sum_congr rfl
          intro i _
          change (∑ j,(lifted (index i)).intensity _ _ target j • (lifted (index i)).column j)=_
          simp only [intensity,column,PhysicalMeanMenu.fullMean]
          rfl
      _ = _ := index.sum_comp (fun s=>(Q s).fullMean ((Q s).intensity (b s) (mask s) target))

private theorem native_named_intensity {T : Type*} [Fintype T] [Nonempty T] {Θ : Type*}
    [MeasurableSpace Θ] {x:Model} (hx:x∈N.domain) (Q:PhysicalMeanMenu N x hx Θ)
    {dim:ℕ} (frame:(N.row x).ker≃L[ℝ]CriticalEmbedding.E dim) (index:Fin Q.count≃T)
    (dimEq:Q.dim=dim) (coordsEq:HEq Q.coordinates frame)
    (H:T→StrongDual ℝ Fibre) (columns:∀ j,Q.column j=H (index j)) (signed:Q.Signed)
    (b m:ℝ) (target:StrongDual ℝ Fibre) :
    let v := fun t=>frame (N.projectMean x hx (H t))
    let u := frame (N.projectMean x hx target)
    (∀ j,Q.intensity b m target j=b*Real.exp (inner ℝ (v (index j)) (matrixExponentialMomentInverse v 0)) +
      m^2*inner ℝ (v (index j)) ((matrixExponentialHessian v 0).inverse u)) ∧
    ∀ q∈(N.row x).ker,Q.fullMean (Q.intensity b m target) q=m^2*target q := by
  subst dim
  have coord : Q.coordinates=frame := eq_of_heq coordsEq
  intro v u
  have vectors : Q.vector=fun j=>v (index j) := by
    funext j
    change Q.coordinates (N.projectMean x hx (Q.column j))=_
    rw [coord,columns]
  have signs (p:CriticalEmbedding.E Q.dim) (nz:p≠0) : ∃ t,0 < inner ℝ (v t) p := by
    obtain ⟨j,hit⟩ := signed p nz
    exact ⟨index j,by simpa only [vectors] using hit⟩
  letI : Nonempty (Fin Q.count) := ⟨⟨0,Q.count_pos⟩⟩
  refine ⟨?_,?_⟩
  · intro j
    have w : Q.positiveWeight j=Real.exp (inner ℝ (v (index j)) (matrixExponentialMomentInverse v 0)) := by
      rw [PhysicalMeanMenu.positiveWeight,vectors]
      exact mean_positive_weight_isometric_reindex v (LinearIsometryEquiv.refl ℝ _) index signs j
    have g : Q.gramCoefficient u j=inner ℝ (v (index j)) ((matrixExponentialHessian v 0).inverse u) := by
      rw [PhysicalMeanMenu.gramCoefficient,vectors]
      exact mean_gram_coefficient_isometric_reindex v (LinearIsometryEquiv.refl ℝ _) index signs u j
    rw [PhysicalMeanMenu.intensity,coord,w,g]
  · have zero : N.projectMean x hx (Q.fullMean (Q.intensity b m target)-m^2 • target)=0 := by
      rw [map_sub,Q.projected_intensity signed,map_smul,sub_self]
    intro q hq
    simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,sub_eq_zero] using
      N.annihilates_of_projectMean_zero x hx _ zero q hq

/-- Match every intensity on the tagged union to its original label and evaluate
its full angular integral on the actual comparison kernel. -/
theorem NativeTaggedMeanMenu.intensity_and_reading {T : Type*} [Fintype T] [Nonempty T]
    {B:T→Type*} [∀ t,MeasurableSpace (B t)] {x:Model} {hx:x∈N.domain}
    {dim:ℕ} {frame:(N.row x).ker≃L[ℝ]CriticalEmbedding.E dim}
    {menu:∀ t,PhysicalMeanMenu N x hx (B t)} {slot:∀ t,Fin (menu t).count}
    (tagged:NativeTaggedMeanMenu N hx frame menu slot) (b m:ℝ) (target:StrongDual ℝ Fibre) :
    let Q := tagged.choose
    let index := tagged.choose_spec.2.2.2.choose
    let v := fun t=>frame (N.projectMean x hx ((menu t).column (slot t)))
    let u := frame (N.projectMean x hx target)
    (∀ j,Q.intensity b m target j=b*Real.exp (inner ℝ (v (index j)) (matrixExponentialMomentInverse v 0)) +
      m^2*inner ℝ (v (index j)) ((matrixExponentialHessian v 0).inverse u)) ∧
    ∀ q∈(N.row x).ker,Q.fullMean (Q.intensity b m target) q=m^2*target q := by
  obtain ⟨_,_,_,columns,signed,_,_⟩ := tagged.choose_spec.2.2.2.choose_spec
  exact native_named_intensity N hx tagged.choose frame tagged.choose_spec.2.2.2.choose
    tagged.choose_spec.2.1 tagged.choose_spec.2.2.1 _ columns signed b m target

#print axioms NativeTaggedMeanMenu.intensity_and_reading

open scoped ENNReal in
theorem native_angular_columns_positive_span {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} {y : Model} (hy : y∈N.domain)
    {dim : ℕ} (coords : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (d : T→ℕ) (body : ∀ t,Set (NativeMarkSource 96 (d t)))
    (law : ∀ t,Measure (NativeMarkSource 96 (d t))) [∀ t,(law t).IsAddHaarMeasure]
    (compact : ∀ t,IsCompact (body t)) (positive : ∀ t,0<law t (body t))
    {ξ : ∀ t,Model×NativeMarkSource 96 (d t)→StrongDual ℝ Model}
    {anchor : ∀ t,Model×NativeMarkSource 96 (d t)}
    (G : ∀ t,NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t,NativeMarkSource 96 (d t)) (a : ℝ)
    (maps : ∀ t,MapsTo (fun θ => (y,offset t+a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker,(v:Fibre)≠0 → ∃ t,∀ θ∈body t,
      let p := (y,offset t+a • θ)
      0<mixedStressCovector N.stress (ξ t p) (ξ t p) v) :
    let menu := fun t => (G t).fiberMenu (μ:=law t) (body t) (compact t) y hy (offset t) a
      (maps t) (fun _ => (1:ℝ≥0)) continuous_const (fun _ => (1:ℝ)) continuous_const
      (EuclideanSpace.equiv (Fin n) ℝ) coords 1
    let z := fun t => (⟨0,one_pos⟩ : Fin (menu t).count)
    let column := fun t => coords (N.projectMean y hy ((menu t).column (z t)))
    (∀ t,(menu t).law (z t)=compactMaterialHaar (body t) (law t)) ∧
    (∀ t (θ : body t),let p := (y,offset t+a • θ.val)
      (menu t).mark (z t) θ=N.complexColumnMark y (ξ t p) ((G t).right p 0) ((G t).right p 1)
        (nativeGaussianMass (markHessianForm ((G t).hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))) ∧
    (∃ ε r : ℝ,0<ε ∧ 0<r ∧ ∀ V : T→CriticalEmbedding.E dim,(∀ t,‖V t-column t‖≤ε) →
      (∀ x : CriticalEmbedding.E dim,‖x‖=1 → ∃ t,r ≤ inner ℝ x (V t)) ∧
      closedBall 0 r⊆convexHull ℝ (range V)) ∧ NativeTaggedMeanMenu N hy coords menu z := by
  classical
  intro menu z column
  have reading (t:T) := (G t).fiberMenu_column (μ:=law t) (body t) (compact t) y hy (offset t) a
    (maps t) (fun _ => (1:ℝ≥0)) continuous_const (fun _ => (1:ℝ)) continuous_const
    (EuclideanSpace.equiv (Fin n) ℝ) coords 1
  have sameLaw (t:T) : (menu t).law (z t)=compactMaterialHaar (body t) (law t) := by
    simpa [menu,z] using (reading t).1
  have sameMark (t:T) (θ:body t) := (reading t).2.1 θ
  simp only [one_mul,mul_one] at sameMark
  refine ⟨sameLaw,sameMark,?_⟩
  have signs (x:CriticalEmbedding.E dim) (nx:x≠0) : ∃ t,0 < inner ℝ x (column t) := by
    obtain ⟨v,nv,eval⟩ := native_kernel_metric_test N hy coords x nx
    obtain ⟨t,observed⟩ := signed v nv
    let P := menu t
    let H := P.column (z t)
    let f := fun θ : body t => N.primaryIntegrand y (P.mark (z t) θ) v
    have strict (θ : body t) : 0<f θ := by
      let p := (y,offset t+a • θ.val)
      have inside := maps t θ.property
      have energy := native_angular_ground_energy_pos N (G t) p inside
      have mass := nativeGaussianMass_pos _ ((G t).damping_definite (EuclideanSpace.equiv (Fin n) ℝ) inside)
      change 0<N.primaryIntegrand y ((menu t).mark (z t) θ) v
      rw [sameMark t θ,N.complexColumnMark_value,ContinuousLinearMap.smul_apply,smul_eq_mul]
      exact (mul_pos (mul_pos (mul_pos mass (by norm_num : 0<(1/2:ℝ))) energy)
        (observed θ.val θ.property)).trans_eq (by ring)
    have lawPos : 0<P.law (z t) univ := by
      rw [sameLaw]
      have m := congrArg (fun ν : Measure (NativeMarkSource 96 (d t)) => ν univ)
        (compactMaterialHaar_spec (body t) (law t) (compact t)).2
      have e : (compactMaterialHaar (body t) (law t)) univ=law t (body t) := by
        simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
          Measure.restrict_apply_univ] using m
      rw [e]
      exact positive t
    have full : Function.support f=univ := by
      ext θ
      simp [Function.mem_support,(strict θ).ne']
    have fi : Integrable f (P.law (z t)) :=
      (ContinuousLinearMap.apply ℝ ℝ (v:Fibre)).integrable_comp (P.integrable (z t))
    have actual : 0<H v := by
      change 0<((∫ θ,N.primaryIntegrand y (P.mark (z t) θ) ∂P.law (z t)) v)
      rw [ContinuousLinearMap.integral_apply (P.integrable (z t))]
      exact (integral_pos_iff_support_of_nonneg (fun θ => (strict θ).le) fi).mpr (by rw [full]; exact lawPos)
    have orth := metricKernelProjection_orthogonal (N.metric y) (N.row y) ((N.metric y).symm H) v.val v.property
    change N.metric y ((N.metric y).symm H-(N.projectMean y hy H : Fibre)) v=0 at orth
    rw [map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearEquiv.apply_symm_apply] at orth
    refine ⟨t,?_⟩
    change 0 < inner ℝ x (coords (N.projectMean y hy H))
    rw [←eval,←sub_eq_zero.mp orth]
    exact actual
  exact ⟨finite_positive_span_stable column signs,native_tagged_menu_of_signed_columns N hy coords menu z signs⟩

theorem native_fixed_body_spatial_column {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {basis : Module.Basis (Fin n) ℝ Model} {ξ : Model×Z→StrongDual ℝ Model} {anchor : Model×Z}
    (G : NativeAngularField N basis (fderiv ℝ N.row) ξ anchor)
    (body : Set Z) (compact : IsCompact body) (law : Measure Z) [law.IsAddHaarMeasure]
    (O : Set Model) (op : IsOpen O) (onD : O⊆N.domain) (offset : Model→Z) (a:ℝ)
    (smooth : ContDiffOn ℝ ∞ offset O)
    (inside : ∀ x∈O,MapsTo (fun θ=>(x,offset x+a • θ)) body G.guard) :
    let H := fun x:Model => ∫ θ:body,G.unitColumn (x,offset x+a • θ.val) ∂compactMaterialHaar body law
    ContDiffOn ℝ ∞ H O ∧ (∀ x (hx:x∈O) {dim:ℕ} (frame:(N.row x).ker≃L[ℝ]CriticalEmbedding.E dim),
      let menu := G.fiberMenu (μ:=law) body compact x (onD hx) (offset x) a (inside x hx)
        (fun _ => (1:ℝ≥0)) continuous_const (fun _ => (1:ℝ)) continuous_const
        (EuclideanSpace.equiv (Fin n) ℝ) frame 1
      H x=menu.column ⟨0,one_pos⟩) ∧ ∀ K:Set Model,IsCompact K → K⊆O → ∀ J:ℕ,∃ C≥0,
        ∀ k≤J,∀ x∈K,‖iteratedFDeriv ℝ k H x‖≤C*(compactMaterialHaar body law).real univ := by
  intro H
  letI : CompactSpace body := isCompact_iff_compactSpace.mp compact
  let ν := compactMaterialHaar body law
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec body law compact).1
  let domain : Set (Z×Model) := Prod.snd ⁻¹' O
  let p := fun q:Z×Model => (q.2,offset q.2+a • q.1)
  let support := domain∩p ⁻¹' G.guard
  have pSmooth : ContDiffOn ℝ ∞ p domain :=
    contDiffOn_snd.prodMk ((smooth.comp contDiffOn_snd (fun _ h=>h)).add
      (contDiffOn_const.smul contDiffOn_fst))
  have opened : IsOpen support :=
    pSmooth.continuousOn.isOpen_inter_preimage (op.preimage continuous_snd) G.isOpen_guard
  refine ⟨compact_parameter_integral_smoothOn ν support opened O op (fun q=>G.unitColumn (p q))
    (G.unitColumn_smooth.comp (pSmooth.mono inter_subset_left) (fun _ h=>h.2))
    ((↑):body→Z) continuous_subtype_val (fun x hx θ=>⟨hx,inside x hx θ.property⟩),?_,?_⟩
  · intro x hx dim frame
    have reading := G.affineColumnMean_original body compact law (x,offset x,a) (onD hx) (inside x hx)
      (fun _ => (1:ℝ≥0)) continuous_const (fun _ => (1:ℝ)) continuous_const frame
      (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>rfl) (fun _=>rfl)
    simpa only [NativeAngularField.affineColumnMean,NativeAngularField.affineColumnRaw,
      nativeAffineGroundPoint,one_mul,one_smul] using reading
  · exact exists_compact_parameter_integral_price ν support opened O op (fun q=>G.unitColumn (p q))
      (G.unitColumn_smooth.comp (pSmooth.mono inter_subset_left) (fun _ h=>h.2))
      ((↑):body→Z) continuous_subtype_val (fun x hx θ=>⟨hx,inside x hx θ.property⟩)

theorem native_radial_column_quadrature {X Z B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (F:X×Z→B) (guard:Set (X×Z)) (opened:IsOpen guard) (regular:ContDiffOn ℝ ∞ F guard)
    (K:Set X) (compact:IsCompact K) (body:Set Z) (cb:IsCompact body)
    (law:Measure Z) [law.IsAddHaarMeasure] (shift:X→Z) (continuous:ContinuousOn shift K) (rad:ℝ)
    (maps:∀ x∈K,∀ a∈Icc (0:ℝ) rad,∀ θ∈body,(x,shift x+a • θ)∈guard) :
    let ν := compactMaterialHaar body law
    ∃ L>0,∀ x∈K,∀ a∈Icc (0:ℝ) rad,∀ θ:body,
      let mark := fun η:body=>F (x,shift x+a • η.val)
      ‖ν.real univ • mark θ-∫ η,mark η ∂ν‖≤(2*L*a)*ν.real univ := by
  intro ν
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec body law cb).1
  letI : CompactSpace body := isCompact_iff_compactSpace.mp cb
  let dom := K ×ˢ (Icc (0:ℝ) rad ×ˢ body)
  let track := fun p:X×(ℝ×Z)=>(p.1,shift p.1+p.2.1 • p.2.2)
  let core := track '' dom
  have joint : ContinuousOn track dom := continuousOn_fst.prodMk ((continuous.comp continuousOn_fst
    (fun _ hp=>hp.1)).add (((continuous_fst.comp continuous_snd).smul (continuous_snd.comp continuous_snd)).continuousOn))
  have cc : IsCompact core := (compact.prod (isCompact_Icc.prod cb)).image_of_continuousOn joint
  have inside : core⊆guard := by
    rintro _ ⟨p,hp,rfl⟩
    exact maps p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
  obtain ⟨D₁,bound⟩ := cc.exists_bound_of_continuousOn
    ((regular.fderiv_of_isOpen opened (m:=0) (by simp)).continuousOn.mono inside)
  obtain ⟨R,size⟩ := cb.exists_bound_of_continuousOn (continuous_id.continuousOn : ContinuousOn (id:Z→Z) body)
  let L := (1+max 0 D₁)*(1+max 0 R)
  have dpos : 0<1+max 0 D₁ := add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)
  have rpos : 0<1+max 0 R := add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)
  refine ⟨L,mul_pos dpos rpos,?_⟩
  intro x hx a ha θ mark
  let p := (x,shift x)
  let q := fun η:body=>(x,shift x+a • η.val)
  have path (η:body) : segment ℝ p (q η)⊆core := by
    rw [segment_eq_image]
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨(x,(u*a,η.val)),⟨hx,⟨⟨mul_nonneg hu.1 ha.1,
      (mul_le_of_le_one_left ha.1 hu.2).trans ha.2⟩,η.property⟩⟩,?_⟩
    apply Prod.ext
    · change x=(1-u) • x+u • x
      module
    · change shift x+(u*a) • η.val=(1-u) • shift x+u • (shift x+a • η.val)
      module
  have compare (η:body) : ‖mark η-F p‖≤L*a := by
    have convex : Convex ℝ (segment ℝ p (q η)) := by apply convex_segment
    have there (z) (hz:z∈segment ℝ p (q η)) := inside (path η hz)
    have delta := convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(regular.contDiffAt (opened.mem_nhds (there z hz))).differentiableAt (by simp))
      (fun z hz=>(bound z (path η hz)).trans ((le_max_right 0 D₁).trans (le_add_of_nonneg_left zero_le_one)))
      (left_mem_segment ℝ p (q η)) (right_mem_segment ℝ p (q η))
    have distance : ‖q η-p‖=a*‖η.val‖ := by
      change max ‖x-x‖ ‖(shift x+a • η.val)-shift x‖=_
      simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1,max_eq_right (mul_nonneg ha.1 (norm_nonneg η.val))]
    rw [distance] at delta
    have length : ‖η.val‖≤1+max 0 R :=
      (size η.val η.property).trans ((le_max_right 0 R).trans (le_add_of_nonneg_left zero_le_one))
    exact delta.trans (by calc
      _ ≤ (1+max 0 D₁)*(a*(1+max 0 R)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left length ha.1) dpos.le
      _ = L*a := by dsimp [L]; ring)
  have marking : Continuous q := continuous_const.prodMk (continuous_const.add (continuous_const.smul continuous_subtype_val))
  have all : Continuous mark := continuousOn_univ.mp <|
    regular.continuousOn.comp marking.continuousOn (fun η _=>maps x hx a ha η.val η.property)
  have integrable : Integrable mark ν := by
    simpa only [integrableOn_univ] using all.continuousOn.integrableOn_compact (μ:=ν) isCompact_univ
  calc
    _ = ‖∫ η:body,mark θ-mark η ∂ν‖ := by rw [integral_sub (integrable_const _) integrable,integral_const]
    _ ≤ (2*L*a)*ν.real univ := norm_integral_le_of_norm_le_const (ae_of_all _ fun η=>by
      calc
        _ ≤ ‖mark θ-F p‖+‖mark η-F p‖ := by
          simpa only [dist_eq_norm,norm_sub_rev (F p) (mark η)] using dist_triangle (mark θ) (F p) (mark η)
        _ ≤ L*a+L*a := add_le_add (compare θ) (compare η)
        _ = 2*L*a := by ring)

theorem native_finite_ground_spectral_floor {Tag:Type*} [Fintype Tag] (mass fee:Tag→ℝ)
    (positive:∀ t,0<mass t) (nonnegative:∀ t,0≤fee t) :
    ∃ ε:ℝ,0<ε ∧ ε≤1 ∧ ∀ t,ε≤min 1 (mass t/(2*(fee t+1))) := by
  classical
  let cap := fun t=>min 1 (mass t/(2*(fee t+1)))
  let candidates := insert 1 (Finset.univ.image cap)
  let present : candidates.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let ε := candidates.min' present
  refine ⟨ε,?_,candidates.min'_le _ (Finset.mem_insert_self _ _),?_⟩
  · rcases Finset.mem_insert.mp (candidates.min'_mem present) with h | h
    · change 0<candidates.min' present
      simpa only [h] using (zero_lt_one : (0:ℝ)<1)
    · obtain ⟨t,_,ht⟩ := Finset.mem_image.mp h
      change 0<candidates.min' present
      rw [←ht]
      exact lt_min zero_lt_one (div_pos (positive t) (mul_pos (by norm_num) (by linarith [nonnegative t])))
  · intro t
    exact candidates.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t)))

open scoped ENNReal in
/-- An exceptional-set fee for the native ratio retains the original compact
Haar marginal and provides a good point in each positive-mass stratum. -/
theorem native_original_spectral_marginal {Z X:Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ:Measure Z) [μ.IsAddHaarMeasure] (K:Set Z) (compact:IsCompact K)
    {R:X×Z→ℝ} {x:X} {b:Z} {U:Set (X×Z)} {a₀ C:ℝ} {N:ℕ}
    (fee:NativeFiberSampling μ R x b U K a₀ C N) (hc:0≤C) (a:ℝ) (ha:0<a) (small:a≤a₀) :
    let law := compactMaterialHaar K μ
    let rate := fun θ:K=>R (x,b+a • θ.val)
    let price := C/a*(4*(2*(N:ℝ)+3))
    (∀ ε:ℝ,0≤ε → ε≤1 → law (spectralFailure rate ε)≤ENNReal.ofReal (price*ε)) ∧
      ∀ S:Set K,0<law S →
        let margin := min 1 ((law S).toReal/(2*(price+1)))
        0<margin ∧ margin≤1 ∧ ∀ ε:ℝ,0<ε → ε≤margin → ∃ θ∈S,SpectralSeparated (rate θ) ε := by
  intro law rate price
  haveI : IsFiniteMeasure law := (compactMaterialHaar_spec K μ compact).1
  let f := fun θ:Z=>R (x,b+a • θ)
  let unitWeight : (fun _:Z=>(1:ℝ≥0∞)) ≤ᵐ[μ.restrict K] (fun _:Z=>(↑(1:ℝ≥0):ℝ≥0∞)) := by
    exact ae_of_all _ fun _=>le_rfl
  have paid := (fee a ha small).2 K compact.measurableSet Subset.rfl (fun _=>(1:ℝ≥0∞)) 1 unitWeight
  have scale : 0≤C/a := div_nonneg hc ha.le
  have pos : 0≤price := mul_nonneg scale (by positivity)
  have bound (ε:ℝ) (hε:0≤ε) (h1:ε≤1) : law (spectralFailure rate ε)≤ENNReal.ofReal (price*ε) := by
    have raw := paid.2.2 ε hε h1
    have unitLaw : (μ.restrict K).withDensity (fun _:Z=>(1:ℝ≥0∞))=μ.restrict K := by
      change (μ.restrict K).withDensity 1=μ.restrict K
      simp
    have ambient : μ.restrict K (spectralFailure f ε)≤
        ENNReal.ofReal (C/a)*ENNReal.ofReal (4*(2*(N:ℝ)+3)*ε) := by
      simpa only [spectralFailure,f,unitLaw,ENNReal.coe_one,one_mul] using raw
    have priced : ENNReal.ofReal (C/a)*ENNReal.ofReal (4*(2*(N:ℝ)+3)*ε)=ENNReal.ofReal (price*ε) := by
      rw [←ENNReal.ofReal_mul scale]
      exact congrArg ENNReal.ofReal (mul_assoc _ _ _).symm
    exact spectral_failure_bound_of_source_law law (μ.restrict K) ((↑):K→Z) measurable_subtype_coe
      (compactMaterialHaar_spec K μ compact).2 f ε _ (ambient.trans_eq priced)
  refine ⟨bound,?_⟩
  intro S mass margin
  have finite := measure_ne_top law S
  have realPos := ENNReal.toReal_pos mass.ne' finite
  have denom : 0<price+1 := by positivity
  have smallPos : 0<margin := lt_min zero_lt_one (div_pos realPos (mul_pos (by norm_num) denom))
  refine ⟨smallPos,min_le_left _ _,?_⟩
  intro ε hε cap
  have low := (le_div_iff₀ (mul_pos (by norm_num : 0<(2:ℝ)) denom)).mp
    (cap.trans (min_le_right _ _))
  have strict : price*ε<(law S).toReal := by
    exact (show price*ε<ε*(2*(price+1)) by nlinarith only [hε,mul_nonneg pos hε.le]).trans_le low
  have less := (bound ε hε.le (cap.trans (min_le_left _ _))).trans_lt
    ((ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg pos hε.le) finite).mpr strict)
  by_contra none
  have sub : S⊆spectralFailure rate ε := by
    intro θ hθ
    by_contra no
    exact none ⟨θ,hθ,spectralSeparated_of_not_failure no⟩
  exact (not_lt_of_ge (measure_mono sub)) less

open CriticalEmbedding.Endpoint.GaussianPrimary in
theorem native_single_ground_profile {c:ℕ} (size:c=1)
    {p:PolynomialMark (Fin c) n (criticalDim n)} {q:PolynomialMark (Fin 1) n (criticalDim n)}
    (coord coord':Fin n→Model→L[ℝ]ℝ) (g:Fin c→ℕ) (g':Fin 1→ℕ)
    (m:Fin c→Fin n→ℕ) (m':Fin 1→Fin n→ℕ) {χ ψ:Model→ℝ} (cutoff:χ=ψ)
    (old:∀ j,g j=0 ∧ ∀ l,m j l=0) (ground:∀ j,g' j=0 ∧ ∀ l,m' j l=0)
    (damp:p.damping=q.damping) (chirp:p.chirp=q.chirp)
    (slots:∀ j,p.realCoeff j=q.realCoeff 0 ∧ p.imagCoeff j=q.imagCoeff 0)
    (im:Bool) (ρ:ℝ) :
    growingPrimaryProfile p χ coord g m true im ρ=growingPrimaryProfile q ψ coord' g' m' true im ρ := by
  subst c
  have re : p.realCoeff=q.realCoeff := by
    funext j
    have same : j=(0:Fin 1) := Subsingleton.elim _ _
    simpa only [same] using (slots j).1
  have imag : p.imagCoeff=q.imagCoeff := by
    funext j
    have same : j=(0:Fin 1) := Subsingleton.elim _ _
    simpa only [same] using (slots j).2
  funext y
  simp only [growingPrimaryProfile_eq,PolynomialMark.chirped,PolynomialMark.polynomial,damp,chirp,cutoff,
    fun j=>(old j).1,fun j=>(old j).2,fun j=>(ground j).1,fun j=>(ground j).2,
    pow_zero,Finset.prod_const_one,re,imag]

open scoped ENNReal in
abbrev native_selected_ground_velocity {m:ℕ} (G:GlobalSamplingPrimary (Fin m) n M)
    (sites:Fin m→FixedGaussianSite n M)
    (same:∀ i,G.realPosition i=(sites i).realPosition ∧ G.imagPosition i=(sites i).imagPosition)
    (Ω:Fin m→Type*) [∀ i,MeasurableSpace (Ω i)] (marginal:∀ i,Measure (Ω i))
    (mass intensity:Fin m→ℝ) (total:∀ i,marginal i univ=ENNReal.ofReal (mass i))
    (positive:∀ i,0<mass i) (bright:∀ i,0 < intensity i) (J:ℕ)
    (raw:∀ i,SampledGaussianMaterial (sites i).chart (sites i).footprint (sites i).realPosition (sites i).imagPosition
      ((sites i).materialPhase ∘ ((sites i).chart.symm:Model→M)) (((sites i).width:ℝ)^2) J)
    (small:∀ i,((raw i).spatial:ℝ)≤1) (upper:Fin m→ℝ)
    (cap:∀ i,Real.sqrt (mass i)*Real.sqrt (intensity i)*((raw i).profile:ℝ)*(1+(2:ℝ)^J*‖(raw i).frequency‖)≤upper i) :=
  let law : Measure (Fin m) := Measure.sum (fun i=>(marginal i).map (fun _=>i))
  let tagged : law=Measure.sum (fun i=>ENNReal.ofReal (mass i) • Measure.dirac i) := by
    apply congrArg Measure.sum
    funext i
    rw [Measure.map_const,total i]
  letI : IsFiniteMeasure law := by
    constructor
    change law univ<⊤
    rw [tagged,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>(positive i).le)]
    exact ENNReal.ofReal_lt_top
  let cells := fixedLabelCells m
  let weight (i:Fin m) : cells.weight law i=mass i := by
    change (law {i}).toReal=mass i
    have atI : law {i}=ENNReal.ofReal (mass i) := by
      rw [tagged,Measure.sum_apply _ (measurableSet_singleton i),tsum_fintype]
      rw [Finset.sum_eq_single i]
      · simp [Measure.smul_apply,Measure.dirac_apply]
      · intro j _ ne
        simp [Measure.smul_apply,Measure.dirac_apply,ne]
      · simp
    rw [atI,ENNReal.toReal_ofReal (positive i).le]
  let register : (ℕ⊕ℕ)→M→ℝ := Sum.elim (fun j=>if h:j<m then (sites ⟨j,h⟩).materialPhase else 0) (fun _=>0)
  let wavelengths : (ℕ⊕ℕ)→ℝ := Sum.elim (fun j=>if h:j<m then ((sites ⟨j,h⟩).width:ℝ)^2 else 0) (fun _=>0)
  let wave := fun i:Fin m=>((sites i).width:ℝ)^2
  let W := cells.weightField law id (G.reweight intensity) wave
  let table := fun e:OpenPartialHomeomorph M Model=>WeightCarrierTable.integer W sampledPrimaryLabel
    (fun k y=>register k (e.symm y)) wavelengths
  let scalar := fun i:Fin m=>Real.sqrt (cells.weight law i)*Real.sqrt (intensity i)
  let fee := fun i:Fin m=>|scalar i| * ((raw i).profile:ℝ)*(1+(2:ℝ)^J*‖(raw i).frequency‖)
  let receipts := fun i:Fin m=>
    let B := raw i
    let S := sites i
    let atoms : (scalar i)^2=mass i*intensity i := by
      dsimp only [scalar]
      rw [mul_pow,weight i,Real.sq_sqrt (positive i).le,Real.sq_sqrt (bright i).le]
    let re := show EqOn (G.realPosition i ∘ (S.chart.symm:Model→M))
        (GaussianPrimary.realPosition B.frequency B.realShape B.imagShape B.center B.spatial) B.native from by
      rw [(same i).1]
      exact B.realPosition
    let im := show EqOn (G.imagPosition i ∘ (S.chart.symm:Model→M))
        (GaussianPrimary.imagPosition B.frequency B.realShape B.imagShape B.center B.spatial) B.native from by
      rw [(same i).2]
      exact B.imagPosition
    let placed := sampledPrimary_positions_on_material cells law id G intensity wave i S.chart B.native
      (GaussianPrimary.realPosition B.frequency B.realShape B.imagShape B.center B.spatial)
      (GaussianPrimary.imagPosition B.frequency B.realShape B.imagShape B.center B.spatial) re im
    let key : ℕ⊕ℕ := .inl i.val
    let letter := fun (k:ℕ⊕ℕ) (u:Model)=>register k (S.chart.symm u)
    let unit : wavelengths key=(B.spatial:ℝ)^2 := by simpa only [wavelengths,key,Sum.elim_inl,dif_pos i.isLt] using B.width
    let phase : EqOn (letter key) (GaussianPrimary.phase B.frequency B.center) B.native := by
      simpa only [letter,register,key,Sum.elim_inl,dif_pos i.isLt,Function.comp_def] using B.phase
    let sm : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ (W.imagField i) :=
      (cells.positions law id (G.reweight intensity)).imagSmooth i
    let jets := sampled_gaussian_native_velocity (W:=W) i key (table S.chart) letter wavelengths rfl S.chart S.maximal
      sm J B.spatial (small i) unit
      B.native B.normalized S.footprint B.openNative B.openNormalized B.marked B.target B.center B.frequency
      B.realShape B.imagShape (scalar i) B.profile B.maps phase placed.1 placed.2 B.realJets B.imagJets
    And.intro (weight i) (And.intro atoms jets)
  let nonnegative (i:Fin m) : 0≤fee i :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (raw i).profile.property) (by positivity)
  let individual (i:Fin m) : fee i≤upper i := by
    dsimp only [fee,scalar]
    rw [weight i,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact cap i
  let budget (i:Fin m) : fee i≤∑ j,upper j :=
    (individual i).trans (Finset.single_le_sum (fun j _=>(nonnegative j).trans (individual j)) (Finset.mem_univ i))
  And.intro budget (And.intro (Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>individual i)) (And.intro tagged receipts))

theorem native_sampled_fixed_source (S:FixedGaussianSite n M) (J:ℕ) (price:ℝ≥0)
    (realJets:ForcingJet (J+1) (⟨1,one_pos⟩ : {b:ℝ // 0<b}) univ (GaussianPrimary.offset S.center S.width '' S.footprint)
      (fun y=>GaussianPrimary.envelope y • S.realProfile y) price)
    (imagJets:ForcingJet (J+1) (⟨1,one_pos⟩ : {b:ℝ // 0<b}) univ (GaussianPrimary.offset S.center S.width '' S.footprint)
      (fun y=>GaussianPrimary.envelope y • S.imagProfile y) price) :
    ∃ raw:SampledGaussianMaterial S.chart S.footprint S.realPosition S.imagPosition
        (S.materialPhase ∘ (S.chart.symm:Model→M)) ((S.width:ℝ)^2) J,
      raw.center=S.center ∧ raw.spatial=S.width ∧ raw.frequency=S.covector ∧ raw.profile=price ∧
        raw.realShape=S.realProfile ∧ raw.imagShape=S.imagProfile := by
  let phase := extendMaterialPhase S.localPhase
  let raw : SampledGaussianMaterial S.chart S.footprint S.realPosition S.imagPosition
      (S.materialPhase ∘ (S.chart.symm:Model→M)) ((S.width:ℝ)^2) J :=
    { center := S.center
      frequency := S.covector
      spatial := S.width
      width := rfl
      realShape := S.realProfile
      imagShape := S.imagProfile
      native := phase.buffer
      normalized := univ
      openNative := phase.openBuffer
      openNormalized := isOpen_univ
      marked := fun _ hx=>phase.bodyIn (Or.inl hx)
      target := phase.domainIn
      maps := fun _ _=>mem_univ _
      phase := phase.agrees
      realPosition := fun y hy=>(S.real_placement.2.2 y (phase.domainIn hy)).eq_of_nhds
      imagPosition := fun y hy=>(S.imag_placement.2.2 y (phase.domainIn hy)).eq_of_nhds
      profile := price
      realJets := realJets
      imagJets := imagJets }
  exact ⟨raw,rfl,rfl,rfl,rfl,rfl,rfl⟩

open CriticalEmbedding.Endpoint.GaussianPrimary in
abbrev native_centered_ground_menu {Z:Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (body:Set Z)
    (T:GrowingPrimaryMenu (Fin 1) (ℝ×(Model×Z)) n) (offset:Model→Z)
    (smooth:ContDiff ℝ ∞ offset) (a:ℝ) (plateau:∀ u:Model,‖u‖<1 → T.cutoff u=1) :
    CenteredGaussianMenu body n :=
  let key := fun (θ:body) (p:ℝ×Model) => (p.1,(p.2,offset p.2+a • θ.val))
  let sk (θ:body) : ContDiff ℝ ∞ (key θ) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk ((smooth.comp contDiff_snd).add contDiff_const))
  { size := 1
    coordinate := T.coordinate
    grade := T.grade
    multi := T.powers
    cutoff := T.cutoff
    regularCutoff := T.smoothCutoff
    compactCutoff := T.compactCutoff
    plateau := plateau
    data := fun θ p=>T.mark (key θ p)
    smooth := fun θ=>⟨T.smoothMark.width.comp (sk θ),T.smoothMark.weight.comp (sk θ),
      T.smoothMark.frequency.comp (sk θ),T.smoothMark.damping.comp (sk θ),T.smoothMark.chirp.comp (sk θ),
      fun i=>(T.smoothMark.realCoeff i).comp (sk θ),fun i=>(T.smoothMark.imagCoeff i).comp (sk θ)⟩ }

open CriticalEmbedding.Endpoint.GaussianPrimary in
theorem native_fixed_ground_source {Θ:Type*} (A:CenteredGaussianMenu Θ n)
    (e:OpenPartialHomeomorph M Model) (maximal:e∈maximalAtlas IM ∞ M)
    (K U:Set Model) (compact:IsCompact K) (inside:U⊆e.target)
    {W:Set Model} (tube:GaussianSourceTube K W U) (support:tsupport A.cutoff⊆W)
    (x:Model) (hx:x∈K) (d:{b:ℝ // 0<b}) (ρ:ℝ) (hr:ρ≠0) (small:|(d:ℝ)/ρ|≤tube.cap) (θ:Θ) :
    let m := A.mark θ (d,x)
    let profile := m.chartAmplitude A.cutoff A.coordinate A.grade A.multi true
    ∃ S:FixedGaussianSite n M,S.chart=e ∧ S.center=x ∧ S.width=d ∧ S.covector=m.frequency ∧ S.observation=K ∧
      S.cutoff=(fun u=>A.cutoff (ρ • u)) ∧ S.realProfile=profile false ρ ∧ S.imagProfile=profile true ρ ∧
      S.footprint⊆U ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ S.realPosition ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ S.imagPosition ∧
      tsupport S.realPosition⊆e.symm '' U ∧ tsupport S.imagPosition⊆e.symm '' U ∧
      (∀ z∈e.target,
        S.realPosition ∘ (e.symm:Model→M) =ᶠ[𝓝 z] GaussianPrimary.realPosition m.frequency (profile false ρ) (profile true ρ) x d ∧
        S.imagPosition ∘ (e.symm:Model→M) =ᶠ[𝓝 z] GaussianPrimary.imagPosition m.frequency (profile false ρ) (profile true ρ) x d) ∧
      (∀ z∈S.footprint∪K,S.materialPhase ∘ (e.symm:Model→M) =ᶠ[𝓝 z] GaussianPrimary.phase m.frequency x) ∧
      ∀ (ob:OpenPartialHomeomorph M Model) (z:Model),z∈ob.target → ∀ k:ℕ,
        (ob.symm z∈S.physicalBody →
          iteratedFDeriv ℝ k (S.realPosition ∘ (ob.symm:Model→M)) z=
            iteratedFDeriv ℝ k (S.localReal ∘ ((e:M→Model) ∘ (ob.symm:Model→M))) z ∧
          iteratedFDeriv ℝ k (S.imagPosition ∘ (ob.symm:Model→M)) z=
            iteratedFDeriv ℝ k (S.localImag ∘ ((e:M→Model) ∘ (ob.symm:Model→M))) z) ∧
        (ob.symm z∉S.physicalBody →
          iteratedFDeriv ℝ k (S.realPosition ∘ (ob.symm:Model→M)) z=0 ∧
          iteratedFDeriv ℝ k (S.imagPosition ∘ (ob.symm:Model→M)) z=0) := by
  intro m profile
  have fit := tube.cutoff_body A.cutoff support x (tube.centers hx) d hr small
  let S:FixedGaussianSite n M :=
    { chart := e
      maximal := maximal
      center := x
      width := d
      covector := m.frequency
      cutoff := fun y=>A.cutoff (ρ • y)
      smoothCutoff := A.regularCutoff.comp (contDiff_id.const_smul ρ)
      compactCutoff := A.compactCutoff.comp_smul hr
      reAmplitude := A.amplitude θ (d,x) false
      imAmplitude := A.amplitude θ (d,x) true
      smoothReal := A.amplitude_regular θ (d,x) false
      smoothImag := A.amplitude_regular θ (d,x) true
      footprintIn := fit.trans inside
      observation := K
      compactObservation := compact
      observationIn := (tube.centers.trans tube.inside).trans inside }
  have qr : S.realProfile=profile false ρ := A.cut_amplitude θ (d,x) false ρ
  have qi : S.imagProfile=profile true ρ := A.cut_amplitude θ (d,x) true ρ
  refine ⟨S,rfl,rfl,rfl,rfl,rfl,rfl,qr,qi,fit,S.real_placement.1,S.imag_placement.1,
    S.real_placement.2.1.trans (image_mono fit),S.imag_placement.2.1.trans (image_mono fit),?_,
    fun _ hz=>S.material_phase_germ hz,fun ob z hz k=>S.transported_jets ob hz k⟩
  intro z hz
  have re := S.real_placement.2.2 z hz
  have im := S.imag_placement.2.2 z hz
  simpa only [FixedGaussianSite.localReal,FixedGaussianSite.localImag,qr,qi] using And.intro re im

open CriticalEmbedding.Endpoint.GaussianPrimary in
/-- Localize the real and imaginary ground fields on the image of the entire
selected angular body. All subsequent source widths use that same image. -/
theorem native_compact_affine_ground_menu {Z:Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {basis:Module.Basis (Fin n) ℝ Model} {ξ:Model×Z→StrongDual ℝ Model} {o:Model×Z}
    (G:NativeAngularField N basis (fderiv ℝ N.row) ξ o)
    (body:Set Z) (compact:IsCompact body) (law:Measure Z) [law.IsAddHaarMeasure]
    (O:Set Model) (offset:Model→Z) (a:ℝ) (smooth:ContDiffOn ℝ ∞ offset O)
    (maps:∀ x∈O,MapsTo (fun θ=>(x,offset x+a • θ)) body G.guard)
    (K:Set Model) (ck:IsCompact K) (inK:K⊆O)
    (χ:Model→ℝ) (sc:ContDiff ℝ ∞ χ) (cc:HasCompactSupport χ) :
    let track := fun p:Model×Z => (p.1,offset p.1+a • p.2)
    let core := track '' (K ×ˢ body)
    ∃ B:PrimaryGaussianTransport.NativeMaterialBuffer core G.guard,
    ∃ T:GrowingPrimaryMenu (Fin 1) (ℝ×(Model×Z)) n,
      T.parameters=Icc (0:ℝ) 1 ×ˢ core ∧ T.cutoff=χ ∧
      (∀ j,T.grade j=0 ∧ ∀ l,T.powers j l=0) ∧
      (∀ p∈B.body,∀ d:ℝ,T.mark (d,p)=
        ⟨d,1,ξ p,markHessianForm (G.hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM,
          markHessianForm (G.hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM,
          fun _=>G.realGround 0 p,fun _=>G.realGround 1 p⟩) ∧
      (∀ x∈K,∀ θ∈body,∀ d∈Icc (0:ℝ) 1,(d,track (x,θ))∈T.parameters) ∧
      ∀ x∈K,∀ d:ℝ,
        (∫ θ:body,let m := T.mark (d,track (x,θ.val))
          (nativeGaussianMass m.damping*(1/2:ℝ)*(‖m.realCoeff 0‖^2+‖m.imagCoeff 0‖^2)) •
            mixedStressCovector N.stress m.frequency m.frequency ∂compactMaterialHaar body law)=
          ∫ θ:body,G.unitColumn (track (x,θ.val)) ∂compactMaterialHaar body law := by
  classical
  intro track core
  have continuous : ContinuousOn track (K ×ˢ body) := continuousOn_fst.prodMk
    ((smooth.continuousOn.comp continuousOn_fst (fun _ h=>inK h.1)).add (continuousOn_const.smul continuousOn_snd))
  have kc : IsCompact core := (ck.prod compact).image_of_continuousOn continuous
  have guard : core⊆G.guard := by
    rintro _ ⟨p,hp,rfl⟩
    exact maps p.1 (inK hp.1) hp.2
  obtain ⟨B⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer core G.guard kc G.isOpen_guard guard
  let coord := EuclideanSpace.equiv (Fin n) ℝ
  let damp := fun p=>markHessianForm (G.hessian p) coord Complex.imCLM
  let chirp := fun p=>markHessianForm (G.hessian p) coord Complex.reCLM
  let raw := fun t:ℝ×(Model×Z) =>
    (⟨t.1,B.extend (fun _=>1) t.2,B.extend ξ t.2,B.extend damp t.2,B.extend chirp t.2,
      fun _=>B.extend (G.realGround 0) t.2,fun _=>B.extend (G.realGround 1) t.2⟩ :
      PolynomialMark (Fin 1) n (criticalDim n))
  have extension {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f:Model×Z→V)
      (sf:ContDiffOn ℝ ∞ f G.guard) : ContDiff ℝ ∞ (fun t:ℝ×(Model×Z)=>B.extend f t.2) :=
    (B.extend_smooth G.isOpen_guard f sf).comp contDiff_snd
  have sm : PolynomialMarkSmooth raw := ⟨contDiff_fst,extension _ contDiffOn_const,extension _ G.face,
    extension _ (G.hessianForm_smooth coord Complex.imCLM),extension _ (G.hessianForm_smooth coord Complex.reCLM),
    fun _=>extension _ (G.realGround_smooth 0),fun _=>extension _ (G.realGround_smooth 1)⟩
  have same (p:Model×Z) (hp:p∈B.body) (d:ℝ) : raw (d,p)=
      ⟨d,1,ξ p,damp p,chirp p,fun _=>G.realGround 0 p,fun _=>G.realGround 1 p⟩ := by
    simp only [raw,PrimaryGaussianTransport.NativeMaterialBuffer.extend,B.plateau hp,one_smul]
  let params := Icc (0:ℝ) 1 ×ˢ core
  have cParams : IsCompact params := isCompact_Icc.prod kc
  obtain ⟨lam₀,pos,floor⟩ := exists_spatialGaussian_floor raw sm params cParams (by
    intro t ht v hv
    change 0<(raw (t.1,t.2)).damping v v
    rw [same t.2 (B.includes ht.2) t.1]
    exact G.damping_definite coord (guard ht.2) v hv)
  let T : GrowingPrimaryMenu (Fin 1) (ℝ×(Model×Z)) n :=
    ⟨raw,sm,χ,cc,sc,fun i=>(ContinuousLinearMap.proj i).comp coord.toContinuousLinearMap,
      fun _=>0,fun _ _=>0,params,cParams,lam₀,pos,floor⟩
  have member (x:Model) (hx:x∈K) (θ:Z) (hθ:θ∈body) : track (x,θ)∈core :=
    ⟨(x,θ),⟨hx,hθ⟩,rfl⟩
  refine ⟨B,T,rfl,rfl,fun _=>⟨rfl,fun _=>rfl⟩,same,fun x hx θ hθ d hd=>⟨hd,member x hx θ hθ⟩,?_⟩
  intro x hx d
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  change (nativeGaussianMass (raw (d,track (x,θ.val))).damping*(1/2:ℝ)*
      (‖(raw (d,track (x,θ.val))).realCoeff 0‖^2+‖(raw (d,track (x,θ.val))).imagCoeff 0‖^2)) •
        mixedStressCovector N.stress (raw (d,track (x,θ.val))).frequency (raw (d,track (x,θ.val))).frequency=_
  rw [same _ (B.includes (member x hx θ.val θ.property)) d]; rfl


end AngularEnergy

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
