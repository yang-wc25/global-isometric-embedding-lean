import CriticalEmbedding.Installation.TerminalAngularSpatialDefs

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 80000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500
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

section AngularSpatialMenu

open CriticalEmbedding.NewBatch06
open scoped ComplexOrder MatrixOrder

variable {k : ℕ} {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {Fbar : M→CriticalEmbedding.E (criticalDim n)}
  {scale : ℝ} (N : NormalMeanChart Fibre k Fbar ep scale)

theorem native_angular_menu_spatial {T : Type*} [Fintype T] [Nonempty T]
    {basis : Module.Basis (Fin n) ℝ Model} (O:Set Model) (op:IsOpen O) (onD:O⊆N.domain)
    (y:Model) (hy:y∈O) {dim:ℕ} (frame:(N.row y).ker≃L[ℝ]CriticalEmbedding.E dim)
    (d : T→ℕ) (body : ∀ t,Set (NativeMarkSource 96 (d t)))
    (law : ∀ t,Measure (NativeMarkSource 96 (d t))) [∀ t,(law t).IsAddHaarMeasure]
    (compact : ∀ t,IsCompact (body t)) (positive : ∀ t,0<law t (body t))
    {ξ : ∀ t,Model×NativeMarkSource 96 (d t)→StrongDual ℝ Model}
    {anchor : ∀ t,Model×NativeMarkSource 96 (d t)}
    (G : ∀ t,NativeAngularField N basis (fderiv ℝ N.row) (ξ t) (anchor t))
    (offset : ∀ t,Model→NativeMarkSource 96 (d t)) (a:ℝ)
    (reg : ∀ t,ContDiffOn ℝ ∞ (offset t) O)
    (maps : ∀ t x, x∈O → MapsTo (fun θ=>(x,offset t x+a • θ)) (body t) (G t).guard)
    (signed : ∀ v : (N.row y).ker,(v:Fibre)≠0 → ∃ t,∀ θ∈body t,
      let p := (y,offset t y+a • θ)
      0<mixedStressCovector N.stress (ξ t p) (ξ t p) v)
    (c : KernelAtlasChart N.row (N.row y).ker y) :
    ∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆O∩c.domain ∧ ∃ r>0,
      (∀ t,ContDiffOn ℝ ∞ (fun x=>nativeAngularColumn N d body law G offset a x t) W ∧
        ContDiffOn ℝ ∞ (fun x=>nativeMeanGraphRead N c ((c.fiberEquiv y c.center_mem).trans frame) x
          (nativeAngularColumn N d body law G offset a x t)) W) ∧
      (∀ x∈W,∀ v:CriticalEmbedding.E dim,‖v‖=1 → ∃ t,r ≤ inner ℝ
        (nativeMeanGraphRead N c ((c.fiberEquiv y c.center_mem).trans frame) x
          (nativeAngularColumn N d body law G offset a x t)) v) ∧
      (∀ x∈W,closedBall 0 r⊆convexHull ℝ (range (fun t =>
        nativeMeanGraphRead N c ((c.fiberEquiv y c.center_mem).trans frame) x
          (nativeAngularColumn N d body law G offset a x t)))) ∧
      (∀ K:Set Model,IsCompact K → K⊆W → ∀ J:ℕ,∃ C≥0,∀ t,∀ k≤J,∀ x∈K,
        ‖iteratedFDeriv ℝ k (fun p=>nativeAngularColumn N d body law G offset a p t) x‖≤
          C*nativeAngularMass d body law t) ∧
      ∀ x∈W,∃ hx:x∈O∩c.domain,
        (∀ t,nativeAngularColumn N d body law G offset a x t=
          (nativeAngularLocalMenu N O onD y d body law compact G offset a maps c
            ((c.fiberEquiv y c.center_mem).trans frame) x hx t).column
            (nativeAngularSlot N O onD y d body law compact G offset a maps c
              ((c.fiberEquiv y c.center_mem).trans frame) x hx t)) ∧
        (∀ t,nativeMeanGraphRead N c ((c.fiberEquiv y c.center_mem).trans frame) x
            (nativeAngularColumn N d body law G offset a x t)=
          ((c.fiberEquiv x hx.2).symm.trans ((c.fiberEquiv y c.center_mem).trans frame))
            (N.projectMean x (onD hx.1) (nativeAngularColumn N d body law G offset a x t))) ∧
        NativeTaggedMeanMenu N (onD hx.1)
          ((c.fiberEquiv x hx.2).symm.trans ((c.fiberEquiv y c.center_mem).trans frame))
          (nativeAngularLocalMenu N O onD y d body law compact G offset a maps c
            ((c.fiberEquiv y c.center_mem).trans frame) x hx)
          (nativeAngularSlot N O onD y d body law compact G offset a maps c
            ((c.fiberEquiv y c.center_mem).trans frame) x hx) := by
  let model := (c.fiberEquiv y c.center_mem).trans frame
  have seed := native_angular_columns_positive_span N (onD hy) frame d body law compact positive G
    (fun t => offset t y) a (fun t => maps t y hy) signed
  have source (t : T) := native_fixed_body_spatial_column N (G t) (body t) (compact t) (law t)
    O op onD (offset t) a (reg t) (maps t)
  have hCenterEq (t : T) :
      nativeMeanGraphRead N c model y (nativeAngularColumn N d body law G offset a y t) =
        frame (N.projectMean y (onD hy)
          (((G t).fiberMenu (μ := law t) (body t) (compact t) y (onD hy) (offset t y) a
            (maps t y hy) (fun _ => (1 : ℝ≥0)) continuous_const (fun _ => (1 : ℝ)) continuous_const
            (EuclideanSpace.equiv (Fin n) ℝ) frame 1).column ⟨0, one_pos⟩)) := by
    rw [nativeMeanGraphRead_same N c model y (onD hy) c.center_mem]
    have hyt : nativeAngularColumn N d body law G offset a y t =
        ((G t).fiberMenu (μ := law t) (body t) (compact t) y (onD hy) (offset t y) a
          (maps t y hy) (fun _ => (1 : ℝ≥0)) continuous_const (fun _ => (1 : ℝ)) continuous_const
          (EuclideanSpace.equiv (Fin n) ℝ) frame 1).column ⟨0, one_pos⟩ := (source t).2.1 y hy frame
    rw [hyt]
    exact congrArg frame ((c.fiberEquiv y c.center_mem).apply_symm_apply _)
  have atCenter := spatial_step1_atCenter _ _ hCenterEq seed.2.2.1
  exact spatial_step4_assemble N O op onD y hy c model
    (nativeAngularColumn N d body law G offset a) (nativeAngularMass d body law) (fun _ => measureReal_nonneg)
    (nativeAngularLocalMenu N O onD y d body law compact G offset a maps c model)
    (nativeAngularSlot N O onD y d body law compact G offset a maps c model)
    (fun t => (source t).1)
    (fun x hx t => (source t).2.1 x hx.1 ((c.fiberEquiv x hx.2).symm.trans model))
    (fun t => (source t).2.2) atCenter

#print axioms native_angular_menu_spatial

end AngularSpatialMenu

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
