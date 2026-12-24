import CriticalEmbedding.Coefficients.NativeMeasuredHaarAddressFields

/-! Modular slice `NativeMeasuredHaarMassFloor` extracted from `NativeMeasuredTraceHaarRoom.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

variable («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

variable {«D» raw z m ρ sf θ d ds ε δ C code g weight weak fields B spray q}

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f x) :=
  FiniteDimensional.complete ℝ _

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
variable {names}

section FundedMeanColumns

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open _root_.CriticalEmbedding.Endpoint GaussianPrimary GlobalEmbedding.Offline GlobalEmbedding.Upgrade Correction.Phase1
open scoped Matrix.Norms.Elementwise NNReal ENNReal

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  (j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (met : Vg ≃L[ℝ] StrongDual ℝ Vg) (eb : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (chart : «ι»→M) (i : «ι»)
local notation "pencilShellAt" idx:arg =>
  nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))

section IndexedHaarPrices

variable {j₀ basis₀ met eb chart i laws bodies} {r:ℝ}
  (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r)

/-- The physical angular displacement may shrink with the installed amplitude.
The radius of the signed stress neighborhood is the original positive `r`. -/
theorem angular_sampling_scale_mem {r h exponent:ℝ}
    (radius:0<r) (positive:0<h) (one:h≤1) (nonneg:0≤exponent) :
    r*h^exponent∈Ioc 0 r :=
  ⟨mul_pos radius (Real.rpow_pos_of_pos positive _),
    (mul_le_mul_of_nonneg_left (Real.rpow_le_one positive.le one nonneg) radius.le).trans_eq
      (mul_one r)⟩

theorem gaussian_form_mass_floor (dim:ℕ) («λ» amp:ℝ) («hλ»:0<«λ») :
    ∃ m>0,∀ H:CriticalEmbedding.E dim→L[ℝ] CriticalEmbedding.E dim→L[ℝ]ℝ,
      ‖H‖≤amp → (∀ v,«λ»*‖v‖^2≤H v v) → m≤nativeGaussianMass H := by
  let X:=CriticalEmbedding.E dim
  let Form:=X→L[ℝ]X→L[ℝ]ℝ
  let K:Set Form:=Metric.closedBall 0 amp∩⋂ v:X,{H:Form | «λ»*‖v‖^2≤H v v}
  have closed:IsClosed (⋂ v:X,{H:Form | «λ»*‖v‖^2≤H v v}):=by
    apply isClosed_iInter
    intro v
    exact isClosed_le continuous_const (by fun_prop)
  have compact:IsCompact K:=(isCompact_closedBall (0:Form) amp).inter_right closed
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp compact
  letI:MeasurableSpace K:=borel K
  letI:BorelSpace K:=⟨rfl⟩
  have pd (H:K) (v:X) (nz:v≠0):0<H.val v v:=
    (mul_pos «hλ» (pow_pos (norm_pos_iff.mpr nz) 2)).trans_le (mem_iInter.mp H.property.2 v)
  have regular:=nativeGaussianMass_continuous (fun H:K=>H.val) continuous_subtype_val pd
  obtain ⟨m,hm,lower⟩:=isCompact_univ.exists_forall_le' regular.continuousOn (a:=0)
    (fun H _=>nativeGaussianMass_pos H.val (pd H))
  refine ⟨m,hm,?_⟩
  intro H norm pos
  exact lower (⟨H,by
    refine ⟨?_,mem_iInter.mpr pos⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using norm⟩:K) (mem_univ _)

/-- Every angular law in this minimum is the law of an original finite
cell center. A live material mark can vary without changing that law. -/
theorem OriginalTerminalTemplates.haar_mass_floor
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (mass:∀ i l k,0<laws i l k (bodies i l k)) :
    ∃ m>0,∀ i side (a:book.Address i side),
      let l:=a.haarSheet (registry:=book)
      let k:=a.haarArity (registry:=book)
      m≤(compactMaterialHaar (bodies i l k) (laws i l k)).real univ := by
  classical
  let I:=Σ i:«ι»,Σ side:Bool,Σ room:book.rooms i side,(book.template i side room).centers
  let shell (j:I):pencilShellAt j.1:=
    ⟨j.2.2.2.val.val.1,j.2.2.1.val.subset j.2.2.2.val.property.1⟩
  let arity (j:I):=((book.template j.1 j.2.1 j.2.2.1).cell j.2.2.2).d
  let μ (j:I):=laws j.1 (shell j) (arity j)
  let L (j:I):=bodies j.1 (shell j) (arity j)
  let size (j:I):=(compactMaterialHaar (L j) (μ j)).real univ
  have pos (j:I):0<size j:=by
    letI:(μ j).IsAddHaarMeasure:=haar _ _ _
    letI:IsFiniteMeasure (compactMaterialHaar (L j) (μ j)) := (compactMaterialHaar_spec _ _ (compact _ _ _)).1
    exact ENNReal.toReal_pos (original_body_mass (μ j) (L j) (compact _ _ _) (mass _ _ _)).ne'
      (measure_ne_top _ _)
  obtain ⟨m,hm,lower⟩:=positive_floor_on_finset size pos Finset.univ
  exact ⟨m,hm,fun i side a=>lower ⟨i,side,a.room,a.center⟩ (Finset.mem_univ _)⟩

end IndexedHaarPrices
end FundedMeanColumns

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
