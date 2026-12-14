import CriticalEmbedding.Coefficients.NativeRegisteredComparisonJets
import CriticalEmbedding.Coefficients.NativeTwoColumnSchedule
import CriticalEmbedding.Coefficients.NativePrepaidAffineRows
import CriticalEmbedding.Convergence.PhysicalFeedbackReferenceJets
import CriticalEmbedding.Convergence.PhysicalStandardEllipticity

/-!
# Center values of the frozen comparison rows

The center value is read from the installed reference in the same chart
and with the same strengthened columns.  Smoothing with the reference jet
itself as target pays the drift at this point.  The positive derivatives
of the frozen row then pay both closed radial windows.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Installation CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch09
open CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients.ReachedShape
open scoped Classical ContDiff Topology BigOperators InnerProductSpace Manifold

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {S M Idx : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype Idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (A : BufferedScalarAtlas Idx n M)

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E q
local notation "IM" => 𝓘(ℝ,X)
local notation "Scale" => TerminalMetricBudget.Scale
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- Freezing a column at the center and projecting it again changes
none of the tensor readings there, even without a rank condition. -/
theorem registered_frozen_shape_at_center (μ : ℝ) (f : X → Y)
    (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q) (y : X) :
    let U := (frame y).comp (strength y)
    let ref := fun z ↦ (firstJetNormal (fderiv ℝ f z)).starProjection.comp U
    physicalMaterialShapeRow tensor μ f ref (fun _ ↦ ContinuousLinearMap.id ℝ Q) y =
      physicalMaterialShapeRow tensor μ f frame strength y := by
  intro U ref
  rw [assembled_material_shape,assembled_material_shape]
  apply congrArg (assembleShapeRows q tensor)
  funext i
  let K := firstJetNormal (fderiv ℝ f y)
  let u := U (EuclideanSpace.single i (1:ℝ))
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let H := fderiv ℝ (fderiv ℝ f) y v w
  change μ⁻¹ * inner ℝ (K.starProjection u) (K.starProjection H) =
    μ⁻¹ * inner ℝ u (K.starProjection H)
  rw [K.inner_starProjection_left_eq_right,
    K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem H)]

/-- At orders zero and one the raw Hessian table has no width loss. -/
theorem registered_installed_low_reference {c : Idx → X} {s : Scale} {F : M → Y}
    {h ε : ℝ} {N : ℕ} (pos : 0 < h) (order : 1 ≤ N)
    (table : FeedbackReferenceTables A c s F h ε N) :
    NativeReferenceSecondThird A c s (1/2) F := by
  intro i y seen f
  have zero := (table h 1 pos le_rfl zero_lt_one le_rfl i y seen 0 (Nat.zero_le _)).2
  have one := (table h 1 pos le_rfl zero_lt_one le_rfl i y seen 1 order).2
  constructor
  · simpa only [Nat.zero_sub,pow_zero,one_mul,ShapeResponse.rawHessian,
      norm_iteratedFDeriv_fderiv] using zero
  · simpa only [Nat.sub_self,pow_zero,one_mul,ShapeResponse.rawHessian,
      norm_iteratedFDeriv_fderiv] using one

private theorem centered_smooth (c : Idx → X) (s : Scale) (F : M → Y)
    (regular : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (i : Idx) (O : Set X)
    (sub : O ⊆ A.observationSet c s i) :
    ContDiffOn ℝ ∞ (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) O := by
  let v := (s:ℝ)⁻¹ • F ((A.chart i).symm (c i))
  have centered : nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s =
      fun z ↦ nativeReferenceMap A c s F i z - v := by
    funext z
    exact smul_sub (s:ℝ)⁻¹ _ _
  rw [centered]
  intro z hz
  exact ((nativeReferenceMap_smooth A c s F regular i z (sub hz)).sub
    (contDiffAt_const (c:=v))).contDiffWithinAt

/-- The given normal columns suffice to differentiate the installed
operator. On this open set contraction with the Hessian needs no derivative
of its normal projector. -/
private theorem registered_column_derivative (μ : ℝ) (f : X → Y) {O : Set X}
    (opened : IsOpen O) (regular : ContDiffOn ℝ ∞ f O)
    (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
    (columns : ∀ k z, z ∈ O →
      let u := physicalShapeColumns frame strength k
      DifferentiableAt ℝ u z ∧ u z ∈ firstJetNormal (fderiv ℝ f z)) (y : X) (hy : y ∈ O) :
    DifferentiableAt ℝ (physicalMaterialShapeRow tensor μ f frame strength) y := by
  let ν := physicalShapeColumns frame strength
  have second := (regular.fderiv_of_isOpen opened (m:=∞) (by simp)).fderiv_of_isOpen
    opened (m:=∞) (by simp)
  have hess := (second.contDiffAt (opened.mem_nhds hy)).differentiableAt (by simp)
  have each (i : Fin q) : DifferentiableAt ℝ (normalizedNormalShapeRow μ f (ν i)) y := by
    let P := (normalHessianPair : Y →L[ℝ] (X →L[ℝ] X →L[ℝ] Y) →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ)
    have base : DifferentiableAt ℝ
        (fun z ↦ μ⁻¹ • P (ν i z) (fderiv ℝ (fderiv ℝ f) z)) y :=
      ((P.differentiableAt.comp y (columns i y hy).1).clm_apply hess).const_smul _
    have eqn := normalizedNormalShapeRow_eqOn_hessian μ f (ν i) (O:=O)
      (fun z hz ↦ (columns i z hz).2)
    exact (base.hasFDerivAt.congr_of_eventuallyEq
      (eqn.eventuallyEq_of_mem (opened.mem_nhds hy))).differentiableAt
  have rows : DifferentiableAt ℝ
      (fun z i ↦ normalizedNormalShapeRow μ f (ν i) z) y := differentiableAt_pi.mpr each
  exact (assembleShapeRows q tensor).differentiableAt.comp y rows

/-- The initial two-column guard is fixed before any installed map or
correction state. The measured bound below concerns only the original
row at the chosen point, prior to transport. -/
theorem exists_registered_center_rows (g : Reference.Draft.Metric n M) (qFrame : ℕ) :
    ∃ cap > 0, cap ≤ (1:ℝ) ∧
    ∀ (c : Idx → X) (s : Scale) (hs : (s:ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ 1 →
    ∀ F : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ F → CurrentPhysicalEllipticity g F →
    ∀ (h ε : ℝ) (N : ℕ), 0 < h → 1 ≤ N → FeedbackReferenceTables A c s F h ε N →
    ∀ (B : ℕ → TransferBlock) (r J : ℕ) (p : State) (P : PhysicalFeedbackParameters n r)
      (L α guard : ℝ) (hg : 0 < guard) (tail : ℕ → ℝ) (order : ℕ),
    1 ≤ J → 0 < α → guard ≤ cap → ‖p.low A c s‖ < guard →
    p.amplitude ≤ physicalUniformThreshold A B tail guard hg r →
    PhysicalCorrectionOrderAt A c s B g F μ L α guard r order p →
    ∀ (low high : ℝ),
    RegisteredComparisonRows tensor A qFrame ((qFrame:ℝ)*2) low high c s hs g F μ (B r) r J p P →
    let w := p.width * p.amplitude^(B r).ε
    let σ := (s:ℝ)*μ
    let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let pair := smoothedCorrectionPair (B r).grade w G.part G.chart G.cutoff p.position demand
    let Fbar := installedPosition F pair.1 σ
    ∀ (i : Idx) (O D : Set X), IsOpen O → O ⊆ A.observationSet c s i →
    D ⊆ O → Convex ℝ D → ∀ y ∈ D, D ⊆ Metric.closedBall y 1 →
    let f := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
    let fn := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
    ∀ (frame : X → E qFrame →L[ℝ] Y) (strength : X → E qFrame →L[ℝ] E qFrame),
    let ν := physicalShapeColumns frame strength
    (∀ k z, z ∈ O → DifferentiableAt ℝ (ν k) z ∧ ν k z ∈ firstJetNormal (fderiv ℝ f z) ∧
      ‖ν k z‖ ≤ 2 ∧ ‖fderiv ℝ (ν k) z‖ ≤ 2) →
    let old := physicalMaterialShapeRow tensor μ f frame strength
    ∀ K : ℝ, ‖old y‖ ≤ K →
    let moved := carrierTransportedFrame f fn frame
    let U := (moved y).comp (strength y)
    let ref := fun z ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection.comp U
    let row := physicalMaterialShapeRow tensor μ fn ref (fun _ ↦ ContinuousLinearMap.id ℝ (E qFrame))
    ‖U‖ ≤ (qFrame:ℝ)*2 ∧ row y = physicalMaterialShapeRow tensor μ fn moved strength y ∧
    ‖row y - old y‖ < 1 ∧ ‖row y‖ ≤ K+1 ∧
    (∀ z ∈ D, ‖fderiv ℝ row z‖ ≤ low) ∧
    ∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r + 2*P.β →
      let ell := Real.sqrt (p.amplitude^x)
      ∃ pos : 0 < ell, ell ≤ w ∧ WeightedJetBound J ⟨ell,pos⟩ D row (max (K+1+low) high) := by
  obtain ⟨cap,hcap,unitCap,buy⟩ := exists_original_two_column_smoothing
    (q:=qFrame) g A tensor 1 zero_lt_one
  refine ⟨cap,hcap,unitCap,?_⟩
  intro c s hs μ hμ unit F smooth metric h ε N hp grade table B r J p P L α guard hg tail
    order many hα safe reached entered source low high prices w σ demand G pair Fbar i O D opened
    observed sub convex y hy ball f fn frame strength ν columns old K measured moved U ref row
  have yo := sub hy
  obtain ⟨wp,_,buffer⟩ := physicalUniformThreshold_buffer A B tail guard hg r p.positive
    entered p.width_pos p.width_le_one
  have absolute := registered_installed_low_reference A hp grade table
  have base (z : X) (hz : z ∈ O) :
      ‖iteratedFDeriv ℝ 2 f z‖ ≤ 2 ∧ ‖iteratedFDeriv ℝ 3 f z‖ ≤ 2 :=
    let jet := absolute i z (observed hz)
    ⟨jet.1.trans (by norm_num),jet.2.trans (by norm_num)⟩
  have differentiable : DifferentiableAt ℝ old y := registered_column_derivative tensor μ f
    opened (centered_smooth A c s F smooth i O observed) frame strength
    (fun k z hz ↦ ⟨(columns k z hz).1,(columns k z hz).2.1⟩) y yo
  have drift : dist (physicalShapeJetAt (physicalMaterialShapeRow tensor μ fn moved strength) y)
      (physicalShapeJetAt old y) < 1 := by
    have same : pair = smoothedCorrectionPair (B r).grade ((s:ℝ)*w)
        A.part A.chart A.cutoff p.position demand :=
      smoothedCorrectionPair_eq_physical A c s (B r).grade (show 0 < w from wp) p.position demand
    have close := buy c s hs μ hμ unit F p.position smooth p.smooth metric.relative
      (reached.le.trans safe) (B r).grade w wp buffer demand i O opened observed base
      frame strength columns y yo differentiable (physicalShapeJetAt old y) (by
        rw [dist_self]
        norm_num)
    dsimp only [moved,fn,Fbar]
    rw [same]
    exact close
  have bound : ‖U‖ ≤ (qFrame:ℝ)*2 := by
    let baseAt := (frame y).comp (strength y)
    have each (k : Fin qFrame) : ‖baseAt (EuclideanSpace.single k (1:ℝ))‖ ≤ 2 :=
      (columns k y yo).2.2.1
    have through := transported_frozen_columns (firstJetNormal (fderiv ℝ fn y))
      (firstJetNormal (fderiv ℝ f y)) baseAt (fun _ ↦ 2) each
    have same : U = (GlobalEmbedding.NormalPolar.actualPolarOperator
        (firstJetNormal (fderiv ℝ fn y)).starProjection
        (firstJetNormal (fderiv ℝ f y)).starProjection).comp baseAt := by
      ext v
      rfl
    rw [same]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using through.2
  have value : row y = physicalMaterialShapeRow tensor μ fn moved strength y :=
    registered_frozen_shape_at_center tensor μ fn moved strength y
  have delta : ‖row y-old y‖ < 1 := by
    rw [value,←dist_eq_norm]
    exact (le_max_left _ (dist (fderiv ℝ (physicalMaterialShapeRow tensor μ fn moved strength) y)
      (fderiv ℝ old y))).trans_lt drift
  have center : ‖row y‖ ≤ K+1 := by
    calc
      _ = ‖row y-old y+old y‖ := by rw [sub_add_cancel]
      _ ≤ ‖row y-old y‖ + ‖old y‖ := norm_add_le _ _
      _ ≤ 1+K := add_le_add delta.le measured
      _ = _ := add_comm _ _
  have paid := prices i U bound
  have first (z : X) (hz : z ∈ D) : ‖fderiv ℝ row z‖ ≤ low := by
    simpa only [norm_iteratedFDeriv_one] using (paid z (observed (sub hz))).1
  refine ⟨bound,value,delta,center,first,?_⟩
  have facts := source.native_source hs
  have regular : ContDiffOn ℝ ∞ fn O := centered_smooth A c s Fbar facts.1 i O observed
  have inj (z : X) (hz : z ∈ O) : Injective (fderiv ℝ fn z) := by
    intro u v heq
    by_contra hne
    have lower : α*‖u-v‖ ≤ ‖fderiv ℝ fn z (u-v)‖ := (facts.2.2 i z (observed hz)).1.2 _
    rw [map_sub,heq,sub_self,norm_zero] at lower
    exact (not_lt_of_ge lower) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have refSmooth : ContDiffOn ℝ ∞ ref O :=
    (prepaid_normal_projector_smooth fn opened regular inj).clm_comp contDiffOn_const
  have rowSmooth : ContDiffOn ℝ ∞ row O :=
    prepaid_physical_shape_row_smooth tensor μ fn opened regular ref refSmooth
      (fun z _ v ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection_apply_mem (U v))
  intro x kind ell
  obtain ⟨pos,short,_⟩ := ((paid y (observed yo)).2 1 zero_lt_one many).2 x kind
  refine ⟨pos,short,?_⟩
  exact prepaid_positive_row_jets_with_center row opened sub convex rowSmooth hy ball center
    first J ⟨ell,pos⟩ (fun k hk upper z hz ↦
      (((paid z (observed (sub hz))).2 k hk upper).2 x kind).2.2)

#print axioms registered_frozen_shape_at_center
#print axioms registered_installed_low_reference
#print axioms exists_registered_center_rows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
