import CriticalEmbedding.Coefficients.NativeChargedGridComponentJets

/-!
# Charged Grid Mean Data & Active Gaussian Grid Counts

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

variable (H₁ : ReachedGaussianTarget R E₀)

/-- Use the two purchased component jets at the broad return. The supplied source is for
the actual triangular means, in the prescribed normalized reference. Its field, the
registered positions and every observation window are retained by the returned grid data. -/
theorem ReachedGaussianPartition.charged_grid_mean_data {q:ℕ} {BIdx F₀:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (stage order p N:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (raw:NativeGridSeedCosts)
    (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (step:{s:ℝ//0<s}) (atoms:∀i:↥E₀.labels,OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (leftFee rightFee:ℝ) :
    let d:=Real.sqrt site.δ
    let means:=fun j:Fin (p+1)=>materialScaledMean (d^j.val)
      (finiteNormalMean Finset.univ (E₀.triangleFields R order p C j))
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let win:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas win stage order rates raw
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
    site.exponent=blockExponent stage+2*params.β → (raw.mean 0).loss=0 → movement≤raw.meanMovement 0 →
    grade≤N → leftFee+rightFee≤(raw.meanError 0:ℝ) →
    (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    SpatialNormalMeanSources (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      (0:Fin 2).castSucc (p+1) means 0 →
    (∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀waves:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step)) × Fin (atoms i).count)→ℝ,
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      U U U (0:Fin 2).castSucc) := by
  classical
  intro d means prim win params grade movement width loss reserve enough budget obs source components waves U
  let continuum:=fun o:L=>fun z:Model=>∑i:↥E₀.labels,
    chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p C par band i d).val z
  refine ⟨originalLatticeWeight_grid_mean (q:=q) tensor βbasis basis site phase wavelength
    stage order rates raw means source atoms prim waves continuum width loss reserve ?_⟩
  let sampled:=fun (o:L) (z:Model)=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) (site.chart o) z
  have paid:=E₀.grid_mean_prices_of_components R order p N grade C par band raw sampled leftFee rightFee
    enough budget obs components
  simpa only [MixedPhysicalSite.withMaterialPhases, continuum, sampled, _root_.sum_apply] using paid

/-- The same broad source is realized with separately selected positive rules at every site. -/
theorem ReachedGaussianPartition.charged_grid_sitewise_mean_data {q:ℕ} {BIdx F₀:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (stage order p N:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (raw:NativeGridSeedCosts)
    (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (step:{s:ℝ//0<s}) (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (leftFee rightFee:ℝ) :
    let d:=Real.sqrt site.δ
    let means:=fun j:Fin (p+1)=>materialScaledMean (d^j.val)
      (finiteNormalMean Finset.univ (E₀.triangleFields R order p C j))
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let win:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas win stage order rates raw
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
    site.exponent=blockExponent stage+2*params.β → (raw.mean 0).loss=0 → movement≤raw.meanMovement 0 →
    grade≤N → leftFee+rightFee≤(raw.meanError 0:ℝ) →
    (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    SpatialNormalMeanSources (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      (0:Fin 2).castSucc (p+1) means 0 →
    (∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀waves:(Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin (atoms j.1 j.2).count)→ℝ,
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      U U U (0:Fin 2).castSucc) := by
  classical
  intro d means prim win params grade movement width loss reserve enough budget obs source components waves U
  let continuum:=fun o:L=>fun z:Model=>∑i:↥E₀.labels,
    chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p C par band i d).val z
  refine ⟨originalSiteLatticeWeight_grid_mean (q:=q) tensor βbasis basis site phase wavelength
    stage order rates raw means source atoms prim waves continuum width loss reserve ?_⟩
  let sampled:=fun (o:L) (z:Model)=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) (site.chart o) z
  have paid:=E₀.grid_mean_prices_of_components R order p N grade C par band raw sampled leftFee rightFee
    enough budget obs components
  simpa only [MixedPhysicalSite.withMaterialPhases, continuum, sampled, _root_.sum_apply] using paid

/-- Every normal summand keeps its actual owner chart before finite reindexing. -/
theorem ReachedGaussianPartition.charged_grid_mean_data_by_room {q:ℕ} {BIdx F₀:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (stage order p N:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (raw:NativeGridSeedCosts)
    (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (step:{s:ℝ//0<s}) (atoms:∀i:↥E₀.labels,OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (leftFee rightFee:ℝ) :
    let d:=Real.sqrt site.δ
    let I₁:=Fin (p+1) × ↥E₀.labels
    let enum:Fin (Fintype.card I₁)≃I₁:=(Fintype.equivFin I₁).symm
    let means:=fun a:Fin (Fintype.card I₁)=>materialScaledMean (d^(enum a).1.val)
      (E₀.triangleFields R order p C (enum a).1 (enum a).2)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let win:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas win stage order rates raw
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
    site.exponent=blockExponent stage+2*params.β → (raw.mean 0).loss=0 → movement≤raw.meanMovement 0 →
    grade≤N → leftFee+rightFee≤(raw.meanError 0:ℝ) →
    (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    SpatialNormalMeanSources (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      (0:Fin 2).castSucc (Fintype.card I₁) means 0 →
    (∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀waves:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step)) × Fin (atoms i).count)→ℝ,
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      U U U (0:Fin 2).castSucc) := by
  classical
  intro d I₁ enum means prim win params grade movement width loss reserve enough budget obs source components waves U
  have assembled : (finiteNormalMean Finset.univ means).field =
      (E₀.triangleMean R order p C d).field := by
    funext x
    let f:=fun a:I₁=> d^a.1.val • (E₀.triangleFields R order p C a.1 a.2).field x
    have hL : (finiteNormalMean Finset.univ means).field x = ∑ a, f (enum a) := by
      simp only [finiteNormalMean, materialScaledMean, means, f, Finset.sum_apply, Pi.smul_apply]
    rw [hL, enum.sum_comp]
    change (∑a:Fin (p+1) × ↥E₀.labels,f a) = _
    rw [Fintype.sum_prod_type]
    simp only [f,ReachedGaussianPartition.triangleMean,finiteNormalMean,materialScaledMean,
      Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
  let continuum:=fun o:L=>fun z:Model=>∑i:↥E₀.labels,
    chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p C par band i d).val z
  refine ⟨originalLatticeWeight_grid_mean (q:=q) tensor βbasis basis site phase wavelength
    stage order rates raw means source atoms prim waves continuum width loss reserve ?_⟩
  intro o z hz k hk u v
  obtain ⟨first,⟨second⟩⟩:=components o z hz (obs o hz) k (hk.trans enough) u v
  let e:=site.chart o
  let size:=‖u‖*‖v‖
  let hpow:=site.amplitude^(9/8:ℝ)
  refine ⟨leftFee*hpow*size,rightFee*hpow*size,?_,?_,?_⟩
  · change leftFee*hpow*size+rightFee*hpow*size≤
      ((raw.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*size
    rw [show (1+1/8:ℝ)=9/8 by norm_num,←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget
      (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · simpa only [MixedPhysicalSite.withMaterialPhases, continuum, hpow, size, Pi.sub_apply, _root_.sub_apply, _root_.sum_apply] using first
  · let supplied:=fun y=>quarticPacketComponent e u v site.demand.val y-
      quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y-continuum o y u v
    let expected:=fun y=>(chartTensorField e site.demand.val y-chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field) y-continuum o y) u v
    have target:z∈e.target:=(interior_subset (obs o hz)).1
    let V:=second.window∩e.target
    have vo:IsOpen V:=second.isOpen.inter e.open_target
    have here:z∈V:=⟨second.mem,target⟩
    have same:EqOn supplied expected V:=by
      intro y hy
      have strain:=mixed_divided_strain_observer site (E₀.triangleMean R order p C d) e
        (original_mixed_chart_maximal (site:=site) o) hy.2
      have val : quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y =
        (chartTensorField e (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field) y) u v := by
        rw [assembled]
        exact congrArg (fun A:ChartForm Model=>A u v) strain
      simp only [expected, supplied, _root_.sub_apply]
      exact congrArg (fun b:ℝ=>quarticPacketComponent e u v site.demand.val y-b-continuum o y u v) val
    change Nonempty (QuarticComponentJet supplied z k site.δ _)
    refine ⟨⟨V,vo,here,?_,?_⟩⟩
    · exact (second.reg.mono (show V⊆second.window from inter_subset_left)).congr_of_mem (fun _ hy=>same hy) here
    · rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
      exact second.restrict_bound vo here

/-- The same owner-preserving mean construction with independent angular rules
at every occupied spatial site. -/
theorem ReachedGaussianPartition.charged_grid_sitewise_mean_data_by_room_at_grade {q:ℕ} {BIdx F₀:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (stage m order p N:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (raw:NativeGridSeedCosts)
    (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (step:{s:ℝ//0<s}) (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (leftFee rightFee:ℝ) :
    let d:=Real.sqrt site.δ
    let I₁:=Fin (p+1) × ↥E₀.labels
    let enum:Fin (Fintype.card I₁)≃I₁:=(Fintype.equivFin I₁).symm
    let means:=fun a:Fin (Fintype.card I₁)=>materialScaledMean (d^(enum a).1.val)
      (E₀.triangleFields R order p C (enum a).1 (enum a).2)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let win:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas win stage m rates raw
    let grade:=quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
    site.exponent=blockExponent stage+2*params.β → (raw.mean 0).loss=0 → movement≤raw.meanMovement 0 →
    grade≤N → leftFee+rightFee≤(raw.meanError 0:ℝ) →
    (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    SpatialNormalMeanSources (q:=q) tensor βbasis basis site phase wavelength stage m rates raw
      (0:Fin 2).castSucc (Fintype.card I₁) means 0 →
    (∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀waves:(Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin (atoms j.1 j.2).count)→ℝ,
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor βbasis basis site phase wavelength stage m rates raw
      U U U (0:Fin 2).castSucc) := by
  classical
  intro d I₁ enum means prim win params grade movement width loss reserve enough budget obs source components waves U
  have assembled : (finiteNormalMean Finset.univ means).field =
      (E₀.triangleMean R order p C d).field := by
    funext x
    let f:=fun a:I₁=> d^a.1.val • (E₀.triangleFields R order p C a.1 a.2).field x
    have hL : (finiteNormalMean Finset.univ means).field x = ∑ a, f (enum a) := by
      simp only [finiteNormalMean, materialScaledMean, means, f, Finset.sum_apply, Pi.smul_apply]
    rw [hL, enum.sum_comp]
    change (∑a:Fin (p+1) × ↥E₀.labels,f a) = _
    rw [Fintype.sum_prod_type]
    simp only [f,ReachedGaussianPartition.triangleMean,finiteNormalMean,materialScaledMean,
      Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
  let continuum:=fun o:L=>fun z:Model=>∑i:↥E₀.labels,
    chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p C par band i d).val z
  refine ⟨originalSiteLatticeWeight_grid_mean (q:=q) tensor βbasis basis site phase wavelength
    stage m rates raw means source atoms prim waves continuum width loss reserve ?_⟩
  intro o z hz k hk u v
  obtain ⟨first,⟨second⟩⟩:=components o z hz (obs o hz) k (hk.trans enough) u v
  let e:=site.chart o
  let size:=‖u‖*‖v‖
  let hpow:=site.amplitude^(9/8:ℝ)
  refine ⟨leftFee*hpow*size,rightFee*hpow*size,?_,?_,?_⟩
  · change leftFee*hpow*size+rightFee*hpow*size≤
      ((raw.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*size
    rw [show (1+1/8:ℝ)=9/8 by norm_num,←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget
      (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · simpa only [MixedPhysicalSite.withMaterialPhases, continuum, hpow, size, Pi.sub_apply, _root_.sub_apply, _root_.sum_apply] using first
  · let supplied:=fun y=>quarticPacketComponent e u v site.demand.val y-
      quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y-continuum o y u v
    let expected:=fun y=>(chartTensorField e site.demand.val y-chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field) y-continuum o y) u v
    have target:z∈e.target:=(interior_subset (obs o hz)).1
    let V:=second.window∩e.target
    have vo:IsOpen V:=second.isOpen.inter e.open_target
    have here:z∈V:=⟨second.mem,target⟩
    have same:EqOn supplied expected V:=by
      intro y hy
      have strain:=mixed_divided_strain_observer site (E₀.triangleMean R order p C d) e
        (original_mixed_chart_maximal (site:=site) o) hy.2
      have val : quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y =
        (chartTensorField e (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field) y) u v := by
        rw [assembled]
        exact congrArg (fun A:ChartForm Model=>A u v) strain
      simp only [expected, supplied, _root_.sub_apply]
      exact congrArg (fun b:ℝ=>quarticPacketComponent e u v site.demand.val y-b-continuum o y u v) val
    change Nonempty (QuarticComponentJet supplied z k site.δ _)
    refine ⟨⟨V,vo,here,?_,?_⟩⟩
    · exact (second.reg.mono (show V⊆second.window from inter_subset_left)).congr_of_mem (fun _ hy=>same hy) here
    · rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
      exact second.restrict_bound vo here

theorem ReachedGaussianPartition.charged_grid_sitewise_mean_data_by_room {q:ℕ} {BIdx F₀:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (stage order p N:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (raw:NativeGridSeedCosts)
    (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (step:{s:ℝ//0<s}) (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (leftFee rightFee:ℝ) :
    let d:=Real.sqrt site.δ
    let I₁:=Fin (p+1) × ↥E₀.labels
    let enum:Fin (Fintype.card I₁)≃I₁:=(Fintype.equivFin I₁).symm
    let means:=fun a:Fin (Fintype.card I₁)=>materialScaledMean (d^(enum a).1.val)
      (E₀.triangleFields R order p C (enum a).1 (enum a).2)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let win:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas win stage order rates raw
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
    site.exponent=blockExponent stage+2*params.β → (raw.mean 0).loss=0 → movement≤raw.meanMovement 0 →
    grade≤N → leftFee+rightFee≤(raw.meanError 0:ℝ) →
    (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    SpatialNormalMeanSources (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      (0:Fin 2).castSucc (Fintype.card I₁) means 0 →
    (∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀waves:(Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin (atoms j.1 j.2).count)→ℝ,
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      U U U (0:Fin 2).castSucc) :=
  E₀.charged_grid_sitewise_mean_data_by_room_at_grade (q:=q) R βbasis basis phase wavelength
    stage order order p N C rates raw par band step atoms leftFee rightFee

private theorem paid_cut_position_support {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (α:M→ℝ) (field:M→Y) (a b:ℝ) :
    tsupport (fun x=>a • (b • (α x • field x)))⊆tsupport field∩tsupport α := by
  apply closure_minimal _ ((isClosed_tsupport _).inter (isClosed_tsupport _))
  intro x hx
  change a • (b • (α x • field x))≠0 at hx
  constructor
  · apply subset_tsupport
    intro zero
    apply hx
    simp [zero]
  · apply subset_tsupport
    intro zero
    apply hx
    simp [zero]

/-- The support body in the physical receiver chart retains both the growing Gaussian
cutoff and the spatial partition amplitude. -/
def ReachedGaussianPartition.chargedGridBody (order:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x h:ℝ} (hh:0<h) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (c:Model) : Set Model :=
  primaryCutoffBody (fun y=>((E₀.gaussian R order i).menu a).cutoff ((h^par.β) • y))
    c ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩ ∩
    (site.chart (owner i.val)).symm ⁻¹' tsupport (E₀.amplitude R i)

/-- Moving the source mask into the two normalized Gaussian profiles retains the
real and imaginary positions at every observer and the same spatial center. -/
private theorem gaussian_mask_positions (ξ : StrongDual ℝ Model) (f g : Model → Target)
    (c : Model) (d : {s : ℝ // 0<s}) (mask : Model → ℝ) (z : Model) :
    let m := fun y : Model => mask (c+(d:ℝ) • y)
    GaussianPrimary.realPosition ξ (m • f) (m • g) c d z =
      mask z • GaussianPrimary.realPosition ξ f g c d z ∧
    GaussianPrimary.imagPosition ξ (m • f) (m • g) c d z =
      mask z • GaussianPrimary.imagPosition ξ f g c d z := by
  intro m
  have same : c+(d:ℝ) • GaussianPrimary.offset c d z=z := by
    rw [GaussianPrimary.offset,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
    abel
  have amp (a : Model → Target) : GaussianPrimary.positionAmplitude (m • a) c d z =
      mask z • GaussianPrimary.positionAmplitude a c d z := by
    change (d:ℝ)^2 • (GaussianPrimary.envelope (GaussianPrimary.offset c d z) •
      (m (GaussianPrimary.offset c d z) • a (GaussianPrimary.offset c d z))) = _
    rw [show m (GaussianPrimary.offset c d z) = mask z by dsimp only [m]; rw [same]]
    simp only [GaussianPrimary.positionAmplitude, smul_smul]
    congr 1
    ring
  let phase := Complex.exp (((GaussianPrimary.phase ξ c z/(d:ℝ)^2:ℝ):ℂ)*Complex.I)
  have carry (j : Fin (criticalDim n)) :
      phase*((GaussianPrimary.positionAmplitude (m • f) c d z j:ℂ)+
        Complex.I*(GaussianPrimary.positionAmplitude (m • g) c d z j:ℂ)) =
      (mask z:ℂ)*(phase*((GaussianPrimary.positionAmplitude f c d z j:ℂ)+
        Complex.I*(GaussianPrimary.positionAmplitude g c d z j:ℂ))) := by
    rw [amp f,amp g]
    change phase*(((mask z*(GaussianPrimary.positionAmplitude f c d z) j:ℝ):ℂ)+
      Complex.I*((mask z*(GaussianPrimary.positionAmplitude g c d z) j:ℝ):ℂ))=_
    push_cast
    ring
  constructor
  · ext j
    change (phase*_).re=mask z*(phase*_).re
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      using congrArg Complex.re (carry j)
  · ext j
    change (phase*_).im=mask z*(phase*_).im
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      using congrArg Complex.im (carry j)

/-- The original partition amplitude in the fixed center's offset coordinates.
Outside its support all jets vanish, so the observation tariff on its purchased
window prices the extension on the entire offset space. -/
theorem ReachedGaussianPartition.charged_offset_mask_price (i : ↥E₀.labels) (N : ℕ)
    (w d : {s:ℝ // 0<s}) (within : (d:ℝ)≤w) (bumps : E₀.PhysicalBumps R w)
    (siteSmall : (site.scale:ℝ)≤1) (c : Model) (Z : Set Model) :
    let e := site.chart (owner i.val)
    let mask := materialChartPart e (E₀.amplitude R i)
    ForcingJet N (⟨1,one_pos⟩:{s:ℝ//0<s}) univ Z (fun y => mask (c+(d:ℝ) • y))
      (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ N) := by
  intro e mask
  let fee := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
  let V := CenteredGaussianMenu.sourceInterior site (owner i.val)
  obtain ⟨hw,priced⟩ := E₀.physical_amplitude_observer R w bumps siteSmall N (owner i.val) V Subset.rfl
  have support : tsupport mask ⊆ V :=
    ((E₀.amplitude_data R).2.2.1 i).2.2.1.trans (fun z hz => (R i.val).source (subset_closure hz))
  have smooth : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  have full (k : ℕ) (hk : k≤N) (z : Model) :
      (w:ℝ)^k*‖iteratedFDeriv ℝ k mask z‖≤fee := by
    by_cases live : z∈tsupport mask
    · have hv := support live
      have ht : z∈e.target := (interior_subset hv).1
      have same : mask =ᶠ[𝓝 z] (E₀.amplitude R i) ∘ (e.symm : Model → M) :=
        Filter.eventually_of_mem (e.open_target.mem_nhds ht) (fun _ hz => materialChartPart_on_target e _ hz)
      rw [((same.iteratedFDeriv ℝ k).eq_of_nhds)]
      exact (priced i).2 k hk z hv
    · have zero : mask =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp live
      rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds]
      have vanishes := (ForcingJet.zero (n:=n) (V:=ℝ) (N:=N) (ell:=w)
        (U:=(univ:Set Model)) (Z:=univ)).budget.2.2 k hk z (mem_univ _)
      exact vanishes.trans (priced i).1
  have sm : ContDiff ℝ ∞ (fun y : Model => mask (c+(d:ℝ) • y)) :=
    smooth.comp (contDiff_const.add (contDiff_id.const_smul _))
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp), (priced i).1,?_⟩
  intro k hk y _
  rw [Correction.Phase1.affine_material_source_jet isOpen_univ k
    (smooth.contDiffOn.of_le (by simp)) c (d:ℝ) y (mem_univ _)]
  simp only [norm_smul,Real.norm_eq_abs,abs_pow,abs_of_pos d.property,one_pow,one_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le within k)
    (norm_nonneg _)).trans (full k hk _)

/-- The native normalized positions use the actual cutoff, damping, chirp,
frequency and both ground vectors. Their price is independent of the value
of the intensity, which is multiplied into the physical field separately. -/
theorem ReachedGaussianPartition.charged_position_profile_price (order N : ℕ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut=physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0<rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    (d w : {s:ℝ // 0<s}) (small : (d:ℝ)≤1) (within : (d:ℝ)≤w)
    (bumps : E₀.PhysicalBumps R w) (siteSmall : (site.scale:ℝ)≤1) (scale : ℝ)
    (hs : scale∈Icc (0:ℝ) 1) (c : Model) (hc : c∈(E₀.equation R i).domain)
    (θ : (R i.val).packet.commonBody) (Z : Set Model) :
    let G := E₀.gaussian R order i
    let mk : PolynomialMark (Fin 1) n (criticalDim n) := (G.menu a).mark θ ((d:ℝ),c)
    let A := groundParameterMenu n rate value positive
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let fee := (2:ℝ)^N * materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ N *
      (A.positionPrice N:ℝ)
    ‖mk.frequency‖≤value ∧ ∀im : Bool,
      ForcingJet N (⟨1,one_pos⟩:{s:ℝ//0<s}) univ Z
        (fun y => GaussianPrimary.envelope y •
          (mask (c+(d:ℝ) • y) • ((G.menu a).cutoff (scale • y) • (G.menu a).amplitude θ ((d:ℝ),c) im y))) fee := by
  intro G mk A mask fee
  have mark := (R i.val).gaussian_mark_bounds (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order rate value early a θ ⟨c,hc⟩ (d:ℝ)
  have freq : ‖mk.frequency‖≤value := (le_max_left ‖mk.frequency‖ _).trans mark.2
  refine ⟨freq,?_⟩
  intro im
  let noWeight := {mk with weight := 0}
  let b := normalizedGroundParameter 1 noWeight
  have inBody : b∈A.parameters := normalizedGroundParameter_mem 1 rate value noWeight one_pos
    (by change |(d:ℝ)|≤1; simpa only [abs_of_pos d.property] using small)
    (by change |(0:ℝ)|≤1; norm_num) mark.2 mark.1
  have same : A.mark b = {mk with weight := 0} := by
    change parameterMark (normalizedGroundParameter 1 noWeight)=_
    simpa only [div_one] using normalizedGroundParameter_mark 1 noWeight
  have original : growingPrimaryProfile (A.mark b) A.cutoff A.coordinate A.grade A.powers true im scale =
      (fun y => GaussianPrimary.envelope y • ((G.menu a).cutoff (scale • y) •
        (G.menu a).amplitude θ ((d:ℝ),c) im y)) := by
    funext y
    rw [growingPrimaryProfile,same]
    rw [congrFun ((G.menu a).cut_amplitude θ ((d:ℝ),c) im scale) y]
    rw [show A.cutoff=(G.menu a).cutoff from cut.symm]
    rfl
  have field := (A.paid N hs inBody Z).2 true im
  rw [original] at field
  have maskJet := E₀.charged_offset_mask_price R i N w d within bumps siteSmall c Z
  have product := ForcingJet.product isOpen_univ (subset_univ Z) maskJet field
  apply product.congr isOpen_univ (subset_univ Z)
  intro y _
  exact smul_comm _ _ _

/- The two spatially located fields carry the same source, phase extension, width
and original node. The cell mass and signed-density square roots stay outside the
normalized profile. Shrinking the physical support by the partition keeps the
entire smaller body in the original compact window. -/
/-- Retain the actual two masked normalized profiles while broadening only their
cutoff certificate for phase extension.  The new cutoff is identically one on the
original nonzero amplitude. Its body is the entire previously purchased room. -/
private theorem ReachedGaussianPartition.buffered_gaussian_placement
    (i:↥E₀.labels) (old:FixedGaussianMaterial site) :
    let e:=site.chart (owner i.val)
    let α:=materialChartPart e (E₀.amplitude R i)
    let frozen:Model→ℝ:=fun y=>α (old.center+(old.width:ℝ) • y)
    ∃src:FixedGaussianMaterial site,src.source=owner i.val ∧ src.center=old.center ∧
      src.frequency=old.frequency ∧ src.width=old.width ∧
      src.body=Metric.closedBall (R i.val).center (E₀.width i.val) ∧
      src.realShape=frozen • old.realShape ∧ src.imagShape=frozen • old.imagShape := by
  intro e α frozen
  let x:=(R i.val).center
  let u:{s:ℝ//0<s}:=⟨E₀.width i.val/4,div_pos (E₀.buffer i.val).1 (by norm_num)⟩
  let pos:Model≃ₜModel:=(nativeCoordinateHomeomorph old.center old.width).symm
  let cut:Model→ℝ:=materialScaledBump x u ∘ (pos:Model→Model)
  have radius:4*(u:ℝ)=E₀.width i.val:=by dsimp only [u];ring
  have half:2*(u:ℝ)=E₀.width i.val/2:=by dsimp only [u];ring
  have regularPos:ContDiff ℝ ∞ (pos:Model→Model):=
    contDiff_const.add (contDiff_id.const_smul (old.width:ℝ))
  have reg:ContDiff ℝ ∞ cut:=(materialScaledBump_contDiff x u).comp regularPos
  have supp:tsupport cut=pos ⁻¹' Metric.closedBall x (E₀.width i.val):=by
    dsimp only [cut]
    rw [tsupport_comp_eq_preimage,materialScaledBump_tsupport,radius]
  have compact:HasCompactSupport cut:=by
    change IsCompact (tsupport cut)
    rw [supp]
    have pre:pos ⁻¹' Metric.closedBall x (E₀.width i.val)=pos.symm '' Metric.closedBall x (E₀.width i.val):=by
      ext y;constructor
      · intro hy;exact ⟨pos y,hy,pos.symm_apply_apply y⟩
      · rintro ⟨z,hz,rfl⟩;simpa only [Set.mem_preimage,pos.apply_symm_apply] using hz
    rw [pre]
    exact (isCompact_closedBall _ _).image pos.symm.continuous
  have body:primaryCutoffBody cut old.center old.width=Metric.closedBall x (E₀.width i.val):=by
    ext y
    rw [primaryCutoffBody_offset,supp,Set.mem_preimage]
    have hps : pos (GaussianPrimary.offset old.center old.width y) = y := by
      dsimp only [pos,nativeCoordinateHomeomorph,GaussianPrimary.offset]
      simp [smul_smul,old.width.property.ne']
    rw [hps]
  have source:tsupport (E₀.amplitude R i)⊆e.source:=by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have one {y:Model} (hy:frozen y≠0) : cut y=1:=by
    have member:pos y∈tsupport α:=subset_tsupport _ hy
    rw [show tsupport α=e '' tsupport (E₀.amplitude R i) from materialChartPart_tsupport e _ source] at member
    obtain ⟨p,hp,eqp⟩:=member
    have nearCore:e p∈Metric.ball x (E₀.width i.val/2):=
      (E₀.subordinate i (by rwa [←((E₀.amplitude_data R).1 i).2.2.1])).2
    apply materialScaledBump_one x u
    rw [←eqp,half]
    exact (Metric.mem_ball.mp nearCore).le
  have regularFrozen:ContDiff ℝ ∞ frozen:=((E₀.amplitude_data R).2.2.1 i).1.comp regularPos
  have unchanged (f:Model→Target):cut • (frozen • f)=frozen • f:=by
    funext y
    change cut y • (frozen y • f y) = frozen y • f y
    by_cases h:frozen y=0
    · rw [h,zero_smul,smul_zero]
    · rw [one h,one_smul]
  have target:primaryCutoffBody cut old.center old.width⊆e.target:=
    by rw [body];exact (E₀.buffer i.val).2.trans inter_subset_right
  have window:e.symm '' primaryCutoffBody cut old.center old.width⊆site.window (owner i.val):=by
    rintro _ ⟨y,hy,rfl⟩
    rw [body] at hy
    exact (interior_subset ((R i.val).source (subset_closure ((E₀.buffer i.val).2 hy).1))).2
  let src:FixedGaussianMaterial site:=
    ⟨owner i.val,old.center,old.width,old.frequency,cut,reg,compact,frozen • old.realShape,
      frozen • old.imagShape,regularFrozen.smul old.smooth_shapes.1,regularFrozen.smul old.smooth_shapes.2,
      target,window⟩
  exact ⟨src,rfl,rfl,rfl,rfl,body,unchanged _,unchanged _⟩

theorem ReachedGaussianPartition.charged_site_sampled_material_with_buffer (order p N : ℕ) (C : ℝ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut=physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0<rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀) (small:h₀≤1)
    (admitted:E₀.admitsBand R order par x h₀ i a) (w:{t:ℝ//0<t})
    (within:Real.sqrt (h₀^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (c : Model) (hc : c∈(E₀.equation R i).domain) (jac : ℝ)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count) :
    let G := E₀.gaussian R order i
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let d : {v:ℝ//0<v} := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let e := site.chart (owner i.val)
    let K := E₀.chargedGridBody R order par (x:=x) hp i a c
    let U := atoms.positions (E₀.chargedBandPrimary R order p C par band i a d jac c)
    let field := materialAmplitudePrimary ((Q.plan a).family d c)
      (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1
    let magnitude := Real.sqrt (atoms.weight j) *
      Real.sqrt (jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c))
    let base := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let fee := (2:ℝ)^(N+1)*base*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    ∃ src : FixedGaussianMaterial site,src.source=owner i.val ∧ src.center=c ∧ src.width=d ∧
      src.frequency=((G.menu a).mark (atoms.point j) ((d:ℝ),c)).frequency ∧ src.body=Metric.closedBall (R i.val).center (E₀.width i.val) ∧ K⊆src.body ∧
      e.symm '' K ⊆ site.window (owner i.val) ∧
      ∃ data : SampledGaussianMaterial e K (field.realPosition (atoms.point j)) (field.imagPosition (atoms.point j))
          (src.extension.phase ∘ (e.symm : Model → M)) ((d:ℝ)^2) N,
        data.center=c ∧ data.spatial=d ∧ data.frequency=src.frequency ∧ ‖data.frequency‖≤value ∧
        (data.profile:ℝ)=fee ∧
        U.realPosition j=magnitude • field.realPosition (atoms.point j) ∧
        U.imagPosition j=magnitude • field.imagPosition (atoms.point j) := by
  classical
  intro G Q d e K U field magnitude base fee
  let θ := atoms.point j
  let plan := Q.plan a
  have good : (d:ℝ)∈Ioc (0:ℝ) plan.cap :=
    ⟨d.property, ((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
  have active : c∈plan.tube.centerWindow := plan.tube.centers (subset_closure hc)
  let orig := plan.selected (d:ℝ) good c active θ
  have rad : Q.radius a d = h₀^par.β := ((physical_band_radius par band).2.2 h₀ hp).1
  have sub : K ⊆ orig.body := by
    change _ ⊆ primaryCutoffBody (fun y => (G.menu a).cutoff (Q.radius a d • y)) c d
    rw [rad]
    exact inter_subset_left
  let mask := materialChartPart e (E₀.amplitude R i)
  let frozen := fun y : Model => mask (c+(d:ℝ) • y)
  let Z := GaussianPrimary.offset c d '' K
  have legal : (d:ℝ)≤1 := admitted.1
  have hScale : h₀^par.β ∈ Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg hp.le _,Real.rpow_le_one hp.le small par.beta_pos.le⟩
  have raw := E₀.charged_position_profile_price R order (N+1) i a cut rate value positive early
    d w legal within bumps siteSmall (h₀^par.β) hScale c hc θ Z
  have jets (im : Bool) : ForcingJet (N+1) (⟨1,one_pos⟩:{s:ℝ//0<s}) univ Z
      (fun y => GaussianPrimary.envelope y • (frozen y •
        ((G.menu a).cutoff (Q.radius a d • y) • (G.menu a).amplitude θ ((d:ℝ),c) im y))) fee := by
    rw [rad]
    exact raw.2 im
  let B := orig.extension.buffer
  have placed := plan.family_at (d:ℝ) good c active
  have hchart : orig.chart = e := rfl
  have hcenter : orig.center = c := rfl
  have rb : EqOn ((field.realPosition θ) ∘ (e.symm:Model→M))
      (GaussianPrimary.realPosition orig.frequency (frozen • orig.realShape) (frozen • orig.imagShape) c d) B := by
    intro z hz
    have ht : z∈e.target := orig.extension.domainIn hz
    change E₀.amplitude R i (e.symm z) • (plan.family (d:ℝ) c).realPosition θ (e.symm z) = _
    rw [placed]
    change _ • (orig.onManifold orig.nativeReal ∘ (e.symm:Model→M)) z=_
    have hamp : E₀.amplitude R i (e.symm z) = mask z := (materialChartPart_on_target e (E₀.amplitude R i) ht).symm
    rw [←hchart,(orig.real_spec.2.2 z ht).eq_of_nhds,hchart,hamp]
    exact (gaussian_mask_positions orig.frequency orig.realShape orig.imagShape c d mask z).1.symm
  have ib : EqOn ((field.imagPosition θ) ∘ (e.symm:Model→M))
      (GaussianPrimary.imagPosition orig.frequency (frozen • orig.realShape) (frozen • orig.imagShape) c d) B := by
    intro z hz
    have ht : z∈e.target := orig.extension.domainIn hz
    change E₀.amplitude R i (e.symm z) • (plan.family (d:ℝ) c).imagPosition θ (e.symm z) = _
    rw [placed]
    change _ • (orig.onManifold orig.nativeImag ∘ (e.symm:Model→M)) z=_
    have hamp : E₀.amplitude R i (e.symm z) = mask z := (materialChartPart_on_target e (E₀.amplitude R i) ht).symm
    rw [←hchart,(orig.imag_spec.2.2 z ht).eq_of_nhds,hchart,hamp]
    exact (gaussian_mask_positions orig.frequency orig.realShape orig.imagShape c d mask z).2.symm
  let data : SampledGaussianMaterial e K (field.realPosition θ) (field.imagPosition θ)
      (orig.extension.phase ∘ (e.symm:Model→M)) ((d:ℝ)^2) N :=
    ⟨c,orig.frequency,d,rfl,frozen • orig.realShape,frozen • orig.imagShape,B,univ,
      orig.extension.openBuffer,isOpen_univ,sub.trans orig.extension.bodyIn,orig.extension.domainIn,
      (fun _ _ => mem_univ _),orig.extension.agrees,rb,ib,⟨fee,(jets false).budget.2.1⟩,jets false,jets true⟩
  obtain ⟨buffer,oe,ce,fe,we,be,_realShape,_imagShape⟩:=
    E₀.buffered_gaussian_placement R i orig
  have keep:K⊆buffer.body:=by
    intro z hz
    have ht:z∈e.target:=orig.target (sub hz)
    have small:(e.symm z)∈tsupport (E₀.part i:M→ℝ):=by
      rw [←((E₀.amplitude_data R).1 i).2.2.1]
      exact hz.2
    have inside:dist z (R i.val).center<E₀.width i.val/2:=by
      simpa only [e,(site.chart (owner i.val)).right_inv ht] using Metric.mem_ball.mp (E₀.subordinate i small).2
    rw [be]
    exact Metric.mem_closedBall.mpr (inside.le.trans (half_le_self (E₀.buffer i.val).1.le))
  have agrees:EqOn (buffer.extension.phase ∘ (e.symm:Model→M))
      (GaussianPrimary.phase orig.frequency c) buffer.extension.buffer:=by
    intro z hz
    have eqn:=buffer.extension.agrees hz
    change buffer.extension.phase (buffer.chart.symm z)=GaussianPrimary.phase buffer.frequency buffer.center z at eqn
    simpa only [FixedGaussianMaterial.chart,oe,ce,hcenter,fe,e,Function.comp_apply] using eqn
  let bought:SampledGaussianMaterial e K (field.realPosition θ) (field.imagPosition θ)
      (buffer.extension.phase ∘ (e.symm:Model→M)) ((d:ℝ)^2) N:=
    {center:=data.center,frequency:=data.frequency,spatial:=data.spatial,width:=data.width,
     realShape:=data.realShape,imagShape:=data.imagShape,native:=data.native∩buffer.extension.buffer,
     normalized:=data.normalized,openNative:=data.openNative.inter buffer.extension.openBuffer,
     openNormalized:=data.openNormalized,marked:=fun _ hz=>⟨data.marked hz,buffer.extension.bodyIn (keep hz)⟩,
     target:=fun _ hz=>data.target hz.1,maps:=fun _ hz=>data.maps hz.1,phase:=fun _ hz=>agrees hz.2,
     realPosition:=fun _ hz=>data.realPosition hz.1,imagPosition:=fun _ hz=>data.imagPosition hz.1,
     profile:=data.profile,realJets:=data.realJets,imagJets:=data.imagJets}
  refine ⟨buffer,oe,ce,we,fe,be,keep,(Set.image_mono sub).trans orig.window,bought,rfl,rfl,fe.symm,raw.1,rfl,?_,?_⟩
  · funext z
    dsimp only [U,OriginalAngularAtoms.positions,ReachedGaussianPartition.chargedBandPrimary,
      GlobalSamplingPrimary.reweight,GlobalSamplingPrimary.select,field,magnitude,G,Q,
      Function.comp_apply,Pi.smul_apply]
    rw [smul_smul]
  · funext z
    dsimp only [U,OriginalAngularAtoms.positions,ReachedGaussianPartition.chargedBandPrimary,
      GlobalSamplingPrimary.reweight,GlobalSamplingPrimary.select,field,magnitude,G,Q,
      Function.comp_apply,Pi.smul_apply]
    rw [smul_smul]

theorem ReachedGaussianPartition.charged_site_sampled_material_with_mark (order p N : ℕ) (C : ℝ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut=physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0<rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀) (small:h₀≤1)
    (admitted:E₀.admitsBand R order par x h₀ i a) (w:{t:ℝ//0<t})
    (within:Real.sqrt (h₀^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (c : Model) (hc : c∈(E₀.equation R i).domain) (jac : ℝ)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count) :
    let G := E₀.gaussian R order i
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let d : {v:ℝ//0<v} := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let e := site.chart (owner i.val)
    let K := E₀.chargedGridBody R order par (x:=x) hp i a c
    let U := atoms.positions (E₀.chargedBandPrimary R order p C par band i a d jac c)
    let field := materialAmplitudePrimary ((Q.plan a).family d c)
      (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1
    let magnitude := Real.sqrt (atoms.weight j) *
      Real.sqrt (jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c))
    let base := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let fee := (2:ℝ)^(N+1)*base*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    ∃ src : FixedGaussianMaterial site,src.source=owner i.val ∧ src.center=c ∧ src.width=d ∧
      src.frequency=((G.menu a).mark (atoms.point j) ((d:ℝ),c)).frequency ∧ K⊆src.body ∧
      e.symm '' K ⊆ site.window (owner i.val) ∧
      ∃ data : SampledGaussianMaterial e K (field.realPosition (atoms.point j)) (field.imagPosition (atoms.point j))
          (src.extension.phase ∘ (e.symm : Model → M)) ((d:ℝ)^2) N,
        data.center=c ∧ data.spatial=d ∧ data.frequency=src.frequency ∧ ‖data.frequency‖≤value ∧
        (data.profile:ℝ)=fee ∧
        U.realPosition j=magnitude • field.realPosition (atoms.point j) ∧
        U.imagPosition j=magnitude • field.imagPosition (atoms.point j) := by
  intro G Q d e K U field magnitude base fee
  obtain ⟨src,source,center,width,frequency,_,keep,carried,bought⟩:=
    E₀.charged_site_sampled_material_with_buffer R order p N C i a cut rate value positive early par
      band hp small admitted w within bumps siteSmall c hc jac atoms j
  exact ⟨src,source,center,width,frequency,keep,carried,bought⟩

theorem ReachedGaussianPartition.charged_site_sampled_material (order p N : ℕ) (C : ℝ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut=physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0<rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀) (small:h₀≤1)
    (admitted:E₀.admitsBand R order par x h₀ i a) (w:{t:ℝ//0<t})
    (within:Real.sqrt (h₀^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (c : Model) (hc : c∈(E₀.equation R i).domain) (jac : ℝ)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count) :
    let G := E₀.gaussian R order i
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let d : {v:ℝ//0<v} := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let e := site.chart (owner i.val)
    let K := E₀.chargedGridBody R order par (x:=x) hp i a c
    let U := atoms.positions (E₀.chargedBandPrimary R order p C par band i a d jac c)
    let field := materialAmplitudePrimary ((Q.plan a).family d c)
      (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1
    let magnitude := Real.sqrt (atoms.weight j) *
      Real.sqrt (jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c))
    let base := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let fee := (2:ℝ)^(N+1)*base*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    ∃ src : FixedGaussianMaterial site,src.source=owner i.val ∧ src.center=c ∧ src.width=d ∧
      e.symm '' K ⊆ site.window (owner i.val) ∧
      ∃ data : SampledGaussianMaterial e K (field.realPosition (atoms.point j)) (field.imagPosition (atoms.point j))
          (src.extension.phase ∘ (e.symm : Model → M)) ((d:ℝ)^2) N,
        data.center=c ∧ data.spatial=d ∧ data.frequency=src.frequency ∧ ‖data.frequency‖≤value ∧
        (data.profile:ℝ)=fee ∧
        U.realPosition j=magnitude • field.realPosition (atoms.point j) ∧
        U.imagPosition j=magnitude • field.imagPosition (atoms.point j) := by
  intro G Q d e K U field magnitude base fee
  obtain ⟨src,ownerEq,cEq,dEq,_,_,window,data⟩ := E₀.charged_site_sampled_material_with_mark R
    order p N C i a cut rate value positive early par band hp small admitted w within bumps siteSmall c hc jac atoms j
  exact ⟨src,ownerEq,cEq,dEq,window,data⟩

/-- Both physical positions, after both actual square-root weights, have support in the
same closed body. The coordinate halo concerns the actual center of this primary. -/
theorem ReachedGaussianPartition.charged_grid_position_body (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (c:Model) (hc:c∈(E₀.equation R i).domain) (jac:ℝ)
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j:Fin atoms.count) :
    let d:=Real.sqrt (h^x)
    let e:=site.chart (owner i.val)
    let B:=E₀.chargedGridBody R order par (x:=x) hh i a c
    let positions:=atoms.positions (E₀.chargedBandPrimary R order p C par band i a d jac c)
    IsClosed (e.symm '' B) ∧ B⊆e.target ∧
      tsupport (positions.realPosition j)⊆e.symm '' B ∧
      tsupport (positions.imagPosition j)⊆e.symm '' B ∧
      e.symm '' B⊆tsupport (E₀.amplitude R i) ∧
      ∀cap:ℝ≥0,(∀y∈tsupport ((E₀.gaussian R order i).menu a).cutoff,∀k:Fin n,|y k|≤cap) →
        ∀z∈B,∀k:Fin n,|(z-c) k|≤d*((cap:ℝ)/h^par.β) := by
  classical
  intro d e B positions
  let G:=E₀.gaussian R order i
  let Q:=powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let P:=Q.plan a
  have positiveWidth:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have good:d∈Ioc 0 P.cap:=⟨positiveWidth,((E₀.admitsBand_iff R order par band hh i a).mp admitted).2⟩
  have active:c∈P.tube.centerWindow:=P.tube.centers (subset_closure hc)
  let material:=P.selected d good c active (atoms.point j)
  let χ:=((G.menu a).cutoff)
  let τ:=h^par.β
  let supportBody:=primaryCutoffBody (fun y=>χ (τ • y)) c ⟨d,positiveWidth⟩
  have radius:Q.radius a d=τ:=((physical_band_radius par band).2.2 h hh).1
  have bodyEq:material.body=supportBody:=by
    change primaryCutoffBody (fun y=>χ (Q.radius a d • y)) c ⟨d,positiveWidth⟩=_
    rw [radius]
  have imageEq:e.symm '' B=(e.symm '' supportBody)∩tsupport (E₀.amplitude R i):=by
    ext q
    constructor
    · rintro ⟨z,⟨hz,cut⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,cut⟩
    · rintro ⟨⟨z,hz,rfl⟩,cut⟩
      exact ⟨z,⟨hz,cut⟩,rfl⟩
  have close:IsClosed (e.symm '' supportBody):=by rw [←bodyEq];exact material.closedBody
  have target:supportBody⊆e.target:=by rw [←bodyEq];exact material.target
  let V:=P.family d c
  have base:tsupport (V.realPosition (atoms.point j))⊆e.symm '' supportBody ∧
      tsupport (V.imagPosition (atoms.point j))⊆e.symm '' supportBody:=by
    rw [show V=FixedGaussianMaterial.family (P.selected d good c active) from P.family_at d good c active,←bodyEq]
    exact ⟨material.real_spec.2.1,material.imag_spec.2.1⟩
  let gain:=jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c)
  have re:=paid_cut_position_support (E₀.amplitude R i) (V.realPosition (atoms.point j))
    (Real.sqrt (atoms.weight j)) (Real.sqrt gain)
  have im:=paid_cut_position_support (E₀.amplitude R i) (V.imagPosition (atoms.point j))
    (Real.sqrt (atoms.weight j)) (Real.sqrt gain)
  refine ⟨imageEq.symm ▸ close.inter (isClosed_tsupport _),inter_subset_left.trans target,?_,?_,?_,?_⟩
  · rw [imageEq]
    exact re.trans (inter_subset_inter base.1 Subset.rfl)
  · rw [imageEq]
    exact im.trans (inter_subset_inter base.2 Subset.rfl)
  · rw [imageEq]
    exact inter_subset_right
  · intro cap bounded z hz k
    exact primaryCutoffBody_coordinate_bound _ c ⟨d,positiveWidth⟩
      (scaled_primary_cutoff_radius χ (Real.rpow_pos_of_pos hh _) bounded) z hz.1 k

theorem active_gaussian_grid_count {A Room : Type*} [Fintype Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (index : A → Fin n → ℤ)
    (unique : Injective (fun a => (room a, sheet a, angle a, index a)))
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a ∈ S, room a ∈ kept)
    (hs : ∀ a ∈ S, sheet a < sheets) (ha : ∀ a ∈ S, angle a < angles)
    (coord : Room → Fin n → ℝ) {radius : ℝ} (hr : 0 ≤ radius)
    («near» : ∀ a ∈ S, ∀ k, |coord (room a) k - (index a k : ℝ)| ≤ radius) :
    (S.card : ℝ) ≤ ((rooms * sheets * angles : ℕ) : ℝ) * (2 * radius + 5)^n := by
  classical
  let tag (a : ↥S) : ↥kept × Fin sheets × Fin angles :=
    (⟨room a.val, active a.val a.property⟩, ⟨sheet a.val, hs a.val a.property⟩,
      ⟨angle a.val, ha a.val a.property⟩)
  have inj : Injective (fun a : ↥S => (tag a, index a.val)) := by
    intro a b e
    apply Subtype.ext
    apply unique
    have h4 : index a.val = index b.val := congrArg Prod.snd e
    exact Prod.ext (congrArg (fun p => p.1.1.val) e)
      (Prod.ext (congrArg (fun p => p.1.2.1.val) e)
        (Prod.ext (congrArg (fun p => p.1.2.2.val) e) h4))
  let J := ↥kept × Fin sheets × Fin angles
  have counted := primary_grid_card_of_real_coordinate_bounds (Finset.univ : Finset ↥S)
    tag (fun a => index a.val) inj (fun a : J => coord a.1.val) hr
    (fun a _ k => «near» a.val a.property k)
  have cap : Fintype.card J ≤ rooms * sheets * angles := by
    simpa [J, Nat.mul_assoc] using Nat.mul_le_mul_right angles (Nat.mul_le_mul_right sheets size)
  rw [Finset.card_univ, Fintype.card_coe] at counted
  exact counted.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity))

private theorem gaussian_grid_register_injective {Room : Type*}
    (sheets angles : Room → ℕ) (sites : Room → Finset (Fin n → ℤ)) :
    let layout := Σ i : Room, Fin (Fintype.card (Fin (sheets i) × ↥(sites i))) × Fin (angles i)
    let dec := fun (i : Room) => (Fintype.equivFin (Fin (sheets i) × ↥(sites i))).symm
    Injective (fun a : layout =>
      (a.1, (dec a.1 a.2.1).1.val, a.2.2.val, -(dec a.1 a.2.1).2.val)) := by
  classical
  intro layout dec
  rintro ⟨i,l,j⟩ ⟨i',l',j'⟩ e
  have eq₁ : i = i' := congrArg Prod.fst e
  subst i'
  have sh : (dec i l).1.val = (dec i l').1.val := congrArg (fun p => p.2.1) e
  have atEq : j.val = j'.val := congrArg (fun p => p.2.2.1) e
  have siteEq : -(dec i l).2.val = -(dec i l').2.val := congrArg (fun p => p.2.2.2) e
  have lEq : l = l' := (dec i).injective
    (Prod.ext (Fin.ext sh) (Subtype.ext (neg_injective siteEq)))
  have jEq : j = j' := Fin.ext atEq
  subst l'
  subst j'
  rfl

theorem ReachedGaussianPartition.grid_cover_with_data [DecidableEq L]
    (order:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (sheets angles:ℕ)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (U:MixedPhysicalWeight (ℕ⊕ℕ) n M) (room:Fin U.weight.count→↥E₀.labels)
    (pick:∀a:Fin U.weight.count,E₀.chargedGridIndex R (room a) step)
    (angle:Fin U.weight.count→ℕ) (angleBound:∀a,angle a<angles)
    (inj:Injective (fun a:Fin U.weight.count=>(room a,(pick a).1.val,angle a,-(pick a).2.val)))
    (label:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) :
    let d:=Real.sqrt (site.amplitude^x)
    let source:=fun a=>owner (room a).val
    let center:=fun a=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let B:=fun a=>E₀.chargedGridBody R order par (x:=x) site.positive
      (room a) (pick a).1 (center a)
    let rate:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    (∀a,let e:=site.chart (source a)
      IsClosed (e.symm '' B a) ∧ B a⊆e.target ∧ tsupport (U.weight.realField a)⊆e.symm '' B a ∧
      tsupport (U.weight.imagField a)⊆e.symm '' B a ∧ e.symm '' B a⊆tsupport (E₀.amplitude R (room a)) ∧
      ∀cap:ℝ≥0,(∀y∈tsupport ((E₀.gaussian R order (room a)).menu (pick a).1).cutoff,∀k:Fin n,|y k|≤cap) →
        ∀z∈B a,∀k:Fin n,|(z-center a) k|≤d*((cap:ℝ)/site.amplitude^par.β)) →
    ∃cover:MixedPrimaryCover site U,cover.countRate=rate.coefficient ∧ cover.loss=rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
      (∀a,cover.body a⊆(site.chart (cover.source a)).target) ∧ cover.source=source ∧ cover.body=B := by
  classical
  intro d source center B rate body
  let idx:=fun a=> -(pick a).2.val
  have tgt (a:Fin U.weight.count): B a ⊆ (site.chart (source a)).target := (body a).2.1
  let tau:ℝ≥0:=⟨par.β,par.beta_pos.le⟩
  let cov:MixedPrimaryCover site U := {
    source:=source, body:=B, primary:=fun a=>Sum.inl a.val,
    closed:=fun a=>(body a).1, realBody:=fun a=>(body a).2.2.1,
    imagBody:=fun a=>(body a).2.2.2.1, label:=fun a=>Or.inl (label a),
    countRate:=rate.coefficient, loss:=rate.loss*tau, count:=by
      intro o z _
      let point:=(site.chart o).symm z
      let S:=activeIntegerPacketModes site.chart source B o z
      obtain ⟨hw,_,_,_,overlap,supportEq,_⟩:=bumps
      let patch:=fun i:↥E₀.labels=>materialPhysicalBump (site.chart (owner i.val)) (R i.val).center
        (⟨(w:ℝ),hw⟩:{s:ℝ//0<s})
      let kept:Finset ↥E₀.labels:=Finset.univ.filter (fun i=>point∈tsupport (patch i))
      have active (a:Fin U.weight.count)(ha:a∈S):
          point∈(site.chart (source a)).symm '' B a := (Finset.mem_filter.mp ha).2
      have keeps (a:Fin U.weight.count)(ha:a∈S):room a∈kept:=by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        have supportAgree : tsupport (E₀.amplitude R (room a))=tsupport (patch (room a)) :=
          (materialSquareAmplitude_tsupport E₀.amplitudeBase _).trans (supportEq _)
        rw [←supportAgree]
        exact (body a).2.2.2.2.1 (active a ha)
      let h:=site.amplitude
      let radius:ℝ:=2*h^(-(2:ℝ)*par.β)
      let coord (i:↥E₀.labels) : Fin n→ℝ :=
        fun k=>((step:ℝ)⁻¹ • ((site.chart (owner i.val)) point-(0:Model))) k
      have «near» (a:Fin U.weight.count)(ha:a∈S):∀k,|coord (room a) k-(idx a k:ℝ)|≤radius:=by
        obtain ⟨y,hy,back⟩:=active a ha
        have chartEq:(site.chart (source a)) point=y:=by
          rw [←back]
          exact (site.chart (source a)).right_inv (tgt a hy)
        have cut:∀y∈tsupport ((E₀.gaussian R order (room a)).menu (pick a).1).cutoff,
            ∀k:Fin n,|y k|≤(2:ℝ):=by
          intro v hv k
          have inside: v∈Metric.closedBall (0:Model) 2:=(R (room a).val).ground.cutSupport hv
          have close:‖v‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using inside
          exact (PiLp.norm_apply_le v k).trans close
        have scaled : d * (2/h^par.β) = (step:ℝ)*radius := by
          rw [spacing]
          change d*(2/site.amplitude^par.β)=
            (d*site.amplitude^par.β)*(2*site.amplitude^(-(2:ℝ)*par.β))
          rw [show -(2:ℝ)*par.β=(-par.β)+(-par.β) by ring,
            Real.rpow_add site.positive,Real.rpow_neg site.positive.le]
          field_simp [(Real.rpow_pos_of_pos site.positive par.β).ne'] <;> ring
        intro k
        change |((step:ℝ)⁻¹ • ((site.chart (source a)) point-(0:Model))) k-(idx a k:ℝ)|≤radius
        rw [chartEq]
        refine primaryGrid_coordinate_bound (0:Model) y step (idx a) ?_ k
        intro j
        rw [←show center a=nativeGridCenter (0:Model) step (idx a) from physicalLatticeSite_original step _]
        exact ((body a).2.2.2.2.2 (2:ℝ≥0) cut y hy j).trans_eq scaled
      let tags:=physicalMaterialOverlap (n:=n) M L*sheets*angles
      have raw: (S.card:ℝ)≤(tags:ℝ)*(2*radius+5)^n:=
        active_gaussian_grid_count S kept room (fun a=>(pick a).1.val) angle
          idx inj (physicalMaterialOverlap (n:=n) M L) sheets angles (overlap point) keeps
          (fun a _=>(pick a).1.isLt.trans_le (sheetBound _))
          (fun a _=>angleBound a) coord (mul_nonneg zero_le_two (Real.rpow_nonneg site.positive.le _)) «near»
      have paid:=primaryGridCountRate_pays S tags (2:ℝ≥0) 2 (δ:=site.δ) site.positive small par.beta_pos.le raw
      have hb := paid.bound
      simp only [S,ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one] at hb
      have htau : (tau : ℝ) = par.β := rfl
      rw [NNReal.coe_mul, htau, ← neg_mul]
      exact hb }
  exact ⟨cov,rfl,rfl,tgt,rfl,rfl⟩

private theorem ReachedGaussianPartition.grid_cover_of_register [DecidableEq L]
    (order:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (sheets angles:ℕ)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (U:MixedPhysicalWeight (ℕ⊕ℕ) n M) (room:Fin U.weight.count→↥E₀.labels)
    (pick:∀a:Fin U.weight.count,E₀.chargedGridIndex R (room a) step)
    (angle:Fin U.weight.count→ℕ) (angleBound:∀a,angle a<angles)
    (inj:Injective (fun a:Fin U.weight.count=>(room a,(pick a).1.val,angle a,-(pick a).2.val)))
    (label:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) :
    let d:=Real.sqrt (site.amplitude^x)
    let source:=fun a=>owner (room a).val
    let center:=fun a=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let B:=fun a=>E₀.chargedGridBody R order par (x:=x) site.positive
      (room a) (pick a).1 (center a)
    let rate:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    (∀a,let e:=site.chart (source a)
      IsClosed (e.symm '' B a) ∧ B a⊆e.target ∧ tsupport (U.weight.realField a)⊆e.symm '' B a ∧
      tsupport (U.weight.imagField a)⊆e.symm '' B a ∧ e.symm '' B a⊆tsupport (E₀.amplitude R (room a)) ∧
      ∀cap:ℝ≥0,(∀y∈tsupport ((E₀.gaussian R order (room a)).menu (pick a).1).cutoff,∀k:Fin n,|y k|≤cap) →
        ∀z∈B a,∀k:Fin n,|(z-center a) k|≤d*((cap:ℝ)/site.amplitude^par.β)) →
    ∃cover:MixedPrimaryCover site U,cover.countRate=rate.coefficient ∧ cover.loss=rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∀a,cover.body a⊆(site.chart (cover.source a)).target := by
  intro d source center B rate specs
  obtain ⟨cover,hc,hl,targets,_,_⟩ := E₀.grid_cover_with_data R order par (x:=x)
    small step spacing w bumps sheets angles sheetBound U room pick angle angleBound inj label specs
  exact ⟨cover,hc,hl,targets⟩

/-- The original fixed angular labels and both signed positions have one actual primary
cover. Only rooms meeting the observation contribute to its count coefficient. -/
theorem ReachedGaussianPartition.charged_grid_primary_cover [DecidableEq L] (order p:ℕ) (C:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s})
    (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w)
    (sheets angles:ℕ) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i,(atoms i).count≤angles)
    (waves:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step)) × Fin (atoms i).count)→ℝ) :
    let d:=Real.sqrt (site.amplitude^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    let rate:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L * sheets * angles) 2 2
    ∃ cover:MixedPrimaryCover site U, cover.countRate=rate.coefficient ∧
      cover.loss=rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∀a,cover.body a⊆(site.chart (cover.source a)).target := by
  classical
  intro d prim U rate
  let sites (i:↥E₀.labels):=physicalLatticeSites
    (closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step
  let Layout:=Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step)) × Fin (atoms i).count
  let enum : Fin U.weight.count ≃ Layout := (Fintype.equivFin Layout).symm
  let room (a:Fin U.weight.count):=(enum a).1
  let dec (i:↥E₀.labels):=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
  let pick (a:Fin U.weight.count):=dec (room a) (enum a).2.1
  let angle (a:Fin U.weight.count):=(enum a).2.2
  let idx (a:Fin U.weight.count):= -(pick a).2.val
  let center (a:Fin U.weight.count):=physicalLatticeSite (step:ℝ) (pick a).2.val
  have loc (a:Fin U.weight.count):center a∈(E₀.equation R (room a)).domain:=by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  let jac:=((step:ℝ)/d)^n
  have body (a:Fin U.weight.count):=
    E₀.charged_grid_position_body R order p C par band site.positive (room a) (pick a).1
      (admitted _ _) (center a) (loc a) jac (atoms (room a)) (angle a)
  have inj : Injective (fun a:Fin U.weight.count=>
      (room a,(pick a).1.val,(angle a).val,idx a)) :=
    (gaussian_grid_register_injective (fun i:↥E₀.labels=>(R i.val).packet.count)
      (fun i=>(atoms i).count) sites).comp enum.injective
  exact E₀.grid_cover_of_register R order par (x:=x) small step spacing w bumps sheets angles sheetBound
    U room pick (fun a=>(angle a).val) (fun a=>(angle a).isLt.trans_le (angleBound _)) inj
    (fun _=>rfl) body

theorem gaussian_site_register_injective {Room : Type*}
    (sheets : Room → ℕ) (sites : Room → Finset (Fin n → ℤ))
    (angles : ∀ i, Fin (Fintype.card (Fin (sheets i) × ↥(sites i))) → ℕ) :
    let layout := Σ j : (Σ i : Room, Fin (Fintype.card (Fin (sheets i) × ↥(sites i)))),
      Fin 1 × Fin (angles j.1 j.2)
    let dec := fun (i : Room) => (Fintype.equivFin (Fin (sheets i) × ↥(sites i))).symm
    Injective (fun a : layout =>
      (a.1.1, (dec a.1.1 a.1.2).1.val, a.2.2.val, -(dec a.1.1 a.1.2).2.val)) := by
  classical
  intro layout dec
  rintro ⟨⟨i,l⟩,u,j⟩ ⟨⟨i',l'⟩,u',j'⟩ e
  have iEq : i = i' := congrArg Prod.fst e
  subst i'
  have sh : (dec i l).1.val = (dec i l').1.val := congrArg (fun p => p.2.1) e
  have atEq : j.val = j'.val := congrArg (fun p => p.2.2.1) e
  have st : -(dec i l).2.val = -(dec i l').2.val := congrArg (fun p => p.2.2.2) e
  have lEq : l=l' := (dec i).injective (Prod.ext (Fin.ext sh) (Subtype.ext (neg_injective st)))
  subst l'
  have jEq : j = j' := Fin.ext atEq
  have uEq : u = u' := Subsingleton.elim _ _
  subst j'
  subst u'
  rfl

/-- The counted support cover when each sheet and spatial site uses its own original positive rule. -/
theorem ReachedGaussianPartition.charged_grid_sitewise_primary_cover [DecidableEq L] (order p:ℕ) (C:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s})
    (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w)
    (sheets angles:ℕ) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (waves:(Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin (atoms j.1 j.2).count)→ℝ) :
    let d:=Real.sqrt (site.amplitude^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    let rate:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L * sheets * angles) 2 2
    ∃ cover:MixedPrimaryCover site U, cover.countRate=rate.coefficient ∧
      cover.loss=rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∀a,cover.body a⊆(site.chart (cover.source a)).target := by
  classical
  intro d prim U rate
  let sites (i:↥E₀.labels):=physicalLatticeSites
    (closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step
  let Layout:=Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin U.weight.count ≃ Layout := (Fintype.equivFin Layout).symm
  let room (a:Fin U.weight.count):=(enum a).1.1
  let dec (i:↥E₀.labels):=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
  let pick (a:Fin U.weight.count):=dec (room a) (enum a).1.2
  let angle (a:Fin U.weight.count):=(enum a).2.2
  let idx (a:Fin U.weight.count):= -(pick a).2.val
  let center (a:Fin U.weight.count):=physicalLatticeSite (step:ℝ) (pick a).2.val
  have loc (a:Fin U.weight.count):center a∈(E₀.equation R (room a)).domain:=by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  let jac:=((step:ℝ)/d)^n
  have body (a:Fin U.weight.count):=
    E₀.charged_grid_position_body R order p C par band site.positive (room a) (pick a).1
      (admitted _ _) (center a) (loc a) jac (atoms (room a) (enum a).1.2) (angle a)
  have inj : Injective (fun a:Fin U.weight.count=>
      (room a,(pick a).1.val,(angle a).val,idx a)) :=
    (gaussian_site_register_injective (fun i:↥E₀.labels=>(R i.val).packet.count)
      sites (fun i l=>(atoms i l).count)).comp enum.injective
  exact E₀.grid_cover_of_register R order par (x:=x) small step spacing w bumps sheets angles sheetBound
    U room pick (fun a=>(angle a).val) (fun a=>(angle a).isLt.trans_le (angleBound _ _)) inj
    (fun _=>rfl) body

/-- The true spatial register pays both count hypotheses of the sampled velocity
window with the seed used by the preliminary parameter election. This works for
each band at the original value of beta. -/
theorem ReachedGaussianPartition.charged_sitewise_spatial_seed_cover [DecidableEq L] (order p:ℕ) (C:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s})
    (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w)
    (sheets angles:ℕ) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (costs:NativeGridSeedCosts) (m:ℕ) (mass intensity shape frequency:ℝ≥0)
    (waves:(Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin (atoms j.1 j.2).count)→ℝ) :
    let d:=Real.sqrt (site.amplitude^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    let raw := spatialMomentGaussianSeedCosts costs site.atlas ⟨site.window,site.closed,site.inside⟩
      stage m (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity shape frequency
    ∃ cover:MixedPrimaryCover site U, cover.countRate=raw.primaryCount.coefficient ∧
      cover.loss=raw.primaryCount.loss*⟨par.β,par.beta_pos.le⟩ ∧
      (cover.loss:ℝ)≤(raw.primaryCount.loss:ℝ)*(par.β+par.η) ∧
      ∀a,cover.body a⊆(site.chart (cover.source a)).target := by
  intro d prim U raw
  obtain ⟨cover,hc,hl,body⟩ := E₀.charged_grid_sitewise_primary_cover R order p C par band
    small step spacing w bumps sheets angles sheetBound admitted atoms angleBound waves
  change cover.countRate=raw.primaryCount.coefficient at hc
  change cover.loss=raw.primaryCount.loss*⟨par.β,par.beta_pos.le⟩ at hl
  refine ⟨cover,hc,hl,?_,body⟩
  rw [hl,NNReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right par.eta_pos.le) raw.primaryCount.loss.property

/-- Physical source, center and covector of the elected node at an opaque layout entry,
avoiding DAG expansion on `(Fintype.equivFin layout).symm k`. -/
def ReachedGaussianPartition.chargedGridPhaseAt (order : ℕ) (step : {t : ℝ // 0 < t}) (d : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) → OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (node : Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))), Fin 1 × Fin (atoms q.1 q.2).count) :
    L × Model × StrongDual ℝ Model :=
  let i := node.1.1
  let l := node.1.2
  let pick := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  let center := physicalLatticeSite (step : ℝ) pick.2.val
  let θ := (atoms i l).point node.2.2
  ⟨owner i.val, center, (((E₀.gaussian R order i).menu pick.1).mark θ (d, center)).frequency⟩

/-- Physical source, center and covector of the elected node at each lattice letter. -/
def ReachedGaussianPartition.chargedGridPhaseData (order : ℕ) (step:{t:ℝ//0<t}) (d:ℝ)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let layout := Σq:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms q.1 q.2).count
    Fin (Fintype.card layout)→L × Model × StrongDual ℝ Model :=
  fun k => E₀.chargedGridPhaseAt R order step d atoms ((Fintype.equivFin _).symm k)

def ReachedGaussianPartition.chargedGridRoom (order:ℕ) (step:{t:ℝ//0<t})
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let layout:=Σq:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms q.1 q.2).count
    Fin (Fintype.card layout)→↥E₀.labels := by
  intro layout k
  exact ((Fintype.equivFin layout).symm k).1.1

def ReachedGaussianPartition.ChargedBufferedLayout
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} {layoutSite:MixedPhysicalSite (ℕ⊕ℕ) L n M}
    (cover:MixedPrimaryCover layoutSite U) (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels) : Prop :=
  ChargedPhaseLayout cover src geometry ∧ ∀a,(src a).source=owner (room a).val ∧
    (src a).body=Metric.closedBall (R (room a).val).center (E₀.width (room a).val) ∧
    (src a).chart.symm '' cover.body a⊆tsupport (E₀.amplitude R (room a))

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
