import CriticalEmbedding.Coefficients.NativeJointMarkedMean
import CriticalEmbedding.Coefficients.NativeKernelGraphBounds

/-! Early template Haar & Gaussian prices before strength/scale and normalized
graph-reader spatial jet & oscillation prices, extracted along a clean
dependency boundary from `NativePurchasedShapeHistory`. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open Stress NativeStress CriticalEmbedding.Endpoint Continuation
open Installation Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.PolarGap Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing NewBatch01 NewBatch09
open MeasureTheory Metric NewBatch06 GlobalEmbedding.Upgrade Correction.Phase1 CriticalEmbedding.Endpoint.GaussianPrimary
open scoped MeasureTheory ComplexOrder MatrixOrder

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {F : M → (CriticalEmbedding.E (criticalDim n))} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ} {h : ℕ}
  {N : NormalMeanChart Fibre h F e σ} {y : (CriticalEmbedding.E n)} {hy : y ∈ N.domain}
  {Ω : Type*} [MeasurableSpace Ω]

section EarlyTemplateHaarPrice

open MeasureTheory Metric SignedPencils.P04
variable {A₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁]
  {ambient paid : ℕ} {embed : M→CriticalEmbedding.E ambient}
  {B₁ : Set A₁} {material : A₁→M}
  {names₁ : Fin h ≃ Fin paid ⊕ (Unit ⊕ Fin (ambient-n))}
  {room : ReferenceOutputRoom embed B₁ material names₁}
local notation "Out₁" => CriticalEmbedding.E h
local notation "Full₁" => (CriticalEmbedding.E (paid+1) × CriticalEmbedding.E ambient)
local notation "Stem₁" => (A₁ × (Out₁ →L[ℝ] Out₁))
local notation "Raw₁" => (Stem₁ × ((Fibre →L[ℝ] Out₁) × (Model →L[ℝ] Fibre →L[ℝ] Out₁)))
local notation "Frames₁" => (Out₁ →L[ℝ] CriticalEmbedding.E (criticalDim n))
private local instance instNormedAddCommGroupOut1Map :
    NormedAddCommGroup (Fibre →L[ℝ] CriticalEmbedding.E h) := ContinuousLinearMap.toNormedAddCommGroup
private local instance instNormedSpaceOut1Map :
    NormedSpace ℝ (Fibre →L[ℝ] CriticalEmbedding.E h) := ContinuousLinearMap.toNormedSpace
private local instance instNormedAddCommGroupDer1 :
    NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h) := ContinuousLinearMap.toNormedAddCommGroup
private local instance instNormedSpaceDer1 :
    NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h) := ContinuousLinearMap.toNormedSpace
private local instance instNormedAddCommGroupModelDual :
    NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance instNormedSpaceModelDual :
    NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance instNormedAddCommGroupModelForm :
    NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance instNormedSpaceModelForm :
    NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- A price is purchased before the eventual output basis and normal
frame, for all the indexed cells of the same sampling template.
The integrating measure stays at the original nominated center of each
cell while its stem, entire row and entire jet move in the paid tube. -/
theorem ReferenceOutputRoom.SamplingTemplate.joint_haar_prices
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (a : ℝ) (ha : 0<a) (hs : a≤r₀) (framePrice : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun k:T.centers =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∀ J:ℕ,∃ price>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤framePrice →
        ‖column k (w,b)‖≤price ∧ ∀ l≤J,‖iteratedFDeriv ℝ l (column k) (w,b)‖≤price := by
  classical
  intro anchors nominal column
  have ck : ContinuousOn (room.shape packet) room.core := room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u : Stem₁) (hu : u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  have onto : ∀ w∈nominal '' anchors,Surjective w.2.1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (T.source ⟨z,hz⟩).onto
  let family (k : T.centers) := (fun z:anchors => nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ d>0,d≤r₀ ∧ ∀ J:ℕ,∃ price>0,∀ v∈family k,∀ w:Raw₁,dist w v≤d →
        ∀ b:Frames₁,‖b‖≤framePrice →
          ‖column k (w,b)‖≤price ∧ ∀ l≤J,‖iteratedFDeriv ℝ l (column k) (w,b)‖≤price := by
    let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    letI : (law x (T.cell k).d).IsAddHaarMeasure := haar _ _
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have incl : family k⊆nominal '' anchors := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    refine jointPhysicalHaarColumn_tube tensor metric basis (T.source k.val) (T.cell k)
      positive a ha (hs.trans scale) (body x _) (compact x _) (law x _) og rg r₀ framePrice
      T.positive (nominal '' anchors) (family k) kb incl onto ?_
    rintro _ ⟨z,hz,rfl⟩ w hw
    have dp : dist w.1 z.val≤r₀ := (le_max_left _ _).trans hw
    have dc : ‖w.2.1-outputOrbitShape (room.shape packet) z.val‖≤r₀ := by
      simpa only [dist_eq_norm] using
        (show dist w.2.1 (outputOrbitShape (room.shape packet) z.val)≤r₀ from
          (le_max_left _ _).trans ((le_max_right _ _).trans hw))
    have dj : ‖w.2.2-outputOrbitJet (room.jet angular) z.val‖≤r₀ := by
      simpa only [dist_eq_norm] using
        (show dist w.2.2 (outputOrbitJet (room.jet angular) z.val)≤r₀ from
          (le_max_right _ _).trans ((le_max_right _ _).trans hw))
    exact (test z hz w.1 dp w.2.1 dc w.2.2 dj
      (outputOrbitStress (room.shape packet) (room.stress packet stress T.null) z : Fibre)
      (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  choose d pos ds cost using each
  obtain ⟨d₁,positiveD,smallD⟩ := positive_floor_on_finset d pos Finset.univ
  refine ⟨min r₀ d₁,lt_min T.positive positiveD,min_le_left _ _,?_⟩
  intro J
  choose p hp bounds using fun k:T.centers => cost k J
  let M₀ := 1+∑ k,p k
  have total : 0≤∑ k,p k := Finset.sum_nonneg fun k _ => (hp k).le
  have le (k:T.centers) : p k≤M₀ := by
    have h₁ := Finset.single_le_sum (fun i _ => (hp i).le) (Finset.mem_univ k)
    dsimp only [M₀]
    linarith
  refine ⟨M₀,by dsimp only [M₀]; linarith,?_⟩
  intro k z hz w hw b hb
  have v : nominal z.val∈family k := ⟨z,hz,rfl⟩
  have bound := bounds k _ v w (hw.trans ((min_le_right _ _).trans (smallD k (Finset.mem_univ k)))) b hb
  exact ⟨bound.1.trans (le k),fun l hl => (bound.2 l hl).trans (le k)⟩


/-- First price the complete original Haar columns on a joint closed
tube, then select a finite list of fixed material anchors inside that
same tolerance. The zeroth-order price is selected before the later
derivative order. The original amplitude and original measures remain
fixed throughout. -/
theorem ReferenceOutputRoom.SamplingTemplate.anchored_haar_prices
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (a : ℝ) (ha : 0<a) (hs : a≤r₀) (framePrice : ℝ) :
    ∃ δ₀ : ℝ,∃ hδ₀ : 0<δ₀,∃ below : δ₀≤r₀,
      ∃ R : (T.smaller δ₀ hδ₀ below).AnchoredFamily,
        let column := fun l:Fin R.count =>
          jointPhysicalHaarColumn tensor metric basis (T.source (R.index l).val) (T.cell (R.index l)) a
            (body (R.nomination l) (T.cell (R.index l)).d)
            (law (R.nomination l) (T.cell (R.index l)).d)
        ∃ M₀>0,
          (∀ l:Fin R.count,∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
            ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ₀ →
            ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀ →
            ∀ b:Frames₁,‖b‖≤framePrice →
              ‖column l (R.raw l C D₁,b)‖≤M₀) ∧
          ∀ J:ℕ,∃ price>0,
            ∀ l:Fin R.count,∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
            ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ₀ →
            ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀ →
            ∀ b:Frames₁,‖b‖≤framePrice →
              ∀ k≤J,‖iteratedFDeriv ℝ k (column l) (R.raw l C D₁,b)‖≤price := by
  classical
  obtain ⟨δ₀,hδ₀,below,priced⟩ :=
    T.joint_haar_prices positive cp ca haar compact a ha hs framePrice
  let smallT := T.smaller δ₀ hδ₀ below
  obtain ⟨R⟩ := smallT.anchored_family
  let column := fun l:Fin R.count =>
    jointPhysicalHaarColumn tensor metric basis (T.source (R.index l).val) (T.cell (R.index l)) a
      (body (R.nomination l) (T.cell (R.index l)).d)
      (law (R.nomination l) (T.cell (R.index l)).d)
  have «near» (l:Fin R.count) (z:room.core ×ˢ orthogonalOutputActions Out₁)
      (hz:z∈R.window l) (C:Fibre→L[ℝ]Out₁)
      (hC:‖C-outputOrbitShape (room.shape packet) z‖≤δ₀)
      (D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁)
      (hD:‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀) :
      dist (R.raw l C D₁)
        (z.val,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))≤δ₀ := by
    change max (dist (R.stem l) z.val)
      (max (dist C (outputOrbitShape (room.shape packet) z))
        (dist D₁ (outputOrbitJet (room.jet angular) z)))≤δ₀
    refine max_le ((R.stem_near l z hz).le.trans (by linarith)) (max_le ?_ ?_)
    · simpa only [dist_eq_norm] using hC
    · simpa only [dist_eq_norm] using hD
  obtain ⟨M₀,hM₀,zeroPrice⟩ := priced 0
  refine ⟨δ₀,hδ₀,below,R,M₀,hM₀,?_,?_⟩
  · intro l z hz C hC D₁ hD b hb
    exact (zeroPrice (R.index l) z (R.inside l hz)
      (R.raw l C D₁) («near» l z hz C hC D₁ hD) b hb).1
  · intro J
    obtain ⟨price,hprice,fullPrice⟩ := priced J
    refine ⟨price,hprice,?_⟩
    intro l z hz C hC D₁ hD b hb k hk
    exact (fullPrice (R.index l) z (R.inside l hz)
      (R.raw l C D₁) («near» l z hz C hC D₁ hD) b hb).2 k hk

/-- The priced anchored column is literally the physical primary
column of any actual normal chart having this stress, metric, row,
whole derivative and ambient frame. This keeps both real Gaussian
polarizations and the original, unnormalized Haar mass. -/
theorem ReferenceOutputRoom.SamplingTemplate.AnchoredFamily.physical_column_eq
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    {T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀}
    (R:T.AnchoredFamily) (l:Fin R.count) (a:ℝ)
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (hs:N₀.stress=tensor) (hm:N₀.metric y₀=metric) :
    let c:=T.cell (R.index l)
    let src:=T.source (R.index l).val
    let L₀:=body (R.nomination l) c.d
    let ν:=compactMaterialHaar L₀ (law (R.nomination l) c.d)
    let raw₀:=R.raw l (N₀.row y₀) (fderiv ℝ N₀.row y₀)
    let point:=fun t:L₀=>(raw₀,c.sectionPoint raw₀+a • t.val)
    let mark:=fun t:L₀=>
      let ξ:=src.chart (1,c.angle (point t))
      let H:=markHessianForm (c.hessian (point t)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      N₀.complexColumnMark y₀ ξ (c.right (point t) 0) (c.right (point t) 1)
        (1*nativeGaussianMass H*1)
    jointPhysicalHaarColumn tensor metric basis src c a L₀ (law (R.nomination l) c.d)
      (raw₀,N₀.frame y₀)=N₀.primaryColumn y₀ ν mark := by
  exact jointPhysicalHaarColumn_at_chart tensor metric basis (T.source (R.index l).val)
    (T.cell (R.index l)) a (body (R.nomination l) (T.cell (R.index l)).d)
    (law (R.nomination l) (T.cell (R.index l)).d) N₀ y₀ (R.stem l) hs hm



/-- For each fixed funded strength the original finite template has a
strict signed integrated floor even as the angular scale approaches
zero. All tested stresses, both signs, the late stem, full jet and
normal frame may be supplied after the common tube and floor. -/
theorem ReferenceOutputRoom.SamplingTemplate.joint_signed_haar_floor_before_strength
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (mass : ∀ x d,0<law x d (body x d)) (frameBound : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∀ strength:ℝ,0<strength → ∃ γ>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
        (∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a,0<a→a≤r₀ →
        ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
          γ≤sg*column k a (w,b) q := by
  classical
  intro anchors nominal column
  have ck : ContinuousOn (room.shape packet) room.core := room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u : Stem₁) (hu : u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  have onto : ∀ w∈nominal '' anchors,Surjective w.2.1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (T.source ⟨z,hz⟩).onto
  let family (k : T.centers) := (fun z:anchors => nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ d>0,d≤r₀ ∧ ∀ strength:ℝ,0<strength → ∃ l>0,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,dist w (nominal z.val)≤d → ∀ b:Frames₁,‖b‖≤frameBound →
          (∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a,0<a→a≤r₀ →
          ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
            l≤sg*column k a (w,b) q := by
    let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    letI : (law x (T.cell k).d).IsAddHaarMeasure := haar _ _
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have incl : family k⊆nominal '' anchors := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    have wf : ∀ v∈family k,∀ w:Raw₁,dist w v≤r₀ →
        (T.cell k).works tensor metric basis (T.source k.val) (law x _) (body x _) w := by
      rintro _ ⟨z,hz,rfl⟩ w hw
      have ds : dist w.1 z.val≤r₀ := (le_max_left _ _).trans hw
      have dc : ‖w.2.1-outputOrbitShape (room.shape packet) z.val‖≤r₀ := by
        simpa only [dist_eq_norm] using
          (show dist w.2.1 (outputOrbitShape (room.shape packet) z.val)≤r₀ from
            (le_max_left _ _).trans ((le_max_right _ _).trans hw))
      have dj : ‖w.2.2-outputOrbitJet (room.jet angular) z.val‖≤r₀ := by
        simpa only [dist_eq_norm] using
          (show dist w.2.2 (outputOrbitJet (room.jet angular) z.val)≤r₀ from
            (le_max_right _ _).trans ((le_max_right _ _).trans hw))
      exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (stress z.val.1)
        (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
        (by simpa only [sub_self,abs_zero] using T.positive.le)).1
    obtain ⟨d,hd,below,floorAt⟩ := jointPhysicalHaarColumn_signed_tube_before_strength tensor metric basis
      (T.source k.val) (T.cell k) positive (body x _) (compact x _) (law x _) (mass x _)
      og rg r₀ frameBound T.positive scale (nominal '' anchors)
      (family k) kb incl onto wf
    refine ⟨d,hd,below,?_⟩
    intro strength strengthPos
    obtain ⟨l,hl,pay⟩:=floorAt strength strengthPos
    refine ⟨l,hl,?_⟩
    intro z hz w hw b hb floorB a ha sl q hq sg hsg
    have dp : dist w.1 z.val≤r₀ := (le_max_left _ _).trans (hw.trans below)
    have dc : ‖w.2.1-outputOrbitShape (room.shape packet) z.val‖≤r₀ := by
      simpa only [dist_eq_norm] using
        (show dist w.2.1 (outputOrbitShape (room.shape packet) z.val)≤r₀ from
          (le_max_left _ _).trans ((le_max_right _ _).trans (hw.trans below)))
    have dj : ‖w.2.2-outputOrbitJet (room.jet angular) z.val‖≤r₀ := by
      simpa only [dist_eq_norm] using
        (show dist w.2.2 (outputOrbitJet (room.jet angular) z.val)≤r₀ from
          (le_max_right _ _).trans ((le_max_right _ _).trans (hw.trans below)))
    have node := (T.haar_box k z hz w.1 dp w.2.1 dc w.2.2 dj q hq sg hsg).2 a ha sl
    exact pay _ ⟨z,hz,rfl⟩ w hw b hb floorB a ha sl q sg (fun θ hθ => (node.1 θ hθ).1.le)
  choose d hd below floorAt using each
  obtain ⟨δ₀,hδ,small⟩ := positive_floor_on_finset d hd Finset.univ
  refine ⟨min r₀ δ₀,lt_min T.positive hδ,min_le_left _ _,?_⟩
  intro strength strengthPos
  choose floor hf good using fun k=>floorAt k strength strengthPos
  obtain ⟨γ,hγ,fee⟩ := positive_floor_on_finset floor hf Finset.univ
  refine ⟨γ,hγ,?_⟩
  intro k z hz w hw b hb floorB a ha sl q hq sg hsg
  exact (fee k (Finset.mem_univ k)).trans (good k z hz w
    (hw.trans ((min_le_right _ _).trans (small k (Finset.mem_univ k)))) b hb floorB a ha sl q hq sg hsg)

theorem ReferenceOutputRoom.SamplingTemplate.joint_signed_haar_floor
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (mass : ∀ x d,0<law x d (body x d)) (strength frameBound : ℝ) (strengthPos : 0<strength) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ γ>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
        (∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a,0<a→a≤r₀ →
        ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
          γ≤sg*column k a (w,b) q := by
  intro anchors nominal column
  obtain ⟨δ₀,hδ,small,purchase⟩:=
    T.joint_signed_haar_floor_before_strength positive cp ca haar compact mass frameBound
  exact ⟨δ₀,hδ,small,purchase strength strengthPos⟩


/-- All angular scales of the same finite template use one zeroth-order
bound on the entire integrated strong dual, even at angular scale zero. -/
theorem ReferenceOutputRoom.SamplingTemplate.uniform_angular_haar_norms
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (frameBound : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ M₀>0,
      (∀ k:T.centers,∀ z:anchors,z∈T.window k → ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ →
        ∀ b:Frames₁,‖b‖≤frameBound → ∀ a∈Icc 0 r₀,‖column k a (w,b)‖≤M₀) ∧
      ∀ J:ℕ,∃ price>0,∀ a∈Icc 0 r₀,∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound → ∀ l≤J,
          ‖iteratedFDeriv ℝ l (column k a) (w,b)‖≤price := by
  classical
  intro anchors nominal column
  have ck : ContinuousOn (room.shape packet) room.core := room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u : Stem₁) (hu : u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  have onto : ∀ w∈nominal '' anchors,Surjective w.2.1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (T.source ⟨z,hz⟩).onto
  let family (k : T.centers) := (fun z:anchors => nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ d>0,d≤r₀ ∧ ∃ c>0,
        (∀ v∈family k,∀ w:Raw₁,dist w v≤d → ∀ b:Frames₁,‖b‖≤frameBound →
          ∀ a∈Icc 0 r₀,‖column k a (w,b)‖≤c) ∧
        ∀ J:ℕ,∃ price>0,∀ a∈Icc 0 r₀,∀ v∈family k,∀ w:Raw₁,dist w v≤d →
          ∀ b:Frames₁,‖b‖≤frameBound → ∀ l≤J,‖iteratedFDeriv ℝ l (column k a) (w,b)‖≤price := by
    let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    letI : (law x (T.cell k).d).IsAddHaarMeasure := haar _ _
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have incl : family k⊆nominal '' anchors := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    have wf : ∀ v∈family k,∀ w:Raw₁,dist w v≤r₀ →
        (T.cell k).works tensor metric basis (T.source k.val) (law x _) (body x _) w := by
      rintro _ ⟨z,hz,rfl⟩ w hw
      have ds : dist w.1 z.val≤r₀ := (le_max_left _ _).trans hw
      have dc : ‖w.2.1-outputOrbitShape (room.shape packet) z.val‖≤r₀ := by
        simpa only [dist_eq_norm] using
          (show dist w.2.1 (outputOrbitShape (room.shape packet) z.val)≤r₀ from
            (le_max_left _ _).trans ((le_max_right _ _).trans hw))
      have dj : ‖w.2.2-outputOrbitJet (room.jet angular) z.val‖≤r₀ := by
        simpa only [dist_eq_norm] using
          (show dist w.2.2 (outputOrbitJet (room.jet angular) z.val)≤r₀ from
            (le_max_right _ _).trans ((le_max_right _ _).trans hw))
      exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (stress z.val.1)
        (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
        (by simpa only [sub_self,abs_zero] using T.positive.le)).1
    exact jointPhysicalHaarColumn_uniform_scale_tube tensor metric basis (T.source k.val) (T.cell k)
      positive (body x _) (compact x _) (law x _) og rg r₀ frameBound T.positive scale
      (nominal '' anchors) (family k) kb incl onto wf
  choose d hd below c hc good jets using each
  obtain ⟨δ₀,hδ,small⟩ := positive_floor_on_finset d hd Finset.univ
  let M₀ := 1+∑ k,c k
  have nonneg : 0≤∑ k,c k := Finset.sum_nonneg fun k _ => (hc k).le
  refine ⟨min r₀ δ₀,lt_min T.positive hδ,min_le_left _ _,M₀,by dsimp only [M₀]; linarith,?_,?_⟩
  · intro k z hz w hw b hb a ha
    have h₁ := good k (nominal z.val) ⟨z,hz,rfl⟩ w
      (hw.trans ((min_le_right _ _).trans (small k (Finset.mem_univ k)))) b hb a ha
    have h₂ : c k≤∑ i,c i := Finset.single_le_sum (fun i _ => (hc i).le) (Finset.mem_univ k)
    dsimp only [M₀]
    linarith
  · intro J
    choose price positivePrice jet using fun k:T.centers=>jets k J
    have prices : 0≤∑ k,price k := Finset.sum_nonneg fun k _=>(positivePrice k).le
    refine ⟨1+∑ k,price k,by linarith,?_⟩
    intro a ha k z hz w hw b hb l hl
    have b₁ := jet k a ha (nominal z.val) ⟨z,hz,rfl⟩ w
      (hw.trans ((min_le_right _ _).trans (small k (Finset.mem_univ k)))) b hb l hl
    have b₂ : price k≤∑ i,price i := Finset.single_le_sum (fun i _=>(positivePrice i).le) (Finset.mem_univ k)
    linarith

theorem ReferenceOutputRoom.SamplingTemplate.joint_haar_norms_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (frameBound : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ M₀>0,
      (∀ k:T.centers,∀ z:anchors,z∈T.window k → ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ →
        ∀ b:Frames₁,‖b‖≤frameBound → ∀ a∈Icc 0 r₀,‖column k a (w,b)‖≤M₀) ∧
      ∀ a∈Ioc 0 r₀,∀ J:ℕ,∃ price>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound → ∀ l≤J,
          ‖iteratedFDeriv ℝ l (column k a) (w,b)‖≤price := by
  intro anchors nominal column
  obtain ⟨δ₀,positiveδ,small,M₀,positiveM,value,all⟩:=
    T.uniform_angular_haar_norms positive cp ca haar compact frameBound
  refine ⟨δ₀,positiveδ,small,M₀,positiveM,value,?_⟩
  intro a ha J
  obtain ⟨cost,positiveCost,jets⟩:=all J
  exact ⟨cost,positiveCost,jets a ⟨ha.1.le,ha.2⟩⟩

/-- Choose a single perturbation radius, complete-column bound and signed
floor before the angular scale, the late frame and the tested stress. -/
theorem ReferenceOutputRoom.SamplingTemplate.joint_haar_prices_before_strength
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (mass : ∀ x d,0<law x d (body x d)) (frameBound : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ M₀>0,(∀ strength:ℝ,0<strength → ∃ γ>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
      (∀ a∈Icc 0 r₀, ‖column k a (w,b)‖≤M₀) ∧
      ((∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a,0<a→a≤r₀ →
        ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
          γ≤sg*column k a (w,b) q)) ∧
      ∀ a∈Ioc 0 r₀,∀ J:ℕ,∃ price>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound → ∀ l≤J,
          ‖iteratedFDeriv ℝ l (column k a) (w,b)‖≤price := by
  intro anchors nominal column
  obtain ⟨du,hdu,bu,M₀,hM,upper,jets⟩ := T.joint_haar_norms_before_scale positive cp ca haar compact frameBound
  obtain ⟨dl,hdl,bl,lowerAt⟩ :=
    T.joint_signed_haar_floor_before_strength positive cp ca haar compact mass frameBound
  refine ⟨min du dl,lt_min hdu hdl,(min_le_left _ _).trans bu,M₀,hM,?_,?_⟩
  · intro strength strengthPos
    obtain ⟨γ,hγ,lower⟩:=lowerAt strength strengthPos
    refine ⟨γ,hγ,?_⟩
    intro k z hz w hw b hb
    exact ⟨upper k z hz w (hw.trans (min_le_left _ _)) b hb,
      lower k z hz w (hw.trans (min_le_right _ _)) b hb⟩
  · intro a ha J
    obtain ⟨price,hp,jet⟩ := jets a ha J
    exact ⟨price,hp,fun k z hz w hw b hb l hl=>
      jet k z hz w (hw.trans (min_le_left _ _)) b hb l hl⟩

theorem ReferenceOutputRoom.SamplingTemplate.joint_haar_prices_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (mass : ∀ x d,0<law x d (body x d)) (strength frameBound : ℝ) (strengthPos : 0<strength) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z : Stem₁ =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let column := fun (k:T.centers) (a:ℝ) =>
      let x : B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
      jointPhysicalHaarColumn tensor metric basis (T.source k.val) (T.cell k) a
        (body x (T.cell k).d) (law x (T.cell k).d)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ M₀>0,∃ γ>0,(∀ k:T.centers,∀ z:anchors,z∈T.window k →
      ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
      (∀ a∈Icc 0 r₀, ‖column k a (w,b)‖≤M₀) ∧
      ((∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a,0<a→a≤r₀ →
        ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
          γ≤sg*column k a (w,b) q)) ∧
      ∀ a∈Ioc 0 r₀,∀ J:ℕ,∃ price>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound → ∀ l≤J,
          ‖iteratedFDeriv ℝ l (column k a) (w,b)‖≤price := by
  intro anchors nominal column
  obtain ⟨δ₀,hδ,small,M₀,hM,lowerAt,jets⟩:=
    T.joint_haar_prices_before_strength positive cp ca haar compact mass frameBound
  obtain ⟨γ,hγ,both⟩:=lowerAt strength strengthPos
  exact ⟨δ₀,hδ,small,M₀,hM,γ,hγ,both,jets⟩


/-- The original finite anchor list, complete-column bound and signed
coordinate-free floor are all bought before the angular scale. For a
fixed positive scale the same anchored closed tube carries every
finite derivative order, without shrinking its radius. -/
theorem ReferenceOutputRoom.SamplingTemplate.anchored_haar_prices_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (haar : ∀ x d,(law x d).IsAddHaarMeasure) (compact : ∀ x d,IsCompact (body x d))
    (mass : ∀ x d,0<law x d (body x d)) (strength frameBound : ℝ) (strengthPos : 0<strength) :
    ∃ δ₀ : ℝ,∃ hδ₀ : 0<δ₀,∃ below : δ₀≤r₀,
      ∃ R : (T.smaller δ₀ hδ₀ below).AnchoredFamily,
        let column := fun (l:Fin R.count) (a:ℝ) =>
          jointPhysicalHaarColumn tensor metric basis (T.source (R.index l).val) (T.cell (R.index l)) a
            (body (R.nomination l) (T.cell (R.index l)).d)
            (law (R.nomination l) (T.cell (R.index l)).d)
        ∃ M₀>0,∃ γ>0,
          (∀ l:Fin R.count,∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
            ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ₀ →
            ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀ →
            ∀ b:Frames₁,‖b‖≤frameBound →
              (∀ a∈Icc 0 r₀,‖column l a (R.raw l C D₁,b)‖≤M₀) ∧
              ((∀ v:Out₁,strength⁻¹*‖v‖≤‖b v‖) → ∀ a∈Ioc 0 r₀,
                ∀ q:Fibre,‖q-stress z.val.1‖≤r₀ → ∀ sg:ℝ,|sg-sign z.val.1|≤r₀ →
                  γ≤sg*column l a (R.raw l C D₁,b) q)) ∧
          ∀ a∈Ioc 0 r₀,∀ J:ℕ,∃ price>0,∀ l:Fin R.count,
            ∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
            ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ₀ →
            ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀ →
            ∀ b:Frames₁,‖b‖≤frameBound → ∀ k≤J,
              ‖iteratedFDeriv ℝ k (column l a) (R.raw l C D₁,b)‖≤price := by
  classical
  obtain ⟨δ₀,hδ₀,below,M₀,hM,γ,hγ,priced,jets⟩ :=
    T.joint_haar_prices_before_scale positive cp ca haar compact mass strength frameBound strengthPos
  let smallT := T.smaller δ₀ hδ₀ below
  obtain ⟨R⟩ := smallT.anchored_family
  have «near» (l:Fin R.count) (z:room.core ×ˢ orthogonalOutputActions Out₁)
      (hz:z∈R.window l) (C:Fibre→L[ℝ]Out₁)
      (hC:‖C-outputOrbitShape (room.shape packet) z‖≤δ₀)
      (D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁)
      (hD:‖D₁-outputOrbitJet (room.jet angular) z‖≤δ₀) :
      dist (R.raw l C D₁)
        (z.val,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))≤δ₀ := by
    change max (dist (R.stem l) z.val)
      (max (dist C (outputOrbitShape (room.shape packet) z))
        (dist D₁ (outputOrbitJet (room.jet angular) z)))≤δ₀
    refine max_le ((R.stem_near l z hz).le.trans (by linarith)) (max_le ?_ ?_)
    · simpa only [dist_eq_norm] using hC
    · simpa only [dist_eq_norm] using hD
  refine ⟨δ₀,hδ₀,below,R,M₀,hM,γ,hγ,?_,?_⟩
  · intro l z hz C hC D₁ hD b hb
    have both := priced (R.index l) z (R.inside l hz) (R.raw l C D₁) («near» l z hz C hC D₁ hD) b hb
    exact ⟨both.1,fun inject a ha=>both.2 inject a ha.1 ha.2⟩
  · intro a ha J
    obtain ⟨price,hp,jet⟩ := jets a ha J
    exact ⟨price,hp,fun l z hz C hC D₁ hD b hb k hk=>
      jet (R.index l) z (R.inside l hz) (R.raw l C D₁) («near» l z hz C hC D₁ hD) b hb k hk⟩



/-- The finite-difference estimate on an anchored column uses a convex
slice with its original fixed stem. The open ambient box is paid by
the original sampling template, and every derivative is evaluated on
that same slice and the original Haar law. -/
theorem ReferenceOutputRoom.SamplingTemplate.anchored_column_oscillation
    {tensor:Fibre≃ₗ[ℝ]SymmetricSquare Model} {metric:Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis:Basis (Fin n) ℝ Model}
    {packet:A₁→Fibre→L[ℝ]Full₁} {angular:A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress:A₁→Fibre} {sign:A₁→ℝ} {r₀:ℝ}
    {law:B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body:B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T:ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (haar:∀ x d,(law x d).IsAddHaarMeasure) (compact:∀ x d,IsCompact (body x d))
    {δ₀:ℝ} (hδ:0<δ₀) (small:δ₀≤r₀) (R:(T.smaller δ₀ hδ small).AnchoredFamily)
    (l:Fin R.count) (nominal:room.core ×ˢ orthogonalOutputActions Out₁)
    (inWindow:nominal∈R.window l) (a:ℝ) (ha:0<a) (ar:a≤r₀)
    (N₀:NormalMeanChart Fibre h F e σ) (y₀ z:Model)
    {upper η price:ℝ} (hη:0≤η) (hp:0≤price)
    (rowBase:‖N₀.row y₀-outputOrbitShape (room.shape packet) nominal‖≤δ₀/2)
    (rowPoint:‖N₀.row z-outputOrbitShape (room.shape packet) nominal‖≤δ₀/2)
    (jetBase:‖fderiv ℝ N₀.row y₀-outputOrbitJet (room.jet angular) nominal‖≤δ₀/2)
    (jetPoint:‖fderiv ℝ N₀.row z-outputOrbitJet (room.jet angular) nominal‖≤δ₀/2)
    (frameBase:‖N₀.frame y₀‖≤upper) (framePoint:‖N₀.frame z‖≤upper)
    (rowChange:‖N₀.row z-N₀.row y₀‖≤η)
    (jetChange:‖fderiv ℝ N₀.row z-fderiv ℝ N₀.row y₀‖≤η)
    (frameChange:‖N₀.frame z-N₀.frame y₀‖≤η)
    (onto:∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) nominal‖<δ₀→Surjective C) :
    let column:=jointPhysicalHaarColumn tensor metric basis
      (T.source (R.index l).val) (T.cell (R.index l)) a
      (body (R.nomination l) (T.cell (R.index l)).d)
      (law (R.nomination l) (T.cell (R.index l)).d)
    (∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) nominal‖≤δ₀ →
      ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) nominal‖≤δ₀ →
      ∀ b:Frames₁,‖b‖≤upper → ‖iteratedFDeriv ℝ 1 column (R.raw l C D₁,b)‖≤price) →
    ‖column (frozen_mean_host N₀ (R.stem l) z)-
      column (frozen_mean_host N₀ (R.stem l) y₀)‖≤price*η := by
  classical
  intro column priced
  let Cnom:=outputOrbitShape (room.shape packet) nominal
  let Dnom:=outputOrbitJet (room.jet angular) nominal
  let rawNom:Raw₁:=(nominal.val,(Cnom,Dnom))
  let O:Set (Raw₁×Frames₁):=Metric.ball rawNom δ₀ ×ˢ Set.univ
  let K₀:Set (Raw₁×Frames₁):=
    ({R.stem l} ×ˢ (Metric.closedBall Cnom (δ₀/2) ×ˢ Metric.closedBall Dnom (δ₀/2))) ×ˢ
      Metric.closedBall 0 upper
  have openO:IsOpen O:=Metric.isOpen_ball.prod isOpen_univ
  have convexK:Convex ℝ K₀:=
    ((convex_singleton (R.stem l)).prod
      ((convex_closedBall Cnom (δ₀/2)).prod (convex_closedBall Dnom (δ₀/2)))).prod
        (convex_closedBall (0:Frames₁) upper)
  have halfSmall:δ₀/2<δ₀:=by linarith
  have thirdSmall:δ₀/3<δ₀:=by linarith
  have included:K₀⊆O:=by
    intro u hu
    refine ⟨?_,mem_univ _⟩
    rw [Metric.mem_ball]
    change max (dist u.1.1 nominal.val)
      (max (dist u.1.2.1 Cnom) (dist u.1.2.2 Dnom))<δ₀
    have stem:u.1.1=R.stem l:=mem_singleton_iff.mp hu.1.1
    rw [stem]
    exact max_lt ((R.stem_near l nominal inWindow).trans thirdSmall)
      (max_lt ((Metric.mem_closedBall.mp hu.1.2.1).trans_lt halfSmall)
        ((Metric.mem_closedBall.mp hu.1.2.2).trans_lt halfSmall))
  obtain ⟨_,_,scale,_,og,rg,test⟩:=T.paid (R.index l)
  letI:(law (R.nomination l) (T.cell (R.index l)).d).IsAddHaarMeasure:=haar _ _
  have sur:∀ u∈O,Surjective u.1.2.1:=by
    intro u hu
    apply onto
    have «near»:dist u.1 rawNom<δ₀:=Metric.mem_ball.mp hu.1
    have rowDist:dist u.1.2.1 Cnom<δ₀:=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt «near»
    simpa only [dist_eq_norm] using rowDist
  have works:∀ u∈O,(T.cell (R.index l)).works tensor metric basis
      (T.source (R.index l).val)
      (law (R.nomination l) (T.cell (R.index l)).d)
      (body (R.nomination l) (T.cell (R.index l)).d) u.1:=by
    intro u hu
    have «near»:dist u.1 rawNom≤r₀:=(Metric.mem_ball.mp hu.1).le.trans small
    have stem:dist u.1.1 nominal.val≤r₀:=(le_max_left _ _).trans «near»
    have row:‖u.1.2.1-Cnom‖≤r₀:=by
      simpa only [dist_eq_norm] using
        (show dist u.1.2.1 Cnom≤r₀ from ((le_max_left _ _).trans (le_max_right _ _)).trans «near»)
    have jet:‖u.1.2.2-Dnom‖≤r₀:=by
      simpa only [dist_eq_norm] using
        (show dist u.1.2.2 Dnom≤r₀ from ((le_max_right _ _).trans (le_max_right _ _)).trans «near»)
    exact (test nominal (R.inside l inWindow) u.1.1 stem u.1.2.1 row u.1.2.2 jet
      (outputOrbitStress (room.shape packet) (room.stress packet stress T.null) nominal:Fibre)
      (by simpa only [sub_self,norm_zero] using T.positive.le) (sign nominal.val.1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  have regular:ContDiffOn ℝ ∞ column O:=
    jointPhysicalHaarColumn_smooth tensor metric basis (T.source (R.index l).val)
      (T.cell (R.index l)) positive a ha (ar.trans scale)
      (body (R.nomination l) (T.cell (R.index l)).d) (compact _ _)
      (law (R.nomination l) (T.cell (R.index l)).d) O openO og rg sur works
  have first (u:Raw₁×Frames₁) (hu:u∈K₀):‖fderiv ℝ column u‖≤price:=by
    have row:‖u.1.2.1-Cnom‖≤δ₀:=
      (show ‖u.1.2.1-Cnom‖≤δ₀/2 by
        simpa only [Metric.mem_closedBall,dist_eq_norm] using hu.1.2.1).trans halfSmall.le
    have jet:‖u.1.2.2-Dnom‖≤δ₀:=
      (show ‖u.1.2.2-Dnom‖≤δ₀/2 by
        simpa only [Metric.mem_closedBall,dist_eq_norm] using hu.1.2.2).trans halfSmall.le
    have frame:‖u.2‖≤upper:=by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hu.2
    have atRaw:=priced u.1.2.1 row u.1.2.2 jet u.2 frame
    have same:R.raw l u.1.2.1 u.1.2.2=u.1:=by
      apply Prod.ext
      · exact (mem_singleton_iff.mp hu.1.1).symm
      · rfl
    rw [same] at atRaw
    simpa only [norm_iteratedFDeriv_one] using atRaw
  have base:frozen_mean_host N₀ (R.stem l) y₀∈K₀:=by
    refine ⟨⟨by dsimp only [frozen_mean_host,frozen_mean_jet]; simp,?_,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_eq_norm,frozen_mean_host,frozen_mean_jet,Cnom] using rowBase
    · simpa only [Metric.mem_closedBall,dist_eq_norm,frozen_mean_host,frozen_mean_jet,Dnom] using jetBase
    · simpa only [Metric.mem_closedBall,dist_zero_right,frozen_mean_host] using frameBase
  have point:frozen_mean_host N₀ (R.stem l) z∈K₀:=by
    refine ⟨⟨by dsimp only [frozen_mean_host,frozen_mean_jet]; simp,?_,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_eq_norm,frozen_mean_host,frozen_mean_jet,Cnom] using rowPoint
    · simpa only [Metric.mem_closedBall,dist_eq_norm,frozen_mean_host,frozen_mean_jet,Dnom] using jetPoint
    · simpa only [Metric.mem_closedBall,dist_zero_right,frozen_mean_host] using framePoint
  have actual:=convexK.norm_image_sub_le_of_norm_fderiv_le
    (fun u hu=>(regular.contDiffAt (openO.mem_nhds (included hu))).differentiableAt (by simp))
    first base point
  exact actual.trans (mul_le_mul_of_nonneg_left
    (frozen_mean_host_sub_norm_le N₀ (R.stem l) y₀ z hη rowChange jetChange frameChange) hp)



/-- The finite original sampling template buys a common damping floor
and an early zeroth-order price for the complete Gaussian parameters.
Every higher joint derivative is then priced on the same raw tube,
before the angular scale, the material center or a later state. -/
theorem ReferenceOutputRoom.SamplingTemplate.joint_gaussian_prices_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (compact : ∀ x d,IsCompact (body x d)) (frameBound : ℝ) :
    let anchors := room.core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun z:Stem₁=>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    let raw := fun k:T.centers=>
      jointPhysicalGaussianRaw tensor metric basis (T.source k.val) (T.cell k)
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ lam>0,∃ M₀>0,
      (∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
        ∀ a∈Icc 0 r₀,∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
          (∀ u:Model,lam*‖u‖^2≤(raw k (a • θ,(w,b))).2.1 u u) ∧
          ‖raw k (a • θ,(w,b))‖≤M₀) ∧
      ∀ J:ℕ,∃ price>0,∀ k:T.centers,∀ z:anchors,z∈T.window k →
        ∀ w:Raw₁,dist w (nominal z.val)≤δ₀ → ∀ b:Frames₁,‖b‖≤frameBound →
        ∀ a∈Icc 0 r₀,∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
          ∀ l≤J,‖iteratedFDeriv ℝ l (raw k) (a • θ,(w,b))‖≤price := by
  classical
  intro anchors nominal raw
  have ck : ContinuousOn (room.shape packet) room.core :=
    room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ Fibre Full₁ Out₁).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have lift (u:Stem₁) (hu:u∈anchors) : u.1∈room.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ Fibre Out₁ Out₁).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁))).image_of_continuousOn cn
  have onto : ∀ w∈nominal '' anchors,Surjective w.2.1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (T.source ⟨z,hz⟩).onto
  let family (k:T.centers) := (fun z:anchors=>nominal z.val) '' T.window k
  have each (k:T.centers) :
      ∃ d>0,d≤r₀ ∧ ∃ lam>0,
        (∀ v∈family k,∀ w:Raw₁,dist w v≤d → ∀ b:Frames₁,‖b‖≤frameBound →
          ∀ a∈Icc 0 r₀,∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
            ∀ u:Model,lam*‖u‖^2≤(raw k (a • θ,(w,b))).2.1 u u) ∧
        ∀ J:ℕ,∃ price>0,∀ v∈family k,∀ w:Raw₁,dist w v≤d →
          ∀ b:Frames₁,‖b‖≤frameBound → ∀ a∈Icc 0 r₀,
          ∀ θ∈body ⟨k.val.val.1,room.subset k.val.property.1⟩ (T.cell k).d,
            ∀ l≤J,‖iteratedFDeriv ℝ l (raw k) (a • θ,(w,b))‖≤price := by
    let x:B₁ := ⟨k.val.val.1,room.subset k.val.property.1⟩
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    have incl : family k⊆nominal '' anchors := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    have wf : ∀ v∈family k,∀ w:Raw₁,dist w v≤r₀ →
        (T.cell k).works tensor metric basis (T.source k.val) (law x _) (body x _) w := by
      rintro _ ⟨z,hz,rfl⟩ w hw
      have ds : dist w.1 z.val≤r₀ := (le_max_left _ _).trans hw
      have dc : ‖w.2.1-outputOrbitShape (room.shape packet) z.val‖≤r₀ := by
        simpa only [dist_eq_norm] using
          (show dist w.2.1 (outputOrbitShape (room.shape packet) z.val)≤r₀ from
            (le_max_left _ _).trans ((le_max_right _ _).trans hw))
      have dj : ‖w.2.2-outputOrbitJet (room.jet angular) z.val‖≤r₀ := by
        simpa only [dist_eq_norm] using
          (show dist w.2.2 (outputOrbitJet (room.jet angular) z.val)≤r₀ from
            (le_max_right _ _).trans ((le_max_right _ _).trans hw))
      exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (stress z.val.1)
        (by simpa only [sub_self,norm_zero] using T.positive.le) (sign z.val.1)
        (by simpa only [sub_self,abs_zero] using T.positive.le)).1
    exact jointPhysicalGaussianRaw_tube tensor metric basis (T.source k.val) (T.cell k)
      positive (body x _) (compact x _) (law x _) og rg r₀ frameBound T.positive scale
      (nominal '' anchors) (family k) kb incl onto wf
  choose radius posRadius below lower posLower floor jets using each
  obtain ⟨δ₀,hδ,small⟩ := positive_floor_on_finset radius posRadius Finset.univ
  obtain ⟨lam,hlam,lowerLe⟩ := positive_floor_on_finset lower posLower Finset.univ
  choose value posValue valuePrice using fun k:T.centers=>jets k 0
  let M₀ := 1+∑ k,value k
  have sumValue : 0≤∑ k,value k := Finset.sum_nonneg fun k _=>(posValue k).le
  have valLe (k:T.centers) : value k≤M₀ := by
    have h := Finset.single_le_sum (fun j _=>(posValue j).le) (Finset.mem_univ k)
    dsimp only [M₀]
    linarith
  refine ⟨min r₀ δ₀,lt_min T.positive hδ,min_le_left _ _,lam,hlam,M₀,
    by dsimp only [M₀];linarith,?_,?_⟩
  · intro k z hz w hw b hb a ha θ hθ
    have close := hw.trans ((min_le_right _ _).trans (small k (Finset.mem_univ k)))
    refine ⟨fun u=>?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (lowerLe k (Finset.mem_univ k)) (sq_nonneg ‖u‖)).trans
        (floor k (nominal z.val) ⟨z,hz,rfl⟩ w close b hb a ha θ hθ u)
    · have paid := valuePrice k (nominal z.val) ⟨z,hz,rfl⟩ w close b hb a ha θ hθ 0 le_rfl
      have paid₀ : ‖raw k (a • θ,(w,b))‖≤value k := by
        simpa only [norm_iteratedFDeriv_zero] using paid
      exact paid₀.trans (valLe k)
  · intro J
    choose price posPrice priceBound using fun k:T.centers=>jets k J
    have sumPrice : 0≤∑ k,price k := Finset.sum_nonneg fun k _=>(posPrice k).le
    refine ⟨1+∑ k,price k,by linarith,?_⟩
    intro k z hz w hw b hb a ha θ hθ l hl
    have h₁ := priceBound k (nominal z.val) ⟨z,hz,rfl⟩ w
      (hw.trans ((min_le_right _ _).trans (small k (Finset.mem_univ k)))) b hb a ha θ hθ l hl
    have h₂ := Finset.single_le_sum (fun j _=>(posPrice j).le) (Finset.mem_univ k)
    linarith

/-- Any fixed anchors chosen inside the already paid radius inherit
the same Gaussian floor and value price. This statement consumes the
given anchors and keeps their actual cells, stems and original laws. -/
theorem ReferenceOutputRoom.SamplingTemplate.anchored_gaussian_prices_before_scale
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    (positive : ∀ w:Fibre,w≠0→0<metric w w)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (compact : ∀ x d,IsCompact (body x d)) (frameBound : ℝ) :
    ∃ δ₀>0,δ₀≤r₀ ∧ ∃ lam>0,∃ M₀>0,
      ∀ (δ:ℝ) (hδ:0<δ) (below:δ≤r₀),δ≤δ₀ →
      ∀ R:(T.smaller δ hδ below).AnchoredFamily,
        let raw := fun l:Fin R.count=>
          jointPhysicalGaussianRaw tensor metric basis (T.source (R.index l).val) (T.cell (R.index l))
        (∀ l:Fin R.count,∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
          ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ →
          ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ →
          ∀ b:Frames₁,‖b‖≤frameBound → ∀ a∈Icc 0 r₀,
          ∀ θ∈body (R.nomination l) (T.cell (R.index l)).d,
            (∀ u:Model,lam*‖u‖^2≤(raw l (a • θ,(R.raw l C D₁,b))).2.1 u u) ∧
              ‖raw l (a • θ,(R.raw l C D₁,b))‖≤M₀) ∧
        ∀ J:ℕ,∃ price>0,∀ l:Fin R.count,∀ z:room.core ×ˢ orthogonalOutputActions Out₁,z∈R.window l →
          ∀ C:Fibre→L[ℝ]Out₁,‖C-outputOrbitShape (room.shape packet) z‖≤δ →
          ∀ D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁,‖D₁-outputOrbitJet (room.jet angular) z‖≤δ →
          ∀ b:Frames₁,‖b‖≤frameBound → ∀ a∈Icc 0 r₀,
          ∀ θ∈body (R.nomination l) (T.cell (R.index l)).d,∀ k≤J,
            ‖iteratedFDeriv ℝ k (raw l) (a • θ,(R.raw l C D₁,b))‖≤price := by
  obtain ⟨δ₀,hδ₀,small,lam,hlam,M₀,hM,zero,all⟩ :=
    T.joint_gaussian_prices_before_scale positive cp ca compact frameBound
  refine ⟨δ₀,hδ₀,small,lam,hlam,M₀,hM,?_⟩
  intro δ hδ below paid R raw
  have «near» (l:Fin R.count) (z:room.core ×ˢ orthogonalOutputActions Out₁)
      (hz:z∈R.window l) (C:Fibre→L[ℝ]Out₁)
      (hC:‖C-outputOrbitShape (room.shape packet) z‖≤δ)
      (D₁:Model→L[ℝ]Fibre→L[ℝ]Out₁)
      (hD:‖D₁-outputOrbitJet (room.jet angular) z‖≤δ) :
      dist (R.raw l C D₁)
        (z.val,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))≤δ₀ := by
    apply le_trans (b:=δ) _ paid
    change max (dist (R.stem l) z.val)
      (max (dist C (outputOrbitShape (room.shape packet) z))
        (dist D₁ (outputOrbitJet (room.jet angular) z)))≤δ
    refine max_le ((R.stem_near l z hz).le.trans (by linarith)) (max_le ?_ ?_)
    · simpa only [dist_eq_norm] using hC
    · simpa only [dist_eq_norm] using hD
  constructor
  · intro l z hz C hC D₁ hD b hb a ha θ hθ
    exact zero (R.index l) z (R.inside l hz) (R.raw l C D₁)
      («near» l z hz C hC D₁ hD) b hb a ha θ hθ
  · intro J
    obtain ⟨price,hprice,bound⟩ := all J
    refine ⟨price,hprice,?_⟩
    intro l z hz C hC D₁ hD b hb a ha θ hθ k hk
    exact bound (R.index l) z (R.inside l hz) (R.raw l C D₁)
      («near» l z hz C hC D₁ hD) b hb a ha θ hθ k hk


end EarlyTemplateHaarPrice


/-- Use the original local graph of the surjective row with its actual
orthogonal coordinate projection. Its inverse coordinate map has norm
at most two throughout the selected domain, including a zero kernel. -/
theorem exists_normalized_mean_kernel_graph (N₀ : NormalMeanChart Fibre h F e σ)
    (y₀ : Model) (atN : y₀∈N₀.domain) :
    ∃ c : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀,c.domain⊆N₀.domain ∧
      c.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto ∧
      ∀ z∈c.domain,‖c.inclusion z‖≤2 := by
  classical
  obtain ⟨U,op,here,sub,A₀,reg,chart⟩ := exists_local_kernel_chart N₀.row N₀.openDomain
    N₀.rowSmooth atN (N₀.onto y₀ atN)
  choose eqv forward backward using chart
  let K := (N₀.row y₀).ker
  have center (v:K) : A₀ y₀ v=(v:Fibre) := by
    have same (w:K) : (eqv y₀ here).symm w=w := by
      calc
        _ = K.orthogonalProjectionOnto (w:Fibre) := backward y₀ here w
        _ = w := K.orthogonalProjectionOnto_mem_subspace_eq_self w
    have fix : eqv y₀ here v=v := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using (same (eqv y₀ here v)).symm
    exact (forward y₀ here v).symm.trans (congrArg (fun w:K => (w:Fibre)) fix)
  have bound : ‖A₀ y₀‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [center, one_mul]; exact le_rfl
  letI : NormedAddCommGroup ((N₀.row y₀).ker →L[ℝ] Fibre) := ContinuousLinearMap.toNormedAddCommGroup
  let W := U∩{z | ‖A₀ z‖<(2:ℝ)}
  have hA₀norm : ContinuousOn (fun z => ‖A₀ z‖) U := reg.continuousOn.norm
  have openW : IsOpen W :=
    show IsOpen (U ∩ (fun z => ‖A₀ z‖) ⁻¹' Iio (2 : ℝ)) from
      hA₀norm.isOpen_inter_preimage op isOpen_Iio
  have yw : y₀∈W := ⟨here,bound.trans_lt (by norm_num)⟩
  exact ⟨{ domain := W
           isOpen_domain := openW
           center_mem := yw
           inclusion := A₀
           smooth_inclusion := reg.mono inter_subset_left
           coordinates := K.orthogonalProjectionOnto
           fiberEquiv := fun z hz => eqv z hz.1
           inclusion_eq := fun z hz v => (forward z hz.1 v).symm
           coordinates_eq := fun z hz w => (backward z hz.1 w).symm },
    fun z hz => sub hz.1,rfl,fun _ hz=>hz.2.le⟩

/-- In the actual moving kernel the inverse of these same coordinates
uses the inclusion of the graph. Consequently an isometric center
basis costs at most two on every selected point. -/
theorem normalized_mean_graph_coordinate_bound
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model)
    (graph : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀)
    {m₀ : ℕ} (coordinates : (N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (isometric : ∀ v,‖coordinates.symm v‖=‖v‖)
    {z : Model} (hz : z∈graph.domain) (cap : ‖graph.inclusion z‖≤2) :
    let read := (graph.fiberEquiv z hz).symm.trans coordinates
    ∀ v,‖read.symm v‖≤2*‖v‖ := by
  intro read v
  change ‖(graph.fiberEquiv z hz (coordinates.symm v) : Fibre)‖≤2*‖v‖
  rw [←graph.inclusion_eq]
  exact ((graph.inclusion z).le_opNorm (coordinates.symm v)).trans
    (by rw [isometric]; exact mul_le_mul_of_nonneg_right cap (norm_nonneg v))



section NormalizedGraphReaderPrice

open CriticalEmbedding.Convergence.Smoothing

private local instance instNormedAddCommGroupEndFibre :
    NormedAddCommGroup (Fibre →L[ℝ] Fibre) := ContinuousLinearMap.toNormedAddCommGroup
private local instance instNormedSpaceEndFibre :
    NormedSpace ℝ (Fibre →L[ℝ] Fibre) := ContinuousLinearMap.toNormedSpace
private local instance instNormedAddCommGroupDualOut {m₀ : ℕ} :
    NormedAddCommGroup (StrongDual ℝ Fibre →L[ℝ] CriticalEmbedding.E m₀) := ContinuousLinearMap.toNormedAddCommGroup
private local instance instNormedSpaceDualOut {m₀ : ℕ} :
    NormedSpace ℝ (StrongDual ℝ Fibre →L[ℝ] CriticalEmbedding.E m₀) := ContinuousLinearMap.toNormedSpace

/-- The chosen center coordinates and the chosen center projection form
one constant linear map on operators. Only the actual row projection
is differentiated later. -/
def normalizedMeanReaderLift (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) :
    (Fibre→L[ℝ]Fibre)→L[ℝ](StrongDual ℝ Fibre→L[ℝ]CriticalEmbedding.E m₀) :=
  let fixed:=coordinates.toContinuousLinearMap.comp graph.coordinates
  LinearMap.toContinuousLinearMap
    ({ toFun := fun (P : Fibre →L[ℝ] Fibre) => fixed.comp (P.comp metric.symm.toContinuousLinearMap)
       map_add' := fun P Q => by ext H; simp [ContinuousLinearMap.comp_apply, map_add]
       map_smul' := fun r P => by ext H; simp [ContinuousLinearMap.comp_apply, map_smul] } :
      (Fibre →L[ℝ] Fibre) →ₗ[ℝ] (StrongDual ℝ Fibre →L[ℝ] CriticalEmbedding.E m₀))

theorem normalizedMeanReaderLift_norm (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) :
    ‖normalizedMeanReaderLift N₀ y₀ graph coordinates metric‖≤
      ‖metric.symm.toContinuousLinearMap‖ := by
  have coordNorm (u:(N₀.row y₀).ker):‖coordinates u‖=‖u‖:=by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using (isometric (coordinates u)).symm
  apply ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg metric.symm.toContinuousLinearMap)
  intro P
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg metric.symm.toContinuousLinearMap)
      (ContinuousLinearMap.opNorm_nonneg P))
  intro H
  change ‖coordinates (graph.coordinates (P (metric.symm H)))‖≤
    (‖metric.symm.toContinuousLinearMap‖*‖P‖)*‖H‖
  rw [coordNorm,projected]
  calc
    _≤‖P (metric.symm H)‖:=(N₀.row y₀).ker.norm_orthogonalProjectionOnto_apply_le _
    _≤‖P‖*‖metric.symm H‖:=P.le_opNorm _
    _≤‖P‖*(‖metric.symm.toContinuousLinearMap‖*‖H‖):=
      mul_le_mul_of_nonneg_left (metric.symm.toContinuousLinearMap.le_opNorm H) (norm_nonneg _)
    _=_:=by ring

/-- This is the same endpoint reader, using its original fixed graph.
No replacement of the graph or of the chart metric is made. -/
theorem normalizedMeanReaderLift_eq (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (z:Model) (same:N₀.metric z=metric) :
    nativeMeanGraphRead N₀ graph coordinates z =
      normalizedMeanReaderLift N₀ y₀ graph coordinates metric
        (metricKernelProjection metric (N₀.row z)) := by
  unfold nativeMeanGraphRead
  rw [same]
  rfl

theorem normalizedMeanGraphRead_norm (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre) (z:Model) (same:N₀.metric z=metric)
    (K:ℝ) (projectionPrice:‖metricKernelProjection metric (N₀.row z)‖≤K) :
    ‖nativeMeanGraphRead N₀ graph coordinates z‖≤
      ‖metric.symm.toContinuousLinearMap‖*K := by
  rw [normalizedMeanReaderLift_eq N₀ y₀ graph coordinates metric z same]
  calc
    _≤‖normalizedMeanReaderLift N₀ y₀ graph coordinates metric‖*
        ‖metricKernelProjection metric (N₀.row z)‖:=
      (normalizedMeanReaderLift N₀ y₀ graph coordinates metric).le_opNorm _
    _≤‖metric.symm.toContinuousLinearMap‖*
        ‖metricKernelProjection metric (N₀.row z)‖:=
      mul_le_mul_of_nonneg_right
        (normalizedMeanReaderLift_norm N₀ y₀ graph coordinates projected isometric metric) (norm_nonneg _)
    _≤_:=mul_le_mul_of_nonneg_left projectionPrice
      (ContinuousLinearMap.opNorm_nonneg metric.symm.toContinuousLinearMap)

/-- The normalized reader pays exactly the actual row's spatial chain
rule and the fixed inverse metric. The changing graph inclusion does
not enter this reader's derivative budget. -/
theorem normalizedMeanGraphRead_weighted_jets (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (positive:∀ q:Fibre,q≠0→0<metric q q)
    (same:EqOn N₀.metric (fun _=>metric) N₀.domain)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (J:ℕ) (R price:ℝ)
    (hprice:0≤price) (rowPrice:WeightedJetBound J v Z N₀.row R)
    (projectionPrice:∀ z∈Z,FullMeanReaderJetPrice metric J price (N₀.row z)) :
    WeightedJetBound J v Z (nativeMeanGraphRead N₀ graph coordinates)
      (‖metric.symm.toContinuousLinearMap‖*
        ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*R)^J)) := by
  let U:Set (Fibre→L[ℝ]CriticalEmbedding.E h):={C | Surjective C}
  let op:(Fibre→L[ℝ]CriticalEmbedding.E h)→Fibre→L[ℝ]Fibre:=metricKernelProjection metric
  let actual:=op ∘ N₀.row
  let lift:=normalizedMeanReaderLift N₀ y₀ graph coordinates metric
  have oU:IsOpen U:=CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have regOp:ContDiffOn ℝ ∞ op U:=
    contDiffOn_metricKernelProjection (fun _=>metric) id contDiffOn_const contDiff_id.contDiffOn
      (fun _ _=>positive) (fun _ h=>h)
  have regActual:ContDiffOn ℝ ∞ actual N₀.domain:=
    regOp.comp N₀.rowSmooth (fun z hz=>N₀.onto z hz)
  have liftNorm:‖lift‖≤‖metric.symm.toContinuousLinearMap‖:=
    normalizedMeanReaderLift_norm N₀ y₀ graph coordinates projected isometric metric
  have rNonneg:0≤R:=rowPrice.1
  refine ⟨by positivity,?_⟩
  intro k hk x hx
  have atN:=inside hx
  have sameRead:nativeMeanGraphRead N₀ graph coordinates=ᶠ[𝓝 x] lift ∘ actual:=
    Filter.mem_of_superset (N₀.openDomain.mem_nhds atN) fun z hz=>
      normalizedMeanReaderLift_eq N₀ y₀ graph coordinates metric z (same hz)
  have actualPrice:=weighted_spatial_operator_comp_price N₀.row op N₀.openDomain oU
    N₀.rowSmooth regOp x atN hx (N₀.onto x atN) v J R price rowPrice
      (fun l hl=>(projectionPrice x hx).2.1 l hl) k hk
  have outer:=lift.norm_iteratedFDeriv_comp_left
    (regActual.contDiffAt (N₀.openDomain.mem_nhds atN)) (by simp : (k:ℕ∞ω)≤∞)
  calc
    _=(v:ℝ)^k*‖iteratedFDeriv ℝ k (lift ∘ actual) x‖:=by
      rw [(sameRead.iteratedFDeriv ℝ k).eq_of_nhds]
    _≤(v:ℝ)^k*(‖lift‖*‖iteratedFDeriv ℝ k actual x‖):=
      mul_le_mul_of_nonneg_left outer (pow_nonneg v.property.le _)
    _≤(v:ℝ)^k*(‖metric.symm.toContinuousLinearMap‖*‖iteratedFDeriv ℝ k actual x‖):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right liftNorm (norm_nonneg _)) (pow_nonneg v.property.le _)
    _=‖metric.symm.toContinuousLinearMap‖*((v:ℝ)^k*‖iteratedFDeriv ℝ k actual x‖):=by ring
    _≤_:=mul_le_mul_of_nonneg_left actualPrice
      (ContinuousLinearMap.opNorm_nonneg metric.symm.toContinuousLinearMap)



/-- Project the complete priced physical column with the same normalized
kernel reader. Every derivative of the reader and of the original
column is included, with one fixed graph and one fixed inverse metric. -/
theorem normalizedMeanGraphColumn_weighted_jets
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (positive:∀ q:Fibre,q≠0→0<metric q q)
    (same:EqOn N₀.metric (fun _=>metric) N₀.domain)
    (column:Model→StrongDual ℝ Fibre)
    (smoothColumn:ContDiffOn ℝ ∞ column N₀.domain)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (J:ℕ) (R price S:ℝ)
    (hprice:0≤price) (rowPrice:WeightedJetBound J v Z N₀.row R)
    (projectionPrice:∀ z∈Z,FullMeanReaderJetPrice metric J price (N₀.row z))
    (columnPrice:WeightedJetBound J v Z column S) :
    WeightedJetBound J v Z
      (fun z=>nativeMeanGraphRead N₀ graph coordinates z (column z))
      (2^J*(‖metric.symm.toContinuousLinearMap‖*
        ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*R)^J))*S) := by
  have readerPrice:=normalizedMeanGraphRead_weighted_jets N₀ y₀ graph coordinates
    projected isometric metric positive same inside v J R price hprice rowPrice projectionPrice
  exact weighted_jet_apply (nativeMeanGraphRead N₀ graph coordinates) column N₀.openDomain
    (nativeMeanGraphRead_smooth N₀ graph coordinates) smoothColumn inside v J readerPrice columnPrice



/-- A first derivative bound on the same convex row tube controls the
actual normalized reader. Its fixed graph coordinates do not vary. -/
theorem normalizedMeanGraphRead_oscillation
    (N₀:NormalMeanChart Fibre h F e σ) (y₀ z:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (metricAtBase:N₀.metric y₀=metric) (metricAtPoint:N₀.metric z=metric)
    (O:Set (Fibre→L[ℝ]CriticalEmbedding.E h)) (opened:IsOpen O) (convex:Convex ℝ O)
    (sur:∀ C₀∈O,Surjective C₀) (atBase:N₀.row y₀∈O) (atPoint:N₀.row z∈O)
    {K₀ η:ℝ} (hK:0≤K₀) (hη:0≤η)
    (paid:∀ C₀∈O,FullMeanReaderJetPrice metric 1 K₀ C₀)
    (row:‖N₀.row z-N₀.row y₀‖≤η) :
    ‖nativeMeanGraphRead N₀ graph coordinates z-nativeMeanGraphRead N₀ graph coordinates y₀‖≤
      (‖metric.symm.toContinuousLinearMap‖*K₀)*η := by
  let op:(Fibre→L[ℝ]CriticalEmbedding.E h)→Fibre→L[ℝ]Fibre:=metricKernelProjection metric
  let lift:=normalizedMeanReaderLift N₀ y₀ graph coordinates metric
  have regular:ContDiffOn ℝ ∞ op O :=
    contDiffOn_metricKernelProjection (fun _=>metric) id contDiffOn_const
      contDiff_id.contDiffOn (fun _ _=>positive) sur
  have first (C₀:Fibre→L[ℝ]CriticalEmbedding.E h) (hc:C₀∈O) :
      ‖fderiv ℝ op C₀‖≤K₀ := by
    simpa only [norm_iteratedFDeriv_one] using (paid C₀ hc).2.1 1 le_rfl
  have projectionPrice:‖op (N₀.row z)-op (N₀.row y₀)‖≤K₀*η :=
    (convex.norm_image_sub_le_of_norm_fderiv_le
      (fun C₀ hc=>(regular.contDiffAt (opened.mem_nhds hc)).differentiableAt (by simp))
      first atBase atPoint).trans (mul_le_mul_of_nonneg_left row hK)
  rw [normalizedMeanReaderLift_eq N₀ y₀ graph coordinates metric z metricAtPoint,
    normalizedMeanReaderLift_eq N₀ y₀ graph coordinates metric y₀ metricAtBase]
  change ‖lift (op (N₀.row z))-lift (op (N₀.row y₀))‖≤_
  rw [←map_sub]
  calc
    _≤‖lift‖*‖op (N₀.row z)-op (N₀.row y₀)‖:=lift.le_opNorm _
    _≤‖metric.symm.toContinuousLinearMap‖*(K₀*η):=
      mul_le_mul (normalizedMeanReaderLift_norm N₀ y₀ graph coordinates projected isometric metric)
        projectionPrice (norm_nonneg _)
        (ContinuousLinearMap.opNorm_nonneg metric.symm.toContinuousLinearMap)
    _=(‖metric.symm.toContinuousLinearMap‖*K₀)*η:=(mul_assoc _ _ _).symm

/-- The actual coordinate vector uses both the change of its complete
column and the change of its same normalized reader. -/
theorem normalizedMeanGraphColumn_oscillation
    (N₀:NormalMeanChart Fibre h F e σ) (y₀ z:Model)
    (graph:KernelAtlasChart N₀.row (N₀.row y₀).ker y₀) {m₀:ℕ}
    (coordinates:(N₀.row y₀).ker≃L[ℝ]CriticalEmbedding.E m₀)
    (projected:graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto)
    (isometric:∀ u,‖coordinates.symm u‖=‖u‖)
    (metric:Fibre≃L[ℝ]StrongDual ℝ Fibre)
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (metricAtBase:N₀.metric y₀=metric) (metricAtPoint:N₀.metric z=metric)
    (O:Set (Fibre→L[ℝ]CriticalEmbedding.E h)) (opened:IsOpen O) (convex:Convex ℝ O)
    (sur:∀ C₀∈O,Surjective C₀) (atBase:N₀.row y₀∈O) (atPoint:N₀.row z∈O)
    {K₀ η price M₀:ℝ} (hK:0≤K₀) (hη:0≤η) (hp:0≤price) (hM:0≤M₀)
    (paid:∀ C₀∈O,FullMeanReaderJetPrice metric 1 K₀ C₀)
    (row:‖N₀.row z-N₀.row y₀‖≤η) (column:Model→StrongDual ℝ Fibre)
    (atBaseColumn:‖column y₀‖≤M₀)
    (columnChange:‖column z-column y₀‖≤price*η) :
    ‖nativeMeanGraphRead N₀ graph coordinates z (column z)-
      nativeMeanGraphRead N₀ graph coordinates y₀ (column y₀)‖≤
        (‖metric.symm.toContinuousLinearMap‖*K₀)*(price+M₀)*η := by
  let read:=nativeMeanGraphRead N₀ graph coordinates
  have readerChange:=normalizedMeanGraphRead_oscillation N₀ y₀ z graph coordinates
    projected isometric metric positive metricAtBase metricAtPoint O opened convex
    sur atBase atPoint hK hη paid row
  have readerPrice:=normalizedMeanGraphRead_norm N₀ y₀ graph coordinates projected isometric
    metric z metricAtPoint K₀ (paid (N₀.row z) atPoint).1
  have split : read z (column z)-read y₀ (column y₀)=
      read z (column z-column y₀)+(read z-read y₀) (column y₀) := by
    simp only [map_sub,ContinuousLinearMap.sub_apply]
    abel
  change ‖read z (column z)-read y₀ (column y₀)‖≤_
  rw [split]
  calc
    _≤‖read z (column z-column y₀)‖+‖(read z-read y₀) (column y₀)‖:=norm_add_le _ _
    _≤‖read z‖*‖column z-column y₀‖+‖read z-read y₀‖*‖column y₀‖:=
      add_le_add ((read z).le_opNorm _) ((read z-read y₀).le_opNorm _)
    _≤(‖metric.symm.toContinuousLinearMap‖*K₀)*(price*η)+
        ((‖metric.symm.toContinuousLinearMap‖*K₀)*η)*M₀:=
      add_le_add
        (mul_le_mul readerPrice columnChange (norm_nonneg _) (by positivity))
        (mul_le_mul readerChange atBaseColumn (norm_nonneg _) (by positivity))
    _=_:=by ring


end NormalizedGraphReaderPrice

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
