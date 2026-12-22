import CriticalEmbedding.Coefficients.NativeVisibleRadialMomentGrids

/-!
# Charged Grid Carrier From Registered Bands & First Center Det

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
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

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

section FixedSiteMomentPacket

variable (R₀:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (constMarkLaw H (owner xm)) (constMarkBody H (owner xm)) r xm)
    (E₁:ReachedGaussianPartition R₀)
variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (constRadialLaw H (owner xm)) (constRadialBody H (owner xm)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)

theorem charged_grid_carrier_from_registered_bands
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    {BIdx F₁ : Type*} [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (J degree h stage:ℕ) (orderPos:1≤J) (par:PhysicalFeedbackParameters n stage)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let T:ℝ:=atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    ∃ A:ℝ,1≤A ∧ ∃ P₀:ℝ,0≤P₀ ∧
      let cost:=fun j:ℕ ↦ ∑l:Fin h,materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*R₀)
      let rates:=measuredGridInverseRates α₀ L₀ (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) value T J
      let budget:=measuredGridKernelCosts (cost 1) value T degree
      ∀(c:L₁→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
        PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage J state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
        state.amplitude≤originalChargedGridRowCap par C →
      ∀(ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
          (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
          (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
          (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
          (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (fine:Fin U.weight.count→Bool) (later:(ℕ⊕ℕ)→ℝ),
          let exp₀:=blockExponent stage
          let waves:=chargedWavelengthRegister (fun a=>if fine a then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀) later
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase waves
          ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
            (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
            (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) → (∀a,‖(geometry a).2.2‖≤value) →
          ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
            E₀.PhysicalBumps R w → (∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val) →
          ∀(δ B:ℝ), 1≤B → ChargedAtlasComparisonNear atlas windows δ B →
            (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →
          ∀(origins:L₁→Model) (b:{u:ℝ//0<u}) (o:L₁) (idx:Fin n→ℤ),
            (s:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ → B*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ) →
          ∀(a:Fin U.weight.count),(∃z∈nativeGridPaletteWindow site origins b o idx,
            (site.chart o).symm z∈(site.chart (cover.source a)).symm '' cover.body a) →
            (physicalGridSourceBody atlas c s origins b o idx).Nonempty →
            2*materialGridRadius n b≤atlas.radius →
          let i:=room a
          let N:=(R i.val).normal
          let obs:=site.chart o
          let back:Model→Model:=(site.chart (owner i.val):M→Model) ∘ (obs.symm:Model→M)
          let frame:=N.frame ∘ back
          let ident:=fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
          let center:=nativeGridCenter (origins o) b idx
          let row:=physicalMaterialShapeRow tensor site.slope (site.G ∘ (obs.symm:Model→M)) frame ident center
          let palette:=fourierCellPrimaryPalette installed U cover o (nativeGridPaletteWindow site origins b o idx)
          ∀t,0<t → (w:ℝ)≤2*t → PurchasedNormalRowBounds N metric J (R i.val).packet.window t R₀ K →
          ∀(m:(ℕ⊕ℕ)→₀ℤ),m∈integerPrimaryWords palette degree →
            let x:=if ∃l∈m.support,chargedBandAt fine l=true then exp₀+2*par.β else exp₀
            ∀Δ:ℝ,state.amplitude^par.detLoss≤(C:ℝ)*Δ →
            let ξ:=chargedObservedFrequency site.chart geometry other obs center
            let nominal:=∑l∈m.support,((m l:ℝ)*(state.amplitude^x/waves l)) • ξ l
            ∀(reference:StrongDual ℝ Model),‖reference‖≤(degree:ℝ)*(value*T) →
              ‖nominal-reference‖≤(budget.spectralFraction tensor dual basis rates:ℝ)*Δ →
            ∀e:row.ker ≃ₗᵢ[ℝ] F₁, 2*Δ≤|(materialGridCenterMatrix tensor dual basis row e reference).det| →
              (∀l∈m.support,state.amplitude^(2*par.β)≤|(m l:ℝ)*(state.amplitude^x/waves l)|) ∧
              (materialGridCenterCarrier installed o m x center=Complex.ofRealCLM.comp nominal) ∧
                ∃ data:MaterialGridCarrierSource installed tensor dual basis rates budget J o m center
                  (materialGridRadius n b) x Δ,data.nominal=reference ∧ data.frame=frame ∧
                  data.strength=ident ∧ HEq data.referenceBasis e := by
  intro T
  obtain ⟨A,hA,P₀,hP,geo⟩:=charged_physical_grid_geometry tensor metric atlas windows J
  refine ⟨A,hA,P₀,hP,?_⟩
  intro cost rates budget c s small blocks g₁ F regular μ low hμ one state source std exp cap ph wv site owner H
    laws bodies r R E₀ U src other fine later exp₀ waves phase installed cover geometry room layout named bounded
    w width bumps wide δ B hB compare carried origins b o idx collar mesh a hit occupied seen i N obs back
    frame ident center row palette t ht fit prices m admitted x Δ reserve ξ nominal ref refCap
    close e det
  obtain ⟨band,_,coeff⟩:=charged_registered_word_band (e:=exp₀) cover named o (nativeGridPaletteWindow site origins b o idx)
    degree m fine later state.positive state.small.le par.beta_pos.le admitted
  have widthBand (l:ℕ⊕ℕ) (hl:l∈m.support):state.amplitude^x≤waves l:=(coeff l hl).1
  let ell:=Real.sqrt (state.amplitude^x)
  have windows₀:=std.feedback_windows exp par C.property reserve band
  have hpΔ:=windows₀.1
  have limits:0<(w:ℝ) ∧ (w:ℝ)≤1 ∧ ell≤w ∧ ell/(w:ℝ)≤Δ/2:=by
    rw [width]
    exact (originalChargedGridRowCap_spec par C).2.2 state.amplitude state.positive cap Δ x reserve band
  have leΔ:ell≤Δ:=by
    have first:= (div_le_iff₀ w.property).mp limits.2.2.2
    exact first.trans ((mul_le_of_le_one_right (div_nonneg hpΔ.le zero_le_two) limits.2.1).trans
      (half_le_self hpΔ.le))
  obtain ⟨O,op,entry,domain,_,_,slope,full⟩:=geo c s small blocks stage g₁ F regular μ L₀ α₀ low hμ one
    α₀.property par.β par.beta_pos.le par.fine_width state source ph wv h owner H laws bodies r R E₀ U
    phase waves cover src geometry room layout w bumps wide δ B hB compare carried origins b o idx collar mesh
    a hit occupied seen t R₀ K ht prices w ell (Δ/2) limits.2.1 fit (Real.sqrt_nonneg _) limits.2.2.1
    limits.2.2.2 windows₀.2.2.1
  obtain ⟨p₁,p₂,pN,pθ,pr,physical⟩:=measured_grid_carrier_rates tensor site.slope
    (site.G ∘ (obs.symm:Model→M)) frame ident O (Metric.closedBall center (materialGridRadius n b))
    ell Δ hpΔ.le J degree α₀ L₀ (cost 1) (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) value T full slope
  have actual:=E₀.charged_material_grid_source_with_wavelengths R src geometry room other waves cover
    layout named w bumps wide δ B hB compare carried origins b o idx collar mesh degree J m occupied seen
    value nonneg bounded dual basis rates budget orderPos x Δ O frame ident admitted op entry domain
    (limits.2.2.1.trans limits.2.1) leΔ widthBand p₁ p₂ pN pθ
  obtain ⟨same,data,nom,frm,str,_,basisRead⟩:=actual.2 ref refCap close e det pr physical
  exact ⟨fun l hl=>(coeff l hl).2,same,data,nom,frm,str,basisRead⟩




/-- The cost of moving this physical determinant to the observing chart
is fixed from the two Jacobian bounds before the material map, the phase
directions and the frames of the two sampled kernels. -/
theorem material_grid_det_at_common_point
    {H : Type} {F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (β : Module.Basis Idx ℝ (StrongDual ℝ Model))
    (u : Module.Basis Idx ℝ F) (bound : ℝ) :
    ∃ cost : ℝ, 1 ≤ cost ∧ ∀ (map₀ : M → CriticalEmbedding.E (criticalDim n)),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ map₀ →
      ∀ (ob own : OpenPartialHomeomorph M Model), ob ∈ IsManifold.maximalAtlas IM ∞ M →
        own ∈ IsManifold.maximalAtlas IM ∞ M → ∀ (h : ℕ) (σ : ℝ)
          (B : NormalMeanChart H h map₀ ob σ) (C : NormalMeanChart H h map₀ own σ),
        B.stress = tensor → C.stress = tensor →
        ∀ z ∈ B.domain, ∀ hx : ob.symm z ∈ own.source,
        let f : Model → Model := (own : M → Model) ∘ (ob.symm : Model → M)
        let g : Model → Model := (ob : M → Model) ∘ (own.symm : Model → M)
        f z ∈ C.domain → finrank ℝ (CriticalEmbedding.E (criticalDim n)) =
          finrank ℝ Model + finrank ℝ (CriticalEmbedding.E h) →
        Injective (fderiv ℝ (map₀ ∘ (own.symm : Model → M)) (f z)) →
        ‖fderiv ℝ f z‖ ≤ bound → ‖fderiv ℝ g (f z)‖ ≤ bound →
        ∀ (eOwn : (C.row (f z)).ker ≃ₗᵢ[ℝ] F) (eObs : (B.row z).ker ≃ₗᵢ[ℝ] F) (ξ : StrongDual ℝ Model),
        |(materialGridCenterMatrix tensor β u (C.row (f z)) eOwn ξ).det| ≤
          cost * |(materialGridCenterMatrix tensor β u (B.row z) eObs (ξ.comp (fderiv ℝ f z))).det| := by
  obtain ⟨cost,hcost,paid⟩ := material_registered_kernel_det_price tensor tensor β u bound
  refine ⟨cost,hcost,?_⟩
  intro map₀ reg ob own hb ho h σ B C tensorB tensorC z inB hx f g inC dim imm forward backwards eOwn eObs ξ
  have hz := B.inside inB
  have x : own.symm (f z) = ob.symm z := own.left_inv hx
  have back : g (f z) = z := by
    change ob (own.symm (f z)) = z
    rw [x,ob.right_inv hz]
  have content := material_normal_row_kernel_at_common_point map₀ reg σ own ob ho hb C B
    (f z) inC (by rw [x]; exact ob.map_target hz)
    (by change g (f z) ∈ B.domain; rw [back]; exact inB) dim imm
  have sends (Q : H) (hQ : Q ∈ (C.row (f z)).ker) :
      meanObserverStressMap tensor tensor (fderiv ℝ g (f z)) Q ∈ (B.row z).ker := by
    have transferred : meanObserverStressMap C.stress B.stress (fderiv ℝ g (f z)) Q ∈
        (B.row (g (f z))).ker := (content.2.2 Q).mp hQ
    simpa only [tensorB,tensorC,back] using transferred
  have same := material_chart_jacobian_right_inverse ob own hb ho z hz hx
  simpa only [materialGridCenterMatrix_registered] using
    paid (fderiv ℝ f z) (fderiv ℝ g (f z)) same forward backwards _ _ eOwn eObs sends ξ


/-- A single cost compares the registered determinants on the purchased observation and
material windows. Both directions of the chart transition are priced before the
native centers, the scale, the physical immersion and the two kernel frames. -/
theorem material_grid_det_in_purchased_atlas
    {H : Type} {F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx L₁ : Type*} [Fintype Idx] [DecidableEq Idx] [Fintype L₁]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (β : Module.Basis Idx ℝ (StrongDual ℝ Model))
    (u : Module.Basis Idx ℝ F) (atlas : BufferedScalarAtlas L₁ n M) (windows : MixedPriceGeometry atlas) :
    ∃ cost : ℝ, 1 ≤ cost ∧ ∀ (c : L₁ → Model) (s : {t : ℝ // 0 < t}), (s : ℝ) ≤ 1 →
      ∀ (o i : L₁), let ob := atlas.nativeCharts c s o
      let own := atlas.nativeCharts c s i
      let f : Model → Model := (own : M → Model) ∘ (ob.symm : Model → M)
      ∀ z ∈ atlas.observationSet c s o, ob.symm z ∈ windows.window i →
      ∀ (map₀ : M → CriticalEmbedding.E (criticalDim n)), ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ map₀ →
      ∀ (h : ℕ) (σ : ℝ) (B : NormalMeanChart H h map₀ ob σ) (C : NormalMeanChart H h map₀ own σ),
      B.stress = tensor → C.stress = tensor → z ∈ B.domain → f z ∈ C.domain →
      finrank ℝ (CriticalEmbedding.E (criticalDim n)) = finrank ℝ Model + finrank ℝ (CriticalEmbedding.E h) →
      Injective (fderiv ℝ (map₀ ∘ (own.symm : Model → M)) (f z)) →
      ∀ (eOwn : (C.row (f z)).ker ≃ₗᵢ[ℝ] F) (eObs : (B.row z).ker ≃ₗᵢ[ℝ] F) (ξ : StrongDual ℝ Model),
      |(materialGridCenterMatrix tensor β u (C.row (f z)) eOwn ξ).det| ≤
        cost * |(materialGridCenterMatrix tensor β u (B.row z) eObs (ξ.comp (fderiv ℝ f z))).det| := by
  let cores (i : L₁) := atlas.observationBody i ∪ windows.window i
  have compact (i : L₁) : IsCompact (cores i) :=
    (atlas.compact_observationBody i).union (windows.closed i).isCompact
  have inside (i : L₁) : cores i ⊆ (atlas.chart i).source :=
    union_subset (atlas.observationBody_subset_source i) (windows.inside i)
  obtain ⟨bound,_,jets⟩ := compact_material_native_transition_price atlas.chart atlas.smoothChart cores compact inside 1
  obtain ⟨cost,hcost,compare⟩ := material_grid_det_at_common_point (M := M) tensor β u bound
  refine ⟨cost,hcost,?_⟩
  intro c s small o i ob own f z seen visit map₀ reg h σ B C tensorB tensorC inB inC dim imm eOwn eObs ξ
  have nativeCut : c o + (s : ℝ) • z ∈ tsupport (atlas.cutoff o) := by
    change z ∈ tsupport (atlas.nativeCutoffs c s o) at seen
    rwa [nativeOuterCutoff_tsupport] at seen
  have observed : ob.symm z ∈ atlas.observationBody o := ⟨_,nativeCut,rfl⟩
  have ownerSource : ob.symm z ∈ own.source := windows.inside i visit
  have commonO : ob.symm z ∈ cores o := Or.inl observed
  have commonI : ob.symm z ∈ cores i := Or.inr visit
  have target : z ∈ ob.target := B.inside inB
  have ownerTarget : f z ∈ own.target := own.map_source ownerSource
  have baseIdentity : own.symm (f z) = ob.symm z := own.left_inv ownerSource
  have backCores : own.symm (f z) ∈ cores o ∩ cores i := by
    rw [baseIdentity]
    exact ⟨commonO,commonI⟩
  have forward := jets i o (c i) (c o) s small 1 le_rfl le_rfl z target ⟨commonI,commonO⟩
  have backward := jets o i (c o) (c i) s small 1 le_rfl le_rfl (f z) ownerTarget backCores
  exact compare map₀ reg ob own (nativeChart_mem_maximalAtlas (atlas.smoothChart o) _ _)
    (nativeChart_mem_maximalAtlas (atlas.smoothChart i) _ _) h σ B C tensorB tensorC z inB ownerSource inC dim imm
    (by simpa only [norm_iteratedFDeriv_one,pow_one] using forward)
    (by simpa only [norm_iteratedFDeriv_one,pow_one] using backward) eOwn eObs ξ

private theorem material_pencil_det_lipschitz
    {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] (tensor : H ≃ₗ[ℝ] SymmetricSquare Model)
    (β : Module.Basis Idx ℝ (StrongDual ℝ Model)) (u : Module.Basis Idx ℝ F) (cap : ℝ) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ (L₀ L₁ : F →L[ℝ] H) (ξ₀ ξ₁ : StrongDual ℝ Model),
      ‖L₀‖ ≤ 2 → ‖L₁‖ ≤ 2 → ‖ξ₀‖ ≤ cap → ‖ξ₁‖ ≤ cap →
      |(nativeRegisteredPencilMatrix tensor β (fun j => L₀ (u j)) ξ₀).det -
        (nativeRegisteredPencilMatrix tensor β (fun j => L₁ (u j)) ξ₁).det| ≤
        fee * (‖L₀-L₁‖ + ‖ξ₀-ξ₁‖) := by
  let Z := (F →L[ℝ] H) × StrongDual ℝ Model
  let det (z : Z) := (nativeRegisteredPencilMatrix tensor β (fun j => z.1 (u j)) z.2).det
  have smooth : ContDiff ℝ ∞ det := by
    have entry (i l : Idx) : ContDiff ℝ ∞ (fun z : Z => nativeRegisteredPencilMatrix tensor β (fun j => z.1 (u j)) z.2 i l) := by
      let col : H →L[ℝ] Model := contractionKernelCovectorOperator tensor.toLinearMap (β l)
      change ContDiff ℝ ∞ (fun z : Z => z.2 (col (z.1 (u i))))
      exact (contDiff_snd : ContDiff ℝ ∞ (fun z : Z => z.2)).clm_apply
        (col.contDiff.comp ((contDiff_fst : ContDiff ℝ ∞ (fun z : Z => z.1)).clm_apply contDiff_const))
    have smoothProd (σ : Equiv.Perm Idx) (s : Finset Idx) :
        ContDiff ℝ ∞ (fun z : Z => ∏ i ∈ s, nativeRegisteredPencilMatrix tensor β (fun j => z.1 (u j)) z.2 (σ i) i) := by
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Z => (1 : ℝ)))
      | insert i s hi ih => simpa only [Finset.prod_insert hi] using (entry (σ i) i).mul ih
    dsimp only [det]
    simp_rw [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (smoothProd σ Finset.univ)
  let ball := Metric.closedBall (0 : Z) (max 2 cap)
  obtain ⟨A,upper⟩ := (isCompact_closedBall (0 : Z) (max 2 cap)).bddAbove_image
    ((smooth.continuous_fderiv (by simp)).norm.continuousOn)
  let fee := max 1 A
  have nn : 0 ≤ fee := zero_le_one.trans (le_max_left _ _)
  refine ⟨fee,le_max_left _ _,?_⟩
  intro L₀ L₁ ξ₀ ξ₁ hL₀ hL₁ hξ₀ hξ₁
  have inside (L : F →L[ℝ] H) (ξ : StrongDual ℝ Model) (hl : ‖L‖ ≤ 2) (hx : ‖ξ‖ ≤ cap) :
      (L,ξ) ∈ ball := by
    change (L,ξ) ∈ Metric.closedBall (0 : Z) _
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (hl.trans (le_max_left _ _)) (hx.trans (le_max_right _ _))
  have control (z : Z) (hz : z ∈ ball) : ‖fderiv ℝ det z‖ ≤ fee :=
    (upper ⟨z,hz,rfl⟩).trans (le_max_right _ _)
  have lip := (convex_closedBall (0 : Z) (max 2 cap)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => smooth.differentiable (by simp) z) control
    (inside L₁ ξ₁ hL₁ hξ₁) (inside L₀ ξ₀ hL₀ hξ₀)
  have diff : ‖((L₀,ξ₀) : Z)-(L₁,ξ₁)‖ ≤ ‖L₀-L₁‖+‖ξ₀-ξ₁‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hlip : |(nativeRegisteredPencilMatrix tensor β (fun j => L₀ (u j)) ξ₀).det -
      (nativeRegisteredPencilMatrix tensor β (fun j => L₁ (u j)) ξ₁).det| ≤
      fee * ‖((L₀,ξ₀) : Z)-(L₁,ξ₁)‖ := by
    simpa only [det,Real.norm_eq_abs] using lip
  exact hlip.trans (mul_le_mul_of_nonneg_left diff nn)

private theorem material_pencil_det_at_two_rows
    {H : Type} {F : Type*} {q₁ : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] (tensor : H ≃ₗ[ℝ] SymmetricSquare Model)
    (β : Module.Basis Idx ℝ (StrongDual ℝ Model)) (u : Module.Basis Idx ℝ F) (cap D₀ V : ℝ)
    (hD : 1 ≤ D₀)
    (lip : ∀ (L₀ L₁ : F →L[ℝ] H) (ξ₀ ξ₁ : StrongDual ℝ Model),
      ‖L₀‖ ≤ 2 → ‖L₁‖ ≤ 2 → ‖ξ₀‖ ≤ cap → ‖ξ₁‖ ≤ cap →
      |(nativeRegisteredPencilMatrix tensor β (fun j => L₀ (u j)) ξ₀).det -
        (nativeRegisteredPencilMatrix tensor β (fun j => L₁ (u j)) ξ₁).det| ≤
        D₀ * (‖L₀-L₁‖ + ‖ξ₀-ξ₁‖))
    (coordFee : ∀ L : F →L[ℝ] F, ‖L‖ ≤ 2 →
      |Matrix.det (fun i j => (u.coord i).toContinuousLinearMap (L (u j)) : Matrix Idx Idx ℝ)| ≤ V) :
    ∀ (B₀ B₁ : H →L[ℝ] CriticalEmbedding.E q₁) (inv : CriticalEmbedding.E q₁ →L[ℝ] H), Function.RightInverse inv B₁ →
      ∀ (e₀ : B₀.ker ≃ₗᵢ[ℝ] F) (e₁ : B₁.ker ≃ₗᵢ[ℝ] F) (ξ₀ ξ₁ : StrongDual ℝ Model),
      ‖ξ₀‖ ≤ cap → ‖ξ₁‖ ≤ cap → ‖inv‖ * ‖B₁-B₀‖ ≤ 1 →
      |(materialGridCenterMatrix tensor β u B₀ e₀ ξ₀).det| ≤ max D₀ V *
        (|(materialGridCenterMatrix tensor β u B₁ e₁ ξ₁).det| + ‖inv‖ * ‖B₁-B₀‖ + ‖ξ₀-ξ₁‖) := by
  classical
  let fee := max D₀ V
  intro B₀ B₁ inv right e₀ e₁ ξ₀ ξ₁ hz hx drift
  let lift := B₀.ker.subtypeL.comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have one : ‖lift‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro b
    change ‖e₀.symm b‖ ≤ _
    rw [e₀.symm.norm_map,one_mul]
  let error := inv.comp ((B₁-B₀).comp lift)
  let moved := lift-error
  have err : ‖error‖ ≤ ‖inv‖ * ‖B₁-B₀‖ :=
    (inv.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (((B₁-B₀).opNorm_comp_le lift).trans (mul_le_of_le_one_right (norm_nonneg _) one)) (norm_nonneg _))
  have two : ‖moved‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [one,err,drift])
  have inK (b : F) : moved b ∈ B₁.ker := by
    change B₁ (lift b - inv (B₁ (lift b)-B₀ (lift b))) = 0
    rw [show B₀ (lift b) = 0 from (e₀.symm b).property,sub_zero,map_sub,right,sub_self]
  let inner := moved.codRestrict B₁.ker inK
  let changeFrame := e₁.toContinuousLinearEquiv.toContinuousLinearMap.comp inner
  have changeBound : ‖changeFrame‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro b
    change ‖e₁ (inner b)‖ ≤ _
    rw [e₁.norm_map]
    exact (moved.le_opNorm b).trans (mul_le_mul_of_nonneg_right two (norm_nonneg _))
  let A : Matrix Idx Idx ℝ := fun i k => (u.coord k).toContinuousLinearMap (changeFrame (u i))
  have factor : |A.det| ≤ V := by
    have h := coordFee changeFrame changeBound
    change |A.transpose.det| ≤ V at h
    rwa [Matrix.det_transpose] at h
  let lift₁ := B₁.ker.subtypeL.comp e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have decompose (i : Idx) : moved (u i) = ∑ k, A i k • lift₁ (u k) := by
    have h := congrArg lift₁ (u.sum_repr (changeFrame (u i))).symm
    have back : lift₁ (changeFrame (u i)) = moved (u i) :=
      congrArg (fun v : B₁.ker => (v : H)) (e₁.symm_apply_apply (inner (u i)))
    rw [back,map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_smul]
    have hAK : A i k = (u.repr (changeFrame (u i))) k := rfl
    rw [hAK]
  have identity (l : Idx) : β l = ∑ k, (1 : Matrix Idx Idx ℝ) k l • β k := by
    simp [Matrix.one_apply]
  have det := nativeRegisteredPencilMatrix_change tensor β β (fun k => lift₁ (u k))
    (fun k => moved (u k)) A 1 decompose identity ξ₁
  let z := (nativeRegisteredPencilMatrix tensor β (fun i => lift (u i)) ξ₀).det
  let x := (nativeRegisteredPencilMatrix tensor β (fun i => lift₁ (u i)) ξ₁).det
  let m := (nativeRegisteredPencilMatrix tensor β (fun i => moved (u i)) ξ₁).det
  have mx : |m| ≤ V*|x| := by
    change |(nativeRegisteredPencilMatrix tensor β (fun i => moved (u i)) ξ₁).det| ≤ _
    rw [det,Matrix.det_one,mul_one,abs_mul]
    exact mul_le_mul_of_nonneg_right factor (abs_nonneg _)
  have shift := lip lift moved ξ₀ ξ₁ (one.trans (by norm_num)) two hz hx
  have same : lift-moved = error := by dsimp only [moved]; abel
  rw [same] at shift
  have dd : |z-m| ≤ D₀*(‖inv‖*‖B₁-B₀‖+‖ξ₀-ξ₁‖) :=
    shift.trans (mul_le_mul_of_nonneg_left (add_le_add err le_rfl) (zero_le_one.trans hD))
  simp only [materialGridCenterMatrix_registered]
  change |z| ≤ fee * (|x| + ‖inv‖*‖B₁-B₀‖ + ‖ξ₀-ξ₁‖)
  calc
    |z| ≤ |z-m| + |m| := by simpa only [sub_add_cancel] using abs_add_le (z-m) m
    _ ≤ D₀*(‖inv‖*‖B₁-B₀‖+‖ξ₀-ξ₁‖)+V*|x| := add_le_add dd mx
    _ ≤ fee*(‖inv‖*‖B₁-B₀‖+‖ξ₀-ξ₁‖)+fee*|x| :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = _ := by ring

/-- Move a registered determinant from the common sheet point to a cell center in the
same observing chart. The weighted first derivative is spent over their actual
distance. The target kernel uses its own isometric coordinates and the measured
right inverse of exactly the target row. -/
theorem material_grid_det_on_measured_ball
    {H : Type} {F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] (tensor : H ≃ₗ[ℝ] SymmetricSquare Model)
    (β : Module.Basis Idx ℝ (StrongDual ℝ Model)) (u : Module.Basis Idx ℝ F) (cap : ℝ) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ (h : ℕ) (map₀ : M → CriticalEmbedding.E (criticalDim n))
      (ob : OpenPartialHomeomorph M Model) (σ : ℝ) (N₀ : NormalMeanChart H h map₀ ob σ),
      N₀.stress = tensor →
      ∀ (y z : Model) (s : ℝ), 0 ≤ s → z ∈ Metric.closedBall y s → Metric.closedBall y s ⊆ N₀.domain →
      ∀ (w : {t : ℝ // 0 < t}) (R K : ℝ), WeightedJetBound 1 w (Metric.closedBall y s) N₀.row R →
        FullMetricRowJetPrice (N₀.metric z) 0 K (N₀.row z) →
      let motion := K * ((R / (w : ℝ)) * ‖z-y‖)
      motion ≤ 1 → ∀ (e₀ : (N₀.row y).ker ≃ₗᵢ[ℝ] F) (e₁ : (N₀.row z).ker ≃ₗᵢ[ℝ] F)
        (ξ₀ ξ₁ : StrongDual ℝ Model), ‖ξ₀‖ ≤ cap → ‖ξ₁‖ ≤ cap → ∀ Δ : ℝ,
        fee * (2*Δ + motion + ‖ξ₀-ξ₁‖) ≤ |(materialGridCenterMatrix N₀.stress β u (N₀.row y) e₀ ξ₀).det| →
        2*Δ ≤ |(materialGridCenterMatrix N₀.stress β u (N₀.row z) e₁ ξ₁).det| := by
  /- The determinant cost only uses the two fixed coordinate spaces and bases;
  apply the row argument in that ambient space, independently of the output dimension. -/
  obtain ⟨D₀,hD,lip⟩ := material_pencil_det_lipschitz tensor β u cap
  obtain ⟨V,hV,coord⟩ := material_registered_basis_det_price u 2
  refine ⟨max D₀ V,hD.trans (le_max_left _ _),?_⟩
  intro h map₀ ob σ N₀ stress y z s hs hz inside w R K row right motion small e₀ e₁ ξ₀ ξ₁ p₀ p₁ Δ gap
  let inv := metricRowRightInverse (N₀.metric z) (N₀.row z)
  have hK : 0 ≤ K := (norm_nonneg inv).trans right.2.2.1
  have derivative (p : Model) (hp : p ∈ Metric.closedBall y s) : ‖fderiv ℝ N₀.row p‖ ≤ R / (w : ℝ) := by
    apply (le_div_iff₀ w.property).mpr
    simpa only [pow_one,norm_iteratedFDeriv_one,mul_comm] using row.2 1 le_rfl p hp
  have drift := (convex_closedBall y s).norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (N₀.rowSmooth.contDiffAt (N₀.openDomain.mem_nhds (inside hp))).differentiableAt (by simp))
    derivative (Metric.mem_closedBall_self hs) hz
  have moved : ‖inv‖*‖N₀.row z - N₀.row y‖ ≤ motion :=
    mul_le_mul right.2.2.1 drift (norm_nonneg _) hK
  have upper := material_pencil_det_at_two_rows tensor β u cap D₀ V hD lip coord
    (N₀.row y) (N₀.row z) inv right.2.1 e₀ e₁ ξ₀ ξ₁ p₀ p₁ (moved.trans small)
  rw [stress] at gap ⊢
  have feePos : 0 < max D₀ V := zero_lt_one.trans_le (hD.trans (le_max_left _ _))
  by_contra! fails
  have bad : |(materialGridCenterMatrix tensor β u (N₀.row z) e₁ ξ₁).det| +
      ‖inv‖ * ‖N₀.row z - N₀.row y‖ + ‖ξ₀-ξ₁‖ < 2*Δ + motion + ‖ξ₀-ξ₁‖ := by
    linarith only [fails,moved]
  exact (not_lt_of_ge (gap.trans upper)) (mul_lt_mul_of_pos_left bad feePos)


/-- An owner-chart test at the registered reference point pays the final grid
center in the observer chart. The atlas factor and the row perturbation factor
are fixed together before the native scale, row fields, nodes and gap. -/
theorem material_grid_det_from_registered_reference
    {H : Type} {F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx L₁ : Type*} [Fintype Idx] [DecidableEq Idx] [Fintype L₁]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (β : Module.Basis Idx ℝ (StrongDual ℝ Model))
    (u : Module.Basis Idx ℝ F) (atlas : BufferedScalarAtlas L₁ n M) (windows : MixedPriceGeometry atlas) (cap : ℝ) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ (c : L₁ → Model) (s : {t : ℝ // 0 < t}), (s : ℝ) ≤ 1 →
      ∀ (o i : L₁), let ob := atlas.nativeCharts c s o
      let own := atlas.nativeCharts c s i
      let f : Model → Model := (own : M → Model) ∘ (ob.symm : Model → M)
      ∀ y ∈ atlas.observationSet c s o, ob.symm y ∈ windows.window i →
      ∀ (map₀ : M → CriticalEmbedding.E (criticalDim n)), ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ map₀ →
      ∀ (h : ℕ) (σ : ℝ) (N₀ : NormalMeanChart H h map₀ ob σ) (C : NormalMeanChart H h map₀ own σ),
      N₀.stress = tensor → C.stress = tensor → f y ∈ C.domain →
      finrank ℝ (CriticalEmbedding.E (criticalDim n)) = finrank ℝ Model + finrank ℝ (CriticalEmbedding.E h) →
      Injective (fderiv ℝ (map₀ ∘ (own.symm : Model → M)) (f y)) →
      ∀ (z : Model) (a : ℝ), 0 ≤ a → z ∈ Metric.closedBall y a → Metric.closedBall y a ⊆ N₀.domain →
      ∀ (w : {t : ℝ // 0 < t}) (R K : ℝ), WeightedJetBound 1 w (Metric.closedBall y a) N₀.row R →
        FullMetricRowJetPrice (N₀.metric z) 0 K (N₀.row z) →
      let motion := K * ((R / (w : ℝ)) * ‖z-y‖)
      motion ≤ 1 → ∀ (eOwn : (C.row (f y)).ker ≃ₗᵢ[ℝ] F)
        (eRef : (N₀.row y).ker ≃ₗᵢ[ℝ] F) (eGrid : (N₀.row z).ker ≃ₗᵢ[ℝ] F)
        (ξ ξGrid : StrongDual ℝ Model), let ξRef := ξ.comp (fderiv ℝ f y)
      ‖ξRef‖ ≤ cap → ‖ξGrid‖ ≤ cap → ∀ Δ : ℝ,
      fee*(2*Δ + motion + ‖ξRef-ξGrid‖) ≤ |(materialGridCenterMatrix tensor β u (C.row (f y)) eOwn ξ).det| →
      2*Δ ≤ |(materialGridCenterMatrix tensor β u (N₀.row z) eGrid ξGrid).det| := by
  obtain ⟨A,ha,atlasPrice⟩ := material_grid_det_in_purchased_atlas tensor β u atlas windows
  obtain ⟨B,hb,ballPrice⟩ := material_grid_det_on_measured_ball (M := M) tensor β u cap
  have apos : 0 < A := zero_lt_one.trans_le ha
  refine ⟨A*B,ha.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb apos.le),?_⟩
  intro c s small o i ob own f y seen visit map₀ reg h σ N₀ C stress stressC inC dim imm z a nn
    inBall inDomain w R K row right motion fits eOwn eRef eGrid ξ ξGrid ξRef cap₀ cap₁ Δ gap
  have center := inDomain (Metric.mem_closedBall_self nn)
  have compare := atlasPrice c s small o i y seen visit map₀ reg h σ N₀ C stress stressC center inC dim imm
    eOwn eRef ξ
  have target := ballPrice h map₀ ob σ N₀ stress y z a nn inBall inDomain w R K row right fits
    eRef eGrid ξRef ξGrid cap₀ cap₁ Δ
  rw [stress] at target
  apply target
  by_contra! less
  have wrong := mul_lt_mul_of_pos_left less apos
  rw [←mul_assoc] at wrong
  exact (not_lt_of_ge (gap.trans compare)) wrong


/-- Move a determinant inside the purchased material chart and then read it at
the grid center in the actual transported frame. The middle frame is constructed
from the two surjective rows of the same normal chart. -/
theorem purchased_grid_det_from_owner_reference
    {H : Type} {F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (dual : Module.Basis Idx ℝ (StrongDual ℝ Model))
    (basis : Module.Basis Idx ℝ F) (atlasBound cap : ℝ) :
    ∃ chartFee : ℝ, 1 ≤ chartFee ∧ ∃ rowFee : ℝ, 1 ≤ rowFee ∧
    ∀ (map₀ : M → Target), ContMDiff IM 𝓘(ℝ,Target) ∞ map₀ →
      ∀ (ob own : OpenPartialHomeomorph M Model), ob ∈ IsManifold.maximalAtlas IM ∞ M →
        own ∈ IsManifold.maximalAtlas IM ∞ M → ∀ (h : ℕ) (σ : ℝ) (N : NormalMeanChart H h map₀ own σ),
        N.stress = tensor → ∀ (met : H ≃L[ℝ] StrongDual ℝ H) (J : ℕ) (room : Set Model)
          (t R K : ℝ), 0 < t → PurchasedNormalRowBounds N met J room t R K →
        ∀ (v : Model) (rad : ℝ), Metric.closedBall v rad ⊆ room → Metric.closedBall v rad ⊆ N.domain →
        ∀ y ∈ Metric.closedBall v rad, ∀ z ∈ ob.target, ob.symm z ∈ own.source →
        let back : Model → Model := (own : M → Model) ∘ (ob.symm : Model → M)
        let inv : Model → Model := (ob : M → Model) ∘ (own.symm : Model → M)
        let row := physicalMaterialShapeRow tensor σ (map₀ ∘ (ob.symm : Model → M)) (N.frame ∘ back)
          (fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z
        back z ∈ Metric.closedBall v rad → ‖fderiv ℝ back z‖ ≤ atlasBound →
          ‖fderiv ℝ inv (back z)‖ ≤ atlasBound →
        let motion := K*(R*‖back z-y‖)
        motion ≤ 1 → ∀ (oldBasis : (N.row y).ker ≃ₗᵢ[ℝ] F) (gridBasis : row.ker ≃ₗᵢ[ℝ] F)
          (ξ η : StrongDual ℝ Model), ‖ξ‖ ≤ cap → ‖η‖ ≤ cap → ∀ Δ : ℝ,
        rowFee*(chartFee*(2*Δ) + motion + ‖ξ-η‖) ≤
          |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis ξ).det| →
        2*Δ ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis (η.comp (fderiv ℝ back z))).det| := by
  obtain ⟨A,hA,chart⟩ := material_registered_kernel_det_price tensor tensor dual basis atlasBound
  obtain ⟨B,hB,lip⟩ := material_pencil_det_lipschitz tensor dual basis cap
  obtain ⟨V,_,coord⟩ := material_registered_basis_det_price basis 2
  obtain ⟨_,_,same⟩ := measured_row_in_observer_chart (M:=M) tensor atlasBound
  let fee := max B V
  have feePositive : 0 < fee := zero_lt_one.trans_le (hB.trans (le_max_left _ _))
  refine ⟨A,hA,fee,hB.trans (le_max_left _ _),?_⟩
  intro map₀ sm ob own hOb hOwn h σ N ht met J room t R K positive prices v rad within inside
    y hy z hz source back inv row hz' forward backward motion small oldBasis gridBasis ξ η hξ hη Δ gap
  let atY := N.row y
  let atZ := N.row (back z)
  let middle : atZ.ker ≃ₗᵢ[ℝ] F := (physicalKernelEuclideanRead atZ (N.onto _ (inside hz'))).trans
    ((physicalKernelEuclideanRead atY (N.onto _ (inside hy))).symm.trans oldBasis)
  have rows := prices.unweighted_first positive within
  have derivative (b : Model) (hb : b ∈ Metric.closedBall v rad) : ‖fderiv ℝ N.row b‖ ≤ R := by
    simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using rows.2 1 le_rfl b hb
  have drift := (convex_closedBall v rad).norm_image_sub_le_of_norm_fderiv_le
    (fun b hb ↦ (N.rowSmooth.contDiffAt (N.openDomain.mem_nhds (inside hb))).differentiableAt (by simp))
    derivative hy hz'
  let sec := metricRowRightInverse met atZ
  obtain ⟨right,sectionBound⟩ := prices.section_at (within hz')
  have hK : 0 ≤ K := (norm_nonneg sec).trans sectionBound
  have move : ‖sec‖*‖atZ-atY‖ ≤ motion := mul_le_mul sectionBound drift (norm_nonneg _) hK
  have owner := material_pencil_det_at_two_rows tensor dual basis cap B V hB lip coord
    atY atZ sec right oldBasis middle ξ η hξ hη (move.trans small)
  have common := (same map₀ sm ob own hOb hOwn σ N ht z hz source (inside hz')).1
  have cancel := material_chart_jacobian_right_inverse ob own hOb hOwn z hz source
  have stress := measured_stress_chart_right_inverse tensor tensor _ _ cancel
  have transfer (Q : H) (hQ : Q ∈ atZ.ker) :
      meanObserverStressMap tensor tensor (fderiv ℝ inv (back z)) Q ∈ row.ker := by
    change row _ = 0
    dsimp only [row, back]
    rw [common,ContinuousLinearMap.comp_apply,stress]
    exact hQ
  have measured := chart (fderiv ℝ back z) (fderiv ℝ inv (back z)) cancel forward backward
    atZ.ker row.ker middle gridBasis transfer η
  have identified : |(materialGridCenterMatrix tensor dual basis atZ middle η).det| ≤
      A*|(materialGridCenterMatrix tensor dual basis row gridBasis (η.comp (fderiv ℝ back z))).det| := by
    simpa only [materialGridCenterMatrix_registered] using measured
  by_contra! fails
  have first := lt_of_le_of_lt identified (mul_lt_mul_of_pos_left fails (zero_lt_one.trans_le hA))
  have strict : |(materialGridCenterMatrix tensor dual basis atZ middle η).det| +
      ‖sec‖*‖atZ-atY‖ + ‖ξ-η‖ < A*(2*Δ) + motion + ‖ξ-η‖ := by
    linarith only [first,move]
  exact (not_lt_of_ge (gap.trans owner)) (mul_lt_mul_of_pos_left strict feePositive)


/-- The center recorded by this source register is the original lattice point
in its selected compact room, independently of the angle at that site. -/
theorem ReachedGaussianPartition.charged_grid_phase_center_mem (order : ℕ) (step : {s:ℝ//0<s}) (d : ℝ)
    (atoms : ∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let Layout := Σq:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms q.1 q.2).count
    ∀ a:Fin (Fintype.card Layout),
      let i:=E₀.chargedGridRoom R order step atoms a
      (E₀.chargedGridPhaseData R order step d atoms a).2.1 ∈
        Metric.closedBall (R i.val).center (E₀.width i.val) := by
  classical
  intro Layout a i
  let key := (Fintype.equivFin Layout).symm a
  let label := key.1.2
  let pick := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm label
  exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp pick.2.property


/-- At an occupied cell, use the original lattice center of a selected
letter as its fixed material reference. Its compact cutoff and the palette
diameter pay the full movement to the actual physical cell center. -/
theorem ReachedGaussianPartition.charged_grid_det_from_first_center [DecidableEq L]
    {F₁ Idx:Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [Fintype Idx] [DecidableEq Idx]
    (dual:Module.Basis Idx ℝ (StrongDual ℝ Model)) (basis:Module.Basis Idx ℝ F₁) (cap:ℝ) :
    ∃ chartFee:ℝ, 1≤chartFee ∧ ∃ rowFee:ℝ, 1≤rowFee ∧
    ∀ {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (ph:(ℕ⊕ℕ)→M→ℝ) (wv:(ℕ⊕ℕ)→ℝ)
      (cover:MixedPrimaryCover (site.withMaterialPhases ph wv) U) (src:Fin U.weight.count→FixedGaussianMaterial site)
      (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels),
      E₀.ChargedBufferedLayout R cover src geometry room →
    ∀ (w:{s:ℝ//0<s}), E₀.PhysicalBumps R w → (∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val) →
    ∀ (δ A:ℝ), 1≤A → ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A →
      (∀o:L,tsupport (site.atlas.part o)⊆site.window o) →
    ∀ (origins:L→Model) (b:{s:ℝ//0<s}) (o:L) (idx:Fin n→ℤ),
      let diameter:=(2*(n+1:ℝ))*(b:ℝ)
      (site.scale:ℝ)*diameter≤δ → A*diameter≤4*(w:ℝ) →
    ∀ (a:Fin U.weight.count), (∃z∈nativeGridPaletteWindow site origins b o idx,
      (site.chart o).symm z∈(site.chart (cover.source a)).symm '' cover.body a) →
      (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
      2*materialGridRadius n b≤site.atlas.radius →
      let i:=room a
      let own:=site.chart (owner i.val)
      let obs:=site.chart o
      let back:Model→Model:=(own:M→Model) ∘ (obs.symm:Model→M)
      let N:=(R i.val).normal
      let y:=(src a).center
      let z:=nativeGridCenter (origins o) b idx
      let row:=physicalMaterialShapeRow tensor site.slope (site.G ∘ (obs.symm:Model→M)) (N.frame ∘ back)
        (fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) z
      y∈Metric.closedBall (R i.val).center (E₀.width i.val) →
    ∀ (cut t R₀ K:ℝ) (J:ℕ), cover.body a⊆Metric.closedBall y cut → 0<t →
      PurchasedNormalRowBounds N metric J (R i.val).packet.window t R₀ K →
      let motion:=K*(R₀*(A*diameter+cut))
      motion≤1 → ∀ (oldBasis:(N.row y).ker ≃ₗᵢ[ℝ] F₁) (gridBasis:row.ker ≃ₗᵢ[ℝ] F₁)
        (ξ η:StrongDual ℝ Model), ‖ξ‖≤cap → ‖η‖≤cap → ∀ Δ:ℝ,
      rowFee*(chartFee*(2*Δ)+motion+‖ξ-η‖) ≤
        |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis ξ).det| →
      2*Δ ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis (η.comp (fderiv ℝ back z))).det| := by
  let windows:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
  obtain ⟨A₀,_,transitions⟩:=measured_grid_transition_jets site.atlas windows 0
  obtain ⟨U₀,hU,V₀,hV,transfer⟩:=purchased_grid_det_from_owner_reference (M:=M) tensor dual basis A₀ cap
  refine ⟨U₀,hU,V₀,hV,?_⟩
  intro U ph wv cover src geometry room layout w bumps wide δ A hA compare carried origins b o idx diameter
    collar mesh a hit occupied seen i own obs back N y z row start cut t R₀ K J body ht prices motion small
    oldBasis gridBasis ξ η cap₁ cap₂ Δ gap
  have resident:z∈Metric.closedBall z (materialGridRadius n b):=Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  obtain ⟨source,srcBody,_⟩:=E₀.charged_buffered_closed_ball_letter R ph wv cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit occupied seen z resident
  obtain ⟨sourceEq,bodyEq,_⟩:=layout.2 a
  have inChart:obs.symm z∈own.source:=by simpa only [FixedGaussianMaterial.chart,sourceEq,own,i] using source
  have finish:back z∈Metric.closedBall (R i.val).center (E₀.width i.val):=by
    simpa only [bodyEq,FixedGaussianMaterial.chart,sourceEq,back,own,i,Function.comp_apply] using srcBody
  let interior:=(R i.val).packet.window
  have roomIn:Metric.closedBall (R i.val).center (E₀.width i.val)⊆interior:=fun q hq ↦
    (R i.val).subset (((E₀.buffer i.val).2 hq).1)
  have domain:interior⊆N.domain:=(R i.val).packet.inDomain
  have distance:=E₀.charged_buffered_closed_ball_lattice_distance R ph wv cover src geometry room layout
    w bumps wide δ A hA compare carried origins b o idx collar mesh a hit occupied seen z resident cut body
  have bounded:‖back z-y‖≤A*diameter+cut:=by
    simpa only [FixedGaussianMaterial.chart,sourceEq,back,own,i,y,dist_eq_norm,Function.comp_apply] using distance
  have visit:obs.symm z∈site.window (owner i.val):=by
    have temp:= (interior_subset ((R i.val).source (subset_closure (((E₀.buffer i.val).2 finish).1)))).2
    simpa only [Set.mem_preimage,back,own,Function.comp_apply,own.left_inv inChart] using temp
  have visible:z∈site.obs o:=physicalGrid_closedBall_observed site origins b o idx occupied seen resident
  have target:z∈obs.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ visible
  have trans:=transitions site.center site.scale site.smallScale o (owner i.val) z visible target visit
  have forward:‖fderiv ℝ back z‖≤A₀:=by
    simpa only [norm_iteratedFDeriv_one,pow_one] using trans.1 1 le_rfl (by decide)
  have smooth:ContMDiff IM 𝓘(ℝ,Target) ∞ site.G:=
    (show ContDiff ℝ ∞ (fun u:Target=>(site.scale:ℝ)⁻¹ • u) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  let Nd:=E₀.collarEquation R i
  have roomInActive:Metric.closedBall (R i.val).center (E₀.width i.val)⊆Nd.domain:=
    fun q hq => ((E₀.buffer i.val).2 hq).1
  have lower:0≤R₀:=(prices.unweighted_first ht roomIn).1
  have kNN:0≤K:=(norm_nonneg _).trans (prices.section_at (roomIn finish)).2
  have move:K*(R₀*‖back z-y‖)≤motion:=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bounded lower) kNN
  have read:=transfer site.G smooth obs own (original_mixed_chart_maximal (site:=site) o)
    (original_mixed_chart_maximal (site:=site) (owner i.val)) h site.slope Nd (R i.val).tensor_eq metric
    J _ t R₀ K ht prices (R i.val).center (E₀.width i.val) roomIn roomInActive
    y start z target inChart finish forward trans.2 (move.trans small) oldBasis gridBasis ξ η cap₁ cap₂ Δ
  apply read
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl move) le_rfl) (zero_le_one.trans hV)).trans gap

end FixedSiteMomentPacket
end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
