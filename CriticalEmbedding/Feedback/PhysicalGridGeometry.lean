import CriticalEmbedding.Feedback.AngularCost
import CriticalEmbedding.Feedback.ReturnGeometry

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

private theorem registered_center_chart_prices {L₁ : Type*} [Fintype L₁]
    (atlas : BufferedScalarAtlas L₁ n M) (windows : MixedPriceGeometry atlas) (J : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (c : L₁→Model) (s : {t:ℝ // 0<t}), (s:ℝ)≤1 →
      ∀ o i, let ob := atlas.nativeCharts c s o
      let own := atlas.nativeCharts c s i
      let back := (own:M→Model) ∘ (ob.symm:Model→M)
      let inv := (ob:M→Model) ∘ (own.symm:Model→M)
      ∀ z ∈ atlas.observationSet c s o, z∈ob.target → ob.symm z ∈ windows.window i →
        (∀ k,1≤k → k≤max 2 (J+1) → ‖iteratedFDeriv ℝ k back z‖ ≤ A^k) ∧
        ‖fderiv ℝ inv (back z)‖ ≤ A := by
  let cores (i:L₁) := atlas.observationBody i ∪ windows.window i
  have compact (i:L₁) : IsCompact (cores i) :=
    (atlas.compact_observationBody i).union (windows.closed i).isCompact
  have inside (i:L₁) : cores i ⊆ (atlas.chart i).source :=
    union_subset (atlas.observationBody_subset_source i) (windows.inside i)
  obtain ⟨A,one,jets⟩ := compact_material_native_transition_price atlas.chart atlas.smoothChart
    cores compact inside (max 2 (J+1))
  refine ⟨A,one,?_⟩
  intro c s small o i ob own back inv z seen target visit
  have nativeCut : c o+(s:ℝ) • z ∈ tsupport (atlas.cutoff o) := by
    change z ∈ tsupport (atlas.nativeCutoffs c s o) at seen
    rwa [nativeOuterCutoff_tsupport] at seen
  have observed : ob.symm z ∈ atlas.observationBody o := ⟨_,nativeCut,rfl⟩
  have ownerSource : ob.symm z ∈ own.source := windows.inside i visit
  have rootPoint : own.symm (back z) = ob.symm z := own.left_inv ownerSource
  have commonO : ob.symm z ∈ cores o := Or.inl observed
  have commonI : ob.symm z ∈ cores i := Or.inr visit
  refine ⟨fun k hk hJ ↦ jets i o (c i) (c o) s small k hk hJ z target ⟨commonI,commonO⟩,?_⟩
  have reverse := jets o i (c o) (c i) s small 1 le_rfl (by omega) (back z)
    (own.map_source ownerSource) (show own.symm (back z) ∈ cores o ∩ cores i by
      rw [rootPoint]; exact ⟨commonO,commonI⟩)
  simpa only [norm_iteratedFDeriv_one,pow_one] using reverse

theorem registered_center_jacobian_right
    (ob own : OpenPartialHomeomorph M Model)
    (hb : ob ∈ IsManifold.maximalAtlas IM ∞ M) (ho : own ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : Model) (hz : z ∈ ob.target) (hx : ob.symm z ∈ own.source) :
    let f : Model → Model := (own : M → Model) ∘ (ob.symm : Model → M)
    let g : Model → Model := (ob : M → Model) ∘ (own.symm : Model → M)
    (fderiv ℝ f z).comp (fderiv ℝ g (f z)) = ContinuousLinearMap.id ℝ Model := by
  intro f g
  let U := ob.target ∩ (ob.symm : Model → M) ⁻¹' own.source
  let V := own.target ∩ (own.symm : Model → M) ⁻¹' ob.source
  have hU : IsOpen U := ob.isOpen_inter_preimage_symm own.open_source
  have hV : IsOpen V := own.isOpen_inter_preimage_symm ob.open_source
  have inside : f z ∈ V := by
    refine ⟨own.map_source hx,?_⟩
    change own.symm (own (ob.symm z)) ∈ ob.source
    rw [own.left_inv hx]
    exact ob.map_target hz
  have gf : g (f z) = z := by
    change ob (own.symm (own (ob.symm z))) = z
    rw [own.left_inv hx,ob.right_inv hz]
  have smoothF : ContDiffOn ℝ ∞ f U := maximalTransition_contDiffOn ho hb
  have smoothG : ContDiffOn ℝ ∞ g V := maximalTransition_contDiffOn hb ho
  have df := (smoothF.contDiffAt (hU.mem_nhds (show z ∈ U from ⟨hz,hx⟩))).differentiableAt (by simp)
  have dg := (smoothG.contDiffAt (hV.mem_nhds inside)).differentiableAt (by simp)
  have pair : f ∘ g =ᶠ[𝓝 (f z)] id := by
    filter_upwards [hV.mem_nhds inside] with b h
    change own (ob.symm (ob (own.symm b))) = b
    rw [ob.left_inv h.2,own.right_inv h.1]
  have chain := fderiv_comp (f z) (show DifferentiableAt ℝ f (g (f z)) by simpa only [gf] using df) dg
  rw [gf] at chain
  exact chain.symm.trans (pair.fderiv_eq.trans (by simp only [fderiv_id]))


/-- Pull the measured covector back to the owner for the determinant test.
The matrix is then read at the exact observed covector. There is no further
charge against the spectral fraction of the kernel. -/
private theorem registered_center_pull
    (ob own : OpenPartialHomeomorph M Model)
    (hb : ob ∈ IsManifold.maximalAtlas IM ∞ M) (ho : own ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : Model) (hz : z ∈ ob.target) (hx : ob.symm z ∈ own.source)
    (nominal frozen : StrongDual ℝ Model) (B «D» : ℝ) :
    let back := (own : M → Model) ∘ (ob.symm : Model → M)
    let inv := (ob : M → Model) ∘ (own.symm : Model → M)
    let J := fderiv ℝ back z
    let I₀ := fderiv ℝ inv (back z)
    let η := nominal.comp I₀
    ‖I₀‖ ≤ B → ‖frozen.comp J - nominal‖ ≤ «D» →
    η.comp J = nominal ∧ ‖frozen-η‖ ≤ «D»*B ∧ ‖η‖ ≤ ‖nominal‖*B := by
  intro back inv J I₀ η hI err
  have gf : inv (back z) = z := by
    change ob (own.symm (own (ob.symm z))) = z
    rw [own.left_inv hx,ob.right_inv hz]
  have source : own.symm (back z) ∈ ob.source := by
    change own.symm (own (ob.symm z)) ∈ ob.source
    rw [own.left_inv hx]
    exact ob.map_target hz
  have left : I₀.comp J = ContinuousLinearMap.id ℝ Model := by
    have rev := registered_center_jacobian_right own ob ho hb (back z) (own.map_source hx) source
    change (fderiv ℝ inv (back z)).comp (fderiv ℝ back (inv (back z))) = _ at rev
    rw [gf] at rev
    exact rev
  have right : J.comp I₀ = ContinuousLinearMap.id ℝ Model :=
    registered_center_jacobian_right ob own hb ho z hz hx
  refine ⟨?_,?_,(nominal.opNorm_comp_le I₀).trans (mul_le_mul_of_nonneg_left hI (norm_nonneg _))⟩
  · change nominal.comp (I₀.comp J) = nominal
    rw [left,ContinuousLinearMap.comp_id]
  · have read : frozen - η = (frozen.comp J - nominal).comp I₀ := by
      apply ContinuousLinearMap.ext
      intro u
      change frozen u - nominal (I₀ u) = frozen ((J.comp I₀) u) - nominal (I₀ u)
      simp only [right,ContinuousLinearMap.id_apply]
    rw [read]
    exact ((frozen.comp J - nominal).opNorm_comp_le I₀).trans
      (mul_le_mul err hI (norm_nonneg _) ((norm_nonneg _).trans err))

/-- On an occupied cell the charged letter chooses the physical room and
the correction-order table supplies the derivatives of the actual divided
map. The observer domain contains the entire closed cell ball. -/
theorem charged_physical_grid_geometry_higher
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (atlas : BufferedScalarAtlas L₁ n M) (windows : MixedPriceGeometry atlas) (J : ℕ) :
    ∃ A : ℝ, 1≤A ∧ ∃ P₀ : ℝ, 0≤P₀ ∧
    ∀ (c:L₁→Model) (s:{u:ℝ // 0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
      (stage:ℕ) (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
      (μ L₀ α₀ low:ℝ) (hμ:0<μ) (one:μ≤1) (hα:0<α₀) (fine:ℝ) (hn:0≤fine)
      (hf:2*fine≤blockExponent stage/4096) (state:PhysicalIterationState (n:=n) (M:=M)),
      ∀ Dsrc : ℕ, J ≤ Dsrc → PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage Dsrc state →
      ∀ (ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
      let site := physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
        stage fine hn hf state ph wv
      ∀ (h:ℕ) (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
        (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
        (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
        (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
        (phase:(ℕ⊕ℕ)→M→ℝ) (wave:(ℕ⊕ℕ)→ℝ) (cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U)
        (src:Fin U.weight.count→FixedGaussianMaterial site) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
        (room:Fin U.weight.count→↥E₀.labels), E₀.ChargedBufferedLayout R cover src geometry room →
      ∀ (w:{u:ℝ // 0<u}), E₀.PhysicalBumps R w → (∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val) →
      ∀ (δ B:ℝ), 1≤B → ChargedAtlasComparisonNear atlas windows δ B →
      (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →
      ∀ (origins:L₁→Model) (b:{u:ℝ // 0<u}) (o:L₁) (idx:Fin n→ℤ),
      (s:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ → B*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ) →
      ∀ (a:Fin U.weight.count), (∃y∈nativeGridPaletteWindow site origins b o idx,
        (site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a) →
      (physicalGridSourceBody atlas c s origins b o idx).Nonempty → 2*materialGridRadius n b≤atlas.radius →
      let i:=room a
      let ob:=site.chart o
      let back:Model→Model:=(site.chart (owner i.val):M→Model) ∘ (ob.symm:Model→M)
      let Z:=Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
      let N:=(R i.val).normal
      let Fc:=site.G ∘ (ob.symm:Model→M)
      let frame:=N.frame ∘ back
      let identity:=fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
      ∀ (t R₀ K:ℝ), 0<t → PurchasedNormalRowBounds N metric J (R i.val).packet.window t R₀ K →
      ∀ (v:{u:ℝ // 0<u}) (ell Δ:ℝ), (v:ℝ)≤1 → (v:ℝ)≤2*t → 0≤ell → ell≤v →
      ell/(v:ℝ)≤Δ → ell≤state.width*state.amplitude^(blocks stage).ε →
      let cost:=fun j : ℕ ↦ ∑l:Fin h, materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*R₀)
      ∃ O:Set Model, IsOpen O ∧ Z⊆O ∧ O⊆ob.target ∧ MapsTo back O (R i.val).active ∧
        (∀z∈O,physicalMaterialShapeRow tensor site.slope Fc frame identity z =
          (N.row (back z)).comp (meanObserverStressMap tensor tensor (fderiv ℝ back z))) ∧
        (∀z∈Z,(∑l:Fin h,‖iteratedFDeriv ℝ 1
          (normalizedNormalShapeRow site.slope Fc (physicalShapeColumns frame identity l)) z‖)≤cost 1) ∧
        PhysicalSourceRowGeometry tensor site.slope Fc frame identity O Z ell Δ J (α₀^2) (max L₀ 1)
          (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) 1 := by
  obtain ⟨A,hA,P₀,hP,paid⟩:=purchased_normal_grid_geometry tensor atlas windows J
  refine ⟨A,hA,P₀,hP,?_⟩
  intro c s small blocks stage g₁ F regular μ L₀ α₀ low hμ one hα fine hn hf state Dsrc fitsOrder source ph wv site
    h owner H laws bodies r R E₀ U phase wave cover src geometry room layout w bumps wide δ B hB
    compare carried origins b o idx collar mesh a hit occupied observation i ob back Z N Fc frame identity
    t R₀ K ht prices v ell Δ hv flight he within gain smoothing cost
  obtain ⟨V,op,ent,overlap,active,packet,_,visit⟩:=E₀.charged_buffered_grid_material_domain R
    phase wave cover src geometry room layout w bumps wide δ B hB compare carried
    origins b o idx collar mesh a hit occupied observation
  have seen:Z⊆site.obs o:=physicalGrid_closedBall_observed site origins b o idx occupied observation
  have mapPrice:=source.carrier_map_prices small hα o Z Z Subset.rfl seen ell he smoothing
  change ContDiffOn ℝ ∞ Fc Z ∧ (∀z∈Z,Injective (fderiv ℝ Fc z)) ∧
    (∀z∈Z,∀u:Model,α₀^2*‖u‖^2≤‖fderiv ℝ Fc z u‖^2) ∧
    (∀k≤Dsrc,∀z∈Z,ell^k*‖iteratedFDeriv ℝ (k+1) Fc z‖≤max L₀ 1) at mapPrice
  have reg:ContMDiff IM 𝓘(ℝ,Target) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun u:Target=>(site.scale:ℝ)⁻¹ • u) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  let Nd:=E₀.collarEquation R i
  have costs:PurchasedNormalRowBounds Nd metric J (R i.val).packet.window t R₀ K:=prices
  have eqm (z:Model) (_:z∈Z):Nd.metric (back z)=metric :=
    congrFun (R i.val).metric_eq (back z)
  obtain ⟨O,openO,whole,sub,row,slope,full⟩:=paid c s small o (owner i.val) site.G reg site.slope h Nd
    metric (R i.val).tensor_eq (R i.val).packet.window V Z t R₀ K ht costs op ent overlap
    (fun _ hz ↦ active hz) (fun _ hz ↦ packet (ent hz)) eqm seen visit v ell Δ α₀ (max L₀ 1)
    hv flight he within gain hα mapPrice.2.2.1 (fun k hk => mapPrice.2.2.2 k (hk.trans fitsOrder))
  exact ⟨O,openO,whole,sub.trans (overlap.trans inter_subset_left),fun _ hz ↦ active (sub hz),row,slope,full⟩

#print axioms charged_physical_grid_geometry_higher

/-- The early chart and row prices suffice for every occupied cell.
Only the original owner pencil is tested. The chosen two-band determinant,
the kernel coordinates and the carrier on the closed grid ball are outputs. -/
theorem registered_grid_carrier_from_owner_higher
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (J degree h:ℕ) (orderPos:1≤J)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let T:ℝ:=atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    ∃ A:ℝ,1≤A ∧ ∃ P₀:ℝ,0≤P₀ ∧
      let cost:=fun j:ℕ ↦ ∑l:Fin h,materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*R₀)
      let rates:=measuredGridInverseRates α₀ L₀ (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) value T J
      let budget:=measuredGridKernelCosts (cost 1) value T degree
      ∃ gain : ℝ, 0 ≤ gain ∧
      ∀ (stage:ℕ) (par:PhysicalFeedbackParameters n stage) (c:L₁→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
        ∀ Dsrc : ℕ, J ≤ Dsrc → PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage Dsrc state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
        state.amplitude≤originalChargedGridRowCap par C →
        state.amplitude^par.detLoss ≤ (C:ℝ) →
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
            let ξ := chargedObservedFrequency site.chart geometry other obs center
            let nominal := ∑ l ∈ m.support, ((m l:ℝ)*(state.amplitude^x/waves l)) • ξ l
            let y := (src a).center
            ∀ (start : y ∈ Metric.closedBall (R i.val).center (E₀.width i.val)),
            let visible := (R i.val).subset (((E₀.buffer i.val).2 start).1)
            let oldBasis := (R i.val).packet.actualKernelCoordinates y visible
            ∀ (cut : ℝ), cover.body a ⊆ Metric.closedBall y cut →
              K*(R₀*(B*((2*(n+1:ℝ))*(b:ℝ))+cut)) ≤ state.amplitude^par.detLoss →
            ∀ frozen : StrongDual ℝ Model,
              ‖frozen.comp (fderiv ℝ back center) - nominal‖ ≤ state.amplitude^par.detLoss →
              gain*state.amplitude^par.detLoss <
                |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis frozen).det| →
              ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 1 ∧ state.amplitude^par.detLoss = (C:ℝ)*Δ ∧
                materialGridCenterCarrier installed o m x center = Complex.ofRealCLM.comp nominal ∧
                ∃ data : MaterialGridCarrierSource (q:=h) installed tensor dual basis rates budget J o m center
                  (materialGridRadius n b) x Δ, data.nominal = nominal ∧ data.frame = frame ∧
                  data.strength = ident := by
  intro T
  obtain ⟨A,hA,P₀,hP,geo⟩:=charged_physical_grid_geometry_higher tensor metric atlas windows J
  obtain ⟨jac,hjac,transitions⟩ := registered_center_chart_prices atlas windows 0
  let limit := (degree:ℝ)*(value*T)
  let capOwner := limit*jac+jac
  obtain ⟨chartFee,hc,rowFee,hr,transfer⟩ :=
    purchased_grid_det_from_owner_reference (M:=M) tensor dual basis jac capOwner
  let gain := rowFee*(chartFee*(2/(C:ℝ))+1+jac)
  have gainNN : 0 ≤ gain := by
    have cp := C.property
    have jp := zero_lt_one.trans_le hjac
    have rp := zero_lt_one.trans_le hr
    have chp := zero_lt_one.trans_le hc
    unfold gain
    positivity
  refine ⟨A,hA,P₀,hP,?_⟩
  intro cost rates budget
  refine ⟨gain,gainNN,?_⟩
  intro stage par c s small blocks g₁ F regular μ low hμ one state Dsrc fitsOrder source std exp cap floorCap ph wv site owner H
    laws bodies r R E₀ U src other fine later exp₀ waves phase installed cover geometry room layout named bounded
    w width bumps wide δ B hB compare carried origins b o idx collar mesh a hit occupied seen i N obs back
    frame ident center row palette t ht fit prices m admitted x ξ nominal y start visible oldBasis cut bodyRadius
    allowed frozen err separated
  let D₀ := state.amplitude^par.detLoss
  let Δ := D₀/(C:ℝ)
  have reserve : state.amplitude^par.detLoss = (C:ℝ)*Δ := by
    change D₀ = (C:ℝ)*(D₀/(C:ℝ))
    field_simp [C.property.ne']
  have unit : Δ ≤ 1 := (div_le_one C.property).mpr floorCap
  obtain ⟨band,_,coeff⟩:=charged_registered_word_band (e:=exp₀) cover named o (nativeGridPaletteWindow site origins b o idx)
    degree m fine later state.positive state.small.le par.beta_pos.le admitted
  have widthBand (l:ℕ⊕ℕ) (hl:l∈m.support):state.amplitude^x≤waves l:=(coeff l hl).1
  let ell:=Real.sqrt (state.amplitude^x)
  have windows₀:=std.feedback_windows exp par C.property reserve.le band
  have hpΔ:=windows₀.1
  have limits:0<(w:ℝ) ∧ (w:ℝ)≤1 ∧ ell≤w ∧ ell/(w:ℝ)≤Δ/2:=by
    rw [width]
    exact (originalChargedGridRowCap_spec par C).2.2 state.amplitude state.positive cap Δ x reserve.le band
  have leΔ:ell≤Δ:=by
    have first:= (div_le_iff₀ w.property).mp limits.2.2.2
    exact first.trans ((mul_le_of_le_one_right (half_nonneg hpΔ.le) limits.2.1).trans
      (half_le_self hpΔ.le))
  obtain ⟨O,op,entry,domain,_,_,slope,full⟩:=geo c s small blocks stage g₁ F regular μ L₀ α₀ low hμ one
    α₀.property par.β par.beta_pos.le par.fine_width state Dsrc fitsOrder source ph wv h owner H laws bodies r R E₀ U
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
  let own := site.chart (owner i.val)
  let z := center
  let diameter := (2*(n+1:ℝ))*(b:ℝ)
  let motion := K*(R₀*(B*diameter+cut))
  have resident:z∈Metric.closedBall z (materialGridRadius n b):=Metric.mem_closedBall_self (materialGridRadius_pos n b).le
  obtain ⟨inOwner,srcBody,_⟩:=E₀.charged_buffered_closed_ball_letter R phase waves cover src geometry room layout
    w bumps wide δ B hB compare carried origins b o idx collar mesh a hit occupied seen z resident
  obtain ⟨sourceEq,bodyEq,_⟩:=layout.2 a
  have inChart:obs.symm z∈own.source:=by simpa only [FixedGaussianMaterial.chart,sourceEq,own,i] using inOwner
  have finish:back z∈Metric.closedBall (R i.val).center (E₀.width i.val):=by
    simpa only [bodyEq,FixedGaussianMaterial.chart,sourceEq,back,own,i,Function.comp_apply] using srcBody
  let interior:=(R i.val).packet.window
  have roomIn:Metric.closedBall (R i.val).center (E₀.width i.val)⊆interior:=fun q hq ↦
    (R i.val).subset (((E₀.buffer i.val).2 hq).1)
  have packetDomain:interior⊆N.domain:=(R i.val).packet.inDomain
  have distance:=E₀.charged_buffered_closed_ball_lattice_distance R phase waves cover src geometry room layout
    w bumps wide δ B hB compare carried origins b o idx collar mesh a hit occupied seen z resident cut bodyRadius
  have distBound:‖back z-y‖≤B*diameter+cut:=by
    simpa only [FixedGaussianMaterial.chart,sourceEq,back,own,i,y,dist_eq_norm,Function.comp_apply] using distance
  have visit:obs.symm z∈site.window (owner i.val):=by
    have temp:= (interior_subset ((R i.val).source (subset_closure (((E₀.buffer i.val).2 finish).1)))).2
    simpa only [back,own,Function.comp_apply,own.left_inv inChart] using temp
  have observedHere:z∈site.obs o:=physicalGrid_closedBall_observed site origins b o idx occupied seen resident
  have target:z∈obs.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ observedHere
  have trans:=transitions site.center site.scale site.smallScale o (owner i.val) z observedHere target visit
  have forward:‖fderiv ℝ back z‖≤jac:=by
    simpa only [norm_iteratedFDeriv_one,pow_one] using trans.1 1 le_rfl (by decide)
  have smooth:ContMDiff IM 𝓘(ℝ,Target) ∞ site.G:=
    (show ContDiff ℝ ∞ (fun u:Target=>(site.scale:ℝ)⁻¹ • u) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  let Nd:=E₀.collarEquation R i
  have lower:0≤R₀:=(prices.unweighted_first ht roomIn).1
  have kNN:0≤K:=(norm_nonneg _).trans (prices.section_at (roomIn finish)).2
  have move:K*(R₀*‖back z-y‖)≤motion:=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left distBound lower) kNN
  have hOb : obs ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hOwn : own ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center (owner i.val)) site.scale
  let I₀ := fderiv ℝ ((obs:M→Model) ∘ (own.symm:Model→M)) (back z)
  let η := nominal.comp I₀
  have pull := registered_center_pull obs own hOb hOwn z target inChart nominal frozen jac D₀ trans.2 err
  have cancel : η.comp (fderiv ℝ back z) = nominal := pull.1
  have diff : ‖frozen - η‖ ≤ D₀*jac := pull.2.1
  have floorPos:0≤par.detLoss:=by
    dsimp only [PhysicalFeedbackParameters.detLoss]
    exact add_nonneg par.eta_pos.le (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le)
  have dsmall : D₀ ≤ 1 := Real.rpow_le_one state.positive.le state.small.le floorPos
  have jnn := zero_le_one.trans hjac
  have etaCap : ‖η‖ ≤ limit*jac := pull.2.2.trans (mul_le_mul_of_nonneg_right actual.1 jnn)
  have fcap : ‖frozen‖ ≤ capOwner := by
    have bound := diff.trans (mul_le_of_le_one_left jnn dsmall)
    calc
      ‖frozen‖ = ‖η+(frozen-η)‖ := by rw [show η+(frozen-η)=frozen by abel]
      _ ≤ ‖η‖+‖frozen-η‖ := norm_add_le _ _
      _ ≤ capOwner := add_le_add etaCap bound
  have rowOnto : Surjective row := physical.onto center (entry resident)
  let gridBasis : row.ker ≃ₗᵢ[ℝ] Model := (physicalKernelEuclideanRead row rowOnto).trans
    ((physicalKernelEuclideanRead (N.row y) (N.onto _ (packetDomain (roomIn start)))).symm.trans oldBasis)
  have charge : rowFee*(chartFee*(2*Δ)+K*(R₀*‖back z-y‖)+‖frozen-η‖) ≤
      |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis frozen).det| := by
    refine le_trans ?_ separated.le
    calc
      _ ≤ rowFee*(chartFee*(2*Δ)+D₀+D₀*jac) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (move.trans allowed)) diff) (zero_le_one.trans hr)
      _ = gain*D₀ := by
        unfold gain Δ
        ring
  have gridDet : 2*Δ ≤ |(materialGridCenterMatrix tensor dual basis row gridBasis
      (η.comp (fderiv ℝ back z))).det| :=
    transfer site.G smooth obs own hOb hOwn h site.slope Nd (R i.val).tensor_eq metric
      J _ t R₀ K ht prices (R i.val).center (E₀.width i.val) roomIn (roomIn.trans packetDomain)
      y start z target inChart finish forward trans.2 (move.trans (allowed.trans dsmall)) oldBasis gridBasis frozen η fcap
      (etaCap.trans (le_add_of_nonneg_right jnn)) Δ charge
  rw [cancel] at gridDet
  have close : ‖nominal-nominal‖ ≤ (budget.spectralFraction tensor dual basis rates:ℝ)*Δ := by
    rw [sub_self,norm_zero]
    exact mul_nonneg (budget.spectralFraction tensor dual basis rates).property.le hpΔ.le
  obtain ⟨same,data,nom,frm,str,_,_⟩ := actual.2 nominal actual.1 close gridBasis gridDet pr physical
  exact ⟨Δ,hpΔ,unit,reserve,same,data,nom,frm,str⟩

#print axioms registered_grid_carrier_from_owner_higher

theorem registered_grid_carrier_from_owner
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (J degree h:ℕ) (orderPos:1≤J)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let T:ℝ:=atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    ∃ A:ℝ,1≤A ∧ ∃ P₀:ℝ,0≤P₀ ∧
      let cost:=fun j:ℕ ↦ ∑l:Fin h,materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*R₀)
      let rates:=measuredGridInverseRates α₀ L₀ (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) value T J
      let budget:=measuredGridKernelCosts (cost 1) value T degree
      ∃ gain : ℝ, 0 ≤ gain ∧
      ∀ (stage:ℕ) (par:PhysicalFeedbackParameters n stage) (c:L₁→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
        PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage J state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
        state.amplitude≤originalChargedGridRowCap par C →
        state.amplitude^par.detLoss ≤ (C:ℝ) →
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
            let ξ := chargedObservedFrequency site.chart geometry other obs center
            let nominal := ∑ l ∈ m.support, ((m l:ℝ)*(state.amplitude^x/waves l)) • ξ l
            let y := (src a).center
            ∀ (start : y ∈ Metric.closedBall (R i.val).center (E₀.width i.val)),
            let visible := (R i.val).subset (((E₀.buffer i.val).2 start).1)
            let oldBasis := (R i.val).packet.actualKernelCoordinates y visible
            ∀ (cut : ℝ), cover.body a ⊆ Metric.closedBall y cut →
              K*(R₀*(B*((2*(n+1:ℝ))*(b:ℝ))+cut)) ≤ state.amplitude^par.detLoss →
            ∀ frozen : StrongDual ℝ Model,
              ‖frozen.comp (fderiv ℝ back center) - nominal‖ ≤ state.amplitude^par.detLoss →
              gain*state.amplitude^par.detLoss <
                |(materialGridCenterMatrix tensor dual basis (N.row y) oldBasis frozen).det| →
              ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 1 ∧ state.amplitude^par.detLoss = (C:ℝ)*Δ ∧
                materialGridCenterCarrier installed o m x center = Complex.ofRealCLM.comp nominal ∧
                ∃ data : MaterialGridCarrierSource (q:=h) installed tensor dual basis rates budget J o m center
                  (materialGridRadius n b) x Δ, data.nominal = nominal ∧ data.frame = frame ∧
                  data.strength = ident := by
  intro T
  obtain ⟨A,hA,P₀,hP,useHigher⟩ := registered_grid_carrier_from_owner_higher tensor metric dual basis
    atlas windows J degree h orderPos C α₀ L₀ R₀ K value nonneg
  refine ⟨A,hA,P₀,hP,?_⟩
  intro cost rates budget
  obtain ⟨gain,nn,buy⟩ := useHigher
  refine ⟨gain,nn,?_⟩
  intro stage par c s small blocks g₁ F regular μ low hμ one state
  exact buy stage par c s small blocks g₁ F regular μ low hμ one state J le_rfl

#print axioms registered_grid_carrier_from_owner

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000


variable {L : Type*} [Fintype L] [DecidableEq L]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Pos" => {r : ℝ // 0 < r}

/-- A selected frequency is tested only at the live letters, even when the
same letter occurs repeatedly in the original signed word. -/
theorem registered_word_owner_frequency
    {site : Site} {U : Weight} (cover : MixedPrimaryCover site U)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (o : L) (O : Set Model) (degree : ℕ) (m : (ℕ⊕ℕ) →₀ ℤ)
    (fine : Fin U.weight.count → Bool) (later : (ℕ⊕ℕ) → ℝ)
    {h e β : ℝ} (hp : 0 < h) (small : h ≤ 1) (βnn : 0 ≤ β)
    (admitted : m ∈ integerPrimaryWords (fourierCellPrimaryPalette site U cover o O) degree)
    (geometry : Fin U.weight.count → L × Model × StrongDual ℝ Model)
    (other : (ℕ⊕ℕ) → M → ℝ) (z : Model) (J : Model →L[ℝ] Model)
    (ρ : (ℕ⊕ℕ) → StrongDual ℝ Model) (err : ℝ) (nonneg : 0 ≤ err) :
    let x := if ∃ l ∈ m.support, chargedBandAt fine l = true then e+2*β else e
    let wave := chargedWavelengthRegister (fun a => if fine a then h^(e+2*β) else h^e) later
    let coeff := fun l => (m l:ℝ)*(h^x/wave l)
    let ξ := chargedObservedFrequency site.chart geometry other (site.chart o) z
    let hit := fun a => ∃ y ∈ O, (site.chart o).symm y ∈ (site.chart (cover.source a)).symm '' cover.body a
    (∀ a : Fin U.weight.count, Sum.inl a.val ∈ m.support → hit a →
      ‖(geometry a).2.2.comp (fderiv ℝ (((site.chart (geometry a).1):M→Model) ∘
          ((site.chart o).symm:Model→M)) z) - (ρ (Sum.inl a.val)).comp J‖ ≤ err) →
    (∀ a : Fin U.weight.count, Sum.inl a.val ∈ m.support → hit a) ∧
    ‖(∑ l ∈ m.support, coeff l • ρ l).comp J - ∑ l ∈ m.support, coeff l • ξ l‖ ≤ (degree:ℝ)*err := by
  intro x wave coeff ξ hit per
  have alphabet:∀a, cover.primary a=Sum.inl a.val:=by
    intro a
    by_contra different
    rcases cover.label a with pos|neg
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  have locate (l : ℕ⊕ℕ) (hl : l ∈ m.support) :
      ∃ a : Fin U.weight.count, Sum.inl a.val = l ∧ hit a := by
    have listed := (integerPrimaryWords_support_mass admitted).1 hl
    change l ∈ ((Finset.univ : Finset (Fin U.weight.count)).filter hit).image cover.primary at listed
    obtain ⟨a,ha,eqn⟩ := Finset.mem_image.mp listed
    exact ⟨a,(alphabet a).symm.trans eqn,(Finset.mem_filter.mp ha).2⟩
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,eqn,hb⟩ := locate _ ha
    have ba : b = a := Fin.ext (Sum.inl.inj eqn)
    exact ba ▸ hb
  have each (l : ℕ⊕ℕ) (hl : l ∈ m.support) : ‖(ρ l).comp J - ξ l‖ ≤ err := by
    obtain ⟨a,rfl,ha⟩ := locate l hl
    rw [norm_sub_rev]
    simpa only [ξ,chargedObservedFrequency,dif_pos a.isLt] using per a hl ha
  have split : (∑ l ∈ m.support, coeff l • ρ l).comp J - ∑ l ∈ m.support, coeff l • ξ l =
      ∑ l ∈ m.support, coeff l • ((ρ l).comp J - ξ l) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_sub,Finset.sum_sub_distrib]
  rw [split]
  obtain ⟨_,_,scale⟩ := charged_registered_word_band (e:=e) cover named o O degree m fine later hp small βnn admitted
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ l ∈ m.support, |(m l:ℝ)| * err := by
      apply Finset.sum_le_sum
      intro l hl
      have pos := Real.rpow_pos_of_pos hp x
      have fastest : h^x ≤ wave l := (scale l hl).1
      have wpos := pos.trans_le fastest
      dsimp only [coeff]
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg pos.le wpos.le)]
      exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one wpos).mpr fastest))
        (each l hl) (norm_nonneg _) (abs_nonneg _)
    _ = (∑ l ∈ m.support, |(m l:ℝ)|)*err := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (integerPrimaryWords_support_mass admitted).2 nonneg

#print axioms registered_word_owner_frequency

/-- Pull two successive placements back through their own observation
charts. Each change of chart is anchored at the actual source of a mask. -/
private theorem registered_double_return_distance
    {Cut : Type*} (site : Site) (origin : Cut → L)
    (room window : Cut → Set M) (center : Cut → Model)
    (r A δ : ℝ) (rp : 0 ≤ r) (one : 1 ≤ A)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (start : ∀ c, room c ⊆ site.window (origin c))
    (sub : ∀ c, room c ⊆ window c)
    (bound : ∀ c, (room c).Nonempty → ∀ p ∈ window c,
      p ∈ (site.chart (origin c)).source ∧ dist (site.chart (origin c) p) (center c) ≤ r)
    (collar : (site.scale:ℝ)*(A*(2*r)+2*r) ≤ δ)
    (c : Cut) :
    ∀ p ∈ returnSourceRegion room window (returnSourceRegion room window (room c)),
      p ∈ (site.chart (origin c)).source ∧
      dist (site.chart (origin c) p) (center c) ≤ r+A*(A*(2*r)+2*r) := by
  let e := fun d => site.chart (origin d)
  have ann := zero_le_one.trans one
  have short : (site.scale:ℝ)*(2*r) ≤ δ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg ann (by positivity : 0 ≤ 2*r))) site.scale.property.le).trans collar
  have move (d f : Cut) (x y : M) (hx : x ∈ room d) (hit : x ∈ window f) (hy : y ∈ room f) :
      x ∈ (e f).source ∧ dist (e f y) (e f x) ≤ 2*r := by
    have root := bound f ⟨y,hy⟩
    refine ⟨(root x hit).1,(dist_triangle _ (center f) _).trans ?_⟩
    rw [dist_comm (center f),two_mul]
    exact add_le_add (root y (sub f hy)).2 (root x hit).2
  have oneStep (d : Cut) (y p : M) (hy : y ∈ room d)
      (active : p=y ∨ ∃ f, p ∈ room f ∧ y ∈ window f) :
      p ∈ (e d).source ∧ dist (e d p) (e d y) ≤ A*(2*r) := by
    rcases active with rfl | ⟨f,hp,hit⟩
    · exact ⟨site.inside _ (start _ hy),by rw [dist_self]; positivity⟩
    obtain ⟨ys,«near»⟩ := move d f y p hy hit hp
    have cost := (mul_le_mul_of_nonneg_left «near» site.scale.property.le).trans short
    have step := compare site.center site.scale (origin f) (origin d) y p p
      (start d hy) (start f hp) (site.inside _ (start f hp)) ys cost cost
    exact ⟨step.1,step.2.trans (mul_le_mul_of_nonneg_left «near» ann)⟩
  intro p hp
  obtain ⟨y,prev,active⟩ : ∃ y ∈ returnSourceRegion room window (room c),
      p=y ∨ ∃ f, p ∈ room f ∧ y ∈ window f := by
    rcases hp with hp | ⟨f,hp,y,hy,hit⟩
    · exact ⟨p,hp,Or.inl rfl⟩
    · exact ⟨y,hy,Or.inr ⟨f,hp,hit⟩⟩
  obtain ⟨d,hy,x,hx,hit⟩ : ∃ d, y ∈ room d ∧ ∃ x ∈ room c, x ∈ window d := by
    rcases prev with prev | prev
    · exact ⟨c,prev,y,prev,sub _ prev⟩
    · exact prev
  obtain ⟨ps,dy⟩ := oneStep d y p hy active
  obtain ⟨xs,dx⟩ := move c d x y hx hit hy
  have far := (dist_triangle (e d p) (e d y) (e d x)).trans (add_le_add dy dx)
  have step := compare site.center site.scale (origin d) (origin c) x y p
    (start c hx) (start d hy) ps xs
    ((mul_le_mul_of_nonneg_left dx site.scale.property.le).trans short)
    ((mul_le_mul_of_nonneg_left far site.scale.property.le).trans collar)
  refine ⟨step.1,(dist_triangle _ (e c x) _).trans ?_⟩
  rw [add_comm r]
  exact add_le_add (step.2.trans (mul_le_mul_of_nonneg_left far ann))
    (bound c ⟨x,hx⟩ x (sub c hx)).2

private theorem registered_grid_wide_mask (site : Site) (o : L) (z : Model) (w : Pos)
    (p : M) (src : p ∈ (site.chart o).source) (close : dist (site.chart o p) z ≤ (w:ℝ)/4) :
    let origins := fun _ : L => z
    let idx := fun _ : Fin n => (0:ℤ)
    site.chart o p ∈ nativeGridPaletteWindow site origins w o idx ∧
      physicalGridMask site.atlas site.center site.scale origins w o idx p = site.atlas.part o p := by
  intro origins idx
  have center : nativeGridCenter (origins o) w idx = z := by
    ext j
    simp [nativeGridCenter,origins,idx]
  let t := nativeChart (site.chart o) (nativeGridCenter (origins o) w idx) w p
  have bound (j : Fin n) : |t j| ≤ 1/4 := by
    have single : |(site.chart o p - z) j| ≤ (w:ℝ)/4 := by
      rw [dist_eq_norm] at close
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (site.chart o p - z) j).trans close
    change |(((w:ℝ)⁻¹ • (site.chart o p - nativeGridCenter (origins o) w idx)) : Model) j| ≤ 1/4
    rw [center,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr w.property)]
    exact (inv_mul_le_iff₀ w.property).mpr (by linarith only [single])
  refine ⟨⟨(site.chart o).map_source src,?_⟩,?_⟩
  · change (site.chart o).symm (site.chart o p) ∈ nativeGridWindow (site.chart o)
      (site.chart o).source (origins o) w idx
    rw [(site.chart o).left_inv src]
    exact ⟨src,fun j => (bound j).trans_lt (by norm_num)⟩
  · have eq : gridCardinalCube t = 1 := by
      unfold gridCardinalCube
      apply Finset.prod_eq_one
      intro j _
      obtain ⟨lo,hi⟩ := abs_le.mp (bound j)
      rw [gridCardinalLine,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*t j+3/2),
        Real.smoothTransition.zero_of_nonpos (by linarith : 2*t j-1/2 ≤ 0),sub_zero]
    change site.atlas.part o p * gridCardinalCube t = _
    rw [eq,mul_one]

/-- The two returned fields may use neighbouring cells. Keep the very same
lattice center but perform the physical carrier purchase on a wider mask.
Its activity comes from the original nonzero source, not a new density test. -/
theorem registered_selected_word_window {Cut : Type*}
    (site : Site) (U V Z : Weight) (cover : MixedPrimaryCover site U)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → Model) (b : Pos) (origin : Cut → L) (idx : Cut → Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius)
    (δ A : ℝ) (one : 1 ≤ A)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (w : Pos) (i : Fin 3) (c : Cut) :
    let center := fun d => nativeGridCenter (origins (origin d)) b (idx d)
    let room := fun d => tsupport (physicalGridMask site.atlas site.center site.scale origins b (origin d) (idx d))
    let window := fun d => (site.chart (origin d)).symm '' (nativeGridPaletteWindow site origins b (origin d) (idx d) ∪
      Metric.closedBall (center d) (materialGridRadius n b))
    let r := ((n:ℝ)+1)*(b:ℝ)
    let big := fun _ : L => center c
    let zero := fun _ : Fin n => (0:ℤ)
    let O := nativeGridPaletteWindow site big w (origin c) zero
    (site.scale:ℝ)*(A*(2*r)+2*r) ≤ δ → 4*(r+A*(A*(2*r)+2*r)) ≤ (w:ℝ) →
    (1 ≤ i.val → V.carriedByRooms window (fun d => U.occupiedLetters (room d))) →
    (2 ≤ i.val → Z.carriedByRooms window (fun d => U.occupiedLetters (room d) ∪ V.occupiedLetters (room d))) →
    ∀ m ∈ selectedReturnWordSet (occupiedFeedbackPalette U V Z i (room c)) (i.val+2)
        (physicalGridSourceBody site.atlas site.center site.scale origins b (origin c) (idx c))
        (site.forcing U V Z i (origin c)),
      nativeGridCenter (big (origin c)) w zero = center c ∧
      (physicalGridSourceBody site.atlas site.center site.scale big w (origin c) zero).Nonempty ∧
      m ∈ integerPrimaryWords (fourierCellPrimaryPalette site U cover (origin c) O) (i.val+2) ∧
      ∀ a : Fin U.weight.count, Sum.inl a.val ∈ m.support →
        ∃ y ∈ O, (site.chart (origin c)).symm y ∈ (site.chart (cover.source a)).symm '' cover.body a := by
  intro center room window r big zero O collar wide second third m selected
  have rp : 0 ≤ r := mul_nonneg (by positivity) b.property.le
  have src (d : Cut) {p : M} (hp : p ∈ room d) :
      p ∈ (site.chart (origin d)).symm ''
        physicalGridSourceBody site.atlas site.center site.scale origins b (origin d) (idx d) := by
    rw [physicalGridSourceBody_inverse_image site origins b (origin d) (idx d)]
    exact hp
  have start (d : Cut) : room d ⊆ site.window (origin d) :=
    fun _ hp => (registered_physical_source_point site carry origins b (origin d) (idx d) (src d hp)).1
  have sub (d : Cut) : room d ⊆ window d := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := src d hp
    exact ⟨z,Or.inl ((nativeGridPaletteWindow_spec site origins b (origin d) (idx d)).2.2 hz),rfl⟩
  have bound (d : Cut) (active : (room d).Nonempty) :
      ∀ p ∈ window d, p ∈ (site.chart (origin d)).source ∧ dist (site.chart (origin d) p) (center d) ≤ r := by
    let o := origin d
    let k := idx d
    obtain ⟨x,hx⟩ := active
    have live : (physicalGridSourceBody site.atlas site.center site.scale origins b o k).Nonempty := by
      obtain ⟨z,hz,_⟩ := src d hx
      exact ⟨z,hz⟩
    have lower : Real.sqrt (n:ℝ) ≤ n := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨Nat.cast_nonneg n,?_⟩
      rcases Nat.eq_zero_or_pos n with zero|positive
      · simp [zero]
      have one : 1 ≤ (n:ℝ) := by exact_mod_cast positive
      nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (sub_nonneg.mpr one)]
    rintro _ ⟨z,hz,rfl⟩
    have obs : z ∈ (site.chart o).target := by
      rcases hz with palette | ball
      · exact palette.1
      · exact nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
          (physicalGrid_closedBall_observed site origins b o k live fits ball)
    refine ⟨(site.chart o).map_target obs,?_⟩
    rw [(site.chart o).right_inv obs]
    rcases hz with palette | ball
    · exact original_charged_palette_center_radius site origins b o k palette
    · exact (Metric.mem_closedBall.mp ball).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right lower 1) b.property.le)
  let «D» := returnSourceRegion room window (room c)
  let E₁ := returnSourceRegion room window «D»
  have close : ∀ p ∈ E₁, site.chart (origin c) p ∈ O ∧
      physicalGridMask site.atlas site.center site.scale big w (origin c) zero p = site.atlas.part (origin c) p := by
    intro p hp
    obtain ⟨ps,«near»⟩ := registered_double_return_distance site origin room window center r A δ rp one
      compare start sub bound collar c p hp
    exact registered_grid_wide_mask site (origin c) (center c) w p ps (by linarith only [«near»,wide])
  have used : occupiedFeedbackPalette U V Z i (room c) ⊆ U.occupiedLetters E₁ := by
    by_cases hi : 2 ≤ i.val
    · exact occupiedFeedbackPalette_pullback U V Z room window window (second (by omega)) (third hi) (room c) i
    unfold occupiedFeedbackPalette
    rw [if_neg hi,Finset.union_empty]
    have inc : room c ⊆ «D» := Set.subset_union_left
    by_cases hj : 1 ≤ i.val
    · rw [if_pos hj]
      exact (Finset.union_subset_union (U.occupiedLetters_mono inc) (V.occupiedLetters_mono inc)).trans
        (occupiedThirdPalette_pullback U V room window (second hj) «D»)
    · rw [if_neg hj,Finset.union_empty]
      exact U.occupiedLetters_mono (inc.trans Set.subset_union_left)
  have word : m ∈ integerPrimaryWords (occupiedFeedbackPalette U V Z i (room c)) (i.val+2) :=
    (Finset.mem_filter.mp (orientIntegerRows_subset _ selected)).1
  have hits (l : ℕ⊕ℕ) (hl : l ∈ m.support) :
      ∃ a : Fin U.weight.count, Sum.inl a.val = l ∧
        ∃ y ∈ O, (site.chart (origin c)).symm y ∈ (site.chart (cover.source a)).symm '' cover.body a := by
    obtain ⟨a,ha,letter⟩ := Finset.mem_biUnion.mp (used ((integerPrimaryWords_support_mass word).1 hl))
    obtain ⟨_,p,hp,act⟩ := Finset.mem_filter.mp ha
    have eqn : Sum.inl a.val = l := by
      by_contra ne
      have nz := Finsupp.mem_support_iff.mp letter
      simp [named,Finsupp.single_apply,ne,Ne.symm ne] at nz
    have ps := (registered_double_return_distance site origin room window center r A δ rp one
      compare start sub bound collar c p hp).1
    refine ⟨a,eqn,site.chart (origin c) p,(close p hp).1,?_⟩
    rw [(site.chart (origin c)).left_inv ps]
    exact act.elim (cover.realBody a) (cover.imagBody a)
  have alphabet:∀a, cover.primary a=Sum.inl a.val:=by
    intro a
    by_contra different
    rcases cover.label a with pos|neg
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  refine ⟨?_,?_,integerPrimaryWords_of_label_support word ?_,?_⟩
  · ext j
    simp [nativeGridCenter,big,zero]
  · obtain ⟨z,hz,_⟩ := (selectedReturnWordSet_spec selected).2.2.2
    obtain ⟨y,hy,_⟩ := hz
    let mask := physicalGridMask site.atlas site.center site.scale origins b (origin c) (idx c)
    have alive : (Function.support mask).Nonempty := by
      by_contra none
      have off : Function.support mask = ∅ := Set.not_nonempty_iff_eq_empty.mp none
      have h : y ∈ closure (Function.support mask) := hy
      simp [off] at h
    obtain ⟨p,hp⟩ := alive
    have old : p ∈ room c := subset_tsupport mask hp
    refine ⟨site.chart (origin c) p,p,subset_tsupport _ ?_,rfl⟩
    change physicalGridMask site.atlas site.center site.scale big w (origin c) zero p ≠ 0
    rw [(close p (Or.inl (Or.inl old))).2]
    intro off
    change mask p ≠ 0 at hp
    apply hp
    unfold mask physicalGridMask
    rw [off,zero_mul]
  · intro l hl
    obtain ⟨a,eqn,hit⟩ := hits l hl
    change l ∈ ((Finset.univ : Finset (Fin U.weight.count)).filter (fun a =>
      ∃ y ∈ O, (site.chart (origin c)).symm y ∈ (site.chart (cover.source a)).symm '' cover.body a)).image cover.primary
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,(alphabet a).trans eqn⟩
  · intro a ha
    obtain ⟨d,eqn,hit⟩ := hits _ ha
    have same : d = a := Fin.ext (Sum.inl.inj eqn)
    exact same ▸ hit

#print axioms registered_selected_word_window


/-- Reindex the actual grid label on the original finite node type. The
registration retains all multiplicities, the fast-band decision, the elected
first label and the full weighted covector used by the determinant. -/
theorem registered_mixed_word_nodes
    {Node : Type*} [Fintype Node] [DecidableEq Node]
    {site : Site} {U : Weight} (cover : MixedPrimaryCover site U)
    (named : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1)
    (ticket : Node ≃ Fin U.weight.count) (zone : Node → Finset Node)
    (o : L) (O : Set Model) (degree : ℕ) (limit : degree ≤ 4)
    (m : (ℕ⊕ℕ) →₀ ℤ) (mixed : 2 ≤ m.support.card)
    (admitted : m ∈ integerPrimaryWords (fourierCellPrimaryPalette site U cover o O) degree)
    (fine : Fin U.weight.count → Bool) (later : (ℕ⊕ℕ) → ℝ) (h e β : ℝ) :
    let key := fun k : Node => (Sum.inl (ticket k).val : ℕ⊕ℕ)
    let hit := fun k : Node => ∃ y ∈ O, (site.chart o).symm y ∈
      (site.chart (cover.source (ticket k))).symm '' cover.body (ticket k)
    let wave := fun t : Bool => if t then h^(e+2*β) else h^e
    let waves := chargedWavelengthRegister (fun a => wave (fine a)) later
    let x := if ∃ l ∈ m.support, chargedBandAt fine l = true then e+2*β else e
    (∀ a k, hit a → hit k → k ∈ zone a) →
    ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Node,
      (some sg,letters) ∈ registeredClusterTests zone ∧
      let word := quarticOccurrenceWord sg letters
      let fast := decide (∃ k ∈ word.support, fine (ticket k) = true)
      word.support.image key = m.support ∧ (∀ k ∈ word.support, hit k) ∧
      wave fast = h^x ∧
      ∀ ρ : (ℕ⊕ℕ) → StrongDual ℝ Model,
        (∑ k ∈ word.support, ((word k:ℝ)*(wave fast/wave (fine (ticket k)))) • ρ (key k)) =
        ∑ l ∈ m.support, ((m l:ℝ)*(h^x/waves l)) • ρ l := by
  intro key hit wave waves x «near»
  have alphabet:∀a, cover.primary a=Sum.inl a.val:=by
    intro a
    by_contra different
    rcases cover.label a with pos|neg
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn:=congrArg (fun f:(ℕ⊕ℕ)→₀ℤ=>f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  let u : Node →₀ ℤ := ∑ k : Node, Finsupp.single k (m (key k))
  have values (k : Node) : u k = m (key k) := by
    simp [u,Finsupp.finsetSum_apply,Finsupp.single_apply]
  have inj : Injective key := by
    intro k l eqn
    exact ticket.injective (Fin.ext (Sum.inl.inj eqn))
  have locate (l : ℕ⊕ℕ) (hl : l ∈ m.support) : ∃ k : Node, key k = l ∧ hit k := by
    have listed := (integerPrimaryWords_support_mass admitted).1 hl
    change l ∈ ((Finset.univ : Finset (Fin U.weight.count)).filter (fun a =>
      ∃ y ∈ O, (site.chart o).symm y ∈ (site.chart (cover.source a)).symm '' cover.body a)).image cover.primary at listed
    obtain ⟨a,ha,eqn⟩ := Finset.mem_image.mp listed
    refine ⟨ticket.symm a,?_,?_⟩
    · simpa only [key,Equiv.apply_symm_apply] using (alphabet a).symm.trans eqn
    · simpa only [hit,Equiv.apply_symm_apply] using (Finset.mem_filter.mp ha).2
  have support (k : Node) : k ∈ u.support ↔ key k ∈ m.support := by
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,values]
  have same : u.support.image key = m.support := by
    ext l
    constructor
    · intro hl
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
      exact (support k).mp hk
    · intro hl
      obtain ⟨k,rfl,_⟩ := locate l hl
      exact Finset.mem_image.mpr ⟨k,(support k).mpr hl,rfl⟩
  have allHit (k : Node) (hk : k ∈ u.support) : hit k := by
    obtain ⟨a,eqn,ha⟩ := locate _ ((support k).mp hk)
    exact (inj eqn) ▸ ha
  have many : 2 ≤ u.support.card := by
    rw [← same,Finset.card_image_of_injective _ inj] at mixed
    exact mixed
  have mass : (∑ k ∈ u.support, |(u k:ℝ)|) ≤ 4 := by
    have bound := (integerPrimaryWords_support_mass admitted).2.trans
      (show (degree:ℝ) ≤ 4 by exact_mod_cast limit)
    rw [← same,Finset.sum_image inj.injOn] at bound
    simpa only [values] using bound
  obtain ⟨sg,letters,test,eqn,_⟩ := registeredClusterTests_complete zone u many mass
    (fun a ha k hk => «near» a k (allHit a ha) (allHit k hk))
  refine ⟨sg,letters,test,?_⟩
  rw [eqn]
  let fast := decide (∃ k ∈ u.support, fine (ticket k) = true)
  have flag (k : Node) : chargedBandAt fine (key k) = fine (ticket k) := by
    simp only [key,chargedBandAt,dif_pos (ticket k).isLt]
  have equiv : (∃ l ∈ m.support, chargedBandAt fine l = true) ↔
      (∃ k ∈ u.support, fine (ticket k) = true) := by
    constructor
    · rintro ⟨l,hl,hf⟩
      obtain ⟨k,rfl,_⟩ := locate l hl
      exact ⟨k,(support k).mpr hl,(flag k).symm.trans hf⟩
    · rintro ⟨k,hk,hf⟩
      exact ⟨key k,(support k).mp hk,(flag k).trans hf⟩
  have read : wave fast = h^x := by
    by_cases hf : ∃ k ∈ u.support, fine (ticket k) = true
    · simp [wave,fast,x,hf,equiv.mpr hf]
    · simp [wave,fast,x,hf,mt equiv.mp hf]
  refine ⟨same,allHit,read,?_⟩
  intro ρ
  change (∑ k ∈ u.support, ((u k:ℝ)*(wave fast/wave (fine (ticket k)))) • ρ (key k)) = _
  rw [read,← same,Finset.sum_image inj.injOn]
  apply Finset.sum_congr rfl
  intro k _
  have atKey : waves (key k) = wave (fine (ticket k)) := by
    simp only [waves,key,chargedWavelengthRegister,dif_pos (ticket k).isLt]
  rw [values,atKey]

#print axioms registered_mixed_word_nodes


/-- Price the larger mask before any amplitude or center is selected.
The original lattice estimate pays the extra width by enlarging the
constant in its span. The exponent stays unchanged. -/
theorem registered_wide_word_entry {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (A δ radius fee : ℝ) (one : 1 ≤ A) (hd : 0 < δ) (hr : 0 < radius) (hn : 0 ≤ fee) :
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let C := A*factor
    1 ≤ factor ∧ A ≤ C ∧
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let e := blockExponent stage
      let b := Real.sqrt (h^e)
      let w := 33*h^(e/2-e/640)/128
      let r := ((n:ℝ)+1)*b
      let W := factor*b
      let diam := (2*(n+1:ℝ))*W
      let step := A*diam
      let cut := fun x : ℝ => Real.sqrt (n:ℝ)*(Real.sqrt (h^x)*(2/h^par.β))
      let halo := ((C+1)*(C*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ)))*h^(e/2-par.β)
      b ≤ W ∧ 4*(r+A*(A*(2*r)+2*r)) ≤ W ∧
      2*((Real.sqrt (n:ℝ)+1)*W) ≤ radius ∧ step ≤ 4*w ∧ halo ≤ w ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x y : ℝ, (x=e ∨ x=e+2*par.β) → (y=e ∨ y=e+2*par.β) →
        s*(A*(2*r)+2*r) ≤ δ ∧ s*diam ≤ δ ∧ s*(step+cut x) ≤ δ ∧
        A*(step+cut x)+step ≤ 4*w ∧ A*(step+cut x)+step+cut y ≤ halo ∧
        4*(fee*((A*(step+cut x)+step+cut y)/w)) ≤ h^par.detLoss := by
  intro factor C
  have ann := zero_le_one.trans one
  have nf : 1 ≤ factor := by
    have nn : 0 ≤ A*(A*2+2) := by positivity
    have first : 1 ≤ 4*((n:ℝ)+1) := by linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    exact first.trans (le_mul_of_one_le_right (zero_le_one.trans first) (le_add_of_nonneg_right nn))
  have ac : A ≤ C := le_mul_of_one_le_right ann nf
  obtain ⟨entry,positive,small,paid⟩ := exists_charged_lattice_reference_entry_with_span par
    C (min δ radius) fee (1/4) (one.trans ac) (lt_min hd hr) hn (by norm_num)
  refine ⟨nf,ac,entry,positive,small,?_⟩
  intro h hp low e b w r W diam step cut halo
  have bp : 0 < b := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have rp : 0 ≤ r := by unfold r; positivity
  have large : 4*(r+A*(A*(2*r)+2*r)) = W := by unfold W factor r; ring
  have bw : b ≤ W := le_mul_of_one_le_left bp.le nf
  have wp := bp.trans_le bw
  have dn : 0 ≤ diam := by unfold diam; positivity
  have exactStep : C*((2*(n+1:ℝ))*Real.sqrt (h^e)) = step := by
    unfold step diam W b C
    ring
  have base := paid h hp low 1 zero_le_one le_rfl e e (Or.inl rfl) (Or.inl rfl)
  have haloPaid : halo ≤ w := base.1
  have stepSmall : step ≤ 4*w := exactStep.symm.trans_le base.2.2.2.1
  have cutNN (x : ℝ) : 0 ≤ cut x := by unfold cut; positivity
  have cap : step + cut e ≤ min δ radius := by
    have p := base.2.2.2.2.1
    rw [one_mul] at p
    rw [← exactStep]
    exact p
  have rad : diam ≤ radius :=
    (le_mul_of_one_le_left dn one).trans ((le_add_of_nonneg_right (cutNN e)).trans
      (cap.trans (min_le_right _ _)))
  have lower : Real.sqrt (n:ℝ) ≤ n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg n,?_⟩
    rcases Nat.eq_zero_or_pos n with zero|positive
    · simp [zero]
    have one : 1 ≤ (n:ℝ) := by exact_mod_cast positive
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (sub_nonneg.mpr one)]
  refine ⟨bw,large.le,?_,stepSmall,haloPaid,?_⟩
  · refine le_trans ?_ rad
    unfold diam
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add lower (le_refl (1:ℝ))) (by norm_num)) wp.le
  intro s hs ss x y xb yb
  have test := paid h hp low s hs ss x y xb yb
  have old : s*(step+cut x) ≤ δ := by
    rw [← exactStep]
    exact test.2.2.2.2.1.trans (min_le_left _ _)
  have cover : s*diam ≤ δ :=
    (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left dn one).trans
      (le_add_of_nonneg_right (cutNN x))) hs).trans old
  have path : A*(2*r)+2*r ≤ diam := by
    have «near» : 0 ≤ A*(2*r)+2*r := by positivity
    have expand := le_mul_of_one_le_left «near» one
    have short : A*(2*r)+2*r ≤ W := by linarith only [large,rp,«near»,expand]
    have price : 1 ≤ 2*((n:ℝ)+1) := by linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    exact short.trans (le_mul_of_one_le_left wp.le price)
  have move := mul_le_mul_of_nonneg_right ac (add_nonneg (mul_nonneg ann dn) (cutNN x))
  change A * (step+cut x) ≤ C * (step+cut x) at move
  have both := add_le_add move (le_refl step)
  have total := add_le_add both (le_refl (cut y))
  refine ⟨(mul_le_mul_of_nonneg_left path hs).trans cover,cover,old,?_,?_,?_⟩
  · apply both.trans
    rw [← exactStep]
    exact test.2.2.2.2.2.1
  · apply total.trans
    rw [← exactStep]
    exact test.2.1
  · have wpos : 0 < w := by unfold w; positivity
    have paidErr : fee*((C*(step+cut x)+step+cut y)/w) ≤
        (1/4)*(h^(2*par.β))^n*h^par.η := by
      rw [← exactStep]
      exact test.2.2.2.2.2.2
    have err := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right total wpos.le) hn).trans paidErr
    have power : (h^(2*par.β))^n*h^par.η = h^par.detLoss := by
      rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp]
      unfold PhysicalFeedbackParameters.detLoss
      congr 1
      ring
    linarith only [err,power]

#print axioms registered_wide_word_entry

/-- Return the paid data to the original cell without moving the center,
changing the elected basis or recalculating any phase. -/
def registered_grid_source_restrict
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : Site} {tensor : S ≃ₗ[ℝ] SymmetricSquare Model}
    {dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)} {basis : Module.Basis (Fin n) ℝ Model}
    {rates : MixedInverseRates} {budget : MaterialGridKernelCosts} {J h : ℕ}
    {o : L} {m : (ℕ⊕ℕ) →₀ ℤ} {center : Model} {x Δ : ℝ} {b w : Pos}
    (src : MaterialGridCarrierSource (q:=h) site tensor dual basis rates budget J o m center
      (materialGridRadius n w) x Δ) (smaller : (b:ℝ) ≤ (w:ℝ)) :
    MaterialGridCarrierSource (q:=h) site tensor dual basis rates budget J o m center
      (materialGridRadius n b) x Δ := by
  have inc : Metric.closedBall center (materialGridRadius n b) ⊆
      Metric.closedBall center (materialGridRadius n w) :=
    Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left smaller
      (add_nonneg (Real.sqrt_nonneg _) zero_le_one))
  let geo := src.material
  exact {src with
    readingDomain := inc.trans src.readingDomain
    phaseFirst := fun z hz => src.phaseFirst z (inc hz)
    hessian := fun z hz => src.hessian z (inc hz)
    phaseJets := fun k hk hJ z hz => src.phaseJets k hk hJ z (inc hz)
    rowSlope := fun z hz => src.rowSlope z (inc hz)
    material := {geo with
      gram := fun z hz => geo.gram z (inc hz)
      position := fun k hk z hz => geo.position k hk z (inc hz)
      rows := fun k hk hJ z hz => geo.rows k hk hJ z (inc hz)
      inverse := fun z hz => geo.inverse z (inc hz)
      frameJets := fun k hk z hz => geo.frameJets k hk z (inc hz)}}

#print axioms registered_grid_source_restrict

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
