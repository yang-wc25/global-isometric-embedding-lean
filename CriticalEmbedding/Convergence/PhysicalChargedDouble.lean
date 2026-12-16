import CriticalEmbedding.Convergence.PhysicalReachedLiveDouble
import CriticalEmbedding.Feedback.ChargedAtlasComparison

/-!
# A registered doubled primary on its actual folded body

The geometric label fixes the phase and the wavelength on the original
material. Its active support suffices to transport the phase derivatives.
Only positive-order row prices enter the slow normal envelope. The
resulting estimate is independent of the zeroth-order divided Hessian,
the size of the room list and the choice of a partition label.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open Correction.Phase1
universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
open Module MeasureTheory Metric Filter IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
  CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1 Correction.IntegerCarriers Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open scoped BigOperators Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget GlobalEmbedding.Continuation


section Observations

variable {L : Type*} [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
local notation "Model" => CriticalEmbedding.E n

/-- A register agrees with the source, center and physical frequency
of each selected material point on the whole recorded body. -/
def ChargedPhaseLayout {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} {layoutSite:MixedPhysicalSite (ℕ⊕ℕ) L n M}
    (cover:MixedPrimaryCover layoutSite U) (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) : Prop :=
  ∀a, cover.source a=(geometry a).1 ∧ (src a).source=cover.source a ∧
    (src a).center=(geometry a).2.1 ∧ (src a).frequency=(geometry a).2.2 ∧
    cover.body a⊆(src a).body

section ChargedPhaseObservation

variable {U : MixedPhysicalWeight (ℕ⊕ℕ) n M} {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {cover : MixedPrimaryCover layoutSite U} {src : Fin U.weight.count → FixedGaussianMaterial site}

theorem ChargedPhaseLayout.source_chart
    {geometry : Fin U.weight.count → L × CriticalEmbedding.E n × StrongDual ℝ (CriticalEmbedding.E n)}
    (layout : ChargedPhaseLayout cover src geometry) (a : Fin U.weight.count) :
    (src a).chart = site.chart (cover.source a) :=
  congrArg site.chart (layout a).2.1

theorem ChargedPhaseLayout.observer_germ
    {geometry : Fin U.weight.count → L × CriticalEmbedding.E n × StrongDual ℝ (CriticalEmbedding.E n)}
    (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (a : Fin U.weight.count) (ob : OpenPartialHomeomorph M Model)
    {z : Model} (hz : z∈ob.target)
    (active : ob.symm z ∈ (site.chart (cover.source a)).symm '' cover.body a) :
    chargedPhaseRegister src other (.inl a.val) ∘ (ob.symm:Model→M) =ᶠ[𝓝 z]
      fun w => (geometry a).2.2 ((site.chart (cover.source a)) (ob.symm w) - (geometry a).2.1) := by
  have eq := layout.source_chart a
  obtain ⟨_,_,center,frequency,inside⟩ := layout a
  obtain ⟨p,hp,back⟩ := active
  have source : (src a).chart.symm p=ob.symm z := by
    rw [eq]
    exact back
  have domain := (src a).target (inside hp)
  have hit : ob.symm z ∈ (src a).chart.source := source ▸ (src a).chart.map_target domain
  have body : (src a).chart (ob.symm z)∈(src a).body := by
    rw [←source,(src a).chart.right_inv domain]
    exact inside hp
  have germ := ((src a).extension.observed_germ ob hz hit body).symm
  change (src a).extension.phase ∘ (ob.symm:Model→M) =ᶠ[𝓝 z]
    (fun w => (src a).frequency ((src a).chart (ob.symm w) - (src a).center)) at germ
  simpa only [chargedPhaseRegister,dite_eq_left a.isLt,eq,center,frequency] using germ


/-- Keep the original affine phase on an open neighborhood of the entire
returned owner body inside its paid slot window. The phase and frequency
come from the original registered layout, not from a second phase choice. -/
theorem ChargedPhaseLayout.owner_affine_neighborhood
    {geometry : Fin U.weight.count → L × Model × StrongDual ℝ Model}
    (layout : ChargedPhaseLayout cover src geometry)
    (other : Key→M→ℝ) (a : Fin U.weight.count) (O : Set Model) (op : IsOpen O)
    (body : cover.body a ⊆ O) (target : O ⊆ (site.chart (cover.source a)).target) :
    let e := site.chart (cover.source a)
    ∃ B:Set Model, IsOpen B ∧ cover.body a⊆B ∧ B⊆O ∧
      EqOn (chargedPhaseRegister src other (.inl a.val) ∘ (e.symm:Model→M))
        (fun y=>(geometry a).2.2 (y-(geometry a).2.1)) B := by
  intro e
  let f := chargedPhaseRegister src other (.inl a.val) ∘ (e.symm:Model→M)
  let g := fun y:Model=>(geometry a).2.2 (y-(geometry a).2.1)
  let K := {x:Model | x∈O ∧ f x=g x}
  refine ⟨interior K,isOpen_interior,?_,fun x hx=>(interior_subset hx).1,
    fun x hx=>(interior_subset hx).2⟩
  intro x hx
  have inO:=body hx
  have inside:x∈e.target:=target inO
  have active : e.symm x∈(site.chart (cover.source a)).symm '' cover.body a :=
    ⟨x,hx,rfl⟩
  have read:=layout.observer_germ other a e inside active
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [op.mem_nhds inO,read] with y hy eq
  refine ⟨hy,?_⟩
  change f y=(geometry a).2.2 (y-(geometry a).2.1)
  simpa only [f,Function.comp_apply,e.right_inv (target hy)] using eq

theorem ChargedPhaseLayout.observer_jets
    {geometry : Fin U.weight.count → L × CriticalEmbedding.E n × StrongDual ℝ (CriticalEmbedding.E n)}
    (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (a : Fin U.weight.count) (ob : OpenPartialHomeomorph M Model)
    {z : Model} (hz : z∈ob.target)
    (active : ob.symm z ∈ (site.chart (cover.source a)).symm '' cover.body a) (k : ℕ) :
    iteratedFDeriv ℝ k (chargedPhaseRegister src other (.inl a.val) ∘ (ob.symm:Model→M)) z =
      iteratedFDeriv ℝ k (fun w => (geometry a).2.2 ((site.chart (cover.source a)) (ob.symm w) - (geometry a).2.1)) z :=
  ((layout.observer_germ other a ob hz active).iteratedFDeriv ℝ k).eq_of_nhds

theorem ChargedPhaseLayout.observer_covector
    {geometry : Fin U.weight.count → L × CriticalEmbedding.E n × StrongDual ℝ (CriticalEmbedding.E n)}
    (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (a : Fin U.weight.count) (o : L)
    {z : Model} (hz : z∈(site.chart o).target)
    (active : (site.chart o).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a) :
    let ob := site.chart o
    let e := site.chart (cover.source a)
    fderiv ℝ (chargedPhaseRegister src other (.inl a.val) ∘ (ob.symm:Model→M)) z =
      (geometry a).2.2.comp (fderiv ℝ ((e:M→Model) ∘ (ob.symm:Model→M)) z) := by
  intro ob e
  have eq := layout.source_chart a
  obtain ⟨_,_,_,_,inside⟩ := layout a
  have hit : ob.symm z∈e.source := by
    obtain ⟨p,hp,back⟩ := active
    have target : p∈e.target := by
      have member := (src a).target (inside hp)
      change p ∈ (src a).chart.target at member
      rw [eq] at member
      exact member
    exact back ▸ e.map_target target
  let φ := (e:M→Model) ∘ (ob.symm:Model→M)
  let Ω := ob.target ∩ (ob.symm:Model→M) ⁻¹' e.source
  have smooth : ContDiffOn ℝ ∞ φ Ω := maximalTransition_contDiffOn
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart (cover.source a)) (site.center _) site.scale) (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale)
  have openΩ : IsOpen Ω := ob.isOpen_inter_preimage_symm e.open_source
  have diff := (smooth.contDiffAt (openΩ.mem_nhds ⟨hz,hit⟩)).differentiableAt (by simp)
  refine (layout.observer_germ other a ob hz active).fderiv_eq.trans ?_
  exact (((geometry a).2.2).hasFDerivAt.comp z (diff.hasFDerivAt.sub_const (geometry a).2.1)).fderiv

/-- At a live letter the early atlas transition fee bounds every positive spatial
derivative of its original phase on the observation body. -/
theorem ChargedPhaseLayout.phase_price_of_source_body
    {geometry : Fin U.weight.count → L × CriticalEmbedding.E n × StrongDual ℝ (CriticalEmbedding.E n)}
    (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (a : Fin U.weight.count) (o : L) (z : Model)
    (observed : z∈site.obs o)
    (active : (site.chart o).symm z∈(src a).chart.symm '' (src a).body)
    (N : ℕ) :
    let ob:=site.chart o
    let ξ:=(geometry a).2.2
    let T:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let phase:=chargedPhaseRegister src other (.inl a.val) ∘ (ob.symm:Model→M)
    ContDiffAt ℝ ∞ phase z ∧ ∀k,1≤k→k≤N+1→‖iteratedFDeriv ℝ k phase z‖≤‖ξ‖*T^k := by
  intro ob ξ T phase
  have read : phase=(src a).extension.phase ∘ (ob.symm:Model→M) := by
    simp only [phase,chargedPhaseRegister,dite_eq_left a.isLt]
  have maximal : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have target : z∈ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ observed
  rw [read]
  constructor
  · exact (((src a).extension.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas maximal)).contDiffOn).contDiffAt
        (ob.open_target.mem_nhds target)
  · have jet := ((src a).live_phase_jet o z observed active N).2
    rw [(layout a).2.2.2.1] at jet
    exact jet

/-- At a live letter the early atlas transition fee bounds every positive spatial
derivative of its original phase on the observation body. -/
theorem ChargedPhaseLayout.phase_price
    {geometry : Fin U.weight.count → L × CriticalEmbedding.E n × StrongDual ℝ (CriticalEmbedding.E n)}
    (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (a : Fin U.weight.count) (o : L) (z : Model)
    (observed : z∈site.obs o)
    (active : (site.chart o).symm z∈(site.chart (cover.source a)).symm '' cover.body a)
    (N : ℕ) :
    let ob:=site.chart o
    let ξ:=(geometry a).2.2
    let T:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let phase:=chargedPhaseRegister src other (.inl a.val) ∘ (ob.symm:Model→M)
    ContDiffAt ℝ ∞ phase z ∧ ∀k,1≤k→k≤N+1→‖iteratedFDeriv ℝ k phase z‖≤‖ξ‖*T^k := by
  refine layout.phase_price_of_source_body other a o z observed ?_ N
  obtain ⟨p,hp,back⟩:=active
  refine ⟨p,(layout a).2.2.2.2 hp,?_⟩
  rw [layout.source_chart a]
  exact back

end ChargedPhaseObservation
end Observations

#print axioms ChargedPhaseLayout.source_chart
#print axioms ChargedPhaseLayout.observer_germ
#print axioms ChargedPhaseLayout.observer_jets
#print axioms ChargedPhaseLayout.observer_covector
#print axioms ChargedPhaseLayout.phase_price_of_source_body
#print axioms ChargedPhaseLayout.phase_price

/-- The registered chart and the true body of the primary return determine
its complete axial jet at the sample. The held atlas price is measured at
the original covector, also when the word is read in another chart. -/
theorem _root_.CriticalEmbedding.Endpoint.folded_primary_phase_on_body
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (site : MixedPhysicalSite Key «ι» n M)
    («D» : MixedIntegerWord Key «ι» S F n q) (U : MixedPhysicalWeight Key n M)
    (src : Fin U.weight.count → FixedGaussianMaterial site) (other : Key → M → ℝ) (wave : Key → ℝ)
    (mask : X → ℝ) (named : ∀ a, U.label a=Finsupp.single (Sum.inl a.val) 1)
    (inside : «D».domain ⊆ (site.chart «D».source).target) :
    let L := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let W := «D».withFoldedSource tensor L U U U 0 mask
    let e := site.chart «D».source
    ∀ (cover : MixedPrimaryCover L U) (geometry : Fin U.weight.count → «ι» × X × StrongDual ℝ X),
      ChargedPhaseLayout cover src geometry → ∀ a : Fin U.weight.count, Sum.inl a.val ∈ «D».label.support →
      ∀ x ∈ W.body, x ∈ site.obs «D».source →
      let φ := L.phase «D».source (Sum.inl a.val)
      let cov := (geometry a).2.2
      (φ =ᶠ[𝓝 x] fun y ↦ cov ((site.chart (cover.source a)) (e.symm y)-(geometry a).2.1)) ∧
      ∀ N k : ℕ, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k φ x‖ ≤
          ‖cov‖*(site.atlas.integerPacketTransitionCost site.window site.closed site.inside N)^k := by
  classical
  intro L W e cover geometry layout a letter x used observed φ cov
  have target : x ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff «D».source) _ _ observed
  have support := Endpoint.folded_primary_body_in_registered_support tensor site «D»
    (chargedPhaseRegister src other) wave U mask named inside cover x used target a letter
  have hit : e.symm x ∈ (src a).chart.symm '' (src a).body := by
    obtain ⟨y,hy,back⟩ := support
    refine ⟨y,(layout a).2.2.2.2 hy,?_⟩
    rw [layout.source_chart a]
    exact back
  refine ⟨layout.observer_germ other a e target support,?_⟩
  intro N k first high
  exact (layout.phase_price_of_source_body other a «D».source x observed hit N).2 k first high

#print axioms CriticalEmbedding.Endpoint.folded_primary_phase_on_body

/-- The doubled charged primary has a placed normal component at its true
wavelength. The carrier and its transition price are read on the closed
folded body of the same registered material. The remaining principal is
exactly the projection tested by the ordinary tangential inverse. -/
theorem _root_.CriticalEmbedding.Endpoint.exists_charged_double_of_positive_rows
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) (m : ℕ)
    (R₀ R_B F₀ E₀ V T : ℝ) (hR : 0 ≤ R₀) (hinv : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hV : 0 ≤ V) (hT : 1 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
      (site : MixedPhysicalSite Key «ι» n M)
      («D» : MixedIntegerWord Key «ι» S F n q)
      (U : MixedPhysicalWeight Key n M) (src : Fin U.weight.count → FixedGaussianMaterial site)
      (other : Key → M → ℝ) (later : Key → ℝ) (mask : X → ℝ) (slot : Fin U.weight.count),
      let e := site.chart «D».source
      let w : {s : ℝ // 0 < s} := ⟨site.amplitude^«D».exponent,Real.rpow_pos_of_pos site.positive _⟩
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (w:ℝ),Real.sqrt_pos.2 w.property⟩
      let phase := chargedPhaseRegister src other
      let wave := chargedWaveRegister U.weight.count b later
      let L := site.withMaterialPhases phase wave
      let W := «D».withFoldedSource tensor L U U U 0 mask
      let G := site.G ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow tensor site.slope G «D».frame «D».strength
      let P := fun x ↦ metricKernelProjection met (B x)
      let a := materialIntegerPhase «D».label (L.phase «D».source) (L.wavelength «D».source)
      let rhs := fun (im : Bool) (y : X) ↦ if im then
        (a y).im • W.forcing.1 y+(a y).re • W.forcing.2 y else
        (a y).re • W.forcing.1 y-(a y).im • W.forcing.2 y
      let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) • metricRowCoefficient met (B y) (rhs im y))))
      let principal := fun u v x ↦
        let t := tensor.symm (symmetricSquareProduct X u v)
        (W.forcing.1 x t : ℂ)+Complex.I*(W.forcing.2 x t:ℂ)-
          ((W.forcing.1 x (P x t):ℂ)+Complex.I*(W.forcing.2 x (P x t):ℂ))
      let value := K*max 0 «D».seed
      «D».label = Finsupp.single (.inl slot.val : Key) (2:ℤ) →
      (∀ l, U.label l=Finsupp.single (.inl l.val : Key) 1) →
      ∀ (cover : MixedPrimaryCover L U) (geometry : Fin U.weight.count → «ι» × X × StrongDual ℝ X),
      ChargedPhaseLayout cover src geometry → ‖(geometry slot).2.2‖ ≤ V → site.transition (m+1) ≤ T →
      MixedWordNativeSource tensor «D» L U U U 0 (m+1) mask → IsOpen «D».domain → «D».domain ⊆ e.target →
      «D».samples ⊆ «D».domain → IsCompact «D».outerBody → «D».outerBody ⊆ «D».domain →
      «D».samples ∩ W.body ⊆ site.obs «D».source → (w:ℝ) ≤ 1 → ∀ cG G₀ : ℝ,
      PhysicalSourceRowGeometry tensor site.slope G «D».frame «D».strength «D».domain «D».samples b b (m+1) cG G₀ R₀ R_B F₀ E₀ →
      Nonempty (PlacedIntegerMode site.G e «D».domain «D».samples W.body site.slope w m value (value/(w:ℝ)) 0
        a principal (fun _ _ _ ↦ 0) (ν false) (ν true)) := by
  classical
  obtain ⟨slowFee,hs,buy⟩ := Endpoint.exists_folded_normal_envelope_price_of_positive_rows
    (n:=n) (q:=q) (M:=M) tensor met positive (m+1) R₀ R_B F₀ E₀ hR hinv hF hE
  obtain ⟨K,hK,place⟩ := Endpoint.exists_live_double_normal_mode (n:=n) (q:=q) (M:=M)
    tensor met m slowFee V T hs hV hT
  refine ⟨K,hK,?_⟩
  intro F «ι» _ _ _ site «D» U src other later mask slot e w b phase wave
    L W G B P a rhs ν principal value label named cover geometry layout bounded transition
    native op inside sample compact buffer seen small cG G₀ geo
  have read : phase (.inl slot.val)=(src slot).extension.phase := by
    simp only [phase,chargedPhaseRegister,dite_eq_left slot.isLt]
  have rate : wave (.inl slot.val)=(w:ℝ) := by
    simpa only [wave,chargedWaveRegister,if_pos slot.isLt,b] using Real.sq_sqrt w.property.le
  have bound : ‖(src slot).frequency‖ ≤ V := by
    rw [(layout slot).2.2.2.1]
    exact bounded
  have input := native.folded_input op inside sample small
  exact place site «D» U (src slot) phase wave mask slot label named cover
    (layout slot).2.1 (layout slot).2.2.2.2 read rate bound transition input op inside sample
    compact buffer seen small geo.reading geo.normal
    (buy L «D» U U U 0 mask native op inside sample small cG G₀ geo)

#print axioms CriticalEmbedding.Endpoint.exists_charged_double_of_positive_rows


open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget GlobalEmbedding.Continuation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
/-! The exact prepaid cell source is a second entry, with the same
carrier and normal placement as the positive-row charged double. -/
private theorem exists_folded_normal_envelope_from_input
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) (N : ℕ)
    (R₀ R_B F₀ E₀ : ℝ) (hR : 0 ≤ R₀) (hinv : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
      (site : MixedPhysicalSite Key «ι» n M) («D» : MixedIntegerWord Key «ι» S F n q)
      (U V Z : MixedPhysicalWeight Key n M) (grade : Fin 3) (mask : X → ℝ),
      let W := «D».withFoldedSource tensor site U V Z grade mask
      let e := site.chart «D».source
      let G := site.G ∘ (e.symm : X → M)
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let B := physicalMaterialShapeRow tensor site.slope G «D».frame «D».strength
      let source := fun im : Bool ↦ if im then W.forcing.2 else W.forcing.1
      let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
          ((-1/2:ℝ) • metricRowCoefficient met (B y) (source im y))))
      IntegerReturnInput «D».domain «D».samples «D».outerBody b N «D».seed W.forcing →
      IsOpen «D».domain → «D».domain ⊆ e.target → «D».samples ⊆ «D».domain → site.amplitude^«D».exponent ≤ 1 →
      ∀ (cG G₀ : ℝ), PhysicalSourceRowGeometry tensor site.slope G «D».frame «D».strength «D».domain «D».samples b b N
        cG G₀ R₀ R_B F₀ E₀ →
      ∀ im, ForcingJet N b «D».domain «D».samples (ν im) (fee*max 0 «D».seed) := by
  let Mrow := ‖Coefficients.ReachedShape.assembleShapeRows q tensor‖*R₀
  obtain ⟨liftFee,liftNonneg,buyLift⟩ :=
    ReachedNormal.exists_positive_source_lift (q:=q) tensor N R₀ R_B F₀ E₀ hR hinv hF hE
  obtain ⟨projectionFee,hProj,buyProjection⟩ := Endpoint.exists_physical_projection_positive_jet_price
    (n:=n) (q:=q) met positive Mrow R_B N
  let price := (2:ℝ)^N*liftFee*(1/2*(1+(2:ℝ)^N*projectionFee))
  have priceNonneg : 0 ≤ price := by dsimp only [price]; positivity
  refine ⟨price,priceNonneg,?_⟩
  intro F «ι» _ _ _ site «D» U V Z grade mask W e G b B source ν input op inside sample small cG G₀ geo im
  have narrow : (b:ℝ) ≤ 1 := by simpa only [b,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have lift := buyLift b narrow site.slope cG G₀ G «D».frame «D».strength «D».domain «D».samples op sample geo
  have projection := buyProjection b «D».domain «D».samples B op sample geo.onto geo.rowSmooth
    (fun k h hk x hx ↦ (ReachedNormal.material_positive tensor geo op sample k h hk x hx).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR narrow)
        (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows q tensor)))) geo.inverse
  have cov : ForcingJet N b «D».domain «D».samples (source im) (max 0 «D».seed) := by
    cases im
    · exact ⟨input.1,input.1.of_le (by simp),le_max_left _ _,
        fun k hk x hx ↦ ((input.2.2.2 k hk x hx).1).trans (le_max_right _ _)⟩
    · exact ⟨input.2.1,input.2.1.of_le (by simp),le_max_left _ _,
        fun k hk x hx ↦ ((input.2.2.2 k hk x hx).2).trans (le_max_right _ _)⟩
  have result := normal_position_jet_from_synthesis tensor met site.slope G «D».frame «D».strength
    (source im) op sample geo.onto projection lift cov
  exact result.increase (le_of_eq (by dsimp only [price]; ring))

theorem _root_.CriticalEmbedding.Endpoint.exists_charged_double_of_paid_source
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) (m : ℕ)
    (R₀ R_B F₀ E₀ V T : ℝ) (hR : 0 ≤ R₀) (hinv : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hV : 0 ≤ V) (hT : 1 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
      (site : MixedPhysicalSite Key «ι» n M)
      («D» : MixedIntegerWord Key «ι» S F n q)
      (U : MixedPhysicalWeight Key n M) (src : Fin U.weight.count → FixedGaussianMaterial site)
      (other : Key → M → ℝ) (later : Key → ℝ) (mask : X → ℝ) (slot : Fin U.weight.count),
      let e := site.chart «D».source
      let w : {s : ℝ // 0 < s} := ⟨site.amplitude^«D».exponent,Real.rpow_pos_of_pos site.positive _⟩
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (w:ℝ),Real.sqrt_pos.2 w.property⟩
      let phase := chargedPhaseRegister src other
      let wave := chargedWaveRegister U.weight.count b later
      let L := site.withMaterialPhases phase wave
      let W := «D».withFoldedSource tensor L U U U 0 mask
      let G := site.G ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow tensor site.slope G «D».frame «D».strength
      let P := fun x ↦ metricKernelProjection met (B x)
      let a := materialIntegerPhase «D».label (L.phase «D».source) (L.wavelength «D».source)
      let rhs := fun (im : Bool) (y : X) ↦ if im then
        (a y).im • W.forcing.1 y+(a y).re • W.forcing.2 y else
        (a y).re • W.forcing.1 y-(a y).im • W.forcing.2 y
      let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) • metricRowCoefficient met (B y) (rhs im y))))
      let principal := fun u v x ↦
        let t := tensor.symm (symmetricSquareProduct X u v)
        (W.forcing.1 x t : ℂ)+Complex.I*(W.forcing.2 x t:ℂ)-
          ((W.forcing.1 x (P x t):ℂ)+Complex.I*(W.forcing.2 x (P x t):ℂ))
      let value := K*max 0 «D».seed
      «D».label = Finsupp.single (.inl slot.val : Key) (2:ℤ) →
      (∀ l, U.label l=Finsupp.single (.inl l.val : Key) 1) →
      ∀ (cover : MixedPrimaryCover L U) (geometry : Fin U.weight.count → «ι» × X × StrongDual ℝ X),
      ChargedPhaseLayout cover src geometry → ‖(geometry slot).2.2‖ ≤ V → site.transition (m+1) ≤ T →
      IntegerReturnInput «D».domain «D».samples «D».outerBody b (m+1) «D».seed W.forcing →
      IsOpen «D».domain → «D».domain ⊆ e.target →
      «D».samples ⊆ «D».domain → IsCompact «D».outerBody → «D».outerBody ⊆ «D».domain →
      «D».samples ∩ W.body ⊆ site.obs «D».source → (w:ℝ) ≤ 1 → ∀ cG G₀ : ℝ,
      PhysicalSourceRowGeometry tensor site.slope G «D».frame «D».strength «D».domain «D».samples b b (m+1) cG G₀ R₀ R_B F₀ E₀ →
      Nonempty (PlacedIntegerMode site.G e «D».domain «D».samples W.body site.slope w m value (value/(w:ℝ)) 0
        a principal (fun _ _ _ ↦ 0) (ν false) (ν true)) := by
  classical
  obtain ⟨slowFee,hs,buy⟩ := exists_folded_normal_envelope_from_input
    (n:=n) (q:=q) (M:=M) tensor met positive (m+1) R₀ R_B F₀ E₀ hR hinv hF hE
  obtain ⟨K,hK,place⟩ := Endpoint.exists_live_double_normal_mode (n:=n) (q:=q) (M:=M)
    tensor met m slowFee V T hs hV hT
  refine ⟨K,hK,?_⟩
  intro F «ι» _ _ _ site «D» U src other later mask slot e w b phase wave
    L W G B P a rhs ν principal value label named cover geometry layout bounded transition
    input op inside sample compact buffer seen small cG G₀ geo
  have read : phase (.inl slot.val)=(src slot).extension.phase := by
    simp only [phase,chargedPhaseRegister,dite_eq_left slot.isLt]
  have rate : wave (.inl slot.val)=(w:ℝ) := by
    simpa only [wave,chargedWaveRegister,if_pos slot.isLt,b] using Real.sq_sqrt w.property.le
  have bound : ‖(src slot).frequency‖ ≤ V := by
    rw [(layout slot).2.2.2.1]
    exact bounded
  exact place site «D» U (src slot) phase wave mask slot label named cover
    (layout slot).2.1 (layout slot).2.2.2.2 read rate bound transition input op inside sample
    compact buffer seen small geo.reading geo.normal
    (buy L «D» U U U 0 mask input op inside sample small cG G₀ geo)


/-- The actual selected quadratic cells already buy a source on the
same (positive integer-label) word. Keep that purchase rather than
requiring a global timetable of every primary letter on the cell. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_quadratic_prepaid_input
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Key «ι» n M) («D» : MixedIntegerWord Key «ι» S F n q)
    (U : MixedPhysicalWeight Key n M) (mask : X → ℝ) (N : ℕ)
    (cut first second third : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (op : IsOpen «D».domain) (inside : «D».domain ⊆ (site.chart «D».source).target)
    (closed : IsClosed «D».outerBody) (seen : «D».outerBody ⊆ «D».samples)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0)
    (small : site.amplitude^«D».exponent ≤ 1)
    (tables : ∀ z ∈ «D».samples, MixedCellPointTables «D» site U U U 0 N mask cut first second third τ z) :
    let W := «D».prepaidMaterialCell tensor site U U U 0 mask N cut first second third τ
    0 < W.seed ∧ IntegerReturnInput W.domain W.samples W.outerBody
      (Real.sqrt (site.amplitude^W.exponent)) N W.seed
      (W.withFoldedSource tensor site U U U 0 mask).forcing := by
  intro W
  obtain ⟨pos,input,_⟩ := «D».prepaidMaterialCell_input tensor site U U U 0 N mask cut first second third τ
    hτ op inside closed seen off small tables
  exact ⟨pos,input⟩

#print axioms CriticalEmbedding.Endpoint.exists_charged_double_of_paid_source
#print axioms CriticalEmbedding.Endpoint.charged_quadratic_prepaid_input

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
