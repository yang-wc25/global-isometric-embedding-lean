import CriticalEmbedding.Convergence.PhysicalReachedFoldedPlacement
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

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
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget GlobalEmbedding.Continuation


/-- Every letter of a charged first Gram word is actually in its primary
support at a point of the closed folded body. Closure causes no loss since
the registered primary support is closed on the manifold. -/
theorem _root_.CriticalEmbedding.Endpoint.folded_primary_body_in_registered_support
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (site : MixedPhysicalSite Key «ι» n M)
    («D» : MixedIntegerWord Key «ι» S F n q) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (U : MixedPhysicalWeight Key n M) (mask : X → ℝ)
    (named : ∀ a, U.label a=Finsupp.single (Sum.inl a.val) 1)
    (inside : «D».domain ⊆ (site.chart «D».source).target) :
    let L := site.withMaterialPhases phase wave
    let W := «D».withFoldedSource tensor L U U U 0 mask
    let e := site.chart «D».source
    ∀ cover : MixedPrimaryCover L U, ∀ x ∈ W.body, x ∈ e.target →
      ∀ a : Fin U.weight.count, Sum.inl a.val ∈ «D».label.support →
        e.symm x ∈ (site.chart (cover.source a)).symm '' cover.body a := by
  classical
  intro L W e cover x body target a letter
  by_contra off
  let K := (site.chart (cover.source a)).symm '' cover.body a
  let O := e.target ∩ (e.symm : X → M) ⁻¹' Kᶜ
  have openO : IsOpen O := e.isOpen_inter_preimage_symm (cover.closed a).isOpen_compl
  have atX : O ∈ 𝓝 x := openO.mem_nhds ⟨target,off⟩
  change x ∈ closure {y | y ∈ «D».domain ∧ (W.forcing.1 y ≠ 0 ∨ W.forcing.2 y ≠ 0)} at body
  obtain ⟨y,here,solve,nonzero⟩ := (mem_closure_iff_nhds.mp body) O atX
  have vanish (u v : X) : foldedIntegerSource (L.forcing U U U 0 «D».source u v y) «D».label = 0 := by
    by_contra nz
    obtain ⟨P,op,valid,mem,read⟩ :=
      exists_local_primary_palette L U cover «D».source y (inside solve)
    have spec := physicalGrid_source_spectrum L U U U 0 cover (fun _ : Unit ↦ «D».source)
      (fun _ ↦ P) (fun _ ↦ op) (fun _ ↦ valid) (by simp) (by simp) () y mem u v
    let pal := fourierCellPrimaryPalette L U cover «D».source P
    have word : «D».label ∈ integerPrimaryWords pal 2 := by
      by_contra absent
      have opposite : -«D».label ∉ integerPrimaryWords pal 2 := fun yes ↦
        absent (by simpa using integerPrimaryWords_neg yes)
      obtain ⟨p₁,q₁⟩ := spec _ absent
      obtain ⟨p₂,q₂⟩ := spec _ opposite
      have present := (foldedIntegerSource_ne_zero_iff _ _).1 nz
      simp [p₁,p₂,q₁,q₂] at present
    obtain ⟨b,hb,body⟩ := read _ ((integerPrimaryWords_support_mass word).1 letter)
    have namedKey : cover.primary b = Sum.inl b.val := by
      by_contra ne
      have r : U.label b (Sum.inl b.val) = 1 := by rw [named,Finsupp.single_eq_same]
      rcases cover.label b with p | p <;>
        rw [p,Finsupp.single_eq_of_ne (Ne.symm ne)] at r <;> norm_num at r
    have equal : b = a := Fin.ext (Sum.inl.inj (namedKey.symm.trans hb))
    subst b
    exact here.2 body
  have all (u v : X) : integerReturnPrincipal tensor W.forcing u v y = 0 := by
    have read := «D».withFoldedSource_reads tensor site phase wave U U U 0 mask inside «D».source y solve
      (e.map_target (inside solve)) u v
    let T := (e : M → X) ∘ (e.symm : X → M)
    change integerReturnPrincipal tensor W.forcing u v y = (mask y : ℂ)*
      (foldedIntegerSource (L.forcing U U U 0 «D».source (fderiv ℝ T y u) (fderiv ℝ T y v) (T y)) «D».label+
       foldedIntegerSource (L.forcing U U U 0 «D».source (fderiv ℝ T y v) (fderiv ℝ T y u) (T y)) «D».label)/2 at read
    have self : T y = y := e.right_inv (inside solve)
    simpa only [self,vanish,add_zero,mul_zero,zero_div] using read
  have zero := integerReturnPrincipal_zero_at tensor W.forcing y all
  exact nonzero.elim (fun h ↦ h zero.1) (fun h ↦ h zero.2)

#print axioms CriticalEmbedding.Endpoint.folded_primary_body_in_registered_support

/-- A single live material determines the measured phase on every observer.
No global list of samples or atlas of candidate labels is needed. -/
theorem _root_.CriticalEmbedding.Convergence.FixedGaussianMaterial.live_phase_jet
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M}
    (mat : FixedGaussianMaterial site) (o : «ι») (x : X) (obs : x ∈ site.obs o)
    (hit : (site.chart o).symm x ∈ mat.chart.symm '' mat.body)
    (N : ℕ) :
    let ob := site.chart o
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let φ := mat.extension.phase ∘ (ob.symm : X → M)
    (φ =ᶠ[𝓝 x] fun y ↦ mat.frequency (mat.chart (ob.symm y) - mat.center)) ∧
    ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k φ x‖ ≤ ‖mat.frequency‖*T^k := by
  intro ob T φ
  have target : x ∈ ob.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ obs
  obtain ⟨p,hp,back⟩ := hit
  have boundary : ob.symm x ∈ mat.chart.source := back ▸ mat.chart.map_target (mat.target hp)
  have live : mat.chart (ob.symm x) ∈ mat.body := by
    rw [← back,mat.chart.right_inv (mat.target hp)]
    exact hp
  have inWindow : ob.symm x ∈ site.window mat.source := by
    rw [← back]; exact mat.window (Set.mem_image_of_mem _ hp)
  let g := (mat.chart : M → X) ∘ (ob.symm : X → M)
  have maximal (i : «ι») : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have smooth : ContDiffAt ℝ ∞ g x :=
    (maximalTransition_contDiffOn (maximal mat.source) (maximal o)).contDiffAt
      ((ob.isOpen_inter_preimage_symm mat.chart.open_source).mem_nhds ⟨target,boundary⟩)
  have localPhase : φ =ᶠ[𝓝 x] fun y ↦ mat.frequency (mat.chart (ob.symm y) - mat.center) :=
    (mat.extension.observed_germ ob target boundary live).symm
  let ξ := mat.frequency
  let F := ((ξ : X → ℝ) ∘ g) - (fun _ : X ↦ ξ mat.center)
  have germ : φ =ᶠ[𝓝 x] F := by
    filter_upwards [localPhase] with y hy
    change φ y = mat.frequency (mat.chart (ob.symm y)) - mat.frequency mat.center
    rw [hy, map_sub]
  refine ⟨localPhase,?_⟩
  intro k one enough
  have linear : ContDiffAt ℝ ∞ ((ξ : X → ℝ) ∘ g) x := ξ.contDiff.contDiffAt.comp x smooth
  have linK : ContDiffAt ℝ k ((ξ : X → ℝ) ∘ g) x := linear.of_le (by simp)
  have jet : iteratedFDeriv ℝ k F x = ξ.compContinuousMultilinearMap (iteratedFDeriv ℝ k g x) := by
    rw [show F=((ξ:X→ℝ) ∘ g) - (fun _ : X ↦ ξ mat.center) from rfl,
      iteratedFDeriv_sub_apply linK contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : k≠0) (ξ mat.center),
      Pi.zero_apply,sub_zero,ξ.iteratedFDeriv_comp_left smooth (by simp)]
  have chart := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds,jet]
  exact (ξ.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_left
    (chart.2 site.center site.scale site.smallScale mat.source o x obs inWindow k one (by omega)) (norm_nonneg ξ))

/-- Pricing and strain require a smooth synthesized envelope but not a
globally smooth normal gauge. Only the pointwise normal reading and the
supplied integer input are used below. -/
theorem _root_.CriticalEmbedding.Endpoint.exists_live_double_normal_mode
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (m : ℕ) (slowFee V T : ℝ) (hs : 0 ≤ slowFee) (hV : 0 ≤ V) (hT : 1 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
      (site : MixedPhysicalSite Key «ι» n M)
      («D» : MixedIntegerWord Key «ι» S F n q)
      (U : MixedPhysicalWeight Key n M) (mat : FixedGaussianMaterial site)
      (phase : Key → M → ℝ) (wave : Key → ℝ) (mask : X → ℝ) (slot : Fin U.weight.count),
      let e := site.chart «D».source
      let w : {s : ℝ // 0 < s} := ⟨site.amplitude^«D».exponent,Real.rpow_pos_of_pos site.positive _⟩
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (w:ℝ),Real.sqrt_pos.2 w.property⟩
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
      ∀ cover : MixedPrimaryCover L U, mat.source = cover.source slot →
      cover.body slot ⊆ mat.body → phase (.inl slot.val) = mat.extension.phase →
      wave (.inl slot.val) = (w:ℝ) → ‖mat.frequency‖ ≤ V → site.transition (m+1) ≤ T →
      IntegerReturnInput «D».domain «D».samples «D».outerBody b (m+1) «D».seed W.forcing →
      IsOpen «D».domain → «D».domain ⊆ e.target →
      «D».samples ⊆ «D».domain → IsCompact «D».outerBody → «D».outerBody ⊆ «D».domain →
      «D».samples ∩ W.body ⊆ site.obs «D».source → (w:ℝ) ≤ 1 →
      (∀ y ∈ «D».domain, PhysicalRowReading tensor site.slope G «D».frame «D».strength B y) →
      (∀ y ∈ «D».domain, ∀ t, «D».frame y («D».strength y t) ∈
        (LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ) →
      (∀ im : Bool, ForcingJet (m+1) b «D».domain «D».samples
        (fun y ↦ «D».frame y («D».strength y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
          ((-1/2:ℝ) • metricRowCoefficient met (B y) ((if im then W.forcing.2 else W.forcing.1) y)))))
        (slowFee*max 0 «D».seed)) →
      Nonempty (PlacedIntegerMode site.G e «D».domain «D».samples W.body site.slope w m value (value/(w:ℝ)) 0
        a principal (fun _ _ _ ↦ 0) (ν false) (ν true)) := by
  classical
  let Mφ := 2*(V*T^(m+2))
  let C := GlobalEmbedding.Continuation.euclideanTargetCoordinateCost (criticalDim n)*
    GlobalEmbedding.Paper.incrementsFastMultiplierConstant (m+1) Mφ
  let fee := 2*(max 0 C*slowFee)
  have nn : 0 ≤ fee := mul_nonneg (by norm_num) (mul_nonneg (le_max_left _ _) hs)
  refine ⟨fee,nn,?_⟩
  intro F «ι» _ _ _ site «D» U mat phase wave mask slot e w b
    L W G B P a rhs ν principal value label named cover source inMat phaseSlot waveSlot bounded transition input op inside sample
    compact buffer seen small rowRead normal envelope
  let key := (Sum.inl slot.val : Key)
  let φ := L.phase «D».source key
  let ψ := fun y : X ↦ (2:ℝ) • φ y
  let live := «D».samples ∩ W.body
  have liveIn : live ⊆ «D».domain := fun _ hx ↦ sample hx.1
  have b1 : (b:ℝ) ≤ 1 := by simpa only [b,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have atlas : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have fixed : φ = mat.extension.phase ∘ (e.symm : X → M) :=
    congrArg (fun f : M → ℝ ↦ f ∘ (e.symm : X → M)) phaseSlot
  have fReg : ContDiffOn ℝ ∞ φ «D».domain := by
    rw [fixed]
    exact (mat.extension.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas atlas)).contDiffOn.mono inside
  have ψreg : ContDiffOn ℝ ∞ ψ «D».domain := fReg.const_smul 2
  have mark : key ∈ «D».label.support := by simp [label,key]
  have phasePrice (k : ℕ) (hk : k < m+1) (x : X) (hx : x ∈ live) :
      (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ψ x‖ ≤ Mφ := by
    obtain ⟨p,hp,back⟩ := Endpoint.folded_primary_body_in_registered_support tensor site «D» phase wave U mask
      named inside cover x hx.2 (inside (sample hx.1)) slot mark
    have hit : e.symm x ∈ mat.chart.symm '' mat.body := by
      exact ⟨p,inMat hp,by simpa only [FixedGaussianMaterial.chart,source] using back⟩
    have actual := (CriticalEmbedding.Convergence.FixedGaussianMaterial.live_phase_jet
      mat «D».source x (seen hx) hit (m+1)).2 (k+1) (by omega) (by omega)
    change ‖iteratedFDeriv ℝ (k+1) (mat.extension.phase ∘ (e.symm : X → M)) x‖ ≤
        ‖mat.frequency‖*site.transition (m+1)^(k+1) at actual
    rw [← fixed] at actual
    have ζ : 0 ≤ site.transition (m+1) := zero_le_one.trans
      (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside (m+1)).1
    have scale : site.transition (m+1)^(k+1) ≤ T^(m+2) :=
      (pow_le_pow_left₀ ζ transition _).trans (pow_le_pow_right₀ hT (by omega))
    have read : ‖iteratedFDeriv ℝ (k+1) φ x‖ ≤ V*T^(m+2) :=
      actual.trans (mul_le_mul bounded scale (pow_nonneg ζ _) hV)
    have atX : ContDiffAt ℝ (k+1) φ x := (fReg.contDiffAt (op.mem_nhds (liveIn hx))).of_le (by simp)
    change (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ((2:ℝ) • φ) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply atX,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ b.property.le b1) (mul_nonneg (by norm_num) (norm_nonneg _))).trans
      (by simpa only [one_mul,Mφ] using mul_le_mul_of_nonneg_left read (by norm_num : (0:ℝ) ≤ 2))
  have angle (y : X) : a y = Complex.exp (((ψ y/(w:ℝ):ℝ):ℂ)*Complex.I) := by
    have atKey : L.wavelength «D».source (.inl slot.val) = (w:ℝ) := waveSlot
    have addAngles : (∑ l ∈ «D».label.support, («D».label l:ℝ)*L.phase «D».source l y/L.wavelength «D».source l) =
        ψ y/(w:ℝ) := by
      rw [label]
      simp [atKey,ψ,φ,key,smul_eq_mul]
    rw [mul_comm _ Complex.I,←addAngles]
    exact congrFun (integer_carrier_product_eq_exp «D».label (L.phase «D».source) (L.wavelength «D».source)) y
  exact Endpoint.place_folded_normal_mode tensor met m slowFee Mφ L W ψ
    ψreg phasePrice angle input op inside sample compact buffer small rowRead normal envelope

#print axioms CriticalEmbedding.Endpoint.exists_live_double_normal_mode
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
