import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Endpoint.NativeOriginalCubature

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1
universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)

section RegisteredMixedCenterPlacement

open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
  (Rᵣ : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
    (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
  (Eᵣ : ReachedGaussianPartition Rᵣ)

/-- The two positive Gaussian moment tables serve every occupied solving cell.
Each mixed word reads its determinant on the same nodes that built the two
charged phase registers and their buffered covers. -/
theorem ReachedGaussianPartition.exists_registered_mixed_cell_draws [DecidableEq L] {I : Type*} [Fintype I] [DecidableEq I]
    (order p N sheets degree slots:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (widthEq:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (within:∀t,Real.sqrt (site.amplitude^(x t))≤(w:ℝ))
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (wide:∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (A δ fee tolerance:ℝ) (hA:1≤A) (hδ:0<δ) (feeNN:0≤fee) (tol:0<tolerance)
    (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (widths : ∀ i, Eᵣ.width i ≤ 16*(w:ℝ)) (reserve : ℝ≥0) (hr : 0 < reserve)
    (strata : ∀ i : ↥Eᵣ.labels, RadialMomentStrata (arity i) degree slots reserve) :
    let entry:=(exists_charged_lattice_reference_entry_with_span par A δ fee tolerance hA hδ feeNN tol).choose
    let e:=blockExponent stage
    let h₀:=site.amplitude
    let span:=(A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let halo:=span*h₀^(e/2-par.β)
    let b:{s:ℝ//0<s}:=⟨Real.sqrt (h₀^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Node:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let center:=fun a:Node=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=chargedVisibleClusterZone site.chart (fun a:Node=>owner a.2.1.val) center
      (fun a:Node=>(Rᵣ a.2.1.val).packet.window) halo
    h₀ ≤ entry →
    let Θ:=fun a:Node=>radialMomentBody (arity a.2.1)
    let μ:=fun a:Node=>radialMomentHaar (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n⌉₊
    ∀(basis:QuarticStratumTest Node→I→StrongDual ℝ X) (rows:QuarticStratumTest Node→I→S)
      (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Node,∀a,Θ a→StrongDual ℝ X)
      (wave:Node→ℝ) (fast:QuarticStratumTest Node→ℝ) (ordinary mixed:ℝ) (one two:ℝ≥0),
      (∀e a,Measurable (freq e a)) →
      (∀a,(μ a).real (spectralFailure (ratio a) ordinary)≤one) →
      (∀(s:Fin 4→Fin 3)(l:Fin 4→Node),(some s,l)∈registeredClusterTests zone→
        let e:QuarticStratumTest Node:=(some s,l)
        let m:=quarticOccurrenceWord s l
        let c:=fun i=>(m i:ℝ)*(fast e/wave i)
        ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ X,
          ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift+c a • freq e a x.1+c b • freq e b x.2)).det| ≤ mixed}≤two) →
      Real.exp 1*((one:ℝ)/reserve+(two:ℝ)/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 →
      ∃packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
        let draw:=fun a:Node=>(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
        (∀a,a∈zone a→draw a∉spectralFailure (ratio a) ordinary) ∧
        ∀(other:Fin 2→(ℕ⊕ℕ)→M→ℝ) (later:Fin 2→(ℕ⊕ℕ)→ℝ),
      let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
      let atoms:=fun t i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets t ⟨i,index t i l⟩)
      let prim:=fun t i=>Eᵣ.chargedGridPrimary Rᵣ order p C par (band t) i (d t) (step t)
      let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
      let lay:=fun t:Fin 2=>Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),
        Fin 1×Fin slots
      let room:=fun (t:Fin 2) (l:Fin (U t).weight.count)=>((Fintype.equivFin (lay t)).symm l).1.1
      let ticket:=fun a:Node=>Fintype.equivFin (lay a.1)
        ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩
      ∃(src:∀t:Fin 2,Fin (U t).weight.count→FixedGaussianMaterial site)
        (cover:∀t:Fin 2,MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (src t) (other t))
          (chargedWaveRegister (U t).weight.count (d t) (later t))) (U t)),
        (∀t,(cover t).countRate=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).coefficient ∧
          (cover t).loss=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).loss*
            ⟨par.β,par.beta_pos.le⟩ ∧ Eᵣ.ChargedBufferedLayout Rᵣ (cover t) (src t)
              (Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)) (room t)) ∧
        ∀(origins:L→X) (o:L) (idx:Fin n→ℤ),
          (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
          2*materialGridRadius n b≤site.atlas.radius →
          let occupied:=Finset.univ.filter fun a:Node=>∃z∈nativeGridPaletteWindow site origins b o idx,
            (site.chart o).symm z∈(site.chart ((cover a.1).source (ticket a))).symm '' (cover a.1).body (ticket a)
          ∀m:Node→₀ℤ,m∈integerPrimaryWords occupied 4 → 2≤m.support.card →
            ∃sign:Fin 4→Fin 3,∃ℓ:Fin 4→Node,
              (some sign,ℓ)∈registeredClusterTests zone ∧ quarticOccurrenceWord sign ℓ=m ∧
              (∀j,ℓ j∈m.support) ∧
              let test : QuarticStratumTest Node := (some sign,ℓ)
              mixed < |(nativeRegisteredPencilMatrix tensor (basis test) (rows test)
                (∑ a∈m.support,((m a:ℝ)*(fast test/wave a)) • freq test a (draw a))).det| := by
  classical
  intro entry e h₀ span halo b d Sites Node center zone low Θ μ roomCap cap
    basis rows ratio freq wave fast ordinary mixed one two measurable singlePrice pairPrice dependency
  obtain ⟨hn,hw,layouts⟩ := Eᵣ.charged_visible_radial_cell_words Rᵣ order p N sheets degree slots C par
    x band step spacing w widthEq within bumps wide siteSmall sheetBound cut rate value positive early admitted
    arity selected A δ fee tolerance hA hδ feeNN tol compare carried low
  obtain ⟨packets,single,passed,_⟩ := Eᵣ.registered_visible_radial_moment_grids Rᵣ w bumps widths
    step degree slots sheets reserve sheetBound arity selected hr strata halo hn hw basis rows ratio freq
    wave fast ordinary mixed one two measurable singlePrice pairPrice dependency
  refine ⟨packets,single,?_⟩
  intro other later index atoms prim U lay room ticket
  obtain ⟨src,cover,layout,visible⟩ := layouts packets other later
  refine ⟨src,cover,layout,?_⟩
  intro origins o idx active observed occupied m hm multiple
  obtain ⟨sg,letters,tested,word,retained⟩ := (visible origins o idx active observed m hm).2 multiple
  refine ⟨sg,letters,tested,word,retained,?_⟩
  simpa only [word] using passed sg letters tested

#print axioms ReachedGaussianPartition.exists_registered_mixed_cell_draws

/-- A carrier returned by the registered-band purchase gives the two physical
positions on the grid cutoff. The lower weights enter through their measured
velocity windows. The scalar inverse fees are fixed before the cell is chosen. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridCarrierSource.exists_prepaid_placed_grid_word
    {Idx F : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis Idx ℝ (StrongDual ℝ X))
    (basis : Module.Basis Idx ℝ F) (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (R : MixedInverseRates) (cost : MaterialGridKernelCosts) (m depth : ℕ)
    (origins : L → X) (b : {s:ℝ // 0<s}) (o : L) (idx : Fin n → ℤ)
    (label : (ℕ⊕ℕ) →₀ ℤ) (x Δ : ℝ) (hd : 0 < Δ) (h1 : Δ ≤ 1)
    (mass : (∑ l∈label.support, |(label l:ℝ)|) ≤ 4)
    (size : materialGridRadius n b ≤ (cost.spectralFraction j dual basis R:ℝ)*Δ)
    (small : (b:ℝ) ≤ 1) (fit : Real.sqrt (site.amplitude^x) ≤ b)
    (source : MaterialGridCarrierSource (q:=q) site j dual basis R cost (m+3+depth) o label
      (nativeGridCenter (origins o) b idx) (materialGridRadius n b) x Δ) :
    let N := m+3+depth
    let rates := (MaterialGridKernelCosts.rates basis R).buffered
    let fees := mixedUnitFees (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) j dual basis rates m depth
    let cut := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N)
    let mask := physicalGridMask site.atlas site.center site.scale origins b o idx ∘
      ((site.chart o).symm : X → M)
    let ell : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ word : MixedIntegerWord (ℕ⊕ℕ) L S F n q,
      MaterialGridWordReceipt site j dual basis R cost N origins b o idx label x Δ source word ∧
      ∀ (U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (grade : Fin 3)
        (primary second third : ForcingSeedRate) (τ : ℝ), 0 ≤ τ →
        (∀ z ∈ site.obs o, site.observedVelocityWindow U o N ell primary τ 0 z) →
        (1 ≤ grade.val → ∀ z ∈ site.obs o, site.observedVelocityWindow V o N ell second τ 1 z) →
        (2 ≤ grade.val → ∀ z ∈ site.obs o, site.observedVelocityWindow Z o N ell third τ 2 z) →
        let actual := word.prepaidMaterialCell j site U V Z grade mask N cut primary second third τ
        actual.sourcePlaced j (site.chart o) site.G m depth site.slope site.amplitude fees.1 fees.2 ∧
          (site.chart o).symm '' actual.body ⊆ tsupport (physicalGridMask site.atlas site.center site.scale
            origins b o idx) := by
  classical
  intro N rates fees cut mask ell
  obtain ⟨word,receipt⟩ := exists_materialGridWordReceipt site j dual basis R cost N origins b o idx label
    x Δ hd h1 mass size source
  refine ⟨word,receipt,?_⟩
  intro U V Z grade primary second third τ nonnegative first priorSecond priorThird actual
  have raw := receipt.raw
  have whereRead := receipt.origin
  subst o
  have narrow : site.amplitude^word.exponent ≤ 1 := by
    rw [receipt.exponent,←Real.sq_sqrt (Real.rpow_nonneg site.positive.le x)]
    simpa using pow_le_pow_left₀ (Real.sqrt_nonneg _) (fit.trans small) 2
  have outside (y : X) (hy : y ∈ word.domain) (off : y ∉ word.outerBody) : mask y = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ off (receipt.maskSupport ⟨hy,h⟩))).eq_of_nhds
  have tables (z : X) (hz : z ∈ word.samples ∩ tsupport mask) :
      MixedCellPointTables word site U V Z grade N mask cut primary second third τ z := by
    have inBody : z ∈ physicalGridSourceBody site.atlas site.center site.scale origins b word.source idx := by
      rw [←receipt.samples]
      exact hz.1
    have obs := receipt.observed hz.1
    apply Nonempty.some
    apply word.observedGridPointTable site origins b idx N small (by rwa [receipt.exponent])
      raw.openDomain raw.inChart z (receipt.solving hz.1) inBody U V Z grade primary second third τ
    · simpa only [receipt.exponent] using first z obs
    · exact fun h ↦ by simpa only [receipt.exponent] using priorSecond h z obs
    · exact fun h ↦ by simpa only [receipt.exponent] using priorThird h z obs
  have paid := word.prepaid_geometry_of_mask_samples j dual basis site rates U V Z grade N mask
    cut primary second third τ nonnegative raw outside narrow tables
  have placed := (mixedUnitFees_spec (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) j dual basis rates m depth).2.2 actual
    (site.chart word.source) (nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) _ _) site.G
    (contMDiff_const_rescale site.reference site.smooth (site.scale:ℝ)⁻¹) site.slope site.amplitude
    site.slope_ne site.positive (show 0 < word.determinant by rw [receipt.determinant]; exact half_pos hd) narrow paid
  refine ⟨placed,?_⟩
  have support : actual.body ⊆ word.outerBody :=
    mixedWordBody_subset actual.forcing paid.compact.isClosed paid.input.2.2.1
  rw [←receipt.physicalSupport]
  exact Set.image_mono support

#print axioms CriticalEmbedding.Convergence.MaterialGridCarrierSource.exists_prepaid_placed_grid_word

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- A compact family of registered graph rows has one determinant conversion price.
The two registered bases, the fixed receiver bases and the pivot window set the
price before the receiver chooses an isometry of its actual kernel. -/
theorem registered_graph_to_material_grid_det_price
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker) (window : Set (S →L[ℝ] CriticalEmbedding.E q))
    (compact : IsCompact window) (pivots : ∀ B ∈ window, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ B ∈ window, ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let rows := fun (B : S →L[ℝ] CriticalEmbedding.E q) (i : Idx) ↦
    rankQKernelGraph base B (registeredRows i)
  have reg : ContinuousOn (fun B ↦ ‖rows B‖) window := by
    apply ContinuousOn.norm
    apply continuousOn_pi.mpr
    intro l B hB
    have inv := (pivots B hB).contDiffAt_map_inverse.comp B (rankQBlockA_contDiff base).contDiffAt
    have smooth : ContDiffAt ℝ ∞ (rankQKernelGraph base) B := by
      unfold rankQKernelGraph
      exact contDiffAt_const.sub (contDiffAt_const.clm_comp (inv.clm_comp (rankQBlockN_contDiff base).contDiffAt))
    exact (smooth.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨bound,hbound⟩ := compact.bddAbove_image reg
  let positiveBound := max 0 bound
  let A := fun (v : Idx → F) ↦ (fun i k ↦ (basis.coord k).toContinuousLinearMap (v i) : Matrix Idx Idx ℝ)
  let T : Matrix Idx Idx ℝ := fun k l ↦ dual.repr (registeredDual l) k
  have continuousPrice : Continuous (fun v : Idx → F ↦ |(A v).det*T.det|) := by
    apply Continuous.abs
    apply Continuous.mul _ continuous_const
    simp only [A,Matrix.det_apply']
    fun_prop
  obtain ⟨price,cap⟩ := (isCompact_closedBall (0 : Idx → F) positiveBound).bddAbove_image
    continuousPrice.continuousOn
  refine ⟨max 1 price,le_max_left _ _,?_⟩
  intro B hB frame ξ
  have orth : base.rangeᗮ = ⊥ := by simp [show base.range=⊤ from LinearMap.range_eq_top.mpr onto]
  have inKernel (l : Idx) : rows B l ∈ B.ker := by
    apply (rankQKernelGraph_mem_ker_iff base B (pivots B hB) (registeredRows l)).mpr
    apply Subtype.ext
    have vanishes := orth.le (rankQSchur base B (registeredRows l)).property
    simpa using vanishes
  let coords := fun l ↦ frame ⟨rows B l,inKernel l⟩
  have actualNorm : ‖rows B‖ ≤ positiveBound := (hbound ⟨B,hB,rfl⟩).trans (le_max_right _ _)
  have close : coords ∈ Metric.closedBall (0 : Idx → F) positiveBound := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (le_max_left 0 bound)]
    intro l
    change ‖frame ⟨rows B l,inKernel l⟩‖ ≤ _
    rw [frame.norm_map]
    exact (norm_le_pi_norm (rows B) l).trans actualNorm
  let cols := B.ker.subtypeL.comp frame.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have repr (l : Idx) : rows B l = ∑ k, A coords l k • (frame.symm (basis k) : S) := by
    have exp := congrArg cols (basis.sum_repr (coords l)).symm
    have ret : cols (coords l) = rows B l :=
      congrArg (fun x : B.ker ↦ (x:S)) (frame.symm_apply_apply ⟨rows B l,inKernel l⟩)
    rw [ret,map_sum] at exp
    simpa only [A,map_smul] using exp
  have dualRepr (l : Idx) : registeredDual l = ∑ k, T k l • dual k := (dual.sum_repr _).symm
  have det := nativeRegisteredPencilMatrix_change j dual registeredDual (fun l ↦ (frame.symm (basis l):S))
    (rows B) (A coords) T repr dualRepr ξ
  rw [materialGridCenterMatrix_registered]
  change |(nativeRegisteredPencilMatrix j registeredDual (rows B) ξ).det| ≤ _
  rw [det,abs_mul]
  exact mul_le_mul_of_nonneg_right ((cap ⟨coords,close,rfl⟩).trans (le_max_right _ _)) (abs_nonneg _)

#print axioms registered_graph_to_material_grid_det_price

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- A finite cover of the bounded nominal shapes pays for every live row
in the half-radius tube. The pivot is tested on the original full-radius
tube, so the constant precedes the live sheet, the mesh and the draw. -/
theorem registered_graph_tube_det_price
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker)
    (nominal shell : Set (S →L[ℝ] CriticalEmbedding.E q)) (small : nominal ⊆ shell)
    (compact : IsCompact shell) (radius : ℝ) (positive : 0 < radius)
    (pivots : ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a radius, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a (radius/2),
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  have compactNominal : IsCompact (closure nominal) :=
    compact.of_isClosed_subset isClosed_closure (closure_minimal small compact.isClosed)
  let balls := fun a : nominal ↦ Metric.ball a.val (radius/2)
  have covers : closure nominal ⊆ ⋃ a : nominal, balls a := by
    intro y hy
    obtain ⟨a,ha,nearby⟩ := Metric.mem_closure_iff.mp hy (radius/2) (half_pos positive)
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,by simpa only [balls,Metric.mem_ball,dist_comm] using nearby⟩
  obtain ⟨centers,covered⟩ := compactNominal.elim_finite_subcover balls (fun _ ↦ Metric.isOpen_ball) covers
  have pay (a : nominal) := registered_graph_to_material_grid_det_price j dual registeredDual basis
    base onto registeredRows (Metric.closedBall a.val radius) (isCompact_closedBall _ _)
    (pivots a.val a.property)
  choose cost one convertRows using pay
  let fee := 1+∑ a∈centers,cost a
  have nonnegative : 0 ≤ ∑ a∈centers,cost a := Finset.sum_nonneg fun a _ ↦ zero_le_one.trans (one a)
  refine ⟨fee,by dsimp only [fee]; linarith only [nonnegative],?_⟩
  intro a ha B hB frame ξ
  obtain ⟨c,hc,ac⟩ := mem_iUnion₂.mp (covered (subset_closure ha))
  have full : B ∈ Metric.closedBall c.val radius := by
    change dist B c.val ≤ radius
    have d₁ : dist B a ≤ radius/2 := hB
    have d₂ : dist a c.val < radius/2 := ac
    linarith only [dist_triangle B a c.val,d₁,d₂]
  have cap : cost c ≤ fee := by
    have sub := Finset.single_le_sum (s:=centers) (f:=cost) (fun p _ ↦ zero_le_one.trans (one p)) hc
    dsimp only [fee]
    linarith only [sub]
  exact (convertRows c B full frame ξ).trans (mul_le_mul_of_nonneg_right cap (abs_nonneg _))

#print axioms registered_graph_tube_det_price

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- On a nominated Gaussian cell, its purchased quadratic windows guarantee the
pivot on an entire closed tube. Every independently registered row basis has
one price against the receiver's isometric kernel coordinates. -/
theorem ReferenceOutputRoom.SamplingTemplate.registered_material_center_price
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows) (cell : T.centers)
    (onto : Function.Surjective (T.nominatedShape cell))
    (boundedNominals : ContinuousOn (outputOrbitShape (i.shape packet))
      (i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ T.window cell, ∀ (B : S →L[ℝ] CriticalEmbedding.E h),
      ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r/2 →
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph (T.nominatedShape cell) B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let Z := i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)
  let C := outputOrbitShape (i.shape packet)
  let jet := outputOrbitJet (i.jet angular)
  let image := (fun z : Z ↦ C z.val) '' T.window cell
  let shell := C '' Z
  have contains : image ⊆ shell := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  have compact : IsCompact shell :=
    (i.compact.prod (isCompact_orthogonalOutputActions (N:=CriticalEmbedding.E h))).image_of_continuousOn
      boundedNominals
  have guards (a : S →L[ℝ] CriticalEmbedding.E h) (ha : a ∈ image)
      (B : S →L[ℝ] CriticalEmbedding.E h) (close : B ∈ Metric.closedBall a r) :
      (rankQBlockA (T.nominatedShape cell) B).IsInvertible := by
    obtain ⟨z,hz,rfl⟩ := ha
    obtain ⟨_,_,_,_,_,_,pivot⟩ := windows cell
    exact (pivot (z.val,(B,jet z.val)) ⟨z,hz,by simp [T.positive.le],
      by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close,by simp [T.positive.le]⟩).1
  obtain ⟨fee,one,bound⟩ := registered_graph_tube_det_price j dual registeredDual basis
    (T.nominatedShape cell) onto registeredRows image shell contains compact r T.positive guards
  exact ⟨fee,one,fun z hz B close ↦ bound (C z.val) ⟨z,hz,rfl⟩ B
    (by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_material_center_price

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1 in
/-- A single determinant price for all the nominated centers, including
an empty family. It is fixed before the receiver, angle and installed
rows are read. The two row maps are common to the entire family. -/
theorem ReferenceOutputRoom.SamplingTemplate.uniform_measured_center_determinants
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows)
    (onto : ∀ cell : T.centers, Function.Surjective (T.nominatedShape cell))
    (boundedNominals : ContinuousOn (outputOrbitShape (i.shape packet))
      (i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : ∀ cell : T.centers, Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (H₀ : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (Q₀ : PencilStressCoordinates n →ₗ[ℝ] Z) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ cell : T.centers, ∀ z ∈ T.window cell,
      ∀ (B : S →L[ℝ] CriticalEmbedding.E h), ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r/2 →
      ∀ (frame : B.ker ≃ₗᵢ[ℝ] F) (rows : InstalledPencilRows j B dual H₀ Q₀)
        (ξ : StrongDual ℝ X) (cut debit quoted : ℝ), 0 ≤ debit → debit*fee ≤ quoted →
        cut ≤ debit*|(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph (T.nominatedShape cell) B (registeredRows cell l)) ξ).det| →
        cut ≤ quoted*|(materialCenterCoefficientMatrix j dual basis B frame rows ξ).det| := by
  classical
  choose rate one compare using fun cell : T.centers ↦
    T.registered_material_center_price windows cell (onto cell) boundedNominals dual registeredDual
      basis (registeredRows cell)
  have nonneg (cell : T.centers) : 0 ≤ rate cell := zero_le_one.trans (one cell)
  let fee := 1 + ∑ cell : T.centers, rate cell
  have lower : 1 ≤ fee := le_add_of_nonneg_right (Finset.sum_nonneg fun cell _ ↦ nonneg cell)
  refine ⟨fee,lower,?_⟩
  intro cell z hz B close frame rows ξ cut debit quoted hd paid received
  have included : rate cell ≤ fee :=
    (Finset.single_le_sum (f := rate) (fun a _ ↦ nonneg a) (Finset.mem_univ cell)).trans
      (le_add_of_nonneg_left zero_le_one)
  have bound := compare cell z hz B close frame ξ
  rw [materialGridCenterMatrix_eq_measured j dual basis B frame rows ξ] at bound
  refine received.trans ((mul_le_mul_of_nonneg_left bound hd).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left included hd).trans paid) (abs_nonneg _)

#print axioms ReferenceOutputRoom.SamplingTemplate.uniform_measured_center_determinants

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- Pivot control on twice the radius pays for the full live perturbation
of the original template, keeping the same windows and nominated shapes. -/
theorem ReferenceOutputRoom.SamplingTemplate.registered_material_center_price_full
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows) (pivots : T.ShapePivotRadius (2*r)) (cell : T.centers)
    (onto : Function.Surjective (T.nominatedShape cell))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ T.window cell, ∀ (B : S →L[ℝ] CriticalEmbedding.E h),
      ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r →
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph (T.nominatedShape cell) B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let Z := i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)
  let C := outputOrbitShape (i.shape packet)
  let jet := outputOrbitJet (i.jet angular)
  let image := (fun z : Z ↦ C z.val) '' T.window cell
  obtain ⟨_,_,_,_,_,p₀,b,raw,_⟩ := (windows cell).1
  let shell := Metric.closedBall p₀.2.1 b
  have contains : image ⊆ shell := by
    rintro _ ⟨z,hz,rfl⟩
    have inBall : (z.val,(C z.val,jet z.val)) ∈ Metric.closedBall p₀ b := by
      apply raw
      exact ⟨z,hz,by simp [T.positive.le],by simp [C,T.positive.le],by simp [jet,T.positive.le]⟩
    have d := Metric.mem_closedBall.mp inBall
    change max (dist z.val p₀.1)
      (max (dist (C z.val) p₀.2.1) (dist (jet z.val) p₀.2.2)) ≤ b at d
    exact Metric.mem_closedBall.mpr (max_le_iff.mp (max_le_iff.mp d).2).1
  have compact : IsCompact shell := isCompact_closedBall _ _
  have guards (a : S →L[ℝ] CriticalEmbedding.E h) (ha : a ∈ image)
      (B : S →L[ℝ] CriticalEmbedding.E h) (close : B ∈ Metric.closedBall a (2*r)) :
      (rankQBlockA (T.nominatedShape cell) B).IsInvertible := by
    obtain ⟨z,hz,rfl⟩ := ha
    exact pivots cell z hz B (by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)
  obtain ⟨fee,one,bound⟩ := registered_graph_tube_det_price j dual registeredDual basis
    (T.nominatedShape cell) onto registeredRows image shell contains compact (2*r)
      (mul_pos (by norm_num : (0:ℝ) < 2) T.positive) guards
  have half : 2*r/2 = r := by ring
  rw [half] at bound
  exact ⟨fee,one,fun z hz B close ↦ bound (C z.val) ⟨z,hz,rfl⟩ B
    (by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_material_center_price_full

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1 in
/-- A single determinant price for all the nominated centers, including
an empty family. It is fixed before the receiver, angle and installed
rows are read. The two row maps are common to the entire family. -/
theorem ReferenceOutputRoom.SamplingTemplate.uniform_measured_center_determinants_full
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows) (pivots : T.ShapePivotRadius (2*r))
    (onto : ∀ cell : T.centers, Function.Surjective (T.nominatedShape cell))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : ∀ cell : T.centers, Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (H₀ : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (Q₀ : PencilStressCoordinates n →ₗ[ℝ] Z) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ cell : T.centers, ∀ z ∈ T.window cell,
      ∀ (B : S →L[ℝ] CriticalEmbedding.E h), ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r →
      ∀ (frame : B.ker ≃ₗᵢ[ℝ] F) (rows : InstalledPencilRows j B dual H₀ Q₀)
        (ξ : StrongDual ℝ X) (cut debit quoted : ℝ), 0 ≤ debit → debit*fee ≤ quoted →
        cut ≤ debit*|(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph (T.nominatedShape cell) B (registeredRows cell l)) ξ).det| →
        cut ≤ quoted*|(materialCenterCoefficientMatrix j dual basis B frame rows ξ).det| := by
  classical
  choose rate one compare using fun cell : T.centers ↦
    T.registered_material_center_price_full windows pivots cell (onto cell) dual registeredDual
      basis (registeredRows cell)
  have nonneg (cell : T.centers) : 0 ≤ rate cell := zero_le_one.trans (one cell)
  let fee := 1 + ∑ cell : T.centers, rate cell
  have lower : 1 ≤ fee := le_add_of_nonneg_right (Finset.sum_nonneg fun cell _ ↦ nonneg cell)
  refine ⟨fee,lower,?_⟩
  intro cell z hz B close frame rows ξ cut debit quoted hd paid received
  have included : rate cell ≤ fee :=
    (Finset.single_le_sum (f := rate) (fun a _ ↦ nonneg a) (Finset.mem_univ cell)).trans
      (le_add_of_nonneg_left zero_le_one)
  have bound := compare cell z hz B close frame ξ
  rw [materialGridCenterMatrix_eq_measured j dual basis B frame rows ξ] at bound
  refine received.trans ((mul_le_mul_of_nonneg_left bound hd).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left included hd).trans paid) (abs_nonneg _)

#print axioms ReferenceOutputRoom.SamplingTemplate.uniform_measured_center_determinants_full

section OriginalMixedMomentCost

open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}

local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))

variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}

open CriticalEmbedding.NewBatch06 in
/-- One registered chart gives the standard coordinates, corank and projected
first derivatives for each actual sheet, at every draw in its own support. -/
theorem OriginalRadialRoomTrace.standard_sheet_jets
    {book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r}
    {anchors : book.Anchors δ₁ δpos δsmall}
    {i : L} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm}
    (trace : OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) :
    R.packet.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ∧
    ∀ (j : Fin R.packet.count) (c : X), c ∈ R.packet.window →
    ∀ t : nativeRadialBodies (ordinaryBody i) (R.packet.sheet j) (R.packet.arity j),
      let field := R.packet.original j
      let p := (c,field.offset c+R.packet.samplingRadius • t.val)
      let ξ := field.frequency p
      let β := field.angular.right p
      finrank ℝ (mixedStressPencil R.normal.stress (R.normal.row c) ξ).ker = 2 ∧
      p ∈ field.angular.guard ∧
      NativePhysicalSampleAt R.normal.stress (R.normal.metric c) R.packet.basis
        (R.normal.row c) (fderiv ℝ R.normal.row c) ξ β (field.angular.left p) (field.angular.hessian p) ∧
      ∀ (k : Fin 2) (w : (R.normal.row c).ker) (v : X),
        let sym := R.packet.projectedOrdinarySymbol c ξ (β k) w
        sym c = 0 ∧ fderiv ℝ sym c v =
          -metricRowCoefficient (R.normal.metric c) (R.normal.row c)
            (mixedStressCovector R.normal.stress ξ (β k)) (fderiv ℝ R.normal.row c v w.val) := by
  refine ⟨trace.basis_eq (anchors:=anchors),?_⟩
  intro j c hc t field p ξ β
  have inside := field.inside c hc t
  have physical := field.angular.physical p inside
  refine ⟨trace.sheet_kernel_dimension (anchors:=anchors) j c hc t,inside,physical,?_⟩
  intro k w v sym
  have jet := R.packet.projectedOrdinarySymbol_jet c hc ξ (β k) w v
  exact ⟨jet.1.trans (DFunLike.congr_fun (physical.1 k) w),jet.2⟩

#print axioms OriginalRadialRoomTrace.standard_sheet_jets

section ChargedAngularMaterial

open CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport
open PhysicalSiteSampling Matrix MvPolynomial
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)}
  {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {N : NormalMeanChart S q F e σ} {y : CriticalEmbedding.E n}
  (P : MaterialHaarRoom law body N y)

local notation "stdX" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- Use the purchased window as the common domain of the original graph
and the normal chart. The maps of the original graph are unchanged. -/
def chargedKernelGraph : KernelAtlasChart N.row (N.row y).ker y where
  domain := P.window
  isOpen_domain := P.openWindow
  center_mem := P.atCenter
  inclusion := P.graph.inclusion
  smooth_inclusion := P.graph.smooth_inclusion.mono P.inGraph
  coordinates := P.graph.coordinates
  fiberEquiv := fun z hz => P.graph.fiberEquiv z (P.inGraph hz)
  inclusion_eq := fun z hz => P.graph.inclusion_eq z (P.inGraph hz)
  coordinates_eq := fun z hz => P.graph.coordinates_eq z (P.inGraph hz)

def chargedKernelBasis : Basis (Fin n) ℝ (N.row y).ker :=
  (stdX).map P.coordinates.symm.toLinearEquiv

private theorem chargedKernelFrame_read (c : X) (hc : c ∈ P.window) (a : Fin n) :
    nativeGraphFrame N (chargedKernelGraph P) (chargedKernelBasis P) c hc a =
      ((stdX).map (P.menu c hc).coordinates.symm.toLinearEquiv) a := by
  unfold nativeGraphFrame chargedKernelBasis
  simp only [Module.Basis.map_apply] <;> rfl

include P in
theorem chargedKernelBalance :
    finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n := by
  have rank := (N.row y).toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ (N.row y).range + finrank ℝ (N.row y).ker = finrank ℝ S at rank
  rw [show (N.row y).range = ⊤ from LinearMap.range_eq_top.mpr (N.onto y (P.inDomain P.atCenter)),
    finrank_top] at rank
  have dim : finrank ℝ (N.row y).ker = n := by
    simpa only [finrank_euclideanSpace_fin] using P.coordinates.toLinearEquiv.finrank_eq
  rw [← dim]
  exact rank.symm

/-- Only the fixed, already sampled angular coordinate varies with the
spatial offset. Ordinary rank is used on this graph alone. -/
def chargedAngularMaterial (j : Fin P.count) (t : body (P.sheet j) (P.arity j))
    (standard : P.basis = stdX)
    (ordinary : ∀ z ∈ P.window,
      let fresh := P.original j
      let p := (z,fresh.offset z + P.samplingRadius • t.val)
      finrank ℝ (mixedStressPencil N.stress (N.row z) (fresh.frequency p)).ker = 2) :
    OrdinaryRecursionMaterial N (chargedKernelGraph P) X := by
  let fresh := P.original j
  let Φ := fun z : X => (z,fresh.offset z + P.samplingRadius • t.val)
  have smooth : ContDiffOn ℝ ∞ Φ P.window :=
    contDiffOn_id.prodMk (fresh.offsetSmooth.add contDiffOn_const)
  have inside : MapsTo Φ P.window fresh.angular.guard := fun z hz => fresh.inside z hz t
  exact {
    domain := P.window
    opened := P.openWindow
    center := id
    frequency := fresh.frequency ∘ Φ
    rightMark := fresh.angular.right ∘ Φ
    leftMark := fresh.angular.left ∘ Φ
    hessian := fresh.angular.hessian ∘ Φ
    center_inside := fun _ hz => hz
    center_smooth := contDiffOn_id
    frequency_smooth := fresh.angular.face.comp smooth inside
    right_smooth := fun i => (fresh.angular.smoothRight i).comp smooth inside
    left_smooth := fun i => (fresh.angular.smoothLeft i).comp smooth inside
    hessian_smooth := fun i l =>
      (contDiffOn_pi.mp (contDiffOn_pi.mp fresh.angular.smoothHessian i) l).comp smooth inside
    sample := by
      intro z hz
      rw [← standard]
      exact fresh.angular.physical (Φ z) (inside hz)
    ordinary := ordinary }

/-- A common image section, chosen before the order, supports the actual
buffered history at all separated points of its parameter window. -/
def ChargedAngularHistory {graph : KernelAtlasChart N.row (N.row y).ker y}
    (T : OrdinaryRecursionMaterial N graph X) (basis : Basis (Fin n) ℝ (N.row y).ker)
    (ratio : X → ℝ) (c : X) : Prop :=
  let rank := finrank ℂ (T.symbol basis c).mulVecLin.range
  ∃ (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (W : T.ImageWindow basis probe cols), c ∈ W.parameters ∧
    ∀ z, ∀ hz : z ∈ W.parameters, ∀ ε₀ : ℝ, 0 < ε₀ → Endpoint.SpectralSeparated (ratio z) ε₀ →
      (∀ a b : ℕ, |T.branchMinus basis z| * ε₀/((a:ℝ)+1)^2 ≤
        |((a:ℝ)+1)*T.branchPlus basis z+((b:ℝ)+1)*T.branchMinus basis z|) ∧
      ∀ s : ℕ, T.Divisors basis s z ∧
        let vs := T.history basis probe cols s z (W.inside hz)
        vs.length = s+1 ∧ GradedCoefficients vs ∧ CoefficientsVanish (T.operator basis z (W.inside hz)) vs ∧
          (∀ u : Fin vs.length, ∀ a, (vs.get u a).totalDegree ≤ 3*s) ∧
          ∀ b : ℝ, (T.bufferedRows basis probe cols s).map (fun f => f (z,b)) =
            normalizeHistory (b:ℂ) vs

private theorem chargedAngularHistory_core {graph : KernelAtlasChart N.row (N.row y).ker y}
    (T : OrdinaryRecursionMaterial N graph X) (basis : Basis (Fin n) ℝ (N.row y).ker)
    (sub : graph.domain ⊆ N.domain)
    (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
    (ratio : X → ℝ) (read : ∀ z, ratio z = T.originalRate z) (c : X) (hc : c ∈ T.domain) :
    ChargedAngularHistory T basis ratio c := by
  obtain ⟨probe,cols,W,hit⟩ := T.exists_imageWindow basis sub balance c hc
  refine ⟨probe,cols,W,hit,?_⟩
  intro z hz ε₀ positive selected
  have neg := (T.ordinary_branches basis sub).2.2 z (W.inside hz)
  have rate := (read z).trans (T.originalRate_eq basis sub z (W.inside hz))
  have floor := shiftedCurlFloor_of_diophantine positive neg rate selected
  refine ⟨floor.1,?_⟩
  intro s
  have sep : T.Divisors basis s z := by
    intro i _ l _
    apply abs_pos.mp
    exact lt_of_lt_of_le (div_pos (mul_pos (abs_pos.mpr neg.ne) positive)
      (by positivity : (0:ℝ) < ((i:ℝ)+1)^2)) (floor.1 i l)
  obtain ⟨len,graded,vanish⟩ := T.history_equations basis probe cols sub balance s z (W.inside hz)
    sep (W.inverse_image z hz)
  exact ⟨sep,len,graded,vanish,receiver_transport_cap _ graded s len.le,
    T.bufferedRows_read basis probe cols s z (W.inside hz)⟩

theorem chargedAngularMaterial_history (j : Fin P.count) (t : body (P.sheet j) (P.arity j))
    (standard : P.basis = stdX)
    (ordinary : ∀ z ∈ P.window,
      let fresh := P.original j
      let p := (z,fresh.offset z + P.samplingRadius • t.val)
      finrank ℝ (mixedStressPencil N.stress (N.row z) (fresh.frequency p)).ker = 2)
    (c : X) (hc : c ∈ P.window) :
    ChargedAngularHistory (chargedAngularMaterial P j t standard ordinary) (chargedKernelBasis P)
      (fun z => P.fieldRatio j z t) c := by
  let T := chargedAngularMaterial P j t standard ordinary
  have read (z : X) : P.fieldRatio j z t = T.originalRate z := by
    unfold OrdinaryRecursionMaterial.originalRate
    rw [← standard] <;> rfl
  exact chargedAngularHistory_core T (chargedKernelBasis P) P.inDomain (chargedKernelBalance P)
    (fun z => P.fieldRatio j z t) read c hc

/-- At fixed finite order the separated point has an open divisor
neighborhood on the same pivot. Its closed inner ball can be used for
every derivative order. -/
private theorem chargedHistory_collar_core {graph : KernelAtlasChart N.row (N.row y).ker y}
    (T : OrdinaryRecursionMaterial N graph X) (basis : Basis (Fin n) ℝ (N.row y).ker)
    {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
    (W : T.ImageWindow basis probe cols) (sub : graph.domain ⊆ N.domain)
    (s : ℕ) (c : X) (hc : c ∈ W.parameters) (sep : T.Divisors basis s c) :
    ∃ (O : Set X) (d : ℝ), 0 < d ∧ IsOpen O ∧ Metric.closedBall c d ⊆ O ∧
      O ⊆ W.parameters ∧ ∀ z ∈ O, T.Divisors basis s z := by
  let K := ({c} : Set X)
  have ki : K ⊆ W.parameters := singleton_subset_iff.mpr hc
  have nonzero z (hz : z ∈ K) : T.Divisors basis s z := by
    have eq := mem_singleton_iff.mp hz
    subst z
    exact sep
  obtain ⟨O,m,hm,op,inner,small,fees⟩ := T.exists_divisor_collar basis sub W.parameters K
    W.openParameters W.inside isCompact_singleton ki s nonzero
  obtain ⟨r,hr,«near»⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (inner (mem_singleton _)))
  have inside : Metric.closedBall c (r/2) ⊆ O :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans «near»
  refine ⟨O,r/2,half_pos hr,op,inside,small,?_⟩
  intro z hz i hi j hj zero
  have paid := fees z hz i hi j hj
  rw [zero,abs_zero] at paid
  exact lt_asymm hm paid

/-- These prices are local to a single fixed angular draw and finite
transport order. The same rows can be differentiated through zero buffer. -/
private theorem chargedHistory_local_price {graph : KernelAtlasChart N.row (N.row y).ker y}
    (T : OrdinaryRecursionMaterial N graph X) (basis : Basis (Fin n) ℝ (N.row y).ker)
    {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
    (W : T.ImageWindow basis probe cols) (sub : graph.domain ⊆ N.domain)
    (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
    (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) N.domain)
    (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) x))
    (s : ℕ) (c : X) (hc : c ∈ W.parameters) (sep : T.Divisors basis s c) :
    ∃ (O : Set X) (d : ℝ), 0 < d ∧ IsOpen O ∧ Metric.closedBall c d ⊆ O ∧
      O ⊆ W.parameters ∧ (∀ z ∈ O, T.Divisors basis s z) ∧
      (∀ f ∈ T.bufferedRows basis probe cols s, SmoothColumnOn (O ×ˢ (univ : Set ℝ)) f) ∧
      ∀ J L : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧
        T.BufferCoefficientPrice basis probe cols s L (Metric.closedBall c d) C ∧
        ∀ z ∈ Metric.closedBall c d, ∀ hz : z ∈ T.domain,
          let vs := T.history basis probe cols s z hz
          vs.length = s+1 ∧ CoefficientsVanish (T.operator basis z hz) vs ∧
            ∀ b ∈ Icc (0:ℝ) 1, ∀ u : X, PrimaryColumnJets J 1 (whitenedHessian (T.hessian z))
              u b vs (A*(1+‖u‖)^(3*s+1)) := by
  obtain ⟨O,d,hd,op,inside,ow,avoid⟩ := chargedHistory_collar_core T basis W sub s c hc sep
  have smooth := T.bufferedRows_smooth basis probe cols sub hG imm O W.observers op W.openObservers
    (ow.trans W.inside) (fun _ hp => W.centers (ow hp)) (fun p hp => W.rays p (ow hp))
    (fun p hp => W.det p (ow hp)) s avoid
  refine ⟨O,d,hd,op,inside,ow,avoid,smooth,?_⟩
  intro J L
  exact T.exists_buffered_history_price basis probe cols sub balance hG imm O W.observers op
    W.openObservers (ow.trans W.inside) (fun _ hp => W.centers (ow hp)) (fun p hp => W.rays p (ow hp))
    (fun p hp => W.det p (ow hp)) (fun p hp => W.inverse_image p (ow hp))
    (Metric.closedBall c d) (isCompact_closedBall _ _) inside s J L avoid

/-- For a fixed margin, take the closed set of bounds on the two branches.
This gives a compact pricing set before any of the centers is drawn. -/
private theorem charged_closed_divisor_set {E : Type*} [TopologicalSpace E]
    (K : Set E) (ck : IsCompact K) (p m : E → ℝ)
    (cp : ContinuousOn p K) (cm : ContinuousOn m K) (ε : ℝ) :
    ∃ H : Set E, IsCompact H ∧ H ⊆ K ∧
      ∀ z ∈ K, z ∈ H ↔ ∀ i l : ℕ, |m z| * ε / ((i:ℝ)+1)^2 ≤
        |((i:ℝ)+1)*p z + ((l:ℝ)+1)*m z| := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let C (i l : ℕ) : Set K :=
    {z | |m z| * ε / ((i:ℝ)+1)^2 ≤ |((i:ℝ)+1)*p z + ((l:ℝ)+1)*m z|}
  have hp : Continuous (fun z : K ↦ p z) := continuousOn_iff_continuous_domRestrict.mp cp
  have hm : Continuous (fun z : K ↦ m z) := continuousOn_iff_continuous_domRestrict.mp cm
  have closed : IsClosed (⋂ i, ⋂ l, C i l) := by
    refine isClosed_iInter fun i ↦ isClosed_iInter fun l ↦ ?_
    exact isClosed_le ((hm.abs.mul continuous_const).div_const _)
      ((continuous_const.mul hp).add (continuous_const.mul hm)).abs
  refine ⟨Subtype.val '' (⋂ i, ⋂ l, C i l),closed.isCompact.image continuous_subtype_val,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  intro z hz
  constructor
  · rintro ⟨x,hx,rfl⟩ i l
    exact mem_iInter.mp (mem_iInter.mp hx i) l
  · intro floor
    exact ⟨⟨z,hz⟩,mem_iInter.mpr (fun i ↦ mem_iInter.mpr (fun l ↦ floor i l)),rfl⟩

/-- The price is uniform over all draws of the center on this compact
pivot patch with the stated spectral margin. No angle is reselected. -/
private theorem chargedHistory_compact_price {graph : KernelAtlasChart N.row (N.row y).ker y}
    (T : OrdinaryRecursionMaterial N graph X) (basis : Basis (Fin n) ℝ (N.row y).ker)
    {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
    (W : T.ImageWindow basis probe cols) (sub : graph.domain ⊆ N.domain)
    (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
    (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) N.domain)
    (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) x))
    (K : Set X) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ H : Set X, IsCompact H ∧ H ⊆ K ∧
      (∀ z ∈ K, Endpoint.SpectralSeparated (T.originalRate z) ε → z ∈ H) ∧
      ∀ s J L : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧
        T.BufferCoefficientPrice basis probe cols s L H C ∧
        ∀ z ∈ H, ∀ hz : z ∈ T.domain,
          let vs := T.history basis probe cols s z hz
          vs.length = s+1 ∧ CoefficientsVanish (T.operator basis z hz) vs ∧
            ∀ b ∈ Icc (0:ℝ) 1, ∀ u : X, PrimaryColumnJets J 1 (whitenedHessian (T.hessian z))
              u b vs (A*(1+‖u‖)^(3*s+1)) := by
  obtain ⟨plus,minus,negative⟩ := T.ordinary_branches basis sub
  have inD := ki.trans W.inside
  obtain ⟨H,compact,small,read⟩ := charged_closed_divisor_set K ck _ _
    (plus.continuousOn.mono inD) (minus.continuousOn.mono inD) ε
  refine ⟨H,compact,small,?_,?_⟩
  · intro z hz selected
    exact (read z hz).mpr (shiftedCurlFloor_of_diophantine positive (negative z (inD hz))
      (T.originalRate_eq basis sub z (inD hz)) selected).1
  intro s J L
  have avoid (z : X) (hz : z ∈ H) : T.Divisors basis s z := by
    intro i _ l _
    have neg := negative z (inD (small hz))
    apply abs_pos.mp
    exact lt_of_lt_of_le (div_pos (mul_pos (abs_pos.mpr neg.ne) positive)
      (by positivity : (0:ℝ) < ((i:ℝ)+1)^2)) ((read z (small hz)).mp hz i l)
  obtain ⟨A,hA,C,hC,coeff,history⟩ :=
    OrdinaryRecursionMaterial.ImageWindow.exists_history_observer_price T basis W sub balance hG imm
      s J L H compact (small.trans ki) avoid
  refine ⟨A,hA,C,hC,coeff,?_⟩
  intro z hz dom vs
  have paid := history z hz dom
  exact ⟨paid.1,paid.2.1,paid.2.2.1⟩

section ChargedPositiveEstimate

open CriticalEmbedding.NewBatch09 GaussianPrimary IsManifold Filter
open scoped InnerProductSpace Classical BigOperators ENNReal

/-- A bounded right section and the fixed stress decoder give the lower
bound for the true synthesis map. The estimate also covers zero codimension. -/
private theorem charged_synthesis_lower {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    («D» : A →L[ℝ] StrongDual ℝ S) (R : S →L[ℝ] V) (I : V →L[ℝ] S)
    (right : Function.RightInverse I R) {K : ℝ} (bound : ‖I‖ ≤ K)
    (b : V) (a : A) (read : «D» a = (InnerProductSpace.toDual ℝ V b).comp R) :
    (1 + ‖«D»‖*K)⁻¹ * ‖b‖ ≤ ‖a‖ := by
  have hK := (norm_nonneg I).trans bound
  have pos : 0 < 1+‖«D»‖*K := by positivity
  have eq : («D» a).comp I = InnerProductSpace.toDual ℝ V b := by
    rw [read]
    apply ContinuousLinearMap.ext
    intro v
    change InnerProductSpace.toDual ℝ V b (R (I v)) = _
    rw [right v]
  rw [← div_eq_inv_mul,div_le_iff₀ pos]
  calc
    ‖b‖ = ‖(«D» a).comp I‖ := by
      rw [eq]
      exact ((InnerProductSpace.toDual ℝ V).norm_map b).symm
    _ ≤ ‖«D» a‖ * ‖I‖ := («D» a).opNorm_comp_le I
    _ ≤ (‖«D»‖ * ‖a‖) * K := mul_le_mul («D».le_opNorm _) bound (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by nlinarith only [norm_nonneg a]

/-- The observation tube gets a quantitative shape source directly from
the normal chart. Its stress metric need not be constant on the tube. -/
theorem charged_shape_source (N : NormalMeanChart S q F e σ)
    (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) N.domain)
    (K : Set X) (ck : IsCompact K) (ki : K ⊆ N.domain) :
    ∃ (O : Set X) (α : ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ N.domain ∧
      PhysicalShapeRowSource σ α (F ∘ (e.symm : X → M)) N.frame
        (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) O := by
  obtain ⟨buf⟩ := exists_nativeMaterialBuffer K N.domain ck N.openDomain ki
  let I := fun x => metricRowRightInverse (N.metric x) (N.row x)
  have sm : ContDiffOn ℝ ∞ I N.domain :=
    (contMDiffOn_metricRowRightInverse N.metric N.row N.metricSmooth.contMDiffOn
      N.rowSmooth.contMDiffOn N.positive N.onto).contDiffOn
  have cc : IsCompact (tsupport buf.cutoff) := buf.compact
  obtain ⟨B,price⟩ := cc.exists_bound_of_continuousOn (sm.continuousOn.mono buf.supported)
  let A := normalMeanStressReader N.stress
  let «D» := A.toLinearMap.leftInverse.toContinuousLinearMap
  have inj : Function.Injective A := by
    intro a b h
    apply mean_stress_read_ext N.stress
    intro u v
    exact congrArg (fun f : ChartForm X => f u v) h
  have left (a : StrongDual ℝ S) : «D» (A a) = a :=
    LinearMap.leftInverse_apply_of_inj (f:=A.toLinearMap) (LinearMap.ker_eq_bot.mpr inj) a
  have nonneg : 0 ≤ max 0 B := le_max_left _ _
  refine ⟨buf.body,(1+‖«D»‖*max 0 B)⁻¹,buf.openBody,buf.includes,buf.body_in,
    by positivity,fun _ hx => hG.contDiffAt (N.openDomain.mem_nhds (buf.body_in hx)),?_⟩
  intro x hx b
  have dom := buf.body_in hx
  have supp : x ∈ tsupport buf.cutoff := by
    apply subset_tsupport
    change buf.cutoff x ≠ 0
    rw [buf.plateau hx]
    exact one_ne_zero
  apply charged_synthesis_lower «D» (N.row x) (I x)
    (metricRowRightInverse_rightInverse (N.metric x) (N.positive x dom) (N.row x) (N.onto x dom))
    ((price x supp).trans (le_max_right 0 B)) b
  refine Eq.trans (congrArg «D» ?_) (left _)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact RealizedNormalMean.synthesis_pair N x dom b u v

/-- Read the scalar component of the zero-th derivative estimate. -/
theorem charged_receiver_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (J : ℕ) (x z v : V) {fee : ℝ}
    (bound : ‖iteratedFDeriv ℝ 0 f x - frechetTaylor (iteratedFDeriv ℝ 0 f) J z v‖ ≤ fee) :
    ‖f x - frechetTaylor (iteratedFDeriv ℝ 0 f) J z v (0 : Fin 0 → V)‖ ≤ fee := by
  let A := iteratedFDeriv ℝ 0 f x - frechetTaylor (iteratedFDeriv ℝ 0 f) J z v
  change ‖A (0 : Fin 0 → V)‖ ≤ fee
  exact (A.le_opNorm _).trans (by simpa only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] using
    (show ‖A‖ ≤ fee from bound))

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {graph : KernelAtlasChart N.row (N.row y).ker y}
  (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
  {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
  (W : T.ImageWindow basis probe cols)

theorem charged_divisor_price_window (sub : graph.domain ⊆ N.domain)
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters) (ε : ℝ) (positive : 0 < ε) (s : ℕ) :
    ∃ H U : Set Z, IsCompact H ∧ IsOpen U ∧ H ⊆ U ∧ U ⊆ W.parameters ∧
      (∀ z ∈ K, Endpoint.SpectralSeparated (T.originalRate z) ε → z ∈ H) ∧
      ∀ z ∈ U, T.Divisors basis s z := by
  obtain ⟨plus,minus,negative⟩ := T.ordinary_branches basis sub
  have inD := ki.trans W.inside
  obtain ⟨H,compact,small,read⟩ := charged_closed_divisor_set K ck _ _
    (plus.continuousOn.mono inD) (minus.continuousOn.mono inD) ε
  have avoid (z : Z) (hz : z ∈ H) : T.Divisors basis s z := by
    intro i _ l _
    have neg := negative z (inD (small hz))
    apply abs_pos.mp
    exact lt_of_lt_of_le (div_pos (mul_pos (abs_pos.mpr neg.ne) positive)
      (by positivity : (0:ℝ) < ((i:ℝ)+1)^2)) ((read z (small hz)).mp hz i l)
  obtain ⟨U,r,hr,op,hu,uw,fees⟩ := T.exists_divisor_collar basis sub W.parameters H
    W.openParameters W.inside compact (small.trans ki) s avoid
  refine ⟨H,U,compact,op,hu,uw,?_,?_⟩
  · intro z hz selected
    exact (read z hz).mpr (shiftedCurlFloor_of_diophantine positive (negative z (inD hz))
      (T.originalRate_eq basis sub z (inD hz)) selected).1
  · intro z hz i hi l hl zero
    have paid := fees z hz i hi l hl
    rw [zero,abs_zero] at paid
    exact lt_asymm hr paid

/-- The physical two-column energy, before the outer mask. The buffer
does not enter the field. Only the Taylor coordinates depend on it. -/
def _root_.CriticalEmbedding.Endpoint.chargedPositiveGram
    (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
    {rank : ℕ} (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (p : Z) (hp : p ∈ T.domain) (d : ℝ) (x u v : X) : ℝ :=
  let sample := T.sample p hp
  let f := pulledPrimary (T.hessian p) sample.2.2.1 sample.2.2.2.2.1 (T.frequency p) (T.center p) d
    (T.history basis probe cols s p hp)
  let V := fun im => reconstructedPosition N.stress σ (F ∘ (e.symm : X → M)) (covectorChannel im f)
    N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q))
  (1/2:ℝ) * (inner ℝ (fderiv ℝ (V false) x u) (fderiv ℝ (V false) x v) +
    inner ℝ (fderiv ℝ (V true) x u) (fderiv ℝ (V true) x v))

/-- On the inner plateau this is the energy of the actual placed pair.
No constancy at the edge of the cutoff is required or asserted. -/
theorem _root_.CriticalEmbedding.Endpoint.chargedPositiveGram_placed
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
    (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (p : Z) (hp : p ∈ T.domain) (d : {r : ℝ // 0 < r}) (x u v : X)
    {χ η : X → ℝ} {ρ : ℝ} (inside : ‖ρ • primaryOffset (T.center p) d x‖ < 1)
    (one : ∀ w : X, ‖w‖ < 1 → χ w = 1)
    (B : PositiveForwardMaterial site i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d) :
    chargedPositiveGram T basis probe cols s p hp d x u v =
      (1/2:ℝ) * (inner ℝ (fderiv ℝ B.placed.nativeReal x u) (fderiv ℝ B.placed.nativeReal x v) +
        inner ℝ (fderiv ℝ B.placed.nativeImag x u) (fderiv ℝ B.placed.nativeImag x v)) :=
  (B.inner_hermitian x u v inside one).symm

/-- Independent ratio and buffer coordinates. The chosen section is fixed
throughout the Taylor expansion, including its base at ratio zero. -/
def _root_.CriticalEmbedding.Endpoint.chargedReceiver
    {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
    (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
    {rank : ℕ} (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (a l : Fin n) : ((ℝ × (Z × ℝ)) × X) × X → ℝ :=
  ratioReceiverEnergy tensorBasis N.stress σ (F ∘ (e.symm : X → M)) N.frame
    (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q))
    (fun p : Z × ℝ => T.hessian p.1) (fun p => T.frequency p.1)
    (T.bufferedRows basis probe cols s) Prod.snd (fun _ => 1) (3*s) a l

variable {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
  (sub : graph.domain ⊆ N.domain)
  (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
  (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) N.domain)
  (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) x))

include sub balance hG imm in
/-- Uniform Taylor price for the ordinary history at positive width. The
price is chosen before the separated mark and before either scale. The
mixed derivative bounds concern the smooth extension in all coordinates. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_positive_history_taylor
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (L₀ : Set X) (cl : IsCompact L₀) (li : L₀ ⊆ N.domain)
    (ε : ℝ) (positive : 0 < ε) (s m J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let e₁ := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ hp : p ∈ T.domain,
      Endpoint.SpectralSeparated (T.originalRate p) ε →
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ h ∈ Ioc (0:ℝ) 1, ∀ w : X,
      let z := T.center p
      let d := h*b
      let x := z + d • w
      (∀ t ∈ Icc (0:ℝ) 1, z + t • (d • w) ∈ L₀) →
      E₁ (((h,(p,b)),x),w) = chargedPositiveGram T basis probe cols s p hp d x (e₁ a) (e₁ l) ∧
      ∀ k ≤ m, ‖iteratedFDeriv ℝ k E₁ (((h,(p,b)),x),w) -
        frechetTaylor (iteratedFDeriv ℝ k E₁) J ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w)
          (h • (((1,0),b • w),0))‖ ≤ C * h^(J+1) * Real.exp (-c * ‖w‖^2) := by
  intro E₁ e₁
  obtain ⟨O,α,op,lo,ond,phys⟩ := charged_shape_source N hG L₀ cl li
  obtain ⟨H,U,ch,ou,hu,uw,selected,avoid⟩ := charged_divisor_price_window T basis W sub K ck ki ε positive s
  let Ω := U ×ˢ (univ : Set ℝ)
  let B := H ×ˢ Icc (0:ℝ) 1
  let G := F ∘ (e.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)
  let A := fun p : Z × ℝ => T.hessian p.1
  let ξ := fun p : Z × ℝ => T.frequency p.1
  let fs := T.bufferedRows basis probe cols s
  have bo : B ⊆ Ω := fun _ hp => ⟨hu hp.1,mem_univ _⟩
  have ud : U ⊆ T.domain := uw.trans W.inside
  have od : MapsTo Prod.fst Ω T.domain := fun _ hp => ud hp.1
  have sh (i j) : ContDiffOn ℝ ∞ (fun p => A p i j) Ω :=
    (T.hessian_smooth i j).comp contDiffOn_fst od
  have reg : ContDiffOn ℝ ∞ ξ Ω := T.frequency_smooth.comp contDiffOn_fst od
  have sym (p : Z × ℝ) (hp : p ∈ Ω) : (A p).transpose = A p := (T.sample _ (od hp)).2.2.1
  have pos (p : Z × ℝ) (hp : p ∈ Ω) : (phaseImaginaryWeight (A p)).PosDef :=
    (T.sample _ (od hp)).2.2.2.2.1
  have sf := T.bufferedRows_smooth basis probe cols sub hG imm U W.observers ou W.openObservers
    ud (fun _ hp => W.centers (uw hp)) (fun p hp => W.rays p (uw hp))
    (fun p hp => W.det p (uw hp)) s avoid
  have inj := fun x (hx : x ∈ O) => imm x (ond hx)
  have norm := fun x (hx : x ∈ O) => N.normal x (ond hx)
  obtain ⟨c,hc,C,hC,price⟩ := exists_marked_receiver_taylor tensorBasis N.stress σ α G N.frame str
    A ξ fs Prod.snd (fun _ => 1) m J (3*s) Ω O (ou.prod isOpen_univ) op B L₀
    (ch.prod isCompact_Icc) cl bo lo phys inj (N.frameSmooth.mono ond) contDiffOn_const
    norm sh reg sym pos contDiffOn_snd contDiffOn_const sf a l
  refine ⟨c,hc,C,hC,?_⟩
  intro p hk hp sep b hb h hh w z d x track
  have key := selected p hk sep
  have pk : (p,b) ∈ B := ⟨key,hb.1.le,hb.2⟩
  refine ⟨?_,price (p,b) pk z w h ⟨hh.1.le,hh.2⟩ ⟨hb.1.le,hb.2⟩ track⟩
  have hx : x ∈ O := lo (by simpa only [x,one_smul] using track 1 ⟨zero_le_one,le_rfl⟩)
  obtain ⟨len,graded,_⟩ := T.history_equations basis probe cols sub balance s p hp
    (avoid p (hu key)) (W.inverse_image p (uw (hu key)))
  have actual := same_material_receiver_hermitian tensorBasis N.stress σ α G N.frame str A ξ fs
    Prod.snd (fun _ => 1) (3*s) Ω O (ou.prod isOpen_univ) op phys inj (N.frameSmooth.mono ond)
    contDiffOn_const norm sh reg sym pos contDiffOn_snd sf (p,b) (bo pk) z x hx h hh.1 hb.1
    _ (T.bufferedRows_read basis probe cols s p hp b) (receiver_transport_cap _ graded s len.le) a l
  have hd : 0 < d := mul_pos hh.1 hb.1
  have offset : primaryOffset z d x = w := by simp [primaryOffset,x,smul_smul,hd.ne']
  change E₁ (((h,(p,b)),x),primaryOffset z d x) =
    1 * chargedPositiveGram T basis probe cols s p hp d x (e₁ a) (e₁ l) at actual
  rw [offset,one_mul] at actual
  exact actual

#print axioms CriticalEmbedding.Endpoint.charged_positive_history_taylor

end ChargedPositiveEstimate
end ChargedAngularMaterial
end OriginalMixedMomentCost
end RegisteredMixedCenterPlacement
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
