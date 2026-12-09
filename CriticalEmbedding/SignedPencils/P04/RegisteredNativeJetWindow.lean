import CriticalEmbedding.Endpoint.OrdinaryPhaseAnchor
import CriticalEmbedding.SignedPencils.P04.SharedSignedNativeSampling

/-! # The registered terminal reference in the actual physical jet window

The funded scalar coefficient is fixed in the original affine chart sample.
The subsequently elected four-column coefficient indexes its physical
window and old frame. The shape jet here always differentiates in the
native material variable, also when a mark has additional parameters.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Set Function Filter MeasureTheory Measure Manifold Bundle Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.AffineFundedStall CriticalEmbedding.Coefficients.FundedPrefixInventory
open CriticalEmbedding.Coefficients.MaterialDirection CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.FundedBaseline
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.OldClassification CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation.FirstJetClass CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.NewBatch09 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers CriticalEmbedding.Stress SignedPencilScratch
open scoped ContDiff Topology BigOperators Classical AtlasParameterInstances Matrix.Norms.Elementwise

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n p q v m k d s h : ℕ} {M W N U L R Reg Lab Donor Copy S Site Color F Z : Type*}
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
  [Fintype W] [Fintype N] [Fintype U] [Fintype L] [Fintype R] [Fintype Site]
  [Fintype Lab] [Fintype Donor] [Fintype Copy] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Shape" => S →L[ℝ] F
local notation "Cov" => StrongDual ℝ (Eu n)

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) := Fintype.ofFinite _

/-- The registered reference *including* the nonordinary rows and packet
output, projected to the very target used for the signed pencil. -/
abbrev registeredNativeAnchor {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (rows : OrdinaryFramePosition f ≃ Fin m) (slots : Fin m ↪ Fin s)
    (ord : Fin v ≃ PhysicalRegisterNames n W) (numbers : PhysicalNumericWeights n U L R)
    (input : PhysicalRegister.RawNames n W L R U ↪ N) (A : FiniteJetAtlas IM M)
    (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (t : Fin h → ℝ)
    (mark : PhysicalRegister.Mark n s pos W) (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (T : Eu q →L[ℝ] F) (y : Eu n) : Shape :=
  T.comp (registeredReferenceShape j w f rows slots b
    (fullRegisteredChartSample ord numbers input (affineGlobalField A f₀ (params t)) b e.symm)
    (completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)) y)

section Elected

variable {I Y : Type*} [Fintype I] {a : ℕ}
local notation "Raw" => I → (Eu 4) →L[ℝ] (Eu a)

theorem elect_registered_native_anchor {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ σ : S, σ ≠ 0 → 0 < metric σ σ) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ (Eu n))
    (w : Raw → Window Reg Lab Donor Copy n d p) (f : Raw → OldFrame n p q)
    (rows : ∀ u, OrdinaryFramePosition (f u) ≃ Fin m) (slots : Fin m ↪ Fin s)
    (ord : Fin v ≃ PhysicalRegisterNames n W) (numbers : PhysicalNumericWeights n U L R)
    (input : PhysicalRegister.RawNames n W L R U ↪ N) (A : FiniteJetAtlas IM M)
    (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (t : Fin h → ℝ)
    (mark : PhysicalRegister.Mark n s pos W) (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (T : Eu q →L[ℝ] F)
    (K : Set Z) (hK : IsCompact K) (atMark : Z → Eu n)
    (ref : M → Eu a) (π : Y → M) (rad χ : I → Y → ℝ) (cols : I → Y → (Eu 4) →L[ℝ] Eu a)
    {uDim : ℕ} (coord : (Fin uDim → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin uDim → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε) (count : finrank ℝ Z < installedGroupCount n * 3916)
    (g : ContMDiffRiemannianMetric IM ∞ (Eu n) (TangentSpace IM : M → Type _))
    (base : Z → M) (hbase : ContMDiff 𝓘(ℝ,Z) IM ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (haar : ∀ x d, (μ x d).IsAddHaarMeasure)
    (support : K → ∀ d, Set (NativeMarkSource 96 d)) (hsupp : ∀ x d, IsCompact (support x d)) :
    let anchor := fun u => registeredNativeAnchor j (w u) (f u) (rows u) slots ord numbers input A params f₀ t mark banks b e T
    let C := fun z : Raw × Z => anchor z.1 (atMark z.2)
    let D := fun z : Raw × Z => fderiv ℝ (anchor z.1) (atMark z.2)
    ∀ center : ∀ x : K, ReferenceCubicMarkRows (IM:=IM) n ref π rad χ cols j C D x,
    (∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ D z) →
    ∀ (τ : ∀ z, (C z).ker) (sign : Z → ℝ),
    (∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContinuousAt (fun z => (τ z : S)) z) →
    (∀ x : K, ContinuousAt sign (x:Z) ∧ (τ (0,(x:Z)) : S) = ((center x).stress : S) ∧ sign x = (center x).sign) →
    ∃ u ∈ Metric.ball (0:Raw) ε, coord.symm u ∉ prior ∧
      NativeSignedSamplingCover j metric b K (fun x => C (u,x)) (fun x => D (u,x)) (fun x => τ (u,x)) sign μ support := by
  intro anchor C D center hs τ sign ht hmark
  exact elect_shared_signed_native_haar_cover j metric hm b hdim K hK C D center hs τ sign ht hmark count coord prior hprior
    ε hε g base hbase μ haar support hsupp

/-- The original coefficient election retains joint smoothness on the
actual finite family of native cells. -/
theorem elect_registered_smooth_native_anchor {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ σ : S, σ ≠ 0 → 0 < metric σ σ) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ (Eu n))
    (w : Raw → Window Reg Lab Donor Copy n d p) (f : Raw → OldFrame n p q)
    (rows : ∀ u, OrdinaryFramePosition (f u) ≃ Fin m) (slots : Fin m ↪ Fin s)
    (ord : Fin v ≃ PhysicalRegisterNames n W) (numbers : PhysicalNumericWeights n U L R)
    (input : PhysicalRegister.RawNames n W L R U ↪ N) (A : FiniteJetAtlas IM M)
    (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (t : Fin h → ℝ)
    (mark : PhysicalRegister.Mark n s pos W) (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (T : Eu q →L[ℝ] F)
    (K : Set Z) (hK : IsCompact K) (atMark : Z → Eu n)
    (ref : M → Eu a) (π : Y → M) (rad χ : I → Y → ℝ) (cols : I → Y → (Eu 4) →L[ℝ] Eu a)
    {uDim : ℕ} (coord : (Fin uDim → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin uDim → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε) (count : finrank ℝ Z < installedGroupCount n * 3916)
    (g : ContMDiffRiemannianMetric IM ∞ (Eu n) (TangentSpace IM : M → Type _))
    (base : Z → M) (hbase : ContMDiff 𝓘(ℝ,Z) IM ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (haar : ∀ x d, (μ x d).IsAddHaarMeasure)
    (support : K → ∀ d, Set (NativeMarkSource 96 d)) (hsupp : ∀ x d, IsCompact (support x d)) :
    let anchor := fun u => registeredNativeAnchor j (w u) (f u) (rows u) slots ord numbers input A params f₀ t mark banks b e T
    let C := fun z : Raw × Z => anchor z.1 (atMark z.2)
    let D := fun z : Raw × Z => fderiv ℝ (anchor z.1) (atMark z.2)
    ∀ center : ∀ x : K, ReferenceCubicMarkRows (IM:=IM) n ref π rad χ cols j C D x,
    (∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ D z) →
    ∀ (τ : ∀ z, (C z).ker) (sign : Z → ℝ),
    (∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContinuousAt (fun z => (τ z : S)) z) →
    (∀ x : K, ContinuousAt sign (x:Z) ∧ (τ (0,(x:Z)) : S) = ((center x).stress : S) ∧ sign x = (center x).sign) →
    ∃ u ∈ Metric.ball (0:Raw) ε, coord.symm u ∉ prior ∧
      SmoothNativeSignedSamplingCover j metric b K (fun x => C (u,x)) (fun x => D (u,x)) (fun x => τ (u,x)) sign μ support := by
  intro anchor C D center hs τ sign ht hmark
  exact elect_shared_smooth_signed_native_haar_cover j metric hm b hdim K hK C D center hs τ sign ht hmark count coord prior hprior
    ε hε g base hbase μ haar support hsupp

/-- Elect the registered anchor and its material derivative with one section price
for all radial frequencies on the selected sampling cells. -/
theorem elect_registered_smooth_native_anchor_with_radial_section_bound {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ σ : S, σ ≠ 0 → 0 < metric σ σ) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ (Eu n))
    (w : Raw → Window Reg Lab Donor Copy n d p) (f : Raw → OldFrame n p q)
    (rows : ∀ u, OrdinaryFramePosition (f u) ≃ Fin m) (slots : Fin m ↪ Fin s)
    (ord : Fin v ≃ PhysicalRegisterNames n W) (numbers : PhysicalNumericWeights n U L R)
    (input : PhysicalRegister.RawNames n W L R U ↪ N) (A : FiniteJetAtlas IM M)
    (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (t : Fin h → ℝ)
    (mark : PhysicalRegister.Mark n s pos W) (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (T : Eu q →L[ℝ] F)
    (K : Set Z) (hK : IsCompact K) (atMark : Z → Eu n)
    (ref : M → Eu a) (π : Y → M) (rad χ : I → Y → ℝ) (cols : I → Y → (Eu 4) →L[ℝ] Eu a)
    {uDim : ℕ} (coord : (Fin uDim → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin uDim → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε) (count : finrank ℝ Z < installedGroupCount n * 3916)
    (g : ContMDiffRiemannianMetric IM ∞ (Eu n) (TangentSpace IM : M → Type _))
    (base : Z → M) (hbase : ContMDiff 𝓘(ℝ,Z) IM ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (haar : ∀ x d, (μ x d).IsAddHaarMeasure)
    (support : K → ∀ d, Set (NativeMarkSource 96 d)) (hsupp : ∀ x d, IsCompact (support x d)) :
    let anchor := fun u => registeredNativeAnchor j (w u) (f u) (rows u) slots ord numbers input A params f₀ t mark banks b e T
    let C := fun z : Raw × Z => anchor z.1 (atMark z.2)
    let D := fun z : Raw × Z => fderiv ℝ (anchor z.1) (atMark z.2)
    ∀ center : ∀ x : K, ReferenceCubicMarkRows (IM:=IM) n ref π rad χ cols j C D x,
    (∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ D z) →
    ∀ (τ : ∀ z, (C z).ker) (sign : Z → ℝ),
    (∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContinuousAt (fun z => (τ z : S)) z) →
    (∀ x : K, ContinuousAt sign (x:Z) ∧ (τ (0,(x:Z)) : S) = ((center x).stress : S) ∧ sign x = (center x).sign) →
    ∃ u ∈ Metric.ball (0:Raw) ε, coord.symm u ∉ prior ∧
      PricedSmoothNativeSignedSamplingCover j metric b K (fun x => C (u,x)) (fun x => D (u,x)) (fun x => τ (u,x)) sign μ support := by
  intro anchor C D center hs τ sign ht hmark
  exact elect_shared_smooth_signed_native_haar_cover_with_radial_section_bound (W := Eu n)
    j metric hm b hdim K hK C D center hs τ sign ht hmark count coord prior hprior ε hε
    g base hbase μ haar support hsupp

end Elected

/-- A single positive ordinary-coupling allowance and a single positive
shape residual price suffice for a prescribed full-jet error radius. -/
private theorem paid_jet_price (A B ρ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, p ≤ δ → A * (B*p+δ) ≤ ρ := by
  let d := (A+1)*(B+1)
  have hd : 0 < d := mul_pos (by linarith) (by linarith)
  refine ⟨ρ/d,div_pos hρ hd,?_⟩
  intro p hp
  have hδ := (div_pos hρ hd).le
  calc
    A * (B*p+ρ/d) ≤ A * ((B+1)*(ρ/d)) :=
      mul_le_mul_of_nonneg_left (by rw [add_mul,one_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_left hp hB) _) hA
    _ ≤ (A+1) * ((B+1)*(ρ/d)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hδ)
    _ = ρ := by rw [← mul_assoc]; change d*(ρ/d) = ρ; field_simp [hd.ne']

/-- The positive-coupling installation of the actual old frame enters
the elected leading chart when the registered reference jet lies within
half its radius at the observed material mark. Its Hermite
correction and full compact-support Haar law use the same cell, without
any equality between the positive-coupling held stack and the reference. -/
theorem registered_native_installed_sampling_of_reference_error {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f ≃ Fin m)
    (base : Recipe M m k) (slots : Fin m ↪ Fin s) (ord : Fin v ≃ PhysicalRegisterNames n W)
    (numbers : PhysicalNumericWeights n U L R) (input : PhysicalRegister.RawNames n W L R U ↪ N)
    (A : FiniteJetAtlas IM M) (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf₀ : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ a)) (t : Fin h → ℝ) (mark : PhysicalRegister.Mark n s pos W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (color : Site → Color) (target : Site → Fin s) (assign : Fin 2 → Quints n → Option Color)
    (η : Site → M → ℝ) (smoothEta : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (η a))
    (K : Set Z) (hK : IsCompact K) (atMark : Z → Eu n) (hpos : ContinuousOn atMark K)
    (domain : IsOpen w.domain) (within : MapsTo atMark K w.domain) (observed : MapsTo atMark K w.observations)
    (into : MapsTo w.point w.domain e.target) (hC : 1≤w.C)
    (cutoff : ∀ i : OrdinaryFramePosition f, ∀ y ∈ w.domain, 0≤f.cutoff i y ∧ f.cutoff i y≤1)
    (T : Eu q →L[ℝ] F) (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (support : K → ∀ d, Set (NativeMarkSource 96 d)) :
    let G := affineGlobalField A f₀ (params t)
    let baseline := fundedBaselineFields ord numbers input G mark banks
    let layout := fullPositionMeasuringLayout mark.name color target assign
    let frame := fun ε => frameFromOrdinaryRecipe f rows (namedCoupledOrdinaryRecipe base slots layout η baseline ε) e
    let anchor := registeredNativeAnchor j w f rows slots ord numbers input A params f₀ t mark banks b e T
    let actual := fun ε y => T.comp (terminalPhysicalShape j w (frame ε) y)
    ∀ (nominal : Z → Shape) (nominalJet : Z → Eu n →L[ℝ] Shape) (τ : ∀ z, (nominal z).ker) (sign : Z → ℝ),
    NativeSignedSamplingCover j metric b K nominal nominalJet τ sign μ support →
    ∃ l : K → StrongDual ℝ Cov, ∃ seed : ∀ x : K, NativeCubicCenter 96 j metric b (nominal x) (nominalJet x)
      (l x).ker (l x).ker (Fin 96),
    (∀ x : K, (seed x).stress = τ x ∧ (seed x).sign = sign x) ∧
    ∃ centers : Finset K, ∃ c : (i : centers) → NativeMarkedCell 96 Z (l i.val).ker (Eu n) S F (Fin n),
    ∃ U : centers → Set K, ∃ ρ δ r : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < r ∧ (∀ z : K, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
      ∀ z ∈ U i, dist (physicalShapeJetAt anchor (atMark z)) (nominal z,nominalJet z) ≤ ρ/2 →
      ∀ ε : ℝ, |ε| ≤ r → ∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ Rbudget price : ℝ,
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w (frame ε)) Rbudget →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price ≤ δ →
      (∀ y ∈ w.domain, (terminalCarrierReader w (frame ε) y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w (frame ε) y) →
      let y := atMark z
      let v := ((z:Z),(actual ε y,fderiv ℝ (actual ε) y))
      ∀ σ : (actual ε y).ker, ‖(σ:S)-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sign z| ≤ ρ →
        (c i).works j metric b (seed i.val) (μ i.val (c i).d) (support i.val (c i).d) v ∧
          ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ u ∈ support i.val (c i).d,
            ρ < (c i).sampledStress j (seed i.val).chart v (σ:S) a scale u := by
  intro G baseline layout frame anchor actual nominal nominalJet τ sign cover
  obtain ⟨l,seed,hmark,centers,c,U,ρ,hρ,hcov,hnom⟩ := cover
  obtain ⟨δ,hδ,hprice⟩ := paid_jet_price ‖terminalTargetChange (S:=S) T‖ ‖terminalTensorStressRead (q:=q) j‖
    (ρ/2) (norm_nonneg _) (norm_nonneg _) (half_pos hρ)
  have hsub : atMark '' K ⊆ w.domain := image_subset_iff.mpr within
  obtain ⟨r,hr,hreal⟩ := registeredOrdinaryModel_uniform j w f rows base slots ord numbers input A params f₀ hf₀ t
    mark banks b e chart color target assign η smoothEta (atMark '' K) (hK.image_of_continuousOn hpos) domain hsub into hC cutoff δ hδ
  refine ⟨l,seed,hmark,centers,c,U,ρ,δ,r,hρ,hδ,hr,hcov,?_⟩
  intro i
  obtain ⟨ho,hi,hscale,hconstant,hguard,huse⟩ := hnom i
  refine ⟨ho,hi,hscale,hconstant,hguard,?_⟩
  intro z hz hgap ε hε J Ω₀ Ω₁ initial history hist hJ Rbudget price hreader hresidual small absorb y v σ hσ a ha
  have hy : y ∈ atMark '' K := ⟨(z:Z),z.property,rfl⟩
  have h := (((hreal y hy).2 ε hε).2.2 J Ω₀ Ω₁ initial history hist hJ Rbudget price hreader hresidual absorb
    (observed z.property) F T)
  have hphysical : dist (physicalShapeJetAt (actual ε) y) (physicalShapeJetAt anchor y) ≤ ρ/2 := h.trans (hprice price small)
  have hdist : dist (physicalShapeJetAt (actual ε) y) (nominal z,nominalJet z) ≤ ρ := by
    apply (dist_triangle _ (physicalShapeJetAt anchor y) _).trans
    exact (add_le_add hphysical hgap).trans_eq (add_halves ρ)
  change max (dist (actual ε y) (nominal z)) (dist (fderiv ℝ (actual ε) y) (nominalJet z)) ≤ ρ at hdist
  have h₁ : ‖actual ε y - nominal z‖ ≤ ρ := by simpa only [dist_eq_norm] using (max_le_iff.mp hdist).1
  have h₂ : ‖fderiv ℝ (actual ε) y - nominalJet z‖ ≤ ρ := by simpa only [dist_eq_norm] using (max_le_iff.mp hdist).2
  exact huse z hz (z:Z) (by simpa only [dist_self] using hρ.le) (actual ε y) h₁ (fderiv ℝ (actual ε) y) h₂ (σ:S) hσ a ha

/-- The positive-coupling installation of the actual old frame enters
the elected reference chart on every observed material mark. Its Hermite
correction and full compact-support Haar law use the same cell, without
any equality between the positive-coupling held stack and the reference. -/
theorem registered_native_installed_sampling {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f ≃ Fin m)
    (base : Recipe M m k) (slots : Fin m ↪ Fin s) (ord : Fin v ≃ PhysicalRegisterNames n W)
    (numbers : PhysicalNumericWeights n U L R) (input : PhysicalRegister.RawNames n W L R U ↪ N)
    (A : FiniteJetAtlas IM M) (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf₀ : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ a)) (t : Fin h → ℝ) (mark : PhysicalRegister.Mark n s pos W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (color : Site → Color) (target : Site → Fin s) (assign : Fin 2 → Quints n → Option Color)
    (η : Site → M → ℝ) (smoothEta : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (η a))
    (K : Set Z) (hK : IsCompact K) (atMark : Z → Eu n) (hpos : ContinuousOn atMark K)
    (domain : IsOpen w.domain) (within : MapsTo atMark K w.domain) (observed : MapsTo atMark K w.observations)
    (into : MapsTo w.point w.domain e.target) (hC : 1≤w.C)
    (cutoff : ∀ i : OrdinaryFramePosition f, ∀ y ∈ w.domain, 0≤f.cutoff i y ∧ f.cutoff i y≤1)
    (T : Eu q →L[ℝ] F) (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (support : K → ∀ d, Set (NativeMarkSource 96 d)) :
    let G := affineGlobalField A f₀ (params t)
    let baseline := fundedBaselineFields ord numbers input G mark banks
    let layout := fullPositionMeasuringLayout mark.name color target assign
    let frame := fun ε => frameFromOrdinaryRecipe f rows (namedCoupledOrdinaryRecipe base slots layout η baseline ε) e
    let anchor := registeredNativeAnchor j w f rows slots ord numbers input A params f₀ t mark banks b e T
    let nominal := fun z => anchor (atMark z)
    let nominalJet := fun z => fderiv ℝ anchor (atMark z)
    let actual := fun ε y => T.comp (terminalPhysicalShape j w (frame ε) y)
    ∀ (τ : ∀ z, (nominal z).ker) (sign : Z → ℝ),
    NativeSignedSamplingCover j metric b K nominal nominalJet τ sign μ support →
    ∃ l : K → StrongDual ℝ Cov, ∃ seed : ∀ x : K, NativeCubicCenter 96 j metric b (nominal x) (nominalJet x)
      (l x).ker (l x).ker (Fin 96),
    (∀ x : K, (seed x).stress = τ x ∧ (seed x).sign = sign x) ∧
    ∃ centers : Finset K, ∃ c : (i : centers) → NativeMarkedCell 96 Z (l i.val).ker (Eu n) S F (Fin n),
    ∃ U : centers → Set K, ∃ ρ δ r : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < r ∧ (∀ z : K, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
      ∀ z ∈ U i, ∀ ε : ℝ, |ε| ≤ r → ∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ Rbudget price : ℝ,
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w (frame ε)) Rbudget →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price ≤ δ →
      (∀ y ∈ w.domain, (terminalCarrierReader w (frame ε) y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w (frame ε) y) →
      let y := atMark z
      let v := ((z:Z),(actual ε y,fderiv ℝ (actual ε) y))
      ∀ σ : (actual ε y).ker, ‖(σ:S)-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sign z| ≤ ρ →
        (c i).works j metric b (seed i.val) (μ i.val (c i).d) (support i.val (c i).d) v ∧
          ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ u ∈ support i.val (c i).d,
            ρ < (c i).sampledStress j (seed i.val).chart v (σ:S) a scale u := by
  intro G baseline layout frame anchor nominal nominalJet actual τ sign cover
  obtain ⟨l,seed,hmark,centers,c,U,ρ,δ,r,hρ,hδ,hr,hcov,hwork⟩ :=
    registered_native_installed_sampling_of_reference_error j metric w f rows base slots ord numbers input A params f₀ hf₀ t
      mark banks b e chart color target assign η smoothEta K hK atMark hpos domain within observed into hC cutoff T μ support
      nominal nominalJet τ sign cover
  refine ⟨l,seed,hmark,centers,c,U,ρ,δ,r,hρ,hδ,hr,hcov,?_⟩
  intro i
  obtain ⟨ho,hc,hcap,hconst,hguard,huse⟩ := hwork i
  refine ⟨ho,hc,hcap,hconst,hguard,?_⟩
  intro z hz
  apply huse z hz
  change dist (physicalShapeJetAt anchor (atMark z)) (physicalShapeJetAt anchor (atMark z)) ≤ ρ/2
  rw [dist_self]
  exact (half_pos hρ).le

/-- The exact same physical full-jet error estimate preserves the smooth
frames, Hessian and angular map supplied by the original election. -/
theorem registered_smooth_native_installed_sampling_of_reference_error {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f ≃ Fin m)
    (base : Recipe M m k) (slots : Fin m ↪ Fin s) (ord : Fin v ≃ PhysicalRegisterNames n W)
    (numbers : PhysicalNumericWeights n U L R) (input : PhysicalRegister.RawNames n W L R U ↪ N)
    (A : FiniteJetAtlas IM M) (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf₀ : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ a)) (t : Fin h → ℝ) (mark : PhysicalRegister.Mark n s pos W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (color : Site → Color) (target : Site → Fin s) (assign : Fin 2 → Quints n → Option Color)
    (η : Site → M → ℝ) (smoothEta : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (η a))
    (K : Set Z) (hK : IsCompact K) (atMark : Z → Eu n) (hpos : ContinuousOn atMark K)
    (domain : IsOpen w.domain) (within : MapsTo atMark K w.domain) (observed : MapsTo atMark K w.observations)
    (into : MapsTo w.point w.domain e.target) (hC : 1≤w.C)
    (cutoff : ∀ i : OrdinaryFramePosition f, ∀ y ∈ w.domain, 0≤f.cutoff i y ∧ f.cutoff i y≤1)
    (T : Eu q →L[ℝ] F) (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (support : K → ∀ d, Set (NativeMarkSource 96 d)) :
    let G := affineGlobalField A f₀ (params t)
    let baseline := fundedBaselineFields ord numbers input G mark banks
    let layout := fullPositionMeasuringLayout mark.name color target assign
    let frame := fun ε => frameFromOrdinaryRecipe f rows (namedCoupledOrdinaryRecipe base slots layout η baseline ε) e
    let anchor := registeredNativeAnchor j w f rows slots ord numbers input A params f₀ t mark banks b e T
    let actual := fun ε y => T.comp (terminalPhysicalShape j w (frame ε) y)
    ∀ (nominal : Z → Shape) (nominalJet : Z → Eu n →L[ℝ] Shape) (τ : ∀ z, (nominal z).ker) (sign : Z → ℝ),
    SmoothNativeSignedSamplingCover j metric b K nominal nominalJet τ sign μ support →
    ∃ l : K → StrongDual ℝ Cov, ∃ seed : ∀ x : K, NativeCubicCenter 96 j metric b (nominal x) (nominalJet x)
      (l x).ker (l x).ker (Fin 96),
    (∀ x : K, (seed x).stress = τ x ∧ (seed x).sign = sign x) ∧
    ∃ centers : Finset K, ∃ c : (i : centers) → NativeMarkedCell 96 Z (l i.val).ker (Eu n) S F (Fin n),
    ∃ U : centers → Set K, ∃ ρ δ r : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < r ∧ (∀ z : K, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
      (c i).smoothOnGuard ∧ ∀ z ∈ U i, dist (physicalShapeJetAt anchor (atMark z)) (nominal z,nominalJet z) ≤ ρ/2 →
      ∀ ε : ℝ, |ε| ≤ r → ∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ Rbudget price : ℝ,
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w (frame ε)) Rbudget →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price ≤ δ →
      (∀ y ∈ w.domain, (terminalCarrierReader w (frame ε) y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w (frame ε) y) →
      let y := atMark z
      let v := ((z:Z),(actual ε y,fderiv ℝ (actual ε) y))
      ∀ σ : (actual ε y).ker, ‖(σ:S)-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sign z| ≤ ρ →
        (c i).works j metric b (seed i.val) (μ i.val (c i).d) (support i.val (c i).d) v ∧
          ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ u ∈ support i.val (c i).d,
            ρ < (c i).sampledStress j (seed i.val).chart v (σ:S) a scale u := by
  intro G baseline layout frame anchor actual nominal nominalJet τ sign cover
  obtain ⟨l,seed,hmark,centers,c,U,ρ,hρ,hcov,hnom⟩ := cover
  obtain ⟨δ,hδ,hprice⟩ := paid_jet_price ‖terminalTargetChange (S:=S) T‖ ‖terminalTensorStressRead (q:=q) j‖
    (ρ/2) (norm_nonneg _) (norm_nonneg _) (half_pos hρ)
  have hsub : atMark '' K ⊆ w.domain := image_subset_iff.mpr within
  obtain ⟨r,hr,hreal⟩ := registeredOrdinaryModel_uniform j w f rows base slots ord numbers input A params f₀ hf₀ t
    mark banks b e chart color target assign η smoothEta (atMark '' K) (hK.image_of_continuousOn hpos) domain hsub into hC cutoff δ hδ
  refine ⟨l,seed,hmark,centers,c,U,ρ,δ,r,hρ,hδ,hr,hcov,?_⟩
  intro i
  obtain ⟨ho,hi,hscale,hconstant,hguard,hsmooth,huse⟩ := hnom i
  refine ⟨ho,hi,hscale,hconstant,hguard,hsmooth,?_⟩
  intro z hz hgap ε hε J Ω₀ Ω₁ initial history hist hJ Rbudget price hreader hresidual small absorb y v σ hσ a ha
  have hy : y ∈ atMark '' K := ⟨(z:Z),z.property,rfl⟩
  have h := (((hreal y hy).2 ε hε).2.2 J Ω₀ Ω₁ initial history hist hJ Rbudget price hreader hresidual absorb
    (observed z.property) F T)
  have hphysical : dist (physicalShapeJetAt (actual ε) y) (physicalShapeJetAt anchor y) ≤ ρ/2 := h.trans (hprice price small)
  have hdist : dist (physicalShapeJetAt (actual ε) y) (nominal z,nominalJet z) ≤ ρ := by
    apply (dist_triangle _ (physicalShapeJetAt anchor y) _).trans
    exact (add_le_add hphysical hgap).trans_eq (add_halves ρ)
  change max (dist (actual ε y) (nominal z)) (dist (fderiv ℝ (actual ε) y) (nominalJet z)) ≤ ρ at hdist
  have h₁ : ‖actual ε y - nominal z‖ ≤ ρ := by simpa only [dist_eq_norm] using (max_le_iff.mp hdist).1
  have h₂ : ‖fderiv ℝ (actual ε) y - nominalJet z‖ ≤ ρ := by simpa only [dist_eq_norm] using (max_le_iff.mp hdist).2
  exact huse z hz (z:Z) (by simpa only [dist_self] using hρ.le) (actual ε y) h₁ (fderiv ℝ (actual ε) y) h₂ (σ:S) hσ a ha

/-- At the original nominal reference, no additional reference error
is charged and the same smooth native cells apply. -/
theorem registered_smooth_native_installed_sampling {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f ≃ Fin m)
    (base : Recipe M m k) (slots : Fin m ↪ Fin s) (ord : Fin v ≃ PhysicalRegisterNames n W)
    (numbers : PhysicalNumericWeights n U L R) (input : PhysicalRegister.RawNames n W L R U ↪ N)
    (A : FiniteJetAtlas IM M) (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf₀ : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ a)) (t : Fin h → ℝ) (mark : PhysicalRegister.Mark n s pos W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (color : Site → Color) (target : Site → Fin s) (assign : Fin 2 → Quints n → Option Color)
    (η : Site → M → ℝ) (smoothEta : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (η a))
    (K : Set Z) (hK : IsCompact K) (atMark : Z → Eu n) (hpos : ContinuousOn atMark K)
    (domain : IsOpen w.domain) (within : MapsTo atMark K w.domain) (observed : MapsTo atMark K w.observations)
    (into : MapsTo w.point w.domain e.target) (hC : 1≤w.C)
    (cutoff : ∀ i : OrdinaryFramePosition f, ∀ y ∈ w.domain, 0≤f.cutoff i y ∧ f.cutoff i y≤1)
    (T : Eu q →L[ℝ] F) (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (support : K → ∀ d, Set (NativeMarkSource 96 d)) :
    let G := affineGlobalField A f₀ (params t)
    let baseline := fundedBaselineFields ord numbers input G mark banks
    let layout := fullPositionMeasuringLayout mark.name color target assign
    let frame := fun ε => frameFromOrdinaryRecipe f rows (namedCoupledOrdinaryRecipe base slots layout η baseline ε) e
    let anchor := registeredNativeAnchor j w f rows slots ord numbers input A params f₀ t mark banks b e T
    let nominal := fun z => anchor (atMark z)
    let nominalJet := fun z => fderiv ℝ anchor (atMark z)
    let actual := fun ε y => T.comp (terminalPhysicalShape j w (frame ε) y)
    ∀ (τ : ∀ z, (nominal z).ker) (sign : Z → ℝ),
    SmoothNativeSignedSamplingCover j metric b K nominal nominalJet τ sign μ support →
    ∃ l : K → StrongDual ℝ Cov, ∃ seed : ∀ x : K, NativeCubicCenter 96 j metric b (nominal x) (nominalJet x)
      (l x).ker (l x).ker (Fin 96),
    (∀ x : K, (seed x).stress = τ x ∧ (seed x).sign = sign x) ∧
    ∃ centers : Finset K, ∃ c : (i : centers) → NativeMarkedCell 96 Z (l i.val).ker (Eu n) S F (Fin n),
    ∃ U : centers → Set K, ∃ ρ δ r : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < r ∧ (∀ z : K, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
      (c i).smoothOnGuard ∧ ∀ z ∈ U i, ∀ ε : ℝ, |ε| ≤ r → ∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ Rbudget price : ℝ,
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w (frame ε)) Rbudget →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price ≤ δ →
      (∀ y ∈ w.domain, (terminalCarrierReader w (frame ε) y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w (frame ε) y) →
      let y := atMark z
      let v := ((z:Z),(actual ε y,fderiv ℝ (actual ε) y))
      ∀ σ : (actual ε y).ker, ‖(σ:S)-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sign z| ≤ ρ →
        (c i).works j metric b (seed i.val) (μ i.val (c i).d) (support i.val (c i).d) v ∧
          ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ u ∈ support i.val (c i).d,
            ρ < (c i).sampledStress j (seed i.val).chart v (σ:S) a scale u := by
  intro G baseline layout frame anchor nominal nominalJet actual τ sign cover
  obtain ⟨l,seed,hmark,centers,c,U,ρ,δ,r,hρ,hδ,hr,hcov,hwork⟩ :=
    registered_smooth_native_installed_sampling_of_reference_error j metric w f rows base slots ord numbers input A params f₀ hf₀ t
      mark banks b e chart color target assign η smoothEta K hK atMark hpos domain within observed into hC cutoff T μ support
      nominal nominalJet τ sign cover
  refine ⟨l,seed,hmark,centers,c,U,ρ,δ,r,hρ,hδ,hr,hcov,?_⟩
  intro i
  obtain ⟨ho,hc,hcap,hconst,hguard,hsmooth,huse⟩ := hwork i
  refine ⟨ho,hc,hcap,hconst,hguard,hsmooth,?_⟩
  intro z hz
  apply huse z hz
  change dist (physicalShapeJetAt anchor (atMark z)) (physicalShapeJetAt anchor (atMark z)) ≤ ρ/2
  rw [dist_self]
  exact (half_pos hρ).le

section ElectedInstallation

variable {I Y : Type*} [Fintype I] {a : ℕ}
local notation "Raw" => I → (Eu 4) →L[ℝ] (Eu a)

/-- One registered coefficient fixes the reference jet, native cells and radial
section price before the ordinary recipe is installed. On those same cells the
bound applies to the actual terminal shape and its material derivative. -/
theorem elect_registered_smooth_native_installed_sampling_with_radial_section_bound {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ σ : S, σ ≠ 0 → 0 < metric σ σ) (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ (Eu n))
    (w : Raw → Window Reg Lab Donor Copy n d p) (f : Raw → OldFrame n p q)
    (rows : ∀ u, OrdinaryFramePosition (f u) ≃ Fin m) (slots : Fin m ↪ Fin s)
    (ord : Fin v ≃ PhysicalRegisterNames n W) (numbers : PhysicalNumericWeights n U L R)
    (input : PhysicalRegister.RawNames n W L R U ↪ N) (A : FiniteJetAtlas IM M)
    (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (t : Fin h → ℝ)
    (mark : PhysicalRegister.Mark n s pos W) (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (T : Eu q →L[ℝ] F)
    (K : Set Z) (hK : IsCompact K) (atMark : Z → Eu n)
    (ref : M → Eu a) (π : Y → M) (rad χ : I → Y → ℝ) (cols : I → Y → (Eu 4) →L[ℝ] Eu a)
    {uDim : ℕ} (coord : (Fin uDim → ℝ) ≃L[ℝ] Raw) (prior : Set (Fin uDim → ℝ)) (hprior : volume prior = 0)
    (ε : ℝ) (hε : 0 < ε) (count : finrank ℝ Z < installedGroupCount n * 3916)
    (g : ContMDiffRiemannianMetric IM ∞ (Eu n) (TangentSpace IM : M → Type _))
    (base : Z → M) (hbase : ContMDiff 𝓘(ℝ,Z) IM ∞ base)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (haar : ∀ x d, (μ x d).IsAddHaarMeasure)
    (support : K → ∀ d, Set (NativeMarkSource 96 d)) (hsupp : ∀ x d, IsCompact (support x d)) :
    let anchor := fun u => registeredNativeAnchor j (w u) (f u) (rows u) slots ord numbers input A params f₀ t mark banks b e T
    let C := fun z : Raw × Z => anchor z.1 (atMark z.2)
    let D := fun z : Raw × Z => fderiv ℝ (anchor z.1) (atMark z.2)
    ∀ center : ∀ x : K, ReferenceCubicMarkRows (IM:=IM) n ref π rad χ cols j C D x,
    (∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ D z) →
    ∀ (τ : ∀ z, (C z).ker) (sign : Z → ℝ),
    (∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContinuousAt (fun z => (τ z : S)) z) →
    (∀ x : K, ContinuousAt sign (x:Z) ∧ (τ (0,(x:Z)) : S) = ((center x).stress : S) ∧ sign x = (center x).sign) →
    ∃ u ∈ Metric.ball (0:Raw) ε, coord.symm u ∉ prior ∧
    ∃ l : K → StrongDual ℝ Cov, ∃ seed : ∀ x : K,
      NativeCubicCenter 96 j metric b (C (u,x)) (D (u,x)) (l x).ker (l x).ker (Fin 96),
    (∀ x : K, (seed x).stress = τ (u,x) ∧ (seed x).sign = sign x) ∧
    ∃ centers : Finset K, ∃ c : (i : centers) → NativeMarkedCell 96 Z (l i.val).ker (Eu n) S F (Fin n),
    ∃ O : centers → Set K, ∃ ρ sectionPrice δ : ℝ, 0 < ρ ∧ 0 < sectionPrice ∧ 0 < δ ∧
      (∀ z : K, ∃ i, z ∈ O i) ∧
      (∀ i, IsOpen (O i) ∧ i.val ∈ O i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧
        IsOpen (c i).guard ∧ (c i).smoothOnGuard) ∧
      ∀ (recipe : Recipe M m k), (∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i)) →
      e ∈ IsManifold.maximalAtlas IM ∞ M →
      ∀ (color : Site → Color) (target : Site → Fin s) (assign : Fin 2 → Quints n → Option Color)
        (η : Site → M → ℝ), (∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (η i)) →
      ContinuousOn atMark K → IsOpen (w u).domain →
      MapsTo atMark K (w u).domain → MapsTo atMark K (w u).observations →
      MapsTo (w u).point (w u).domain e.target → 1 ≤ (w u).C →
      (∀ i : OrdinaryFramePosition (f u), ∀ y ∈ (w u).domain, 0 ≤ (f u).cutoff i y ∧ (f u).cutoff i y ≤ 1) →
      let G := affineGlobalField A f₀ (params t)
      let baseline := fundedBaselineFields ord numbers input G mark banks
      let layout := fullPositionMeasuringLayout mark.name color target assign
      let frame := fun κ => frameFromOrdinaryRecipe (f u) (rows u) (namedCoupledOrdinaryRecipe recipe slots layout η baseline κ) e
      let actual := fun κ y => T.comp (terminalPhysicalShape j (w u) (frame κ) y)
      ∃ r : ℝ, 0 < r ∧ ∀ i, ∀ z ∈ O i, ∀ κ : ℝ, |κ| ≤ r →
        ∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
        ShapeInputs J Ω₀ Ω₁ initial history (w u) (frame κ) → 1 ≤ J → ∀ Rbudget price : ℝ,
        JetBudget J nativeScale (w u).domain (w u).observations (terminalCarrierReader (w u) (frame κ)) Rbudget →
        JetBudget J nativeScale (w u).domain (w u).observations (shapeResidual (w u) (frame κ)) price → price ≤ δ →
        (∀ y ∈ (w u).domain, (terminalCarrierReader (w u) (frame κ) y).comp
          (firstJetNormal (fderiv ℝ ((w u).old+(w u).Z) y)).starProjection = terminalCarrierReader (w u) (frame κ) y) →
        let y := atMark z
        let point := ((z:Z),(actual κ y,fderiv ℝ (actual κ) y))
        (c i).works j metric b (seed i.val) (μ i.val (c i).d) (support i.val (c i).d) point ∧
          (∀ σ : (actual κ y).ker, ‖(σ:S)-(τ (u,z):S)‖ ≤ ρ → ∀ sign' : ℝ, |sign'-sign z| ≤ ρ →
            ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ sample ∈ support i.val (c i).d,
              ρ < (c i).sampledStress j (seed i.val).chart point (σ:S) sign' scale sample) ∧
          Function.Surjective (actual κ y) ∧
          ∀ scale ∈ Icc (0:ℝ) (c i).scale, ∀ sample ∈ support i.val (c i).d, ∀ radius : ℝ, 1 ≤ radius →
            ContinuousLinearMap.opNorm (E := StrongDual ℝ (actual κ y).ker) (F := Cov) (σ₁₂ := RingHom.id ℝ)
              (mixedStressRangeSection j (actual κ y) (radius • (seed i.val).chart
                (1,(c i).angle (point,(c i).sectionPoint point + scale • sample)))) ≤ radius⁻¹ * sectionPrice := by
  intro anchor C D center hs τ sign ht hmark
  obtain ⟨u,hu,avoid,cover⟩ := elect_registered_smooth_native_anchor_with_radial_section_bound
    j metric hm hdim w f rows slots ord numbers input A params f₀ t mark banks b e T K hK atMark
    ref π rad χ cols coord prior hprior ε hε count g base hbase μ haar support hsupp center hs τ sign ht hmark
  obtain ⟨l,seed,hseed,centers,c,O,ρ,sectionPrice,hρ,hprice,hcov,hcell⟩ := cover
  obtain ⟨δ,hδ,terminal⟩ := paid_jet_price ‖terminalTargetChange (S:=S) T‖ ‖terminalTensorStressRead (q:=q) j‖
    (ρ/2) (norm_nonneg _) (norm_nonneg _) (half_pos hρ)
  refine ⟨u,hu,avoid,l,seed,hseed,centers,c,O,ρ,sectionPrice,δ,hρ,hprice,hδ,hcov,?_,?_⟩
  · intro i
    obtain ⟨ho,hi,hscale,hconst,hguard,hsmooth,_⟩ := hcell i
    exact ⟨ho,hi,hscale,hconst,hguard,hsmooth⟩
  · intro recipe hf₀ chart color target assign η smoothEta hpos domain within observed into hC cutoff
      G baseline layout frame actual
    have hsub : atMark '' K ⊆ (w u).domain := image_subset_iff.mpr within
    obtain ⟨r,hr,hreal⟩ := registeredOrdinaryModel_uniform j (w u) (f u) (rows u) recipe slots ord numbers input
      A params f₀ hf₀ t mark banks b e chart color target assign η smoothEta (atMark '' K)
      (hK.image_of_continuousOn hpos) domain hsub into hC cutoff δ hδ
    refine ⟨r,hr,?_⟩
    intro i z hz κ hκ J Ω₀ Ω₁ initial history hist hJ Rbudget price hreader hresidual small absorb y point
    have hy : y ∈ atMark '' K := ⟨(z:Z),z.property,rfl⟩
    have physical := (((hreal y hy).2 κ hκ).2.2 J Ω₀ Ω₁ initial history hist hJ Rbudget price
      hreader hresidual absorb (observed z.property) F T)
    have distJet : dist (physicalShapeJetAt (actual κ) y) (physicalShapeJetAt (anchor u) y) ≤ ρ :=
      (physical.trans (terminal price small)).trans (half_le_self hρ.le)
    change max (dist (actual κ y) (C (u,z))) (dist (fderiv ℝ (actual κ) y) (D (u,z))) ≤ ρ at distJet
    have hvalue : ‖actual κ y-C (u,z)‖ ≤ ρ := by simpa only [dist_eq_norm] using (max_le_iff.mp distJet).1
    have hjet : ‖fderiv ℝ (actual κ) y-D (u,z)‖ ≤ ρ := by simpa only [dist_eq_norm] using (max_le_iff.mp distJet).2
    obtain ⟨_,_,_,_,_,_,use⟩ := hcell i
    have raw := use z hz (z:Z) (by simpa only [dist_self] using hρ.le)
      (actual κ y) hvalue (fderiv ℝ (actual κ) y) hjet
    obtain ⟨works,_,onto,radial⟩ := raw (τ (u,z):S) (by simpa using hρ.le) (sign z) (by simpa using hρ.le)
    exact ⟨works,fun σ hσ sign' hsign => (raw (σ:S) hσ sign' hsign).2.1,onto,radial⟩

end ElectedInstallation

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.elect_registered_native_anchor
#print axioms CriticalEmbedding.SignedPencils.P04.registered_native_installed_sampling_of_reference_error
#print axioms CriticalEmbedding.SignedPencils.P04.registered_native_installed_sampling

#print axioms CriticalEmbedding.SignedPencils.P04.elect_registered_smooth_native_anchor
#print axioms CriticalEmbedding.SignedPencils.P04.elect_registered_smooth_native_anchor_with_radial_section_bound
#print axioms CriticalEmbedding.SignedPencils.P04.registered_smooth_native_installed_sampling_of_reference_error
#print axioms CriticalEmbedding.SignedPencils.P04.registered_smooth_native_installed_sampling
#print axioms CriticalEmbedding.SignedPencils.P04.elect_registered_smooth_native_installed_sampling_with_radial_section_bound
