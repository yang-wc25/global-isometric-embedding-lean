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

private theorem projected_jet_dist_of_difference
    {X E G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) (a b : X → E) (x : X) {price : ℝ}
    (hd : DifferentiableAt ℝ (fun z => a z - b z) x) (hv : ‖a x - b x‖ ≤ price)
    (hj : ‖fderiv ℝ (fun z => a z - b z) x‖ ≤ price) :
    dist ((L (a x), fderiv ℝ (L ∘ a) x) : G × (X →L[ℝ] G))
      (L (b x), fderiv ℝ (L ∘ b) x) ≤ ‖L‖ * price := by
  let d := fun z => a z - b z
  let D := L.comp (fderiv ℝ d x)
  have hD : HasFDerivAt (L ∘ d) D x := L.hasFDerivAt.comp x hd.hasFDerivAt
  rw [Prod.dist_eq]
  apply max_le
  · rw [dist_eq_norm, ← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg L))
  · by_cases hb : DifferentiableAt ℝ (L ∘ b) x
    · have heq : L ∘ a = fun z => (L ∘ d) z + (L ∘ b) z := by
        funext z
        simp only [Function.comp_apply, d, map_sub, sub_add_cancel]
      have ha : HasFDerivAt (L ∘ a) (D + fderiv ℝ (L ∘ b) x) x := by
        rw [heq]
        exact hD.add hb.hasFDerivAt
      rw [dist_eq_norm, ha.fderiv, add_sub_cancel_right]
      exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hj (norm_nonneg L))
    · have ha : ¬ DifferentiableAt ℝ (L ∘ a) x := by
        intro h
        apply hb
        have heq : L ∘ b = fun z => (L ∘ a) z - (L ∘ d) z := by
          funext z
          simp only [Function.comp_apply, d, map_sub]
          abel
        rw [heq]
        exact h.sub hD.differentiableAt
      rw [fderiv_zero_of_not_differentiableAt ha, fderiv_zero_of_not_differentiableAt hb, dist_self]
      exact mul_nonneg (norm_nonneg L) ((norm_nonneg _).trans hv)

private theorem registered_projected_reference_uniform {pos : 0<n} (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f → Fin m)
    (base : Recipe M m k) (slots : Fin m → Fin s) (ord : Fin v ≃ PhysicalRegisterNames n W)
    (numbers : PhysicalNumericWeights n U L R) (input : PhysicalRegister.RawNames n W L R U ↪ N)
    (A : FiniteJetAtlas IM M) (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf₀ : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ a)) (t : Fin h → ℝ) (mark : PhysicalRegister.Mark n s pos W)
    (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (b : Basis (Fin n) ℝ (Eu n)) (e : OpenPartialHomeomorph M (Eu n)) (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (color : Site → Color) (target : Site → Fin s) (assign : Fin 2 → Quints n → Option Color)
    (η : Site → M → ℝ) (smoothEta : ∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (η a))
    (K : Set (Eu n)) (compact : IsCompact K) (domain : IsOpen w.domain) (within : K ⊆ w.domain)
    (into : MapsTo w.point w.domain e.target) (hC : 1≤w.C)
    (cutoff : ∀ i : OrdinaryFramePosition f, ∀ y ∈ w.domain, 0≤f.cutoff i y ∧ f.cutoff i y≤1)
    (δ : ℝ) (positive : 0 < δ) (T : Eu q →L[ℝ] F) :
    let G := affineGlobalField A f₀ (params t)
    let baseline := fundedBaselineFields ord numbers input G mark banks
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let P := fullRegisteredChartSample ord numbers input G b e.symm
    let raw := registeredReferenceShape j w f rows slots b P first
    let layout := fullPositionMeasuringLayout mark.name color target assign
    let data := fun ε => namedCoupledOrdinaryRecipe base slots layout η baseline ε
    let frame := fun ε => frameFromOrdinaryRecipe f rows (data ε) e
    ∃ r > (0:ℝ), ∀ y ∈ K, ∀ ε : ℝ, |ε| ≤ r →
      ∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ price : ℝ,
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price →
      y ∈ w.observations →
      dist (physicalShapeJetAt (fun x => T.comp (terminalPhysicalShape j w (frame ε) x)) y)
        (physicalShapeJetAt (fun x => T.comp (raw x)) y) ≤
        ‖terminalTargetChange (S := S) T‖ * (‖terminalTensorStressRead (q := q) j‖*price+δ) := by
  intro G baseline first P raw layout data frame
  let total := fun ε => terminalModelShape j w (frame ε)
  let localPhases := fun ε => localSolvedObservations slots layout (fun i => η i ∘ e.symm) (baseline ∘ e.symm) ε
  let ordinary := fun ε => ordinaryPhaseStress j f rows (localPhases ε) w.point
  have phases (ε : ℝ) : (fun i => (data ε).phase i ∘ (e.symm : Eu n → M)) = localPhases ε :=
    funext (namedCoupledOrdinaryRecipe_chart base slots layout η baseline e ε)
  have flat : localPhases 0 = fun i x => baseline (e.symm x) (slots i) := localSolvedObservations_zero _ _ _ _
  have rg (a : N) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (G a) := (hf₀ a).add (finiteJetField_contMDiff A (params t) a)
  have gf (i : Fin s) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => baseline x i) :=
    linearMaterialPotential_smooth _ _ (fun a => rg (input a))
  have smooth (i : Fin s) : ContDiffOn ℝ ∞ (fun x => baseline (e.symm x) i) e.target :=
    ((gf i).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn
  have sel (i : Site) : ContDiffOn ℝ ∞ (η i ∘ e.symm) e.target :=
    ((smoothEta i).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn
  have reg (a : PhysicalRegister.RawNames n W L R U) (x : Eu n) (hx : x ∈ e.target) :
      DifferentiableAt ℝ (G (input a) ∘ e.symm) x :=
    (((rg (input a)).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn.contDiffAt
      (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have point : ContDiff ℝ ∞ w.point := contDiff_const.add (contDiff_id.const_smul _)
  obtain ⟨r,hr,ordinaryJets⟩ := coupledOrdinaryStress_uniform j f rows slots layout (fun i => η i ∘ e.symm)
    (baseline ∘ e.symm) w.point point e.target K e.open_target compact (fun y hy => into (within hy))
    sel (contDiffOn_pi.mpr smooth) δ positive
  have split (ε : ℝ) (z : Eu n) (hz : z ∈ w.domain) :
      total ε z = ordinary ε z + terminalTensorStressRead j (nonordinaryTerminalTensor w f z) := by
    exact (frameFromOrdinaryRecipe_model j w f rows (data ε) e z hC (fun i => cutoff i z hz)).trans
      (by rw [phases ε])
  refine ⟨r,hr,?_⟩
  intro y hy ε hε J Ω₀ Ω₁ initial history hist hJ price budget seen
  have ho := ordinaryJets ε hε y hy
  change DifferentiableAt ℝ (ordinary ε) y ∧ DifferentiableAt ℝ (ordinaryPhaseStress j f rows
    (fun i x => baseline (e.symm x) (slots i)) w.point) y ∧ _ at ho
  rw [← flat] at ho
  have diff : (fun z => total ε z - raw z) =ᶠ[𝓝 y] fun z => ordinary ε z - ordinary 0 z := by
    filter_upwards [domain.mem_nhds (within hy)] with z hz
    have anchor : total 0 z = raw z := registeredReferenceShape_anchor j w f rows base slots ord numbers input
      G mark banks b e layout η z hC (fun i => cutoff i z hz) (fun a => reg a _ (into hz))
    rw [← anchor,split ε z hz,split 0 z hz]
    abel
  have hdiff : HasFDerivAt (fun z => total ε z - raw z)
      (fderiv ℝ (ordinary ε) y - fderiv ℝ (ordinary 0) y) y :=
    (ho.1.hasFDerivAt.sub ho.2.1.hasFDerivAt).congr_of_eventuallyEq diff
  have ordinaryBound := ho.2.2
  change max (dist (ordinary ε y) (ordinary 0 y))
    (dist (fderiv ℝ (ordinary ε) y) (fderiv ℝ (ordinary 0) y)) < δ at ordinaryBound
  simp only [dist_eq_norm, max_lt_iff] at ordinaryBound
  let changeTarget := terminalTargetChange (S := S) T
  have modelBound := projected_jet_dist_of_difference changeTarget (total ε) raw y hdiff.differentiableAt (price := δ)
    (by rw [show total ε y - raw y = ordinary ε y - ordinary 0 y from diff.eq_of_nhds]; exact ordinaryBound.1.le)
    (by rw [hdiff.fderiv]; exact ordinaryBound.2.le)
  let physical := terminalPhysicalShape j w (frame ε)
  let gap := fun z => physical z - total ε z
  have paid : JetBudget J nativeScale w.domain w.observations gap (‖terminalTensorStressRead (q:=q) j‖*price) :=
    terminalPhysicalShape_errorJets j w (frame ε) hist.valid.μ_pos hist.valid.openDomain hist.valid.observed
      price budget (fun z _ => terminalCarrierReader_comp_normalProjection w (frame ε) hist.valid.μ_pos z)
  have one : (1 : ℕ∞ω) ≤ J := by exact_mod_cast hJ
  have hgap : DifferentiableAt ℝ gap y :=
    ((paid.1.of_le one).contDiffAt (domain.mem_nhds (hist.valid.observed seen))).differentiableAt_one
  have physicalBound := projected_jet_dist_of_difference changeTarget physical (total ε) y hgap
    (price := ‖terminalTensorStressRead (q:=q) j‖*price)
    (by simpa only [nativeScale,pow_zero,one_mul,norm_iteratedFDeriv_zero] using paid.2.2 0 (Nat.zero_le _) y seen)
    (by simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_one] using paid.2.2 1 hJ y seen)
  calc
    _ ≤ dist (physicalShapeJetAt (changeTarget ∘ physical) y) (physicalShapeJetAt (changeTarget ∘ total ε) y) +
        dist (physicalShapeJetAt (changeTarget ∘ total ε) y) (physicalShapeJetAt (changeTarget ∘ raw) y) :=
      dist_triangle _ _ _
    _ ≤ ‖changeTarget‖*(‖terminalTensorStressRead (q:=q) j‖*price) + ‖changeTarget‖*δ :=
      add_le_add physicalBound modelBound
    _ = _ := (mul_add _ _ _).symm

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
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ price : ℝ,
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price ≤ δ →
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
  obtain ⟨r,hr,hreal⟩ := registered_projected_reference_uniform j w f rows base slots ord numbers input A params f₀ hf₀ t
    mark banks b e chart color target assign η smoothEta (atMark '' K) (hK.image_of_continuousOn hpos) domain hsub into hC cutoff δ hδ T
  refine ⟨l,seed,hmark,centers,c,U,ρ,δ,r,hρ,hδ,hr,hcov,?_⟩
  intro i
  obtain ⟨ho,hi,hscale,hconstant,hguard,huse⟩ := hnom i
  refine ⟨ho,hi,hscale,hconstant,hguard,?_⟩
  intro z hz hgap ε hε J Ω₀ Ω₁ initial history hist hJ price hresidual small y v σ hσ a ha
  have hy : y ∈ atMark '' K := ⟨(z:Z),z.property,rfl⟩
  have h := hreal y hy ε hε J Ω₀ Ω₁ initial history hist hJ price hresidual (observed z.property)
  have hphysical : dist (physicalShapeJetAt (actual ε) y) (physicalShapeJetAt anchor y) ≤ ρ/2 := h.trans (hprice price small)
  have hdist : dist (physicalShapeJetAt (actual ε) y) (nominal z,nominalJet z) ≤ ρ := by
    apply (dist_triangle _ (physicalShapeJetAt anchor y) _).trans
    exact (add_le_add hphysical hgap).trans_eq (add_halves ρ)
  change max (dist (actual ε y) (nominal z)) (dist (fderiv ℝ (actual ε) y) (nominalJet z)) ≤ ρ at hdist
  have h₁ : ‖actual ε y - nominal z‖ ≤ ρ := by simpa only [dist_eq_norm] using (max_le_iff.mp hdist).1
  have h₂ : ‖fderiv ℝ (actual ε) y - nominalJet z‖ ≤ ρ := by
    with_unfolding_all
      calc
        _ = dist (fderiv ℝ (actual ε) y) (nominalJet z) :=
          (@dist_eq_norm (Eu n →L[ℝ] S →L[ℝ] F) ContinuousLinearMap.toSeminormedAddCommGroup
            (fderiv ℝ (actual ε) y) (nominalJet z)).symm
        _ ≤ ρ := (max_le_iff.mp hdist).2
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
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ price : ℝ,
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price ≤ δ →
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
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ price : ℝ,
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price ≤ δ →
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
  obtain ⟨r,hr,hreal⟩ := registered_projected_reference_uniform j w f rows base slots ord numbers input A params f₀ hf₀ t
    mark banks b e chart color target assign η smoothEta (atMark '' K) (hK.image_of_continuousOn hpos) domain hsub into hC cutoff δ hδ T
  refine ⟨l,seed,hmark,centers,c,U,ρ,δ,r,hρ,hδ,hr,hcov,?_⟩
  intro i
  obtain ⟨ho,hi,hscale,hconstant,hguard,hsmooth,huse⟩ := hnom i
  refine ⟨ho,hi,hscale,hconstant,hguard,hsmooth,?_⟩
  intro z hz hgap ε hε J Ω₀ Ω₁ initial history hist hJ price hresidual small y v σ hσ a ha
  have hy : y ∈ atMark '' K := ⟨(z:Z),z.property,rfl⟩
  have h := hreal y hy ε hε J Ω₀ Ω₁ initial history hist hJ price hresidual (observed z.property)
  have hphysical : dist (physicalShapeJetAt (actual ε) y) (physicalShapeJetAt anchor y) ≤ ρ/2 := h.trans (hprice price small)
  have hdist : dist (physicalShapeJetAt (actual ε) y) (nominal z,nominalJet z) ≤ ρ := by
    apply (dist_triangle _ (physicalShapeJetAt anchor y) _).trans
    exact (add_le_add hphysical hgap).trans_eq (add_halves ρ)
  change max (dist (actual ε y) (nominal z)) (dist (fderiv ℝ (actual ε) y) (nominalJet z)) ≤ ρ at hdist
  have h₁ : ‖actual ε y - nominal z‖ ≤ ρ := by simpa only [dist_eq_norm] using (max_le_iff.mp hdist).1
  have h₂ : ‖fderiv ℝ (actual ε) y - nominalJet z‖ ≤ ρ := by
    with_unfolding_all
      calc
        _ = dist (fderiv ℝ (actual ε) y) (nominalJet z) :=
          (@dist_eq_norm (Eu n →L[ℝ] S →L[ℝ] F) ContinuousLinearMap.toSeminormedAddCommGroup
            (fderiv ℝ (actual ε) y) (nominalJet z)).symm
        _ ≤ ρ := (max_le_iff.mp hdist).2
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
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ price : ℝ,
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price ≤ δ →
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
        ShapeInputs J Ω₀ Ω₁ initial history (w u) (frame κ) → 1 ≤ J → ∀ price : ℝ,
        JetBudget J nativeScale (w u).domain (w u).observations (shapeResidual (w u) (frame κ)) price → price ≤ δ →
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
    obtain ⟨r,hr,hreal⟩ := registered_projected_reference_uniform j (w u) (f u) (rows u) recipe slots ord numbers input
      A params f₀ hf₀ t mark banks b e chart color target assign η smoothEta (atMark '' K)
      (hK.image_of_continuousOn hpos) domain hsub into hC cutoff δ hδ T
    refine ⟨r,hr,?_⟩
    intro i z hz κ hκ J Ω₀ Ω₁ initial history hist hJ price hresidual small y point
    have hy : y ∈ atMark '' K := ⟨(z:Z),z.property,rfl⟩
    have physical := hreal y hy κ hκ J Ω₀ Ω₁ initial history hist hJ price hresidual (observed z.property)
    have distJet : dist (physicalShapeJetAt (actual κ) y) (physicalShapeJetAt (anchor u) y) ≤ ρ :=
      (physical.trans (terminal price small)).trans (half_le_self hρ.le)
    change max (dist (actual κ y) (C (u,z))) (dist (fderiv ℝ (actual κ) y) (D (u,z))) ≤ ρ at distJet
    have hvalue : ‖actual κ y-C (u,z)‖ ≤ ρ := by simpa only [dist_eq_norm] using (max_le_iff.mp distJet).1
    have hjet : ‖fderiv ℝ (actual κ) y-D (u,z)‖ ≤ ρ := by
      with_unfolding_all
        calc
          _ = dist (fderiv ℝ (actual κ) y) (D (u,z)) :=
            (@dist_eq_norm (Eu n →L[ℝ] S →L[ℝ] F) ContinuousLinearMap.toSeminormedAddCommGroup
              (fderiv ℝ (actual κ) y) (D (u,z))).symm
          _ ≤ ρ := (max_le_iff.mp distJet).2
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
