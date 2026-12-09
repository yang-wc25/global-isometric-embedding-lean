import CriticalEmbedding.SignedPencils.P04.RegisteredColumnJets
import CriticalEmbedding.SignedPencils.P04.RegisteredNativeJetWindow

/-! # The native Haar window from the complete material column discrepancies

The positive measuring coupling and actual terminal residual use one
part of the elected radius. The other part is paid by the largest
value and derivative discrepancy of the registered primitive columns,
including the old gains and every physical packet projection.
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

private theorem registered_column_jet_bounds {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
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
    (T : Eu q →L[ℝ] F) (ρ : ℝ) (hρ : 0 < ρ) :
    let G := affineGlobalField A f₀ (params t)
    let baseline := fundedBaselineFields ord numbers input G mark banks
    let layout := fullPositionMeasuringLayout mark.name color target assign
    let frame := fun ε => frameFromOrdinaryRecipe f rows (namedCoupledOrdinaryRecipe base slots layout η baseline ε) e
    let P := fullRegisteredChartSample ord numbers input G b e.symm
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let columns := registeredMaterialColumn w f rows slots b P first
    let L₀ := registeredColumnReconstruction b j T
    let actual := fun ε y => T.comp (terminalPhysicalShape j w (frame ε) y)
    ∀ (a : Z → Fin ((n+1).choose 2) → Eu q) (A₁ : Z → Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q),
    let nominal := fun z => L₀ (a z)
    let nominalJet := fun z => L₀.comp (ContinuousLinearMap.pi (A₁ z))
    ∃ δ r ηcol : ℝ, 0 < δ ∧ 0 < r ∧ 0 < ηcol ∧
      ∀ z : K, ∀ D : Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q,
      (∀ h, HasFDerivAt (fun y => columns y h) (D h) (atMark z)) →
      (∀ h, ‖columns (atMark z) h - a z h‖ ≤ ηcol) →
      (∀ h, ‖D h - A₁ z h‖ ≤ ηcol) →
      ∀ ε : ℝ, |ε| ≤ r → ∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ price : ℝ,
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price ≤ δ →
      let y := atMark z
      ‖actual ε y - nominal z‖ ≤ ρ ∧ ‖fderiv ℝ (actual ε) y - nominalJet z‖ ≤ ρ := by
  intro G baseline layout frame P first columns L₀ actual a A₁ nominal nominalJet
  let targetNorm := ‖terminalTargetChange (S:=S) T‖
  let readNorm := ‖terminalTensorStressRead (q:=q) j‖
  let denominator := (targetNorm+1)*(readNorm+1)
  have ht : 0 ≤ targetNorm := norm_nonneg _
  have hb : 0 ≤ readNorm := norm_nonneg _
  have hden : 0 < denominator := mul_pos (add_pos_of_nonneg_of_pos ht zero_lt_one) (add_pos_of_nonneg_of_pos hb zero_lt_one)
  let δ := (ρ/2)/denominator
  have hδ : 0 < δ := div_pos (half_pos hρ) hden
  have hprice (price : ℝ) (small : price ≤ δ) : targetNorm*(readNorm*price+δ) ≤ ρ/2 := by
    calc
      _ ≤ targetNorm*((readNorm+1)*δ) :=
        mul_le_mul_of_nonneg_left (by rw [add_mul,one_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_left small hb) _) ht
      _ ≤ (targetNorm+1)*((readNorm+1)*δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hδ.le)
      _ = ρ/2 := by rw [← mul_assoc]; change denominator*((ρ/2)/denominator) = ρ/2; field_simp [hden.ne']
  have hsub : atMark '' K ⊆ w.domain := image_subset_iff.mpr within
  obtain ⟨r,hr,hreal⟩ := registeredOrdinaryModel_uniform j w f rows base slots ord numbers input A params f₀ hf₀ t
    mark banks b e chart color target assign η smoothEta (atMark '' K) (hK.image_of_continuousOn hpos)
    domain hsub into hC cutoff δ hδ
  let ηcol := (ρ/2)/(‖L₀‖+1)
  have hd : 0 < ‖L₀‖+1 := by positivity
  have hη : 0 < ηcol := div_pos (half_pos hρ) hd
  have hpay : ‖L₀‖*ηcol ≤ ρ/2 := by
    have less : ‖L₀‖*ηcol ≤ (‖L₀‖+1)*ηcol := mul_le_mul_of_nonneg_right (by linarith) hη.le
    apply less.trans_eq
    dsimp only [ηcol]
    field_simp [hd.ne']
  refine ⟨δ,r,ηcol,hδ,hr,hη,?_⟩
  intro z D diff values derivatives ε hε J Ω₀ Ω₁ initial history hist hJ price hresidual small y
  let reference := registeredReferenceShape j w f rows slots b P first
  let anchor := fun x => T.comp (reference x)
  have hgap : dist (physicalShapeJetAt anchor y) (nominal z,nominalJet z) ≤ ρ/2 :=
    (registeredReferenceShape_column_jet_error j w f rows slots b P first y T D diff
      (a z) (A₁ z) ηcol hη.le values derivatives).trans hpay
  have hreference : DifferentiableAt ℝ reference y := by
    simpa only [reference, ContinuousLinearMap.id_comp] using
      (registeredReferenceShape_hasFDerivAt_columns j w f rows slots b P first y
        (ContinuousLinearMap.id ℝ (Eu q)) D diff).differentiableAt
  have hy : y ∈ atMark '' K := ⟨(z:Z),z.property,rfl⟩
  have coupling := (hreal y hy).2 ε hε
  have physical := (terminalPhysicalShape_reference_jet_of_model j w (frame ε) hist hJ
    hresidual reference y (observed z.property) hreference ⟨coupling.1,coupling.2.1⟩ T).2.2
  have hphysical : dist (physicalShapeJetAt (actual ε) y) (physicalShapeJetAt anchor y) ≤ ρ/2 :=
    physical.trans (hprice price small)
  have hdist : dist (physicalShapeJetAt (actual ε) y) (nominal z,nominalJet z) ≤ ρ :=
    (dist_triangle _ (physicalShapeJetAt anchor y) _).trans ((add_le_add hphysical hgap).trans_eq (add_halves ρ))
  change max (dist (actual ε y) (nominal z)) (dist (fderiv ℝ (actual ε) y) (nominalJet z)) ≤ ρ at hdist
  constructor
  · simpa only [dist_eq_norm] using (max_le_iff.mp hdist).1
  · with_unfolding_all
      calc
        _ = dist (fderiv ℝ (actual ε) y) (nominalJet z) :=
          (@dist_eq_norm (Eu n →L[ℝ] S →L[ℝ] F) ContinuousLinearMap.toSeminormedAddCommGroup
            (fderiv ℝ (actual ε) y) (nominalJet z)).symm
        _ ≤ ρ := (max_le_iff.mp hdist).2

/-- The finite source, its signed stress floor, the Gaussian correction
and its original Haar law remain those elected at the same material
mark. A single positive column price applies throughout the cover. -/
theorem registered_installed_sampling_from_columns {pos : 0<n}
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
    let P := fullRegisteredChartSample ord numbers input G b e.symm
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let columns := registeredMaterialColumn w f rows slots b P first
    let L₀ := registeredColumnReconstruction b j T
    let actual := fun ε y => T.comp (terminalPhysicalShape j w (frame ε) y)
    ∀ (a : Z → Fin ((n+1).choose 2) → Eu q) (A₁ : Z → Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q),
    let nominal := fun z => L₀ (a z)
    let nominalJet := fun z => L₀.comp (ContinuousLinearMap.pi (A₁ z))
    ∀ (τ : ∀ z, (nominal z).ker) (sign : Z → ℝ),
    NativeSignedSamplingCover j metric b K nominal nominalJet τ sign μ support →
    ∃ l : K → StrongDual ℝ Cov, ∃ seed : ∀ x : K, NativeCubicCenter 96 j metric b (nominal x) (nominalJet x)
      (l x).ker (l x).ker (Fin 96),
    (∀ x : K, (seed x).stress = τ x ∧ (seed x).sign = sign x) ∧
    ∃ centers : Finset K, ∃ c : (i : centers) → NativeMarkedCell 96 Z (l i.val).ker (Eu n) S F (Fin n),
    ∃ U : centers → Set K, ∃ ρ δ r ηcol : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < r ∧ 0 < ηcol ∧ (∀ z : K, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
      ∀ z ∈ U i, ∀ D : Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q,
      (∀ h, HasFDerivAt (fun y => columns y h) (D h) (atMark z)) →
      (∀ h, ‖columns (atMark z) h - a z h‖ ≤ ηcol) →
      (∀ h, ‖D h - A₁ z h‖ ≤ ηcol) →
      ∀ ε : ℝ, |ε| ≤ r → ∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ price : ℝ,
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price ≤ δ →
      let y := atMark z
      let v := ((z:Z),(actual ε y,fderiv ℝ (actual ε) y))
      ∀ σ : (actual ε y).ker, ‖(σ:S)-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sign z| ≤ ρ →
        (c i).works j metric b (seed i.val) (μ i.val (c i).d) (support i.val (c i).d) v ∧
          ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ u ∈ support i.val (c i).d,
            ρ < (c i).sampledStress j (seed i.val).chart v (σ:S) a scale u := by
  intro G baseline layout frame P first columns L₀ actual a A₁ nominal nominalJet τ sign cover
  obtain ⟨l,seed,hseed,centers,c,U,ρ,hρ,hcov,huse⟩ := cover
  obtain ⟨δ,r,ηcol,hδ,hr,hη,bounds⟩ := registered_column_jet_bounds j w f rows base slots ord numbers input
    A params f₀ hf₀ t mark banks b e chart color target assign η smoothEta K hK atMark hpos domain within
    observed into hC cutoff T ρ hρ a A₁
  refine ⟨l,seed,hseed,centers,c,U,ρ,δ,r,ηcol,hρ,hδ,hr,hη,hcov,?_⟩
  intro i
  obtain ⟨ho,hi,hscale,hconstant,hguard,useCell⟩ := huse i
  refine ⟨ho,hi,hscale,hconstant,hguard,?_⟩
  intro z hz D diff values derivatives ε hε J Ω₀ Ω₁ initial history hist hJ price hresidual small y v σ hσ a' ha
  obtain ⟨hvalue,hjet⟩ := bounds z D diff values derivatives ε hε J Ω₀ Ω₁ initial history hist hJ price hresidual small
  exact useCell z hz (z:Z) (by simpa only [dist_self] using hρ.le)
    (actual ε y) hvalue (fderiv ℝ (actual ε) y) hjet (σ:S) hσ a' ha

/-- The column discrepancies pay the same original jet price. The
selected physical sampling cell retains the smoothness that was proved
at the joint spectrum construction, without another family selection. -/
theorem registered_smooth_installed_sampling_from_columns {pos : 0<n}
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
    let P := fullRegisteredChartSample ord numbers input G b e.symm
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let columns := registeredMaterialColumn w f rows slots b P first
    let L₀ := registeredColumnReconstruction b j T
    let actual := fun ε y => T.comp (terminalPhysicalShape j w (frame ε) y)
    ∀ (a : Z → Fin ((n+1).choose 2) → Eu q) (A₁ : Z → Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q),
    let nominal := fun z => L₀ (a z)
    let nominalJet := fun z => L₀.comp (ContinuousLinearMap.pi (A₁ z))
    ∀ (τ : ∀ z, (nominal z).ker) (sign : Z → ℝ),
    SmoothNativeSignedSamplingCover j metric b K nominal nominalJet τ sign μ support →
    ∃ l : K → StrongDual ℝ Cov, ∃ seed : ∀ x : K, NativeCubicCenter 96 j metric b (nominal x) (nominalJet x)
      (l x).ker (l x).ker (Fin 96),
    (∀ x : K, (seed x).stress = τ x ∧ (seed x).sign = sign x) ∧
    ∃ centers : Finset K, ∃ c : (i : centers) → NativeMarkedCell 96 Z (l i.val).ker (Eu n) S F (Fin n),
    ∃ U : centers → Set K, ∃ ρ δ r ηcol : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 < r ∧ 0 < ηcol ∧ (∀ z : K, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
      (c i).smoothOnGuard ∧ ∀ z ∈ U i, ∀ D : Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q,
      (∀ h, HasFDerivAt (fun y => columns y h) (D h) (atMark z)) →
      (∀ h, ‖columns (atMark z) h - a z h‖ ≤ ηcol) →
      (∀ h, ‖D h - A₁ z h‖ ≤ ηcol) →
      ∀ ε : ℝ, |ε| ≤ r → ∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
      ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1 ≤ J → ∀ price : ℝ,
      JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price ≤ δ →
      let y := atMark z
      let v := ((z:Z),(actual ε y,fderiv ℝ (actual ε) y))
      ∀ σ : (actual ε y).ker, ‖(σ:S)-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sign z| ≤ ρ →
        (c i).works j metric b (seed i.val) (μ i.val (c i).d) (support i.val (c i).d) v ∧
          ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ u ∈ support i.val (c i).d,
            ρ < (c i).sampledStress j (seed i.val).chart v (σ:S) a scale u := by
  intro G baseline layout frame P first columns L₀ actual a A₁ nominal nominalJet τ sign cover
  obtain ⟨l,seed,hseed,centers,c,U,ρ,hρ,hcov,huse⟩ := cover
  obtain ⟨δ,r,ηcol,hδ,hr,hη,bounds⟩ := registered_column_jet_bounds j w f rows base slots ord numbers input
    A params f₀ hf₀ t mark banks b e chart color target assign η smoothEta K hK atMark hpos domain within
    observed into hC cutoff T ρ hρ a A₁
  refine ⟨l,seed,hseed,centers,c,U,ρ,δ,r,ηcol,hρ,hδ,hr,hη,hcov,?_⟩
  intro i
  obtain ⟨ho,hi,hscale,hconstant,hguard,hsmooth,useCell⟩ := huse i
  refine ⟨ho,hi,hscale,hconstant,hguard,hsmooth,?_⟩
  intro z hz D diff values derivatives ε hε J Ω₀ Ω₁ initial history hist hJ price hresidual small y v σ hσ a' ha
  obtain ⟨hvalue,hjet⟩ := bounds z D diff values derivatives ε hε J Ω₀ Ω₁ initial history hist hJ price hresidual small
  exact useCell z hz (z:Z) (by simpa only [dist_self] using hρ.le)
    (actual ε y) hvalue (fderiv ℝ (actual ε) y) hjet (σ:S) hσ a' ha

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_installed_sampling_from_columns

#print axioms CriticalEmbedding.SignedPencils.P04.registered_smooth_installed_sampling_from_columns
