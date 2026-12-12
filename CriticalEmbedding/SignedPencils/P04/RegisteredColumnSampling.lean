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

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

private local instance columnJetEuMapNorm {n q : ℕ} : NormedAddCommGroup (Eu n →L[ℝ] Eu q) := inferInstance
private local instance columnJetEuMapSpace {n q : ℕ} : NormedSpace ℝ (Eu n →L[ℝ] Eu q) := inferInstance
private local instance columnJetHeldShapeNorm {n q : ℕ} : NormedAddCommGroup (HeldShapeTensor n q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance columnJetHeldShapeSpace {n q : ℕ} : NormedSpace ℝ (HeldShapeTensor n q) := inferInstance
private local instance columnJetStressMapNorm {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (S →L[ℝ] Eu q) := inferInstance
private local instance columnJetStressMapSpace {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedSpace ℝ (S →L[ℝ] Eu q) := inferInstance
private local instance columnJetReadOpNorm {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (HeldShapeTensor n q →L[ℝ] S →L[ℝ] Eu q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance columnJetChangeNorm {q : ℕ} {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedAddCommGroup ((A →L[ℝ] Eu q) →L[ℝ] A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance columnJetDerivativeNorm {n : ℕ} {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedAddCommGroup (Eu n →L[ℝ] A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance columnJetDerivativeSpace {n : ℕ} {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedSpace ℝ (Eu n →L[ℝ] A →L[ℝ] B) := inferInstance
private local instance columnReconstructionNorm {k q : ℕ} {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedAddCommGroup ((Fin k → Eu q) →L[ℝ] A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup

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

private theorem samplingReconstruction_single (b : Basis (Fin n) ℝ (Eu n))
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (T : Eu q →L[ℝ] F)
    (p : Fin ((n+1).choose 2) → Eu q) (i : Fin ((n+1).choose 2)) :
    registeredColumnReconstruction b j T p ((registeredStressCoordinates b j).symm (Pi.single i 1)) = T (p i) := by
  simp only [registeredColumnReconstruction,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]
  change (∑ h, registeredStressCoordinates b j ((registeredStressCoordinates b j).symm (Pi.single i 1)) h • T (p h)) = _
  rw [LinearEquiv.apply_symm_apply]
  simp [Pi.single_apply]

/-- Read a full leading jet on the primitive stresses of the same basis. -/
def registeredJetPrimitiveColumns (b : Basis (Fin n) ℝ (Eu n)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (jet : Eu n →L[ℝ] S →L[ℝ] Eu q) : Fin (Nat.choose (n+1) 2) → Eu n →L[ℝ] Eu q :=
  fun h => jet.flip ((registeredStressCoordinates b j).symm (Pi.single h 1))

/-- The named packet has identity output. Its leading jet is reproduced
exactly by the same reconstruction used for the installation estimate. -/
theorem registeredJetPrimitiveColumns_reconstruction
    (b : Basis (Fin n) ℝ (Eu n)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (jet : Eu n →L[ℝ] S →L[ℝ] Eu q) :
    (registeredColumnReconstruction b j (ContinuousLinearMap.id ℝ (Eu q))).comp
      (ContinuousLinearMap.pi (registeredJetPrimitiveColumns b j jet)) = jet := by
  let src := registeredStressCoordinates b j
  apply ContinuousLinearMap.ext
  intro v
  let cols := (ContinuousLinearMap.pi (registeredJetPrimitiveColumns b j jet)) v
  let R := registeredColumnReconstruction b j (ContinuousLinearMap.id ℝ (Eu q)) cols
  have single (h : Fin (Nat.choose (n+1) 2)) :
      R (src.symm (Pi.single h 1)) = jet v (src.symm (Pi.single h 1)) :=
    samplingReconstruction_single b j (ContinuousLinearMap.id ℝ (Eu q)) cols h
  apply ContinuousLinearMap.ext
  intro σ
  obtain ⟨t,rfl⟩ := src.symm.surjective σ
  have expand : (∑ i, t i • Pi.single i (1 : ℝ)) = t := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  change R (src.symm t) = jet v (src.symm t)
  rw [← expand]
  simp only [_root_.map_sum,map_smul,single]

/-- Shared column tolerance, also valid for the zero reconstruction map. -/
theorem registered_column_half_tolerance (L ρ : ℝ) (hL : 0 ≤ L) (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ L * η ≤ ρ / 2 := by
  have hp : 0 < L + 1 := by positivity
  have hη := div_pos (half_pos hρ) hp
  refine ⟨_,hη,?_⟩
  calc
    _ ≤ (L + 1) * ((ρ / 2) / (L + 1)) := mul_le_mul_of_nonneg_right (by linarith) hη.le
    _ = ρ / 2 := mul_div_cancel₀ _ hp.ne'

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
    (chartMarks : MapsTo (w.point ∘ atMark) K e.target) (observed : MapsTo atMark K w.observations)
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
      ∀ z ∈ U i, ∀ «D» : Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q,
      (∀ h, HasFDerivAt (fun y => columns y h) («D» h) (atMark z)) →
      (∀ h, ‖columns (atMark z) h - a z h‖ ≤ ηcol) →
      (∀ h, ‖«D» h - A₁ z h‖ ≤ ηcol) →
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
  obtain ⟨l,seed,hseed,centers,c,U,ρ,δ,r,hρ,hδ,hr,hcov,huse⟩ :=
    registered_native_installed_sampling_of_reference_error j metric w f rows base slots ord numbers input A params f₀
      hf₀ t mark banks b e chart color target assign η smoothEta K hK atMark hpos chartMarks observed
      T μ support nominal nominalJet τ sign cover
  obtain ⟨ηcol,hη,hpay⟩ := registered_column_half_tolerance ‖L₀‖ ρ (norm_nonneg L₀) hρ
  refine ⟨l,seed,hseed,centers,c,U,ρ,δ,r,ηcol,hρ,hδ,hr,hη,hcov,?_⟩
  intro i
  obtain ⟨ho,hi,hscale,hconstant,hguard,useCell⟩ := huse i
  refine ⟨ho,hi,hscale,hconstant,hguard,?_⟩
  intro z hz «D» diff values derivatives
  apply useCell z hz
  exact (registeredReferenceShape_column_jet_error j w f rows slots b P first (atMark z) T «D» diff
    (a z) (A₁ z) ηcol hη.le values derivatives).trans hpay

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
    (chartMarks : MapsTo (w.point ∘ atMark) K e.target) (observed : MapsTo atMark K w.observations)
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
      (c i).smoothOnGuard ∧ ∀ z ∈ U i, ∀ «D» : Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q,
      (∀ h, HasFDerivAt (fun y => columns y h) («D» h) (atMark z)) →
      (∀ h, ‖columns (atMark z) h - a z h‖ ≤ ηcol) →
      (∀ h, ‖«D» h - A₁ z h‖ ≤ ηcol) →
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
  obtain ⟨l,seed,hseed,centers,c,U,ρ,δ,r,hρ,hδ,hr,hcov,huse⟩ :=
    registered_smooth_native_installed_sampling_of_reference_error j metric w f rows base slots ord numbers input A params f₀
      hf₀ t mark banks b e chart color target assign η smoothEta K hK atMark hpos chartMarks observed
      T μ support nominal nominalJet τ sign cover
  obtain ⟨ηcol,hη,hpay⟩ := registered_column_half_tolerance ‖L₀‖ ρ (norm_nonneg L₀) hρ
  refine ⟨l,seed,hseed,centers,c,U,ρ,δ,r,ηcol,hρ,hδ,hr,hη,hcov,?_⟩
  intro i
  obtain ⟨ho,hi,hscale,hconstant,hguard,hsmooth,useCell⟩ := huse i
  refine ⟨ho,hi,hscale,hconstant,hguard,hsmooth,?_⟩
  intro z hz «D» diff values derivatives
  apply useCell z hz
  exact (registeredReferenceShape_column_jet_error j w f rows slots b P first (atMark z) T «D» diff
    (a z) (A₁ z) ηcol hη.le values derivatives).trans hpay

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_installed_sampling_from_columns

#print axioms CriticalEmbedding.SignedPencils.P04.registered_smooth_installed_sampling_from_columns
#print axioms CriticalEmbedding.SignedPencils.P04.registered_column_half_tolerance
#print axioms CriticalEmbedding.SignedPencils.P04.registeredJetPrimitiveColumns_reconstruction
