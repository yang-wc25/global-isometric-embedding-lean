import CriticalEmbedding.SignedPencils.P04.SharedSignedNativeSampling
import CriticalEmbedding.SignedPencils.P04.RegisteredColumnJets

/-! # The signed source from the actual registered primitive columns

The zeroth operator is the full registered material operator, including
its ordinary and nonordinary columns. A fixed material basis and output
map reconstruct it from those same columns. The leading jet is assembled
from its stated column values. Its discrepancy from the complete material
derivative is paid by `registered_smooth_installed_sampling_from_columns`.
The raw election therefore does not require the leading jet to equal the
full derivative before its slow error has been estimated.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Set Filter Topology MeasureTheory Measure Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Endpoint CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Stress SignedPencilScratch
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.SignedPencils.P03
open scoped ContDiff Matrix.Norms.Elementwise

local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)

variable {n q m s v d p : ℕ} {S F Y Z Reg Lab Donor Copy : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q m s v d p
local notation "Columns" => Fin (Nat.choose (n+1) 2) → Eu q
local notation "ColumnJets" => Fin (Nat.choose (n+1) 2) → Eu n →L[ℝ] Eu q

/-- These are the original primitive columns at the recorded native
material point, with no change to the installed window or old frame. -/
def registeredDataColumns (A : Data) : Columns :=
  registeredMaterialColumn A.window A.old A.rows A.slots A.primal A.coefficients A.first A.point

/-- The actual full shape is reconstructed with the same basis and the
same output map used by the later column discrepancy estimate. -/
theorem registeredDataColumns_full (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (b : Basis (Fin n) ℝ (Eu n)) (T : Eu q →L[ℝ] F)
    (hb : A.primal = b) (hT : A.output = T) :
    A.full j = registeredColumnReconstruction b j T (registeredDataColumns A) := by
  have h := registeredReferenceShape_reconstruction j A.window A.old A.rows A.slots A.primal
    A.coefficients A.first A.point A.output
  change A.full j = registeredColumnReconstruction A.primal j A.output (registeredDataColumns A) at h
  simpa only [hb,hT] using h

/-- Finite assembly of the stated leading spatial columns. This linear
map is used only to prove regularity; no derivative identity is assumed. -/
private def registeredColumnJetAssembly : ColumnJets →L[ℝ] (Eu n →L[ℝ] Columns) :=
  (show ColumnJets →ₗ[ℝ] (Eu n →L[ℝ] Columns) from {
    toFun := ContinuousLinearMap.pi
    map_add' := by intro a b; ext x i; rfl
    map_smul' := by intro c a; ext x i; rfl }).toContinuousLinearMap

variable {E H M M₀ Slow I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M₀] [ChartedSpace (Eu n) M₀] [IsManifold 𝓘(ℝ,Eu n) ∞ M₀]
    [Fintype I] {N : ℕ}

local notation "Amb" => Eu N
local notation "Raw" => I → Eu 4 →L[ℝ] Amb

/-- Joint smoothness of the actual full operator and of the chosen
leading jet follows from the finite original column functions. It is
not an additional smoothness assumption on an arbitrary shape family. -/
theorem registered_columns_joint_shape_jet_smooth
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (b : Basis (Fin n) ℝ (Eu n)) (T : Eu q →L[ℝ] F)
    (data : Raw × Z → Data) (leading : Raw × Z → ColumnJets)
    (basis : ∀ z, (data z).primal = b) (output : ∀ z, (data z).output = T)
    (z : Raw × Z)
    (hcolumns : ∀ h, ContDiffAt ℝ ∞ (fun w => registeredDataColumns (data w) h) z)
    (hleading : ∀ h, ContDiffAt ℝ ∞ (fun w => leading w h) z) :
    ContDiffAt ℝ ∞ (fun w => (data w).full j) z ∧
      ContDiffAt ℝ ∞ (fun w => (registeredColumnReconstruction b j T).comp (ContinuousLinearMap.pi (leading w))) z := by
  let L := registeredColumnReconstruction b j T
  have hc : ContDiffAt ℝ ∞ (fun w => registeredDataColumns (data w)) z := contDiffAt_pi.mpr hcolumns
  have hl : ContDiffAt ℝ ∞ leading z := contDiffAt_pi.mpr hleading
  have hpi : ContDiffAt ℝ ∞ (fun w => ContinuousLinearMap.pi (leading w)) z :=
    (registeredColumnJetAssembly (n := n) (q := q)).contDiff.contDiffAt.comp z hl
  have hfull : (fun w => (data w).full j) = (fun w => L (registeredDataColumns (data w))) :=
    funext fun w => registeredDataColumns_full (data w) j b T (basis w) (output w)
  refine ⟨?_,contDiffAt_const.clm_comp hpi⟩
  rw [hfull]
  exact L.contDiff.contDiffAt.comp z hc

/-- Elect one original raw coefficient and the complete smooth signed
Haar source from the actual registered columns. Both signs, when included
in the marked compact set, use this single coefficient. The theorem
returns exactly the cover consumed by the installed column error theorem;
its leading derivative remains explicit throughout the election. -/
theorem elect_coordinated_registered_column_cover
    {ref : M → Amb} {foot : Slow → M} {rad cutoff : I → Slow → ℝ}
    {cols : I → Slow → Eu 4 →L[ℝ] Amb}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ σ : S, σ ≠ 0 → 0 < metric σ σ) (b : Basis (Fin n) ℝ (Eu n))
    (hdim : finrank ℝ S = finrank ℝ F + finrank ℝ (Eu n)) (T : Eu q →L[ℝ] F)
    (data : Raw × Z → Data) (leading : Raw × Z → ColumnJets)
    (basis : ∀ z, (data z).primal = b) (output : ∀ z, (data z).output = T)
    (K : Set Z) (hK : IsCompact K)
    (hs : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ∀ h,
      ContDiffAt ℝ ∞ (fun w => registeredDataColumns (data w) h) z ∧
        ContDiffAt ℝ ∞ (fun w => leading w h) z)
    (count : finrank ℝ Z < installedGroupCount n * 3916)
    {uDim : ℕ} (rawCoordinates : (Fin uDim → ℝ) ≃L[ℝ] Raw)
    (prior : Set (Fin uDim → ℝ)) (hprior : volume prior = 0) (ε : ℝ) (hε : 0 < ε)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,Eu n) ∞ (Eu n) (TangentSpace 𝓘(ℝ,Eu n) : M₀ → Type _))
    (base : Z → M₀) (hbase : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,Eu n) ∞ base)
    (μ : K → ∀ k, Measure (NativeMarkSource 96 k)) (haar : ∀ x k, (μ x k).IsAddHaarMeasure)
    (support : K → ∀ k, Set (NativeMarkSource 96 k)) (hsupport : ∀ x k, IsCompact (support x k)) :
    let C := fun z => (data z).full j
    let «D» := fun z => (registeredColumnReconstruction b j T).comp (ContinuousLinearMap.pi (leading z))
    ∀ center : ∀ x : K, CoordinatedReferenceCubicMarkRows (Y := Y) (IM := IM) n
      ref foot rad cutoff cols j C «D» x,
    ∀ (τ : ∀ z, (C z).ker) (sign : Z → ℝ),
    (∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContinuousAt (fun z => (τ z : S)) z) →
    (∀ x : K, ContinuousAt sign (x:Z) ∧ (τ (0,(x:Z)) : S) = ((center x).stress : S) ∧ sign x = (center x).sign) →
    ∃ raw ∈ Metric.ball (0 : Raw) ε, rawCoordinates.symm raw ∉ prior ∧
      SmoothNativeSignedSamplingCover j metric b K (fun x => C (raw,x)) (fun x => «D» (raw,x))
        (fun x => τ (raw,x)) sign μ support := by
  intro C «D» center τ sign ht hmark
  have smooth : ∀ x : K, ∀ᶠ z in 𝓝 (0,(x:Z)), ContDiffAt ℝ ∞ C z ∧ ContDiffAt ℝ ∞ «D» z := by
    intro x
    filter_upwards [hs x] with z hz
    exact registered_columns_joint_shape_jet_smooth j b T data leading basis output z
      (fun h => (hz h).1) (fun h => (hz h).2)
  exact elect_coordinated_smooth_signed_native_haar_cover j metric hm b hdim K hK C «D» center smooth
    τ sign ht hmark count rawCoordinates prior hprior ε hε g base hbase μ haar support hsupport

/-- Reconstruction changes the written operator, while the actual stress
remains the same element of the physical symmetric-tensor space. -/
def registeredDataStress (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (b : Basis (Fin n) ℝ (Eu n)) (T : Eu q →L[ℝ] F)
    (hb : A.primal = b) (hT : A.output = T) (τ : (A.full j).ker) :
    (registeredColumnReconstruction b j T (registeredDataColumns A)).ker :=
  ⟨(τ:S),by
    change registeredColumnReconstruction b j T (registeredDataColumns A) (τ:S) = 0
    rw [← registeredDataColumns_full A j b T hb hT]
    exact τ.property⟩

@[simp] theorem registeredDataStress_coe (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (b : Basis (Fin n) ℝ (Eu n)) (T : Eu q →L[ℝ] F)
    (hb : A.primal = b) (hT : A.output = T) (τ : (A.full j).ker) :
    (registeredDataStress A j b T hb hT τ : S) = (τ:S) := rfl

/-- Pass the elected physical cover to the exact column-reconstruction
form expected by the installation consumer. The proof transports the
existing cover through equal operators and equal physical stresses; it
does not select another raw coefficient, another cell or another source. -/
theorem SmoothNativeSignedSamplingCover.registeredDataColumns
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (b : Basis (Fin n) ℝ (Eu n)) (T : Eu q →L[ℝ] F) (K : Set Z)
    (data : Z → Data) (basis : ∀ z, (data z).primal = b) (output : ∀ z, (data z).output = T)
    («D» : Z → Eu n →L[ℝ] S →L[ℝ] F) (τ : ∀ z, ((data z).full j).ker) (sign : Z → ℝ)
    (μ : K → ∀ k, Measure (NativeMarkSource 96 k)) (support : K → ∀ k, Set (NativeMarkSource 96 k))
    (cover : SmoothNativeSignedSamplingCover j metric b K (fun z => (data z).full j) «D» τ sign μ support) :
    SmoothNativeSignedSamplingCover j metric b K
      (fun z => registeredColumnReconstruction b j T (registeredDataColumns (data z))) «D»
      (fun z => registeredDataStress (data z) j b T (basis z) (output z) (τ z)) sign μ support := by
  have transfer (C₀ C₁ : Z → S →L[ℝ] F) (same : C₀ = C₁)
      (τ₀ : ∀ z, (C₀ z).ker) (τ₁ : ∀ z, (C₁ z).ker)
      (stress : ∀ z, (τ₀ z:S) = (τ₁ z:S))
      (h : SmoothNativeSignedSamplingCover j metric b K C₀ «D» τ₀ sign μ support) :
      SmoothNativeSignedSamplingCover j metric b K C₁ «D» τ₁ sign μ support := by
    subst C₁
    have eqstress : τ₀ = τ₁ := funext fun z => Subtype.ext (stress z)
    subst τ₁
    exact h
  exact transfer _ _ (funext fun z => registeredDataColumns_full (data z) j b T (basis z) (output z))
    τ _ (fun _ => rfl) cover

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registeredDataColumns_full
#print axioms CriticalEmbedding.SignedPencils.P04.registered_columns_joint_shape_jet_smooth
#print axioms CriticalEmbedding.SignedPencils.P04.elect_coordinated_registered_column_cover
#print axioms CriticalEmbedding.SignedPencils.P04.SmoothNativeSignedSamplingCover.registeredDataColumns
