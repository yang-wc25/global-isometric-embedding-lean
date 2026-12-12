import CriticalEmbedding.Coefficients.NativeCubicFrameCover
import CriticalEmbedding.SignedPencils.P03.SignedSheetCoordinates
import CriticalEmbedding.SignedPencils.P03.FourPointFiberRecovery
import CriticalEmbedding.SignedPencils.P03.AnalyticCubicFailureCharts
import CriticalEmbedding.SignedPencils.P03.NestedDefiniteFrames
import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes

/-! Independent checks of the signed family and signature window against the original direction ranks. -/
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false


/-! # Ranks of the original forms in a moving four-direction chart

The tangent chart reindexes both arguments of a bilinear form. The
unsheared frame reindexes the held stress. Together they identify each
actual moving form and every one- or two-direction kernel with the
corresponding original object on the material cotangent fiber. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Set Function Module Filter MeasureTheory GlobalEmbedding.Paper
open scoped Classical ContDiff Topology MeasureTheory
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Equatorial CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch

section Congruence

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

private local instance chartFormGroup {T : Type*} [AddCommGroup T] [Module ℝ T]
    (U : Submodule ℝ (LinearMap.BilinForm ℝ T)) : AddCommGroup U := Module.addCommMonoidToAddCommGroup ℝ

/-- Reindexing both arguments leaves the actual rank unchanged. -/
theorem real_bilinear_rank_reindex (e : X ≃ₗ[ℝ] Y)
    (B : LinearMap.BilinForm ℝ X) (C : LinearMap.BilinForm ℝ Y)
    (same : ∀ u v,B u v=C (e u) (e v)) : finrank ℝ B.range=finrank ℝ C.range := by
  let b := Module.finBasis ℝ X
  have mat : LinearMap.BilinForm.toMatrix b B=LinearMap.BilinForm.toMatrix (b.map e) C := by
    ext i j
    simpa only [LinearMap.BilinForm.toMatrix_apply, Module.Basis.map_apply] using same (b i) (b j)
  rw [← NativeStress.coframe_bilinear_rank b B,← NativeStress.coframe_bilinear_rank (b.map e) C,mat]

private theorem subspace_rank_transport {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (e : V ≃ₗ[ℝ] W)
    (P : Submodule ℝ V) (Q : Submodule ℝ W) (land : ∀ v∈P,e v∈Q) : finrank ℝ P≤finrank ℝ Q := by
  let f : P →ₗ[ℝ] Q := (e.toLinearMap.comp P.subtype).codRestrict Q (fun v => land v.val v.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro p q h
  have hv := congrArg Subtype.val h
  exact Subtype.ext (e.injective hv)

/-- Only the supplied directions vanish in the target. Every second
argument is accounted for because the tangent chart is onto. -/
theorem single_direction_transport (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (Z : Submodule ℝ (LinearMap.BilinForm ℝ Y)) (e : X ≃ₗ[ℝ] Y) (t : W ≃ₗ[ℝ] Z)
    (same : ∀ (Q : W) u v,Q.val u v=(t Q).val (e u) (e v)) (u : X) :
    finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ (HeldPencil.directions Z {e u}).ker := by
  apply subspace_rank_transport t
  intro Q h
  apply (HeldPencil.mem_directions_ker Z {e u} (t Q)).mpr
  intro y hy v
  obtain rfl : y=e u := hy
  obtain ⟨v,rfl⟩ := e.surjective v
  have hz : Q.val u=0 := h
  exact (same Q u v).symm.trans (DFunLike.congr_fun hz v)

/-- The two independent readings are taken on the very same held
form on both sides. -/
theorem double_direction_transport (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (Z : Submodule ℝ (LinearMap.BilinForm ℝ Y)) (e : X ≃ₗ[ℝ] Y) (t : W ≃ₗ[ℝ] Z)
    (same : ∀ (Q : W) u v,Q.val u v=(t Q).val (e u) (e v)) (u v : X) :
    finrank ℝ (doubleStressKernel W u v)≤finrank ℝ (HeldPencil.directions Z (range ![e u,e v])).ker := by
  apply subspace_rank_transport t
  intro Q h
  apply (HeldPencil.mem_directions_ker Z (range ![e u,e v]) (t Q)).mpr
  rintro _ ⟨j,rfl⟩ y
  obtain ⟨x,rfl⟩ := e.surjective y
  have zero : (Q.val u,Q.val v)=(0,0) := h
  have hz₁ := congrArg Prod.fst zero
  have hz₂ := congrArg Prod.snd zero
  fin_cases j
  · exact (same Q u x).symm.trans (DFunLike.congr_fun hz₁ x)
  · exact (same Q v x).symm.trans (DFunLike.congr_fun hz₂ x)

/-- The complex matrices of the actual moving forms in a specified real
coframe. Complex coefficients multiply the real generators freely. -/
def cubicComplexForms {n : ℕ} (B : Basis (Fin n) ℝ X) (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) :
    Submodule ℂ (MaterialDirection.Ambient n) :=
  Submodule.span ℂ (range fun Q : W => (LinearMap.BilinForm.toMatrix B Q.val).map Complex.ofReal)

/-- The complex span of the forms of the actual compression kernel. -/
def cubicComplexResidual {n : ℕ} {T : Type*} [AddCommGroup T] [Module ℝ T]
    (B : Basis (Fin n) ℝ X) (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C₀ : W →ₗ[ℝ] T) :
    Submodule ℂ (MaterialDirection.Ambient n) :=
  Submodule.span ℂ (range fun Q : C₀.ker =>
    (LinearMap.BilinForm.toMatrix B (kernelForm W C₀ Q)).map Complex.ofReal)

theorem cubicComplexResidual_le {n : ℕ} {T : Type*} [AddCommGroup T] [Module ℝ T]
    (B : Basis (Fin n) ℝ X) (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C₀ : W →ₗ[ℝ] T) :
    cubicComplexResidual B W C₀ ≤ cubicComplexForms B W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨Q,rfl⟩
  exact Submodule.subset_span ⟨Q.val,rfl⟩

private theorem cubicComplexForms_reindex {n : ℕ} (B : Basis (Fin n) ℝ Y)
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (Z : Submodule ℝ (LinearMap.BilinForm ℝ Y))
    (e : X ≃ₗ[ℝ] Y) (t : W ≃ₗ[ℝ] Z)
    (same : ∀ (Q : W) u v,Q.val u v=(t Q).val (e u) (e v)) :
    cubicComplexForms (B.map e.symm) W = cubicComplexForms B Z := by
  have mat (Q : W) : LinearMap.BilinForm.toMatrix (B.map e.symm) Q.val =
      LinearMap.BilinForm.toMatrix B (t Q).val := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Module.Basis.map_apply]
    simpa only [e.apply_symm_apply] using same Q (e.symm (B i)) (e.symm (B j))
  unfold cubicComplexForms
  apply congrArg (Submodule.span ℂ)
  apply Set.Subset.antisymm
  · rintro _ ⟨Q,rfl⟩
    exact ⟨t Q,congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A.map Complex.ofReal) (mat Q).symm⟩
  · rintro _ ⟨Q,rfl⟩
    obtain ⟨w,rfl⟩ := t.surjective Q
    exact ⟨w,congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A.map Complex.ofReal) (mat w)⟩

private theorem onto_of_direction_dimensions (T : X →ₗ[ℝ] Y) {n : ℕ}
    (domain : finrank ℝ X = n + (n-1)) (target : finrank ℝ Y = n-1)
    (small : finrank ℝ T.ker ≤ n) : Surjective T := by
  have rank := T.finrank_range_add_finrank_ker
  have upper : finrank ℝ T.range ≤ finrank ℝ Y := T.range.finrank_le
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))

end Congruence

/-- The inherited square-root charge fits the direction test once the
dimension passes a single absolute integer. -/
theorem four_point_direction_fees {n : ℕ} (tail : 1000000000≤n) :
    96*4+n<(n-1-96*96)+97*n/100 ∧ 96*4+13603*(Nat.sqrt n+1)<n-1-96*96 := by
  have hs : 30000≤Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have linear : 30000*Nat.sqrt n≤n := by
    apply (Nat.mul_le_mul_right (Nat.sqrt n) hs).trans
    simpa only [pow_two] using Nat.le_sqrt'.mp (le_refl (Nat.sqrt n))
  omega

open Bundle Manifold Matrix CriticalEmbedding.Phase1 GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))

local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)

local notation "Forms" basis:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basis) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "CotAt" s:arg => (TangentSpace IM (Prod.fst (Prod.fst (μ (Prod.fst s)))) →L[ℝ] ℝ)
local notation "Original" s:arg => originalHeldForms (I := IM) (Prod.fst (Prod.fst (μ (Prod.fst s))))
  (nativeOriginalHeldOperator (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε (Kmark s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "Charge" => (13603*(Nat.sqrt n+1))

/-- The material tangent chart acts by precomposition on the actual
covectors; it also takes every covector on the original fiber back to
a unique model covector. -/
def MaterialKernelPatch.cotangentReindex (s : Point P) (hx : s.1∈P.support) : Cov ≃ₗ[ℝ] CotAt s :=
  let e := (chart_tangent_equiv (P.material_source s.1 hx)).choose
  { toFun := fun u => u.comp e.toContinuousLinearMap
    invFun := fun u => u.comp e.symm.toContinuousLinearMap
    left_inv := fun u => ContinuousLinearMap.ext fun v => congrArg u (e.apply_symm_apply v)
    right_inv := fun u => ContinuousLinearMap.ext fun v => congrArg u (e.symm_apply_apply v)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The moving held form and the physical held form come from the same
original stress. Neither raw rotations nor direction arguments are
changed by this identification. -/
def MaterialKernelPatch.toOriginalForm (s : Point P) (hx : s.1∈P.support) :
    Forms b P s ≃ₗ[ℝ] Original s :=
  ((P.formEquiv b s hx).symm.trans (P.heldCoord s.1 hx)).trans (originalHeldFormsEquiv (I := IM) (Kmark s).1
    (nativeOriginalHeldOperator (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε (Kmark s)))

private theorem readThroughEquiv {A B V : Type*} (e : A ≃ B) (read : B → V) (x : B) :
    read x = read (e (e.symm x)) :=
  congrArg read (e.apply_symm_apply x).symm

set_option maxHeartbeats 500000 in
theorem MaterialKernelPatch.toOriginalForm_apply (s : Point P) (hx : s.1∈P.support)
    (Q : Forms b P s) (u v : Cov) : Q.val u v=(P.toOriginalForm b s hx Q).val
      (P.cotangentReindex s hx u) (P.cotangentReindex s hx v) := by
  let e := (P.formEquiv b s hx).toEquiv
  exact (readThroughEquiv e (fun F => F.val u v) Q).trans
    (P.materialForm_original b s hx (e.symm Q) u v)

/-- The full measured compression is onto at every raw-source point.
Its actual kernel is the mapped image of the center-kernel graph, so
it has dimension at most n. The ambient domain and the target normal
fiber supply the opposite bound by rank-nullity. -/
theorem MaterialKernelPatch.compression_onto_on_rawSource
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource) :
    Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)) := by
  let p := (materialRawDecode (n := n) q,s.1)
  have hp : p ∈ P.source := hq
  let hs := P.within_support p hp
  let F := MC radius B p.1 (Kmark s)
  let graph := supportedKernelParametrization (P.compression P.center) P.center_onto (P.compression p)
  obtain ⟨_,domain,_,centerKer,_,_⟩ := P.cubic_dimensions b g geom s hs (imm _)
  have hdom : finrank ℝ (Pressed ord (μ s.1)) = n+(n-1) :=
    (P.heldCoord p.2 hs).symm.finrank_eq.trans domain
  have htar : finrank ℝ (Nrm (μ s.1).1.1) = n-1 :=
    referenceHorizontalNormal_finrank (I := IM) (n := n) f (by simp [CriticalEmbedding.E]) _ (imm _)
  have hgraph : finrank ℝ graph.range ≤ n :=
    graph.toLinearMap.finrank_range_le.trans_eq centerKer
  have small : finrank ℝ F.ker ≤ n := by
    have image : graph.range.map (P.heldCoord p.2 hs).toLinearMap = F.ker := P.kernel_eq p hp
    rw [←image]
    exact (Submodule.finrank_map_le _ _).trans hgraph
  exact onto_of_direction_dimensions (n := n) F.toLinearMap hdom htar small

/-- In the transported coframe the moving pencil has exactly the
matrices of the prescribed-metric stress pencil. Its cubic compression
kernel is a subspace of this very complex pencil. Every complex
direction and every independent complex pair therefore retain the
strictly sublinear error bought on the original coupled table. -/
theorem MaterialKernelPatch.complex_direction_geometry
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (direction : NativeStress.OriginalComplexDirections (I := IM) (n := n) (pos := pos) (M := M) «D» b (Kmark s).1
      (nativeOriginalHeldOperator (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε (Kmark s))) :
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let W := Forms b P s
    let C₀ := P.cubicCompression b q s hs imm
    let L := nativeOriginalHeldOperator (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε (Kmark s)
    ∃ (c : «D».atlas.centers) (hx : (Kmark s).1 ∈ (extChartAt IM (c : M)).source),
      «D».atlas.bump c (Kmark s).1 = 1 ∧
      let basis := (materialCoframe b hx).map (P.cotangentReindex s hs).symm
      let full := cubicComplexForms basis W
      let residual := cubicComplexResidual basis W C₀
      full = originalComplexPencil b hx L ∧ residual ≤ full ∧
      ∀ V ≤ full,
        (∀ u : Fin n → ℂ, u ≠ 0 →
          finrank ℂ (complexPencilRadical V (Submodule.span ℂ ({u} : Set _))) ≤ n-1+Charge) ∧
        ∀ u : Fin 2 → Fin n → ℂ, LinearIndependent ℂ u →
          finrank ℂ (complexPencilRadical V (Submodule.span ℂ (range u))) ≤ Charge := by
  intro hs W C₀ L
  obtain ⟨c,hx,plateau⟩ := «D».atlas.covers (Kmark s).1
  have hp : «D».atlas.bump c (Kmark s).1 = 1 := plateau.eq_of_nhds
  refine ⟨c,hx,hp,?_⟩
  let e := P.cotangentReindex s hs
  let B₀ := materialCoframe b hx
  have eqn : cubicComplexForms (B₀.map e.symm) W = originalComplexPencil b hx L :=
    cubicComplexForms_reindex B₀ W (Original s) e (P.toOriginalForm b s hs) (P.toOriginalForm_apply b s hs)
  refine ⟨eqn,cubicComplexResidual_le _ _ _,?_⟩
  intro V hV
  have leOriginal : V ≤ originalComplexPencil b hx L := hV.trans eqn.le
  have mono (U : Submodule ℂ (Fin n → ℂ)) :
      complexPencilRadical V U ≤ complexPencilRadical (originalComplexPencil b hx L) U :=
    fun _ h => ⟨leOriginal h.1,h.2⟩
  obtain ⟨one,two⟩ := direction c hp hx
  exact ⟨fun u hu => (Submodule.finrank_mono (mono _)).trans (one u hu),
    fun u hu => (Submodule.finrank_mono (mono _)).trans (two u hu)⟩

/-- The single- and double-direction charges, symmetry, residual rank,
and squareness required by the four-point dimension argument, for the
actual rotating compression on the current material chart. -/
theorem MaterialKernelPatch.original_direction_geometry (hn : 2≤n)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (onto : Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s))) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    finrank ℝ Cov=n ∧ finrank ℝ W=2*n-1 ∧ finrank ℝ C₀.ker=n ∧
      (∀ (Q : W) u v,Q.val u v=Q.val v u) ∧
      (∀ u : Cov,u≠0 → finrank ℝ (W.subtype.flip u).ker≤n-1+Charge) ∧
      (∀ u v : Cov,LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤Charge) ∧
      ∀ Q : C₀.ker,Q≠0 → 97*n/100≤finrank ℝ (kernelForm W C₀ Q).range := by
  intro W hs C₀
  let e := P.cotangentReindex s hs
  let t := P.toOriginalForm b s hs
  have same := P.toOriginalForm_apply b s hs
  have original := (geom.2.2 (Kmark s)).2
  obtain ⟨dimX,dom,_,_,_,_⟩ := P.cubic_dimensions b g geom s hs (imm _)
  have dimW : finrank ℝ W=2*n-1 := t.finrank_eq.trans original.1
  have sur : Surjective C₀ := (P.normalCoord s imm).surjective.comp (P.formCompression_onto b
    (materialRawDecode (n := n) q) s hs onto)
  have dimK := C₀.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_fin_fun,dimW] at dimK
  refine ⟨dimX,dimW,by omega,?_,?_,?_,?_⟩
  · intro Q u v
    obtain ⟨w,rfl⟩ := (P.formEquiv b s hs).surjective Q
    exact P.materialForm_symmetric b s w u v
  · intro u hu
    have bound := original.2.2.2.1 (e u) (fun h => hu (e.injective (h.trans e.map_zero.symm)))
    exact (single_direction_transport W (Original s) e t same u).trans bound
  · intro u v huv
    have compose := huv.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    have eq : (e ∘ ![u,v])=![e u,e v] := by funext i; fin_cases i <;> rfl
    have lin : LinearIndependent ℝ ![e u,e v] := eq ▸ compose
    have bound := original.2.2.2.2 ![e u,e v] lin
    exact (double_direction_transport W (Original s) e t same u v).trans bound
  · intro Q hQ
    have nz : t Q.val ≠ 0 := by
      intro h
      apply hQ
      exact Subtype.ext (t.injective (h.trans t.map_zero.symm))
    have bound := (original.2.1 RetainedBasicRegister.full).2 (t Q.val) nz
    have rank := real_bilinear_rank_reindex e Q.val.val (t Q.val).val (same Q.val)
    exact bound.1.trans_eq rank.symm

local notation "Dim₄" => (n-1-96*96)
local notation "Dirs" => (Fin 4 → RealRowCoordinates Cov)
local notation "RegSpace" P:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))

-- Both bases are indexed by a full tuple. Transport their tests together.
private theorem transportDirectionWitnesses {I X : Type*} {u v : I → X}
    (e : ∀ i, u i = v i) (tests : (I → X) → Prop) (h : tests v) : tests u :=
  (congrArg tests (funext e)).mpr h

set_option maxHeartbeats 600000 in
/-- On every nominated actual constant-corank open patch where the
register Schur map is onto there is a point passing the physical cubic
test. The full signed four-frame independence is produced on a smaller
open set, and the point comes from the previously elected raw fiber. -/
theorem MaterialKernelPatch.good_cubic_point
    (tail : 1000000000≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {κ : ℝ} (geom : Runtime κ) (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (second : (P.rawRead (q,s.1)).2=s.2) (onto : Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)))
    (pivot : CubicWitnessPivot Cov ℝ)
    (fiber : ∀ (T : Set (Fin 4 → RealChartSpace Dim₄))
      (φ : (Fin 4 → RealChartSpace Dim₄) → Dirs) (z : Fin 4 → RealChartSpace Dim₄),
      IsOpen T → z∈T → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
        ∃ w∈T,(q,φ w)∉P.ambientFailures b (fun _ => pivot) univ imm)
    (U : Set (RealChartSpace Dim₄)) (openU : IsOpen U) (nonempty : U.Nonempty)
    (φ : RealChartSpace Dim₄ → Cov) (smooth : ContDiffOn ℝ ∞ φ U)
    (immersed : ∀ t∈U,Injective (fderiv ℝ φ t)) (normed : ∀ t∈U,pivot.read (φ t)=1) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    (∀ t∈U,finrank ℝ (rightAt W C₀ (φ t))=96) →
    (∀ t∈U,Surjective (intrinsicTerminalSchur W (RegSpace P s) C₀ (φ t))) →
      ∃ y∈U,¬allPairsCubicFailure W C₀ (φ y) (P.cubicBeta s) (P.cubicMask s) := by
  intro W hs C₀ level schur
  obtain ⟨dimX,dimW,square,symmetric,single,double,rank⟩ :=
    P.original_direction_geometry b g (by omega) imm geom q s hq onto
  obtain ⟨leftFee,rightFee⟩ := four_point_direction_fees tail
  obtain ⟨V,openV,⟨z,hz⟩,_,eligible⟩ :=
    exists_open_independent_projective_direction_tuples (d := Dim₄) (r := 96) W C₀ (by simpa only [dimX] using dimW)
      (square.trans dimX.symm) symmetric Charge (97*n/100) (by simpa only [dimX] using single)
      double rank U openU nonempty φ smooth immersed pivot.read.toContinuousLinearMap normed level
      4 (by simpa only [dimX] using leftFee) rightFee
  let F := fun v : Fin 4 → RealChartSpace Dim₄ => fun i => φ (v i)
  let encode : (Fin 4 → Cov) →L[ℝ] Dirs := ContinuousLinearMap.pi fun i =>
    (realRowCoordinates Cov).toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)
  have Fsmooth : ContDiffAt ℝ ∞ F z := contDiffAt_pi.mpr fun i =>
    (smooth.contDiffAt (openU.mem_nhds ((eligible z hz).1 i))).comp z
      (ContinuousLinearMap.proj i : (Fin 4 → RealChartSpace Dim₄) →L[ℝ] RealChartSpace Dim₄).contDiff.contDiffAt
  have encodeInj : Injective encode := by
    intro u v eq
    exact funext fun i => (realRowCoordinates Cov).injective (congrFun eq i)
  have fd := (encode.hasFDerivAt.comp z (Fsmooth.differentiableAt (by simp)).hasFDerivAt).fderiv
  have composeInj : Injective (fderiv ℝ (encode ∘ F) z) := by
    rw [fd]
    exact encodeInj.comp (eligible z hz).2.1
  obtain ⟨w,hw,avoid⟩ := fiber V (encode ∘ F) z openV hz (encode.contDiff.contDiffAt.comp z Fsmooth) composeInj
  obtain ⟨inU,_,L,R,hL,hR⟩ := eligible w hw
  choose u eq using fun i : Fin 4 => (pivot.chart_unique (φ (w i)) (normed _ (inU i))).exists
  let axes : AmbientRightFrameAxes (fun _ : Fin 4 => pivot) 96 :=
    (fun i => realRowCoordinates pivot.read.ker (u i),fun i j => (R i j : Cov))
  have dirs (i) : originalRightFrameDirections (fun _ : Fin 4 => pivot) axes i=φ (w i) := by
    change pivot.chart ((realRowCoordinates pivot.read.ker).symm (realRowCoordinates pivot.read.ker (u i)))=_
    rw [LinearEquiv.symm_apply_apply,eq]
  by_contra! bad
  apply avoid
  refine ⟨axes,mem_univ _,s,hq,second,?_,?_⟩
  · exact transportDirectionWitnesses dirs (fun u =>
      (∃ E : (i : Fin 4) → Basis (Fin 96) ℝ (rightAt W C₀ (u i)),
        ∀ i j, axes.2 i j=(E i j : Cov)) ∧
      LinearIndependent ℝ (fun j : FourCubicIndex 96 => (W.subtype.flip (u j.1)).flip (axes.2 j.1 j.2)) ∧
      (∃ H : (i : Fin 4) → Basis (Fin 96) ℝ (leftAt W C₀ (u i)),
        LinearIndependent ℝ (fun j : FourCubicIndex 96 => (H j.1 j.2 : C₀.ker))) ∧
      (∀ i, Surjective (intrinsicTerminalSchur W (RegSpace P s) C₀ (u i))) ∧
      ∀ i, allPairsCubicFailure W C₀ (u i) (P.cubicBeta s) (P.cubicMask s))
      ⟨⟨R,fun _ _ => rfl⟩,hR,⟨L,hL⟩,fun i => schur _ (inU i),fun i => bad _ (inU i)⟩
  · exact funext fun i => congrArg (realRowCoordinates Cov) (dirs i)

end MaterialPatchProofs

#print axioms single_direction_transport
#print axioms double_direction_transport
#print axioms cubicComplexResidual_le
#print axioms MaterialKernelPatch.compression_onto_on_rawSource
#print axioms MaterialKernelPatch.complex_direction_geometry
#print axioms real_bilinear_rank_reindex
#print axioms MaterialKernelPatch.toOriginalForm_apply
#print axioms MaterialKernelPatch.original_direction_geometry
#print axioms four_point_direction_fees
#print axioms MaterialKernelPatch.good_cubic_point

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Groups

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance groupHeldAdd : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

def signedCubicGroups (hC : Surjective C) (τ : C.ker) (sign : ℝ) (S : Set X) (β : J → X)
    (mask : J → ℝ) (n : ℕ) : Prop :=
  ∃ (Q : ExactSignedProjectiveSheet W C τ sign S 96) (I : Type u) (_ : Countable I)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U I),
    Q.d=n/9-1-96*96 ∧
    ∃ v : Fin (n/(17*96)) → SignedGroupMark W C τ sign (Z.goodPart S) β mask 96,
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 96 => (v z.1).leftVector z.2) ∧
      LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 2 => (v z.1).reading hC z.2)
end Groups
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Node

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def originalMaterialPivot (i : Fin (finrank ℝ X)) : CubicWitnessPivot X ℝ :=
  { read := (Module.finBasis ℝ X).coord i
    center := Module.finBasis ℝ X i
    normalized := by simp }
variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance nodeFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)
def highRegisteredSchurFailure (P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (r : ℕ) : Set X :=
  {x | pivot.read x=1 ∧ r≤finrank ℝ (rightAt W C x) ∧ ¬Surjective (intrinsicTerminalSchur W P C x)}
end Node
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end


/-! For each elected group, retain an actual parameter on the analytic
exact-corank sheet. Its two Schur submersions then hold at the selected
direction itself, along the normalized plane and along the registered
material directions. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance regularSheetFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E)

/-- The marked vectors still carry their full original cubic columns
and independent readings. The stored parameter of each vector connects
those algebraic witnesses to the genuine differential on the common
analytic sheet. -/
structure RegularSignedGroupFamily (hC : Surjective C) (τ : C.ker) (sign : ℝ)
    («D» P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (β : J → X) (mask : J → ℝ) (n : ℕ) where
  sheet : ExactSignedProjectiveSheet W C τ sign (univ∩(«D»:Set X)∩{u | pivot.read u=1}) 96
  dim : sheet.d=n/9-1-96*96
  analytic : AnalyticOnNhd ℝ sheet.φ sheet.U
  projective : ∀ y∈sheet.U,Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C (sheet.φ y))
  registered : ∀ y∈sheet.U,Surjective (intrinsicTerminalSchur W P C (sheet.φ y))
  Index : Type u
  countable : Countable Index
  bad : IntrinsicCubicBadCharts W C β mask sheet.φ sheet.U Index
  mark : Fin (n/(17*96)) → SignedGroupMark W C τ sign (bad.goodPart (univ∩(«D»:Set X)∩{u | pivot.read u=1})) β mask 96
  parameter : Fin (n/(17*96)) → Fin sheet.d → ℝ
  inside : ∀ j,parameter j ∈ sheet.U
  at_parameter : ∀ j,sheet.φ (parameter j)=(mark j).u
  left_independent : LinearIndependent ℝ (fun i : Fin (n/(17*96)) × Fin 96 => (mark i.1).leftVector i.2)
  weak_independent : LinearIndependent ℝ (fun i : Fin (n/(17*96)) × Fin 2 => (mark i.1).reading hC i.2)

variable {W C}

theorem RegularSignedGroupFamily.to_signed {hC : Surjective C} {τ : C.ker} {sign : ℝ}
    {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ} {β : J → X} {mask : J → ℝ} {n : ℕ}
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n) :
    signedCubicGroups W C hC τ sign (univ∩(«D»:Set X)∩{u | pivot.read u=1}) β mask n :=
  ⟨F.sheet,F.Index,F.countable,F.bad,F.dim,F.mark,F.left_independent,F.weak_independent⟩

/-- Both normal maps are onto at exactly the directions whose cubic
columns and weak readings are kept. -/
theorem RegularSignedGroupFamily.at_mark {hC : Surjective C} {τ : C.ker} {sign : ℝ}
    {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ} {β : J → X} {mask : J → ℝ} {n : ℕ}
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n) (j : Fin (n/(17*96))) :
    finrank ℝ (rightAt W C (F.mark j).u)=96 ∧
    Surjective (intrinsicTerminalSchur W («D»⊓pivot.read.ker) C (F.mark j).u) ∧
    Surjective (intrinsicTerminalSchur W P C (F.mark j).u) := by
  rw [←F.at_parameter j]
  exact ⟨F.sheet.rightDimension _ (F.inside j),F.projective _ (F.inside j),F.registered _ (F.inside j)⟩

private def sheetOnItsImage {τ : C.ker} {sign : ℝ} {S : Set X} {r : ℕ}
    (Q : ExactSignedProjectiveSheet W C τ sign S r) :
    ExactSignedProjectiveSheet W C τ sign (Q.φ '' Q.U) r :=
  { d := Q.d
    φ := Q.φ
    read := Q.read
    offset := Q.offset
    ell := Q.ell
    U := Q.U
    openU := Q.openU
    nonemptyU := Q.nonemptyU
    smooth := Q.smooth
    read_eq := Q.read_eq
    normalized := Q.normalized
    onSheet := fun y hy => ⟨y,hy,rfl⟩
    signed := Q.signed
    rightDimension := Q.rightDimension }

private def forgetImage {τ : C.ker} {sign : ℝ} {S : Set X} {r : ℕ}
    {β : J → X} {mask : J → ℝ} {ChartIdx : Type u} (Q : ExactSignedProjectiveSheet W C τ sign S r)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U ChartIdx)
    (v : SignedGroupMark W C τ sign (Z.goodPart (Q.φ '' Q.U)) β mask r) :
    SignedGroupMark W C τ sign (Z.goodPart S) β mask r :=
  { u := v.u
    onSheet := by
      obtain ⟨y,hy,eq⟩ := v.onSheet.1
      have mem : v.u ∈ S := by
        rw [← eq]
        exact Q.onSheet y hy
      exact ⟨mem, v.onSheet.2⟩
    signed := v.signed
    leftBasis := v.leftBasis
    rightPair := v.rightPair
    cubic := v.cubic }

/-- Elect in the image of the chart, then retain a preimage of each
mark. Enlarging the sheet back to S leaves both families unchanged. -/
private theorem regularMarksOnImage {τ : C.ker} {sign : ℝ} {S : Set X} {r G : ℕ}
    {β : J → X} {mask : J → ℝ} {ChartIdx : Type u} (hC : Surjective C)
    (Q : ExactSignedProjectiveSheet W C τ sign S r)
    (Z : IntrinsicCubicBadCharts W C β mask Q.φ Q.U ChartIdx)
    (step : SignedGroupStep W C hC τ sign (Z.goodPart (Q.φ '' Q.U)) β mask r G) :
    ∃ (v : Fin G → SignedGroupMark W C τ sign (Z.goodPart S) β mask r)
      (y : Fin G → Fin Q.d → ℝ),
      (∀ i, y i ∈ Q.U) ∧ (∀ i, Q.φ (y i) = (v i).u) ∧
      LinearIndependent ℝ (fun z : Fin G × Fin r => (v z.1).leftVector z.2) ∧
      LinearIndependent ℝ (fun z : Fin G × Fin 2 => (v z.1).reading hC z.2) := by
  obtain ⟨v,hleft,hweak⟩ := exists_independent_signed_groups W C hC τ sign
    (Z.goodPart (Q.φ '' Q.U)) β mask r G step
  have param (i : Fin G) : ∃ y ∈ Q.U, Q.φ y = (v i).u := (v i).onSheet.1
  choose y hy hit using param
  exact ⟨fun i => forgetImage Q Z (v i), y, hy, hit, hleft, hweak⟩


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end


/-! # The two signed group elections for the original material pencil

The original prescribed-stress signs are read on the same positive
coupling interval as the paid geometry. The chart coordinate change
preserves the definite subspaces of each nominated stress. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section SignTransfer

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

/-- Transport an actual positive or negative subspace through the
cotangent equivalence. Both quadratic readings are evaluated on the
same vector. -/
theorem signed_index_of_reindex (e : X ≃ₗ[ℝ] Y) (A : QuadraticForm ℝ X) (B : QuadraticForm ℝ Y)
    (agree : ∀ x,A x=B (e x)) (sign : ℝ) : signedInertiaIndex B sign≤signedInertiaIndex A sign := by
  obtain ⟨«D»,dim,positive⟩ := exists_definite_testPlane_of_index B sign (le_refl (signedInertiaIndex B sign))
  let H := «D».map e.symm.toLinearMap
  have dimH : finrank ℝ H=finrank ℝ «D» := («D».equivMapOfInjective e.symm.toLinearMap e.symm.injective).finrank_eq.symm
  have good : ∀ x∈H,x≠0 → 0<sign*A x := by
    rintro x ⟨y,hy,rfl⟩ ne
    change 0 < sign * A (e.symm y)
    have nz : y ≠ 0 := fun h => ne ((congrArg e.symm h).trans (map_zero e.symm))
    have value := (agree (e.symm y)).trans (congrArg B (e.apply_symm_apply y))
    exact (positive y hy nz).trans_eq (congrArg (fun t : ℝ => sign * t) value.symm)
  exact (dim.symm.trans dimH.symm).le.trans (definite_testPlane_finrank_le_index A sign H good)

end SignTransfer

open Bundle Manifold Matrix CriticalEmbedding.Phase1
open scoped BigOperators InnerProductSpace Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private theorem signedIndexAtEitherSign {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {n : ℕ} (e : X ≃ₗ[ℝ] Y) (A : QuadraticForm ℝ X) (B : QuadraticForm ℝ Y)
    (agree : ∀ x,A x=B (e x)) (bounds : n/8≤sigPos B ∧ n/8≤sigNeg B)
    (sign : ℝ) (sg : sign=1 ∨ sign= -1) : n/9≤signedInertiaIndex A sign := by
  have transfer := signed_index_of_reindex e A B agree sign
  have hk : n/9≤n/8 := by omega
  rcases sg with rfl | rfl
  · rw [signedInertiaIndex_one_eq_sigPos] at transfer
    exact (hk.trans bounds.1).trans transfer
  · rw [signedInertiaIndex_neg_one_eq_sigNeg] at transfer
    exact (hk.trans bounds.2).trans transfer

private theorem cubicDimensionAtTail {n k : ℕ} (tail : 1000000000000≤n) (dim : k=n) :
    n-1-96*96+1+96*96=k := by omega

private local instance check_formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem forgetRegularMarks {X E J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (P : Submodule ℝ X) (β : J → X) (mask : J → ℝ) (n : ℕ)
    (groups : ∃ hC : Surjective C,∀ τ : C.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ (A : Submodule ℝ X) (j : Fin (finrank ℝ X)),finrank ℝ A=n/9 ∧
        Nonempty (RegularSignedGroupFamily W C hC τ sign A P (originalMaterialPivot (X := X) j) β mask n)) :
    ∃ hC : Surjective C,∀ τ : C.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ (A : Submodule ℝ X) (j : Fin (finrank ℝ X)),finrank ℝ A=n/9 ∧
        signedCubicGroups W C hC τ sign (univ∩(A:Set X)∩{x | (originalMaterialPivot (X := X) j).read x=1})
          β mask n := by
  obtain ⟨hC,elect⟩ := groups
  refine ⟨hC,?_⟩
  intro τ ht sign choice
  obtain ⟨A,i,d,⟨marks⟩⟩ := elect τ ht sign choice
  exact ⟨A,i,d,marks.to_signed⟩

private local instance check_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance check_sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


local notation "Mark" => PaidMark n M lo hi
local notation "OldHeld" e':arg y:arg => nativeOriginalHeldOperator
  (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
  (code := code) «D» raw z m ρ θ d ds δ C e' y

def originalMaterialSigns (e' : ℝ) : Prop :=
  ∀ y : Mark,∀ Q : originalHeldForms (I := IM) y.1 (OldHeld e' y),Q≠0 →
    n/8≤sigPos Q.val.toQuadraticMap ∧ n/8≤sigNeg Q.val.toQuadraticMap

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 4096 in
/-- On every positive coupling in the original paid interval the
actual held pencil has both sign bounds at all material, angle and
pulse marks. The output retains the original geometry at that same
coupling. -/
theorem original_material_signature_window
    (window : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a κ : ℝ,0<a ∧ 0<κ ∧ ∀ e'∈Ioc 0 a,
      NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code e' κ ∧
      originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) e' := by
  let foot : Mark → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := IM) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := IM) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver «D».name
  let det := restoredMasterCode z «D».name recv (rowCode code)
  let A := CoupledQuint.measuring pos «D».name (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
  let angles (a l i) (mark : Mark) := publicAngle axis z.elementary a l i mark.2.1
  let pub := publicScalar axis z raw
  let orig := originalPublicHarmonic (I := IM) foot angles pub
  let diag := paidPulse (n := n) (Fin.last «D».beforePulse) (lo := lo) (hi := hi) (M := M)
  have same : NativeStress.pullbackHarmonics (I := IM) b foot continuous_fst orig =
      publicHarmonic (I := IM) (n := n) (V := (NativeStress.core (I := IM) b foot continuous_fst).Fiber)
        foot σ angles pub :=
    funext fun w => funext fun a => funext fun l => (publicHarmonic_is_pullback (I := IM) (n := n) foot angles pub b continuous_fst g w a l).symm
  refine Exists.elim window ?_
  intro κ hk
  refine Exists.elim hk.2 ?_
  intro t cover
  refine Exists.elim cover ?_
  intro K interval
  refine Exists.elim interval ?_
  intro a bound
  refine Exists.elim bound ?_
  intro ρ₀ cert
  refine ⟨a,κ,cert.1,hk.1,?_⟩
  intro e' he
  have combined := cert.2.2.2.2.2.2.2 e' he
  refine ⟨combined.2,?_⟩
  have signEq := congrArg (fun H =>
    HeldStressInertia (I := IM) (V := (NativeStress.core (I := IM) b foot continuous_fst).Fiber)
      foot σ (coupledPhysicalHeld (I := IM) (n := n)
        (V := (NativeStress.core (I := IM) b foot continuous_fst).Fiber)
        foot σ A ds d base recv diag δ C det H) (n/8) e') same
  have held := originalHeld_signature (I := IM) (n := n) g b foot continuous_fst A ds d base recv diag
    δ C det orig e' (signEq.mpr combined.1.1.1.2.2.1)
  intro y
  exact originalHeldForms_inertia (I := IM) y.1 (OldHeld e' y) (n/8) (held y)

section Patch
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Dim₄" => (n-1-96*96)
local notation "Dirs" => (Fin 4 → RealRowCoordinates Cov)
local notation "RegSpace" P:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))


set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 4096 in
/-- Every nonzero nominated stress in the actual compression inherits
both original definite subspaces in these same material coordinates. -/
theorem MaterialKernelPatch.original_material_signed_indices
    (signs : originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    ∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      n/9≤signedInertiaIndex (kernelForm W C₀ τ).toQuadraticMap sign := by
  intro W hs C₀ τ ht sign sg
  let e := P.cotangentReindex s hs
  let t := P.toOriginalForm b s hs
  let Q := t τ.val
  have ne : Q ≠ 0 := by
    intro h
    apply ht
    exact Subtype.ext (t.injective (h.trans (map_zero t).symm))
  exact signedIndexAtEitherSign (n := n) e (kernelForm W C₀ τ).toQuadraticMap Q.val.toQuadraticMap
    (fun x => P.toOriginalForm_apply b s hs τ.val x x) (signs (Kmark s) Q ne) sign sg

end Patch
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
