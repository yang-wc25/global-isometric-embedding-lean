import CriticalEmbedding.Coefficients.NativeCubicFrameCover

/-! # Ranks of the original forms in a moving four-direction chart

The tangent chart reindexes both arguments of a bilinear form. The
unsheared frame reindexes the held stress. Together they identify each
actual moving form and every one- or two-direction kernel with the
corresponding original object on the material cotangent fiber. -/

noncomputable section
set_option quotPrecheck false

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
    exact same (b i) (b j)
  rw [← NativeStress.coframe_bilinear_rank b B,← NativeStress.coframe_bilinear_rank (b.map e) C,mat]

private theorem subspace_rank_transport {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (e : V ≃ₗ[ℝ] W)
    (P : Submodule ℝ V) (Q : Submodule ℝ W) (land : ∀ v∈P,e v∈Q) : finrank ℝ P≤finrank ℝ Q := by
  let f : P →ₗ[ℝ] Q := (e.toLinearMap.comp P.subtype).codRestrict Q (fun v => land v.val v.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro p q h
  exact Subtype.ext (e.injective (congrArg Subtype.val h))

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
  fin_cases j
  · exact (same Q u x).symm.trans (DFunLike.congr_fun (congrArg Prod.fst zero) x)
  · exact (same Q v x).symm.trans (DFunLike.congr_fun (congrArg Prod.snd zero) x)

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
    change Q.val (e.symm (B i)) (e.symm (B j)) = (t Q).val (B i) (B j)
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
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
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
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => MaterialKernelPatch.compression P (MaterialKernelPatch.center P)
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" basis:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basis) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "CotAt" s:arg => (TangentSpace IM (Prod.fst (Prod.fst (μ (Prod.fst s)))) →L[ℝ] ℝ)
local notation "Original" s:arg => originalHeldForms (Prod.fst (Prod.fst (μ (Prod.fst s))))
  (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (Kmark s))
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
  ((P.formEquiv b s hx).symm.trans (P.heldCoord s.1 hx)).trans (originalHeldFormsEquiv _ _)

theorem MaterialKernelPatch.toOriginalForm_apply (s : Point P) (hx : s.1∈P.support)
    (Q : Forms b P s) (u v : Cov) : Q.val u v=(P.toOriginalForm b s hx Q).val
      (P.cotangentReindex s hx u) (P.cotangentReindex s hx v) := by
  obtain ⟨w,rfl⟩ := (P.formEquiv b s hx).surjective Q
  have eq := P.materialForm_original b s hx w u v
  simpa only [MaterialKernelPatch.toOriginalForm,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using eq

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
    referenceHorizontalNormal_finrank (I := IM) f (by simp [CriticalEmbedding.E]) _ (imm _)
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
    (direction : NativeStress.OriginalComplexDirections «D» b (Kmark s).1
      (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (Kmark s))) :
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let W := Forms b P s
    let C₀ := P.cubicCompression b q s hs imm
    let L := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (Kmark s)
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
  obtain ⟨c,hx,hp⟩ := «D».atlas.covers (Kmark s).1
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
    exact rank.symm ▸ bound.1


local notation "Dim₄" => (n-1-96*96)
local notation "Dirs" => (Fin 4 → RealRowCoordinates Cov)
local notation "RegSpace" P:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))

/-- The inherited square-root charge fits the direction test once the
dimension passes a single absolute integer. -/
theorem four_point_direction_fees {n : ℕ} (tail : 1000000000≤n) :
    96*4+n<(n-1-96*96)+97*n/100 ∧ 96*4+13603*(Nat.sqrt n+1)<n-1-96*96 := by
  have hs : 30000≤Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have linear : 30000*Nat.sqrt n≤n := by
    apply (Nat.mul_le_mul_right (Nat.sqrt n) hs).trans
    simpa only [pow_two] using Nat.sqrt_le' n
  omega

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
    exists_open_independent_projective_direction_tuples W C₀ (by simpa only [dimX] using dimW)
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
  · dsimp only [MaterialKernelPatch.ambientFourFailure]
    simp only [dirs]
    exact ⟨⟨R,fun _ _ => rfl⟩,hR,⟨L,hL⟩,fun i => schur _ (inU i),fun i => bad _ (inU i)⟩
  · exact funext fun i => congrArg (realRowCoordinates Cov) (dirs i)

end MaterialPatchProofs

#print axioms real_bilinear_rank_reindex
#print axioms MaterialKernelPatch.toOriginalForm_apply
#print axioms MaterialKernelPatch.original_direction_geometry
#print axioms four_point_direction_fees
#print axioms MaterialKernelPatch.good_cubic_point

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
