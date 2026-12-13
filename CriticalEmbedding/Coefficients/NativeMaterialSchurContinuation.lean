import CriticalEmbedding.Coefficients.NativeGaugedSchurSource
import CriticalEmbedding.Coefficients.NativeSchurGroupContinuation

/-! The varying pencil is expressed in the dual coordinates of the
original compressed kernel at the marked center. At every other
material point the resulting operator has exactly the physical right
kernel there. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

set_option synthInstance.maxSize 4096

private local instance materialScalarFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X] :
    AddCommGroup (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (AddCommGroup (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

private local instance materialScalarFormFinite {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] : FiniteDimensional ℝ (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (FiniteDimensional ℝ (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

section PackedPencil

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]

local notation "ScalarForm" => LinearMap.BilinForm ℝ X
local notation "Out" => CubicKernelCoordinates (Module.Dual ℝ K)

private def directionOfFrame (F : K →ₗ[ℝ] ScalarForm) : X →L[ℝ] (X →L[ℝ] Out) :=
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ K)
  let A : X →ₗ[ℝ] (X →L[ℝ] Out) :=
    { toFun := fun u => (enc.toLinearMap.comp (F.flip u).flip).toContinuousLinearMap
      map_add' := fun u v => by
        apply ContinuousLinearMap.ext
        intro w
        have h : (F.flip (u + v)).flip w = (F.flip u).flip w + (F.flip v).flip w := by
          apply LinearMap.ext
          intro t
          exact DFunLike.congr_fun ((F t).map_add u v) w
        exact (congrArg enc h).trans (enc.map_add _ _)
      map_smul' := fun r u => by
        apply ContinuousLinearMap.ext
        intro w
        have h : (F.flip (r • u)).flip w = r • (F.flip u).flip w := by
          apply LinearMap.ext
          intro t
          exact DFunLike.congr_fun ((F t).map_smul r u) w
        exact (congrArg enc h).trans (enc.map_smul r _) }
  A.toContinuousLinearMap

private def frameCoordinateReader {A B : Type*}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A →ₗ[ℝ] B) :
    CubicKernelCoordinates A →L[ℝ] B :=
  let L : CubicKernelCoordinates A →ₗ[ℝ] B := f.comp (cubicKernelCoordinatesEquiv A).symm.toLinearMap
  L.toContinuousLinearMap

private def frameDirectionReader :
    CubicKernelCoordinates (K →ₗ[ℝ] ScalarForm) →L[ℝ] (X →L[ℝ] (X →L[ℝ] Out)) :=
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ K)
  let raw : (K →ₗ[ℝ] ScalarForm) →ₗ[ℝ] (X →L[ℝ] (X →L[ℝ] Out)) :=
    { toFun := directionOfFrame
      map_add' := fun a b => by
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        have h : ((a + b).flip u).flip v = (a.flip u).flip v + (b.flip u).flip v :=
          LinearMap.ext fun _ => rfl
        exact (congrArg enc h).trans (enc.map_add _ _)
      map_smul' := fun r a => by
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        have h : ((r • a).flip u).flip v = r • (a.flip u).flip v :=
          LinearMap.ext fun _ => rfl
        exact (congrArg enc h).trans (enc.map_smul r _) }
  frameCoordinateReader (A := K →ₗ[ℝ] ScalarForm) (B := X →L[ℝ] (X →L[ℝ] Out)) raw

private theorem frameDirectionReader_apply (F : K →ₗ[ℝ] ScalarForm) (u v : X) :
    frameDirectionReader (X := X) (K := K) (cubicKernelCoordinatesEquiv _ F) u v =
      cubicKernelCoordinatesEquiv (Module.Dual ℝ K) ((F.flip u).flip v) := by
  let e := cubicKernelCoordinatesEquiv (K →ₗ[ℝ] ScalarForm)
  exact congrArg (fun T : K →ₗ[ℝ] ScalarForm => directionOfFrame T u v) (e.symm_apply_apply F)

private theorem sameFrameOperator (A B : X →L[ℝ] (X →L[ℝ] Out))
    {F G : K →ₗ[ℝ] ScalarForm} (h : F = G)
    (ha : ∀ u v, A u v = cubicKernelCoordinatesEquiv (Module.Dual ℝ K) ((F.flip u).flip v))
    (hb : ∀ u v, B u v = cubicKernelCoordinatesEquiv (Module.Dual ℝ K) ((G.flip u).flip v)) :
    A = B := by
  subst G
  exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
    (ha u v).trans (hb u v).symm

private theorem frameReaderPost {Z A B : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B)
    (F : Z → A) (z : Z) (hf : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (fun w => L (F w)) z :=
  L.contDiff.contDiffAt.comp z hf

private abbrev frameFamilyGroup {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance

private abbrev frameFamilySpace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

private abbrev frameTableGroup :
    AddCommGroup (K →ₗ[ℝ] LinearMap.BilinForm ℝ X) := inferInstance

private abbrev frameTableModule :
    Module ℝ (K →ₗ[ℝ] LinearMap.BilinForm ℝ X) := inferInstance

private abbrev frameTableFinite :
    FiniteDimensional ℝ (K →ₗ[ℝ] LinearMap.BilinForm ℝ X) := inferInstance

end PackedPencil

private theorem smoothComposedCoordinates {Z A B E : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (embed : Z → B →ₗ[ℝ] E) (rep : Z → A →ₗ[ℝ] B) (x : Z)
    (emb : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (embed w)) x)
    (rp : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (rep w)) x) :
    ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ ((embed w).comp (rep w))) x := by
  apply coord_map_of_basis (fun w => (embed w).comp (rep w)) x
  intro i
  exact coord_map_apply embed (fun w => rep w (finBasis ℝ A i)) x emb
    (coord_map_apply rep (fun _ => finBasis ℝ A i) x rp contDiffAt_const)

private theorem readComposedCoordinates {Z A B E Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : CubicKernelCoordinates (A →ₗ[ℝ] E) →L[ℝ] Y)
    (embed : Z → B →ₗ[ℝ] E) (f : Z → CubicKernelCoordinates (A →ₗ[ℝ] B)) (x : Z)
    (emb : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (embed w)) x)
    (hf : ContDiffAt ℝ ∞ f x) {U : Set Z} :
    ContDiffWithinAt ℝ ∞ (fun w => L (cubicKernelCoordinatesEquiv _
      ((embed w).comp ((cubicKernelCoordinatesEquiv (A →ₗ[ℝ] B)).symm (f w))))) U x := by
  let J := cubicKernelCoordinatesEquiv (A →ₗ[ℝ] B)
  let rep := fun w => J.symm (f w)
  have h : (fun w => J (rep w)) = f := funext fun w => J.apply_symm_apply (f w)
  have rp : ContDiffAt ℝ ∞ (fun w => J (rep w)) x :=
    Eq.mpr (congrArg (fun g => ContDiffAt ℝ ∞ g x) h) hf
  have st := smoothComposedCoordinates embed rep x emb rp
  exact (frameReaderPost L (fun w => cubicKernelCoordinatesEquiv _ ((embed w).comp (rep w))) x st).contDiffWithinAt

private theorem zeroInDualCoordinates {A B E : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup E] [Module ℝ E] (enc : Module.Dual ℝ A ≃ₗ[ℝ] E)
    (p : A → B) (onto : Surjective p) (y : E) (g : Module.Dual ℝ B)
    (evaluates : ∀ a, enc.symm y a = g (p a)) : y = 0 ↔ g = 0 := by
  constructor
  · intro hy
    apply LinearMap.ext
    intro b
    obtain ⟨a,rfl⟩ := onto b
    rw [← evaluates, hy, map_zero]
    rfl
  · intro hg
    apply enc.symm.injective
    rw [map_zero]
    apply LinearMap.ext
    intro a
    rw [evaluates, hg]
    rfl

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem kernelInDualCoordinates {X A B E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (enc : Module.Dual ℝ A ≃ₗ[ℝ] E) (p : A → B) (onto : Surjective p)
    (F : X →L[ℝ] E) (g : X →ₗ[ℝ] Module.Dual ℝ B)
    (evaluates : ∀ v a,enc.symm (F v) a=g v (p a)) : F.ker=g.ker := by
  apply Submodule.ext
  exact fun v => zeroInDualCoordinates enc p onto (F v) (g v) (evaluates v)

private theorem columnKernel {X A B E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (enc : Module.Dual ℝ A ≃ₗ[ℝ] E) (p : A → B) (onto : Surjective p)
    (F : X →L[ℝ] E) (u : X) (T : A →ₗ[ℝ] LinearMap.BilinForm ℝ X)
    (H : B →ₗ[ℝ] LinearMap.BilinForm ℝ X)
    (read : ∀ v, F v = enc ((T.flip u).flip v))
    (col : ∀ a, H (p a) = T a) :
    F.ker = (H.flip u).flip.ker ∧ ∀ v a, enc.symm (F v) a = H (p a) u v := by
  have ev (v : X) (a : A) : enc.symm (F v) a = H (p a) u v := by
    have h := (congrArg enc.symm (read v)).trans (enc.symm_apply_apply _)
    exact (DFunLike.congr_fun h a).trans
      (congrArg (fun L : LinearMap.BilinForm ℝ X => L u v) (col a).symm)
  exact ⟨kernelInDualCoordinates enc p onto F (H.flip u).flip ev, ev⟩

section SmoothTable

attribute [local instance 2300] frameFamilyGroup frameFamilySpace
  frameTableGroup frameTableModule frameTableFinite

private theorem smoothDirectionTable {Z X E R S : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (embed : R → W →ₗ[ℝ] LinearMap.BilinForm ℝ X)
    (χ : Z → R × (CubicKernelCoordinates (C.ker →ₗ[ℝ] W) × S))
    (U : Set Z) (op : IsOpen U) (sm : ContDiffOn ℝ ∞ χ U)
    (he : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => cubicKernelCoordinatesEquiv _ (embed y)) (χ x).1) :
    ContDiffOn ℝ ∞ (fun w => frameDirectionReader (X := X) (K := C.ker)
      (cubicKernelCoordinatesEquiv _ ((embed (χ w).1).comp
        ((cubicKernelCoordinatesEquiv (C.ker →ₗ[ℝ] W)).symm (χ w).2.1)))) U := by
  intro x hx
  have hc := sm.contDiffAt (op.mem_nhds hx)
  have hcomp := (he x hx).comp x hc.fst
  exact readComposedCoordinates (A := ↥C.ker) (B := ↥W) (E := LinearMap.BilinForm ℝ X)
    (frameDirectionReader (X := X) (K := C.ker))
    (fun w => embed (χ w).1) (fun w => (χ w).2.1) x hcomp hc.snd.fst

end SmoothTable

private theorem continueInActualKernels {X E J Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    {hC : Surjective C} {τ : C.ker} {sign : ℝ} {plane P : Submodule ℝ X}
    {pivot : CubicWitnessPivot X ℝ} {β : J → X} {mask : J → ℝ} {n : ℕ}
    (F : RegularSignedGroupFamily W C hC τ sign plane P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X)
    (A : Z → X →L[ℝ] (X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C.ker)))
    (a : Z) (U : Set Z) (openU : IsOpen U) (ha : a∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (base : A a=originalDirectionOperator W C)
    (guard : Fin (n/(17*96)) → Set (Z × X)) (op : ∀ j,IsOpen (guard j))
    (center : ∀ j,(a,(F.mark j).u)∈guard j)
    (ker : ∀ x,x∈U → X → Submodule ℝ X) (eq : ∀ x (hx : x∈U) u,(A x u).ker=ker x hx u) :
    ∃ (V : Set Z) (u : Fin (n/(17*96)) → Z → X) (right : Fin (n/(17*96)) → Z → Fin 2 → X),
      IsOpen V ∧ a∈V ∧ (∀ x∈V,x∈U) ∧
      ∀ j,u j a=(F.mark j).u ∧ (∀ i,right j a i=((F.mark j).rightPair i).val) ∧
        ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun x => right j x i) V) ∧
        ∀ (x : Z) (_ : x∈V),(x,u j x)∈guard j ∧ u j x∈plane ∧ pivot.read (u j x)=1 ∧
          ∃ h : x∈U,finrank ℝ (ker x h (u j x))=96 ∧ ∀ i,right j x i∈ker x h (u j x) := by
  obtain ⟨V,u,r,hV,hV₀,sub,rows⟩ := RegularSignedGroupFamily.continue_all (W := W) (C := C)
    F square A a U openU ha smooth base guard op center
  refine ⟨V,u,r,hV,hV₀,fun _ hx => sub hx,?_⟩
  intro j
  obtain ⟨uj,rj,su,sr,«near»⟩ := rows j
  refine ⟨uj,rj,su,sr,?_⟩
  intro x hx
  obtain ⟨adm,planeMem,unit,rank,membership⟩ := «near» x hx
  refine ⟨adm,planeMem,unit,sub hx,?_⟩
  rw [←eq x (sub hx) (u j x)]
  exact ⟨rank,membership⟩

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace Bundle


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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

open scoped Manifold
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section ContinueSources
variable {Q B V K : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K] [NormedSpace ℝ K]

private abbrev schurContinueSourceModule (g : ℕ) :
    Module ℝ ((Q × (K →L[ℝ] K)) × (B × (Fin g → V))) := inferInstance

private theorem schurContinueInsert_smooth (q : Q) :
    ContDiff ℝ ∞ (fun x : B => ((q,ContinuousLinearMap.id ℝ K),(x,(0 : Fin 0 → V)))) :=
  contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)

private abbrev schurContinueSubspaceNorm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (U : Submodule ℝ Y) : NormedSpace ℝ U := inferInstance

private abbrev schurContinueSubspaceFinite {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (U : Submodule ℝ Y) :
    FiniteDimensional ℝ U := inferInstance

end ContinueSources

section MaterialPatchProofs
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance schurContBilinearGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance schurContBilinearSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance schurContOperatorGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance schurContOperatorSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)


variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "ContinueMarkKernel" => LinearMap.ker (ContinuousLinearMap.toLinearMap
  (MaterialKernelPatch.compression P (MaterialKernelPatch.center P)))

private local instance schurContinueKernelSpace : NormedSpace ℝ ↥(ContinueMarkKernel) :=
  schurContinueSubspaceNorm (Y := ↥P.domain) ContinueMarkKernel

private local instance schurContinueKernelFinite : FiniteDimensional ℝ ↥(ContinueMarkKernel) :=
  schurContinueSubspaceFinite (Y := ↥P.domain) ContinueMarkKernel

private local instance schurContinueAugmentedModule (g : ℕ) : Module ℝ (P.schurAugmentedSource g) :=
  schurContinueSourceModule (Q := Parameter) (K := ↥(ContinueMarkKernel)) (B := ChartSpace) (V := Cov) g

local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))
local notation "AtComp" src:arg inDom:arg immersion:arg =>
  MaterialKernelPatch.cubicCompression (b := b) (P := P) (Prod.fst (Prod.fst src))
    (MaterialKernelPatch.augmentedMark P src)
    (MaterialKernelPatch.within_support P
      (materialRawDecode (n := n) (Prod.fst (Prod.fst src)),Prod.fst (Prod.snd src))
      (And.left inDom)) immersion

attribute [local instance 2300] frameFamilyGroup frameFamilySpace
  frameTableGroup frameTableModule frameTableFinite

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 4096 in
/-- Identify the whole family with a pencil of ordinary operators in
the fixed dual coordinates of its central kernel. The two input
covectors and the ordered original stress frame are unchanged by this
reindexing. -/
theorem MaterialKernelPatch.augmented_direction_family {d₀ : ℕ} (x₀ : P.schurAugmentedSource d₀)
    (h₀ : x₀∈P.augmentedDomain d₀) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let s₀ := P.augmentedMark x₀
    let W₀ := Forms b P s₀
    let C₀ := AtComp x₀ h₀ imm
    let Y := CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
    ∃ A : P.schurAugmentedSource d₀ → Cov →L[ℝ] (Cov →L[ℝ] Y),
      ContDiffOn ℝ ∞ A (P.augmentedDomain d₀) ∧ A x₀=originalDirectionOperator W₀ C₀ ∧
      ∀ (x : P.schurAugmentedSource d₀) (hx : x∈P.augmentedDomain d₀),
        let s := P.augmentedMark x
        let C' := AtComp x hx imm
        let e := P.augmentedKernelEquiv b x hx imm
        let e₀ := P.augmentedKernelEquiv b x₀ h₀ imm
        ∀ u : Cov,(A x u).ker=rightAt (Forms b P s) C' u ∧
          ∀ (v : Cov) (Q : C₀.ker),(cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)).symm (A x u v) Q=
            pencilAt (Forms b P s) C' u v (e (e₀.symm Q)) := by
  intro s₀ W₀ C₀ Y
  let hs := P.within_support (materialRawDecode (n := n) x₀.1.1,x₀.2.1) h₀.1
  let e₀ := P.augmentedKernelEquiv b x₀ h₀ imm
  let χ := P.augmentedSchurReadout b x₀ h₀ imm
  let J := cubicKernelCoordinatesEquiv (C₀.ker →ₗ[ℝ] W₀)
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)
  let embed (x : P.schurAugmentedSource d₀) := P.movingSchurEmbedding b s₀ hs (P.augmentedMark x)
  let rep (x : P.schurAugmentedSource d₀) : C₀.ker →ₗ[ℝ] W₀ := J.symm (χ x).2.1
  let T (x : P.schurAugmentedSource d₀) := (embed x).comp (rep x)
  let A (x : P.schurAugmentedSource d₀) : Cov →L[ℝ] (Cov →L[ℝ] Y) :=
    frameDirectionReader (X := Cov) (K := C₀.ker) (cubicKernelCoordinatesEquiv (C₀.ker →ₗ[ℝ] LinearMap.BilinForm ℝ Cov) (T x))
  have read (x : P.schurAugmentedSource d₀) (u v : Cov) : A x u v=enc (((T x).flip u).flip v) :=
    frameDirectionReader_apply (X := Cov) (K := C₀.ker) (T x) u v
  have smooth : ContDiffOn ℝ ∞ A (P.augmentedDomain d₀) :=
    smoothDirectionTable (Z := P.schurAugmentedSource d₀) (X := Cov) W₀ C₀
      (P.movingSchurEmbedding b s₀ hs) χ (P.augmentedDomain d₀)
      (P.augmentedDomain_open d₀) (P.augmentedSchurReadout_regular b x₀ h₀ imm).1
      (fun x hx => P.movingSchurEmbedding_smooth b s₀ hs hf hflag hsite (P.augmentedMark x)
        (P.within_support (materialRawDecode (n := n) x.1.1,x.2.1) hx.1))
  have baseRep : rep x₀ = C₀.ker.subtype := by
    have h : (χ x₀).2.1 = J C₀.ker.subtype :=
      congrArg Prod.fst (congrArg Prod.snd (P.augmentedSchurReadout_center b x₀ h₀ imm))
    exact (congrArg J.symm h).trans (J.symm_apply_apply _)
  have baseT : T x₀ = W₀.subtype.comp C₀.ker.subtype :=
    congrArg₂ (fun (L : W₀ →ₗ[ℝ] LinearMap.BilinForm ℝ Cov) (R : C₀.ker →ₗ[ℝ] W₀) => L.comp R)
      (P.movingSchurEmbedding_center b s₀ hs) baseRep
  have center : A x₀ = originalDirectionOperator W₀ C₀ :=
    sameFrameOperator (X := Cov) (K := ↥C₀.ker) (A x₀) (originalDirectionOperator W₀ C₀)
      baseT (read x₀) (originalDirectionOperator_apply W₀ C₀)
  refine ⟨A,smooth,center,?_⟩
  intro x hx s C' e e₀' u
  have col : (Forms b P s).subtype.comp ((P.augmentedGaugeFrame b x hx).comp e₀.symm.toLinearMap)=T x :=
    P.augmentedSchurReadout_column b x₀ h₀ imm x hx
  exact columnKernel (X := Cov) (A := ↥C₀.ker) (B := ↥C'.ker) (E := Y)
    enc (fun Q => e (e₀.symm Q)) (e.surjective.comp e₀.symm.surjective)
    (A x u) u (T x) (kernelForm (Forms b P s) C') (read x u)
    (fun Q => DFunLike.congr_fun col Q)

private def MaterialKernelPatch.fixedRotationMark (q : Parameter) (v : ChartSpace) : P.schurAugmentedSource 0 :=
  ((q,ContinuousLinearMap.id ℝ _),(v,0))

private theorem MaterialKernelPatch.fixedRotationMark_in (q : Parameter) (v : ChartSpace) (h : (q,v)∈P.rawSource) :
    P.fixedRotationMark q v∈P.augmentedDomain 0 :=
  ⟨h,⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
/-- Preserve the elected raw rotation while the material mark moves.
The velocity at each new material point is read from that same raw
rotation. Every continued right direction is a member of the true
compressed right kernel there. -/
theorem MaterialKernelPatch.continue_regular_groups_on_material
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let s (x : ChartSpace) := (x,(P.rawRead (q,x)).2)
    let C₀ := P.cubicCompression b q (s a) (P.within_support (materialRawDecode (n := n) q,a) ha) imm
    let W₀ := Forms b P (s a)
    finrank ℝ C₀.ker=finrank ℝ Cov →
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov)
      (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (s a)) pivot (P.cubicBeta (s a)) (P.cubicMask (s a)) n)
      (guard : Fin (n/(17*96)) → Set (ChartSpace × Cov)),
      (∀ j,IsOpen (guard j)) → (∀ j,(a,(F.mark j).u)∈guard j) →
      ∃ (V : Set ChartSpace) (u : Fin (n/(17*96)) → ChartSpace → Cov)
        (right : Fin (n/(17*96)) → ChartSpace → Fin 2 → Cov),
        IsOpen V ∧ a∈V ∧ (∀ x∈V,(q,x)∈P.rawSource) ∧
        ∀ j,u j a=(F.mark j).u ∧ (∀ i,right j a i=((F.mark j).rightPair i).val) ∧
          ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun x => right j x i) V) ∧
          ∀ (x : ChartSpace) (hx : x∈V), (x,u j x)∈guard j ∧ u j x∈plane ∧ pivot.read (u j x)=1 ∧
            ∃ h : (q,x)∈P.rawSource,
              let C' := P.cubicCompression b q (s x) (P.within_support (materialRawDecode (n := n) q,x) h) imm
              finrank ℝ (rightAt (Forms b P (s x)) C' (u j x))=96 ∧
                ∀ i,right j x i∈rightAt (Forms b P (s x)) C' (u j x) := by
  intro s C₀ W₀ square onto τ sign plane pivot F guard op center
  let inc := P.fixedRotationMark q
  have here := P.fixedRotationMark_in q a ha
  refine Exists.elim (P.augmented_direction_family b (d₀ := 0) (inc a) here imm hf hflag hsite) ?_
  intro A cert
  let U := {v : ChartSpace | (q,v)∈P.rawSource}
  have openU : IsOpen U := P.raw_submersion.1.preimage (continuous_const.prodMk continuous_id)
  have sm : ContDiff ℝ ∞ inc :=
    schurContinueInsert_smooth (Q := Parameter) (B := ChartSpace) (K := ↥(ContinueMarkKernel)) (V := Cov) q
  have maps : MapsTo inc U (P.augmentedDomain 0) := fun v hv => P.fixedRotationMark_in q v hv
  have sA : ContDiffOn ℝ ∞ (A ∘ inc) U := cert.1.comp sm.contDiffOn maps
  exact continueInActualKernels W₀ C₀ F square (A ∘ inc) a U openU ha sA cert.2.1 guard op center
    (fun x h u => rightAt (Forms b P (s x))
      (P.cubicCompression b q (s x) (P.within_support (materialRawDecode (n := n) q,x) h) imm) u)
    (fun x h u => (cert.2.2 (inc x) (P.fixedRotationMark_in q x h) u).1)

end MaterialPatchProofs

#print axioms MaterialKernelPatch.augmented_direction_family
#print axioms MaterialKernelPatch.continue_regular_groups_on_material

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
