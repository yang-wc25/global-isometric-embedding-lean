import CriticalEmbedding.Coefficients.NativeFixedValueDirectionField
import CriticalEmbedding.Coefficients.NativeSignedMarkNeighborhood
import CriticalEmbedding.Coefficients.NativeOriginalStressFrame

/-! Continue all signed Schur groups over the actual rotation, material
mark and tested stress. Choosing the lifts on operator space makes every
group coordinate constant along each fixed zeroth-reading fiber. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

private theorem pullOperatorSelection {Z O K X J : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup O] [NormedSpace ℝ O]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Z → O) (z : Z) (U : Set Z) (op : IsOpen U) (hz : z∈U)
    (sm : ContDiffOn ℝ ∞ A U) {o : O} (atCenter : A z=o) (k : K)
    (u₀ : J → X) (r₀ : J → Fin 2 → X) (l₀ : J → Fin 96 → K)
    (good : O → K → (J → X) → (J → Fin 2 → X) → (J → Fin 96 → K) → Prop)
    (data : ∃ (V : Set (O×K)) (u : J → O×K → X) (r : J → O×K → Fin 2 → X)
      (l : J → O×K → Fin 96 → K),IsOpen V ∧ (o,k)∈V ∧ V⊆univ×ˢuniv ∧
      (∀ j,u j (o,k)=u₀ j ∧ (∀ i,r j (o,k) i=r₀ j i) ∧ ∀ i,l j (o,k) i=l₀ j i) ∧
      (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
        ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
      ∀ w∈V,good w.1 w.2 (fun j => u j w) (fun j => r j w) (fun j => l j w)) :
    let c := (z,k)
    ∃ (V : Set (Z×K)) (u : J → Z×K → X) (r : J → Z×K → Fin 2 → X)
      (l : J → Z×K → Fin 96 → K),IsOpen V ∧ c∈V ∧ V⊆U×ˢuniv ∧
      (∀ y∈U,∀ y'∈U,A y=A y' → ∀ v,
        ((y,v)∈V ↔ (y',v)∈V) ∧ ∀ j,u j (y,v)=u j (y',v) ∧ r j (y,v)=r j (y',v) ∧ l j (y,v)=l j (y',v)) ∧
      (∀ j,u j c=u₀ j ∧ (∀ i,r j c i=r₀ j i) ∧ ∀ i,l j c i=l₀ j i) ∧
      (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
        ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
      ∀ w∈V,good (A w.1) w.2 (fun j => u j w) (fun j => r j w) (fun j => l j w) := by
  intro c
  obtain ⟨V,u,r,l,openV,base,_,init,ss,groups⟩ := data
  let read (w : Z × K) := (A w.1,w.2)
  let domain : Set (Z × K) := U ×ˢ univ
  have openD : IsOpen domain := op.prod isOpen_univ
  have smRead : ContDiffOn ℝ ∞ read domain :=
    (sm.comp contDiffOn_fst (fun _ h => h.1)).prodMk contDiffOn_snd
  let N := domain ∩ read ⁻¹' V
  have openN : IsOpen N := smRead.continuousOn.isOpen_inter_preimage openD openV
  have middle : read c = (o,k) := Prod.ext atCenter rfl
  have hcenter : c∈N := ⟨⟨hz,mem_univ _⟩,(congrArg (fun p => p ∈ V) middle).mpr base⟩
  refine ⟨N, fun j => u j ∘ read, fun j => r j ∘ read, fun j => l j ∘ read,
    openN,hcenter,inter_subset_left,?_,?_,?_,?_⟩
  · intro y hy y' hy' eq v
    have same : read (y,v)=read (y',v) := Prod.ext eq rfl
    exact ⟨⟨fun h => ⟨⟨hy',mem_univ _⟩,(congrArg (fun p => p ∈ V) same).mp h.2⟩,
      fun h => ⟨⟨hy,mem_univ _⟩,(congrArg (fun p => p ∈ V) same).mpr h.2⟩⟩,
      fun j => ⟨congrArg (u j) same,congrArg (r j) same,congrArg (l j) same⟩⟩
  · intro j
    simpa only [Function.comp_apply,middle] using init j
  · intro j
    have smN := smRead.mono (show N ⊆ domain from inter_subset_left)
    have maps : MapsTo read N V := fun _ hw => hw.2
    exact ⟨(ss j).1.comp smN maps,fun i => ((ss j).2.1 i).comp smN maps,
      fun i => ((ss j).2.2 i).comp smN maps⟩
  · exact fun w hw => groups (read w) hw.2


attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev rawOperatorGroup {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance

private abbrev rawOperatorSpace {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

attribute [local instance 2300] rawOperatorGroup rawOperatorSpace

section RawTransfer
variable {X K J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
local notation "Out" => CubicKernelCoordinates (Module.Dual ℝ K)
local notation "Coord" => CubicKernelCoordinates K
local notation "decode" => (cubicKernelCoordinatesEquiv K).symm

private def rawPencilRows (sign : ℝ) (plane : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ)
    (T : X →L[ℝ] X →L[ℝ] Out) (v : Coord)
    (u : J → X) (r : J → Fin 2 → X) (l : J → Fin 96 → Coord) : Prop :=
  LinearIndependent ℝ (fun i : J × Fin 96 => l i.1 i.2) ∧
    ∀ j,u j ∈ plane ∧ pivot.read (u j) = 1 ∧
      0 < sign * (cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm (T (u j) (u j)) (decode v) ∧
      finrank ℝ (T (u j)).ker = 96 ∧ (∀ i,r j i ∈ (T (u j)).ker) ∧
      ∃ b : Basis (Fin 96) ℝ (signedLeftReading (K := K) (T (u j))).ker,
        ∀ i,(b i : K) = decode (l j i)

end RawTransfer

section RawSelection
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance selectionFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)
variable {hC : Surjective C} {τ : C.ker} {sign : ℝ} {«D» P : Submodule ℝ X} {pivot : CubicWitnessPivot X ℝ}
  {β : J → X} {mask : J → ℝ} {n : ℕ}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "KCoord" => CubicKernelCoordinates C.ker
local notation "Kenc" => cubicKernelCoordinatesEquiv C.ker
local notation "DualEnc" => cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)
local notation "G" => Fin (n/(17*96))
local notation "Op" => originalDirectionOperator W C

private theorem selectOnRawPencil
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X) (A : Z → X →L[ℝ] (X →L[ℝ] Y))
    (z : Z) (U : Set Z) (op : IsOpen U) (hz : z∈U)
    (sm : ContDiffOn ℝ ∞ A U) (atCenter : A z=Op) :
    let c := (z,Kenc τ)
    ∃ (V : Set (Z×KCoord)) (u : G → Z×KCoord → X) (r : G → Z×KCoord → Fin 2 → X)
      (l : G → Z×KCoord → Fin 96 → KCoord),IsOpen V ∧ c∈V ∧ V⊆U×ˢuniv ∧
      (∀ y∈U,∀ y'∈U,A y=A y' → ∀ v,
        ((y,v)∈V ↔ (y',v)∈V) ∧ ∀ j,u j (y,v)=u j (y',v) ∧ r j (y,v)=r j (y',v) ∧ l j (y,v)=l j (y',v)) ∧
      (∀ j,u j c=(F.mark j).u ∧ (∀ i,r j c i=((F.mark j).rightPair i).val) ∧
        ∀ i,l j c i=Kenc ((F.mark j).leftVector i)) ∧
      (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
        ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
      ∀ w∈V,rawPencilRows (K := ↥C.ker) sign «D» pivot (A w.1) w.2
        (fun j => u j w) (fun j => r j w) (fun j => l j w) := by
  let OpSpace := X →L[ℝ] (X →L[ℝ] Y)
  have data := RegularSignedGroupFamily.signed_neighborhood (W := W) (C := C)
    (Z := OpSpace) F square id Op univ isOpen_univ (mem_univ _) contDiffOn_id rfl
  exact pullOperatorSelection (J := G) A z U op hz sm atCenter (Kenc τ)
    (fun j => (F.mark j).u) (fun j i => ((F.mark j).rightPair i).val)
    (fun j i => Kenc ((F.mark j).leftVector i))
    (rawPencilRows (K := ↥C.ker) sign «D» pivot) data

end RawSelection

section RawLeft
variable {A B «ι» : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

private theorem rawLeftBasis (e : A ≃ₗ[ℝ] B) (L : Submodule ℝ A) (R : Submodule ℝ B)
    (b : Basis «ι» ℝ L) (members : ∀ x,x∈L ↔ e x∈R) :
    ∃ c : Basis «ι» ℝ R,∀ i,(c i:B)=e (b i:A) := by
  have hit : L.map e.toLinearMap=R := by
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    constructor
    · rintro ⟨y,hy,eq⟩
      have same : y = x := e.injective eq
      exact (members x).mp (same ▸ hy)
    · intro h
      exact ⟨x,(members x).mpr h,rfl⟩
  let F := (L.equivMapOfInjective e.toLinearMap e.injective).trans (LinearEquiv.ofEq _ _ hit)
  refine ⟨b.map F,?_⟩
  intro i
  rw [Module.Basis.map_apply] <;> rfl

private theorem rawRowTransfer {X : Type*} [AddCommGroup X] [Module ℝ X]
    (e : A ≃ₗ[ℝ] B) (L : A →ₗ[ℝ] Module.Dual ℝ X) (R : B →ₗ[ℝ] Module.Dual ℝ X)
    (u : X) (q : A) (s t : ℝ) (l : Fin 96 → A)
    (ev : ∀ v Q, L Q v = R (e Q) v) (sq : R (e q) u = t)
    (positive : 0 < s * L q u) (b : Basis (Fin 96) ℝ L.ker)
    (repr : ∀ i, (b i : A) = l i) :
    0 < s * t ∧ ∃ c : Basis (Fin 96) ℝ R.ker, ∀ i, (c i : B) = e (l i) := by
  have mem (Q : A) : Q ∈ L.ker ↔ e Q ∈ R.ker := by
    change L Q = 0 ↔ R (e Q) = 0
    rw [show L Q = R (e Q) from LinearMap.ext fun v => ev v Q]
  obtain ⟨c,hc⟩ := rawLeftBasis e L.ker R.ker b mem
  exact ⟨(congrArg (fun a : ℝ => 0 < s * a) ((ev u q).trans sq)).mp positive,
    c,fun i => (hc i).trans (congrArg e (repr i))⟩

end RawLeft

section RawTransport
variable {X K J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
local notation "Out" => CubicKernelCoordinates (Module.Dual ℝ K)
local notation "Coord" => CubicKernelCoordinates K
local notation "decode" => (cubicKernelCoordinatesEquiv K).symm

-- Transfer all rows before specializing either stress space to a bundle fiber.
private theorem rawTransportRows {B N : Type*} [AddCommGroup B] [Module ℝ B]
    [AddCommGroup N] [Module ℝ N] (e : K ≃ₗ[ℝ] B) (native : B ≃ₗ[ℝ] N)
    (left : X → B →ₗ[ℝ] Module.Dual ℝ X) (right : X → Submodule ℝ X)
    (sq : X → ℝ) (T : X →L[ℝ] X →L[ℝ] Out) (v : Coord)
    (sign : ℝ) (plane : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ)
    (u : J → X) (r : J → Fin 2 → X) (l : J → Fin 96 → Coord)
    (actual : ∀ x, (T x).ker = right x ∧
      ∀ y Q,(cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm (T x y) Q = left x (e Q) y)
    (diag : ∀ x,left x (e (decode v)) x = sq x)
    (rows : rawPencilRows (K := K) sign plane pivot T v u r l) :
    LinearIndependent ℝ (fun i : J × Fin 96 => native (e (decode (l i.1 i.2)))) ∧
      ∀ j,u j ∈ plane ∧ pivot.read (u j) = 1 ∧ 0 < sign * sq (u j) ∧
        finrank ℝ (right (u j)) = 96 ∧ (∀ i,r j i ∈ right (u j)) ∧
        ∃ b : Basis (Fin 96) ℝ (left (u j)).ker,∀ i,(b i : B) = e (decode (l j i)) := by
  obtain ⟨ind,allRows⟩ := rows
  let fwd := (decode).trans (e.trans native)
  refine ⟨ind.map' fwd.toLinearMap (LinearMap.ker_eq_bot.mpr fwd.injective),?_⟩
  intro j
  obtain ⟨inPlane,unit,positive,corank,mem,basis,repr⟩ := allRows j
  obtain ⟨kerEq,eval⟩ := actual (u j)
  have tr := rawRowTransfer e (signedLeftReading (K := K) (T (u j))) (left (u j))
    (u j) (decode v) sign (sq (u j)) (fun i => decode (l j i)) eval (diag (u j)) positive basis repr
  refine ⟨inPlane,unit,tr.1,?_,?_,tr.2⟩
  · rw [←kerEq]
    exact corank
  · rw [←kerEq]
    exact mem

end RawTransport

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance varyingGroupFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

/-- Exact invariance of the numerical group data at equal zeroth
material readings. The stress coefficient is held fixed in the
original ordered frame. The admissible window has the same invariance
relative to the elected raw chart. -/
def MaterialKernelPatch.fixedValueGroupData {K : Type*} (U : Set ((Parameter×ChartSpace)×K))
    (u : G → (Parameter×ChartSpace)×K → Cov) (r : G → (Parameter×ChartSpace)×K → Fin 2 → Cov)
    (l : G → (Parameter×ChartSpace)×K → Fin 96 → K) : Prop :=
  ∀ p p' x,(p,x)∈P.rawSource → (p',x)∈P.rawSource →
    (∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0 =
      materialPairRead z (f := f) ord radius B (μ x) p' i 0) →
    ∀ v,let c := ((p,x),v); let c' := ((p',x),v)
        (c∈U ↔ c'∈U) ∧ ∀ j,u j c=u j c' ∧ r j c=r j c' ∧ l j c=l j c'

/-- The conclusions concern the true compressed kernel at the new
rotation, including its entire ordered left basis. -/
def MaterialKernelPatch.rawSchurGroupAt (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) : Prop :=
  let s := MarkAt p x
  let k := sprayMark ord (μ x)
  let C' := AtCompression p x hx imm
  let W' := Forms b P s
  let e := P.varyingStressEquiv b q a ha p x hx imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let native := P.intrinsicStressAtMark b p x hx imm
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
  LinearIndependent ℝ (fun i : G×Fin 96 => native (e (enc.symm (l i.1 i.2)))) ∧
    (∀ Q v₁ v₂,pencilAt W' C' v₁ v₂ Q=HeldPencil.bilinear
      (Stress.referenceNormalSprayStressQuadratic IM M k.1) (native Q).val (cot v₁) (cot v₂)) ∧
    ∀ j,u j∈plane ∧ pivot.read (u j)=1 ∧
      0<sign*originalSquare (I := IM) k.1 (cot (u j)) (native (e (enc.symm v))).val ∧
      finrank ℝ (rightAt W' C' (u j))=96 ∧ (∀ i,r j i∈rightAt W' C' (u j)) ∧
      ∃ basis : Basis (Fin 96) ℝ (leftAt W' C' (u j)),∀ i,(basis i:C'.ker)=e (enc.symm (l j i))

-- Only the polarization identity involves the physical tensor and the chart.
private theorem MaterialKernelPatch.rawIntrinsicPolar
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) :
    let s := MarkAt p x
    let k := sprayMark ord (μ x)
    let C' := AtCompression p x hx imm
    let W' := Forms b P s
    let native := P.intrinsicStressAtMark b p x hx imm
    let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
    ∀ Q u v,pencilAt W' C' u v Q=HeldPencil.bilinear
      (Stress.referenceNormalSprayStressQuadratic IM M k.1) (native Q).val (cot u) (cot v) := by
  intro s k C' W' native cot Q u v
  let σ := Stress.referenceNormalSprayStressQuadratic IM M k.1
  exact (P.toOriginalForm_apply b s
    (P.within_support (materialRawDecode (n := n) p,x) hx) Q.val u v).trans
    (congrArg (fun t => HeldPencil.bilinear σ t (cot u) (cot v))
      (P.nativeStressAtMark_eq_tensor b p x hx imm Q).symm)

private theorem MaterialKernelPatch.rawSchurFromRows
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) :
    let C₀ := AtCompression q a ha imm
    let C' := AtCompression p x hx imm
    let W' := Forms b P (MarkAt p x)
    let e := P.varyingStressEquiv b q a ha p x hx imm
    ∀ (T : Cov →L[ℝ] Cov →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C₀.ker))
      (v : CubicKernelCoordinates C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov)
      (pivot : CubicWitnessPivot Cov ℝ) (u : G → Cov) (r : G → Fin 2 → Cov)
      (l : G → Fin 96 → CubicKernelCoordinates C₀.ker),
      (∀ t,(T t).ker=rightAt W' C' t ∧
        ∀ y Q,(cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)).symm (T t y) Q =
          pencilAt W' C' t y (e Q)) →
      rawPencilRows (K := ↥C₀.ker) sign plane pivot T v u r l →
      P.rawSchurGroupAt b q a ha p x hx imm v sign plane pivot u r l := by
  intro C₀ C' W' e T v sign plane pivot u r l actual rows
  unfold MaterialKernelPatch.rawSchurGroupAt
  intro s k _ _ _ enc native cot
  let σ := Stress.referenceNormalSprayStressQuadratic IM M k.1
  let Q := e (enc.symm v)
  have polar := P.rawIntrinsicPolar b p x hx imm
  have tr := rawTransportRows e native (fun t => (kernelForm W' C').flip t)
    (rightAt W' C') (fun t => σ (native Q).val (cot t)) T v sign plane pivot u r l actual
    (fun t => (polar Q t t).trans (HeldPencil.bilinear_diagonal σ (native Q).val (cot t))) rows
  exact ⟨tr.1,polar,tr.2⟩

/-- The implicit-function selection is made on the space of pencil
operators before composition with the actual raw and material map.
This gives equality along zeroth-value fibers of every continued row,
without prescribing any first derivative of the rotation. -/
theorem MaterialKernelPatch.raw_signed_group_window
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let enc := cubicKernelCoordinatesEquiv C₀.ker
    let W₀ := Forms b P (MarkAt q a)
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) pivot
        (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n),
      let center : Zraw C₀ := ((q,a),enc τ)
      ∃ (U : Set (Zraw C₀)) (u : G → Zraw C₀ → Cov) (r : G → Zraw C₀ → Fin 2 → Cov)
        (l : G → Zraw C₀ → Fin 96 → CubicKernelCoordinates C₀.ker),
        IsOpen U ∧ center∈U ∧ P.fixedValueGroupData U u r l ∧
          (∀ j,u j center=(F.mark j).u ∧ (∀ i,r j center i=((F.mark j).rightPair i).val) ∧
            ∀ i,l j center i=enc ((F.mark j).leftVector i)) ∧
          (∀ j,ContDiffOn ℝ ∞ (u j) U ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) U) ∧
            ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) U) ∧
          ∀ w∈U,∃ hx : w.1∈P.rawSource,P.rawSchurGroupAt b q a ha w.1.1 w.1.2 hx imm w.2
            sign plane pivot (fun j => u j w) (fun j => r j w) (fun j => l j w) := by
  intro C₀ enc W₀ onto τ sign plane pivot F center
  let first : G := ⟨0,Nat.div_pos room (by decide)⟩
  have square := RegularSignedGroupFamily.square_at_group (W := W₀) (C := C₀) F first
  refine Exists.elim (P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite) ?_
  intro A spec
  have actual := spec.2.2.1
  have fixed := spec.2.2.2
  have selected :=
    selectOnRawPencil W₀ C₀ F square A (q,a) P.rawSource P.raw_submersion.1 ha spec.1 spec.2.1
  refine Exists.elim selected ?_
  intro U hU
  refine Exists.elim hU ?_
  intro u hu
  refine Exists.elim hu ?_
  intro r hr
  refine Exists.elim hr ?_
  intro l sel
  have hsub := sel.2.2.1
  have fiber := sel.2.2.2.1
  have groups := sel.2.2.2.2.2.2
  refine ⟨U,u,r,l,sel.1,sel.2.1,?_,sel.2.2.2.2.1,sel.2.2.2.2.2.1,?_⟩
  · exact fun p p' x hp hp' same v => fiber (p,x) hp (p',x) hp' (fixed p p' x hp hp' same) v
  · intro w hw
    have hx : w.1∈P.rawSource := (hsub hw).1
    exact ⟨hx,P.rawSchurFromRows b q a ha w.1.1 w.1.2 hx imm (A w.1) w.2 sign plane pivot
      (fun j => u j w) (fun j => r j w) (fun j => l j w)
      (actual w.1.1 w.1.2 hx) (groups w hw)⟩

end MaterialPatchProofs

#print axioms MaterialKernelPatch.raw_signed_group_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
