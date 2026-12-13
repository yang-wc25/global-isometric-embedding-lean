import CriticalEmbedding.Coefficients.NativeSignedMarkNeighborhood
import CriticalEmbedding.Coefficients.NativeMaterialSchurContinuation
import CriticalEmbedding.Coefficients.NativeElectedKernelPencil

/-! Continuity of the complete elected left bases and of both signs
in the physical mark and the tested stress. All compressed operators
are those of the fixed rotation in the elected material chart. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section BasisTransfer

variable {A B «ι» : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

theorem basis_of_left_equivalence (e : A ≃ₗ[ℝ] B) (L : Submodule ℝ A) (R : Submodule ℝ B)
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

private theorem materialNeighborhoodTransfer {X : Type*} [AddCommGroup X] [Module ℝ X]
    (e : A ≃ₗ[ℝ] B) (L : A →ₗ[ℝ] Module.Dual ℝ X) (R : B →ₗ[ℝ] Module.Dual ℝ X)
    (u : X) (q : A) (s t : ℝ) (l : Fin 96 → A)
    (ev : ∀ v Q, L Q v = R (e Q) v) (sq : R (e q) u = t)
    (positive : 0 < s * L q u) (b : Basis (Fin 96) ℝ L.ker)
    (repr : ∀ i, (b i : A) = l i) :
    0 < s * t ∧ ∃ c : Basis (Fin 96) ℝ R.ker, ∀ i, (c i : B) = e (l i) := by
  have mem (Q : A) : Q ∈ L.ker ↔ e Q ∈ R.ker := by
    change L Q = 0 ↔ R (e Q) = 0
    rw [show L Q = R (e Q) from LinearMap.ext fun v => ev v Q]
  obtain ⟨c,hc⟩ := basis_of_left_equivalence e L.ker R.ker b mem
  exact ⟨(congrArg (fun a : ℝ => 0 < s * a) ((ev u q).trans sq)).mp positive,
    c,fun i => (hc i).trans (congrArg e (repr i))⟩

end BasisTransfer

section NeighborhoodSources
variable {Q B V K : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K] [NormedSpace ℝ K]

private abbrev neighborhoodSourceModule (g : ℕ) :
    Module ℝ ((Q × (K →L[ℝ] K)) × (B × (Fin g → V))) := inferInstance

private theorem neighborhoodInsert_smooth (q : Q) :
    ContDiff ℝ ∞ (fun x : B => ((q,ContinuousLinearMap.id ℝ K),(x,(0 : Fin 0 → V)))) :=
  contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)

private abbrev neighborhoodSubspaceNorm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (U : Submodule ℝ Y) : NormedSpace ℝ U := inferInstance

private abbrev neighborhoodSubspaceFinite {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (U : Submodule ℝ Y) :
    FiniteDimensional ℝ U := inferInstance

end NeighborhoodSources


-- Use the same nested operator instances as augmented_direction_family.
-- Resolve them while the domain and range are still abstract.
private abbrev neighborhoodFrameGroup {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance

private abbrev neighborhoodFrameSpace {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

section SelectedDirections
attribute [local instance 2300] neighborhoodFrameGroup neighborhoodFrameSpace

private theorem neighborhoodPullback {Z B X Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : B → X →L[ℝ] X →L[ℝ] Y) (inc : Z → B) (U : Set Z) (domain : Set B)
    (smooth : ContDiffOn ℝ ∞ A domain) (sm : ContDiff ℝ ∞ inc) (maps : MapsTo inc U domain) :
    ContDiffOn ℝ ∞ (A ∘ inc) U :=
  smooth.comp sm.contDiffOn maps

section SelectedRows
variable {X K J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
local notation "Out" => CubicKernelCoordinates (Module.Dual ℝ K)
local notation "Coord" => CubicKernelCoordinates K
local notation "decode" => (cubicKernelCoordinatesEquiv K).symm

private def selectedPencilRows (sign : ℝ) (plane : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ)
    (T : X →L[ℝ] X →L[ℝ] Out) (v : Coord)
    (u : J → X) (r : J → Fin 2 → X) (l : J → Fin 96 → Coord) : Prop :=
  LinearIndependent ℝ (fun i : J × Fin 96 => l i.1 i.2) ∧
    ∀ j,u j ∈ plane ∧ pivot.read (u j) = 1 ∧
      0 < sign * (cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm (T (u j) (u j)) (decode v) ∧
      finrank ℝ (T (u j)).ker = 96 ∧ (∀ i,r j i ∈ (T (u j)).ker) ∧
      ∃ b : Basis (Fin 96) ℝ (signedLeftReading (K := K) (T (u j))).ker,
        ∀ i,(b i : K) = decode (l j i)

end SelectedRows

section SelectedTransport
variable {X K J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
local notation "Out" => CubicKernelCoordinates (Module.Dual ℝ K)
local notation "Coord" => CubicKernelCoordinates K
local notation "decode" => (cubicKernelCoordinatesEquiv K).symm

-- Transfer all rows before specializing either stress space to a bundle fiber.
private theorem transferNeighborhoodFamily {B N : Type*} [AddCommGroup B] [Module ℝ B]
    [AddCommGroup N] [Module ℝ N] (e : K ≃ₗ[ℝ] B) (native : B ≃ₗ[ℝ] N)
    (left : X → B →ₗ[ℝ] Module.Dual ℝ X) (right : X → Submodule ℝ X)
    (sq : X → ℝ) (T : X →L[ℝ] X →L[ℝ] Out) (v : Coord)
    (sign : ℝ) (plane : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ)
    (u : J → X) (r : J → Fin 2 → X) (l : J → Fin 96 → Coord)
    (actual : ∀ x, (T x).ker = right x ∧
      ∀ y Q,(cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm (T x y) Q = left x (e Q) y)
    (diag : ∀ x,left x (e (decode v)) x = sq x)
    (rows : selectedPencilRows (K := K) sign plane pivot T v u r l) :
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
  have tr := materialNeighborhoodTransfer e (signedLeftReading (K := K) (T (u j))) (left (u j))
    (u j) (decode v) sign (sq (u j)) (fun i => decode (l j i)) eval (diag (u j)) positive basis repr
  refine ⟨inPlane,unit,tr.1,?_,?_,tr.2⟩
  · rw [←kerEq]
    exact corank
  · rw [←kerEq]
    exact mem

end SelectedTransport

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance neighborhoodFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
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

private theorem selectedAlongSource
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (room : 17*96≤n) (A : Z → X →L[ℝ] (X →L[ℝ] Y))
    (z : Z) (U : Set Z) (op : IsOpen U) (hz : z∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (atCenter : A z=Op) :
    let c := (z,Kenc τ)
    ∃ (V : Set (Z×KCoord)) (u : G → Z×KCoord → X) (r : G → Z×KCoord → Fin 2 → X)
      (l : G → Z×KCoord → Fin 96 → KCoord),IsOpen V ∧ c∈V ∧ V⊆U×ˢuniv ∧
      (∀ j,u j c=(F.mark j).u ∧ (∀ i,r j c i=((F.mark j).rightPair i).val) ∧
        ∀ i,l j c i=Kenc ((F.mark j).leftVector i)) ∧
      (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
        ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
      ∀ w∈V,selectedPencilRows (K := ↥C.ker) sign «D» pivot (A w.1) w.2
        (fun j => u j w) (fun j => r j w) (fun j => l j w) := by
  let first : G := ⟨0,Nat.div_pos room (by decide)⟩
  have sq := RegularSignedGroupFamily.square_at_group (W := W) (C := C) F first
  exact RegularSignedGroupFamily.signed_neighborhood (W := W) (C := C) F sq
    A z U op hz smooth atCenter

/-- Transport nonvanishing once, before eliminating the family. The
choice of the plane and pivot stays inside the quantifier on the sign. -/
private theorem liftSelectedFiber {K V A J : Type*} [AddCommMonoid K] [Module ℝ K]
    [AddCommMonoid V] [Module ℝ V] {onto : Prop}
    (T : K ≃ₗ[ℝ] V) (size : A → Prop)
    (Family : onto → K → ℝ → A → J → Type*)
    (test : ∀ h k sign plane j, Family h k sign plane j → Prop)
    (fiber : ∃ h,∀ k : K,k≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ plane j,size plane ∧ Nonempty (Family h k sign plane j))
    (supply : ∀ h k sign plane j F,test h k sign plane j F) :
    ∀ v : V,v≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ h plane j,size plane ∧ ∃ F,test h (T.symm v) sign plane j F := by
  intro v hv sign hs
  have nz : T.symm v ≠ 0 := fun h => hv (T.symm.injective (h.trans (map_zero T.symm).symm))
  obtain ⟨h,all⟩ := fiber
  obtain ⟨plane,j,dim,⟨F⟩⟩ := all (T.symm v) nz sign hs
  exact ⟨h,plane,j,dim,F,supply h _ sign plane j F⟩

/-- The directions and both bases are evaluated only after selecting the
common neighborhood. The readout may depend on the local physical chart. -/
private def selectedFamilyWindow
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (z : Z) (test : Z → KCoord → (G → X) → (G → Fin 2 → X) →
      (G → Fin 96 → KCoord) → Prop) : Prop :=
    let c := (z,Kenc τ)
    ∃ (V : Set (Z×KCoord)) (u : G → Z×KCoord → X) (r : G → Z×KCoord → Fin 2 → X)
      (l : G → Z×KCoord → Fin 96 → KCoord),IsOpen V ∧ c∈V ∧
      (∀ j,u j c=(F.mark j).u ∧ (∀ i,r j c i=((F.mark j).rightPair i).val) ∧
        ∀ i,l j c i=Kenc ((F.mark j).leftVector i)) ∧
      (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
        ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
      ∀ w∈V,test w.1 w.2 (fun j => u j w) (fun j => r j w) (fun j => l j w)

private theorem selectedFamilyPush
    (F : RegularSignedGroupFamily W C hC τ sign «D» P pivot β mask n)
    (room : 17*96≤n) (A : Z → X →L[ℝ] (X →L[ℝ] Y))
    (z : Z) (U : Set Z) (op : IsOpen U) (hz : z∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (atCenter : A z=Op)
    {test : Z → KCoord → (G → X) → (G → Fin 2 → X) → (G → Fin 96 → KCoord) → Prop}
    (evaluate : ∀ x∈U,∀ v u r l,selectedPencilRows (K := ↥C.ker) sign «D» pivot
      (A x) v u r l → test x v u r l) :
    selectedFamilyWindow W C F z test := by
  obtain ⟨V,u,r,l,opened,center,inside,starts,regular,atRow⟩ :=
    selectedAlongSource W C F room A z U op hz smooth atCenter
  refine ⟨V,u,r,l,opened,center,starts,regular,?_⟩
  exact fun w hw => evaluate w.1 (inside hw).1 w.2 _ _ _ (atRow w hw)

end SelectedDirections

private local instance neighborhoodScalarFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X] :
    AddCommGroup (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (AddCommGroup (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

private local instance neighborhoodScalarFormFinite {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] : FiniteDimensional ℝ (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (FiniteDimensional ℝ (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

private local instance materialNeighborhood_formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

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
open Endpoint SignedPencils.P04

private local instance materialNeighborhood_compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance selectedRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance selectedSqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance selectedOldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance selectedOldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance selectedOldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

open scoped Manifold
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance materialNeighborhood_sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

local notation "Arr" => FourColumnFamily n Amb
local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Torus (n/20))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

section MaterialPatchProofs
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance neighborhoodBilinearGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance neighborhoodBilinearSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance neighborhoodOperatorGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance neighborhoodOperatorSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "MarkKernel" => LinearMap.ker (ContinuousLinearMap.toLinearMap
  (MaterialKernelPatch.compression P (MaterialKernelPatch.center P)))

private local instance neighborhoodKernelSpace : NormedSpace ℝ ↥(MarkKernel) :=
  neighborhoodSubspaceNorm (Y := ↥P.domain) MarkKernel

private local instance neighborhoodKernelFinite : FiniteDimensional ℝ ↥(MarkKernel) :=
  neighborhoodSubspaceFinite (Y := ↥P.domain) MarkKernel

private local instance neighborhoodAugmentedModule (g : ℕ) : Module ℝ (P.schurAugmentedSource g) :=
  neighborhoodSourceModule (Q := Parameter) (K := ↥(MarkKernel)) (B := ChartSpace) (V := Cov) g

local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)
local notation "Reg" s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))

local notation "MarkAt" param:arg mark:arg =>
  (mark,Prod.snd (MaterialKernelPatch.rawRead P (param,mark)))
local notation "AtCompression" param:arg mark:arg source:arg immersion:arg =>
  MaterialKernelPatch.cubicCompression (b := b) (P := P) param (MarkAt param mark)
    (MaterialKernelPatch.within_support P (materialRawDecode (n := n) param,mark) source) immersion
local notation "GroupIndex" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Nrm" => normalSpace (I := IM) f
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)

abbrev MaterialKernelPatch.neighborhoodGroupFiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (s : Point P) (h : (q,s.1)∈P.rawSource) : Prop :=
  let W := Forms b P s
  let C₀ := P.cubicCompression b q s (P.within_support (materialRawDecode (n := n) q,s.1) h) imm
  ∃ sur : Surjective C₀,∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      Nonempty (RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) W C₀ sur τ sign A (Reg s) (originalMaterialPivot (X := Cov) j)
        (P.cubicBeta s) (P.cubicMask s) n)

def MaterialKernelPatch.signedMarkInput (q : Parameter) (x : ChartSpace) : P.schurAugmentedSource 0 :=
  ((q,ContinuousLinearMap.id ℝ _),(x,0))

theorem MaterialKernelPatch.signedMarkInput_in (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource) :
    P.signedMarkInput q x∈P.augmentedDomain 0 := ⟨hx,⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩⟩

/-- The coefficient chart uses the very same ordered stress basis at
both material points. The actual compressed kernel at the new mark is
its entire codomain. -/
def MaterialKernelPatch.stress_between_marks (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (AtCompression q a ha imm).ker ≃ₗ[ℝ] (AtCompression q x hx imm).ker :=
  (P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm).symm.trans
    (P.augmentedKernelEquiv b (P.signedMarkInput q x) (P.signedMarkInput_in q x hx) imm)

theorem MaterialKernelPatch.stress_between_marks_refl (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (Q : (AtCompression q a ha imm).ker) :
    P.stress_between_marks b q a ha a ha imm Q=Q :=
  (P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm).apply_symm_apply Q

/-- Fix the original stress identification as a function of the
material mark. In particular the center of a stress neighborhood and
its reading at that center use exactly the same identification. -/
def MaterialKernelPatch.nativeStressAtMark (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (AtCompression q x hx imm).ker ≃ₗ[ℝ] NativeKer radius B (materialRawDecode (n := n) q) (sprayMark ord (μ x)) :=
  (P.compression_pencil_reads b q (MarkAt q x) hx imm).choose

private def MaterialKernelPatch.selectedPhysicalTest
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ) :
    let C₀ := AtCompression q a ha imm
    ChartSpace → CubicKernelCoordinates C₀.ker → (GroupIndex → Cov) →
      (GroupIndex → Fin 2 → Cov) → (GroupIndex → Fin 96 → CubicKernelCoordinates C₀.ker) → Prop :=
  fun x v u r l => ∃ hx : (q,x)∈P.rawSource,
    let C₀ := AtCompression q a ha imm
    let encode := cubicKernelCoordinatesEquiv C₀.ker
    let s := MarkAt q x
    let k := sprayMark ord (μ x)
    let C' := AtCompression q x hx imm
    let W' := Forms b P (MarkAt q x)
    let e := P.stress_between_marks b q a ha x hx imm
    let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) q,x) hx)
    let nativeMap := P.nativeStressAtMark b q x hx imm
    LinearIndependent ℝ (fun i : GroupIndex×Fin 96 => nativeMap (e (encode.symm (l i.1 i.2)))) ∧
    (∀ Q v₁ v₂,pencilAt W' C' v₁ v₂ Q=HeldPencil.bilinear
      (Stress.referenceNormalSprayStressQuadratic IM M k.1) (nativeMap Q).val (cot v₁) (cot v₂)) ∧
    ∀ j,u j∈plane ∧ pivot.read (u j)=1 ∧
      0<sign*originalSquare (I := IM) k.1 (cot (u j)) (nativeMap (e (encode.symm v))).val ∧
      finrank ℝ (rightAt W' C' (u j))=96 ∧ (∀ i,r j i∈rightAt W' C' (u j)) ∧
      ∃ basis : Basis (Fin 96) ℝ (leftAt W' C' (u j)),∀ i,(basis i:C'.ker)=e (encode.symm (l j i))

def MaterialKernelPatch.electedFamilyNeighborhood
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker} {sign : ℝ}
    {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign
      plane (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n) : Prop :=
  selectedFamilyWindow (X:=Cov) (E:=Fin (n-1) → ℝ) (J:=Label)
    (Forms b P (MarkAt q a)) (AtCompression q a ha imm) F a
    (P.selectedPhysicalTest b q a ha imm sign plane pivot)

section ChartOperators
attribute [local instance 2300] neighborhoodFrameGroup neighborhoodFrameSpace

/-- Perform the sole conversion from the augmented source to the chart
before selecting any groups. The equivalence and the source membership
here are the ones used in the final family statement. -/
private theorem MaterialKernelPatch.signedChartOperators
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let U := {x : ChartSpace | (q,x)∈P.rawSource}
    let C₀ := AtCompression q a ha imm
    let W₀ := Forms b P (MarkAt q a)
    let Y₀ := CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
    ∃ A : ChartSpace → Cov →L[ℝ] (Cov →L[ℝ] Y₀),
      ContDiffOn ℝ ∞ A U ∧ A a = originalDirectionOperator W₀ C₀ ∧
      ∀ (x : ChartSpace) (hx : (q,x)∈P.rawSource),
        let C' := AtCompression q x hx imm
        let W' := Forms b P (MarkAt q x)
        let e := P.stress_between_marks b q a ha x hx imm
        ∀ u : Cov, (A x u).ker = rightAt W' C' u ∧
          ∀ (v : Cov) (Q : C₀.ker),
            (cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)).symm (A x u v) Q =
              pencilAt W' C' u v (e Q) := by
  intro U C₀ W₀ Y₀
  let inc := P.signedMarkInput q
  have source := P.signedMarkInput_in q a ha
  refine Exists.elim (P.augmented_direction_family b (d₀ := 0) (inc a) source imm hf hflag hsite) ?_
  intro A cert
  have sm : ContDiff ℝ ∞ inc :=
    neighborhoodInsert_smooth (Q := Parameter) (B := ChartSpace) (K := ↥(MarkKernel)) (V := Cov) q
  have maps : MapsTo inc U (P.augmentedDomain 0) := fun x hx => P.signedMarkInput_in q x hx
  refine ⟨A ∘ inc,neighborhoodPullback (B := P.schurAugmentedSource 0) (Z := ChartSpace) (X := Cov) (Y := Y₀)
    A inc U (P.augmentedDomain 0) cert.1 sm maps,cert.2.1,?_⟩
  intro x hx
  exact cert.2.2 (inc x) (P.signedMarkInput_in q x hx)

end ChartOperators

private theorem MaterialKernelPatch.transportSelectedRows
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) :
    let C₀ := AtCompression q a ha imm
    let encode := cubicKernelCoordinatesEquiv C₀.ker
    let s := MarkAt q x
    let k := sprayMark ord (μ x)
    let C' := AtCompression q x hx imm
    let W' := Forms b P (MarkAt q x)
    let e := P.stress_between_marks b q a ha x hx imm
    ∀ (T : Cov →L[ℝ] Cov →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C₀.ker))
      (v : CubicKernelCoordinates C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov)
      (pivot : CubicWitnessPivot Cov ℝ) (u : GroupIndex → Cov) (r : GroupIndex → Fin 2 → Cov)
      (l : GroupIndex → Fin 96 → CubicKernelCoordinates C₀.ker),
      (∀ t,(T t).ker=rightAt W' C' t ∧
        ∀ y Q,(cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)).symm (T t y) Q =
          pencilAt W' C' t y (e Q)) →
      selectedPencilRows (K := ↥C₀.ker) sign plane pivot T v u r l →
          let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) q,x) hx)
          let nativeMap := P.nativeStressAtMark b q x hx imm
          LinearIndependent ℝ (fun i : GroupIndex×Fin 96 => nativeMap (e (encode.symm (l i.1 i.2)))) ∧
          (∀ Q v₁ v₂,pencilAt W' C' v₁ v₂ Q=HeldPencil.bilinear
            (Stress.referenceNormalSprayStressQuadratic IM M k.1) (nativeMap Q).val (cot v₁) (cot v₂)) ∧
          ∀ j,u j∈plane ∧ pivot.read (u j)=1 ∧
            0<sign*originalSquare (I := IM) k.1 (cot (u j)) (nativeMap (e (encode.symm v))).val ∧
            finrank ℝ (rightAt W' C' (u j))=96 ∧ (∀ i,r j i∈rightAt W' C' (u j)) ∧
            ∃ basis : Basis (Fin 96) ℝ (leftAt W' C' (u j)),∀ i,(basis i:C'.ker)=e (encode.symm (l j i)) := by
  intro C₀ encode s k C' W' e T v sign plane pivot u r l actual rows cot nativeMap
  have readings := (P.compression_pencil_reads b q s hx imm).choose_spec
  let σ := Stress.referenceNormalSprayStressQuadratic IM M k.1
  let Q := e (encode.symm v)
  have moved := transferNeighborhoodFamily e nativeMap (fun t => (kernelForm W' C').flip t)
    (rightAt W' C') (fun t => σ (nativeMap Q).val (cot t)) T v sign plane pivot u r l actual
    (fun t => (readings.1 Q t t).trans (HeldPencil.bilinear_diagonal σ (nativeMap Q).val (cot t))) rows
  exact ⟨moved.1,readings.1,moved.2⟩

set_option maxHeartbeats 1100000 in
/-- The parameter neighborhood varies both the real material mark and
the stress being tested. On that neighborhood the actual material
quadratic reading has the prescribed sign, and every left tensor in
every continued basis belongs to the true compressed kernel. -/
theorem MaterialKernelPatch.signed_material_neighborhood
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let encode := cubicKernelCoordinatesEquiv C₀.ker
    let W₀ := Forms b P (MarkAt q a)
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) pivot
        (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n),
      P.electedFamilyNeighborhood b q a ha imm F := by
  intro C₀ encode W₀ onto τ sign plane pivot F
  let U := {x : ChartSpace | (q,x)∈P.rawSource}
  have op : IsOpen U := P.raw_submersion.1.preimage (continuous_const.prodMk continuous_id)
  refine Exists.elim (P.signedChartOperators b q a ha imm hf hflag hsite) ?_
  intro A cert
  exact selectedFamilyPush (X:=Cov) (E:=Fin (n-1) → ℝ) (J:=Label) W₀ C₀
    (test:=P.selectedPhysicalTest b q a ha imm sign plane pivot) F room A a U op ha cert.1 cert.2.1
    (fun x hx v u r l here => ⟨hx,P.transportSelectedRows b q a ha x hx imm (A x) v sign
      plane pivot u r l (cert.2.2 x hx) here⟩)

/-- At the named original fiber, each nonzero material stress and
either sign are tested before choosing the plane and all its groups. -/
def MaterialKernelPatch.signedNeighborhoodAt
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  let s := MarkAt q a
  let C₀ := AtCompression q a ha imm
  let nativeMap := P.nativeStressAtMark b q a ha imm
  ∀ σ : NativeKer radius B (materialRawDecode (n := n) q) (sprayMark ord (μ a)),σ≠0 →
    ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ (onto : Surjective C₀) (plane : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ family : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) (Forms b P s) C₀ onto (nativeMap.symm σ) sign plane
          (Reg s) (originalMaterialPivot (X := Cov) j) (P.cubicBeta s) (P.cubicMask s) n,
          P.electedFamilyNeighborhood b q a ha imm family

set_option maxHeartbeats 1800000 in
theorem MaterialKernelPatch.signedNeighborhoodAt_of_fiber
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (fiber : P.neighborhoodGroupFiber b imm q (MarkAt q a) ha) :
    P.signedNeighborhoodAt b q a ha imm := by
  let s := MarkAt q a
  let C₀ := AtCompression q a ha imm
  let jPivot := fun j : Fin (finrank ℝ Cov) => originalMaterialPivot (X := Cov) j
  let family := fun (onto : Surjective C₀) (τ : ↥C₀.ker) (sign : ℝ)
    (plane : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)) =>
    RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label)
      (Forms b P s) C₀ onto τ sign plane (Reg s) (jPivot j) (P.cubicBeta s) (P.cubicMask s) n
  let test := fun h k sign plane j (F : family h k sign plane j) =>
    P.electedFamilyNeighborhood b q a ha imm (onto := h) (τ := k) (sign := sign)
      (plane := plane) (pivot := jPivot j) F
  have supply := P.signed_material_neighborhood b room q a ha imm hf hflag hsite
  have result := liftSelectedFiber (onto := Surjective C₀)
    (P.nativeStressAtMark b q a ha imm) (fun plane : Submodule ℝ Cov => finrank ℝ plane = n/9)
    family test fiber (fun h k sign plane j F => supply h k sign plane (jPivot j) F)
  exact result

end MaterialPatchProofs

local notation "Angles" => Torus (n/20)
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))

abbrev NeighborhoodGroupRotation (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) : Prop :=
  ∃ (centers : Finset ((M×Angles)×M)) (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type) (_ : ∀ j,Countable (L j))
    (chart : ∀ j,L j → Patch ord radius B (μ j)),
    (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
    (∀ k : PaidMark n M lo hi,∃ j : ↥centers,∃ x∈U j,∃ i : L j,sprayMark ord (μ j x)=k ∧
      (q,x)∈(chart j i).rawSource) ∧
    ∀ (j : ↥centers) (i : L j) (x : ChartSpace) (h : (q,x)∈(chart j i).rawSource),
      (chart j i).neighborhoodGroupFiber b imm q (x,((chart j i).rawRead (q,x)).2) h


/-- At every original material mark one of the elected charts carries
these neighborhoods for all nonzero physical stresses. The base
point, radius, rotation, and velocity are those of the elected fiber. -/
theorem OriginalRegularSignedGroupRotation.material_neighborhood_at
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (room : 17*96≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (elected : NeighborhoodGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q)
    (k : PaidMark n M lo hi) :
    ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
      sprayMark ord (μ a)=k ∧ P.signedNeighborhoodAt b q a ha imm := by
  obtain ⟨centers,U,μ,L,count,chart,_,cover,fibers⟩ := elected
  obtain ⟨j,a,_,i,hit,ha⟩ := cover k
  exact ⟨μ j,chart j i,a,ha,hit,(chart j i).signedNeighborhoodAt_of_fiber b room q a ha imm hf hflag hsite
    (fibers j i a ha)⟩

#print axioms MaterialKernelPatch.neighborhoodGroupFiber
#print axioms NeighborhoodGroupRotation
#print axioms basis_of_left_equivalence
#print axioms neighborhoodInsert_smooth
#print axioms materialNeighborhoodTransfer
#print axioms MaterialKernelPatch.signedMarkInput
#print axioms MaterialKernelPatch.signedMarkInput_in
#print axioms MaterialKernelPatch.stress_between_marks
#print axioms MaterialKernelPatch.stress_between_marks_refl
#print axioms MaterialKernelPatch.nativeStressAtMark
#print axioms MaterialKernelPatch.electedFamilyNeighborhood
#print axioms MaterialKernelPatch.signed_material_neighborhood
#print axioms MaterialKernelPatch.signedNeighborhoodAt
#print axioms MaterialKernelPatch.signedNeighborhoodAt_of_fiber
#print axioms OriginalRegularSignedGroupRotation.material_neighborhood_at

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
