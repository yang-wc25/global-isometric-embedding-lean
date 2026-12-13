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

/-- A left equation on the new kernel is the evaluation of the old
dual coordinates after the change of basis.  Transport the entire
basis and the sign together with the right kernel. -/
private theorem materialNeighborhoodTransfer {X K L T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup L] [Module ℝ L] [AddCommMonoid T] [Module ℝ T]
    (A : X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ K))
    (left : L →ₗ[ℝ] Module.Dual ℝ X) (R : Submodule ℝ X)
    (e : K ≃ₗ[ℝ] L) (nativeMap : L ≃ₗ[ℝ] T)
    (u : X) (v : CubicKernelCoordinates K) (sign : ℝ) (test : T → ℝ)
    (r : Fin 2 → X) (l : Fin 96 → CubicKernelCoordinates K)
    (same : A.ker = R)
    (pair : ∀ x Q, (cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm (A x) Q = left (e Q) x)
    (reads : ∀ t, 0 < sign * left (nativeMap.symm t) u ↔ 0 < sign * test t)
    (positive : 0 < sign * (cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm (A u)
      ((cubicKernelCoordinatesEquiv K).symm v))
    (rank : finrank ℝ A.ker = 96) (right : ∀ i, r i ∈ A.ker)
    (basis : Basis (Fin 96) ℝ (signedLeftReading (K := K) A).ker)
    (repr : ∀ i, (basis i : K) = (cubicKernelCoordinatesEquiv K).symm (l i)) :
    0 < sign * test (nativeMap (e ((cubicKernelCoordinatesEquiv K).symm v))) ∧
      finrank ℝ R = 96 ∧ (∀ i, r i ∈ R) ∧
      ∃ out : Basis (Fin 96) ℝ left.ker, ∀ i, (out i : L) =
        e ((cubicKernelCoordinatesEquiv K).symm (l i)) := by
  let Q := (cubicKernelCoordinatesEquiv K).symm v
  have value : 0 < sign * left (e Q) u :=
    positive.trans_eq (congrArg (fun z : ℝ => sign * z) (pair u Q))
  have rel (t : K) :
      t ∈ (signedLeftReading (K := K) A).ker ↔ e t ∈ left.ker := by
    change signedLeftReading (K := K) A t = 0 ↔ left (e t) = 0
    constructor
    · intro h
      apply LinearMap.ext
      intro x
      exact (pair x t).symm.trans (DFunLike.congr_fun h x)
    · intro h
      apply LinearMap.ext
      intro x
      exact (pair x t).trans (DFunLike.congr_fun h x)
  obtain ⟨out,rows⟩ := basis_of_left_equivalence e (signedLeftReading (K := K) A).ker
    left.ker basis rel
  refine ⟨(reads (nativeMap (e Q))).mp ?_,?_,?_,out,fun i => (rows i).trans (congrArg e (repr i))⟩
  · rw [nativeMap.symm_apply_apply]
    exact value
  · rw [← same]
    exact rank
  · rw [← same]
    exact right

private theorem transferNeighborhoodFamily {I X K L T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup L] [Module ℝ L] [AddCommMonoid T] [Module ℝ T]
    (A : X → X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ K))
    (left : X → L →ₗ[ℝ] Module.Dual ℝ X) (R : X → Submodule ℝ X)
    (e : K ≃ₗ[ℝ] L) (N : L ≃ₗ[ℝ] T) (v : CubicKernelCoordinates K) (sign : ℝ)
    (test : X → T → ℝ) (plane : Submodule ℝ X) (read : X → ℝ)
    (u : I → X) (r : I → Fin 2 → X) (l : I → Fin 96 → CubicKernelCoordinates K)
    (actual : ∀ a, (A a).ker = R a ∧ ∀ x Q,
      (cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm (A a x) Q = left a (e Q) x)
    (reads : ∀ a t, 0 < sign * left a (N.symm t) a ↔ 0 < sign * test a t)
    (rows : LinearIndependent ℝ (fun i : I × Fin 96 => l i.1 i.2) ∧
      ∀ j, u j ∈ plane ∧ read (u j) = 1 ∧
        0 < sign * (cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm
          (A (u j) (u j)) ((cubicKernelCoordinatesEquiv K).symm v) ∧
        finrank ℝ (A (u j)).ker = 96 ∧ (∀ i, r j i ∈ (A (u j)).ker) ∧
        ∃ b : Basis (Fin 96) ℝ (signedLeftReading (K := K) (A (u j))).ker,
          ∀ i, (b i : K) = (cubicKernelCoordinatesEquiv K).symm (l j i)) :
    let dec := (cubicKernelCoordinatesEquiv K).symm
    LinearIndependent ℝ (fun i : I × Fin 96 => N (e (dec (l i.1 i.2)))) ∧
    ∀ j, u j ∈ plane ∧ read (u j) = 1 ∧ 0 < sign * test (u j) (N (e (dec v))) ∧
      finrank ℝ (R (u j)) = 96 ∧ (∀ i, r j i ∈ R (u j)) ∧
      ∃ b : Basis (Fin 96) ℝ (left (u j)).ker, ∀ i, (b i : L) = e (dec (l j i)) := by
  intro dec
  let fwd := dec.trans (e.trans N)
  have ker : LinearMap.ker fwd.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr fwd.injective
  have independent := rows.1.map' fwd.toLinearMap ker
  refine ⟨independent, ?_⟩
  intro j
  obtain ⟨hp,hu,pos,rk,hr,b,hb⟩ := rows.2 j
  exact ⟨hp,hu,materialNeighborhoodTransfer (A (u j)) (left (u j)) (R (u j))
    e N (u j) v sign (test (u j)) (r j) (l j) (actual (u j)).1 (actual (u j)).2
    (reads (u j)) pos rk hr b hb⟩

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

end SelectedDirections

private theorem mapSelectedWindow {Z U R L : Type*} {window : Set Z}
    {opened live : Set Z → Prop} {init : U → R → L → Prop}
    {smooth : Set Z → U → R → L → Prop}
    {src dst : U → R → L → Z → Prop}
    (sel : ∃ (V : Set Z) (u : U) (r : R) (l : L),
      opened V ∧ live V ∧ V ⊆ window ∧ init u r l ∧ smooth V u r l ∧
      ∀ w∈V, src u r l w)
    (move : ∀ u r l w, w ∈ window → src u r l w → dst u r l w) :
    ∃ (V : Set Z) (u : U) (r : R) (l : L),
      opened V ∧ live V ∧ init u r l ∧ smooth V u r l ∧ ∀ w∈V, dst u r l w := by
  obtain ⟨V,u,r,l,ho,hc,hsub,hi,hs,rows⟩ := sel
  exact ⟨V,u,r,l,ho,hc,hi,hs,fun w hw => move u r l w (hsub hw) (rows w hw)⟩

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

def MaterialKernelPatch.electedFamilyNeighborhood
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker} {sign : ℝ}
    {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign
      plane (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n) : Prop :=
      let C₀ := AtCompression q a ha imm
      let encode := cubicKernelCoordinatesEquiv C₀.ker
      let Z := ChartSpace × CubicKernelCoordinates C₀.ker
      let center := (a,encode τ)
      ∃ (V : Set Z) (u : GroupIndex → Z → Cov) (r : GroupIndex → Z → Fin 2 → Cov) (l : GroupIndex → Z → Fin 96 → CubicKernelCoordinates C₀.ker),
        IsOpen V ∧ center∈V ∧
        (∀ j,u j center=(F.mark j).u ∧ (∀ i,r j center i=((F.mark j).rightPair i).val) ∧
          ∀ i,l j center i=encode ((F.mark j).leftVector i)) ∧
        (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
          ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
        ∀ w∈V,∃ hx : (q,w.1)∈P.rawSource,
          let s := MarkAt q w.1
          let k := sprayMark ord (μ w.1)
          let C' := AtCompression q w.1 hx imm
          let W' := Forms b P s
          let e := P.stress_between_marks b q a ha w.1 hx imm
          let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) q,w.1) hx)
          let nativeMap := P.nativeStressAtMark b q w.1 hx imm
          LinearIndependent ℝ (fun i : GroupIndex×Fin 96 => nativeMap (e (encode.symm (l i.1 w i.2)))) ∧
          (∀ Q v₁ v₂,pencilAt W' C' v₁ v₂ Q=HeldPencil.bilinear
            (Stress.referenceNormalSprayStressQuadratic IM M k.1) (nativeMap Q).val (cot v₁) (cot v₂)) ∧
          ∀ j,u j w∈plane ∧ pivot.read (u j w)=1 ∧
            0<sign*originalSquare (I := IM) k.1 (cot (u j w)) (nativeMap (e (encode.symm w.2))).val ∧
            finrank ℝ (rightAt W' C' (u j w))=96 ∧ (∀ i,r j w i∈rightAt W' C' (u j w)) ∧
            ∃ basis : Basis (Fin 96) ℝ (leftAt W' C' (u j w)),∀ i,(basis i:C'.ker)=e (encode.symm (l j w i))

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
  have moved := transferNeighborhoodFamily (I := GroupIndex) (X := Cov)
    (K := ↥C₀.ker) (L := ↥C'.ker)
    (T := ↥(NativeKer radius B (materialRawDecode (n := n) q) k))
    (fun t => T t) (fun t => (kernelForm W' C').flip t)
    (rightAt W' C') e nativeMap v sign
    (fun t z => originalSquare (I := IM) k.1 (cot t) z.val) plane pivot.read
    u r l actual (fun t z => readings.2.2 z t sign) rows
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
  have allGroups := selectedAlongSource (X := Cov) (E := Fin (n-1) → ℝ)
    (J := Label) (Z := ChartSpace) (W := W₀) (C := C₀) (n := n) (hC := onto) (τ := τ)
    F room A a U op ha cert.1 cert.2.1
  unfold MaterialKernelPatch.electedFamilyNeighborhood
  refine mapSelectedWindow (window := U ×ˢ (univ : Set (CubicKernelCoordinates C₀.ker)))
    allGroups ?_
  intro u r l w hw here
  have hx : (q,w.1)∈P.rawSource := hw.1
  exact ⟨hx,P.transportSelectedRows b q a ha w.1 hx imm (A w.1) w.2 sign plane pivot
    (fun j => u j w) (fun j => r j w) (fun j => l j w) (cert.2.2 w.1 hx) here⟩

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

theorem MaterialKernelPatch.signedNeighborhoodAt_of_fiber
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (fiber : P.neighborhoodGroupFiber b imm q (MarkAt q a) ha) :
    P.signedNeighborhoodAt b q a ha imm := by
  unfold MaterialKernelPatch.signedNeighborhoodAt
  intro s C₀ nativeMap σ hσ sign hs
  have ht : nativeMap.symm σ≠0 := fun h => hσ (nativeMap.symm.injective (h.trans (map_zero nativeMap.symm).symm))
  refine Exists.elim fiber ?_
  intro onto all
  obtain ⟨plane,j,dim,⟨family⟩⟩ := all (nativeMap.symm σ) ht sign hs
  exact ⟨onto,plane,j,dim,family,
    P.signed_material_neighborhood b room q a ha imm hf hflag hsite onto (nativeMap.symm σ)
      sign plane (originalMaterialPivot (X := Cov) j) family⟩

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
