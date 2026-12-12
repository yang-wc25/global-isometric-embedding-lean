import CriticalEmbedding.Coefficients.NativeRegularCubicPencil
import CriticalEmbedding.SignedPencils.P03.FourPointFiberRecovery

/-! # Restriction of the real cubic exceptional set to a general plane

In a projective chart, the planes in a translated affine family satisfy
a linear equation whose right side is the translation parameter. Thus
the parameter of an exceptional direction is read from that very
direction. The separate dimension cost is the codimension of the plane.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section Slices

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def differentiableImageCover (S : Set X) (d : ℕ) : Prop :=
  ∃ (I : Type u) (_ : Countable I) (m : I → ℕ) (O : ∀ i,Set (RealChartSpace (m i)))
    (f : ∀ i,RealChartSpace (m i) → X),(∀ i,m i<d) ∧
    (∀ i,DifferentiableOn ℝ (f i) (O i)) ∧ ∀ x∈S,∃ i,x∈f i '' O i

private theorem cover_from_neighborhoods (T S : Set X) {d : ℕ} (sub : S⊆T)
    (loc : ∀ x∈T,∃ V : Set X,IsOpen V ∧ x∈V ∧ differentiableImageCover (S∩V) d) :
    differentiableImageCover S d := by
  choose V op here cov using fun x : T => loc x.val x.property
  have all : T⊆⋃ x : T,V x := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,here ⟨z,hz⟩⟩
  obtain ⟨K,count,covered⟩ := (HereditarilyLindelofSpace.isLindelof T).elim_countable_subcover V op all
  letI : Countable K := count.to_subtype
  choose I ci m O f small diff hit using fun j : K => cov j.val
  letI : ∀ j,Countable (I j) := ci
  let J := (j : K) × I j
  refine ⟨J,inferInstance,(fun j => m j.1 j.2),(fun j => O j.1 j.2),(fun j => f j.1 j.2),
    (fun j => small j.1 j.2),(fun j => diff j.1 j.2),?_⟩
  intro x hx
  obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp (covered (sub hx))
  obtain ⟨i,hi⟩ := hit ⟨j,hj⟩ x ⟨hx,hv⟩
  exact ⟨⟨⟨j,hj⟩,i⟩,hi⟩

/-- Native linear equations for every plane in the translation
family, written homogeneously on the original vector space. -/
def translatedMaterialPlane {p : ℕ} (ell : Module.Dual ℝ X) (L : X →L[ℝ] RealChartSpace p)
    (a : RealChartSpace p) : Submodule ℝ X :=
  (L.toLinearMap-ell.smulRight a).ker

theorem translatedMaterialPlane_at_normalized {p : ℕ} (ell : Module.Dual ℝ X)
    (L : X →L[ℝ] RealChartSpace p) (a : RealChartSpace p) (x : X) (hx : ell x=1) :
    x∈translatedMaterialPlane ell L a ↔ L x=a := by
  change L x-ell x • a=0 ↔ L x=a
  rw [hx,one_smul,sub_eq_zero]

/-- Every post-elected immersed patch in the translated plane meets
the complement. The same translation works for all patches and all
elements of the exceptional image cover. -/
theorem ae_immersed_plane_misses_cubic_images {p d h : ℕ} (ell : Module.Dual ℝ X)
    (L : X →L[ℝ] RealChartSpace p) (bad : Set X) (C : differentiableImageCover bad d)
    (bill : d≤p+h) :
    ∀ᵐ a : RealChartSpace p,∀ (V : Set (RealChartSpace h)) (φ : RealChartSpace h → X)
      (z : RealChartSpace h),IsOpen V → z∈V → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
      (∀ t∈V,ell (φ t)=1) → (∀ t∈V,φ t∈translatedMaterialPlane ell L a) →
        ∃ t∈V,φ t∉bad := by
  obtain ⟨I,c,m,O,f,small,diff,all⟩ := C
  letI : Countable I := c
  have count (i) : m i<p+finrank ℝ (RealChartSpace h) := by
    have paid := (small i).trans_le bill
    simpa [RealChartSpace] using paid
  have both := ae_joint_fibers_avoid_immersed_patches (T := RealChartSpace h) m O
    (fun i t => L (f i t)) f count (fun i => L.differentiable.comp_differentiableOn (diff i)) diff
  filter_upwards [both] with a away
  intro V φ z op hv hp hi norm mat
  obtain ⟨t,ht,miss⟩ := away V φ z op hv hp hi
  refine ⟨t,ht,fun fail => ?_⟩
  obtain ⟨i,b,hb,eq⟩ := all _ fail
  have val := (translatedMaterialPlane_at_normalized ell L a _ (norm t ht)).mp (mat t ht)
  exact miss i b hb ((congrArg L eq).trans val) eq

variable {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance sliceHeldGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E) (P : Submodule ℝ X) (pivot : CubicWitnessPivot X ℝ) (r : ℕ)

def regularCubicDirections : Set X :=
  {x | pivot.read x=1 ∧ finrank ℝ (rightAt W C x)=r ∧ Surjective (intrinsicTerminalSchur W P C x)}

variable (β : J → X) (mask : J → ℝ)

def regularCubicFailures : Set X :=
  regularCubicDirections W C P pivot r∩{x | allPairsCubicFailure W C x β mask}

/-- Collect the bad directions on all regular ambient patches before
choosing a thin plane. Local ambient charts cover a neighborhood in
the exact-rank locus by the inverse property of the actual Schur chart. -/
theorem ambient_regular_cubic_image_cover (square : finrank ℝ C.ker=finrank ℝ X)
    {d : ℕ} (dim : d+1+r*r=finrank ℝ X)
    (localCharts : ∀ (U : Set (RealChartSpace d)) (φ : RealChartSpace d → X),
      IsOpen U → AnalyticOnNhd ℝ φ U → (∀ y∈U,Injective (fderiv ℝ φ y)) →
      (∀ y∈U,φ y∈regularCubicDirections W C P pivot r) →
      ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I)) :
    differentiableImageCover (regularCubicFailures W C P pivot r β mask) d := by
  apply cover_from_neighborhoods (regularCubicDirections W C P pivot r) _ inter_subset_left
  intro x hx
  obtain ⟨k,hk,ψ,read,U,O,openU,_,openO,zo,ψ0,an,bij,inv,guard⟩ :=
    original_regular_normalized_sheet W C square P pivot x hx.1 hx.2.1 hx.2.2
  have eq : k=d := by omega
  subst k
  let H := pivot.read.ker
  let φ (y : RealChartSpace d) := x+(ψ y:X)
  have analytic : AnalyticOnNhd ℝ φ U := fun y hy =>
    analyticAt_const.add ((H.subtypeL.analyticAt _).comp (an y hy))
  have target (y) (hy : y∈U) : φ y∈regularCubicDirections W C P pivot r := by
    refine ⟨?_,(bij.mapsTo hy).2,guard _ (bij.mapsTo hy).1⟩
    change pivot.read (x+(ψ y:X))=1
    rw [map_add,hx.1,show pivot.read (ψ y:X)=0 from (ψ y).property,add_zero]
  obtain ⟨I,c,⟨A⟩⟩ := localCharts U φ openU analytic (normalized_sheet_immersion openU H x ψ read an inv) target
  obtain ⟨π,lft⟩ := H.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr H.subtype_injective)
  let off (w : X) := π (w-x)
  let N := off ⁻¹' O
  have openN : IsOpen N := openO.preimage (π.toContinuousLinearMap.continuous.comp (continuous_id.sub continuous_const))
  have inside : x∈N := by change π (x-x)∈O; simpa only [sub_self,map_zero] using zo
  refine ⟨N,openN,inside,I,c,A.m,A.Z,A.bad,A.dim_lt,A.differentiable,?_⟩
  intro w hw
  have normalized := hw.1.1.1
  have zero : w-x∈H := by change pivot.read (w-x)=0; rw [map_sub,normalized,hx.1,sub_self]
  let v : H := ⟨w-x,zero⟩
  have undo : off w=v := DFunLike.congr_fun lft v
  have inO : v∈O := undo ▸ hw.2
  have back : x+(v:X)=w := by change x+(w-x)=w; abel
  have exactRank : finrank ℝ (rightAt W C (x+(v:X)))=r := back.symm ▸ hw.1.1.2.1
  obtain ⟨y,hy,he⟩ := bij.surjOn ⟨inO,exactRank⟩
  have hyw : φ y=w := (congrArg (fun h : H => x+(h:X)) he).trans back
  obtain ⟨i,hi⟩ := A.covers y hy (hyw.symm ▸ hw.1.2)
  exact ⟨i,hyw ▸ hi⟩

/-- The exceptional directions have their own lower-dimensional
charts on every eligible analytic sheet in the selected plane.
The translations are selected before the sheet or any smaller test
patch is given. -/
theorem ae_bad_charts_on_translated_sheets (square : finrank ℝ C.ker=finrank ℝ X)
    {p h d : ℕ} (L : X →L[ℝ] RealChartSpace p) (dim : d+1+r*r=finrank ℝ X)
    (bill : d≤p+h)
    (localCharts : ∀ (U : Set (RealChartSpace d)) (φ : RealChartSpace d → X),
      IsOpen U → AnalyticOnNhd ℝ φ U → (∀ y∈U,Injective (fderiv ℝ φ y)) →
      (∀ y∈U,φ y∈regularCubicDirections W C P pivot r) →
      ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I)) :
    ∀ᵐ a : RealChartSpace p,∀ (U : Set (RealChartSpace h)) (φ : RealChartSpace h → X),
      IsOpen U → AnalyticOnNhd ℝ φ U → (∀ y∈U,Injective (fderiv ℝ φ y)) →
      (∀ y∈U,φ y∈regularCubicDirections W C P pivot r) →
      (∀ y∈U,φ y∈translatedMaterialPlane pivot.read L a) →
        ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I) := by
  have cover := ambient_regular_cubic_image_cover W C P pivot r β mask square dim localCharts
  filter_upwards [ae_immersed_plane_misses_cubic_images pivot.read L _ cover bill] with a away
  intro U φ openU analytic immersed regular onPlane
  apply actual_bad_charts_of_dense_good W C β mask square U openU φ analytic (fun t ht => (regular t ht).2.1)
  intro V openV hn sub
  obtain ⟨z,hz⟩ := hn
  obtain ⟨t,ht,miss⟩ := away V φ z openV hz (analytic z (sub hz)).contDiffAt (immersed z (sub hz))
    (fun t ht => (regular t (sub ht)).1) (fun t ht => onPlane t (sub ht))
  exact ⟨t,ht,fun h => miss ⟨regular t (sub ht),h⟩⟩

/-- If the normal coordinate map is onto on the normalization
hyperplane, every translated homogeneous equation cuts out a genuine
plane of the intended dimension. -/
theorem translatedMaterialPlane_finrank {p : ℕ} (ell : Module.Dual ℝ X) (L : X →L[ℝ] RealChartSpace p)
    (onto : Surjective (L.toLinearMap.comp ell.ker.subtype)) (a : RealChartSpace p) :
    finrank ℝ (translatedMaterialPlane ell L a)+p=finrank ℝ X := by
  let F := L.toLinearMap-ell.smulRight a
  have full : Surjective F := by
    intro b
    obtain ⟨v,hv⟩ := onto b
    refine ⟨v,?_⟩
    change L (v:X)-ell (v:X) • a=b
    rw [show ell (v : X) = 0 from v.property,zero_smul,sub_zero]
    exact hv
  have dim := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr full,finrank_top] at dim
  have h : finrank ℝ (RealChartSpace p)=p := by simp [RealChartSpace]
  rw [h] at dim
  change finrank ℝ F.ker+p=_
  omega

end Slices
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

open CategoryTheory
open scoped Manifold

local notation "UnitSlow" => M × Icc (0 : ℝ) 1
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section Patch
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
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Dim₄" => (n-1-96*96)
local notation "Dirs" => (Fin 4 → RealRowCoordinates Cov)
local notation "RegSpace" P:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))

/-- For a fixed original mark in the elected rotation, almost every
plane translation supplies the strictly smaller bad charts required on
every subsequently chosen signed sheet of dimension n/9−1−96². -/
theorem MaterialKernelPatch.ae_original_slice_bad_charts
    (tail : 1000000000≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {κ : ℝ} (geom : Runtime κ) (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (second : (P.rawRead (q,s.1)).2=s.2) (onto : Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)))
    (pivot : CubicWitnessPivot Cov ℝ)
    (fiber : ∀ (T : Set (Fin 4 → RealChartSpace Dim₄))
      (φ : (Fin 4 → RealChartSpace Dim₄) → Dirs) (z : Fin 4 → RealChartSpace Dim₄),
      IsOpen T → z∈T → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
        ∃ w∈T,(q,φ w)∉P.ambientFailures b (fun _ => pivot) univ imm)
    (L : Cov →L[ℝ] RealChartSpace (n-n/9)) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    let T := RealChartSpace (n/9-1-96*96)
    ∀ᵐ a : RealChartSpace (n-n/9),∀ (U : Set T) (φ : T → Cov),
      IsOpen U → AnalyticOnNhd ℝ φ U → (∀ y∈U,Injective (fderiv ℝ φ y)) →
      (∀ y∈U,φ y∈regularCubicDirections W C₀ (RegSpace P s) pivot 96) →
      (∀ y∈U,φ y∈translatedMaterialPlane pivot.read L a) →
        ∃ (I : Type) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C₀ (P.cubicBeta s) (P.cubicMask s) φ U I) := by
  intro W hs C₀ T
  obtain ⟨dimX,_,square,_⟩ := P.original_direction_geometry b g (by omega) imm geom q s hq onto
  apply ae_bad_charts_on_translated_sheets W C₀ (RegSpace P s) pivot 96 _ _ (square.trans dimX.symm) L
    (d := Dim₄) (by omega) (by omega)
  intro U φ openU analytic immersed regular
  exact P.original_intrinsic_cubic_bad_charts b g tail imm geom q s hq second onto pivot fiber U openU φ
    analytic immersed (fun t ht => (regular t ht).1) (fun t ht => (regular t ht).2.1)
    (fun t ht => (regular t ht).2.2)

end Patch

#print axioms translatedMaterialPlane_finrank
#print axioms ambient_regular_cubic_image_cover
#print axioms ae_bad_charts_on_translated_sheets
#print axioms MaterialKernelPatch.ae_original_slice_bad_charts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
