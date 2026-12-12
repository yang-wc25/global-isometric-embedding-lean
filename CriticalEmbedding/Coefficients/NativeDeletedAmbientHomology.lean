import CriticalEmbedding.Coefficients.NativeAmbientSphereConnectivity
import CriticalEmbedding.Coefficients.NativeRelativeHurewiczDisks
import CriticalEmbedding.Coefficients.OriginalChainAvoidance
import CriticalEmbedding.Coefficients.ComplementHomologyComparison

/-! Absolute homology on the original ambient spaces with the exceptional
parameters removed. The disk and its boundary use the same exceptional set
as the small and enlarged incidence calculations. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

open Set Metric SingularCone CategoryTheory CategoryTheory.Limits SingularChainComparison
open scoped Classical Topology

/-- Desingularize the interior of an actual filling of a retained sphere,
keeping all boundary values, including the empty boundary in dimension zero. -/
theorem retained_disk_extensions {Y : Type*} [TopologicalSpace Y] {S : Set Y} {d b : ℕ}
    (fill : DiskExtensions d Y) (remove : SimplexRemoval S b) (cost : d<b) : DiskExtensions d ↥(Sᶜ : Set Y) := by
  intro k hk f
  let ambient : C(Sphere k,Y) := ⟨fun x => (f x).val,continuous_subtype_val.comp f.continuous⟩
  obtain ⟨F,boundary⟩ := fill k hk ambient
  obtain ⟨e,edge⟩ := disk_simplex_coordinates k
  let p : C(Dom (k+1),Y) := F.comp (_root_.toContinuousMap e)
  have face (z : Dom (k+1)) (hz : z∈boundarySet k) : p z∉S := by
    let v : Sphere k := ⟨(e z).val,(edge z).mpr hz⟩
    change F (diskPoint v)∉S
    rw [boundary v]
    exact (f v).property
  obtain ⟨g,⟨H⟩,good⟩ := remove k (hk.trans_lt cost) p face
  let v : C(Disk k,↥(Sᶜ : Set Y)) := ⟨fun x => ⟨g (e.symm x),good _⟩,(g.continuous.comp e.symm.continuous).subtype_mk _⟩
  refine ⟨v,fun s => Subtype.ext ?_⟩
  let z : Dom (k+1) := e.symm (diskPoint s)
  have ez : e z=diskPoint s := e.apply_symm_apply _
  have hz : z∈boundarySet k := (edge z).mp (by rw [ez]; exact s.property)
  change g z=(f s).val
  calc
    g z = H (1,z) := (H.apply_one z).symm
    _ = p z := H.eq_fst 1 hz
    _ = F (diskPoint s) := congrArg F ez
    _ = (f s).val := boundary s

private theorem disk_extensions_prod_pi {X ι V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    (fill : DiskExtensions d X) : DiskExtensions d (X × (ι → V)) := by
  intro m hm f
  obtain ⟨F,hF⟩ := fill m hm ⟨fun s => (f s).1,continuous_fst.comp f.continuous⟩
  have ev (i : ι) : Continuous (fun g : ι → V => g i) := continuous_apply i
  have one (i : ι) : ∃ G : C(Disk m,V), ∀ s, G (diskPoint s) = (f s).2 i := by
    let u : C(Sphere m,V) := ⟨fun s => (f s).2 i,(ev i).comp (continuous_snd.comp f.continuous)⟩
    obtain ⟨G,_,hG⟩ := vector_disk_extension u
    exact ⟨G,hG⟩
  choose G hG using one
  have hc : Continuous (fun t : Disk m => fun i => G i t) := continuous_pi fun i => (G i).continuous
  exact ⟨⟨fun t => (F t,fun i => G i t),F.continuous.prodMk hc⟩,
    fun s => Prod.ext (hF s) (funext fun i => hG i s)⟩

/-- Any given map on these retained spaces induces the degree-zero
augmentation isomorphism and the positive-degree isomorphisms in range. -/
theorem map_isIso_of_disk_extensions {X Y : TopCat.{0}} (f : X ⟶ Y) {d : ℕ}
    (hx : DiskExtensions d X) (hy : DiskExtensions d Y) (k : ℕ) (fee : k+1≤d) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map f) IntObject k) := by
  cases k with
  | zero =>
    exact ComplementHomologyComparison.zero_native_map_isIso f (fun j hj => hx j (by omega))
      (fun j hj => hy j (by omega))
  | succ k =>
    have x := singularHomology_zero_of_disks X hx k fee
    have y := singularHomology_zero_of_disks Y hy k fee
    exact ⟨⟨0,x.eq_of_src _ _,y.eq_of_src _ _⟩⟩

#print axioms retained_disk_extensions
#print axioms map_isIso_of_disk_extensions
end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open CategoryTheory CategoryTheory.Limits HomologicalComplex ColorCarrier ColorCarrier.RelativeDisks
  ColorCarrier.SingularCone SingularChainComparison SupportedSingular SingularSubdivision.Realization
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open ColorCarrier.SingularCone SingularSubdivision
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

private theorem both_retained {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} {P : Prop} (n : ℕ)
    (r : SimplexRemoval A (n+6) ∧ SimplexRemoval B (n+6) ∧ P)
    (h : DiskExtensions (n+5) X ∧ DiskExtensions (n+5) Y) :
    DiskExtensions (n+5) ↥(Aᶜ : Set X) ∧ DiskExtensions (n+5) ↥(Bᶜ : Set Y) :=
  ⟨retained_disk_extensions (S := A) h.1 r.1 (Nat.lt_succ_self (n+5)),
    retained_disk_extensions (S := B) h.2 r.2.1 (Nat.lt_succ_self (n+5))⟩

private abbrev ambientHomologyResult {S L : TopCat.{0}} (F : S ⟶ L) (n : ℕ) : Prop :=
    ((differential S 0).range=(augment S).ker ∧ (differential L 0).range=(augment L).ker) ∧
      (∀ k,1≤k → k≤n+2 → IsZero ((TopCat.toSSet.obj S).homology IntObject k) ∧
        IsZero ((TopCat.toSSet.obj L).homology IntObject k)) ∧
      ∀ k,k+1<n+6 → IsIso (SSet.homologyMap (TopCat.toSSet.map F) IntObject k)

private theorem ambient_homology_of_disks {S L : TopCat.{0}} (F : S ⟶ L) (n : ℕ)
    (h : DiskExtensions (n+5) S ∧ DiskExtensions (n+5) L) : ambientHomologyResult F n := by
  obtain ⟨hs,hl⟩ := h
  refine ⟨⟨augmentation_exact S hs (by omega),augmentation_exact L hl (by omega)⟩,?_,
    fun k hk => map_isIso_of_disk_extensions F hs hl k (by omega)⟩
  rintro (_ | k) hpos hk
  · omega
  · exact ⟨singularHomology_zero_of_disks S hs k (by omega),singularHomology_zero_of_disks L hl k (by omega)⟩

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi)
  {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => (fun α : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,α,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

variable (R : OldLine n → ℝ)
local notation "SphereFam" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) z.oldRows K Rows c R
local notation "SmallInc" => {y : EnergyInc // Prod.snd (Prod.snd (Subtype.val y))=0}
local notation "Bad" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallBad" => ({a : SphereFam | (Subtype.val a,(0:Pol))∈Bad IdP})
local notation "LargeBad" => ({p : SphereFam×Pol | (Subtype.val (Prod.fst p),Prod.snd p)∈Bad IdP})

private theorem uncut_energy_five (hn : 100≤n)
    (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (hR : ∀ i,0<R i) :
    DiskExtensions (n+5) SphereFam ∧ DiskExtensions (n+5) (SphereFam × Pol) := by
  have dim : n+5<Module.finrank ℝ (EnergyColumnSpace (Nrm x)) := by
    rw [fourColumnNormal_dimension (n := n) (M := M) (f := f) x inj]
    omega
  letI : InnerProductSpace ℝ (EnergyColumnSpace (Nrm x)) :=
    inferInstanceAs (InnerProductSpace ℝ (PiLp 2 (fun _ : Fin 4 => Nrm x)))
  have sm := (ambient_energy_product_extensions (L := OldLine n)
    (F := EnergyColumnSpace (Nrm x)) (P := ℝ) (d := n+5) R hR dim).1
  exact ⟨sm,disk_extensions_prod_pi (ι := J) (V := Old x →L[ℝ] Nrm x) sm⟩

/-- The full energy dimension leaves five spare degrees on the original
integer tail. Every disk in this range avoids the original exceptional
set after a change fixing its own boundary. -/
theorem original_deleted_ambient_extensions
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) :
    DiskExtensions (n+5) ↥((SmallBad)ᶜ : Set SphereFam) ∧ DiskExtensions (n+5) ↥((LargeBad)ᶜ : Set (SphereFam × Pol)) := by
  exact both_retained n
    (original_four_simplex_removals (J := J) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol)
    (uncut_energy_five (M := M) (n := n) (f := f) (J := J) x R hn inj hR)

/-- This is the original zero-polynomial map between complements of T. -/
def deletedAmbientInclusion : TopCat.of ↥((SmallBad)ᶜ : Set SphereFam) ⟶ TopCat.of ↥((LargeBad)ᶜ : Set (SphereFam × Pol)) :=
  TopCat.ofHom ⟨fun a => ⟨(a.val,0),a.property⟩,(continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

/-- Reduced degree zero is given by the literal augmentation.
In positive degrees the groups vanish in the library's singular homology
functor. The displayed isomorphism is induced by the original inclusion. -/
theorem original_deleted_ambient_homology
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) :
    ambientHomologyResult (deletedAmbientInclusion (J := J) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R) n := by
  exact ambient_homology_of_disks (deletedAmbientInclusion (J := J) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R) n
    (original_deleted_ambient_extensions (J := J) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol)

#print axioms original_deleted_ambient_extensions
#print axioms deletedAmbientInclusion
#print axioms original_deleted_ambient_homology

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

