import CriticalEmbedding.Coefficients.NativePathFiberConnectivity
import CriticalEmbedding.Coefficients.RelativeChartAvoidance
import CriticalEmbedding.Coefficients.EnergyProductHemisphere

/-! # Connectivity of the full small and enlarged energy parameter spaces

The prescribed norm at each named row is kept exactly. A single continuous
disk of coefficients is obtained by removing the zero value from each
initial vector extension relative to the entire boundary, and normalizing.
The unrestricted polynomial coordinates extend on the same disk.
-/

noncomputable section
open Set Function Filter Metric Manifold
open scoped Classical BigOperators Topology ContDiff

namespace CriticalEmbedding.Coefficients.ColorCarrier

open FlagStarRows FlagStarRows.Equatorial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous, unconstrained vector-valued sphere map extends across its
disk; the value at the center is zero even for the zero-dimensional disk. -/
theorem vector_disk_extension {m : ℕ} (f : C(Sphere m,V)) :
    ∃ F : C(Disk m,V),F (origin m)=0 ∧ ∀ s,F (diskPoint s)=f s := by
  let p : C(Sphere m × unitInterval,V) :=
    ⟨fun z => ((revI z.2):ℝ) • f z.1,
      ((continuous_subtype_val.comp (revI_cont.comp continuous_snd)).smul (f.continuous.comp continuous_fst))⟩
  let h : C(Sphere m,PathFiber (univ:Set V) 0) := pathFamily p (fun _ => mem_univ _) (fun z => by
    change ((revI 1):ℝ) • f z=0
    rw [revI_one]
    exact zero_smul ℝ _)
  obtain ⟨F,center,radius⟩ := cone_of_paths h
  refine ⟨F,center,fun s => ?_⟩
  have h₀ := radius s 0
  change F (ray s 0)=((revI 0):ℝ) • f s at h₀
  simpa only [ray,revI_zero,scalarDisk_one,show ((1:unitInterval):ℝ)=1 from rfl,one_smul] using h₀

/-- A disk filling gives the usual contraction of its actual sphere via
radii. This includes the empty sphere in dimension zero. -/
theorem sphereNullhomotopies_of_diskExtensions {X : Type*} [TopologicalSpace X] {d : ℕ} (fill : DiskExtensions d X) :
    SphereNullhomotopies d X := by
  intro m dm f
  obtain ⟨F,eq⟩ := fill m dm f
  have h : Continuous (diskPoint (m := m)) :=
    (show Continuous (fun s : Sphere m => s.val) from continuous_subtype_val).subtype_mk _
  refine ⟨F (origin m),⟨fun p => F (ray p.2 p.1),F.continuous.comp (scalarDisk_continuous.comp
    ((revI_cont.comp continuous_fst).prodMk (h.comp continuous_snd)))⟩,?_,?_⟩
  · intro s
    change F (scalarDisk (revI 0) (diskPoint s)) = f s
    rw [revI_zero,scalarDisk_one,eq]
  · intro s
    change F (scalarDisk (revI 1) (diskPoint s))=F (origin m)
    rw [revI_one,scalarDisk_zero]

section AvoidZero

variable [FiniteDimensional ℝ V]

theorem zeroImageCover : smoothImagesIn ({0} : Set V) univ (fun d => d+Module.finrank ℝ V≤Module.finrank ℝ V) := by
  let e : Σ k : ℕ,Set (Fin k → ℝ) × ((Fin k → ℝ) → V) := ⟨0,univ,fun _ => 0⟩
  refine ⟨{e},countable_singleton _,?_,?_⟩
  · intro q hq
    obtain rfl : q=e := hq
    exact ⟨by simp [e],isOpen_univ,contDiffOn_const,subset_univ _⟩
  · intro v hv
    obtain rfl : v=0 := hv
    exact mem_iUnion₂.mpr ⟨e,mem_singleton _,0,mem_univ _,rfl⟩

/-- Actual relative elimination of zero on any continuous disk with
nonzero boundary, in dimension strictly smaller than the ambient vector
space. In particular the entire previously given boundary is unchanged. -/
theorem remove_zero_on_disk {m : ℕ} (dim : m<Module.finrank ℝ V) (F : C(Disk m,V))
    (edge : ∀ z : Sphere m,F (diskPoint z)≠0) :
    ∃ T : C(Disk m,V),(∀ u,T u≠0) ∧ ∀ z : Sphere m,T (diskPoint z)=F (diskPoint z) := by
  let K := Metric.closedBall (0 : CriticalEmbedding.E m) 1
  let B : Set (Disk m) := {u | u.val∈Metric.sphere 0 1}
  have hK : IsCompact K := isCompact_closedBall _ _
  letI : CompactSpace (Disk m) := isCompact_iff_compactSpace.mp hK
  have coeDisk : Continuous (Subtype.val : Disk m → CriticalEmbedding.E m) := continuous_subtype_val
  have hB : IsCompact B := (isClosed_sphere.preimage coeDisk).isCompact
  have fit : MapsTo F B (univ \ ({0}:Set V)) := fun u hu =>
    ⟨mem_univ _,fun eq => edge ⟨u.val,hu⟩ eq⟩
  have src : smoothImagesIn K univ (fun i => i<Module.finrank ℝ V) :=
    smoothImagesIn.of_domain_dimension K (by simpa [CriticalEmbedding.E] using dim)
  obtain ⟨H,W,ch,_,all,_,fixed,_,apart⟩ := smoothImagesIn.relative_compact_test
    (X := CriticalEmbedding.E m) (Y := V) (S := ({0} : Set V)) (T := univ) (V := univ)
    (b := Module.finrank ℝ V) (zeroImageCover (V := V)) isOpen_univ (isOpen_univ.sdiff isClosed_singleton)
    K hK src B hB F F.continuous (fun _ => mem_univ _) fit 1 zero_lt_one
  have finalCont : Continuous (fun u : Disk m => H (1,u)) :=
    ch.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨fun u => H (1,u),finalCont⟩,fun u => apart u,?_⟩
  intro z
  exact fixed 1 (diskPoint z) (all (show diskPoint z ∈ B from z.property))

abbrev NormLevel (V : Type*) [NormedAddCommGroup V] (r : ℝ) := {v : V // ‖v‖=r}

/-- Prescribed-radius sphere filling in the exact range `m<finrank V`.
The constructed disk retains the input boundary pointwise. -/
theorem normLevel_diskExtensions {d : ℕ} (fee : d<Module.finrank ℝ V) {r : ℝ} (positive : 0<r) :
    DiskExtensions d (NormLevel V r) := by
  intro m dm f
  let F : C(Sphere m,V) := ⟨fun s => (f s).val,continuous_subtype_val.comp f.continuous⟩
  obtain ⟨base,_,bound⟩ := vector_disk_extension F
  obtain ⟨T,hT,side⟩ := remove_zero_on_disk (dm.trans_lt fee) base (by
    intro s eq
    have h := (f s).property
    have zero : (f s).val=0 := (bound s).symm.trans eq
    rw [zero,norm_zero] at h
    exact positive.ne' h.symm)
  let v (u : Disk m) := (r/‖T u‖) • T u
  have cv : Continuous v := (continuous_const.div T.continuous.norm (fun u => norm_ne_zero_iff.mpr (hT u))).smul T.continuous
  have energy (u : Disk m) : ‖v u‖=r := by
    change ‖(r / ‖T u‖) • T u‖ = r
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg positive.le (norm_nonneg _)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hT u))]
  refine ⟨⟨fun u => ⟨v u,energy u⟩,cv.subtype_mk _⟩,fun s => Subtype.ext ?_⟩
  change (r/‖T (diskPoint s)‖) • T (diskPoint s)=(f s).val
  rw [side,bound]
  change (r/‖(f s).val‖) • (f s).val=(f s).val
  rw [(f s).property,div_self positive.ne',one_smul]

end AvoidZero

section Families

variable {L P F : Type*} [Fintype L] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- One disk for the entire small or enlarged parameter. Each finite label
uses its own given radius. The second factor may be precisely the chosen
finite polynomial vector space, with its original coefficient indexing. -/
theorem ambient_energy_product_extensions (R : L → ℝ) (positive : ∀ i,0<R i) {d : ℕ}
    (dim : d<Module.finrank ℝ F) :
    DiskExtensions d (EnergySphereProduct (V := F) R) ∧ DiskExtensions d ((EnergySphereProduct (V := F) R) × P) := by
  have small : DiskExtensions d (EnergySphereProduct (V := F) R) := by
    intro m dm f
    have familyCont : Continuous (fun z : Sphere m => (f z).val) :=
      continuous_subtype_val.comp f.continuous
    have evalCont (i : L) : Continuous (fun v : L → F => v i) := continuous_apply i
    let read (i : L) : C(Sphere m,NormLevel F (R i)) :=
      ⟨fun z => ⟨(f z).val i,(f z).property i⟩,((evalCont i).comp familyCont).subtype_mk _⟩
    choose G fixed using fun i => normLevel_diskExtensions (V := F) (d := d) (r := R i)
      dim (positive i) m dm (read i)
    let T : C(Disk m,EnergySphereProduct (V := F) R) :=
      ⟨fun u => ⟨fun i => (G i u).val,fun i => (G i u).property⟩,
        (continuous_pi fun i => continuous_subtype_val.comp (G i).continuous).subtype_mk _⟩
    refine ⟨T,fun s => Subtype.ext (funext fun i => ?_)⟩
    exact congrArg Subtype.val (fixed i s)
  refine ⟨small,?_⟩
  intro m dm f
  obtain ⟨C,eq⟩ := small m dm ⟨fun s => (f s).1,continuous_fst.comp f.continuous⟩
  obtain ⟨T,_,poly⟩ := vector_disk_extension (⟨fun s => (f s).2,continuous_snd.comp f.continuous⟩ : C(Sphere m,P))
  exact ⟨⟨fun u => (C u,T u),C.continuous.prodMk T.continuous⟩,fun s => Prod.ext (eq s) (poly s)⟩

end Families
end CriticalEmbedding.Coefficients.ColorCarrier

set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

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
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

open ColorCarrier

variable {f : M → ReferenceAmbient n} (x : M) {J : Type*} [Fintype J]
local notation "Nrm" => normalSpace (I := I₀) f
local notation "Small" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x))
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)

/-- Exact ambient dimension of the four-column coefficient at the original
reference immersion. -/
theorem fourColumnNormal_dimension (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) :
    Module.finrank ℝ (EnergyColumnSpace (Nrm x))=4*(n-1) := by
  have normalRank : Module.finrank ℝ (Nrm x)=n-1 :=
    referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x hiRef
  calc
    Module.finrank ℝ (EnergyColumnSpace (Nrm x)) = Module.finrank ℝ (Fin 4 → Nrm x) :=
      (WithLp.linearEquiv 2 ℝ (Fin 4 → Nrm x)).finrank_eq
    _ = ∑ _i : Fin 4, Module.finrank ℝ (Nrm x) :=
      Module.finrank_pi_fintype ℝ (M := fun _ : Fin 4 => Nrm x)
    _ = 4*(n-1) := by simp [normalRank,nsmul_eq_mul]

/-- Both uncut energy spaces extend all true sphere maps of dimension at
most `n+2`. The chosen polynomial labels act on the same old stress fiber.
When the boundary polynomial is zero the small filling can be included as
the zero-polynomial filling in the large space. -/
theorem original_ambient_extensions (hn : 3≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
    (R : OldLine n → ℝ) (positive : ∀ i,0<R i) :
    DiskExtensions (n+3) (Small R) ∧ DiskExtensions (n+3) ((Small R) × Pol) ∧
      (∀ m,m≤n+3 → ∀ u : C(Sphere m,Small R),∃ v : C(Disk m,(Small R) × Pol),
        (∀ z,v (diskPoint z)=(u z,0)) ∧ ∀ t,(v t).2=0) := by
  have fee : n+3<Module.finrank ℝ (EnergyColumnSpace (Nrm x)) := by
    rw [fourColumnNormal_dimension x hiRef]
    omega
  letI : InnerProductSpace ℝ (EnergyColumnSpace (Nrm x)) :=
    inferInstanceAs (InnerProductSpace ℝ (PiLp 2 (fun _ : Fin 4 => Nrm x)))
  obtain ⟨small,large⟩ := ambient_energy_product_extensions (L := OldLine n)
    (F := EnergyColumnSpace (Nrm x)) (P := Pol) (d := n+3) R positive fee
  refine ⟨small,large,?_⟩
  intro m hm u
  obtain ⟨v,fixed⟩ := small m hm u
  exact ⟨⟨fun t => (v t,0),v.continuous.prodMk continuous_const⟩,fun z => Prod.ext (fixed z) rfl,fun _ => rfl⟩

theorem original_ambient_spheres (hn : 3≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
    (R : OldLine n → ℝ) (positive : ∀ i,0<R i) :
    SphereNullhomotopies (n+3) (Small R) ∧ SphereNullhomotopies (n+3) ((Small R) × Pol) := by
  obtain ⟨small,large,_⟩ := original_ambient_extensions (n := n) (M := M) (f := f) (J := J)
    x hn hiRef R positive
  exact ⟨sphereNullhomotopies_of_diskExtensions small,sphereNullhomotopies_of_diskExtensions large⟩

#print axioms CriticalEmbedding.Coefficients.ColorCarrier.remove_zero_on_disk
#print axioms CriticalEmbedding.Coefficients.ColorCarrier.normLevel_diskExtensions
#print axioms fourColumnNormal_dimension
#print axioms original_ambient_extensions
#print axioms original_ambient_spheres
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial


