import CriticalEmbedding.Coefficients.NativeRelativeHurewiczDisks
import CriticalEmbedding.Coefficients.GoodDiskExtensions
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # The first relative homotopy range of the original good inclusion

Filling a given boundary in the small space gives a second disk. The
two disks form caps of the same solid cylinder; the side is the fixed
original boundary. Filling this entire cylinder in the large space
requires just one more disk dimension. The construction applies to the
actual zero-polynomial inclusion at each slow parameter.
-/
noncomputable section
open Set Function Filter Metric
open scoped Classical Topology BigOperators

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

abbrev Cylinder (m : ℕ) := unitInterval × Disk m
def onCylinderRim {m : ℕ} (p : Cylinder m) : Prop := p.1=0 ∨ ‖p.2.val‖=1 ∨ p.1=1
abbrev CylinderRim (m : ℕ) := {p : Cylinder m // onCylinderRim p}

private abbrev V (m : ℕ) := ℝ × CriticalEmbedding.E m
private abbrev Cell (m : ℕ) := ↥(closedBall (0 : V m) 1)

private theorem cell_bounds {m : ℕ} (v : Cell m) : |v.val.1|≤1 ∧ ‖v.val.2‖≤1 := by
  have b := v.property
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at b
  exact b

private def centerTime (t : unitInterval) : ℝ := 2*(t:ℝ)-1

private theorem centerTime_abs (t : unitInterval) : |centerTime t|≤1 := by
  rw [abs_le]
  unfold centerTime
  constructor <;> linarith [t.property.1,t.property.2]

private def stretch {m : ℕ} (p : Cylinder m) : Cell m := ⟨(centerTime p.1,p.2.val),by
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  exact ⟨centerTime_abs _,by simpa only [Metric.mem_closedBall,dist_zero_right] using p.2.property⟩⟩

private def compress {m : ℕ} (v : Cell m) : Cylinder m :=
  (⟨(v.val.1+1)/2,by have b := abs_le.mp (cell_bounds v).1; constructor <;> linarith⟩,
   ⟨v.val.2,by simpa only [Metric.mem_closedBall,dist_zero_right] using (cell_bounds v).2⟩)

private def stretched (m : ℕ) : Cylinder m ≃ₜ Cell m where
  toFun := stretch
  invFun := compress
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change ((2*(p.1:ℝ)-1)+1)/2=p.1
      ring
    · rfl
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · change 2*((v.val.1+1)/2)-1=v.val.1
      ring
    · rfl
  continuous_toFun := (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := (((((continuous_fst.comp continuous_subtype_val).add continuous_const).div_const 2)).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private theorem stretch_boundary {m : ℕ} (p : Cylinder m) : ‖(stretch p).val‖=1 ↔ onCylinderRim p := by
  have bound : ‖p.2.val‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using p.2.property
  change max |centerTime p.1| ‖p.2.val‖=1 ↔ _
  have ends : |centerTime p.1|=1 ↔ p.1=0 ∨ p.1=1 := by
    constructor
    · intro h
      by_cases nonneg : 0≤centerTime p.1
      · right
        rw [abs_of_nonneg nonneg] at h
        apply Subtype.ext
        change 2*(p.1:ℝ)-1=1 at h
        change (p.1:ℝ)=1
        linarith
      · left
        rw [abs_of_neg (lt_of_not_ge nonneg)] at h
        apply Subtype.ext
        change -(2*(p.1:ℝ)-1)=1 at h
        change (p.1:ℝ)=0
        linarith
    · rintro (e|e) <;> rw [e] <;> norm_num [centerTime]
  constructor
  · intro h
    rcases le_total |centerTime p.1| ‖p.2.val‖ with le|le
    · exact Or.inr (Or.inl ((max_eq_right le).symm.trans h))
    · rcases ends.mp ((max_eq_left le).symm.trans h) with t|t
      · exact Or.inl t
      · exact Or.inr (Or.inr t)
  · rintro (t|norm|t)
    · rw [ends.mpr (Or.inl t),max_eq_left bound]
    · rw [norm,max_eq_right (centerTime_abs _)]
    · rw [ends.mpr (Or.inr t),max_eq_left bound]

/-- The complete cylinder with its two caps and side is a Euclidean
disk with its ordinary unit sphere in exactly the next dimension. -/
theorem cylinder_coordinates (m : ℕ) :
    ∃ e : Cylinder m ≃ₜ Disk (m+1),∀ p,(e p).val∈sphere 0 1 ↔ onCylinderRim p := by
  let S := closedBall (0 : V m) 1
  let L : V m ≃L[ℝ] CriticalEmbedding.E (m+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,CriticalEmbedding.E,Module.finrank_prod,Nat.add_comm])
  let h := L.toHomeomorph
  let D := h '' S
  have comp : IsCompact D := (isCompact_closedBall _ _).image h.continuous
  have conv : Convex ℝ D := (convex_closedBall (𝕜 := ℝ) _ _).linear_image L.toLinearMap
  have inside : (interior S).Nonempty := by
    rw [show interior S=ball 0 1 from interior_closedBall 0 one_ne_zero]
    exact ⟨0,mem_ball_self zero_lt_one⟩
  have nonempty : (interior D).Nonempty := by
    rw [show interior D=h '' interior S from (h.image_interior S).symm]
    exact inside.image h
  obtain ⟨g,_,dg,eg⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall conv nonempty comp.isBounded
  rw [comp.isClosed.closure_eq] at dg
  let T := h.trans g
  have disk (z : V m) : T z∈closedBall 0 1 ↔ z∈S := by
    change g (h z)∈closedBall 0 1 ↔ z∈S
    rw [← dg,g.injective.mem_set_image,h.injective.mem_set_image]
  have rim (z : V m) : T z∈sphere 0 1 ↔ ‖z‖=1 := by
    change g (h z)∈sphere 0 1 ↔ ‖z‖=1
    rw [← eg,g.injective.mem_set_image,show frontier D=h '' frontier S from (h.image_frontier S).symm,
      h.injective.mem_set_image,show frontier S=sphere 0 1 from frontier_closedBall 0 one_ne_zero,mem_sphere_zero_iff_norm]
  let toDisk : Cell m ≃ₜ Disk (m+1) :=
    { toFun := fun v => ⟨T v.val,(disk _).mpr v.property⟩
      invFun := fun w => ⟨T.symm w.val,(disk _).mp (by simpa only [T.apply_symm_apply] using w.property)⟩
      left_inv := fun v => Subtype.ext (T.symm_apply_apply _)
      right_inv := fun w => Subtype.ext (T.apply_symm_apply _)
      continuous_toFun := (T.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (T.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨(stretched m).trans toDisk,fun p => (rim (stretch p).val).trans (stretch_boundary p)⟩

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- Glue two prescribed caps that have the same boundary. On the whole
side of the cylinder, use the original map constantly in time. -/
theorem cap_map (f g : C(Disk m,X)) (same : ∀ s : Sphere m,f (diskPoint s)=g (diskPoint s)) :
    ∃ B : C(CylinderRim m,X),
      (∀ p : CylinderRim m,p.val.1=0 ∨ ‖p.val.2.val‖=1 → B p=f p.val.2) ∧
      ∀ p : CylinderRim m,p.val.1=1 → B p=g p.val.2 := by
  let U : Bool → Set (CylinderRim m) := fun i => if i then {p | p.val.1=1} else {p | p.val.1=0 ∨ ‖p.val.2.val‖=1}
  have tm : Continuous (fun p : CylinderRim m => p.val.1) := continuous_fst.comp continuous_subtype_val
  have pos : Continuous (fun p : CylinderRim m => p.val.2) := continuous_snd.comp continuous_subtype_val
  have closed : ∀ i,IsClosed (U i) := by
    intro i
    cases i
    · exact (isClosed_eq tm continuous_const).union (isClosed_eq (continuous_subtype_val.comp pos).norm continuous_const)
    · exact isClosed_eq tm continuous_const
  have covers (p : CylinderRim m) : ∃ i,p∈U i := by
    rcases p.property with t|n|t
    · exact ⟨false,Or.inl t⟩
    · exact ⟨false,Or.inr n⟩
    · exact ⟨true,t⟩
  let F (i : Bool) : C(U i,X) := (if i then g else f).comp
    ⟨fun p : U i => p.val.val.2,pos.comp continuous_subtype_val⟩
  have agree (p : CylinderRim m) (a : p∈U false) (b : p∈U true) : f p.val.2=g p.val.2 := by
    rcases a with t|n
    · exact (zero_ne_one (t.symm.trans b)).elim
    · exact same ⟨p.val.2.val,mem_sphere_zero_iff_norm.mpr n⟩
  obtain ⟨B,eq⟩ := paste_closed U closed covers F (by
    intro p i j a b
    cases i <;> cases j
    · rfl
    · exact agree p a b
    · exact (agree p b a).symm
    · rfl)
  exact ⟨B,fun p h => eq p false h,fun p h => eq p true h⟩

/-- Extension across the cylinder is performed by the large disk
extension in dimension m+1. All three traces hold pointwise. -/
theorem homotopy_caps {d : ℕ} (large : DiskExtensions d X) (room : m+1≤d)
    (f g : C(Disk m,X)) (same : ∀ s : Sphere m,f (diskPoint s)=g (diskPoint s)) :
    ∃ H : C(unitInterval × Disk m,X),(∀ v,H (0,v)=f v) ∧ (∀ v,H (1,v)=g v) ∧
      ∀ t s,H (t,diskPoint s)=f (diskPoint s) := by
  obtain ⟨e,edge⟩ := cylinder_coordinates m
  obtain ⟨B,fixed,top⟩ := cap_map f g same
  let atRim (s : Sphere (m+1)) : CylinderRim m := ⟨e.symm (diskPoint s),(edge _).mp (by
    rw [e.apply_symm_apply]; exact s.property)⟩
  have cont : Continuous atRim := (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  obtain ⟨G,extends⟩ := large (m+1) room (B.comp ⟨atRim,cont⟩)
  let H := G.comp e.toContinuousMap
  have value (p : CylinderRim m) : H p.val=B p := by
    let s : Sphere (m+1) := ⟨(e p.val).val,(edge _).mpr p.property⟩
    have e' : atRim s=p := Subtype.ext (e.symm_apply_apply p.val)
    exact (extends s).trans (congrArg B e')
  refine ⟨H,fun v => (value ⟨(0,v),Or.inl rfl⟩).trans (fixed _ (Or.inl rfl)),
    fun v => (value ⟨(1,v),Or.inr (Or.inr rfl)⟩).trans (top _ rfl),?_⟩
  intro t s
  have len : ‖(diskPoint s).val‖=1 := mem_sphere_zero_iff_norm.mp s.property
  exact (value ⟨(t,diskPoint s),Or.inr (Or.inl len)⟩).trans (fixed _ (Or.inr len))

/-- The small extension fills the original boundary. The large extension
then gives the relative homotopy of this same disk into the small space. -/
theorem relative_of_disk_extensions (A : Set X) {d : ℕ} (small : DiskExtensions d A) (large : DiskExtensions (d+1) X) :
    RelativeDiskContractions d A := by
  intro m room f side
  let rim : C(Sphere m,A) := ⟨fun s => ⟨f (diskPoint s),side s⟩,(f.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  obtain ⟨g,boundary⟩ := small m room rim
  let cap : C(Disk m,X) := ⟨fun v => (g v).val,continuous_subtype_val.comp g.continuous⟩
  obtain ⟨H,start,stop,trace⟩ := homotopy_caps large (by omega : m+1≤d+1) f cap
    (fun s => (congrArg Subtype.val (boundary s)).symm)
  refine ⟨H,start,?_,?_⟩
  · intro v
    rw [stop v]
    exact (g v).property
  · intro t s
    rw [trace t s]
    exact side s

/-- The polynomial-zero locus inside the enlarged space has the genuine
small topology, with no choice of representatives. -/
def zeroSlice {U P : Type*} [TopologicalSpace U] [TopologicalSpace P] [Zero P] (good : Set (U×P)) :
    {u : U // (u,0)∈good} ≃ₜ {q : good // q.val.2=0} where
  toFun u := ⟨⟨(u.val,0),u.property⟩,rfl⟩
  invFun q := ⟨q.val.val.1,by
    have eq : (q.val.val.1,0)=q.val.val := Prod.ext rfl q.property.symm
    exact eq.symm ▸ q.val.property⟩
  left_inv _ := rfl
  right_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl q.property.symm))
  continuous_toFun := ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ColorCarrier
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

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J]
  (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => (extChartAt I₀ x x,v,s.val : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Dir" => originalNominatedDirection D raw z m ρ sf θ d ds δ C code ε x s c


variable (R : OldLine n → ℝ)
local notation "SphereFamily" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Compression" => fullEnergyCompression D raw z m ρ sf θ d ds δ C code ε x s c

local notation "Small" => prescribedSmallGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
local notation "Large" => prescribedEnergyGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)

local notation "ZeroPol" => ({q : Large | Prod.snd (Subtype.val q)=0})

/-- At this slow point the original zero-polynomial good subspace has
relative disk contractions through the stated initial range. This uses
the established codimension count on both good spaces. -/
theorem original_good_relative_range
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    RelativeDiskContractions (n-n/20-1) ZeroPol ∧
      ∀ endpoint : Large,SphereNullhomotopies (n-n/20-1) (PathFiber ZeroPol endpoint) := by
  obtain ⟨small,large,_,_⟩ := original_good_fiber_disk_extensions (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b R
    metric hn inj κ frames hR hf hsol
  let h : Small ≃ₜ ZeroPol := RelativeDisks.zeroSlice Large
  have move : DiskExtensions (n-n/20) ZeroPol := SingularCone.transport_extensions h small
  have room : (n-n/20-1)+1≤n-n/20 := by omega
  have rel : RelativeDiskContractions (n-n/20-1) ZeroPol :=
    RelativeDisks.relative_of_disk_extensions ZeroPol (fun k hk => move k (hk.trans (Nat.sub_le _ _)))
      (fun k hk => large k (hk.trans room))
  exact ⟨rel,fun ep => pathFiber_of_relative_disks ep rel⟩

#print axioms CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.cylinder_coordinates
#print axioms CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.homotopy_caps
#print axioms CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.relative_of_disk_extensions
#print axioms original_good_relative_range
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

