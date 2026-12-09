import CriticalEmbedding.Endpoint.SignedSheetAssembly
import CriticalEmbedding.Endpoint.RealSliceDimension
import CriticalEmbedding.SignedPencils.P03.CubicBadSheetElection
import CriticalEmbedding.SignedPencils.P03.CubicGoodSheetOpen

/-!
# Sequential group election on the installed signed sheet

The affine Schur patch and its material covectors are retained when switching
from the full installed operator to the residual map on held forms. The same
stress and sheet are used for all groups. The moving earlier weak spaces are
handled by the projective weak-rank theorem. The square-root loss and both
earlier-span dimensions are paid before any material or register choices.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set Module Manifold Submodule Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open Coefficients Coefficients.Continuation Incidence CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open SignedPencilScratch (kernelForm rightAt leftAt weakReading)
open scoped Classical ContDiff Topology BigOperators AtlasParameterInstances InnerProductSpace Matrix TensorProduct

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev groupGraphOpen {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (D V : Submodule ℝ A) (U : Set (D →L[ℝ] V)) : Prop := IsOpen U

/-- Number of groups on each of the two signed sheets at exact corank 96. -/
def installedGroupCount (n : ℕ) : ℕ := n/(17*96)

/-- Use the explicit quarter-root real-slice budget throughout. The affine
left incidence includes the two extra scalar parameters in its stricter
comparison. The last inequality pays the bad products over all groups. -/
theorem realSlice_signedGroup_fees {n J d : ℕ} (hn : realSliceDimensionThreshold ≤ n)
    (hJ : J ≤ 13603*ceilSqrt n) (hd : d+96*96+1 = n/9) :
    SignedGroupDimensionBounds n J ∧
    96*installedGroupCount n+n < d+(97*n)/100 ∧
    2*installedGroupCount n+J < d ∧
    2*n+n/20 < 3916*installedGroupCount n := by
  have hlarge := (fixedDimensionThreshold_covers (realSlice_fixed hn)).1
  have hscale := realSlice_scale hn
  unfold sqrtAllowance at hscale
  have hfloor : 1000*(96^2+17*96+1) ≤ n := by omega
  have hleft := (signedGroupDimension_affine_left hfloor (H := 96*(n/(17*96))) le_rfl).2
  have hfinal := (fixedDimensionNumerics (realSlice_fixed hn)).allGroups
  have hb : SignedGroupDimensionBounds n J := by
    unfold SignedGroupDimensionBounds
    refine ⟨by decide, ?_, ?_, ?_, ?_, hfinal⟩ <;> norm_num1 at hfloor ⊢ <;> omega
  have hweak := hb.2.2.2.2.1
  unfold installedGroupCount
  exact ⟨hb, by omega, by omega, hfinal⟩

section Installed

variable {n : ℕ} {X S F Y I : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
  {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
  {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
  {R : PencilStressCoordinates n →ₗ[ℝ] Y}

local notation "W₀" => measuredHeldForms b B
local notation "C₀" => measuredHeldResidual b B (R.domRestrict B.ker)
local notation "Cov" => StrongDual ℝ X

/-- Full shape stresses and stresses in the residual held map are related
by the two original row identifications. -/
def InstalledPencilRows.groupKernel (a : InstalledPencilRows j C b B R) : C.ker ≃ₗ[ℝ] (C₀).ker :=
  a.kernelEquiv.trans (measuredStressKernelEquiv b B (R.domRestrict B.ker))

theorem InstalledPencilRows.groupForm (a : InstalledPencilRows j C b B R) (q : C.ker) :
    kernelForm W₀ C₀ (a.groupKernel q) = physicalStressBilinear j C q := by
  change pencilStressReading b (a.source q.val) = _
  exact (a.form q).symm

/-- The two right vectors are covectors in the original ambient space.
Their vanishing is invariant under the installed left-coordinate change. -/
theorem InstalledPencilRows.groupRight (a : InstalledPencilRows j C b B R) (u : Cov) :
    (mixedStressPencil j C u).ker = rightAt W₀ C₀ u :=
  (a.right u).trans (measuredRightKernel_eq b B (R.domRestrict B.ker) u)

def InstalledPencilRows.groupLeft (a : InstalledPencilRows j C b B R) (u : Cov) :
    (mixedStressRieszPencil j C u).rangeᗮ ≃ₗ[ℝ] leftAt W₀ C₀ u :=
  (a.left u).trans (measuredLeftKernelEquiv b B (R.domRestrict B.ker) u)

@[simp] theorem InstalledPencilRows.groupLeft_val (a : InstalledPencilRows j C b B R) (u : Cov)
    (z : (mixedStressRieszPencil j C u).rangeᗮ) :
    (a.groupLeft u z : (C₀).ker) = a.groupKernel (z : C.ker) := rfl

theorem InstalledPencilRows.group_surjective (a : InstalledPencilRows j C b B R)
    (hC : Function.Surjective C) : Function.Surjective C₀ :=
  measuredHeldResidual_surjective b B (R.domRestrict B.ker) (a.surjective_iff.mp hC).2

theorem installedHeld_symm (q : W₀) (v w : Cov) :
    (q : LinearMap.BilinForm ℝ Cov) v w = (q : LinearMap.BilinForm ℝ Cov) w v := by
  obtain ⟨t, rfl⟩ := (measuredHeldEquiv b B).surjective q
  exact materialStress_symm t.val _ _

/-- Read a held form back as an actual source tensor for the full shape. -/
def InstalledPencilRows.groupHeldSource (a : InstalledPencilRows j C b B R) : W₀ →ₗ[ℝ] S :=
  a.source.symm.toLinearMap.comp (B.ker.subtype.comp (measuredHeldEquiv b B).symm.toLinearMap)

theorem InstalledPencilRows.groupHeldSource_spec (a : InstalledPencilRows j C b B R)
    (w : W₀) : pencilStressReading b (a.source (a.groupHeldSource w)) = (w : LinearMap.BilinForm ℝ Cov) := by
  obtain ⟨t,rfl⟩ := (measuredHeldEquiv b B).surjective w
  simp [InstalledPencilRows.groupHeldSource]

/-- Every actual held vector sees its original residual value in the
installed target, with the held coordinates identically zero. -/
theorem InstalledPencilRows.groupHeldSource_target (a : InstalledPencilRows j C b B R) (w : W₀) :
    a.target (C (a.groupHeldSource w)) = (0, C₀ w) := by
  obtain ⟨t,rfl⟩ := (measuredHeldEquiv b B).surjective w
  rw [a.stack]
  simp [InstalledPencilRows.groupHeldSource, t.property]

/-- The actual left-radical rank cost is transported through the same
kernel isomorphism. It is distinct from the ordinary inertia cutoff. -/
theorem InstalledPencilRows.groupRank (a : InstalledPencilRows j C b B R)
    (h : ∀ q : C.ker, q ≠ 0 → (97*n)/100 ≤ finrank ℝ (physicalStressBilinear j C q).range) :
    ∀ t : (C₀).ker, t ≠ 0 → (97*n)/100 ≤ finrank ℝ (kernelForm W₀ C₀ t).range := by
  intro t ht
  obtain ⟨q, rfl⟩ := a.groupKernel.surjective t
  rw [a.groupForm q]
  exact h q (fun hz => ht ((congrArg (fun v : C.ker => a.groupKernel v) hz).trans
    a.groupKernel.toLinearMap.map_zero))

/-- Double annihilation in the original held coefficient rows. The map
also works for distinct coordinates representing the same covector. -/
def coefficientDoubleKernel (b : Basis (Fin n) ℝ Cov)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (u v : Cov) :
    Submodule ℝ B.ker :=
  ((((pencilStressReading b).flip u).comp B.ker.subtype).prod
    (((pencilStressReading b).flip v).comp B.ker.subtype)).ker

def coefficientDoubleKernelEquiv (u v : Cov) :
    coefficientDoubleKernel b B u v ≃ₗ[ℝ] doubleStressKernel W₀ u v :=
  (measuredHeldEquiv b B).ofSubmodules _ _ (by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hq
      obtain ⟨z,rfl⟩ := (measuredHeldEquiv b B).surjective q
      exact ⟨z,hq,rfl⟩)

/-- At a point outside the earlier radical failures at least 95 independent
weak directions survive in the actual residual quotient. -/
theorem PhysicalSheetPoint.groupWeakRank (a : InstalledPencilRows j C b B R)
    (hC : Function.Surjective C) {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov}
    {l : StrongDual ℝ Cov} {u : Cov} (z : PhysicalSheetPoint j C q s 96 D l u)
    (earlier : Submodule ℝ (Module.Dual ℝ Y))
    (he : finrank ℝ (earlierRight W₀ C₀ earlier u) ≤ 1) :
    95 ≤ finrank ℝ (earlier.mkQ.comp (weakReading W₀ C₀ (a.group_surjective hC) u)).range := by
  have hh := quotientWeakReading_finrank W₀ C₀ (a.group_surjective hC) earlier u
  have right : finrank ℝ (rightAt W₀ C₀ u) = 96 :=
    (congrArg (fun K : Submodule ℝ Cov => finrank ℝ K) (a.groupRight u).symm).trans z.right
  omega

/-- Ambient coordinates on a single local exact-96 sheet, including the
full Schur submersion at each point in its image. -/
structure InstalledGroupChart (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] F)
    (q : C.ker) (s : ℝ) (D : Submodule ℝ Cov) (l : StrongDual ℝ Cov) (ξ : Cov) where
  d : ℕ
  dimension : d + 96*96 + 1 = finrank ℝ D
  φ : (Fin d → ℝ) → Cov
  read : Cov →L[ℝ] (Fin d → ℝ)
  offset : Fin d → ℝ
  U : Set (Fin d → ℝ)
  openU : IsOpen U
  zero_mem : 0 ∈ U
  origin : φ 0 = ξ
  smooth : ContDiffOn ℝ ∞ φ U
  read_eq : ∀ y ∈ U, read (φ y) + offset = y
  point : ∀ y ∈ U, PhysicalSheetPoint j C q s 96 D l (φ y)

/-- The original sheet readout is on the tangent hyperplane. Extend it
by a projection and subtract its value at the actual affine basepoint. -/
theorem installedGroupChart_of_patch (a : InstalledPencilRows j C b B R)
    {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (hp : InstalledSheetPatch a q s 96 D l ξ) :
    Nonempty (InstalledGroupChart j C q s D l ξ) := by
  obtain ⟨_,_,_,d,hd,φ,read,U,O,hU,hU₀,_,_,hφ₀,hφan,_,_,hread,hpts⟩ := hp
  let T := materialChartTangent D l
  obtain ⟨V,hTV⟩ := T.exists_isCompl
  let π : Cov →L[ℝ] T := (T.projectionOnto V hTV).toContinuousLinearMap
  let rd := read.comp π
  let ψ := fun y => ξ + (φ y : Cov)
  have hsmooth : ContDiffOn ℝ ∞ ψ U := by
    apply contDiffOn_const.add
    exact T.subtypeL.contDiff.comp_contDiffOn (hφan.contDiffOn hU.uniqueDiffOn)
  refine ⟨⟨d,hd,ψ,rd,-rd ξ,U,hU,hU₀,by simp [ψ,hφ₀],hsmooth,?_,fun y hy => (hpts y hy).1⟩⟩
  intro y hy
  have hπ : π (φ y : Cov) = φ y := T.projectionOnto_apply_left hTV (φ y)
  change read (π (ξ + (φ y : Cov))) + -(read (π ξ)) = y
  rw [map_add,hπ,map_add,hread y hy]
  abel

/-- The affine patch image, so membership identifies the same chart even
when the ambient signed locus has multiple branches. -/
def InstalledGroupChart.carrier {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (P : InstalledGroupChart j C q s D l ξ) : Set Cov := P.φ '' P.U

theorem InstalledGroupChart.materialPoint {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov}
    {l : StrongDual ℝ Cov} {ξ : Cov} (P : InstalledGroupChart j C q s D l ξ)
    {u : Cov} (hu : u ∈ P.carrier) : PhysicalSheetPoint j C q s 96 D l u := by
  obtain ⟨y,hy,rfl⟩ := hu
  exact P.point y hy

/-- A complex discrete minor using actual left Riesz stresses and both
complexified right covectors of the same full operator. -/
def InstalledCubicAt (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] F)
    (β : I → Cov) (mask : I → ℝ) (u : Cov) : Prop :=
  ∃ L : Basis (Fin 96) ℝ (mixedStressRieszPencil j C u).rangeᗮ,
    ∃ z : Fin 2 → ℂ ⊗[ℝ] (mixedStressPencil j C u).ker,
      span ℂ (Set.range (complexMaskedCubicColumn (mixedStressPencil j C u).ker
        (fun k => physicalStressBilinear j C (L k : C.ker)) β mask z)) = ⊤

theorem InstalledPencilRows.groupCubic (a : InstalledPencilRows j C b B R)
    (β : I → Cov) (mask : I → ℝ) (u : Cov) (hc : InstalledCubicAt j C β mask u) :
    ∃ L : Basis (Fin 96) ℝ (leftAt W₀ C₀ u),
      ∃ z : Fin 2 → ℂ ⊗[ℝ] rightAt W₀ C₀ u,
        span ℂ (Set.range (complexMaskedCubicColumn (rightAt W₀ C₀ u)
          (fun k => kernelForm W₀ C₀ (L k : (C₀).ker)) β mask z)) = ⊤ := by
  obtain ⟨L,hc⟩ := hc
  refine ⟨L.map (a.groupLeft u), ?_⟩
  have hf (k : Fin 96) : kernelForm W₀ C₀ ((L.map (a.groupLeft u)) k : (C₀).ker) =
      physicalStressBilinear j C (L k : C.ker) := a.groupForm _
  simp only [hf]
  rwa [← a.groupRight u]

/-- At an exact-96 point the basis-independent held failure is precisely
failure of all complex cubic pairs in the full physical pencil. -/
theorem PhysicalSheetPoint.installedCubic_iff (a : InstalledPencilRows j C b B R)
    {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {u : Cov}
    (pt : PhysicalSheetPoint j C q s 96 D l u) (β : I → Cov) (mask : I → ℝ) :
    InstalledCubicAt j C β mask u ↔ ¬ allPairsCubicFailure W₀ C₀ u β mask := by
  constructor
  · intro hh
    obtain ⟨L,hL⟩ := a.groupCubic β mask u hh
    exact (not_allPairsCubicFailure_iff_in_left_basis W₀ C₀ u β mask L).mpr hL
  · intro hh
    let L := finBasisOfFinrankEq ℝ _ pt.left
    let H := L.map (a.groupLeft u)
    have hp := (not_allPairsCubicFailure_iff_in_left_basis W₀ C₀ u β mask H).mp hh
    have he (k : Fin 96) :
        kernelForm W₀ C₀ (H k : (C₀).ker) = physicalStressBilinear j C (L k : C.ker) := a.groupForm _
    simp only [he] at hp
    refine ⟨L,?_⟩
    rwa [a.groupRight u]

/-- A joint geometric slice cover on the physical pencil supplies exactly
A's intrinsic bad-chart input. Its fiber dimension from the plane cut is
compared directly with the free coordinates of the same Schur chart. -/
def InstalledGroupChart.physicalBadCharts (a : InstalledPencilRows j C b B R)
    {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (P : InstalledGroupChart j C q s D l ξ)
    (hn : realSliceDimensionThreshold ≤ n) (hD : finrank ℝ D = n/9)
    (β : I → Cov) (mask : I → ℝ) {ι : Type*}
    (m : ι → ℕ) (Z : ∀ i, Set (Fin (m i) → ℝ)) (bad : ∀ i, (Fin (m i) → ℝ) → Cov)
    (hdiff : ∀ i, DifferentiableOn ℝ (bad i) (Z i)) (hcost : ∀ i, m i ≤ n/9-96^2-2)
    (hcover : ∀ y ∈ P.U, ¬ InstalledCubicAt j C β mask (P.φ y) → ∃ i, P.φ y ∈ bad i '' Z i) :
    IntrinsicCubicBadCharts W₀ C₀ β mask P.φ P.U ι where
  m := m
  Z := Z
  bad := bad
  differentiable := hdiff
  dim_lt i := by
    have hbig := (fixedDimensionThreshold_covers (realSlice_fixed hn)).1
    have hdim := P.dimension.trans hD
    have hfee := hcost i
    omega
  covers y hy hbad := hcover y hy (fun hc => ((P.point y hy).installedCubic_iff a β mask).mp hc hbad)

/-- Export the actual Schur sheet to A's projective election. All entries
other than the change of stress coordinates come directly from this patch. -/
def InstalledGroupChart.exactSheet (a : InstalledPencilRows j C b B R)
    {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (P : InstalledGroupChart j C q s D l ξ) :
    ExactSignedProjectiveSheet W₀ C₀ (a.groupKernel q) s P.carrier 96 where
  d := P.d
  φ := P.φ
  read := P.read
  offset := P.offset
  ell := l.toLinearMap
  U := P.U
  openU := P.openU
  nonemptyU := ⟨0,P.zero_mem⟩
  smooth := P.smooth
  read_eq := P.read_eq
  normalized := fun y hy => (P.point y hy).coordinate
  onSheet := fun y hy => ⟨y,hy,rfl⟩
  signed := by
    intro y hy
    rw [a.groupForm]
    exact (P.point y hy).sign
  rightDimension := by
    intro y hy
    rw [← a.groupRight]
    exact (P.point y hy).right

theorem installed_cotangent_finrank (b : Basis (Fin n) ℝ Cov) : finrank ℝ Cov = n :=
  b.equivFun.finrank_eq.trans (by simp)

theorem InstalledPencilRows.groupSquare (a : InstalledPencilRows j C b B R)
    (hn : realSliceDimensionThreshold ≤ n) (hC : Function.Surjective C)
    (hY : finrank ℝ Y = n-1) : finrank ℝ (C₀).ker = finrank ℝ Cov := by
  have hc := C.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hC,finrank_top] at hc
  rw [← a.groupKernel.finrank_eq,installed_cotangent_finrank b]
  have hd := a.dimension (realSlice_fixed hn) hY
  rw [sheetModelDimension b] at hd
  omega

/-- A discrete witness at a single physical sheet point supplies the open
cubic patch on which earlier weak spaces can subsequently be excluded. -/
theorem InstalledGroupChart.projective_of_one_cubic (a : InstalledPencilRows j C b B R)
    {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (P : InstalledGroupChart j C q s D l ξ)
    (hn : realSliceDimensionThreshold ≤ n) (hC : Function.Surjective C) (hY : finrank ℝ Y = n-1)
    (β : I → Cov) (mask : I → ℝ) (x : Fin P.d → ℝ) (hx : x ∈ P.U)
    (hc : InstalledCubicAt j C β mask (P.φ x)) :
    ∃ sheet : SignedGroupProjectiveSheet W₀ C₀ (a.groupKernel q) s P.carrier β mask 96,
      sheet.d = P.d := by
  let A := P.exactSheet a
  obtain ⟨L,hpair⟩ := a.groupCubic β mask _ hc
  have hgood := (not_allPairsCubicFailure_iff_in_left_basis W₀ C₀ (P.φ x) β mask L).mpr hpair
  obtain ⟨V,hV,hxV,hVU,hcubic⟩ := exists_cubic_good_subpatch W₀ C₀ β mask
    (a.groupSquare hn hC hY) P.φ P.U P.openU P.smooth.continuousOn A.rightDimension x hx hgood
  refine ⟨{
    d := P.d, φ := P.φ, read := P.read, offset := P.offset, ell := l.toLinearMap,
    U := V, openU := hV, nonemptyU := ⟨x,hxV⟩, smooth := P.smooth.mono hVU,
    read_eq := fun y hy => P.read_eq y (hVU hy),
    normalized := fun y hy => A.normalized y (hVU hy),
    onSheet := fun y hy => A.onSheet y (hVU hy),
    signed := fun y hy => A.signed y (hVU hy),
    rightDimension := fun y hy => A.rightDimension y (hVU hy), complexCubic := ?_ },rfl⟩
  intro y hy
  let physical := finBasisOfFinrankEq ℝ (mixedStressRieszPencil j C (P.φ y)).rangeᗮ
    (P.point y (hVU hy)).left
  let L := physical.map (a.groupLeft (P.φ y))
  exact ⟨L,hcubic y hy L⟩

/-- Two geometric range conditions on the installed table. The first is
the high whole-form rank after restriction to the residual kernel. The
second is measured in the original held slots at two independent covectors. -/
structure InstalledGroupRankBounds (a : InstalledPencilRows j C b B R) : Prop where
  whole : ∀ q : C.ker, q ≠ 0 → (97*n)/100 ≤ finrank ℝ (physicalStressBilinear j C q).range
  two : ∀ u v : Cov, LinearIndependent ℝ ![u,v] →
    finrank ℝ (coefficientDoubleKernel b B u v) ≤ 13603*ceilSqrt n

theorem InstalledGroupRankBounds.heldDouble {a : InstalledPencilRows j C b B R}
    (h : InstalledGroupRankBounds a) (u v : Cov) (hi : LinearIndependent ℝ ![u,v]) :
    finrank ℝ (doubleStressKernel W₀ u v) ≤ 13603*ceilSqrt n := by
  rw [← (coefficientDoubleKernelEquiv (b := b) (B := B) u v).finrank_eq]
  exact h.two u v hi

/-- One nonvanishing complex minor suffices on this one physical sheet.
No tuple of good point choices or earlier weak spaces is required. -/
theorem InstalledGroupChart.step_of_one_cubic (a : InstalledPencilRows j C b B R)
    {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (P : InstalledGroupChart j C q s D l ξ)
    (hn : realSliceDimensionThreshold ≤ n) (hC : Function.Surjective C) (hY : finrank ℝ Y = n-1)
    (hD : finrank ℝ D = n/9) (h : InstalledGroupRankBounds a)
    (β : I → Cov) (mask : I → ℝ) (x : Fin P.d → ℝ) (hx : x ∈ P.U)
    (hc : InstalledCubicAt j C β mask (P.φ x)) :
    SignedGroupStep W₀ C₀ (a.group_surjective hC) (a.groupKernel q) s P.carrier β mask 96
      (installedGroupCount n) := by
  obtain ⟨A,hA⟩ := P.projective_of_one_cubic a hn hC hY β mask x hx hc
  obtain ⟨_,hl,hw,_⟩ := realSlice_signedGroup_fees hn (le_refl (13603*ceilSqrt n)) (P.dimension.trans hD)
  have hW := measuredHeldForms_finrank b B (realSlice_fixed hn) (a.surjective_iff.mp hC).1
  apply signedGroupStep_of_projective_sheet W₀ C₀ (a.group_surjective hC) (a.groupKernel q) s P.carrier
    β mask 96 ((97*n)/100) (installedGroupCount n) (13603*ceilSqrt n) A
  · rwa [installed_cotangent_finrank b]
  · exact installedHeld_symm (b := b) (B := B)
  · decide
  · exact a.groupRank h.whole
  · exact h.heldDouble
  · rwa [installed_cotangent_finrank b,hA]
  · rwa [hA]

/-- A dimension-small chart cover of the original all-pairs failures is
also sufficient. All elected points carry avoidance of this very cover. -/
theorem InstalledGroupChart.step_avoiding (a : InstalledPencilRows j C b B R)
    {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (P : InstalledGroupChart j C q s D l ξ)
    (hn : realSliceDimensionThreshold ≤ n) (hC : Function.Surjective C) (hY : finrank ℝ Y = n-1)
    (hD : finrank ℝ D = n/9) (h : InstalledGroupRankBounds a)
    (β : I → Cov) (mask : I → ℝ) {ι : Type*} [Countable ι]
    (A : IntrinsicCubicBadCharts W₀ C₀ β mask P.φ P.U ι) :
    SignedGroupStep W₀ C₀ (a.group_surjective hC) (a.groupKernel q) s (A.goodPart P.carrier) β mask 96
      (installedGroupCount n) := by
  obtain ⟨_,hl,hw,_⟩ := realSlice_signedGroup_fees hn (le_refl (13603*ceilSqrt n)) (P.dimension.trans hD)
  have hW := measuredHeldForms_finrank b B (realSlice_fixed hn) (a.surjective_iff.mp hC).1
  exact signedGroupStep_outside_cubic_bad_charts W₀ C₀ (a.group_surjective hC) (a.groupKernel q) s
    P.carrier β mask 96 ((97*n)/100) (installedGroupCount n) (13603*ceilSqrt n) (P.exactSheet a) A
    (by rwa [installed_cotangent_finrank b]) (a.groupSquare hn hC hY) (installedHeld_symm (b := b) (B := B)) (by decide)
    (a.groupRank h.whole) h.heldDouble (by
      change 96*installedGroupCount n + finrank ℝ Cov < P.d + (97*n)/100
      rwa [installed_cotangent_finrank b]) (by
      change 2*installedGroupCount n + 13603*ceilSqrt n < P.d
      exact hw)

/-- Read any original stress tensor, including off the residual kernel,
with the nominated pair of material covectors. -/
def groupTensorReading (j : S ≃ₗ[ℝ] SymmetricSquare X) (u : Cov) : Cov →ₗ[ℝ] Module.Dual ℝ S where
  toFun w := (u.comp ((contractionKernelCovectorOperator j.toLinearMap) w)).toLinearMap
  map_add' v w := by
    ext z
    change u (contractionKernelCovectorEval (j z) (v+w)) = _
    rw [map_add,map_add] <;> rfl
  map_smul' r v := by
    ext z
    change u (contractionKernelCovectorEval (j z) (r • v)) = _
    rw [map_smul,map_smul] <;> rfl

private def groupSection (C : S →L[ℝ] F) (hC : Function.Surjective C) : F →ₗ[ℝ] S :=
  (C.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hC)).choose

private theorem groupSection_spec (C : S →L[ℝ] F) (hC : Function.Surjective C) (v : F) :
    C (groupSection C hC v) = v :=
  DFunLike.congr_fun (C.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hC)).choose_spec v

/-- Riesz representation in the complete physical target. A right inverse
of the shape can be used to compute it since the true reading kills its kernel. -/
def InstalledPencilRows.groupNormal (_a : InstalledPencilRows j C b B R)
    (hC : Function.Surjective C) (u : Cov) : rightAt W₀ C₀ u →ₗ[ℝ] F :=
  readingRiesz.toLinearMap.comp ((groupSection C hC).dualMap.comp
    ((groupTensorReading j u).comp (rightAt W₀ C₀ u).subtype))

theorem InstalledPencilRows.groupNormal_spec (a : InstalledPencilRows j C b B R)
    (hC : Function.Surjective C) (u : Cov) (w : rightAt W₀ C₀ u) (z : S) :
    ⟪a.groupNormal hC u w,C z⟫_ℝ = u (contractionKernelCovectorEval (j z) (w : Cov)) := by
  change ⟪readingRiesz _, C z⟫_ℝ = _
  rw [readingRiesz_inner]
  let f := groupTensorReading j u (w : Cov)
  change f (groupSection C hC (C z)) = f z
  apply sub_eq_zero.mp
  rw [← map_sub]
  have hz : groupSection C hC (C z) - z ∈ C.ker := by
    change C (_-z) = 0
    rw [map_sub,groupSection_spec,sub_self]
  have hw : (w : Cov) ∈ (mixedStressPencil j C u).ker := (a.groupRight u).symm ▸ w.property
  exact (mem_mixedStressPencil_ker_iff j C u w).mp hw _ hz

/-- Finite held-basis tests for the full tensor frame. Comparisons restricted
to the shape kernel determine the pencil; normalization in the full physical
normal also reads the tensors in the remaining held source directions. -/
def InstalledPencilRows.heldTensorEntries (a : InstalledPencilRows j C b B R) : Prop :=
  ∀ z : B.ker, ∀ i k : Fin n,
    (b i) (contractionKernelCovectorEval (j (a.source.symm z.val)) (b k)) =
      pencilStressReading b z.val (b i) (b k)

/-- The finite entries used to install a tensor basis already imply the
held comparison for every surviving coefficient combination. -/
theorem InstalledPencilRows.heldTensorEntries_of_basis (a : InstalledPencilRows j C b B R)
    (hread : ∀ t (i k : Fin n),
      (b i) (contractionKernelCovectorEval (j (a.source.symm (Pi.single t 1))) (b k)) =
        pencilStressReading b (Pi.single t 1) (b i) (b k)) : a.heldTensorEntries := by
  intro z i k
  let L := (groupTensorReading j (b i) (b k)).comp a.source.symm.toLinearMap
  let H := ((pencilStressReading b).flip (b i)).flip (b k)
  have hsingle (t) : L (Pi.single t 1) = H (Pi.single t 1) := hread t i k
  have hsum : (∑ t, z.val t • Pi.single t (1 : ℝ)) = z.val := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  change L z.val = H z.val
  rw [← hsum]
  simp only [map_sum,map_smul,hsingle]

theorem InstalledPencilRows.groupNormal_on_held (a : InstalledPencilRows j C b B R)
    (hC : Function.Surjective C) (hrows : a.heldTensorEntries) (u : Cov) (w : rightAt W₀ C₀ u) (t : W₀) :
    ⟪a.groupNormal hC u w,C (a.groupHeldSource t)⟫_ℝ = (t : LinearMap.BilinForm ℝ Cov) u w := by
  obtain ⟨z,rfl⟩ := (measuredHeldEquiv b B).surjective t
  rw [a.groupNormal_spec]
  let x := a.source.symm z.val
  have hz : a.groupHeldSource (measuredHeldEquiv b B z) = x := by simp [InstalledPencilRows.groupHeldSource,x]
  rw [hz]
  let T := physicalStressBilinear j (0 : S →L[ℝ] F) (⟨x,by simp⟩ : (0 : S →L[ℝ] F).ker)
  have he : T = pencilStressReading b z.val := by
    apply b.ext
    intro i
    apply b.ext
    intro k
    exact hrows z i k
  exact congrArg (fun Q : LinearMap.BilinForm ℝ Cov => Q u (w : Cov)) he

/-- The data retained after the sequential elections. Normalization uses
the full physical row coefficient. Both the global left family and the
global weak readings are attached to precisely the same marks. -/
structure InstalledGroupFrames (a : InstalledPencilRows j C b B R) (hC : Function.Surjective C)
    (q : C.ker) (s : ℝ) (sheet : Set Cov) (β : I → Cov) (mask : I → ℝ) where
  mark : Fin (installedGroupCount n) → SignedGroupMark W₀ C₀ (a.groupKernel q) s sheet β mask 96
  left_independent : LinearIndependent ℝ (fun i : Fin (installedGroupCount n) × Fin 96 =>
    (a.groupKernel.symm ((mark i.1).leftVector i.2) : C.ker))
  frame : Fin (installedGroupCount n) → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)
  normal : ∀ g, Orthonormal ℝ (a.groupNormal hC (mark g).u ∘ reframe (mark g).rightPair (frame g))
  weak_independent : LinearIndependent ℝ (fun i : Fin (installedGroupCount n) × Fin 2 =>
    weakReading W₀ C₀ (a.group_surjective hC) (mark i.1).u (reframe (mark i.1).rightPair (frame i.1) i.2))
  cubic : ∀ g, span ℝ (Set.range (fun i => mask i • markedCubicColumn
    (fun k => physicalStressBilinear j C (a.groupKernel.symm ((mark g).leftVector k)))
    (fun ν => (reframe (mark g).rightPair (frame g) ν).val) (β i))) = ⊤

private theorem group_independent_after_equiv {A V K : Type*}
    [AddCommMonoid A] [Module ℝ A] [AddCommMonoid V] [Module ℝ V]
    (e : A ≃ₗ[ℝ] V) (f : K → A) (independent : LinearIndependent ℝ f) :
    LinearIndependent ℝ (fun i ↦ e (f i)) :=
  independent.map_injOn e.toLinearMap e.injective.injOn

private theorem installed_reframed_cubic (a : InstalledPencilRows j C b B R)
    (q : C.ker) (s : ℝ) (sheet : Set Cov) (β : I → Cov) (mask : I → ℝ)
    (v : SignedGroupMark W₀ C₀ (a.groupKernel q) s sheet β mask 96)
    (frame : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ))
    (cubic : span ℝ (Set.range (fun i ↦ mask i • markedCubicColumn
      (fun k ↦ kernelForm W₀ C₀ (v.leftVector k))
      (fun ν ↦ (reframe v.rightPair frame ν).val) (β i))) = ⊤) :
    span ℝ (Set.range (fun i ↦ mask i • markedCubicColumn
      (fun k ↦ physicalStressBilinear j C (a.groupKernel.symm (v.leftVector k)))
      (fun ν ↦ (reframe v.rightPair frame ν).val) (β i))) = ⊤ := by
  have forms : (fun k : Fin 96 ↦ physicalStressBilinear j C (a.groupKernel.symm (v.leftVector k))) =
      (fun k ↦ kernelForm W₀ C₀ (v.leftVector k)) := by
    funext k
    exact (a.groupForm (a.groupKernel.symm (v.leftVector k))).symm.trans
      (congrArg (kernelForm W₀ C₀) (a.groupKernel.apply_symm_apply (v.leftVector k)))
  exact forms.symm ▸ cubic

private def InstalledPencilRows.normalizedGroupWitness (a : InstalledPencilRows j C b B R)
    (hC : Function.Surjective C) (q : C.ker) (s : ℝ) (sheet : Set Cov) (β : I → Cov) (mask : I → ℝ) : Prop :=
  ∃ v : Fin (installedGroupCount n) → SignedGroupMark W₀ C₀ (a.groupKernel q) s sheet β mask 96,
    LinearIndependent ℝ (fun i : Fin (installedGroupCount n) × Fin 96 ↦ (v i.1).leftVector i.2) ∧
    ∃ A : Fin (installedGroupCount n) → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
      let pair := fun g ↦ reframe (v g).rightPair (A g)
      (∀ g, Orthonormal ℝ (a.groupNormal hC (v g).u ∘ pair g)) ∧
      LinearIndependent ℝ (fun i : Fin (installedGroupCount n) × Fin 2 ↦
        weakReading W₀ C₀ (a.group_surjective hC) (v i.1).u (pair i.1 i.2)) ∧
      ∀ g, span ℝ (Set.range (fun i ↦ mask i • markedCubicColumn
        (fun k ↦ kernelForm W₀ C₀ ((v g).leftVector k)) (fun ν ↦ (pair g ν).val) (β i))) = ⊤

private theorem InstalledPencilRows.normalizedGroupWitness_of_steps [Fintype I] (a : InstalledPencilRows j C b B R)
    (hC : Function.Surjective C) (hrows : a.heldTensorEntries)
    (q : C.ker) (s : ℝ) (sheet : Set Cov) (β : I → Cov) (mask : I → ℝ)
    (step : SignedGroupStep W₀ C₀ (a.group_surjective hC) (a.groupKernel q) s sheet β mask 96
      (installedGroupCount n)) : a.normalizedGroupWitness hC q s sheet β mask :=
  exists_normalized_independent_signed_groups (X := Cov) (N := F) (J := I)
    W₀ C₀ (a.group_surjective hC) (a.groupKernel q) s sheet β mask
    96 (installedGroupCount n) step (C.toLinearMap.comp a.groupHeldSource) (a.groupNormal hC)
    (fun u _ w t ↦ a.groupNormal_on_held hC hrows u w t)

section NormalizedFrameFields
variable {a : InstalledPencilRows j C b B R} {hC : Function.Surjective C}
    {q : C.ker} {s : ℝ} {sheet : Set (StrongDual ℝ X)}
    {β : I → StrongDual ℝ X} {mask : I → ℝ}
    (data : a.normalizedGroupWitness hC q s sheet β mask)

private def normalizedMarks :
    Fin (installedGroupCount n) → SignedGroupMark W₀ C₀ (a.groupKernel q) s sheet β mask 96 :=
  Classical.choose data

private def normalizedFrames :
    Fin (installedGroupCount n) → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  Classical.choose (Classical.choose_spec data).2

private theorem normalizedMarks_independent :
    LinearIndependent ℝ (fun i : Fin (installedGroupCount n) × Fin 96 ↦
      ((normalizedMarks data) i.1).leftVector i.2) :=
  (Classical.choose_spec data).1

private theorem installed_group_left_independent
    (v : Fin (installedGroupCount n) → SignedGroupMark W₀ C₀ (a.groupKernel q) s sheet β mask 96)
    (independent : LinearIndependent ℝ (fun i : Fin (installedGroupCount n) × Fin 96 ↦
      (v i.1).leftVector i.2)) :
    LinearIndependent ℝ (fun i : Fin (installedGroupCount n) × Fin 96 ↦
      a.groupKernel.symm ((v i.1).leftVector i.2)) :=
  group_independent_after_equiv (A := (C₀).ker) (V := C.ker) (K := Fin (installedGroupCount n) × Fin 96)
    a.groupKernel.symm (fun i ↦ (v i.1).leftVector i.2) independent

private theorem normalizedMarks_left :
    LinearIndependent ℝ (fun i : Fin (installedGroupCount n) × Fin 96 ↦
      a.groupKernel.symm (((normalizedMarks data) i.1).leftVector i.2)) :=
  installed_group_left_independent (a := a) (q := q) (s := s) (sheet := sheet) (β := β) (mask := mask)
    (normalizedMarks data) (normalizedMarks_independent data)

private theorem normalizedFrames_orthonormal (g : Fin (installedGroupCount n)) :
    Orthonormal ℝ (a.groupNormal hC ((normalizedMarks data) g).u ∘
      reframe ((normalizedMarks data) g).rightPair (normalizedFrames data g)) :=
  (Classical.choose_spec (Classical.choose_spec data).2).1 g

private theorem normalizedFrames_weak :
    LinearIndependent ℝ (fun i : Fin (installedGroupCount n) × Fin 2 ↦
      weakReading W₀ C₀ (a.group_surjective hC) ((normalizedMarks data) i.1).u
        (reframe ((normalizedMarks data) i.1).rightPair (normalizedFrames data i.1) i.2)) :=
  (Classical.choose_spec (Classical.choose_spec data).2).2.1

private theorem normalizedFrames_cubic (g : Fin (installedGroupCount n)) :
    span ℝ (Set.range (fun i ↦ mask i • markedCubicColumn
      (fun k ↦ physicalStressBilinear j C (a.groupKernel.symm (((normalizedMarks data) g).leftVector k)))
      (fun ν ↦ (reframe ((normalizedMarks data) g).rightPair (normalizedFrames data g) ν).val) (β i))) = ⊤ :=
  installed_reframed_cubic a q s sheet β mask (normalizedMarks data g) (normalizedFrames data g)
    ((Classical.choose_spec (Classical.choose_spec data).2).2.2 g)

end NormalizedFrameFields

private theorem InstalledPencilRows.frames_of_normalizedGroupWitness (a : InstalledPencilRows j C b B R)
    (hC : Function.Surjective C) (q : C.ker) (s : ℝ) (sheet : Set Cov) (β : I → Cov) (mask : I → ℝ)
    (data : a.normalizedGroupWitness hC q s sheet β mask) : Nonempty (InstalledGroupFrames a hC q s sheet β mask) :=
  ⟨InstalledGroupFrames.mk (a := a) (hC := hC) (q := q) (s := s) (sheet := sheet) (β := β) (mask := mask)
    (normalizedMarks data) (normalizedMarks_left data) (normalizedFrames data) (normalizedFrames_orthonormal data)
    (normalizedFrames_weak data) (normalizedFrames_cubic data)⟩

theorem InstalledPencilRows.frames_of_steps [Fintype I] (a : InstalledPencilRows j C b B R)
    (hC : Function.Surjective C) (hrows : a.heldTensorEntries)
    (q : C.ker) (s : ℝ) (sheet : Set Cov) (β : I → Cov) (mask : I → ℝ)
    (step : SignedGroupStep W₀ C₀ (a.group_surjective hC) (a.groupKernel q) s sheet β mask 96
      (installedGroupCount n)) : Nonempty (InstalledGroupFrames a hC q s sheet β mask) :=
  a.frames_of_normalizedGroupWitness hC q s sheet β mask
    (a.normalizedGroupWitness_of_steps hC hrows q s sheet β mask step)

/-- Membership in the physical left cokernel of the same point. -/
theorem InstalledGroupFrames.left_mem {a : InstalledPencilRows j C b B R} {hC : Function.Surjective C}
    {q : C.ker} {s : ℝ} {sheet : Set Cov} {β : I → Cov} {mask : I → ℝ}
    (f : InstalledGroupFrames a hC q s sheet β mask) (g : Fin (installedGroupCount n)) (k : Fin 96) :
    a.groupKernel.symm ((f.mark g).leftVector k) ∈ (mixedStressRieszPencil j C (f.mark g).u).rangeᗮ := by
  let z := (a.groupLeft (f.mark g).u).symm ((f.mark g).leftBasis k)
  have he : a.groupKernel (z : C.ker) = (f.mark g).leftVector k := by
    exact (a.groupLeft_val (f.mark g).u z).symm.trans
      (congrArg Subtype.val ((a.groupLeft (f.mark g).u).apply_symm_apply ((f.mark g).leftBasis k)))
  rw [← he,LinearEquiv.symm_apply_apply]
  exact z.property

theorem InstalledGroupFrames.right_mem {a : InstalledPencilRows j C b B R} {hC : Function.Surjective C}
    {q : C.ker} {s : ℝ} {sheet : Set Cov} {β : I → Cov} {mask : I → ℝ}
    (f : InstalledGroupFrames a hC q s sheet β mask) (g : Fin (installedGroupCount n)) (i : Fin 2) :
    (reframe (f.mark g).rightPair (f.frame g) i).val ∈ (mixedStressPencil j C (f.mark g).u).ker := by
  rw [a.groupRight]
  exact (reframe (f.mark g).rightPair (f.frame g) i).property

/-- The attained dimensions are exactly the two cardinalities on the
original stress and normal spaces. -/
theorem InstalledGroupFrames.span_dimensions {a : InstalledPencilRows j C b B R} {hC : Function.Surjective C}
    {q : C.ker} {s : ℝ} {sheet : Set Cov} {β : I → Cov} {mask : I → ℝ}
    (f : InstalledGroupFrames a hC q s sheet β mask) :
    finrank ℝ (span ℝ (Set.range fun i : Fin (installedGroupCount n) × Fin 96 =>
      a.groupKernel.symm ((f.mark i.1).leftVector i.2))) = 96*installedGroupCount n ∧
    finrank ℝ (span ℝ (Set.range fun i : Fin (installedGroupCount n) × Fin 2 =>
      weakReading W₀ C₀ (a.group_surjective hC) (f.mark i.1).u
        (reframe (f.mark i.1).rightPair (f.frame i.1) i.2))) = 2*installedGroupCount n := by
  exact ⟨by simpa [Nat.mul_comm] using finrank_span_eq_card f.left_independent,
    by simpa [Nat.mul_comm] using finrank_span_eq_card f.weak_independent⟩

/-- Either a physical minor on this patch or a cover of its intrinsic
all-pairs failures supplies the simultaneous election. The second conclusion
also remembers which bad images were avoided by every original mark. -/
structure InstalledPatchGroups.{uBad} (a : InstalledPencilRows j C b B R) (hC : Function.Surjective C)
    (q : C.ker) (s : ℝ) {D : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (P : InstalledGroupChart j C q s D l ξ) (β : I → Cov) (mask : I → ℝ) : Prop where
  atCubic : (∃ x ∈ P.U, InstalledCubicAt j C β mask (P.φ x)) →
    Nonempty (InstalledGroupFrames a hC q s P.carrier β mask)
  offImages : ∀ {ι : Type uBad} [Countable ι] (A : IntrinsicCubicBadCharts W₀ C₀ β mask P.φ P.U ι),
    Nonempty (InstalledGroupFrames a hC q s (A.goodPart P.carrier) β mask)

theorem InstalledGroupChart.groups.{uBad} [Fintype I] (a : InstalledPencilRows j C b B R)
    {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (P : InstalledGroupChart j C q s D l ξ)
    (hn : realSliceDimensionThreshold ≤ n) (hC : Function.Surjective C) (hY : finrank ℝ Y = n-1)
    (hD : finrank ℝ D = n/9) (h : InstalledGroupRankBounds a) (hrows : a.heldTensorEntries)
    (β : I → Cov) (mask : I → ℝ) : InstalledPatchGroups.{_,_,_,_,_,uBad} a hC q s P β mask := by
  constructor
  · rintro ⟨x,hx,hc⟩
    exact a.frames_of_steps hC hrows q s P.carrier β mask (P.step_of_one_cubic a hn hC hY hD h β mask x hx hc)
  · intro ι _ A
    exact a.frames_of_steps hC hrows q s (A.goodPart P.carrier) β mask
      (P.step_avoiding a hn hC hY hD h β mask A)

/-- All marks in the selected subpatch are genuine signed physical sheet
points, with the same original target, normal block and two kernels. -/
theorem InstalledGroupChart.frame_points (a : InstalledPencilRows j C b B R)
    {q : C.ker} {s : ℝ} {D : Submodule ℝ Cov} {l : StrongDual ℝ Cov} {ξ : Cov}
    (P : InstalledGroupChart j C q s D l ξ) {hC : Function.Surjective C}
    {β : I → Cov} {mask : I → ℝ} {sheet : Set Cov} (hsheet : sheet ⊆ P.carrier)
    (f : InstalledGroupFrames a hC q s sheet β mask) :
    ∀ g, PhysicalSheetPoint j C q s 96 D l (f.mark g).u ∧
      finrank ℝ (measuredRightKernel b B (R.domRestrict B.ker) (f.mark g).u) = 96 ∧
      finrank ℝ (measuredLeftKernel b B (R.domRestrict B.ker) (f.mark g).u) = 96 := by
  intro g
  have pt := P.materialPoint (hsheet (f.mark g).onSheet)
  exact ⟨pt,by rw [← a.right]; exact pt.right,
    (a.left (f.mark g).u).finrank_eq.symm.trans pt.left⟩

/-- The group construction is available on each genuine sufficiently small
sheet on the high-node arc. The nominated test plane and the projective
affine chart are fixed for the entire arc. -/
def InstalledGroupArc.{uBad} (a : InstalledPencilRows j C b B R) (hC : Function.Surjective C)
    (q : C.ker) (s : ℝ) (D T : Submodule ℝ Cov) (β : I → Cov) (mask : I → ℝ) : Prop :=
  ∃ (u : T) (l : StrongDual ℝ Cov), ‖u‖ = 1 ∧ ‖l‖ = 1 ∧ l u = 1 ∧
    0 < s*mixedStressPencil j C u u q ∧
    96 ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
    96 ≤ finrank ℝ (mixedStressRieszPencil j C u).rangeᗮ ∧
    ∃ γ : ℝ → materialChartTangent D l, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), let ξ := (u : Cov) + (γ t : Cov)
        ∃ P : InstalledGroupChart j C q s D l ξ, InstalledPatchGroups.{_,_,_,_,_,uBad} a hC q s P β mask

theorem InstalledPencilRows.groupArc.{uBad} [Fintype I] (a : InstalledPencilRows j C b B R)
    (hn : realSliceDimensionThreshold ≤ n) (hC : Function.Surjective C) (hY : finrank ℝ Y = n-1)
    {q : C.ker} {s : ℝ} {D T : Submodule ℝ Cov} (hD : finrank ℝ D = n/9)
    (h : InstalledGroupRankBounds a) (hrows : a.heldTensorEntries) (β : I → Cov) (mask : I → ℝ)
    (harc : InstalledSheetArc a q s 96 D T) : InstalledGroupArc.{_,_,_,_,_,uBad} a hC q s D T β mask := by
  obtain ⟨u,l,hu,hl,hlu,hsg,hr,hlft,γ,hγ,han,hnear⟩ := harc
  refine ⟨u,l,hu,hl,hlu,hsg,?_,?_,γ,hγ,han,?_⟩
  · rwa [a.right]
  · rwa [(a.left u).finrank_eq]
  filter_upwards [hnear] with t ht
  obtain ⟨P⟩ := installedGroupChart_of_patch a ht
  exact ⟨P,P.groups a hn hC hY hD h hrows β mask⟩

/-- The whole signed graph window and its smaller transverse test planes
use the original residual map and the same nominated actual stress. -/
def InstalledSignedGroupFamily.{uBad} (a : InstalledPencilRows j C b B R) (hC : Function.Surjective C)
    (q : C.ker) (s : ℝ) (β : I → Cov) (mask : I → ℝ) : Prop :=
  ∃ D V : Submodule ℝ Cov, IsCompl D V ∧ finrank ℝ D = n/9 ∧
    ∃ U : Set (D →L[ℝ] V), groupGraphOpen D V U ∧ 0 ∈ U ∧ ∀ L ∈ U,
      let P := testPlaneGraph D V L
      finrank ℝ P = n/9 ∧ StressDefiniteOn j C q s P ∧
      (∃ u : P, ‖u‖ = 1 ∧ 0 < s*mixedStressPencil j C u u q ∧
        96 ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
        96 ≤ finrank ℝ (mixedStressRieszPencil j C u).rangeᗮ) ∧
      (GoodMaterialTest j C 96 P → InstalledGroupArc.{_,_,_,_,_,uBad} a hC q s P P β mask) ∧
      ∀ T : Submodule ℝ Cov, T ≤ P → finrank ℝ T = SignedPencilScratch.pencilTestDim 96 n+1 →
        GoodMaterialTest j C 96 T → InstalledGroupArc.{_,_,_,_,_,uBad} a hC q s P T β mask

theorem InstalledPencilRows.groups_of_signed_family.{uBad} [Fintype I] (a : InstalledPencilRows j C b B R)
    (hn : realSliceDimensionThreshold ≤ n) (hC : Function.Surjective C) (hY : finrank ℝ Y = n-1)
    (h : InstalledGroupRankBounds a) (hrows : a.heldTensorEntries) (β : I → Cov) (mask : I → ℝ)
    {q : C.ker} {s : ℝ} (hs : InstalledSignedSheetFamily a q s 96) :
    InstalledSignedGroupFamily.{_,_,_,_,_,uBad} a hC q s β mask := by
  obtain ⟨D,V,hDV,hD,U,hU,h₀,hall⟩ := hs
  refine ⟨D,V,hDV,hD,U,hU,h₀,?_⟩
  intro L hL
  obtain ⟨hd,hdef,⟨u,hu,hsg,hr,hl⟩,whole,small⟩ := hall L hL
  refine ⟨hd,hdef,⟨u,hu,hsg,?_,?_⟩,?_,?_⟩
  · rwa [a.right]
  · rwa [(a.left u).finrank_eq]
  · intro hg
    exact a.groupArc hn hC hY hd h hrows β mask (whole hg)
  · intro T hT hdim hg
    exact a.groupArc hn hC hY hd h hrows β mask (small T hT hdim hg)

end Installed

section Material

variable {n : ℕ} {V H M N D Site S F J : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] [Countable D] [Fintype J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Both signs arise from the already elected material scalar field. For
each chosen signed plane its genuine Schur transversality produces the
physical group chart; its intrinsic cubic failure cover or one physical
cubic minor supplies all sequential groups there. -/
theorem MaterialRankInertia.signedGroupFamilies.{uBadPos,uBadNeg}
    {g : N → M → ℝ} {joint : Fin (2*(n/2)) ↪ N} {basic : Fin (n/20) ↪ N}
    {color : Fin (2*(n/2)) → Bool} {count : D → ℕ} {live : ∀ d, Fin (count d) ↪ N}
    {active : D → Finset Site} {name : Site → Finset (Fin (2*(n/2)))}
    (hreal : MaterialRankInertia I g joint basic color count live active name)
    (hn : realSliceDimensionThreshold ≤ n) (hdim : finrank ℝ V = n)
    (x : M) (d : D) (ref : M → EuclideanSpace ℝ (Fin (2*n-1)))
    (href : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n-1))) ref x))
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] F)
    (b : Basis (Fin n) ℝ (StrongDual ℝ V))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (R : PencilStressCoordinates n →ₗ[ℝ] (normalSpace (I := I) ref x))
    (a : InstalledPencilRows (X := V) j C b B R) (hC : Function.Surjective C) (q : C.ker) (hq : q ≠ 0)
    (hord : ∀ i, IsMeasuredSquare b B (mvfderiv I (g (live d i)) x))
    (hsingle : ∀ i, ({i} : Finset _) ∉ (active d).image name → IsMeasuredSquare b B (mvfderiv I (g (joint i)) x))
    (hpair : ∀ i k, i ≠ k → color i = color k → ({i,k} : Finset _) ∉ (active d).image name →
      IsMeasuredSquare b B (mvfderiv I (g (joint i)) x + mvfderiv I (g (joint k)) x))
    (h : InstalledGroupRankBounds a) (hrows : a.heldTensorEntries)
    (β : J → StrongDual ℝ V) (mask : J → ℝ) :
    InstalledSignedGroupFamily.{_,_,_,_,_,uBadPos} a hC q 1 β mask ∧
      InstalledSignedGroupFamily.{_,_,_,_,_,uBadNeg} a hC q (-1) β mask := by
  have fixed := realSlice_fixed hn
  have hY := pencil_referenceNormal_finrank fixed hdim ref x href
  obtain ⟨hp,hm⟩ := hreal.signedSheetFamilies fixed hdim x d ref href j C b B R a hC q hq
    hord hsingle hpair 96 (by decide) le_rfl
  exact ⟨a.groups_of_signed_family hn hC hY h hrows β mask hp,
    a.groups_of_signed_family hn hC hY h hrows β mask hm⟩

end Material

end CriticalEmbedding.Endpoint
