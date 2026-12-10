import CriticalEmbedding.SignedPencils.P03.OriginalSignedProjectiveSheet
import CriticalEmbedding.SignedPencils.P03.NestedDefiniteFrames
import CriticalEmbedding.SignedPencils.P02.RealPencilCorank
import CriticalEmbedding.SignedPencils.P03.MaterialAngularFailureCover

/-!
# One material pencil from its exceptional cones to all signed groups

The small test frame is the restriction of the elected larger definite
frame. The high-corank point is found in that restriction, opened inside
the larger frame and normalized there. The cubic failure equations are
sliced on the same frame before the left and weak exclusions choose the
group points. All of these operations use the original held pencil.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule SignedPencilScratch GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01
open scoped ContDiff InnerProductSpace

universe u

variable {X : Type u} {E I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private local instance msgaSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ
private local instance msgaKerAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) : AddCommGroup C.ker :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- The quadratic reading used to choose the definite plane is exactly
the original stress evaluated twice on the direction. -/
def materialStressQuadratic (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (C : W →ₗ[ℝ] E) (τ : C.ker) : QuadraticForm ℝ X :=
  (kernelForm W C τ).toQuadraticMap

@[simp] theorem materialStressQuadratic_apply (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (C : W →ₗ[ℝ] E) (τ : C.ker) (x : X) :
    materialStressQuadratic W C τ x = kernelForm W C τ x x := rfl

/-- An unrestricted intrinsic Schur map is the normal derivative of
the canonical Riesz pencil on the entire original direction space. -/
private theorem full_schur_onto_of_top
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (A : X →L[ℝ] (X →L[ℝ] H)) (x : X)
    (h : Function.Surjective ((rankQNormalBlock (A x)).comp (A.comp (⊤ : Submodule ℝ X).subtypeL))) :
    Function.Surjective ((rankQNormalBlock (A x)).comp A) := by
  intro z
  obtain ⟨v,hv⟩ := h z
  exact ⟨(v : X), hv⟩

theorem material_full_schur_onto
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (x : X)
    (h : Function.Surjective (intrinsicTerminalSchur W ⊤ C x)) :
    Function.Surjective ((rankQNormalBlock (W := CubicKernelCoordinates C.ker)
      (materialKernelRieszPencil W C x)).comp (materialKernelRieszPencil W C)) :=
  full_schur_onto_of_top (materialKernelRieszPencil W C) x
    ((materialKernelRieszPencil_normal W C ⊤ x).mpr h)

/-- The normal derivative on an injective frame gives the normal on
its actual range. This keeps the allowed plane attached to that frame. -/
theorem frame_normal_onto_range
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {k : ℕ} (A : X →L[ℝ] (X →L[ℝ] H)) (T : (Fin k → ℝ) →L[ℝ] X) (w : Fin k → ℝ)
    (h : Function.Surjective ((rankQNormalBlock (A (T w))).comp (A.comp T))) :
    Function.Surjective ((rankQNormalBlock (A (T w))).comp (A.comp T.range.subtypeL)) := by
  intro z
  obtain ⟨v,hv⟩ := h z
  exact ⟨⟨T v,⟨v,rfl⟩⟩,hv⟩

/-- The common plane and the image of its one projective chart are part
of the group output. Keeping that image is needed by physical continuation. -/
structure MaterialSignedGroupPatch
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (τ : C.ker) (s : ℝ) (bad : Set X) (β : I → X) (mask : I → ℝ) (r G k : ℕ) where
  plane : Submodule ℝ X
  planeDimension : finrank ℝ plane=k
  chart : ExactSignedProjectiveSheet W C τ s badᶜ r
  dimension : chart.d+r*r+1=k
  inPlane : ∀ y∈chart.U, chart.φ y∈plane
  analytic : AnalyticOnNhd ℝ chart.φ chart.U
  normal : ∀ y∈chart.U, Function.Surjective (intrinsicTerminalSchur W plane C (chart.φ y))
  step : SignedGroupStep W C hC τ s (chart.φ '' chart.U) β mask r G

/-- All groups keep membership in the same actual chart image. Both
independence assertions are for the original stress and quotient readings. -/
theorem MaterialSignedGroupPatch.independent_groups
    {W : Submodule ℝ (LinearMap.BilinForm ℝ X)} {C : W →ₗ[ℝ] E} {hC : Function.Surjective C}
    {τ : C.ker} {s : ℝ} {bad : Set X} {β : I → X} {mask : I → ℝ} {r G k : ℕ}
    (A : MaterialSignedGroupPatch W C hC τ s bad β mask r G k) :
    ∃ v : Fin G → SignedGroupMark W C τ s (A.chart.φ '' A.chart.U) β mask r,
      LinearIndependent ℝ (fun z : Fin G × Fin r => (v z.1).leftVector z.2) ∧
        LinearIndependent ℝ (fun z : Fin G × Fin 2 => (v z.1).reading hC z.2) :=
  exists_independent_signed_groups W C hC τ s (A.chart.φ '' A.chart.U) β mask r G A.step

/-- Change only the set in which the original group points are recorded. -/
theorem signedGroupStep_mono_sheet
    {W : Submodule ℝ (LinearMap.BilinForm ℝ X)} {C : W →ₗ[ℝ] E} {hC : Function.Surjective C}
    {τ : C.ker} {s : ℝ} {β : I → X} {mask : I → ℝ} {r G : ℕ} {A B : Set X}
    (h : SignedGroupStep W C hC τ s A β mask r G) (hAB : A⊆B) :
    SignedGroupStep W C hC τ s B β mask r G := by
  intro g hg H S hH hS
  obtain ⟨v,hv,hw⟩ := h g hg H S hH hS
  exact ⟨⟨v.u,hAB v.onSheet,v.signed,v.leftBasis,v.rightPair,v.cubic⟩,hv,hw⟩

/-- From the actual two exceptional loci, elect a single signed
projective sheet and run every group step on it. The cubic conic charts
are produced before the plane is chosen; their auxiliary parameters
do not survive in the conclusion or become geometric hypotheses.

The first exceptional cone is supplied by the angular election. Its
dimension is charged only against the small pencil test frame. The
larger definite frame is used for the signed sheet and group budget. -/
theorem exists_material_signed_group_patch
    {κ : Type*} [Countable κ] {n k r R G J : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (hn : finrank ℝ X = n)
    (hW : finrank ℝ W = 2*n-1) (hE : finrank ℝ E = n-1)
    (τ : C.ker) (s : ℝ) (hr : 3 ≤ r) (hrn : r ≤ n)
    (htk : pencilTestDim r n + 1 ≤ k)
    (hinertia : k ≤ signedInertiaIndex (materialStressQuadratic W C τ) s)
    (P₀ : Submodule ℝ X) (β : I → X) (mask : I → ℝ)
    (hcubic : MaterialCubicConicCharts W C P₀ β mask r)
    (bad : Set X) (hbad : IsClosed bad)
    (hcone : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ bad, t • x ∈ bad)
    (a : κ → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + (pencilTestDim r n + 1) < n)
    (hcover : ∀ x ∈ bad, x ≠ 0 → ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • x = γ i z)
    (houtside : ∀ x : X, x ≠ 0 → x ∉ bad →
      Function.Surjective (intrinsicTerminalSchur W ⊤ C x) ∧
        Function.Surjective (intrinsicTerminalSchur W P₀ C x))
    (hsymm : ∀ q : W, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
    (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (hdouble : ∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J)
    (hleft : r*G+n < (k-1-r*r)+R) (hweak : 2*G+J < k-1-r*r) :
    Nonempty (MaterialSignedGroupPatch W C hC τ s bad β mask r G k) := by
  classical
  obtain ⟨Jc,hJc,c,O,ρ,hcharts,hcovers⟩ := hcubic
  letI : Countable Jc := hJc
  let F : Jc → Type := fun i => RealChartSpace (c i)
  have hO (i : Jc) : IsOpen (O i) := (hcharts i).2.1
  have hρ (i : Jc) : ContDiffOn ℝ ∞ (ρ i) (O i) := (hcharts i).2.2.1
  have hρsub (i : Jc) (x : X) (hx : x ∈ O i) :
      Function.Surjective (fderiv ℝ (ρ i) x) := (hcharts i).2.2.2.1 x hx
  have hOcone (i : Jc) (t : ℝ) (ht : t ≠ 0) (x : X) :
      t • x ∈ O i ↔ x ∈ O i := (hcharts i).2.2.2.2.1 t ht x
  have hρscale (i : Jc) (t : ℝ) (ht : t ≠ 0) (x : X) :
      ρ i (t • x) = ρ i x := (hcharts i).2.2.2.2.2 t ht x
  let A := materialKernelRieszPencil W C
  obtain ⟨T,inc,hinc,hTsign,hsmall,hTnormal,hsmallNormal,hTρ⟩ :=
    exists_nested_definite_transverse_frames htk A (materialStressQuadratic W C τ) s hinertia
      bad hbad hcone a Z hZ γ hγ (fun i => by rw [hn]; exact hdim i) hcover
      F O hO ρ hρ (fun _ => 0) hOcone (fun i t ht x _ => by
        simpa only [pow_zero,one_smul] using hρscale i t ht x)
  let small := T.comp inc
  have hsmallInj : Function.Injective small := hsmall.injective
  have hsmallDim : finrank ℝ small.range = pencilTestDim r n+1 := by
    have h := (LinearEquiv.ofInjective small.toLinearMap hsmallInj).symm.finrank_eq
    simpa only [Module.finrank_fin_fun] using h
  have hTdim : finrank ℝ T.range = k := by
    have h := (LinearEquiv.ofInjective T.toLinearMap hTsign.injective).symm.finrank_eq
    simpa only [Module.finrank_fin_fun] using h
  obtain ⟨u,hune,hhigh,_⟩ := P02.heldStressPencil_highCorank W C hn hW hE hC
    (by omega) hrn small.range (by rw [hsmallDim])
  have huneX : (u : X) ≠ 0 := fun h => hune (Subtype.ext h)
  obtain ⟨w,hw⟩ := u.property
  have hwne : w ≠ 0 := by
    intro hz
    have hz' : small w = 0 := by rw [hz,map_zero]
    exact huneX (hw.symm.trans hz')
  have hw' : small w = (u : X) := hw
  have husign : 0 < s * kernelForm W C τ (u : X) (u : X) := by
    have h : 0 < s * materialStressQuadratic W C τ (small w) := (hsmall w hwne).1
    rw [hw'] at h
    exact h
  have huavoid : (u : X) ∉ bad := by
    have h : small w ∉ bad := (hsmall w hwne).2
    rwa [hw'] at h
  have hiw : inc w ≠ 0 := fun hz =>
    hwne (hinc (hz.trans inc.map_zero.symm))
  have hamb : Function.Surjective ((rankQNormalBlock (A (T (inc w)))).comp A) := by
    have hcong : ∀ y : X, y = (u : X) → Function.Surjective ((rankQNormalBlock (A y)).comp A) := by
      rintro _ rfl
      exact material_full_schur_onto W C u ((houtside u huneX huavoid).1)
    exact hcong (T (inc w)) hw
  have hallowed := frame_normal_onto_range A T (inc w) (hTnormal (inc w) hiw hamb)
  let P := T.range
  let up : P := ⟨u,⟨inc w,hw⟩⟩
  have hup : Function.Surjective (intrinsicTerminalSchur W P C (up : X)) := by
    apply (materialKernelRieszPencil_normal W C P up).mp
    have hcong : ∀ y : X, y = (u : X) →
        Function.Surjective ((rankQNormalBlock (A y)).comp (A.comp P.subtypeL)) →
        Function.Surjective ((rankQNormalBlock (A (u : X))).comp (A.comp P.subtypeL)) := by
      rintro _ rfl h; exact h
    exact hcong (T (inc w)) hw hallowed
  obtain ⟨D,hDdim,hDplane,hDa,hDnormal⟩ := exists_held_signed_projective_sheet_below_high_point
    W C hC (by rwa [hn]) (by rwa [hn]) (by omega) P up τ s badᶜ hbad.isOpen_compl
      huavoid husign hhigh rfl hup
  have hdk : D.d+r*r+1=k := hDdim.trans hTdim
  have hd : D.d=k-1-r*r := by omega
  let ell : StrongDual ℝ X := D.ell.toContinuousLinearMap
  have hconicZero (i : Jc) (x : X) (_ : x ∈ O i) (hx : ρ i x = 0) (t : ℝ) (ht : t ≠ 0) :
      ρ i (t • x) = 0 := (hρscale i t ht x).trans hx
  have htrans (i : Jc) (v : Fin k → ℝ) (hv : v ≠ 0) (hx : T v ∈ O i) (hz : ρ i (T v) = 0) :
      Function.Surjective ((fderiv ℝ (ρ i) (T v)).comp T) :=
    hTρ i v hv hx hz (hρsub i _ hx)
  have hcodim (i : Jc) : r*r < finrank ℝ (F i) := by
    simpa only [F,RealChartSpace,Module.finrank_fin_fun] using (hcharts i).1
  have hbadCover (y : Fin D.d → ℝ) (hy : y ∈ D.U)
      (hb : allPairsCubicFailure W C (D.φ y) β mask) :
      ∃ i, D.φ y ∈ O i ∧ ρ i (D.φ y) = 0 := by
    have hne : D.φ y ≠ 0 := by
      intro hz
      have he := D.normalized y hy
      rw [hz,map_zero] at he
      exact zero_ne_one he
    exact hcovers _ hne (D.rightDimension y hy)
      ((houtside _ hne (D.onSheet y hy)).2) hb
  obtain ⟨Jb,hJb,⟨B⟩⟩ := intrinsicCubicBadCharts_of_transverse_conic_equations W C β mask τ s badᶜ D
    T ell rfl hDplane hdk F O hO ρ hρ hconicZero htrans hcodim hbadCover
  letI : Countable Jb := hJb
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  have hnull := C.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hC,finrank_top,hE,hW] at hnull
  have hK : finrank ℝ C.ker=finrank ℝ X := by omega
  let D' : ExactSignedProjectiveSheet W C τ s (D.φ '' D.U) r :=
    { D with onSheet := fun y hy => ⟨y,hy,rfl⟩ }
  refine ⟨MaterialSignedGroupPatch.mk P hTdim D hdk hDplane hDa hDnormal ?_⟩
  apply signedGroupStep_of_cubic_bad_charts W C hC τ s (D.φ '' D.U) β mask r R G J D' B
    (by rwa [hn]) hK hsymm hr hrank hdouble
  · change r*G+finrank ℝ X<D.d+R
    rw [hn,hd]
    exact hleft
  · change 2*G+J<D.d
    rw [hd]
    exact hweak


/-- The older step interface follows by forgetting membership in the
one projective chart. The stronger patch remains available to continuation. -/
theorem exists_material_signed_group_step
    {κ : Type*} [Countable κ] {n k r R G J : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (hn : finrank ℝ X = n)
    (hW : finrank ℝ W = 2*n-1) (hE : finrank ℝ E = n-1)
    (τ : C.ker) (s : ℝ) (hr : 3 ≤ r) (hrn : r ≤ n)
    (htk : pencilTestDim r n + 1 ≤ k)
    (hinertia : k ≤ signedInertiaIndex (materialStressQuadratic W C τ) s)
    (P₀ : Submodule ℝ X) (β : I → X) (mask : I → ℝ)
    (hcubic : MaterialCubicConicCharts W C P₀ β mask r)
    (bad : Set X) (hbad : IsClosed bad)
    (hcone : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ bad, t • x ∈ bad)
    (a : κ → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + (pencilTestDim r n + 1) < n)
    (hcover : ∀ x ∈ bad, x ≠ 0 → ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • x = γ i z)
    (houtside : ∀ x : X, x ≠ 0 → x ∉ bad →
      Function.Surjective (intrinsicTerminalSchur W ⊤ C x) ∧
        Function.Surjective (intrinsicTerminalSchur W P₀ C x))
    (hsymm : ∀ q : W, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
    (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (hdouble : ∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J)
    (hleft : r*G+n < (k-1-r*r)+R) (hweak : 2*G+J < k-1-r*r) :
    ∃ D : ExactSignedProjectiveSheet W C τ s badᶜ r,
      D.d + r*r + 1 = k ∧ SignedGroupStep W C hC τ s badᶜ β mask r G := by
  obtain ⟨A⟩ := exists_material_signed_group_patch W C hC hn hW hE τ s hr hrn htk hinertia
    P₀ β mask hcubic bad hbad hcone a Z hZ γ hγ hdim hcover houtside hsymm hrank hdouble hleft hweak
  refine ⟨A.chart,A.dimension,signedGroupStep_mono_sheet A.step ?_⟩
  rintro x ⟨y,hy,rfl⟩
  exact A.chart.onSheet y hy

/-- Forgetting the auxiliary chart returns the actual signed group
points and their two simultaneous independent families. The first
exceptional cone remains excluded at every elected point. -/
theorem exists_material_signed_groups
    {κ : Type*} [Countable κ] {n k r R G J : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (hn : finrank ℝ X = n)
    (hW : finrank ℝ W = 2*n-1) (hE : finrank ℝ E = n-1)
    (τ : C.ker) (s : ℝ) (hr : 3 ≤ r) (hrn : r ≤ n)
    (htk : pencilTestDim r n+1 ≤ k)
    (hinertia : k ≤ signedInertiaIndex (materialStressQuadratic W C τ) s)
    (P₀ : Submodule ℝ X) (β : I → X) (mask : I → ℝ)
    (hcubic : MaterialCubicConicCharts W C P₀ β mask r)
    (bad : Set X) (hbad : IsClosed bad)
    (hcone : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ bad, t • x ∈ bad)
    (a : κ → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i+(pencilTestDim r n+1)<n)
    (hcover : ∀ x ∈ bad, x ≠ 0 → ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • x=γ i z)
    (houtside : ∀ x : X, x ≠ 0 → x ∉ bad →
      Function.Surjective (intrinsicTerminalSchur W ⊤ C x) ∧
        Function.Surjective (intrinsicTerminalSchur W P₀ C x))
    (hsymm : ∀ q : W, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
    (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (hdouble : ∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤J)
    (hleft : r*G+n < (k-1-r*r)+R) (hweak : 2*G+J < k-1-r*r) :
    ∃ v : Fin G → SignedGroupMark W C τ s badᶜ β mask r,
      LinearIndependent ℝ (fun z : Fin G × Fin r => (v z.1).leftVector z.2) ∧
        LinearIndependent ℝ (fun z : Fin G × Fin 2 => (v z.1).reading hC z.2) := by
  obtain ⟨D,hD,step⟩ := exists_material_signed_group_step W C hC hn hW hE τ s hr hrn htk hinertia
    P₀ β mask hcubic bad hbad hcone a Z hZ γ hγ hdim hcover houtside hsymm hrank hdouble hleft hweak
  exact exists_independent_signed_groups W C hC τ s badᶜ β mask r G step

/-- The actual angular branch bounds supply the first exceptional cone
and all its projective charts. This interface no longer asks a downstream
consumer to nominate an exceptional set or a generic definite plane. -/
theorem exists_material_patch_of_angular_branch_bounds
    {n k r R G J t cut : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (hn : finrank ℝ X=n)
    (hW : finrank ℝ W=2*n-1) (hE : finrank ℝ E=n-1)
    (τ : C.ker) (s : ℝ) (hr : 3≤r) (hrn : r≤n)
    (htk : pencilTestDim r n+1≤k)
    (hinertia : k≤signedInertiaIndex (materialStressQuadratic W C τ) s)
    (P : Submodule ℝ X) (β : I → X) (mask : I → ℝ)
    (hcubic : MaterialCubicConicCharts W C P β mask r)
    (hsymm : ∀ q : W, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
    (hJ : J<t) (ht : t+(pencilTestDim r n+1)≤n)
    (hsingle : ∀ x : X, x≠0 → finrank ℝ (W.subtype.flip x).ker≤finrank ℝ X-1+J)
    (hdouble : ∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤J)
    (hhigh : ∀ x : X, x≠0 → Function.Surjective (W.subtype.flip x) → finrank ℝ (rightAt W C x)<cut)
    (hfull : ∀ j<cut, AngularFailureBranchBound W C ⊤ j t)
    (hterminal : ∀ j<cut, AngularFailureBranchBound W C P j t)
    (hrank : ∀ q : C.ker, q≠0 → R≤finrank ℝ (kernelForm W C q).range)
    (hleft : r*G+n<(k-1-r*r)+R) (hweak : 2*G+J<k-1-r*r) :
    let bad := materialAngularFailureCone W C ⊤ ∪ materialAngularFailureCone W C P
    Nonempty (MaterialSignedGroupPatch W C hC τ s bad β mask r G k) := by
  classical
  intro bad
  have hW' : finrank ℝ W=2*finrank ℝ X-1 := by rwa [hn]
  obtain ⟨I₀,hI₀,d₀,U₀,γ₀,h₀,hcover₀⟩ := materialAngularFailure_projective_cover W C ⊤
    hW' hsymm J cut t hJ hsingle hdouble hhigh hfull
  obtain ⟨I₁,hI₁,d₁,U₁,γ₁,h₁,hcover₁⟩ := materialAngularFailure_projective_cover W C P
    hW' hsymm J cut t hJ hsingle hdouble hhigh hterminal
  letI : Countable I₀ := hI₀
  letI : Countable I₁ := hI₁
  let d : I₀ ⊕ I₁ → ℕ := Sum.elim d₀ d₁
  let U : (i : I₀ ⊕ I₁) → Set (RealChartSpace (d i))
    | .inl i => U₀ i
    | .inr i => U₁ i
  let γ : (i : I₀ ⊕ I₁) → RealChartSpace (d i) → X
    | .inl i => γ₀ i
    | .inr i => γ₁ i
  have hopen (i) : IsOpen (U i) := by
    cases i with
    | inl j => exact (h₀ j).1
    | inr j => exact (h₁ j).1
  have hsmooth (i) : ContDiffOn ℝ ∞ (γ i) (U i) := by
    cases i with
    | inl j => exact (h₀ j).2.1
    | inr j => exact (h₁ j).2.1
  have hdim (i) : d i+(pencilTestDim r n+1)<n := by
    have hi : d i<t := by
      cases i with
      | inl j => exact (h₀ j).2.2
      | inr j => exact (h₁ j).2.2
    omega
  have hcover (x : X) (hx : x∈bad) (hne : x≠0) :
      ∃ i z, z∈U i ∧ ∃ c : ℝ, c≠0 ∧ c • x=γ i z := by
    rcases hx with hx|hx
    · obtain ⟨i,z,hz,c,hc,he⟩ := hcover₀ x hx hne
      exact ⟨.inl i,z,hz,c,hc,he⟩
    · obtain ⟨i,z,hz,c,hc,he⟩ := hcover₁ x hx hne
      exact ⟨.inr i,z,hz,c,hc,he⟩
  have hclosed : IsClosed bad :=
    (materialAngularFailureCone_closed W C ⊤).union (materialAngularFailureCone_closed W C P)
  have hcone (c : ℝ) (hc : c≠0) (x : X) (hx : x∈bad) : c • x∈bad := by
    rcases hx with hx|hx
    · exact Or.inl ((materialAngularFailureCone_smul W C ⊤ hc x).mpr hx)
    · exact Or.inr ((materialAngularFailureCone_smul W C P hc x).mpr hx)
  have houtside (x : X) (_ : x≠0) (hx : x∉bad) :
      Function.Surjective (intrinsicTerminalSchur W ⊤ C x) ∧
        Function.Surjective (intrinsicTerminalSchur W P C x) := by
    constructor
    · by_contra h
      exact hx (Or.inl h)
    · by_contra h
      exact hx (Or.inr h)
  exact exists_material_signed_group_patch W C hC hn hW hE τ s hr hrn htk hinertia P β mask hcubic
    bad hclosed hcone d U hopen γ hsmooth hdim hcover houtside hsymm hrank hdouble hleft hweak

/-- The independent groups can also be read through the older exceptional
set interface. Their stronger chart membership remains in the patch theorem. -/
theorem exists_material_groups_of_angular_branch_bounds
    {n k r R G J t cut : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (hn : finrank ℝ X=n)
    (hW : finrank ℝ W=2*n-1) (hE : finrank ℝ E=n-1)
    (τ : C.ker) (s : ℝ) (hr : 3≤r) (hrn : r≤n)
    (htk : pencilTestDim r n+1≤k)
    (hinertia : k≤signedInertiaIndex (materialStressQuadratic W C τ) s)
    (P : Submodule ℝ X) (β : I → X) (mask : I → ℝ)
    (hcubic : MaterialCubicConicCharts W C P β mask r)
    (hsymm : ∀ q : W, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
    (hJ : J<t) (ht : t+(pencilTestDim r n+1)≤n)
    (hsingle : ∀ x : X, x≠0 → finrank ℝ (W.subtype.flip x).ker≤finrank ℝ X-1+J)
    (hdouble : ∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤J)
    (hhigh : ∀ x : X, x≠0 → Function.Surjective (W.subtype.flip x) → finrank ℝ (rightAt W C x)<cut)
    (hfull : ∀ j<cut, AngularFailureBranchBound W C ⊤ j t)
    (hterminal : ∀ j<cut, AngularFailureBranchBound W C P j t)
    (hrank : ∀ q : C.ker, q≠0 → R≤finrank ℝ (kernelForm W C q).range)
    (hleft : r*G+n<(k-1-r*r)+R) (hweak : 2*G+J<k-1-r*r) :
    let bad := materialAngularFailureCone W C ⊤ ∪ materialAngularFailureCone W C P
    ∃ v : Fin G → SignedGroupMark W C τ s badᶜ β mask r,
      LinearIndependent ℝ (fun z : Fin G × Fin r => (v z.1).leftVector z.2) ∧
        LinearIndependent ℝ (fun z : Fin G × Fin 2 => (v z.1).reading hC z.2) := by
  intro bad
  obtain ⟨A⟩ := exists_material_patch_of_angular_branch_bounds W C hC hn hW hE τ s hr hrn htk
    hinertia P β mask hcubic hsymm hJ ht hsingle hdouble hhigh hfull hterminal hrank hleft hweak
  have step : SignedGroupStep W C hC τ s badᶜ β mask r G :=
    signedGroupStep_mono_sheet A.step (by
      rintro x ⟨y,hy,rfl⟩
      exact A.chart.onSheet y hy)
  exact exists_independent_signed_groups W C hC τ s badᶜ β mask r G step

universe v w

/-- Select the group threshold before the material vector space, stress
space, residual map or either sign. All the scalar group and projection
costs are then discharged for the manuscript's exact integer counts. -/
theorem eventually_exists_original_material_signed_groups (c : ℝ) (hc : 0≤c) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ J : ℕ, (J : ℝ)≤c*Real.sqrt (n : ℝ) →
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
        (E : Type v) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (I : Type w)
        (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
        (τ : C.ker) (s : ℝ) (P : Submodule ℝ X) (β : I → X) (mask : I → ℝ),
        finrank ℝ X=n → finrank ℝ W=2*n-1 → finrank ℝ E=n-1 →
        n/9≤signedInertiaIndex (materialStressQuadratic W C τ) s →
        MaterialCubicConicCharts W C P β mask 96 →
        (∀ q : W, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x) →
        (∀ x : X, x≠0 → finrank ℝ (W.subtype.flip x).ker≤n-1+J) →
        (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤J) →
        (∀ x : X, x≠0 → Function.Surjective (W.subtype.flip x) →
          finrank ℝ (rightAt W C x)<2*⌈Real.sqrt (n : ℝ)⌉₊) →
        (∀ j<2*⌈Real.sqrt (n : ℝ)⌉₊,
          AngularFailureBranchBound W C ⊤ j (n-1-pencilTestDim 96 n)) →
        (∀ j<2*⌈Real.sqrt (n : ℝ)⌉₊,
          AngularFailureBranchBound W C P j (n-1-pencilTestDim 96 n)) →
        (∀ q : C.ker, q≠0 → (97*n)/100≤finrank ℝ (kernelForm W C q).range) →
        let bad := materialAngularFailureCone W C ⊤ ∪ materialAngularFailureCone W C P
        ∃ g : Fin (n/(17*96)) → SignedGroupMark W C τ s badᶜ β mask 96,
          LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 96 => (g z.1).leftVector z.2) ∧
            LinearIndependent ℝ (fun z : Fin (n/(17*96)) × Fin 2 => (g z.1).reading hC z.2) := by
  obtain ⟨N,hN⟩ := absoluteSignedGroupDimension_affine c hc
  refine ⟨N,?_⟩
  intro n hn J hJ X _ _ _ E _ _ _ I W C hC τ s P β mask hnX hW hE hinertia
    hcubic hsym hsingle hdouble hhigh hfull hterminal hrank
  obtain ⟨hrn,htest,hleft,hgroups⟩ := hN n hn
  obtain ⟨_,_,_,_,hweak,_⟩ := hgroups J hJ
  have hleft' : 96*(n/(17*96))+n < (n/9-1-96*96)+(97*n)/100 := by
    simpa only [pow_two] using (hleft (96*(n/(17*96))) le_rfl).2
  have hweak' : 2*(n/(17*96))+J<n/9-1-96*96 := by
    simpa only [pow_two] using hweak
  have hJt : J<n-1-pencilTestDim 96 n := by omega
  have ht : (n-1-pencilTestDim 96 n)+(pencilTestDim 96 n+1)≤n := by omega
  exact exists_material_groups_of_angular_branch_bounds W C hC hnX hW hE τ s (by norm_num) hrn htest
    hinertia P β mask hcubic hsym hJt ht
    (fun x hx => by rw [hnX]; exact hsingle x hx) hdouble hhigh hfull hterminal hrank hleft' hweak'

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.exists_material_signed_group_patch
#print axioms CriticalEmbedding.SignedPencils.P03.exists_material_patch_of_angular_branch_bounds
#print axioms CriticalEmbedding.SignedPencils.P03.exists_material_signed_group_step
#print axioms CriticalEmbedding.SignedPencils.P03.exists_material_signed_groups
#print axioms CriticalEmbedding.SignedPencils.P03.exists_material_groups_of_angular_branch_bounds
#print axioms CriticalEmbedding.SignedPencils.P03.eventually_exists_original_material_signed_groups

