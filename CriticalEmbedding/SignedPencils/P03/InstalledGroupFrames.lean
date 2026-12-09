import CriticalEmbedding.Endpoint.SignedGroupAssembly

/-! # Signed groups in the installed full normal operator

The residual reading on the held forms selects the groups. Their covectors,
left bases and normal Gram are transported to the original full normal
operator, retaining its physical scalar product.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Filter Topology
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 SignedPencilScratch
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped InnerProductSpace ContDiff

variable {n : ℕ} {X S F Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
    {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C b B R)

local notation "W₀" => measuredHeldForms b B
local notation "C₀" => measuredHeldResidual b B (R.domRestrict B.ker)

def installedGroupKernelEquiv : C.ker ≃ₗ[ℝ] (C₀).ker :=
  a.groupKernel

theorem installedGroupForm (q : C.ker) :
    kernelForm W₀ C₀ (installedGroupKernelEquiv a q) = physicalStressBilinear j C q :=
  a.groupForm q

def installedGroupLeftEquiv (u : StrongDual ℝ X) :
    (mixedStressRieszPencil j C u).rangeᗮ ≃ₗ[ℝ] leftAt W₀ C₀ u :=
  a.groupLeft u

def installedGroupRightEquiv (u : StrongDual ℝ X) :
    rightAt W₀ C₀ u ≃ₗ[ℝ] (mixedStressRieszPencil j C u).ker :=
  LinearEquiv.ofEq _ _ ((a.groupRight u).symm.trans (mixedStressRieszPencil_ker j C u).symm)

/-- The source in the full normal measurement of one of the actual held
stress forms. -/
def installedHeldSource : W₀ →ₗ[ℝ] S :=
  a.groupHeldSource

theorem installedHeldSource_form (q : W₀) :
    pencilStressReading b (a.source (installedHeldSource a q)) = (q : LinearMap.BilinForm ℝ _) :=
  a.groupHeldSource_spec q

/-- The finite full tensor reading test used to construct the installed
row comparison extends to every stress and every pair of covectors.
The zero measurement exposes the whole source as a kernel. -/
theorem installed_full_tensor_reading
    (hreading : ∀ h (i k : Fin n),
      (b i) (contractionKernelCovectorEval (j (a.source.symm (Pi.single h 1))) (b k)) =
        pencilStressReading b (Pi.single h 1) (b i) (b k))
    (t : S) (u v : StrongDual ℝ X) :
    u (contractionKernelCovectorEval (j t) v) = pencilStressReading b (a.source t) u v := by
  let Z : S →L[ℝ] F := 0
  let a₀ : InstalledPencilRows j Z b (0 : PencilStressCoordinates n →ₗ[ℝ]
      (Fin (verticalSlotCount n) → ℝ)) (0 : PencilStressCoordinates n →ₗ[ℝ] Y) :=
    InstalledPencilRows.ofTensorBasis a.source a.target (fun _ => a.target.toLinearMap.map_zero) hreading
  exact a₀.read (⟨t,by simp [Z]⟩ : Z.ker) u v

/-- The unique full physical normal readout is linear in the actual right
kernel. The chosen linear section of the full operator disappears from
the characterization on every original stress. -/
theorem exists_installed_full_group_normals
    (hC : Function.Surjective C)
    (hreading : ∀ h (i k : Fin n),
      (b i) (contractionKernelCovectorEval (j (a.source.symm (Pi.single h 1))) (b k)) =
        pencilStressReading b (Pi.single h 1) (b i) (b k)) :
    ∃ P : (u : StrongDual ℝ X) → rightAt W₀ C₀ u →ₗ[ℝ] F,
      (∀ u (v : rightAt W₀ C₀ u) (t : S),
        ⟪P u v,C t⟫_ℝ = u (contractionKernelCovectorEval (j t) v)) ∧
      ∀ u (v : rightAt W₀ C₀ u) (q : W₀),
        ⟪P u v,C (installedHeldSource a q)⟫_ℝ = (q : LinearMap.BilinForm ℝ _) u v :=
  ⟨a.groupNormal hC,a.groupNormal_spec hC,a.groupNormal_on_held hC (a.heldTensorEntries_of_basis hreading)⟩

/-- The ambient coordinate chart is obtained from the installed exact
patch by translation and the linear projection onto the original angular
tangent space. Every point still has its full physical Schur normal. -/
theorem installedPatch_exactSignedProjectiveSheet
    {τ : C.ker} {s : ℝ} {r : ℕ} {D : Submodule ℝ (StrongDual ℝ X)}
    {l : StrongDual ℝ (StrongDual ℝ X)} {ξ : StrongDual ℝ X}
    (patch : InstalledSheetPatch a τ s r D l ξ) :
    ∃ T : ExactSignedProjectiveSheet W₀ C₀ (installedGroupKernelEquiv a τ) s
        {u | PhysicalSheetPoint j C τ s r D l u} r,
      T.d + r*r + 1 = finrank ℝ D ∧ T.φ 0 = ξ ∧ T.ell = l.toLinearMap := by
  by_cases hr : r = 96
  · subst r
    obtain ⟨P⟩ := installedGroupChart_of_patch a patch
    let E := P.exactSheet a
    let T : ExactSignedProjectiveSheet W₀ C₀ (installedGroupKernelEquiv a τ) s
        {u | PhysicalSheetPoint j C τ s 96 D l u} 96 :=
      { E with onSheet := fun y hy => P.materialPoint (E.onSheet y hy) }
    exact ⟨T,P.dimension,P.origin,rfl⟩
  obtain ⟨_,_,_,d,hd,φ,read,U,O,hU,hU₀,_,_,hφ,han,_,_,hread,hguard⟩ := patch
  let P := materialChartTangent D l
  obtain ⟨Q,hPQ⟩ := P.exists_isCompl
  let π : StrongDual ℝ X →L[ℝ] P := (P.projectionOnto Q hPQ).toContinuousLinearMap
  let ρ := read.comp π
  let ψ := fun y => ξ + (φ y : StrongDual ℝ X)
  have hρ (y) (hy : y ∈ U) : ρ (ψ y) + -ρ ξ = y := by
    have hp : π (φ y : StrongDual ℝ X) = φ y := P.projectionOnto_apply_left hPQ (φ y)
    change read (π (ξ + (φ y : StrongDual ℝ X))) + -(read (π ξ)) = y
    rw [map_add,hp,map_add,hread y hy]
    abel
  have hp (y) (hy : y ∈ U) : PhysicalSheetPoint j C τ s r D l (ψ y) := (hguard y hy).1
  refine ⟨{
    d := d, φ := ψ, read := ρ, offset := -ρ ξ, ell := l.toLinearMap, U := U
    openU := hU, nonemptyU := ⟨0,hU₀⟩
    smooth := contDiffOn_const.add (P.subtypeL.contDiff.comp_contDiffOn (han.contDiffOn hU.uniqueDiffOn))
    read_eq := hρ, normalized := fun y hy => (hp y hy).coordinate
    onSheet := hp
    signed := ?_
    rightDimension := ?_ },hd,by simp [ψ,hφ],rfl⟩
  · intro y hy
    rw [installedGroupForm]
    exact (hp y hy).sign
  · intro y hy
    rw [← a.groupRight]
    exact (hp y hy).right

variable {I ι : Type*}

/-- Normalized physical groups. The weak readings are on the residual
space, while the normals and their Gram belong to the full physical
target. The cubic columns use the full operator's own left stresses. -/
def InstalledSignedCubicGroupFrames
    (hC : Function.Surjective C) (τ : C.ker) (s : ℝ) (r G : ℕ)
    (D : Submodule ℝ (StrongDual ℝ X)) (l : StrongDual ℝ (StrongDual ℝ X))
    (β : I → StrongDual ℝ X) (mask : I → ℝ) (patchImage avoid : Set (StrongDual ℝ X)) : Prop :=
  ∃ (u : Fin G → StrongDual ℝ X)
    (L : (g : Fin G) → Basis (Fin r) ℝ (mixedStressRieszPencil j C (u g)).rangeᗮ)
    (v : (g : Fin G) → Fin 2 → (mixedStressRieszPencil j C (u g)).ker) (e : Fin G → Fin 2 → F),
    (∀ g, PhysicalSheetPoint j C τ s r D l (u g) ∧ u g ∈ patchImage ∧ u g ∉ avoid ∧
      ¬ allPairsCubicFailure W₀ C₀ (u g) β mask) ∧
    LinearIndependent ℝ (fun i : Fin G × Fin r => (L i.1 i.2 : C.ker)) ∧
    (∀ g, Orthonormal ℝ (e g)) ∧
    (∀ g ν (t : S), ⟪e g ν,C t⟫_ℝ = (u g) (contractionKernelCovectorEval (j t) (v g ν))) ∧
    LinearIndependent ℝ (fun i : Fin G × Fin 2 => weakReading W₀ C₀
      (measuredHeldResidual_surjective b B (R.domRestrict B.ker) (a.surjective_iff.mp hC).2)
      (u i.1) ((installedGroupRightEquiv a (u i.1)).symm (v i.1 i.2))) ∧
    ∀ g, span ℝ (range (fun i => mask i • markedCubicColumn
      (fun k => physicalStressBilinear j C (L g k : C.ker)) (fun ν => (v g ν : StrongDual ℝ X))
      (β i))) = ⊤

/-- Construct all groups on one installed physical sheet. The absolute
dimension and residual rank give the square count. Low-dimensional
images cover only the intrinsic cubic failures; no image cover is needed
for the earlier left or weak spans. -/
theorem installedPatch_normalized_group_frames [Countable ι] [Fintype I]
    (hn : fixedDimensionThreshold ≤ n) (hY : finrank ℝ Y = n-1) (hC : Function.Surjective C)
    {τ : C.ker} {s : ℝ} {r G k J : ℕ} {D : Submodule ℝ (StrongDual ℝ X)}
    {l : StrongDual ℝ (StrongDual ℝ X)} {ξ : StrongDual ℝ X}
    (patch : InstalledSheetPatch a τ s r D l ξ) (hr : 3 ≤ r)
    (β : I → StrongDual ℝ X) (mask : I → ℝ)
    (hreading : ∀ h (i t : Fin n),
      (b i) (contractionKernelCovectorEval (j (a.source.symm (Pi.single h 1))) (b t)) =
        pencilStressReading b (Pi.single h 1) (b i) (b t))
    (hrank : ∀ q : C.ker, q ≠ 0 → k ≤ finrank ℝ (physicalStressBilinear j C q).range)
    (hdouble : ∀ u v : StrongDual ℝ X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel W₀ u v) ≤ J)
    (hleft : r*G + n + r*r + 1 < finrank ℝ D + k) (hweak : 2*G + J + r*r + 1 < finrank ℝ D)
    (m : ι → ℕ) (Z : ∀ i, Set (Fin (m i) → ℝ)) (bad : ∀ i, (Fin (m i) → ℝ) → StrongDual ℝ X)
    (hd : ∀ i, DifferentiableOn ℝ (bad i) (Z i)) (hsmall : ∀ i, m i + r*r + 1 < finrank ℝ D)
    (hcover : ∀ u, PhysicalSheetPoint j C τ s r D l u → allPairsCubicFailure W₀ C₀ u β mask →
      ∃ i, u ∈ bad i '' Z i) :
    ∃ T : ExactSignedProjectiveSheet W₀ C₀ (installedGroupKernelEquiv a τ) s
        {u | PhysicalSheetPoint j C τ s r D l u} r,
      T.d + r*r + 1 = finrank ℝ D ∧ T.φ 0 = ξ ∧ T.ell = l.toLinearMap ∧
      InstalledSignedCubicGroupFrames a hC τ s r G D l β mask (T.φ '' T.U) (⋃ i, bad i '' Z i) := by
  classical
  letI : AddCommGroup W₀ := Module.addCommMonoidToAddCommGroup ℝ
  let q := installedGroupKernelEquiv a τ
  obtain ⟨T,hT,hcenter,hell⟩ := installedPatch_exactSignedProjectiveSheet a patch
  refine ⟨T,hT,hcenter,hell,?_⟩
  let sheet := {u | PhysicalSheetPoint j C τ s r D l u ∧ u ∈ T.φ '' T.U}
  let T' : ExactSignedProjectiveSheet W₀ C₀ q s sheet r := {
    d := T.d, φ := T.φ, read := T.read, offset := T.offset, ell := T.ell, U := T.U
    openU := T.openU, nonemptyU := T.nonemptyU, smooth := T.smooth, read_eq := T.read_eq
    normalized := T.normalized, onSheet := fun y hy => ⟨T.onSheet y hy,⟨y,hy,rfl⟩⟩
    signed := T.signed, rightDimension := T.rightDimension }
  let badCharts : IntrinsicCubicBadCharts W₀ C₀ β mask T.φ T.U ι :=
    { m := m, Z := Z, bad := bad, differentiable := hd
      dim_lt := fun i => by have := hsmall i; omega
      covers := fun y hy => hcover (T.φ y) (T.onSheet y hy) }
  obtain ⟨hB,hR⟩ := a.surjective_iff.mp hC
  have hC₀ := a.group_surjective hC
  have hnX := installed_cotangent_finrank b
  have hW : finrank ℝ W₀ = 2*finrank ℝ (StrongDual ℝ X)-1 := by
    rw [hnX]
    exact measuredHeldForms_finrank b B hn hB
  have hfull := a.dimension hn hY
  have hnull := C.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ C.range + finrank ℝ C.ker = finrank ℝ S at hnull
  rw [LinearMap.range_eq_top.mpr hC,finrank_top] at hnull
  have hsq : finrank ℝ (C₀).ker = finrank ℝ (StrongDual ℝ X) := by
    rw [← (installedGroupKernelEquiv a).finrank_eq,hnX]
    have hx := sheetModelDimension b
    omega
  have hK (z : (C₀).ker) (hz : z ≠ 0) : k ≤ finrank ℝ (kernelForm W₀ C₀ z).range := by
    obtain ⟨t,rfl⟩ := (installedGroupKernelEquiv a).surjective z
    rw [installedGroupForm]
    exact hrank t (fun ht => hz ((congrArg (fun v : C.ker => installedGroupKernelEquiv a v) ht).trans
      (installedGroupKernelEquiv a).toLinearMap.map_zero))
  let step := signedGroupStep_outside_cubic_bad_charts W₀ C₀ hC₀ q s sheet β mask
    r k G J T' badCharts hW hsq installedHeld_symm hr hK hdouble
    (by change r*G + finrank ℝ (StrongDual ℝ X) < T.d+k; omega)
    (by change 2*G+J < T.d; omega)
  let good := badCharts.goodPart sheet
  have elected : ∃ v : Fin G → SignedGroupMark W₀ C₀ q s good β mask r,
      LinearIndependent ℝ (fun i : Fin G × Fin r => a.groupKernel.symm ((v i.1).leftVector i.2)) ∧
      ∃ A : Fin G → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
        (∀ g, Orthonormal ℝ (a.groupNormal hC (v g).u ∘ reframe (v g).rightPair (A g))) ∧
        LinearIndependent ℝ (fun i : Fin G × Fin 2 => weakReading W₀ C₀ hC₀ (v i.1).u
          (reframe (v i.1).rightPair (A i.1) i.2)) ∧
        ∀ g, span ℝ (range (fun i => mask i • markedCubicColumn
          (fun k => physicalStressBilinear j C (a.groupKernel.symm ((v g).leftVector k)))
          (fun ν => (reframe (v g).rightPair (A g) ν).val) (β i))) = ⊤ := by
    by_cases fixed : r = 96 ∧ G = installedGroupCount n
    · obtain ⟨rfl,rfl⟩ := fixed
      obtain ⟨f⟩ := a.frames_of_steps hC (a.heldTensorEntries_of_basis hreading) τ s good β mask step
      exact ⟨f.mark,f.left_independent,f.frame,f.normal,f.weak_independent,f.cubic⟩
    obtain ⟨v,hl,A,hn,hw,hc⟩ := exists_normalized_independent_signed_groups W₀ C₀ hC₀ q s
      good β mask r G step (C.toLinearMap.comp a.groupHeldSource) (a.groupNormal hC)
      (fun u _ w t => a.groupNormal_on_held hC (a.heldTensorEntries_of_basis hreading) u w t)
    refine ⟨v,hl.map' a.groupKernel.symm.toLinearMap (LinearMap.ker_eq_bot.mpr a.groupKernel.symm.injective),
      A,hn,hw,?_⟩
    intro g
    have hform (k : Fin r) : physicalStressBilinear j C (a.groupKernel.symm ((v g).leftVector k)) =
        kernelForm W₀ C₀ ((v g).leftVector k) := by rw [← a.groupForm,LinearEquiv.apply_symm_apply]
    simpa only [hform] using hc g
  obtain ⟨v,hl,A,horth,hΛ,hcol⟩ := elected
  let u := fun g => (v g).u
  let L := fun g => (v g).leftBasis.map (installedGroupLeftEquiv a (u g)).symm
  let w := fun g => reframe (v g).rightPair (A g)
  let v' := fun g ν => installedGroupRightEquiv a (u g) (w g ν)
  let e := fun g ν => a.groupNormal hC (u g) (w g ν)
  have hL (g : Fin G) (k : Fin r) : (L g k : C.ker) = a.groupKernel.symm ((v g).leftVector k) := by
    apply a.groupKernel.injective
    rw [LinearEquiv.apply_symm_apply,← a.groupLeft_val (u g) (L g k)]
    exact congrArg Subtype.val ((a.groupLeft (u g)).apply_symm_apply ((v g).leftBasis k))
  refine ⟨u,L,v',e,?_,?_,horth,?_,?_,?_⟩
  · intro g
    obtain ⟨hpoint,hgood,havoid⟩ := (v g).onSheet
    refine ⟨hpoint.1,hpoint.2,?_,hgood⟩
    intro hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    exact havoid i hi
  · simpa only [hL] using hl
  · intro g ν t
    exact a.groupNormal_spec hC (u g) (w g ν) t
  · simpa only [v',LinearEquiv.symm_apply_apply] using hΛ
  · intro g
    have hv (ν : Fin 2) : (v' g ν).val = (reframe (v g).rightPair (A g) ν).val :=
      LinearEquiv.coe_ofEq_apply
        ((a.groupRight (u g)).symm.trans (mixedStressRieszPencil_ker j C (u g)).symm) (w g ν)
    simpa only [hL, hv] using hcol g

/-- One integer bound, determined before choosing a normal operator,
material point or nominated stress. -/
def installedGroupDimensionThreshold (c : ℝ) (hc : 0 ≤ c) : ℕ :=
  max fixedDimensionThreshold (absoluteSignedGroupDimension_affine c hc).choose

private theorem installedGroup96_budgets (c : ℝ) (hc : 0 ≤ c)
    (hn : installedGroupDimensionThreshold c hc ≤ n) (J : ℕ)
    (hJ : (J : ℝ) ≤ c * Real.sqrt (n : ℝ)) :
    fixedDimensionThreshold ≤ n ∧
      96*(n/(17*96)) + n + 96*96 + 1 < n/9 + (97*n)/100 ∧
      2*(n/(17*96)) + J + 96*96 + 1 < n/9 := by
  change max fixedDimensionThreshold (absoluteSignedGroupDimension_affine c hc).choose ≤ n at hn
  obtain ⟨_,_,hleft,hbudget⟩ :=
    (absoluteSignedGroupDimension_affine c hc).choose_spec n ((le_max_right _ _).trans hn)
  have hl := (hleft (96*(n/(17*96))) le_rfl).2
  obtain ⟨_,_,hsize,_,hw,_⟩ := hbudget J hJ
  refine ⟨(le_max_left _ _).trans hn,?_,?_⟩
  · norm_num1 at hl hsize ⊢
    omega
  · norm_num1 at hw hsize ⊢
    omega

private theorem installedGroup96_patch_of_arc (τ : C.ker) (s : ℝ)
    (D T : Submodule ℝ (StrongDual ℝ X)) (arc : InstalledSheetArc a τ s 96 D T) :
    ∃ (l : StrongDual ℝ (StrongDual ℝ X)) (ξ : StrongDual ℝ X),
      InstalledSheetPatch a τ s 96 D l ξ := by
  obtain ⟨u,l,_,_,_,_,_,_,γ,_,_,hnear⟩ := arc
  obtain ⟨t,ht⟩ := hnear.exists
  exact ⟨l,(u : StrongDual ℝ X) + (γ t : StrongDual ℝ X),ht⟩

/-- On the absolute tail a tested definite material plane produces its
actual installed patch. A cubic failure cover on that plane then yields
all the normalized physical groups on a single chart of that patch. -/
theorem installed_testPlane_normalized_groups96 [Countable ι] [Fintype I]
    (c : ℝ) (hc : 0 ≤ c) (hn : installedGroupDimensionThreshold c hc ≤ n)
    (hY : finrank ℝ Y = n-1) (hC : Function.Surjective C) (τ : C.ker) (s : ℝ)
    (D T : Submodule ℝ (StrongDual ℝ X)) (hD : finrank ℝ D = n/9) (hTD : T ≤ D)
    (hdef : StressDefiniteOn j C τ s D) (hT : pencilTestDim 96 n+1 ≤ finrank ℝ T)
    (htrans : GoodMaterialTest j C 96 T) (β : I → StrongDual ℝ X) (mask : I → ℝ)
    (hreading : ∀ h (i t : Fin n),
      (b i) (contractionKernelCovectorEval (j (a.source.symm (Pi.single h 1))) (b t)) =
        pencilStressReading b (Pi.single h 1) (b i) (b t))
    (hrank : ∀ q : C.ker, q ≠ 0 → (97*n)/100 ≤ finrank ℝ (physicalStressBilinear j C q).range)
    (J : ℕ) (hJ : (J : ℝ) ≤ c * Real.sqrt (n : ℝ))
    (hdouble : ∀ u v : StrongDual ℝ X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel W₀ u v) ≤ J) :
    ∃ (l : StrongDual ℝ (StrongDual ℝ X)) (ξ : StrongDual ℝ X),
      InstalledSheetPatch a τ s 96 D l ξ ∧
      ∀ (m : ι → ℕ) (Z : ∀ i, Set (Fin (m i) → ℝ)) (bad : ∀ i, (Fin (m i) → ℝ) → StrongDual ℝ X),
        (∀ i, DifferentiableOn ℝ (bad i) (Z i)) → (∀ i, m i+96*96+1 < n/9) →
        (∀ u, PhysicalSheetPoint j C τ s 96 D l u → allPairsCubicFailure W₀ C₀ u β mask →
          ∃ i, u ∈ bad i '' Z i) →
        ∃ T₀ : ExactSignedProjectiveSheet W₀ C₀ (installedGroupKernelEquiv a τ) s
            {u | PhysicalSheetPoint j C τ s 96 D l u} 96,
          T₀.d + 96*96 + 1 = finrank ℝ D ∧ T₀.φ 0 = ξ ∧ T₀.ell = l.toLinearMap ∧
          InstalledSignedCubicGroupFrames a hC τ s 96 (n/(17*96)) D l β mask
            (T₀.φ '' T₀.U) (⋃ i, bad i '' Z i) := by
  obtain ⟨hn₀,hl,hw⟩ := installedGroup96_budgets c hc hn J hJ
  obtain ⟨hB,hR⟩ := a.surjective_iff.mp hC
  obtain ⟨l,ξ,patch⟩ := installedGroup96_patch_of_arc a τ s D T
    (a.signedSheetOnTest hn₀ hY hB hR τ s (r := 96) (by decide) le_rfl D T hTD hdef hT htrans)
  refine ⟨l,ξ,patch,?_⟩
  intro m Z bad hd hsmall hcover
  exact installedPatch_normalized_group_frames a hn₀ hY hC
    (τ := τ) (s := s) (r := 96) (G := n/(17*96)) (k := (97*n)/100) (J := J)
    (D := D) (l := l) (ξ := ξ) patch (by decide) β mask hreading hrank hdouble
    (by simpa only [hD] using hl) (by simpa only [hD] using hw)
    m Z bad hd (by simpa only [hD] using hsmall) hcover

end CriticalEmbedding.SignedPencils.P03
