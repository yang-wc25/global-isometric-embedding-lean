import CriticalEmbedding.SignedPencils.P03.MaterialSignedGroupAssembly
import CriticalEmbedding.SignedPencils.P03.MeasuredAngularFailureDimension
import CriticalEmbedding.SignedPencils.P03.MeasuredMaterialCubicCone
import CriticalEmbedding.SignedPencils.P03.MeasuredSecondHighCorank
import CriticalEmbedding.SignedPencils.P03.TerminalLabelFrames
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# All signed groups from one measured material parameter

The actual supported kernel, its moving material form image and the
second reading are kept together. The scalar threshold includes the
one-dimensional allowance for the terminal character span, which may
have dimension p-1 at a material point.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter Topology MeasureTheory GlobalEmbedding.Paper SignedPencilScratch
open scoped ContDiff MeasureTheory

/-- All numerical costs are chosen before a material family. The Schur
budget has one extra unit so that a terminal span of dimension p-1 is
allowed. The actual weak-kernel allowance remains J. -/
theorem absolute_measured_group_costs (c : ℝ) (hc : 0≤c) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ J : ℕ, (J : ℝ)≤c*Real.sqrt (n : ℝ) →
      100000≤n ∧ 96≤n ∧ pencilTestDim 96 n+1≤n/9 ∧
      (∀ r<2*⌈Real.sqrt (n : ℝ)⌉₊, SchurMarkedDimension n r (J+1)) ∧
      96*(n/(17*96))+n < (n/9-1-96*96)+97*n/100 ∧
      2*(n/(17*96))+J < n/9-1-96*96 ∧
      J<n-1-pencilTestDim 96 n ∧
      (n-1-pencilTestDim 96 n)+(pencilTestDim 96 n+1)≤n ∧
      96*4+n < (n-1-96*96)+97*n/100 ∧
      96*4+J < n-1-96*96 := by
  obtain ⟨Ng,hg⟩ := absoluteSignedGroupDimension_affine c hc
  obtain ⟨N,hN,hs⟩ := absoluteSchurMarkedDimension (c+1) (by linarith) (max Ng 100000)
  refine ⟨N,?_⟩
  intro n hn J hJ
  have hbase := hN.trans hn
  have hlarge : 100000≤n := (le_max_right Ng 100000).trans hbase
  obtain ⟨hrn,ht,hleft,hgroups⟩ := hg n ((le_max_left Ng 100000).trans hbase)
  obtain ⟨_,_,_,_,hweak,_⟩ := hgroups J hJ
  have hweak' : 2*(n/(17*96))+J<n/9-1-96*96 := by
    simpa only [pow_two] using hweak
  have hleft' : 96*(n/(17*96))+n<(n/9-1-96*96)+97*n/100 := by
    simpa only [pow_two] using (hleft (96*(n/(17*96))) le_rfl).2
  have hsqrt : (1 : ℝ)≤Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr
    norm_num
    exact_mod_cast (show 1≤n by omega)
  have hJplus : ((J+1 : ℕ) : ℝ)≤(c+1)*Real.sqrt (n : ℝ) := by
    push_cast
    linarith [hJ, hsqrt]
  refine ⟨hlarge,hrn,ht,fun r hr => hs n hn r (J+1) hr hJplus,hleft',hweak',?_,?_,?_,?_⟩
  all_goals omega

section ResidualDimensions

variable {Z N X : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private local instance msgeResSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- The supported pivot and the original held dimensions imply that
the actual residual is onto. There is no separate residual epimorphism
assumption in the measured signed-group election. -/
theorem supported_material_residual_dimensions {n : ℕ} (hn : 1≤n)
    (B : Z →L[ℝ] N) (hB : Function.Surjective B)
    (hZ : finrank ℝ Z=n+(n-1)) (hN : finrank ℝ N=n-1)
    (C : Z →L[ℝ] N)
    (hp : (supportedKernelRightBlock (supportedRankKernelChartOperator B hB C)).IsInvertible)
    (M : MaterialCubicOperator Z X) (hi : Function.Injective (materialCubicForm M)) :
    Function.Surjective (supportedMaterialResidual M hi C) ∧
      finrank ℝ (materialCubicHeld M)=2*n-1 ∧
      finrank ℝ (supportedMaterialResidual M hi C).ker=n := by
  have hBdim := B.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hB,finrank_top,hZ,hN] at hBdim
  have hBk : finrank ℝ B.ker=n := by omega
  have hCk : finrank ℝ C.ker=n := (supported_original_kernel_dimension B hB C hp).trans hBk
  have hCdim := C.toLinearMap.finrank_range_add_finrank_ker
  rw [hCk,hZ] at hCdim
  have hCr : finrank ℝ C.range=finrank ℝ N := by rw [hN]; omega
  have honto : Function.Surjective C := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hCr)
  let e := materialCubicRowEquiv M hi
  have hW : finrank ℝ (materialCubicHeld M)=2*n-1 := by
    have h := e.finrank_eq
    rw [hZ] at h
    omega
  have hres : Function.Surjective (supportedMaterialResidual M hi C) := honto.comp e.symm.surjective
  have hdim := (supportedMaterialResidual M hi C).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hres,finrank_top,hN,hW] at hdim
  exact ⟨hres,hW,by omega⟩

end ResidualDimensions

/-- This scalar is chosen before any material space, manifold, metric,
stress family or parameter chart. Its only input is the square-root
constant in the already measured single and double kernel bounds. -/
def measuredSignedGroupThreshold (c : ℝ) (hc : 0≤c) : ℕ :=
  Classical.choose (absolute_measured_group_costs c hc)

section CommonParameter

variable {I Z N V S X : Type*} [Fintype I]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private local instance msgeCommonSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- The original terminal labels, with values in their actual span.
The definition is valid even where the dimension of that span changes. -/
def measuredTerminalLabel (β : I → X) (i : I) : span ℝ (range β) :=
  ⟨β i,subset_span ⟨i,rfl⟩⟩

/-- In dimension at most one a nonzero direction spans the whole space.
In higher dimension, evaluation at an independent direction takes the
single kernel into the annihilator of the first direction. -/
theorem single_stress_kernel_bound_of_double_all_dimensions
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (hsym : ∀ w : W, ∀ x y : X, (w : LinearMap.BilinForm ℝ X) x y = (w : LinearMap.BilinForm ℝ X) y x)
    {J : ℕ} (hdouble : ∀ x y : X, LinearIndependent ℝ ![x,y] →
      finrank ℝ (doubleStressKernel W x y) ≤ J) (x : X) (hx : x ≠ 0) :
    finrank ℝ (W.subtype.flip x).ker ≤ finrank ℝ X - 1 + J := by
  by_cases hX : 1 < finrank ℝ X
  case neg =>
    have hspan : span ℝ ({x} : Set X) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      apply le_antisymm (Submodule.finrank_le _)
      rw [finrank_span_singleton hx]
      omega
    have hzero : (W.subtype.flip x).ker = ⊥ := by
      apply bot_unique
      intro w hw
      have hker : span ℝ ({x} : Set X) ≤ (w : LinearMap.BilinForm ℝ X).ker :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)
      rw [hspan] at hker
      change w = 0
      exact Subtype.ext (LinearMap.ker_eq_top.mp (top_unique hker))
    rw [hzero,finrank_bot]
    exact Nat.zero_le _
  obtain ⟨y,hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hX hx
  let K := (W.subtype.flip x).ker
  let T := (W.subtype.flip y).comp K.subtype
  have hxann : x ∈ T.range.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨w,rfl⟩
    exact (hsym w.val y x).trans (DFunLike.congr_fun w.property y)
  have hpos : 0 < finrank ℝ T.range.dualCoannihilator :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨x,hxann⟩,fun h => hx (congrArg Subtype.val h)⟩
  let inc : T.ker →ₗ[ℝ] doubleStressKernel W x y :=
    (K.subtype.comp T.ker.subtype).codRestrict _ fun w => by
      change ((W.subtype.flip x) w.val.val,(W.subtype.flip y) w.val.val) = (0,0)
      exact Prod.ext w.val.property w.property
  have hi : Function.Injective inc := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : doubleStressKernel W x y → W) h))
  have hk : finrank ℝ T.ker ≤ J :=
    ((LinearEquiv.ofInjective inc hi).finrank_eq.le.trans inc.range.finrank_le).trans (hdouble x y hxy)
  have ha := Subspace.finrank_add_finrank_dualCoannihilator_eq T.range
  have ht := T.finrank_range_add_finrank_ker
  have hrange : finrank ℝ T.range ≤ finrank ℝ X - 1 := by
    have hlt : finrank ℝ T.range < finrank ℝ X := by
      calc finrank ℝ T.range < finrank ℝ T.range + finrank ℝ T.range.dualCoannihilator :=
            Nat.lt_add_of_pos_right hpos
        _ = finrank ℝ X := ha
    exact Nat.le_sub_one_of_lt hlt
  change finrank ℝ K ≤ finrank ℝ X - 1 + J
  calc finrank ℝ K = finrank ℝ T.range + finrank ℝ T.ker := ht.symm
    _ ≤ (finrank ℝ X - 1) + J := Nat.add_le_add hrange hk

/-- Specialization of the single-kernel estimate to spaces with an
independent second direction. -/
theorem single_stress_kernel_bound_of_double
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (hX : 1 < finrank ℝ X)
    (hsym : ∀ w : W, ∀ x y : X, (w : LinearMap.BilinForm ℝ X) x y = (w : LinearMap.BilinForm ℝ X) y x)
    {J : ℕ} (hdouble : ∀ x y : X, LinearIndependent ℝ ![x,y] →
      finrank ℝ (doubleStressKernel W x y) ≤ J) (x : X) (hx : x ≠ 0) :
    finrank ℝ (W.subtype.flip x).ker ≤ finrank ℝ X - 1 + J :=
  single_stress_kernel_bound_of_double_all_dimensions W hsym hdouble x hx

/-- Elect one original raw parameter for the complete signed-group step.
The material form image and terminal labels may depend on both the slow
mark and the measured second reading. The same graph/second derivative
is used for all three exclusions, so their full-measure sets can be
intersected before any stress, sign or material point is selected.

Only the actual pointwise stress rank, double-kernel and label erasure
properties remain as inputs. Angular branch bounds, the high-corank
cutoff, the cubic conic charts, the definite plane and its projective
chart are conclusions of the election. The terminal span is allowed
to have dimension p-1. No smoothly chosen basis for it is assumed. -/
theorem ae_supported_material_signed_patches_of_double {n p J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n)
    (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ))
    (B : Z →L[ℝ] N) (hB : Function.Surjective B)
    (T : S × V → MaterialCubicOperator Z X)
    (β : S × V → I → X) (mask : S × V → I → ℝ)
    (hX : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hN : finrank ℝ N=n-1)
    (hmarks : finrank ℝ S≤n+1+n/20)
    (O : Set (S × V)) (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace p × S)) (hΩ : IsOpen Ω)
    (C : RealChartSpace p × S → Z →L[ℝ] N) (second : RealChartSpace p × S → V)
    (hpivot : ∀ z∈Ω,
      (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C z))).IsInvertible)
    (hΨ : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph B hB (C z),second z)) Ω)
    (hraw : ∀ z∈Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph B hB (C (q,z.2)),second (q,z.2))) z.1))
    (hl : l≤n/20) :
    ∀ᵐ q : RealChartSpace p, ∀ a : S, (q,a)∈Ω →
      let s := (a,second (q,a))
      s∈O → ∀ hi : Function.Injective (materialCubicForm (T s)),
      let W := materialCubicHeld (T s)
      let D := supportedMaterialResidual (T s) hi (C (q,a))
      let P := span ℝ (range (β s))
      n/20-1≤finrank ℝ P → finrank ℝ P≤l →
      (∀ L : Finset I, L.card=b → span ℝ (measuredTerminalLabel (β s) '' (L : Set I))=⊤) →
      e+b≤(Finset.univ.filter (fun i => mask s i≠0)).card+1 →
      (∀ L : Finset I, L.card=e → (∀ i∈L, mask s i≠0) →
        span ℝ (heldCubicSquare W P (measuredTerminalLabel (β s)) (mask s) '' (L : Set I))=⊤) →
      (∀ v : W, ∀ x y : X, (v : LinearMap.BilinForm ℝ X) x y=(v : LinearMap.BilinForm ℝ X) y x) →
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤J) →
      (∀ v : D.ker, v≠0 → 97*n/100≤finrank ℝ (kernelForm W D v).range) →
      ∃ hD : Function.Surjective D, ∀ (τ : D.ker) (sign : ℝ),
        n/9≤signedInertiaIndex (materialStressQuadratic W D τ) sign →
        let bad := materialAngularFailureCone W D ⊤ ∪ materialAngularFailureCone W D P
        Nonempty (MaterialSignedGroupPatch W D hD τ sign bad (β s) (mask s)
          96 (n/(17*96)) (n/9)) := by
  classical
  obtain ⟨hlarge,hrn,htest,hschur,hleft,hweak,hJt,ht,hcleft,hcweak⟩ :=
    Classical.choose_spec (absolute_measured_group_costs c hc) n hn J hJ
  have hn₁ : 1≤n := by omega
  have ha := ae_supported_label_span_angular_bounds B hB T β O hO hT hβ Ω hΩ C second
    hpivot hΨ hraw hX hZ hN hn₁ hmarks hschur
  have hh := ae_supported_high_corank_bound B hB T O hO hT Ω hΩ C second
    hpivot hΨ hraw hX hZ hN hn₁ hmarks
  have hcubic := ae_supported_material_cubic_cones B hB T β mask hX hZ hN hlarge hmarks
    O hO hT hβ hmask Ω hΩ C second hpivot hΨ hraw b e l hl
  filter_upwards [ha,hh,hcubic] with q hqa hqh hqc
  intro a haΩ
  dsimp only
  intro hs hi hPlower hPupper hlabels hcard herase hsym hdouble hrank
  let s := (a,second (q,a))
  let W := materialCubicHeld (T s)
  let D := supportedMaterialResidual (T s) hi (C (q,a))
  let P := span ℝ (range (β s))
  have hsingle' := single_stress_kernel_bound_of_double_all_dimensions W hsym hdouble
  obtain ⟨hfull,hterminal⟩ := hqa a haΩ hs hi hPlower hsym hsingle' hdouble hrank
  have hhigh := hqh a haΩ hs hi
  have hcone : MaterialCubicConicCharts W D P (β s) (mask s) 96 :=
    hqc a haΩ hs hi P (measuredTerminalLabel (β s)) (fun _ => rfl) hPupper hlabels hcard herase
      hsym J (97*n/100) hsingle' hdouble hrank (by rw [hX]; exact hcleft) hcweak
  obtain ⟨hD,hW,_⟩ := supported_material_residual_dimensions hn₁ B hB hZ hN (C (q,a))
    (hpivot _ haΩ) (T s) hi
  refine ⟨hD,?_⟩
  intro τ sign hinertia
  exact exists_material_patch_of_angular_branch_bounds W D hD hX hW hN τ sign (by norm_num) hrn
    htest hinertia P (β s) (mask s) hcone hsym hJt ht hsingle' hdouble hhigh hfull hterminal
    hrank hleft hweak

/-- The signed-patch election with both pointwise kernel bounds supplied. -/
theorem ae_supported_material_signed_patches {n p J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n)
    (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ))
    (B : Z →L[ℝ] N) (hB : Function.Surjective B)
    (T : S × V → MaterialCubicOperator Z X)
    (β : S × V → I → X) (mask : S × V → I → ℝ)
    (hX : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hN : finrank ℝ N=n-1)
    (hmarks : finrank ℝ S≤n+1+n/20)
    (O : Set (S × V)) (hO : IsOpen O) (hT : ContDiffOn ℝ ∞ T O)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace p × S)) (hΩ : IsOpen Ω)
    (C : RealChartSpace p × S → Z →L[ℝ] N) (second : RealChartSpace p × S → V)
    (hpivot : ∀ z∈Ω,
      (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C z))).IsInvertible)
    (hΨ : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph B hB (C z),second z)) Ω)
    (hraw : ∀ z∈Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph B hB (C (q,z.2)),second (q,z.2))) z.1))
    (hl : l≤n/20) :
    ∀ᵐ q : RealChartSpace p, ∀ a : S, (q,a)∈Ω →
      let s := (a,second (q,a))
      s∈O → ∀ hi : Function.Injective (materialCubicForm (T s)),
      let W := materialCubicHeld (T s)
      let D := supportedMaterialResidual (T s) hi (C (q,a))
      let P := span ℝ (range (β s))
      n/20-1≤finrank ℝ P → finrank ℝ P≤l →
      (∀ L : Finset I, L.card=b → span ℝ (measuredTerminalLabel (β s) '' (L : Set I))=⊤) →
      e+b≤(Finset.univ.filter (fun i => mask s i≠0)).card+1 →
      (∀ L : Finset I, L.card=e → (∀ i∈L, mask s i≠0) →
        span ℝ (heldCubicSquare W P (measuredTerminalLabel (β s)) (mask s) '' (L : Set I))=⊤) →
      (∀ v : W, ∀ x y : X, (v : LinearMap.BilinForm ℝ X) x y=(v : LinearMap.BilinForm ℝ X) y x) →
      (∀ x : X, x≠0 → finrank ℝ (W.subtype.flip x).ker≤n-1+J) →
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y)≤J) →
      (∀ v : D.ker, v≠0 → 97*n/100≤finrank ℝ (kernelForm W D v).range) →
      ∃ hD : Function.Surjective D, ∀ (τ : D.ker) (sign : ℝ),
        n/9≤signedInertiaIndex (materialStressQuadratic W D τ) sign →
        let bad := materialAngularFailureCone W D ⊤ ∪ materialAngularFailureCone W D P
        Nonempty (MaterialSignedGroupPatch W D hD τ sign bad (β s) (mask s)
          96 (n/(17*96)) (n/9)) := by
  filter_upwards [ae_supported_material_signed_patches_of_double (b := b) (e := e) c hc hn hJ B hB T β mask
    hX hZ hN hmarks O hO hT hβ hmask Ω hΩ C second hpivot hΨ hraw hl] with q hq
  intro a ha
  dsimp only
  intro hs hi hlo hup hlabels hcard herase hsym _ hdouble hrank
  exact hq a ha hs hi hlo hup hlabels hcard herase hsym hdouble hrank

end CommonParameter

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.absolute_measured_group_costs
#print axioms CriticalEmbedding.SignedPencils.P03.supported_material_residual_dimensions
#print axioms CriticalEmbedding.SignedPencils.P03.ae_supported_material_signed_patches

