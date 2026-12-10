import CriticalEmbedding.SignedPencils.P03.MeasuredSecondSquareElection
import CriticalEmbedding.SignedPencils.P03.MaterialAngularFailureCover
import CriticalEmbedding.SignedPencils.P03.MeasuredMaterialCubicCone

/-! # Angular failure dimensions at the original measured compression

The measured graph identifies the actual original kernel with the kernel
of the residual on the moving space of forms. The same raw parameter
meets the paired square and angular incidence bounds for every later
choice of mark, normalized sheet, or actual kernel basis. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter Topology MeasureTheory GlobalEmbedding.Paper SignedPencilScratch
open scoped ContDiff MeasureTheory

section Residual

variable {K N Z X : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (B : Z →L[ℝ] N) (hB : Function.Surjective B)
  (M : MaterialCubicOperator Z X) (hi : Function.Injective (materialCubicForm M))
  (C : Z →L[ℝ] N) (hp : (supportedKernelRightBlock (supportedRankKernelChartOperator B hB C)).IsInvertible)

private local instance mafdSubBilinAddCommGroup1 (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

include hp in
/-- The ordered graph labels are the very vectors of the actual measured
kernel. The row equality keeps both the left frame and every square
reading in their original coordinates. -/
theorem supportedAngularKernelEquiv :
    ∃ e : B.ker ≃ₗ[ℝ] (supportedMaterialResidual M hi C).ker,
      ∀ k, materialCubicRow M (originalGraphFrame (supportedRankKernelCoordinates B)
        (supportedRankKernelGraph B hB C) k) = (e k : materialCubicHeld M) := by
  let T := originalGraphFrame (supportedRankKernelCoordinates B) (supportedRankKernelGraph B hB C)
  let F := (materialCubicRow M).comp T
  have hT : Function.Injective T := by
    intro a b h
    exact congrArg Prod.fst ((supportedRankKernelCoordinates B).injective h)
  have hf : Function.Injective F := (materialCubicRowEquiv M hi).injective.comp hT
  have hF : F.range = (supportedMaterialResidual M hi C).ker := by
    obtain ⟨c,hc⟩ := hp
    have hker := supportedKernelParametrization_range B hB C c hc.symm
    have ht : T.range = C.ker := by
      rw [show T=(supportedKernelParametrization B hB C).toLinearMap from originalGraphFrame_supported B hB C]
      exact hker
    rw [show F.range=T.range.map (materialCubicRow M) from LinearMap.range_comp _ _,ht,supportedMaterialResidual_ker]
  let e := (LinearEquiv.ofInjective F hf).trans (LinearEquiv.ofEq _ _ hF)
  exact ⟨e,fun _ => rfl⟩

end Residual

section Raw

variable {Z N V S X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {p G r J t : ℕ} (B : Z →L[ℝ] N) (hB : Function.Surjective B)
  (M : S × V → MaterialCubicOperator Z X) (τ : S × V → Y →L[ℝ] X)
  (O : Set (S × V)) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O) (hτ : ContDiffOn ℝ ∞ τ O)
  (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
  (C : RealChartSpace p × S → Z →L[ℝ] N) (sec : RealChartSpace p × S → V)
  (hpiv : ∀ z ∈ D, (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C z))).IsInvertible)
  (hF : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph B hB (C z),sec z)) D)
  (hr : ∀ z ∈ D, Function.Surjective (fderiv ℝ (fun q =>
    (supportedRankKernelGraph B hB (C (q,z.2)),sec (q,z.2))) z.1))

private local instance mafdSubBilinAddCommGroup2 (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

include hO hM hτ hD hpiv hF hr in
theorem ae_supported_angular_branch_bounds
    (hZ : finrank ℝ Z = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X) (hk : finrank ℝ B.ker = finrank ℝ X)
    (hsquare : finrank ℝ S+2*finrank ℝ X < 2*finrank ℝ B.ker+2*t)
    (hcost : finrank ℝ S+G*finrank ℝ X < G*t+G*(finrank ℝ Y-(J+G*r+1)))
    (hJ : 1+J<t) (hright : r*G+J<t) :
    ∀ᵐ q : RealChartSpace p, ∀ a, (q,a) ∈ D →
      let s := (a,sec (q,a))
      s ∈ O → ∀ hi : Function.Injective (materialCubicForm (M s)), Function.Injective (τ s) →
      let W := materialCubicHeld (M s)
      let D₀ := supportedMaterialResidual (M s) hi (C (q,a))
      (∀ v : W, ∀ x y : X, (v : LinearMap.BilinForm ℝ X) x y=(v : LinearMap.BilinForm ℝ X) y x) →
      (∀ x : X, x ≠ 0 → finrank ℝ (W.subtype.flip x).ker ≤ finrank ℝ X-1+J) →
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J) →
      ∀ R : ℕ, (∀ v : D₀.ker, v ≠ 0 → R ≤ finrank ℝ (kernelForm W D₀ v).range) →
      r*G+finrank ℝ X<t+R → AngularFailureBranchBound W D₀ (τ s).range r t := by
  let j := supportedRankKernelCoordinates B
  let F := fun z => (supportedRankKernelGraph B hB (C z),sec z)
  have heach (b : {d : ℕ // t ≤ d}) := ae_secondReading_angular_failure_tuples (d := b.val) (G := G) (r := r) (J := J)
    j M τ O hO hM hτ hZ hn D hD F hF hr (hcost.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left G b.property) _))
  filter_upwards [ae_secondReading_square_branch_bound j M O hO hM D hD F hF hr hsquare,ae_all_iff.mpr heach] with q hsqraw hraw
  intro a ha s hs hi hτi W D₀ hsym hsingle hdouble R hR hleft d U φ ell hU hne hφ him hnorm hlevel hbad
  let T := originalGraphFrame j (F (q,a)).1
  obtain ⟨e,he⟩ := supportedAngularKernelEquiv B hB (M s) hi (C (q,a)) (hpiv _ ha)
  have hW := (materialCubicRowEquiv (M s) hi).finrank_eq.symm.trans hZ
  have hsq : finrank ℝ D₀.ker=finrank ℝ X := e.finrank_eq.symm.trans hk
  by_contra! hd
  obtain ⟨O',z,hO',hz,hsm,hinj,hprod⟩ := angular_failure_branch_eligible_product (M s) D₀ (τ s).range
    T e he (hsqraw a ha hs hW hsym J hJ hsingle) hd hW hsq hsym J R hsingle hdouble hR U hU hne φ hφ him
    ell hnorm hlevel hbad (hleft.trans_le (Nat.add_le_add_right hd _)) (hright.trans_le hd)
  let φ' := fun (w : Fin G → RealChartSpace d) i => cubicKernelCoordinatesEquiv X (φ (w i))
  obtain ⟨w,hw,hmiss⟩ := hraw ⟨d,hd⟩ O' φ' z hO' hz hsm hinj
  apply hmiss a ha hs
  refine ⟨hi,hτi,hsym,hdouble,?_⟩
  simpa only [φ',LinearEquiv.symm_apply_apply] using hprod w hw

end Raw

section Both

variable {Z N V S X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {n p J cut : ℕ} (B : Z →L[ℝ] N) (hB : Function.Surjective B)
  (M : S × V → MaterialCubicOperator Z X) (τ : S × V → Y →L[ℝ] X)
  (O : Set (S × V)) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O) (hτ : ContDiffOn ℝ ∞ τ O)
  (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
  (C : RealChartSpace p × S → Z →L[ℝ] N) (sec : RealChartSpace p × S → V)
  (hpiv : ∀ z ∈ D, (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C z))).IsInvertible)
  (hF : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph B hB (C z),sec z)) D)
  (hr : ∀ z ∈ D, Function.Surjective (fderiv ℝ (fun q => (supportedRankKernelGraph B hB (C (q,z.2)),sec (q,z.2))) z.1))

private local instance mafdSubBilinAddCommGroup3 (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

include hO hM hτ hD hpiv hF hr in
/-- The two manuscript angular conclusions use one original rotation and
one measured compression, simultaneously for every mark and every
nullity below the cutoff. The test on the whole space uses pairs and
the terminal test uses 64-tuples. -/
theorem ae_supported_full_terminal_angular_bounds
    (hX : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hN : finrank ℝ N=n-1)
    (hY : n/20-1 ≤ finrank ℝ Y) (hn : 1≤n) (hmarks : finrank ℝ S≤n+1+n/20)
    (hbudget : ∀ r<cut, SchurMarkedDimension n r (J+1)) :
    ∀ᵐ q : RealChartSpace p, ∀ a, (q,a) ∈ D →
      let s := (a,sec (q,a))
      s ∈ O → ∀ hi : Function.Injective (materialCubicForm (M s)), Function.Injective (τ s) →
      let W := materialCubicHeld (M s)
      let D₀ := supportedMaterialResidual (M s) hi (C (q,a))
      (∀ v : W, ∀ x y : X, (v : LinearMap.BilinForm ℝ X) x y=(v : LinearMap.BilinForm ℝ X) y x) →
      (∀ x : X, x ≠ 0 → finrank ℝ (W.subtype.flip x).ker ≤ finrank ℝ X-1+J) →
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J) →
      (∀ v : D₀.ker, v ≠ 0 → 97*n/100 ≤ finrank ℝ (kernelForm W D₀ v).range) →
      (∀ r<cut, AngularFailureBranchBound W D₀ ⊤ r (n-1-pencilTestDim 96 n)) ∧
      (∀ r<cut, AngularFailureBranchBound W D₀ (τ s).range r (n-1-pencilTestDim 96 n)) := by
  classical
  let t := n-1-pencilTestDim 96 n
  let idTest := fun _ : S × V => ContinuousLinearMap.id ℝ X
  have hwhole : ∀ s, (idTest s).range=⊤ := fun _ => LinearMap.range_eq_top.mpr Function.surjective_id
  have h₁ : finrank ℝ Z=2*finrank ℝ X-1 := by rw [hZ,hX]; omega
  have h₂ : 1≤finrank ℝ X := hX.symm ▸ hn
  have hnull := B.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hB,finrank_top,hZ,hN] at hnull
  have hk : finrank ℝ B.ker=finrank ℝ X := by rw [hX]; omega
  have heach (r : Fin cut) := by
    have hb := hbudget r.val r.isLt
    have hs := squareZeroMarked_cost hb hmarks
    have hsq : finrank ℝ S+2*finrank ℝ X < 2*finrank ℝ B.ker+2*t := by rw [hk,hX]; exact hs
    obtain ⟨hJ',⟨hL,hR'⟩,hL',hR''⟩ := angularMarked_directness hb
    have hJ : 1+J<t := by omega
    have hR : 2*r.val+J<t := by omega
    have hR64 : 64*r.val+J<t := by omega
    have h2 : finrank ℝ S+2*finrank ℝ X < 2*t+2*(finrank ℝ X-(J+2*r.val+1)) := by
      have h := hb.1
      change _ < 2*t+2*(n-(J+1+2*r.val+1)) at h
      rw [hX]; omega
    have h64 : finrank ℝ S+64*finrank ℝ X < 64*t+64*(finrank ℝ Y-(J+64*r.val+1)) := by
      have h := hb.2
      change _ < 64*t+64*(n/20-(J+1+64*r.val+1)) at h
      have hm : n/20-(J+1+64*r.val+1) ≤ finrank ℝ Y-(J+64*r.val+1) := by omega
      rw [hX]; omega
    have hs₁ := ae_supported_angular_branch_bounds (r := r.val) (G := 2) (J := J)
      B hB M idTest O hO hM contDiffOn_const D hD C sec hpiv hF hr h₁ h₂ hk hsq h2 hJ (by simpa [mul_comm] using hR)
    have hs₂ := ae_supported_angular_branch_bounds (r := r.val) (G := 64) (J := J)
      B hB M τ O hO hM hτ D hD C sec hpiv hF hr h₁ h₂ hk hsq h64 hJ (by simpa [mul_comm] using hR64)
    exact hs₁.and hs₂
  filter_upwards [ae_all_iff.mpr heach] with q hq
  dsimp only
  intro a ha hs hi hτi hsym hsingle hdouble hrank
  constructor
  · intro r hr'
    let s := (a,sec (q,a))
    have hleft := (angularMarked_directness (hbudget r hr')).2.1.1
    have h := (hq ⟨r,hr'⟩).1 a ha hs hi Function.injective_id hsym hsingle hdouble (97*n/100) hrank
      (by simpa [hX,mul_comm r 2] using hleft)
    rwa [hwhole s] at h
  · intro r hr'
    have hleft := (angularMarked_directness (hbudget r hr')).2.2.1
    exact (hq ⟨r,hr'⟩).2 a ha hs hi hτi hsym hsingle hdouble (97*n/100) hrank
      (by simpa [hX,mul_comm r 64] using hleft)

end Both

end CriticalEmbedding.SignedPencils.P03
