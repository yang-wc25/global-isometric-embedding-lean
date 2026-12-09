import CriticalEmbedding.SignedPencils.P03.ParallelSquareElection
import CriticalEmbedding.SignedPencils.P03.SchurMarkedDimension

/-! # The dimension of the square-zero directions in the elected kernel

Differentiate the square reading on an actual immersed branch to find
two independent squares in its product. The same two readings persist
on an open subpatch of the product. Both graph variables and both
directions refer to the same original marked kernel. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Filter Topology MeasureTheory GlobalEmbedding.Paper SignedPencilScratch
open scoped ContDiff MeasureTheory

section Branch

variable {X Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  (M : MaterialCubicOperator Z X)

private local instance psbSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- Any open piece of dimension greater than dim L + J contains an
actual square outside L, including when L is a previously chosen line. -/
theorem squareReading_outside_on_branch (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsym : ∀ q : W, ∀ u v : X, (q : LinearMap.BilinForm ℝ X) u v = (q : LinearMap.BilinForm ℝ X) v u)
    (L : Submodule ℝ (Module.Dual ℝ W)) (J : ℕ)
    (hJ : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J)
    {d : ℕ} (U : Set (RealChartSpace d)) (hU : IsOpen U) (hne : U.Nonempty)
    (φ : RealChartSpace d → X) (hφ : ContDiffOn ℝ ∞ φ U)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ φ x)) (hn : ∀ x ∈ U, φ x ≠ 0)
    (hd : finrank ℝ L + J < d) :
    ∃ x ∈ U, materialDirectionReading W (φ x) (φ x) ∉ L := by
  by_contra! h
  obtain ⟨z,hz⟩ := hne
  apply (not_le_of_gt hd)
  apply parallel_quadratic_branch_dimension W (LinearMap.id : W →ₗ[ℝ] W) Function.surjective_id
    hW hsym L J hJ φ z ((hφ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) (hi z hz) (hn z hz)
  filter_upwards [hU.mem_nhds hz] with x hx
  exact (materialDirectionReading_mem_iff W L (φ x) (φ x)).mp (h x hx)

theorem exists_open_independent_squares
    (hW : finrank ℝ (materialCubicHeld M) = 2*finrank ℝ X-1)
    (hsym : ∀ q : materialCubicHeld M, ∀ u v : X,
      (q : LinearMap.BilinForm ℝ X) u v = (q : LinearMap.BilinForm ℝ X) v u)
    (J : ℕ) (hJ : ∀ u : X, u ≠ 0 →
      finrank ℝ ((materialCubicHeld M).subtype.flip u).ker ≤ finrank ℝ X-1+J)
    {d : ℕ} (U : Set (RealChartSpace d)) (hU : IsOpen U) (hne : U.Nonempty)
    (φ : RealChartSpace d → X) (hφ : ContDiffOn ℝ ∞ φ U)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ φ x)) (hn : ∀ x ∈ U, φ x ≠ 0)
    (hd : 1+J < d) :
    ∃ (V : Set (Fin 2 → RealChartSpace d)) (z : Fin 2 → RealChartSpace d),
      IsOpen V ∧ z ∈ V ∧ ContDiffAt ℝ ∞ (fun y : Fin 2 → RealChartSpace d => fun i => φ (y i)) z ∧
      Function.Injective (fderiv ℝ (fun y : Fin 2 → RealChartSpace d => fun i => φ (y i)) z) ∧
      ∀ y ∈ V, (∀ i, y i ∈ U) ∧ LinearIndependent ℝ (fun i => (materialSquareSlot M (φ (y i))).toLinearMap) := by
  classical
  let W := materialCubicHeld M
  let read := fun x => materialDirectionReading W (φ x) (φ x)
  have hbot : finrank ℝ (⊥ : Submodule ℝ (Module.Dual ℝ W)) + J < d := by rw [finrank_bot]; omega
  obtain ⟨a,ha,ha'⟩ := squareReading_outside_on_branch W hW hsym ⊥ J hJ U hU hne φ hφ hi hn hbot
  have h₀ : read a ≠ 0 := fun h => ha' (show read a ∈ ⊥ from h ▸ (⊥ : Submodule ℝ (Module.Dual ℝ W)).zero_mem)
  have hline : finrank ℝ (ℝ ∙ read a)+J < d := by rw [finrank_span_singleton h₀]; exact hd
  obtain ⟨b,hb,hb'⟩ := squareReading_outside_on_branch W hW hsym (ℝ ∙ read a) J hJ U hU hne φ hφ hi hn hline
  let z : Fin 2 → RealChartSpace d := ![a,b]
  let F := fun y : Fin 2 → RealChartSpace d => fun i => φ (y i)
  have hz (i : Fin 2) : z i ∈ U := by fin_cases i <;> assumption
  have hread : LinearIndependent ℝ (fun i => read (z i)) := by
    have he : (fun i => read (z i)) = ![read a,read b] := by funext i; fin_cases i <;> rfl
    rw [he,LinearIndependent.pair_iff' h₀]
    exact fun c hc => hb' (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)
  let P := (materialCubicRow M).dualMap
  have hP : Function.Injective P := LinearMap.dualMap_injective_of_surjective (materialCubicRow_surjective M)
  have hslots : LinearIndependent ℝ (fun i => (materialSquareSlot M (φ (z i))).toLinearMap) :=
    hread.map' P (LinearMap.ker_eq_bot.mpr hP)
  let base := finBasis ℝ Z
  let coord := (base.constr (M' := ℝ) ℝ).symm
  let c := fun (y : Fin 2 → RealChartSpace d) (i : Fin 2) =>
    coord (materialSquareSlot M (φ (y i))).toLinearMap
  have hind : LinearIndependent ℝ (c z) := hslots.map' coord.toLinearMap (LinearMap.ker_eq_bot.mpr coord.injective)
  have hc : ContinuousAt c z := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro k
    have hu : ContinuousAt (fun y : Fin 2 → RealChartSpace d => φ (y i)) z :=
      ContinuousAt.comp (g := φ) (f := fun y : Fin 2 → RealChartSpace d => y i) (x := z)
        (hφ.continuousOn.continuousAt (hU.mem_nhds (hz i))) ((continuous_apply i).continuousAt (x := z))
    change ContinuousAt (fun y : Fin 2 → RealChartSpace d => M (base k) (φ (y i)) (φ (y i))) z
    exact ((M (base k)).continuous.continuousAt.comp hu).clm_apply hu
  have hl : ∀ᶠ y : Fin 2 → RealChartSpace d in 𝓝 z, ∀ i, y i ∈ U :=
    Filter.eventually_all.mpr fun i => (continuous_apply i).continuousAt.tendsto.eventually (hU.mem_nhds (hz i))
  obtain ⟨V,hVU,hV,hzV⟩ := mem_nhds_iff.mp
    (inter_mem hl (hc.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hind)))
  have hsm : ContDiffAt ℝ ∞ F z := contDiffAt_pi.mpr fun i =>
    (hφ.contDiffAt (hU.mem_nhds (hz i))).comp z (ContinuousLinearMap.proj i : (Fin 2 → RealChartSpace d) →L[ℝ] _).contDiff.contDiffAt
  have hder : HasFDerivAt F (ContinuousLinearMap.pi fun i : Fin 2 =>
      (fderiv ℝ φ (z i)).comp (ContinuousLinearMap.proj i)) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact ((hφ.contDiffAt (hU.mem_nhds (hz i))).differentiableAt (by simp)).hasFDerivAt.comp z (hasFDerivAt_apply i z)
  refine ⟨V,z,hV,hzV,hsm,?_,?_⟩
  · rw [hder.fderiv]
    exact fun x y h => funext fun i => hi (z i) (hz i) (congrFun h i)
  · intro y hy
    exact ⟨(hVU hy).1,LinearIndependent.of_comp coord.toLinearMap (hVU hy).2⟩

end Branch

section SquareZero

variable {Z K X : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (M : MaterialCubicOperator Z X) (F : K →ₗ[ℝ] Z)

def materialSquareZeroCone : Set X := {x | ∀ k : K, M (F k) x x = 0}

theorem materialSquareZeroCone_closed : IsClosed (materialSquareZeroCone M F) := by
  have he : materialSquareZeroCone M F = ⋂ k : K, {x : X | M (F k) x x = 0} := by ext x; simp [materialSquareZeroCone]
  rw [he]
  exact isClosed_iInter fun k => isClosed_eq ((M (F k)).continuous.clm_apply continuous_id) continuous_const

theorem materialSquareZeroCone_smul (c : ℝ) (x : X) (hx : x ∈ materialSquareZeroCone M F) :
    c • x ∈ materialSquareZeroCone M F := by
  intro k
  simp [map_smul, hx k]

def SquareZeroBranchBound (t : ℕ) : Prop :=
  ∀ (d : ℕ) (U : Set (RealChartSpace d)) (φ : RealChartSpace d → X), IsOpen U → U.Nonempty →
    ContDiffOn ℝ ∞ φ U → (∀ z ∈ U, Function.Injective (fderiv ℝ φ z)) →
    (∀ z ∈ U, φ z ≠ 0) → (∀ z ∈ U, φ z ∈ materialSquareZeroCone M F) → d < t

/-- The normalized square-zero set is the exact union of analytic
branches, formed from the scalar equations for a basis of the original
kernel and one affine normalization equation. -/
theorem squareZeroCone_projective_cover {t : ℕ} (hbound : SquareZeroBranchBound M F t) :
    ∃ (I : Type) (_ : Countable I) (d : I → ℕ) (U : ∀ i, Set (RealChartSpace (d i)))
      (γ : ∀ i, RealChartSpace (d i) → X),
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (γ i) (U i) ∧ d i < t ∧
        ∀ z ∈ U i, γ i z ∈ materialSquareZeroCone M F) ∧
      ∀ x ∈ materialSquareZeroCone M F, x ≠ 0 →
        ∃ i z, z ∈ U i ∧ ∃ c : ℝ, c ≠ 0 ∧ c • x = γ i z := by
  classical
  let n := finrank ℝ X
  let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
  let b := finBasis ℝ K
  let eqn (i : Fin n) : Unit ⊕ Fin (finrank ℝ K) → RealChartSpace n → ℝ
    | .inl _ => fun v => v i-1
    | .inr a => fun v => M (F (b a)) (e.symm v) (e.symm v)
  have he (i : Fin n) (a : Unit ⊕ Fin (finrank ℝ K)) : AnalyticOnNhd ℝ (eqn i a) univ := by
    intro v _
    cases a with
    | inl a => exact ((ContinuousLinearMap.proj i : RealChartSpace n →L[ℝ] ℝ).analyticAt v).sub analyticAt_const
    | inr a =>
      exact AnalyticAt.comp (f := fun x : RealChartSpace n => (e.symm x, e.symm x))
        ((M (F (b a))).analyticAt_bilinear (e.symm v, e.symm v))
        ((e.symm.analyticAt v).prod (e.symm.analyticAt v))
  have hz (i : Fin n) (v : RealChartSpace n) :
      (∀ a, eqn i a v = 0) ↔ v i=1 ∧ e.symm v ∈ materialSquareZeroCone M F := by
    constructor
    · intro h
      have hzero : (materialSquareSlot M (e.symm v)).toLinearMap.comp F = 0 :=
        b.ext fun a => h (.inr a)
      exact ⟨sub_eq_zero.mp (h (.inl ())),fun k => DFunLike.congr_fun hzero k⟩
    · rintro ⟨h,hs⟩ (a|a)
      · exact sub_eq_zero.mpr h
      · exact hs (b a)
  choose I hI B hcover using fun i => realAnalytic_system_countable_branches univ isOpen_univ (eqn i) (he i)
  letI (i : Fin n) : Countable (I i) := hI i
  let Ix := (i : Fin n) × {a : I i // (B i a).domain.Nonempty}
  let b' := fun i : Ix => B i.1 i.2.val
  let γ := fun i : Ix => e.symm ∘ (b' i).map
  have hp (i : Ix) (z) (hz' : z ∈ (b' i).domain) :
      (b' i).map z i.1 = 1 ∧ γ i z ∈ materialSquareZeroCone M F := by
    have hm : (b' i).map z ∈ ⋃ a, (B i.1 a).image := mem_iUnion.mpr ⟨i.2.val,mem_image_of_mem _ hz'⟩
    rw [← hcover i.1] at hm
    exact (hz i.1 _).mp hm.2
  have hs (i : Ix) : ContDiffOn ℝ ∞ (γ i) (b' i).domain := fun z h =>
    ((e.symm.analyticAt _).comp ((b' i).analytic z h)).contDiffAt.contDiffWithinAt
  refine ⟨Ix,inferInstance,fun i => (b' i).dim,fun i => (b' i).domain,γ,?_,?_⟩
  · intro i
    refine ⟨(b' i).isOpen_domain,hs i,hbound _ _ _ (b' i).isOpen_domain i.2.property (hs i) ?_ ?_
      (fun z hz' => (hp i z hz').2),fun z hz' => (hp i z hz').2⟩
    · intro z hz'
      rw [show γ i = e.symm ∘ (b' i).map from rfl,fderiv_comp z e.symm.differentiableAt
        ((b' i).analytic z hz').differentiableAt,e.symm.hasFDerivAt.fderiv]
      exact e.symm.injective.comp ((b' i).immersive z hz')
    · intro z hz' h
      have h₁ : (b' i).map z = 0 := by
        have hh := congrArg e h
        simpa [γ] using hh
      simpa [h₁] using (hp i z hz').1
  · intro x hx hne
    have hn : e x ≠ 0 := fun h => hne (e.injective (h.trans e.map_zero.symm))
    obtain ⟨i,hi⟩ : ∃ i, e x i ≠ 0 := by by_contra! h; exact hn (funext h)
    let c := (e x i)⁻¹
    have hc : c ≠ 0 := inv_ne_zero hi
    have hn' : e (c • x) i = 1 := by simp [c,map_smul,Pi.smul_apply,smul_eq_mul,hi]
    have hzero : e.symm (e (c • x)) ∈ materialSquareZeroCone M F := by
      rw [e.symm_apply_apply]; exact materialSquareZeroCone_smul M F c x hx
    have hmem : e (c • x) ∈ (univ ∩ {v | ∀ a, eqn i a v = 0}) := ⟨mem_univ _,(hz i _).mpr ⟨hn',hzero⟩⟩
    rw [hcover i] at hmem
    obtain ⟨a,z,hz',heq⟩ := mem_iUnion.mp hmem
    exact ⟨⟨i,a,z,hz'⟩,z,hz',c,hc,(e.symm_apply_apply _).symm.trans (congrArg e.symm heq.symm)⟩

end SquareZero

section Raw

variable {K H Z S X : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {p t : ℕ} (j : (K × H) ≃L[ℝ] Z) (M : S → MaterialCubicOperator Z X)
  (O : Set S) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O)
  (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
  (T : RealChartSpace p × S → K →L[ℝ] H) (hT : ContDiffOn ℝ ∞ T D)
  (ht : ∀ x ∈ D, Function.Surjective (fderiv ℝ (fun q => T (q,x.2)) x.1))

private local instance psbSubBilinAddCommGroup2 (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

include hO hM hD hT ht in
/-- All later choices of a qualifying mark and all normalized immersed
square-zero branches obey the strict bound for the same original raw parameter. -/
theorem ae_parallelSquare_branch_bound (hcost : finrank ℝ S + 2*finrank ℝ X < 2*finrank ℝ K + 2*t) :
    ∀ᵐ q : RealChartSpace p, ∀ s ∈ O, (q,s) ∈ D →
      finrank ℝ (materialCubicHeld (M s)) = 2*finrank ℝ X-1 →
      (∀ v : materialCubicHeld (M s), ∀ x y : X, (v : LinearMap.BilinForm ℝ X) x y = (v : LinearMap.BilinForm ℝ X) y x) →
      ∀ J : ℕ, 1+J < t → (∀ x : X, x ≠ 0 →
        finrank ℝ ((materialCubicHeld (M s)).subtype.flip x).ker ≤ finrank ℝ X-1+J) →
      SquareZeroBranchBound (M s) (originalGraphFrame j (T (q,s))) t := by
  classical
  have heach (a : {d : ℕ // t ≤ d}) := ae_parallelSquare_original_kernelGraph (d := a.val)
    j M O hO hM D hD T hT ht (by have ha := a.property; omega)
  filter_upwards [ae_all_iff.mpr heach] with q hq
  intro s hs hD' hW hsym J hsmall hJ d U φ hU hne hφ hi hn hzero
  by_contra! hd
  obtain ⟨V,z,hV,hz,hsm,hinj,hgood⟩ := exists_open_independent_squares (M s) hW hsym J hJ U hU hne
    φ hφ hi hn (hsmall.trans_le hd)
  obtain ⟨w,hw,hmiss⟩ := hq ⟨d,hd⟩ V (fun y i => φ (y i)) z hV hz hsm hinj
  exact hmiss s hs hD' (hgood w hw).2 (fun k i => hzero (w i) ((hgood w hw).1 i) k)

end Raw

section Measured

variable {Z V X S A : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {p t : ℕ} (B : Z →L[ℝ] V) (hB : Function.Surjective B)

private local instance psbSubBilinAddCommGroup3 (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

private theorem psb_surjective_fderiv_fst {p : ℕ} {U V A : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : RealChartSpace p → (U →L[ℝ] V)} {g : RealChartSpace p → A} {x : RealChartSpace p}
    (hf : HasFDerivAt (fun q => (f q, g q)) (fderiv ℝ (fun q => (f q, g q)) x) x)
    (hs : Function.Surjective (fderiv ℝ (fun q => (f q, g q)) x)) :
    Function.Surjective (fderiv ℝ f x) := by
  rw [(HasFDerivAt.fst hf).fderiv]
  intro y
  obtain ⟨v, hv⟩ := hs (y, 0)
  exact ⟨v, congrArg Prod.fst hv⟩

/-- The measured graph of the original compression produces the countable
low-dimensional projective cover at every qualifying mark after a single
rotation. Every point of every returned chart satisfies the square equations. -/
theorem ae_measured_squareZero_projective_cover
    (M : S → MaterialCubicOperator Z X) (O : Set S) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O)
    (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
    (C : RealChartSpace p × S → Z →L[ℝ] V) (second : RealChartSpace p × S → A)
    (hΨ : ContDiffOn ℝ ∞ (fun x => (supportedRankKernelGraph B hB (C x),second x)) D)
    (hraw : ∀ x ∈ D, let Ψ := fun q : RealChartSpace p => (supportedRankKernelGraph B hB (C (q,x.2)),second (q,x.2))
      HasFDerivAt Ψ (fderiv ℝ Ψ x.1) x.1 ∧ Function.Surjective (fderiv ℝ Ψ x.1))
    (hcost : finrank ℝ S + 2*finrank ℝ X < 2*finrank ℝ B.ker + 2*t) :
    ∀ᵐ q : RealChartSpace p, ∀ s ∈ O, (q,s) ∈ D →
      finrank ℝ (materialCubicHeld (M s)) = 2*finrank ℝ X-1 →
      (∀ v : materialCubicHeld (M s), ∀ x y : X, (v : LinearMap.BilinForm ℝ X) x y = (v : LinearMap.BilinForm ℝ X) y x) →
      ∀ J : ℕ, 1+J < t → (∀ x : X, x ≠ 0 →
        finrank ℝ ((materialCubicHeld (M s)).subtype.flip x).ker ≤ finrank ℝ X-1+J) →
      let K := (supportedKernelParametrization B hB (C (q,s))).toLinearMap
      ∃ (I : Type) (_ : Countable I) (d : I → ℕ) (U : ∀ i, Set (RealChartSpace (d i)))
        (γ : ∀ i, RealChartSpace (d i) → X),
        (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (γ i) (U i) ∧ d i < t ∧
          ∀ z ∈ U i, γ i z ∈ materialSquareZeroCone (M s) K) ∧
        ∀ x ∈ materialSquareZeroCone (M s) K, x ≠ 0 →
          ∃ i z, z ∈ U i ∧ ∃ c : ℝ, c ≠ 0 ∧ c • x = γ i z := by
  let T := fun x => supportedRankKernelGraph B hB (C x)
  have ht (x : RealChartSpace p × S) (hx : x ∈ D) :
      Function.Surjective (fderiv ℝ (fun q => T (q,x.2)) x.1) :=
    psb_surjective_fderiv_fst (hraw x hx).1 (hraw x hx).2
  filter_upwards [ae_parallelSquare_branch_bound (supportedRankKernelCoordinates B) M O hO hM D hD T hΨ.fst ht hcost] with q hq
  intro s hs hD' hW hsym J hcostJ hsingle
  have h := hq s hs hD' hW hsym J hcostJ hsingle
  simp only [T,originalGraphFrame_supported] at h
  exact squareZeroCone_projective_cover _ _ h

/-- The same absolute comparison used for the full angular test also
pays for the two square restrictions with affine direction parameters. -/
theorem squareZeroMarked_cost {n j J marks : ℕ} (h : SchurMarkedDimension n j J) (hm : marks ≤ n+1+n/20) :
    marks+2*n < 2*n+2*(n-1-pencilTestDim 96 n) := by
  have h₂ := h.1
  have hc := Nat.sub_le n (J+2*j+1)
  omega

end Measured

end CriticalEmbedding.SignedPencils.P03
