import CriticalEmbedding.SignedPencils.P03.MeasuredAngularFailureDimension
import CriticalEmbedding.SignedPencils.P03.MeasuredKernelRankElection

/-! # High-nullity exclusion with the measured second reading

At an onto evaluation the full matrix of the original evaluations on the
ordered kernel frame varies submersively, with the material and its
measured second reading fixed. The exact-nullity equations have the
square codimension, and the second reading is matched at the same mark. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set Filter Topology MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade SignedPencilScratch
open scoped ContDiff MeasureTheory

section Rank

universe a

variable {A : Type a} {K Y Z : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Local Schur equations at every point of an arbitrary qualifying
exact-nullity subset. Surjectivity is required only at the qualifying
points; the resulting cover also tracks the chosen smooth projection. -/
theorem projected_exact_nullity_charts
    (O : Set A) (hO : IsOpen O) (F : A → K →L[ℝ] Y) (hF : ContDiffOn ℝ ∞ F O)
    (B : Set A) (k : ℕ) (hB : ∀ w ∈ B, w ∈ O ∧ finrank ℝ (F w).ker=k ∧ Function.Surjective (fderiv ℝ F w))
    (hsize : finrank ℝ K=finrank ℝ Y) (proj : A → Z) (hp : ContDiffOn ℝ ∞ proj O) :
    ∃ (I : Type a) (_ : Countable I) (m : I → ℕ) (U : ∀ i, Set (RealChartSpace (m i)))
      (g : ∀ i, RealChartSpace (m i) → Z),
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (g i) (U i) ∧ m i+k*k ≤ finrank ℝ A) ∧
      ∀ w ∈ B, ∃ i z, z ∈ U i ∧ g i z=proj w := by
  classical
  have local' (w : B) : ∃ (N : Set A) (m : ℕ) (U : Set (RealChartSpace m)) (g : RealChartSpace m → Z),
      IsOpen N ∧ w.val ∈ N ∧ IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧ m+k*k≤finrank ℝ A ∧
      ∀ x ∈ N, x ∈ B → proj x ∈ g '' U := by
    obtain ⟨hw,hk,hs⟩ := hB w.val w.property
    let T := F w.val
    let V := O ∩ {x | (rankQBlockA T (F x)).IsInvertible}
    let f := fun x => rankQSchur T (F x)
    have ho : IsOpen V := ((rankQBlockA_contDiff T).comp_contDiffOn hF).continuousOn.isOpen_inter_preimage
      hO ContinuousLinearMap.isOpen_setOfPred_isInvertible
    have hwV : w.val ∈ V := by
      refine ⟨hw,?_⟩
      change (rankQBlockA T (F w.val)).IsInvertible
      rw [show rankQBlockA T (F w.val)=ContinuousLinearMap.id ℝ T.range from rankQBlockA_self T]
      exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
    have hf : ContDiffOn ℝ ∞ f V := fun x hx =>
      ((rankQSchur_contDiffAt T (F x) hx.2).comp x (hF.contDiffAt (hO.mem_nhds hx.1))).contDiffWithinAt
    have hschur : HasFDerivAt (rankQSchur T) (rankQNormalBlock T) (F w.val) :=
      rankQSchur_hasFDerivAt_self T
    have hFd : HasFDerivAt F (fderiv ℝ F w.val) w.val :=
      ((hF.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt f ((rankQNormalBlock T).comp (fderiv ℝ F w.val)) w.val :=
      HasFDerivAt.comp (g := rankQSchur T) (f := F) w.val hschur hFd
    have hsur : Function.Surjective (fderiv ℝ f w.val) := by
      rw [show fderiv ℝ f w.val=(rankQNormalBlock T).comp (fderiv ℝ F w.val) from hd.fderiv]
      exact (rankQNormalBlock_surjective T).comp hs
    have hd' : finrank ℝ (fderiv ℝ f w.val).range=k*k := by
      rw [LinearMap.range_eq_top.mpr hsur,finrank_top,square_rank_normal_dimension T hsize,hk]
    obtain ⟨N,m,U,g,hN,hwn,hNV,hU,hg,hm,hc,hgO⟩ := exists_actual_rank_zero_chart
      V ho f hf w.val hwV (rankQSchur_self T)
    refine ⟨N,m,U,proj ∘ g,hN,hwn,hU,hp.comp hg (fun y hy => (hgO (mem_image_of_mem _ hy)).1),?_,?_⟩
    · rw [← hd',hm]
    · intro x hx hxb
      have hzero := schur_zero_of_same_kernel_finrank T (F x) (hNV hx).2 ((hB x hxb).2.1.trans hk.symm)
      obtain ⟨z,hz,he⟩ := hc ⟨hx,hzero⟩
      exact ⟨z,hz,congrArg proj he⟩
  choose N m U g hN hn hU hg hm hc using local'
  obtain ⟨I,hI,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable N hN
  refine ⟨I,hI.to_subtype,fun i => m i.val,fun i => U i.val,fun i => g i.val,
    fun i => ⟨hU i.val,hg i.val,hm i.val⟩,?_⟩
  intro w hw
  have hmem : w ∈ ⋃ i ∈ I,N i := by rw [hunion]; exact mem_iUnion.mpr ⟨⟨w,hw⟩,hn ⟨w,hw⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
  obtain ⟨hi',hwi⟩ := mem_iUnion.mp hi
  obtain ⟨z,hz,he⟩ := hc i w hwi hw
  exact ⟨⟨i,hi'⟩,z,hz,he⟩

end Rank

section Evaluations

universe a k z x

variable {A : Type a} {K : Type k} {Z : Type z} {X : Type x}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (M : A → MaterialCubicOperator Z X) (O : Set A) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O)

private def dualCoords : StrongDual ℝ X ≃L[ℝ] CubicKernelCoordinates (Module.Dual ℝ X) :=
  (LinearMap.toContinuousLinearMap.symm.trans (cubicKernelCoordinatesEquiv (Module.Dual ℝ X))).toContinuousLinearEquiv

def sameMarkEvaluation (m : MaterialCubicOperator Z X) (u : X) : Z →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ X) :=
  (dualCoords (X := X)).toContinuousLinearMap.comp (m.flip u)

theorem sameMarkEvaluation_surjective (m : MaterialCubicOperator Z X) (u : X)
    (h : Function.Surjective ((materialCubicHeld m).subtype.flip u)) : Function.Surjective (sameMarkEvaluation m u) := by
  intro y
  obtain ⟨q,hq⟩ := h ((cubicKernelCoordinatesEquiv (Module.Dual ℝ X)).symm y)
  obtain ⟨z,hz⟩ := materialCubicRow_surjective m q
  refine ⟨z,?_⟩
  apply (cubicKernelCoordinatesEquiv (Module.Dual ℝ X)).symm.injective
  change (cubicKernelCoordinatesEquiv _).symm (cubicKernelCoordinatesEquiv _ ((materialCubicHeld m).subtype.flip u (materialCubicRow m z)))=_
  rw [LinearEquiv.symm_apply_apply,hz,hq]

private abbrev EFrame (K Z : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] := K →L[ℝ] Z

def sameMarkRestrictedEvaluation (w : (A × EFrame K Z) × X) :=
  (sameMarkEvaluation (M w.1.1) w.2).comp w.1.2

include hM in
private theorem restrictedEvaluation_smooth :
    ContDiffOn ℝ ∞ (sameMarkRestrictedEvaluation (K := K) M) {w | w.1.1 ∈ O} := by
  letI : NormedAddCommGroup (StrongDual ℝ X) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (StrongDual ℝ X) := inferInstance
  letI : NormedAddCommGroup (Z →L[ℝ] StrongDual ℝ X) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Z →L[ℝ] StrongDual ℝ X) := inferInstance
  letI : NormedAddCommGroup (X →L[ℝ] (Z →L[ℝ] StrongDual ℝ X)) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (X →L[ℝ] (Z →L[ℝ] StrongDual ℝ X)) := inferInstance
  let f : MaterialCubicOperator Z X →L[ℝ] (X →L[ℝ] (Z →L[ℝ] StrongDual ℝ X)) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ Z X (StrongDual ℝ X)).toLinearMap :
      MaterialCubicOperator Z X →ₗ[ℝ] (X →L[ℝ] (Z →L[ℝ] StrongDual ℝ X))).toContinuousLinearMap
  have h := hM.comp (contDiff_fst.comp contDiff_fst).contDiffOn
    (show MapsTo (fun w : (A × EFrame K Z) × X => w.1.1) {w | w.1.1∈O} O from fun _ h => h)
  have hf := (f.contDiff.comp_contDiffOn h).clm_apply contDiff_snd.contDiffOn
  exact (contDiffOn_const.clm_comp hf).clm_comp (contDiff_snd.comp contDiff_fst).contDiffOn

def highEvaluationTuple (k : ℕ) (s : A) (F : K →ₗ[ℝ] Z) : Prop :=
  s ∈ O ∧ ∃ u : X, Function.Surjective (sameMarkEvaluation (M s) u) ∧
    finrank ℝ ((sameMarkEvaluation (M s) u).comp F.toContinuousLinearMap).ker=k

private theorem restrictedEvaluation_fderiv_onto (w : (A × EFrame K Z) × X)
    (ht : DifferentiableAt ℝ (sameMarkRestrictedEvaluation (K := K) M) w)
    (hs : Function.Surjective (sameMarkEvaluation (M w.1.1) w.2)) :
    Function.Surjective (fderiv ℝ (sameMarkRestrictedEvaluation (K := K) M) w) := by
  let E := EFrame K Z
  let Y := CubicKernelCoordinates (Module.Dual ℝ X)
  let R := sameMarkEvaluation (M w.1.1) w.2
  let L := ContinuousLinearMap.compL ℝ K Z Y R
  let ins := (ContinuousLinearMap.inl ℝ (A × E) X).comp (ContinuousLinearMap.inr ℝ A E)
  have hins : ((0 : E →L[ℝ] A).prod (ContinuousLinearMap.id ℝ E)).prod (0 : E →L[ℝ] X) = ins :=
    ContinuousLinearMap.ext fun _ => rfl
  have hi : HasFDerivAt (fun f : E => ((w.1.1,f),w.2)) ins w.1.2 :=
    hins ▸ (((hasFDerivAt_const w.1.1 w.1.2).prodMk (hasFDerivAt_id w.1.2)).prodMk (hasFDerivAt_const w.2 w.1.2))
  have h : (fderiv ℝ (sameMarkRestrictedEvaluation (K := K) M) w).comp ins=L :=
    (ht.hasFDerivAt.comp w.1.2 hi).unique (show HasFDerivAt ((sameMarkRestrictedEvaluation (K := K) M) ∘ fun f : E => ((w.1.1, f), w.2)) L w.1.2 from L.hasFDerivAt)
  obtain ⟨T,hT⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  intro F
  refine ⟨ins (T.comp F),(DFunLike.congr_fun h _).trans ?_⟩
  ext1 k
  exact DFunLike.congr_fun hT (F k)

include hO hM in
theorem highEvaluation_frame_charts (k : ℕ) (hK : finrank ℝ K=finrank ℝ X) :
    ∃ (I : Type (max a k z x)) (_ : Countable I) (m : I → ℕ) (U : ∀ i, Set (RealChartSpace (m i)))
      (g : ∀ i, RealChartSpace (m i) → A × CubicKernelCoordinates (K →ₗ[ℝ] Z)),
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (g i) (U i) ∧
        m i+k*k≤finrank ℝ A+finrank ℝ (K →ₗ[ℝ] Z)+finrank ℝ X) ∧
      ∀ s F, highEvaluationTuple M O k s F → ∃ i y, y ∈ U i ∧ g i y=(s,cubicKernelCoordinatesEquiv _ F) := by
  classical
  let S := (A × EFrame K Z) × X
  let Ω : Set S := {w | w.1.1∈O}
  let R := sameMarkRestrictedEvaluation (K := K) M
  let B : Set S := {w | w∈Ω ∧ finrank ℝ (R w).ker=k ∧ Function.Surjective (sameMarkEvaluation (M w.1.1) w.2)}
  let e := (LinearMap.toContinuousLinearMap.symm.trans (cubicKernelCoordinatesEquiv (K →ₗ[ℝ] Z))).toContinuousLinearEquiv
  let g := fun w : S => (w.1.1,e w.1.2)
  have hopen : IsOpen Ω := hO.preimage (continuous_fst.comp continuous_fst)
  have hT := restrictedEvaluation_smooth (K := K) M O hM
  have hr (w : S) (hw : w ∈ B) : w ∈ Ω ∧ finrank ℝ (R w).ker=k ∧ Function.Surjective (fderiv ℝ R w) :=
    ⟨hw.1,hw.2.1,restrictedEvaluation_fderiv_onto M w
      ((hT.contDiffAt (hopen.mem_nhds hw.1)).differentiableAt (by simp)) hw.2.2⟩
  have hsize : finrank ℝ K=finrank ℝ (CubicKernelCoordinates (Module.Dual ℝ X)) := by
    rw [← (cubicKernelCoordinatesEquiv (Module.Dual ℝ X)).finrank_eq,Subspace.dual_finrank_eq,hK]
  obtain ⟨I,hI,m,U,γ,hγ,hcov⟩ := projected_exact_nullity_charts Ω hopen R hT B k hr hsize g
    ((contDiff_fst.comp contDiff_fst).prodMk (e.contDiff.comp (contDiff_snd.comp contDiff_fst))).contDiffOn
  have hf := (LinearMap.toContinuousLinearMap : (K →ₗ[ℝ] Z) ≃ₗ[ℝ] EFrame K Z).finrank_eq
  have hd : finrank ℝ S=finrank ℝ A+finrank ℝ (K →ₗ[ℝ] Z)+finrank ℝ X := by simp [S,Module.finrank_prod,← hf]
  refine ⟨I,hI,m,U,γ,fun i => ⟨(hγ i).1,(hγ i).2.1,hd ▸ (hγ i).2.2⟩,?_⟩
  rintro s F ⟨hs,u,hu,hk⟩
  exact hcov ((s,F.toContinuousLinearMap),u) ⟨hs,hk,hu⟩

end Evaluations

section Match

variable {K H Z V S X : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {p cut : ℕ} (j : (K × H) ≃L[ℝ] Z)
  (M : S × V → MaterialCubicOperator Z X) (O : Set (S × V)) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O)
  (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
  (F : RealChartSpace p × S → (K →L[ℝ] H) × V) (hF : ContDiffOn ℝ ∞ F D)
  (hr : ∀ z ∈ D, Function.Surjective (fderiv ℝ (fun q => F (q,z.2)) z.1))

private theorem highEvaluation_gauge (k : ℕ) (s : S × V) (T : K →ₗ[ℝ] Z) (e : K ≃L[ℝ] K) :
    highEvaluationTuple M O k s T → highEvaluationTuple M O k s (T.comp e.toLinearMap) := by
  rintro ⟨hs,u,hu,hk⟩
  let R := sameMarkEvaluation (M s) u
  let B := R.comp T.toContinuousLinearMap
  have hker : (B.comp e.toContinuousLinearMap).ker.map e.toLinearMap=B.ker := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hx
      refine ⟨e.symm x,?_,e.apply_symm_apply x⟩
      change B (e (e.symm x))=0
      rwa [e.apply_symm_apply]
  refine ⟨hs,u,hu,?_⟩
  exact (e.toLinearEquiv.ofSubmodules _ _ hker).finrank_eq.trans hk

include hO hM hD hF hr in
theorem ae_moving_second_evaluation_nullity (hK : finrank ℝ K=finrank ℝ X)
    (hcost : finrank ℝ S+finrank ℝ X < cut*cut) :
    ∀ᵐ q : RealChartSpace p, ∀ a, (q,a) ∈ D → (a,(F (q,a)).2) ∈ O →
      ∀ u : X, Function.Surjective (sameMarkEvaluation (M (a,(F (q,a)).2)) u) →
        finrank ℝ ((sameMarkEvaluation (M (a,(F (q,a)).2)) u).comp
          (originalGraphFrame j (F (q,a)).1).toContinuousLinearMap).ker<cut := by
  classical
  let Bad := fun (k : ℕ) (s : S × V) (T : K →ₗ[ℝ] Z) (_ : Fin 0 → ℝ) => highEvaluationTuple M O k s T
  have heach (k : {l : ℕ // cut≤l}) :
      ∀ᵐ q : RealChartSpace p, ∀ a, (q,a) ∈ D → ¬ highEvaluationTuple M O k.val
        (a,(F (q,a)).2) (originalGraphFrame j (F (q,a)).1) := by
    obtain ⟨I,hI,m,U,g,hg,hcov⟩ := highEvaluation_frame_charts (K := K) M O hO hM k.val hK
    letI : Countable I := hI
    let mark := fun i y => (g i y).1.1
    let read := fun i y => ((g i y).2,(g i y).1.2)
    let dir := fun (i : I) (_ : RealChartSpace (m i)) => (0 : Fin 0 → ℝ)
    have hc (i : I) : m i<finrank ℝ (K →ₗ[ℝ] Z)+finrank ℝ V+0*0 := by
      have hh := (hg i).2.2
      rw [Module.finrank_prod] at hh
      have hk := Nat.mul_le_mul k.property k.property
      omega
    have hcov' (s) (T) (u) (h : Bad k.val s T u) :
        ∃ i y, y ∈ U i ∧ mark i y=s.1 ∧ read i y=(cubicKernelCoordinatesEquiv _ T,s.2) ∧ dir i y=u := by
      obtain ⟨i,y,hy,he⟩ := hcov s T h
      exact ⟨i,y,hy,congrArg (fun w => w.1.1) he,congrArg (fun w => (w.2,w.1.2)) he,Subsingleton.elim _ _⟩
    have hall := ae_graph_frame_second_matching (G := 0) (d := 0) j D hD F hF hr (Bad k.val)
      (fun s T _ e => highEvaluation_gauge M O _ s T e) m U mark read dir hc
      (fun i => (hg i).1) (fun i => (hg i).2.1.fst.fst) (fun i => (hg i).2.1.snd.prodMk (hg i).2.1.fst.snd)
      (fun _ => contDiffOn_const) hcov'
    filter_upwards [hall] with q hq
    let φ := fun _ : Fin 0 → RealChartSpace 0 => (0 : Fin 0 → ℝ)
    obtain ⟨_,_,hmiss⟩ := hq univ φ 0 isOpen_univ (mem_univ _) contDiffAt_const (Function.injective_of_subsingleton _)
    exact hmiss
  filter_upwards [ae_all_iff.mpr heach] with q hq
  intro a ha hs u hu
  by_contra! hn
  exact hq ⟨_,hn⟩ a ha ⟨hs,u,hu,rfl⟩

end Match

section Physical

variable {Z N V S X : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {p n cut : ℕ} (B : Z →L[ℝ] N) (hB : Function.Surjective B)
  (M : S × V → MaterialCubicOperator Z X) (O : Set (S × V)) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O)
  (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
  (C : RealChartSpace p × S → Z →L[ℝ] N) (sec : RealChartSpace p × S → V)
  (hpiv : ∀ z ∈ D, (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C z))).IsInvertible)
  (hF : ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph B hB (C z),sec z)) D)
  (hr : ∀ z ∈ D, Function.Surjective (fderiv ℝ (fun q => (supportedRankKernelGraph B hB (C (q,z.2)),sec (q,z.2))) z.1))

private local instance mshcSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

private theorem restrictedEvaluation_nullity {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] (m : MaterialCubicOperator Z X) (D₀ : materialCubicHeld m →ₗ[ℝ] N)
    (T : K →ₗ[ℝ] Z) (e : K ≃ₗ[ℝ] D₀.ker) (he : ∀ k, materialCubicRow m (T k)=(e k : materialCubicHeld m)) (u : X) :
    finrank ℝ ((sameMarkEvaluation m u).comp T.toContinuousLinearMap).ker =
      finrank ℝ (leftAt (materialCubicHeld m) D₀ u) := by
  let A := (sameMarkEvaluation m u).comp T.toContinuousLinearMap
  let W := materialCubicHeld m
  let L := leftAt W D₀ u
  let f := cubicKernelCoordinatesEquiv (Module.Dual ℝ X)
  have hc (k : K) : A k=f (kernelForm W D₀ (e k) u) := by
    change f (W.subtype.flip u (materialCubicRow m (T k))) = _
    rw [he]; rfl
  have hker : A.ker.map e.toLinearMap=L := by
    ext x
    constructor
    · rintro ⟨k,hk,rfl⟩
      change kernelForm W D₀ (e k) u = 0
      apply f.injective
      rw [← hc,map_zero]
      exact hk
    · intro hx
      refine ⟨e.symm x,?_,e.apply_symm_apply x⟩
      change A (e.symm x)=0
      rw [hc,e.apply_symm_apply,show kernelForm W D₀ x u=0 from hx,map_zero]
  exact (e.ofSubmodules _ _ hker).finrank_eq

include hO hM hD hpiv hF hr in
/-- The full held evaluation is only tested at the original direction u.
Its onto locus has right nullity below the cutoff for the very same
residual as the full and terminal angular exclusions. -/
theorem ae_supported_high_corank_bound
    (hX : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hN : finrank ℝ N=n-1)
    (hn : 1≤n) (hmarks : finrank ℝ S≤n+1+n/20) :
    ∀ᵐ q : RealChartSpace p, ∀ a, (q,a) ∈ D →
      let s := (a,sec (q,a))
      s ∈ O → ∀ hi : Function.Injective (materialCubicForm (M s)),
      let W := materialCubicHeld (M s)
      let D₀ := supportedMaterialResidual (M s) hi (C (q,a))
      ∀ u : X, u≠0 → Function.Surjective (W.subtype.flip u) →
        finrank ℝ (rightAt W D₀ u)<2*⌈Real.sqrt (n : ℝ)⌉₊ := by
  let j := supportedRankKernelCoordinates B
  let F := fun z => (supportedRankKernelGraph B hB (C z),sec z)
  let L := ⌈Real.sqrt (n : ℝ)⌉₊
  have hnull := B.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hB,finrank_top,hZ,hN] at hnull
  have hk : finrank ℝ B.ker = finrank ℝ X := by rw [hX]; omega
  have hceil : Real.sqrt (n : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hsize : n ≤ L*L := by
    have h₁ : (n : ℝ) ≤ (L : ℝ)*(L : ℝ) := calc
      (n : ℝ) = Real.sqrt (n : ℝ)*Real.sqrt (n : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
      _ ≤ (L : ℝ)*(L : ℝ) := mul_self_le_mul_self (Real.sqrt_nonneg _) hceil
    exact_mod_cast h₁
  have hc : finrank ℝ S+finrank ℝ X < (2*L)*(2*L) := by
    apply highCorank_mark_budget hn hsize
    rw [hX]; omega
  filter_upwards [ae_moving_second_evaluation_nullity j M O hO hM D hD F hF hr hk hc] with q hq
  dsimp only
  intro a ha hs hi u _ honto
  let s := (a,sec (q,a))
  let W := materialCubicHeld (M s)
  let D₀ := supportedMaterialResidual (M s) hi (C (q,a))
  let T := originalGraphFrame j (F (q,a)).1
  obtain ⟨e,he⟩ := supportedAngularKernelEquiv B hB (M s) hi (C (q,a)) (hpiv _ ha)
  have hsq : finrank ℝ D₀.ker=finrank ℝ X := e.finrank_eq.symm.trans hk
  have h := hq a ha hs u (sameMarkEvaluation_surjective _ u honto)
  change finrank ℝ ((sameMarkEvaluation (M s) u).comp T.toContinuousLinearMap).ker < 2*L at h
  rw [restrictedEvaluation_nullity (M s) D₀ T e he u,leftAt_finrank_eq_rightAt_of_square W D₀ hsq] at h
  exact h

end Physical

end CriticalEmbedding.SignedPencils.P03
