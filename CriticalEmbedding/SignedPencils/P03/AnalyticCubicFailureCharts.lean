import CriticalEmbedding.SignedPencils.P03.AllMaterialCubicPatches
import CriticalEmbedding.SignedPencils.P03.AnalyticSingularCharts
import CriticalEmbedding.SignedPencils.P03.CubicBadSheetElection
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# A real analytic minor on each material cubic failure patch

At a given center continue bases of both actual kernels. A sufficiently
small ball stays inside both Schur pivots. A cubic-good point in that
same ball supplies two fixed lists of right coefficients and one fixed
list of labels. Their determinant is analytic on the whole ball,
vanishes on every all-pairs failure there and is nonzero at the
chosen point.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Module Submodule Topology SignedPencilScratch GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped ContDiff MeasureTheory

section Frames

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]

/-- Both analyticity and the exact kernel-frame property hold throughout
one ambient neighborhood of the center, at every equal-rank point. -/
theorem analytic_cubic_kernel_frame {ι : Type*} [Fintype ι]
    (M : X →ₗ[ℝ] Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (u : X) (b : Basis ι ℝ (M u).ker) :
    ∃ q : X → ι → CubicKernelCoordinates Y,
      ∀ᶠ x in 𝓝 u, (∀ i, AnalyticAt ℝ (fun y => q y i) x) ∧
        (finrank ℝ (M x).ker=finrank ℝ (M u).ker →
          ∃ d : Basis ι ℝ (M x).ker, ∀ i, (d i : Y)=(cubicKernelCoordinatesEquiv Y).symm (q x i)) := by
  classical
  let A := coordinateKernelPencil M
  let B := A u
  let k := fun i => (coordinateKernelEquiv M u).symm (b i)
  let q := fun (x : X) i => rankQKernelGraph B (A x) (k i)
  let e := cubicKernelCoordinatesEquiv Y
  have hA : ContDiff ℝ ω (rankQBlockA B) :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hN : ContDiff ℝ ω (rankQBlockN B) :=
    contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hpiv : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hp : ∀ᶠ x in 𝓝 u, (rankQBlockA B (A x)).IsInvertible :=
    ((hA.continuous.comp A.continuous).continuousAt (x := u)).eventually hpiv.eventually_nhds
  have ha (x) (hx : (rankQBlockA B (A x)).IsInvertible) (i) : AnalyticAt ℝ (fun y => q y i) x := by
    have hinv := hx.contDiffAt_map_inverse.comp (A x) hA.contDiffAt
    have hg : ContDiffAt ℝ ω (rankQKernelGraph B) (A x) :=
      contDiffAt_const.sub (contDiffAt_const.clm_comp (hinv.clm_comp hN.contDiffAt))
    exact ((hg.comp x A.contDiff.contDiffAt).clm_apply contDiffAt_const).analyticAt
  have hcenter (i) : q u i=e (b i : Y) := (kernelGraph_continues_on_equal_rank B (k i)).1
  have hi₀ : LinearIndependent ℝ (q u) := by
    rw [funext hcenter]
    exact (b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (M u).ker.subtype_injective)).map'
      e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hcont : ContinuousAt q u := continuousAt_pi.mpr (fun i => (ha u hpiv i).continuousAt)
  have hi := hcont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hi₀)
  refine ⟨q,?_⟩
  filter_upwards [hp,hi] with x hx hli
  refine ⟨ha x hx,?_⟩
  intro he
  have hnull : finrank ℝ (A x).ker=finrank ℝ B.ker :=
    (coordinateKernelEquiv M x).finrank_eq.trans (he.trans (coordinateKernelEquiv M u).finrank_eq.symm)
  have hk (i) : e.symm (q x i) ∈ (M x).ker := by
    apply (coordinateKernel_mem M x _).mp
    apply (rankQKernelGraph_mem_ker_iff B (A x) hx (k i)).mpr
    rw [schur_zero_of_same_kernel_finrank B (A x) hx hnull]
    simp
  let v : ι → (M x).ker := fun i => ⟨e.symm (q x i),hk i⟩
  have hvi : LinearIndependent ℝ v := LinearIndependent.of_comp (e.toLinearMap.comp (M x).ker.subtype)
    (by simpa only [Function.comp_def,v,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      Submodule.subtype_apply,e.apply_symm_apply] using hli)
  have hcard := (Module.finrank_eq_card_basis b).symm.trans he.symm
  let b' := Basis.mk hvi (hvi.span_eq_top_of_card_eq_finrank' hcard).ge
  exact ⟨b',fun i => by simp [b',v,e]⟩

end Frames

section Minor

variable {X E J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (β : J → X) (mask : J → ℝ)

local instance : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ

/-- The finite determinant is analytic in both lists of ambient
coordinate sections. Each column uses the given material label. -/
theorem analyticAt_continuedCubicMinor {κ S : Type*} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup S] [NormedSpace ℝ S] (x : S) (σ : CubicRow κ → J)
    (q : S → κ → CubicKernelCoordinates C.ker) (v : S → Fin 2 → CubicKernelCoordinates X)
    (hq : ∀ i, AnalyticAt ℝ (fun y => q y i) x) (hv : ∀ j, AnalyticAt ℝ (fun y => v y j) x) :
    AnalyticAt ℝ (fun y => (continuedCubicMatrix W C β mask σ (q y) (v y)).det) x := by
  classical
  have hentry (i k : CubicRow κ) : AnalyticAt ℝ (fun y => continuedCubicMatrix W C β mask σ (q y) (v y) i k) x := by
    let F := fixedLabelReading W C (β (σ k))
    have h₁ : ContDiffAt ℝ ω (fun y => F (q y i.2.1) (v y i.1)) x :=
      (F.contDiff.contDiffAt.comp x (hq i.2.1).contDiffAt).clm_apply (hv i.1).contDiffAt
    have h₂ : ContDiffAt ℝ ω (fun y => F (q y i.2.2) (cubicKernelCoordinatesEquiv X (β (σ k)))) x :=
      (F.contDiff.contDiffAt.comp x (hq i.2.2).contDiffAt).clm_apply contDiffAt_const
    exact (contDiffAt_const.mul (h₁.mul h₂)).analyticAt
  simp only [Matrix.det_apply']
  apply Finset.univ.analyticAt_fun_sum
  intro τ _
  exact analyticAt_const.mul (Finset.univ.analyticAt_fun_prod (fun i _ => hentry (τ i) i))

private theorem real_cubic_witness_in_basis {κ : Type*} [Fintype κ] [DecidableEq κ] (u : X)
    (b : Basis κ ℝ (leftAt W C u)) (hgood : ¬ allPairsCubicFailure W C u β mask) :
    ∃ (σ : CubicRow κ → J) (v : Fin 2 → rightAt W C u),
      MvPolynomial.eval (coordinatesOfRightPair v) (maskedCubicMinor (rightAt W C u)
        (fun i => kernelForm W C (b i : C.ker)) β mask σ) ≠ 0 := by
  classical
  let R := rightAt W C u
  let Q := fun i => kernelForm W C (b i : C.ker)
  obtain ⟨z,hz⟩ := (not_allPairsCubicFailure_iff_in_left_basis W C u β mask b).mp hgood
  obtain ⟨σ,hminor⟩ := exists_nonzero_maskedCubicMinor R Q β mask z hz
  obtain ⟨y,_,hy⟩ := dense_iff_inter_open.mp (realPolynomial_nonzero_dense _ hminor)
    univ isOpen_univ ⟨0,mem_univ _⟩
  let v : Fin 2 → R := rightPairOfCoordinates y
  refine ⟨σ,v,?_⟩
  change MvPolynomial.eval y (maskedCubicMinor R Q β mask σ) ≠ 0 at hy
  simpa only [maskedCubicMinor_eval_real,rightPairOfCoordinates_repr,v,Q] using hy

/-- At every center there is one ball and one analytic scalar function
on it which detects all failures by vanishing and is nonzero somewhere
inside that very ball. -/
theorem exists_analytic_minor_on_cubic_ball {n : ℕ} (O : Set (RealChartSpace n)) (hO : IsOpen O)
    (φ : RealChartSpace n → X) (hφ : AnalyticOnNhd ℝ φ O)
    {l r : ℕ} (hL : ∀ z ∈ O, finrank ℝ (leftAt W C (φ z))=l)
    (hR : ∀ z ∈ O, finrank ℝ (rightAt W C (φ z))=r)
    (hdense : ∀ V : Set (RealChartSpace n), IsOpen V → V.Nonempty → V ⊆ O →
      ∃ y ∈ V, ¬ allPairsCubicFailure W C (φ y) β mask) (x : RealChartSpace n) (hx : x ∈ O) :
    ∃ (ε : ℝ) (f : RealChartSpace n → ℝ), 0<ε ∧ Metric.ball x ε ⊆ O ∧
      AnalyticOnNhd ℝ f (Metric.ball x ε) ∧ (∃ y ∈ Metric.ball x ε, f y ≠ 0) ∧
      ∀ y ∈ Metric.ball x ε, allPairsCubicFailure W C (φ y) β mask → f y=0 := by
  classical
  let L := (kernelForm W C).flip
  let R := rightKernelFamily W C
  let L₀ := finBasis ℝ (leftAt W C (φ x))
  let R₀ := finBasis ℝ (rightAt W C (φ x))
  obtain ⟨q,hq⟩ := analytic_cubic_kernel_frame L (φ x) L₀
  obtain ⟨v,hv⟩ := analytic_cubic_kernel_frame R (φ x) R₀
  have hn := (hφ x hx).continuousAt.tendsto.eventually (hq.and hv)
  have hnear : O ∩ _ ∈ 𝓝 x := inter_mem (hO.mem_nhds hx) hn
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hnear
  let U := Metric.ball x ε
  have hsub : U ⊆ O := fun y hy => (he hy).1
  obtain ⟨g,hg,hgood⟩ := hdense U Metric.isOpen_ball ⟨x,Metric.mem_ball_self hε⟩ hsub
  have hbL (y) (hy : y ∈ U) := (he hy).2.1.2 ((hL y (hsub hy)).trans (hL x hx).symm)
  have hbR (y) (hy : y ∈ U) := (he hy).2.2.2 ((hR y (hsub hy)).trans (hR x hx).symm)
  obtain ⟨bg,hbg⟩ := hbL g hg
  obtain ⟨rg,hrg⟩ := hbR g hg
  obtain ⟨σ,v₀,hnz⟩ := real_cubic_witness_in_basis W C β mask (φ g) bg hgood
  let c := fun ν => rg.repr (v₀ ν)
  let b := fun (y : RealChartSpace n) ν => ∑ j, c ν j • v (φ y) j
  let f := fun y => (continuedCubicMatrix W C β mask σ (q (φ y)) (b y)).det
  have hco (y) (hy : y ∈ U) (i) : AnalyticAt ℝ (fun z => b z i) y := by
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    have hscalar : ContDiffAt ℝ ω (fun _ : RealChartSpace n => (c i j : ℝ)) y := contDiffAt_const
    have hvector : ContDiffAt ℝ ω (fun z : RealChartSpace n => v (φ z) j) y :=
      (((he hy).2.2.1 j).comp (hφ y (hsub hy))).contDiffAt
    exact (hscalar.smul hvector).analyticAt
  have hfun : AnalyticOnNhd ℝ f U := fun y hy =>
    analyticAt_continuedCubicMinor W C β mask y σ (fun z => q (φ z)) b
      (fun i => ((he hy).2.1.1 i).comp (hφ y (hsub hy))) (hco y hy)
  have hrepresent (y) (br : Basis _ ℝ (rightAt W C (φ y)))
      (hbr : ∀ i, (br i : X)=(cubicKernelCoordinatesEquiv X).symm (v (φ y) i)) (ν) :
      ((∑ j, c ν j • br j : rightAt W C (φ y)) : X)=(cubicKernelCoordinatesEquiv X).symm (b y ν) := by
    change (rightAt W C (φ y)).subtype (∑ j, c ν j • br j)=(cubicKernelCoordinatesEquiv X).symm (∑ j, c ν j • v (φ y) j)
    simp only [map_sum,map_smul,Submodule.subtype_apply,hbr]
  refine ⟨ε,f,hε,hsub,hfun,⟨g,hg,?_⟩,?_⟩
  · have hvg (i) : (v₀ i : X)=(cubicKernelCoordinatesEquiv X).symm (b g i) := by
      have hsum : (∑ j, c i j • rg j : rightAt W C (φ g)) = v₀ i := rg.sum_repr (v₀ i)
      have hval := congrArg (Subtype.val : rightAt W C (φ g) → X) hsum
      exact hval.symm.trans (hrepresent g rg hrg i)
    rw [show f g=_ from continuedCubicMatrix_at_frames W C β mask σ (φ g) _ _ bg v₀ hbg hvg]
    exact hnz
  · intro y hy hbad
    obtain ⟨bl,hbl⟩ := hbL y hy
    obtain ⟨br,hbr⟩ := hbR y hy
    let rpair := fun i => ∑ j, c i j • br j
    have hz := (allPairsCubicFailure_iff_all_minors_zero W C (φ y) β mask bl).mp hbad σ
    rw [show f y=_ from continuedCubicMatrix_at_frames W C β mask σ (φ y) _ _ bl rpair hbl (hrepresent y br hbr),
      hz,map_zero]

end Minor

section Countable

variable {X E J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (β : J → X) (mask : J → ℝ)

/-- The actual failures on the analytic sheet are covered by countably
many analytic hypersurfaces. Empty sources are allowed. For a
zero-dimensional original sheet the index type is empty, because its
hypersurfaces would have to satisfy the same successor equation. -/
theorem analytic_cubic_failures_countable_hypersurfaces {n : ℕ}
    (O : Set (RealChartSpace n)) (hO : IsOpen O)
    (φ : RealChartSpace n → X) (hφ : AnalyticOnNhd ℝ φ O)
    {l r : ℕ} (hL : ∀ z ∈ O, finrank ℝ (leftAt W C (φ z))=l)
    (hR : ∀ z ∈ O, finrank ℝ (rightAt W C (φ z))=r)
    (hdense : ∀ V : Set (RealChartSpace n), IsOpen V → V.Nonempty → V ⊆ O →
      ∃ y ∈ V, ¬ allPairsCubicFailure W C (φ y) β mask) :
    ∃ (I : Type) (_ : Countable I) (b : I → RealAnalyticBranch n),
      (∀ i, (b i).dim+1=n ∧ (b i).image ⊆ O) ∧
      ∀ x ∈ O, allPairsCubicFailure W C (φ x) β mask → ∃ i, x ∈ (b i).image := by
  classical
  choose ε f he hsub ha hnz hzero using fun x : O =>
    exists_analytic_minor_on_cubic_ball W C β mask O hO φ hφ hL hR hdense x.val x.property
  let V := fun x : O => Metric.ball x.val (ε x)
  obtain ⟨S,hS,hu⟩ := TopologicalSpace.isOpen_iUnion_countable V (fun _ => Metric.isOpen_ball)
  letI : Countable S := hS.to_subtype
  let A := S × ℕ × ℕ
  choose I hI b hb hcov using fun i : A =>
    countable_regular_jet_branches Metric.isOpen_ball (diagonalJetReading_analytic (ha i.1.val) i.2.1 i.2.2)
  letI : ∀ i, Countable (I i) := hI
  let T := (i : A) × I i
  refine ⟨T,inferInstance,fun t => b t.1 t.2,fun t => ⟨(hb t.1 t.2).1,
    ((hb t.1 t.2).2).trans (hsub t.1.1.val)⟩,?_⟩
  intro x hx hbad
  have hxV : x ∈ ⋃ a ∈ S, V a := by
    rw [hu]
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (he ⟨x,hx⟩)⟩
  obtain ⟨a,hh⟩ := mem_iUnion.mp hxV
  obtain ⟨haS,hxa⟩ := mem_iUnion.mp hh
  have hf := hzero a x hxa hbad
  have hnon : ¬ ∀ᶠ y in 𝓝 x, f a y=0 := by
    intro hz
    obtain ⟨y,hy,hn⟩ := hnz a
    exact hn ((ha a).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball a.val (ε a)).isPreconnected hxa hz hy)
  obtain ⟨k,j,hjet,hreg⟩ := analytic_zero_has_regular_jet (ha a) hxa hf hnon
  let i : A := (⟨a,haS⟩,k,j)
  obtain ⟨t,ht⟩ := hcov i x hxa hjet hreg
  exact ⟨⟨i,t⟩,ht⟩

/-- Source hypersurfaces mapped into the physical space give the
bad-image interface used by the signed group election. -/
theorem analytic_sheet_intrinsic_bad_charts {n : ℕ} (O : Set (RealChartSpace n)) (hO : IsOpen O)
    (φ : RealChartSpace n → X) (hφ : AnalyticOnNhd ℝ φ O)
    {l r : ℕ} (hL : ∀ z ∈ O, finrank ℝ (leftAt W C (φ z))=l)
    (hR : ∀ z ∈ O, finrank ℝ (rightAt W C (φ z))=r)
    (hdense : ∀ V : Set (RealChartSpace n), IsOpen V → V.Nonempty → V ⊆ O →
      ∃ y ∈ V, ¬ allPairsCubicFailure W C (φ y) β mask) :
    ∃ (I : Type) (_ : Countable I), Nonempty (IntrinsicCubicBadCharts W C β mask φ O I) := by
  obtain ⟨I,hI,b,hd,hcov⟩ := analytic_cubic_failures_countable_hypersurfaces W C β mask O hO φ hφ hL hR hdense
  refine ⟨I,hI,⟨{
    m := fun i => (b i).dim
    Z := fun i => (b i).domain
    bad := fun i => φ ∘ (b i).map
    differentiable := fun i z hz => ((hφ _ ((hd i).2 (mem_image_of_mem _ hz))).comp
      ((b i).analytic z hz)).differentiableAt.differentiableWithinAt
    dim_lt := fun i => by have := (hd i).1; omega
    covers := ?_ }⟩⟩
  intro x hx hb
  obtain ⟨i,z,hz,he⟩ := hcov x hx hb
  exact ⟨i,z,hz,congrArg φ he⟩

end Countable

section Original

variable {M V X Z K H E J : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J] {n k p : ℕ}
    (pick : Fin 2 ↪ Fin 96)
    (split : (K × H) ≃L[ℝ] Z) (coord : (FourCompletionSlots 96 k → ℝ) ≃L[ℝ] K)
    (T : M × V → MaterialCubicOperator Z X) (β : M × V → J → X) (mask : M × V → J → ℝ)

local instance (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

include pick in
/-- For one almost-everywhere choice of the original rotation every
analytic full-dimensional projective patch of every eligible actual
material has the required strictly lower-dimensional cubic bad charts. -/
theorem ae_original_parameter_all_material_cubic_bad_charts
    (hn : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hslots : 4*96+k=n) (hlarge : 100000≤n)
    (hmark : finrank ℝ M ≤ n+1+n/20) (hgraph : finrank ℝ (K →L[ℝ] H)=n*(n-1))
    (U : Set (M × V)) (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U)
    (hβ : ∀ j, ContDiffOn ℝ ∞ (fun s => β s j) U) (hm : ∀ j, ContDiffOn ℝ ∞ (fun s => mask s j) U)
    (Ω : Set (RealChartSpace p × M)) (hΩ : IsOpen Ω)
    (G : RealChartSpace p × M → (K →L[ℝ] H) × V) (hG : ContDiffOn ℝ ∞ G Ω)
    (hraw : ∀ z ∈ Ω, Function.Surjective (fderiv ℝ (fun q => G (q,z.2)) z.1))
    (b e l : ℕ) (hl : l ≤ n/20) :
    let d := n-1-96*96
    ∀ᵐ q : RealChartSpace p, ∀ a : M, (q,a) ∈ Ω →
      let s := (a,(G (q,a)).2)
      let W := materialCubicHeld (T s)
      s ∈ U → Function.Injective (materialCubicForm (T s)) →
      ∀ (C : W →ₗ[ℝ] E), (originalGrassmannSection split coord (G (q,a)).1).range.map (materialCubicRow (T s))=C.ker →
      ∀ (P : Submodule ℝ X) (v : J → P), (∀ j, (v j : X)=β s j) → finrank ℝ P ≤ l →
      (∀ L : Finset J, L.card=b → span ℝ (v '' (L : Set J))=⊤) →
      e+b ≤ (Finset.univ.filter (fun j => mask s j ≠ 0)).card+1 →
      (∀ L : Finset J, L.card=e → (∀ j ∈ L, mask s j ≠ 0) →
        span ℝ (heldCubicSquare W P v (mask s) '' (L : Set J))=⊤) →
      finrank ℝ C.ker=finrank ℝ X →
      (∀ q' : W, ∀ x y, (q' : LinearMap.BilinForm ℝ X) x y=(q' : LinearMap.BilinForm ℝ X) y x) →
      ∀ J₀ R : ℕ, (∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J₀) →
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J₀) →
      (∀ w : C.ker, w ≠ 0 → R ≤ finrank ℝ (kernelForm W C w).range) →
      96*4+finrank ℝ X < d+R → 96*4+J₀ < d →
      ∀ (O : Set (RealChartSpace d)) (φ : RealChartSpace d → X) (ell : StrongDual ℝ X),
        IsOpen O → AnalyticOnNhd ℝ φ O →
        (∀ z ∈ O, Function.Injective (fderiv ℝ φ z)) → (∀ z ∈ O, ell (φ z)=1) →
        (∀ z ∈ O, finrank ℝ (rightAt W C (φ z))=96) →
        (∀ z ∈ O, Function.Surjective (intrinsicTerminalSchur W P C (φ z))) →
        ∃ (I : Type) (_ : Countable I), Nonempty (IntrinsicCubicBadCharts W C (β s) (mask s) φ O I) := by
  have hall := ae_original_parameter_all_material_cubic_patches (E := E) pick split coord T β mask
    hn hZ hslots hlarge hmark hgraph U hU hT hβ hm Ω hΩ G hG hraw b e l hl
  filter_upwards [hall] with q hq
  intro a hΩ'
  dsimp only
  intro hs hM C hg P v hv hp hgen hbudget herase hsquare hsym J₀ R hsingle hdouble hrank hleft hright
    O φ ell ho hφ hi hel hlevel hσ
  let s := (a,(G (q,a)).2)
  let W := materialCubicHeld (T s)
  have hL (z) (hz : z ∈ O) : finrank ℝ (leftAt W C (φ z))=96 :=
    (leftAt_finrank_eq_rightAt_of_square W C hsquare (φ z)).trans (hlevel z hz)
  apply analytic_sheet_intrinsic_bad_charts W C (β s) (mask s) O ho φ hφ hL hlevel
  intro V' hv' hne hsub
  apply hq a hΩ' hs hM C hg P v hv hp hgen hbudget herase hsquare hsym J₀ R hsingle hdouble hrank hleft hright
    V' φ ell hv' hne
  · exact fun z hz => (hφ z (hsub hz)).contDiffAt.contDiffWithinAt
  · exact fun z hz => hi z (hsub hz)
  · exact fun z hz => hel z (hsub hz)
  · exact fun z hz => hlevel z (hsub hz)
  · exact fun z hz => hσ z (hsub hz)

end Original

end CriticalEmbedding.SignedPencils.P03
