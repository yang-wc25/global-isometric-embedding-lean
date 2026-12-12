import CriticalEmbedding.Coefficients.NativeMaterialDirectionRanks
import CriticalEmbedding.SignedPencils.P03.AnalyticCubicFailureCharts
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Analytic frames of the actual direction pencil

The inverse in the continued kernel graph is taken only where its
original range block is invertible. This gives analytic, rather than
merely smooth, coordinates for both kernels on every equal-rank locus.
The same integer-label determinant can then be evaluated at all points
of that patch. -/

noncomputable section
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch Equatorial
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Kernels

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The rank-Q inverse uses the Banach inverse on precisely its open
invertibility domain. The analytic order is retained in each composition. -/
theorem original_kernel_graph_analytic (B A : V →L[ℝ] H) (piv : (rankQBlockA B A).IsInvertible)
    (v : B.ker) : AnalyticAt ℝ (fun T : V →L[ℝ] H => rankQKernelGraph B T v) A := by
  have hA : ContDiff ℝ ω (rankQBlockA B) := contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hN : ContDiff ℝ ω (rankQBlockN B) := contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  have hi : ContDiffAt ℝ ω (fun T => (rankQBlockA B T).inverse) A :=
    piv.contDiffAt_map_inverse.comp A hA.contDiffAt
  have hg : ContDiffAt ℝ ω (rankQKernelGraph B) A :=
    contDiffAt_const.sub (contDiffAt_const.clm_comp (hi.clm_comp hN.contDiffAt))
  exact (hg.clm_apply contDiffAt_const).analyticAt

end Kernels

section CoordinatePencil

variable {X Y Z κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] [Fintype κ]

/-- A single ambient domain analytically transports the chosen basis,
and its specialization remains a basis at every point of equal nullity. -/
theorem analytic_kernel_basis_chart (M : X →ₗ[ℝ] Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ)
    (u : X) (b : Basis κ ℝ (M u).ker) :
    ∃ (U : Set X) (z : X → κ → CubicKernelCoordinates Y),IsOpen U ∧ u∈U ∧
      (∀ i,z u i=cubicKernelCoordinatesEquiv Y (b i : Y)) ∧
      (∀ i,AnalyticOnNhd ℝ (fun v => z v i) U) ∧
      ∀ v∈U,finrank ℝ (M v).ker=finrank ℝ (M u).ker →
        ∃ b' : Basis κ ℝ (M v).ker,∀ i,(b' i : Y)=(cubicKernelCoordinatesEquiv Y).symm (z v i) := by
  let A := coordinateKernelPencil M
  let B := A u
  let e := cubicKernelCoordinatesEquiv Y
  let c (i : κ) := (coordinateKernelEquiv M u).symm (b i)
  let z := fun (v : X) (i : κ) => rankQKernelGraph B (A v) (c i)
  let openPivot : Set X := {v | (rankQBlockA B (A v)).IsInvertible}
  have op : IsOpen openPivot := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((rankQBlockA_contDiff B).continuous.comp A.continuous)
  have base : u∈openPivot := by
    change (rankQBlockA B B).IsInvertible
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have raw : ∀ i,AnalyticOnNhd ℝ (fun v => z v i) openPivot :=
    fun i v hv => (original_kernel_graph_analytic B (A v) hv (c i)).comp (A.analyticAt v)
  have recover (i) : z u i=e (b i : Y) := (kernelGraph_continues_on_equal_rank B (c i)).1
  have li : LinearIndependent ℝ (z u) := by
    rw [show z u=(fun i => e (b i : Y)) from funext recover]
    exact (b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (M u).ker.subtype_injective)).map'
      e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have cont : ContinuousAt z u := continuousAt_pi.mpr fun i => (raw i u base).continuousAt
  have live : ∀ᶠ v in 𝓝 u,v∈openPivot ∧ LinearIndependent ℝ (z v) :=
    (op.mem_nhds base).and (cont.eventually ((isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := CubicKernelCoordinates Y)
      (ι := κ)).mem_nhds li))
  obtain ⟨U,sub,hU,hu⟩ := mem_nhds_iff.mp live
  refine ⟨U,z,hU,hu,recover,fun i v hv => raw i v (sub hv).1,?_⟩
  intro v hv hdim
  have eq : finrank ℝ (A v).ker=finrank ℝ B.ker := (coordinateKernelEquiv M v).finrank_eq.trans
    (hdim.trans (coordinateKernelEquiv M u).finrank_eq.symm)
  have piv : (rankQBlockA B (A v)).IsInvertible := (sub hv).1
  have zero := schur_zero_of_same_kernel_finrank B (A v) piv eq
  have mem (i) : e.symm (z v i)∈(M v).ker := by
    apply (coordinateKernel_mem M v _).mp
    apply (rankQKernelGraph_mem_ker_iff B (A v) piv (c i)).mpr
    simp only [zero,ContinuousLinearMap.zero_apply]
  let b' (i : κ) : (M v).ker := ⟨e.symm (z v i),mem i⟩
  have indep : LinearIndependent ℝ b' := LinearIndependent.of_comp (e.toLinearMap.comp (M v).ker.subtype)
    (by simpa only [Function.comp_def,b',LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      Submodule.subtype_apply,e.apply_symm_apply] using (sub hv).2)
  have card : Fintype.card κ=finrank ℝ (M v).ker := (Module.finrank_eq_card_basis b).symm.trans hdim.symm
  let frame := Basis.mk indep (indep.span_eq_top_of_card_eq_finrank' card).ge
  exact ⟨frame,fun i => by simp [frame,b']⟩

end CoordinatePencil

section Determinant

variable {X E J κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [Fintype κ] [DecidableEq κ]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

private local instance minorFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
private local instance minorKernelGroup : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ

/-- The ordered determinant is analytic at the same point as both real
frame readings. Its entries contain precisely the fixed physical mask and
mixed and diagonal evaluations on the chosen original labels. -/
theorem original_masked_minor_analytic (β : J → X) (mask : J → ℝ) (σ : CubicRow κ → J)
    (q : T → κ → CubicKernelCoordinates C.ker) (v : T → Fin 2 → CubicKernelCoordinates X)
    (p : T) (hq : ∀ i,AnalyticAt ℝ (fun t => q t i) p) (hv : ∀ i,AnalyticAt ℝ (fun t => v t i) p) :
    AnalyticAt ℝ (fun y => (continuedCubicMatrix W C β mask σ (q y) (v y)).det) p := by
  exact analyticAt_continuedCubicMinor W C β mask p σ q v hq hv

end Determinant

section PhysicalEntries

variable {X E J κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J] [Fintype κ] [DecidableEq κ]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
private local instance formGroup {T : Type*} [AddCommGroup T] [Module ℝ T]
    (S : Submodule ℝ (LinearMap.BilinForm ℝ T)) : AddCommGroup S := Module.addCommMonoidToAddCommGroup ℝ

private local instance frameKernelGroup : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ

/-- Coefficients of the two selected right vectors can remain fixed as
both right and left bases are moved within their own kernel charts. -/
def rightFrameCombination {κ V : Type*} [Fintype κ] [AddCommGroup V] [Module ℝ V]
    (r : κ → V) (a : Fin 2 → κ → ℝ) (ν : Fin 2) : V := ∑ i,a ν i • r i

theorem decode_rightFrameCombination (u : X) (R : Basis κ ℝ (rightAt W C u))
    (r : κ → CubicKernelCoordinates X) (realize : ∀ i,(R i : X)=(cubicKernelCoordinatesEquiv X).symm (r i))
    (a : Fin 2 → κ → ℝ) (ν : Fin 2) :
    ((rightFrameCombination R a ν : rightAt W C u) : X)=
      (cubicKernelCoordinatesEquiv X).symm (rightFrameCombination r a ν) := by
  change (rightAt W C u).subtype (∑ i,a ν i • R i)=
    (cubicKernelCoordinatesEquiv X).symm (∑ i,a ν i • r i)
  simp only [map_sum,map_smul,Submodule.subtype_apply,realize]

/-- Vanishing of all continued determinants is exactly the original
all-pairs failure at an equal-rank point. In particular one nonzero
determinant at any nearby good point belongs to the same chart family. -/
theorem actual_failure_iff_continued_minors (β : J → X) (mask : J → ℝ) (u : X)
    (q : κ → CubicKernelCoordinates C.ker) (r : κ → CubicKernelCoordinates X)
    (L : Basis κ ℝ (leftAt W C u)) (R : Basis κ ℝ (rightAt W C u))
    (hL : ∀ i,(L i : C.ker)=(cubicKernelCoordinatesEquiv C.ker).symm (q i))
    (hR : ∀ i,(R i : X)=(cubicKernelCoordinatesEquiv X).symm (r i)) :
    allPairsCubicFailure W C u β mask ↔ ∀ (σ : CubicRow κ → J) (a : Fin 2 → κ → ℝ),
      (continuedCubicMatrix W C β mask σ q (rightFrameCombination r a)).det=0 := by
  constructor
  · intro h σ a
    have vanish := (allPairsCubicFailure_iff_all_minors_zero W C u β mask L).mp h σ
    rw [continuedCubicMatrix_at_frames W C β mask σ u q (rightFrameCombination r a) L
      (rightFrameCombination R a) hL (decode_rightFrameCombination W C u R r hR a),vanish]
    simp
  · intro vanish
    apply (allPairsCubicFailure_iff_all_minors_zero W C u β mask L).mpr
    intro σ
    by_contra nonzero
    let p := maskedCubicMinor (rightAt W C u) (fun i => kernelForm W C (L i : C.ker)) β mask σ
    obtain ⟨t,_,ht⟩ := dense_iff_inter_open.mp (realPolynomial_nonzero_dense p nonzero)
      univ isOpen_univ ⟨0,mem_univ _⟩
    let pair := rightPairOfCoordinates (R := rightAt W C u) t
    let a : Fin 2 → κ → ℝ := fun ν i => R.repr (pair ν) i
    have en (ν) : rightFrameCombination R a ν=pair ν := R.sum_repr (pair ν)
    have eq := continuedCubicMatrix_at_frames W C β mask σ u q (rightFrameCombination r a)
      L (rightFrameCombination R a) hL (decode_rightFrameCombination W C u R r hR a)
    have ev : MvPolynomial.eval (coordinatesOfRightPair (rightFrameCombination R a)) p=0 := eq.symm.trans (vanish σ a)
    have right (ν) : rightPairOfCoordinates (coordinatesOfRightPair (rightFrameCombination R a)) ν=
        rightPairOfCoordinates t ν := (rightPairOfCoordinates_repr _ ν).trans (en ν)
    apply ht
    simpa only [p,maskedCubicMinor_eval_real,right] using ev

/-- The analytic domain, the left and right frames, and every labelled
minor belong to one physical pencil. The returned tests remain valid
at all equal-corank points in this neighborhood. -/
theorem analytic_original_minor_chart (β : J → X) (mask : J → ℝ) (u : X)
    (L : Basis κ ℝ (leftAt W C u)) (R : Basis κ ℝ (rightAt W C u)) :
    ∃ (N : Set X) (q : X → κ → CubicKernelCoordinates C.ker) (r : X → κ → CubicKernelCoordinates X),
      IsOpen N ∧ u∈N ∧
      (∀ (σ : CubicRow κ → J) (a : Fin 2 → κ → ℝ),AnalyticOnNhd ℝ
        (fun y => (continuedCubicMatrix W C β mask σ (q y) (rightFrameCombination (r y) a)).det) N) ∧
      ∀ y∈N,finrank ℝ (leftAt W C y)=finrank ℝ (leftAt W C u) →
        finrank ℝ (rightAt W C y)=finrank ℝ (rightAt W C u) →
        (allPairsCubicFailure W C y β mask ↔ ∀ (σ : CubicRow κ → J) (a : Fin 2 → κ → ℝ),
          (continuedCubicMatrix W C β mask σ (q y) (rightFrameCombination (r y) a)).det=0) := by
  obtain ⟨N,q,hn,hu,_,hq,left⟩ := analytic_kernel_basis_chart (kernelForm W C).flip u L
  obtain ⟨V,r,hv,hp,_,hr,right⟩ := analytic_kernel_basis_chart (rightKernelFamily W C) u R
  refine ⟨N∩V,q,r,hn.inter hv,⟨hu,hp⟩,?_,?_⟩
  · intro σ a y hy
    apply original_masked_minor_analytic W C β mask σ q (fun y ν => rightFrameCombination (r y) a ν) y
      (fun i => hq i y hy.1)
    intro ν
    exact Finset.univ.analyticAt_fun_sum (fun i _ => (hr i y hy.2).const_smul (c := a ν i))
  · intro y hy eqL eqR
    obtain ⟨b,hb⟩ := left y hy.1 eqL
    obtain ⟨d,hd⟩ := right y hy.2 eqR
    exact actual_failure_iff_continued_minors W C β mask y (q y) (r y) b d hb hd

end PhysicalEntries


section BadLocus

universe u

variable {X : Type u} {E J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) {d r : ℕ}

private theorem proper_minor_images (V : Set (RealChartSpace d)) (hV : IsOpen V) (conn : IsPreconnected V)
    (f : RealChartSpace d → ℝ) (hf : AnalyticOnNhd ℝ f V) (z : RealChartSpace d) (hz : z∈V) (nonzero : f z≠0)
    (φ : RealChartSpace d → X) (hφ : AnalyticOnNhd ℝ φ V) :
    smoothImagesIn (φ '' (V∩f ⁻¹' {0})) univ (fun k => k<d) := by
  choose I count B paid hit using fun p : ℕ×ℕ =>
    countable_regular_jet_branches hV (diagonalJetReading_analytic hf p.1 p.2)
  letI : ∀ p,Countable (I p) := count
  let Idx := (p : ℕ×ℕ) × I p
  let record (i : Idx) : Σ k : ℕ,Set (Fin k → ℝ) × ((Fin k → ℝ) → X) :=
    ⟨(B i.1 i.2).dim,(B i.1 i.2).domain,φ ∘ (B i.1 i.2).map⟩
  refine ⟨range record,countable_range _,?_,?_⟩
  · rintro _ ⟨⟨p,i⟩,rfl⟩
    have hdim := (paid p i).1
    refine ⟨by change (B p i).dim<d; omega,(B p i).isOpen_domain,?_,subset_univ _⟩
    intro x hx
    exact ((hφ _ ((paid p i).2 (mem_image_of_mem _ hx))).comp ((B p i).analytic _ hx)).contDiffAt.contDiffWithinAt
  · rintro _ ⟨x,⟨hx,zero⟩,rfl⟩
    have germ : ¬∀ᶠ y in 𝓝 x,f y=0 := by
      intro h
      have eq : EqOn f 0 V := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero conn hx h
      exact nonzero (eq hz)
    obtain ⟨k,j,h₀,ep⟩ := analytic_zero_has_regular_jet hf hx zero germ
    obtain ⟨i,t,ht,eq⟩ := hit (k,j) x hx h₀ ep
    exact mem_iUnion₂.mpr ⟨record ⟨(k,j),i⟩,mem_range_self _,t,ht,congrArg φ eq⟩

/-- In a normalized analytic direction patch the bad physical directions
are covered by sources of strictly smaller dimension. The proof chooses
a nonzero original labelled minor in each connected coordinate ball.
Its germ at every bad point is nonzero by analytic uniqueness; the
projected regular-jet charts are the existing analytic branches. -/
theorem actual_bad_charts_of_dense_good (β : J → X) (mask : J → ℝ)
    (square : finrank ℝ C.ker=finrank ℝ X) (U : Set (RealChartSpace d)) (openU : IsOpen U)
    (φ : RealChartSpace d → X) (analytic : AnalyticOnNhd ℝ φ U)
    (exactRank : ∀ t∈U,finrank ℝ (rightAt W C (φ t))=r)
    (dense : ∀ V : Set (RealChartSpace d),IsOpen V → V.Nonempty → V⊆U →
      ∃ z∈V,¬allPairsCubicFailure W C (φ z) β mask) :
    ∃ (I : Type u) (_ : Countable I),Nonempty (IntrinsicCubicBadCharts W C β mask φ U I) := by
  let S := fun V : Set (RealChartSpace d) => φ '' {t | t∈V ∧ allPairsCubicFailure W C (φ t) β mask}
  have leftRank (t) (ht : t∈U) : finrank ℝ (leftAt W C (φ t))=r :=
    (leftAt_finrank_eq_rightAt_of_square W C square (φ t)).trans (exactRank t ht)
  have localCharts (x : U) : ∃ V : Set (RealChartSpace d),IsOpen V ∧ x.val∈V ∧
      smoothImagesIn (S V) univ (fun k => k<d) := by
    let L := Module.finBasisOfFinrankEq ℝ (leftAt W C (φ x.val)) (leftRank x.val x.property)
    let R := Module.finBasisOfFinrankEq ℝ (rightAt W C (φ x.val)) (exactRank x.val x.property)
    obtain ⟨N,q,r',openN,inN,analyticMinor,reads⟩ := analytic_original_minor_chart W C β mask (φ x.val) L R
    have «near» : ∀ᶠ t in 𝓝 x.val,t∈U ∧ φ t∈N :=
      (openU.mem_nhds x.property).and ((analytic _ x.property).continuousAt.eventually (openN.mem_nhds inN))
    obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp «near»
    let V := Metric.ball x.val δ
    have base : x.val∈V := Metric.mem_ball_self hδ
    obtain ⟨z,hz,good⟩ := dense V Metric.isOpen_ball ⟨x.val,base⟩ (fun _ ht => (sub ht).1)
    have id (y) (hy : y∈V) := reads (φ y) (sub hy).2 ((leftRank y (sub hy).1).trans (leftRank x.val x.property).symm)
      ((exactRank y (sub hy).1).trans (exactRank x.val x.property).symm)
    have nonzero := mt (id z hz).mpr good
    push_neg at nonzero
    obtain ⟨σ,a,witness⟩ := nonzero
    let f := fun t => (continuedCubicMatrix W C β mask σ (q (φ t)) (rightFrameCombination (r' (φ t)) a)).det
    have hf : AnalyticOnNhd ℝ f V := fun t ht =>
      (analyticMinor σ a (φ t) (sub ht).2).comp (analytic t (sub ht).1)
    have cover := proper_minor_images V Metric.isOpen_ball (convex_ball x.val δ).isPreconnected
      f hf z hz witness φ (fun y hy => analytic y (sub hy).1)
    refine ⟨V,Metric.isOpen_ball,base,cover.mono ?_ Subset.rfl (fun _ h => h)⟩
    rintro _ ⟨t,⟨ht,fail⟩,rfl⟩
    exact ⟨t,⟨ht,(id t ht).mp fail σ a⟩,rfl⟩
  choose V openV here covers using localCharts
  have all : U⊆⋃ j : U,V j := fun t h => mem_iUnion.mpr ⟨⟨t,h⟩,here ⟨t,h⟩⟩
  obtain ⟨L,count,sub⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover V openV all
  letI : Countable L := count.to_subtype
  have cover := smoothImagesIn.iUnion (fun j : L => covers j.val)
  obtain ⟨M,c,hM,hit⟩ := cover
  refine ⟨M,c.to_subtype,⟨{m := fun i => i.val.1,Z := fun i => i.val.2.1,bad := fun i => i.val.2.2,
    differentiable := fun i => (hM i.val i.property).2.2.1.differentiableOn (by simp),
    dim_lt := fun i => (hM i.val i.property).1,covers := ?_}⟩⟩
  intro y hy bad
  obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp (sub hy)
  have mem : φ y∈⋃ i : L,S (V i.val) := mem_iUnion.mpr ⟨⟨j,hj⟩,y,⟨hv,bad⟩,rfl⟩
  obtain ⟨i,hi,covered⟩ := mem_iUnion₂.mp (hit mem)
  exact ⟨⟨i,hi⟩,covered⟩

end BadLocus
open Bundle Manifold Matrix CriticalEmbedding.Phase1 GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => MaterialKernelPatch.compression P (MaterialKernelPatch.center P)
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" basis:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basis) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "CotAt" s:arg => (TangentSpace IM (Prod.fst (Prod.fst (μ (Prod.fst s)))) →L[ℝ] ℝ)
local notation "Original" s:arg => originalHeldForms (Prod.fst (Prod.fst (μ (Prod.fst s))))
  (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (Kmark s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "Charge" => (13603*(Nat.sqrt n+1))


local notation "Dim₄" => (n-1-96*96)
local notation "Dirs" => (Fin 4 → RealRowCoordinates Cov)
local notation "RegSpace" P:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))

/-- The bad charts for the actual raw, actual marked compression, and
actual registered integer mask. Every analytic subpatch is tested again
in the same elected rotation fiber to obtain the nonzero minor used in
the local dimension drop. -/
theorem MaterialKernelPatch.original_intrinsic_cubic_bad_charts
    (tail : 1000000000≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {κ : ℝ} (geom : Runtime κ) (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (second : (P.rawRead (q,s.1)).2=s.2) (onto : Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)))
    (pivot : CubicWitnessPivot Cov ℝ)
    (fiber : ∀ (T : Set (Fin 4 → RealChartSpace Dim₄))
      (φ : (Fin 4 → RealChartSpace Dim₄) → Dirs) (z : Fin 4 → RealChartSpace Dim₄),
      IsOpen T → z∈T → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
        ∃ w∈T,(q,φ w)∉P.ambientFailures b (fun _ => pivot) univ imm)
    (U : Set (RealChartSpace Dim₄)) (openU : IsOpen U)
    (φ : RealChartSpace Dim₄ → Cov) (analytic : AnalyticOnNhd ℝ φ U)
    (immersed : ∀ t∈U,Injective (fderiv ℝ φ t)) (normed : ∀ t∈U,pivot.read (φ t)=1) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    (∀ t∈U,finrank ℝ (rightAt W C₀ (φ t))=96) →
    (∀ t∈U,Surjective (intrinsicTerminalSchur W (RegSpace P s) C₀ (φ t))) →
      ∃ (I : Type) (_ : Countable I),
        Nonempty (IntrinsicCubicBadCharts W C₀ (P.cubicBeta s) (P.cubicMask s) φ U I) := by
  intro W hs C₀ rank schur
  obtain ⟨dimX,_,square,_⟩ := P.original_direction_geometry b g (by omega) imm geom q s hq onto
  apply actual_bad_charts_of_dense_good W C₀ (P.cubicBeta s) (P.cubicMask s)
    (square.trans dimX.symm) U openU φ analytic rank
  intro V openV nonempty inside
  exact P.good_cubic_point b g tail imm geom q s hq second onto pivot fiber V openV nonempty φ
    (fun t ht => (analytic t (inside ht)).contDiffAt.contDiffWithinAt)
    (fun t ht => immersed t (inside ht)) (fun t ht => normed t (inside ht))
    (fun t ht => rank t (inside ht)) (fun t ht => schur t (inside ht))

end MaterialPatchProofs

#print axioms original_kernel_graph_analytic
#print axioms actual_failure_iff_continued_minors
#print axioms analytic_original_minor_chart
#print axioms MaterialKernelPatch.original_intrinsic_cubic_bad_charts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
