import CriticalEmbedding.SignedPencils.P03.DirectionTupleNeighborhood
import CriticalEmbedding.SignedPencils.P03.FourPointFrameDimension
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Recover the four direction dimensions in a real incidence fiber

A joint incidence chart retains the rotation and the four directions, even
when its source contains additional unobserved material and frame data.
Every fixed tuple of coordinate functionals sends a lower-dimensional
chart to a set of product measure zero. Fubini gives simultaneous null
sections for the finite collection of coordinate choices at almost every
rotation. At an immersed four-tuple a minor chosen from that same finite
collection reads an open set. The open family of independent tuples on a
constant-corank stratum therefore contains a tuple outside all the
incidence charts.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Filter Topology MeasureTheory GlobalEmbedding.Paper SignedPencilScratch
open scoped ContDiff ENNReal NNReal MeasureTheory

section JointNull

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem differentiable_image_null_of_finrank_lt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {O : Set E} {g : E → F} (h : finrank ℝ E < finrank ℝ F) (hg : DifferentiableOn ℝ g O) :
    μ (g '' O) = 0 := by
  have hzero : (μH[finrank ℝ F] : Measure E) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt (by exact_mod_cast h)
  apply Measure.absolutelyContinuous_isAddHaarMeasure μ (μH[finrank ℝ F] : Measure F)
  exact hg.hausdorffMeasure_image_eq_zero (Nat.cast_nonneg _) (by simp [hzero])

/-- Haar-nullity of a differentiable chart in the product of parameter and
readout coordinates. This product carries exactly the measure used for
its iterated almost-everywhere statements below. -/
private theorem chart_product_volume_null {p q m : ℕ} (h : m < p+q)
    (O : Set (RealChartSpace m))
    (g : RealChartSpace m → RealChartSpace p × RealChartSpace q)
    (hg : DifferentiableOn ℝ g O) : volume (g '' O) = 0 := by
  change ((volume : Measure (RealChartSpace p)).prod (volume : Measure (RealChartSpace q))) (g '' O) = 0
  refine differentiable_image_null_of_finrank_lt
    ((volume : Measure (RealChartSpace p)).prod (volume : Measure (RealChartSpace q))) ?_ hg
  simpa only [Module.finrank_prod, RealChartSpace, Module.finrank_fin_fun] using h

/-- The family of available readings is fixed before the parameter is
chosen. Its entries are dual coordinates of one actual ambient basis. -/
def finiteMinorReading {q : ℕ} (s : Fin q → Fin (finrank ℝ X)) : X →L[ℝ] RealChartSpace q :=
  (LinearMap.pi fun i => (finBasis ℝ X).dualBasis (s i)).toContinuousLinearMap

/-- A projected joint chart retains the original parameter as its first
coordinate. Unobserved data on the source may vary freely. -/
def jointMinorImage {m p q : ℕ} (O : Set (RealChartSpace m))
    (parameter : RealChartSpace m → RealChartSpace p) (directions : RealChartSpace m → X)
    (s : Fin q → Fin (finrank ℝ X)) : Set (RealChartSpace p × RealChartSpace q) :=
  (fun w => (parameter w,finiteMinorReading s (directions w))) '' O

/-- One almost-everywhere set of parameters works for every chart and
every coordinate minor; outer nullity suffices for arbitrary chart domains. -/
theorem ae_joint_minor_fibers_null {I : Type*} [Countable I] {p q : ℕ}
    (m : I → ℕ) (O : ∀ i, Set (RealChartSpace (m i)))
    (parameter : ∀ i, RealChartSpace (m i) → RealChartSpace p)
    (directions : ∀ i, RealChartSpace (m i) → X)
    (hm : ∀ i, m i < p+q)
    (hparam : ∀ i, DifferentiableOn ℝ (parameter i) (O i))
    (hdir : ∀ i, DifferentiableOn ℝ (directions i) (O i)) :
    ∀ᵐ a : RealChartSpace p, ∀ s : Fin q → Fin (finrank ℝ X),
      ∀ᵐ y : RealChartSpace q, ∀ i, (a,y) ∉ jointMinorImage (O i) (parameter i) (directions i) s := by
  classical
  apply ae_all_iff.mpr
  intro s
  have hj (i : I) : volume (jointMinorImage (O i) (parameter i) (directions i) s) = 0 :=
    chart_product_volume_null (hm i) (O i) _
      ((hparam i).prodMk ((finiteMinorReading s).differentiable.comp_differentiableOn (hdir i)))
  have havoid : ∀ᵐ z : RealChartSpace p × RealChartSpace q,
      ∀ i, z ∉ jointMinorImage (O i) (parameter i) (directions i) s := by
    apply ae_all_iff.mpr
    intro i
    exact measure_eq_zero_iff_ae_notMem.mp (hj i)
  exact Measure.ae_ae_of_ae_prod havoid

end JointNull

section Minor

variable {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- At any injective derivative a minor from the fixed finite family is
onto. This selects no new parameter-dependent ambient linear functions. -/
theorem finiteMinorReading_exists_surjective (D : T →L[ℝ] X) (hD : Function.Injective D) :
    ∃ s : Fin (finrank ℝ T) → Fin (finrank ℝ X),
      Function.Surjective ((finiteMinorReading s).comp D) := by
  classical
  let b := (finBasis ℝ X).dualBasis
  let pull := D.toLinearMap.dualMap
  let scores := fun i => pull (b i)
  let A := range scores
  have honto : Function.Surjective pull := LinearMap.dualMap_surjective_of_injective hD
  have hspan : Submodule.span ℝ A = ⊤ := by
    have hr : A = pull '' range b := Set.range_comp pull b
    rw [hr,← Submodule.map_span,b.span_eq,Submodule.map_top,LinearMap.range_eq_top.mpr honto]
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ A
  choose j hj using hf
  have hd : finrank ℝ T = finrank ℝ (Submodule.span ℝ A) := by
    rw [hspan,finrank_top,Subspace.dual_finrank_eq]
  let e := finCongr hd
  let s := j ∘ e
  have hind : LinearIndependent ℝ (fun i => scores (s i)) := by
    change LinearIndependent ℝ (fun i => scores (j (e i)))
    with_unfolding_all
      simpa only [Function.comp_def,hj] using hi.comp e e.injective
  have hf' : LinearIndependent ℝ (fun i z => scores (s i) z) :=
    hind.map' (LinearMap.ltoFun ℝ T ℝ ℝ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have h := span_flip_eq_top_iff_linearIndependent.mpr hf'
  change Submodule.span ℝ ((LinearMap.pi fun i => scores (s i)).range : Set (RealChartSpace (finrank ℝ T))) = ⊤ at h
  have hs : Function.Surjective (LinearMap.pi fun i => scores (s i)) :=
    LinearMap.range_eq_top.mp (by simpa only [Submodule.span_eq] using h)
  exact ⟨s,hs⟩

/-- A coordinate minor reads a genuine open set of a nominated sheet
neighborhood. The same minor is allowed by the joint Fubini theorem. -/
theorem finiteMinorReading_has_open_image (V : Set T) (hV : IsOpen V)
    (φ : T → X) {z : T} (hz : z ∈ V) (hφ : ContDiffAt ℝ ∞ φ z)
    (hinj : Function.Injective (fderiv ℝ φ z)) :
    ∃ (s : Fin (finrank ℝ T) → Fin (finrank ℝ X)) (G : Set (RealChartSpace (finrank ℝ T))),
      IsOpen G ∧ G.Nonempty ∧ G ⊆ (finiteMinorReading s ∘ φ) '' V := by
  letI : CompleteSpace T := FiniteDimensional.complete ℝ T
  obtain ⟨s,hs⟩ := finiteMinorReading_exists_surjective (fderiv ℝ φ z) hinj
  let f := finiteMinorReading s ∘ φ
  have hf : ContDiffAt ℝ ∞ f z := (finiteMinorReading s).contDiff.contDiffAt.comp z hφ
  have hder := (finiteMinorReading s).hasFDerivAt.comp z (hφ.differentiableAt (by simp)).hasFDerivAt
  have hsur : Function.Surjective (fderiv ℝ f z) := by rw [hder.fderiv]; exact hs
  have hmap := (hf.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsur)
  have hn : f '' V ∈ 𝓝 (f z) := hmap ▸ image_mem_map (hV.mem_nhds hz)
  obtain ⟨G,hsub,hG,hzG⟩ := mem_nhds_iff.mp hn
  exact ⟨s,G,hG,⟨f z,hzG⟩,hsub⟩

/-- For all the immersed patches, even patches chosen after looking at
the rotation, the fiber fails to cover their image. The parameter
exceptional set was chosen using only the numerical chart maps. -/
theorem ae_joint_fibers_avoid_immersed_patches {I : Type*} [Countable I] {p : ℕ}
    (m : I → ℕ) (O : ∀ i, Set (RealChartSpace (m i)))
    (parameter : ∀ i, RealChartSpace (m i) → RealChartSpace p)
    (directions : ∀ i, RealChartSpace (m i) → X)
    (hm : ∀ i, m i < p+finrank ℝ T)
    (hparam : ∀ i, DifferentiableOn ℝ (parameter i) (O i))
    (hdir : ∀ i, DifferentiableOn ℝ (directions i) (O i)) :
    ∀ᵐ a : RealChartSpace p, ∀ (V : Set T) (φ : T → X) (z : T), IsOpen V → z ∈ V →
      ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
      ∃ x ∈ V, ∀ i w, w ∈ O i → parameter i w = a → directions i w ≠ φ x := by
  filter_upwards [ae_joint_minor_fibers_null m O parameter directions hm hparam hdir] with a ha
  intro V φ z hV hz hφ hi
  obtain ⟨s,G,hG,hne,hsub⟩ := finiteMinorReading_has_open_image V hV φ hz hφ hi
  obtain ⟨y,hy,hout⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hG.measure_pos volume hne).ne' (ae_restrict_of_ae (ha s))
  obtain ⟨x,hx,he⟩ := hsub hy
  refine ⟨x,hx,?_⟩
  intro i w hw hpa he'
  apply hout i
  refine ⟨w,hw,Prod.ext hpa ?_⟩
  exact (congrArg (finiteMinorReading s) he').trans he

end Minor

section TupleDirections

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {I : Type*} {p d G : ℕ}
    (m : I → ℕ) (O : ∀ i, Set (RealChartSpace (m i)))
    (parameter : ∀ i, RealChartSpace (m i) → RealChartSpace p)
    (directions : ∀ i, RealChartSpace (m i) → (Fin G → X))

/-- The same rotation recovers every coordinate of an eligible family
of G independent directions. In particular this applies to both choices
of the tuple size in the Schur incidence. -/
theorem ae_directionTupleFiberRegular [Countable I]
    (hm : ∀ i, m i < p+G*d)
    (hparam : ∀ i, DifferentiableOn ℝ (parameter i) (O i))
    (hdir : ∀ i, DifferentiableOn ℝ (directions i) (O i)) :
    ∀ᵐ a : RealChartSpace p, ∀ (V : Set (Fin G → RealChartSpace d))
      (F : (Fin G → RealChartSpace d) → (Fin G → X)) (z : Fin G → RealChartSpace d),
      IsOpen V → z ∈ V → ContDiffAt ℝ ∞ F z → Function.Injective (fderiv ℝ F z) →
      ∃ w ∈ V, ∀ i b, b ∈ O i → parameter i b = a → directions i b ≠ F w := by
  have hd : finrank ℝ (Fin G → RealChartSpace d) = G*d := by
    simp [RealChartSpace,Module.finrank_pi_fintype]
  exact ae_joint_fibers_avoid_immersed_patches (T := Fin G → RealChartSpace d)
    m O parameter directions (fun i => by simpa only [hd] using hm i) hparam hdir

end TupleDirections

section FourDirections

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {I : Type*} {p d : ℕ}
    (m : I → ℕ) (O : ∀ i, Set (RealChartSpace (m i)))
    (parameter : ∀ i, RealChartSpace (m i) → RealChartSpace p)
    (directions : ∀ i, RealChartSpace (m i) → (Fin 4 → X))

/-- This property quantifies over immersed sheets *after* fixing a single
rotation. Each excluded point would have to be represented by one chart
witness producing both the rotation and all four directions. -/
def FourPointFiberRegular (d : ℕ) (a : RealChartSpace p) : Prop :=
  ∀ (V : Set (Fin 4 → RealChartSpace d)) (F : (Fin 4 → RealChartSpace d) → (Fin 4 → X))
    (z : Fin 4 → RealChartSpace d), IsOpen V → z ∈ V → ContDiffAt ℝ ∞ F z →
    Function.Injective (fderiv ℝ F z) →
    ∃ w ∈ V, ∀ i b, b ∈ O i → parameter i b = a → directions i b ≠ F w

/-- The direction cost recovered from the eligible four-tuple fiber is
four times the dimension of the actual immersed branch. -/
theorem ae_fourPointFiberRegular [Countable I]
    (hm : ∀ i, m i < p+4*d)
    (hparam : ∀ i, DifferentiableOn ℝ (parameter i) (O i))
    (hdir : ∀ i, DifferentiableOn ℝ (directions i) (O i)) :
    ∀ᵐ a : RealChartSpace p, FourPointFiberRegular m O parameter directions d a := by
  exact ae_directionTupleFiberRegular m O parameter directions hm hparam hdir

/-- The same rotation can be taken in any nominated nonempty open
parameter patch, with any additional full-measure restrictions already
obtained on the rotation. -/
theorem exists_fourPointFiberRegular_in_open [Countable I]
    (hm : ∀ i, m i < p+4*d)
    (hparam : ∀ i, DifferentiableOn ℝ (parameter i) (O i))
    (hdir : ∀ i, DifferentiableOn ℝ (directions i) (O i))
    (A : Set (RealChartSpace p)) (hA : IsOpen A) (hne : A.Nonempty)
    (K : RealChartSpace p → Prop) (hK : ∀ᵐ a : RealChartSpace p, K a) :
    ∃ a ∈ A, K a ∧ FourPointFiberRegular m O parameter directions d a := by
  have hall := hK.and (ae_fourPointFiberRegular m O parameter directions hm hparam hdir)
  exact Measure.exists_mem_of_measure_ne_zero_of_ae (hA.measure_pos volume hne).ne' (ae_restrict_of_ae hall)

/-- Specialization to the absolute corank and the ordered-frame budget.
The marked parameters, all four freely varying directions, and the
recovered direction fibers occur in the same strict inequality. -/
theorem ae_fourPointFiberRegular_of_ordered_cost [Countable I]
    {n : ℕ} (hn : 100000 ≤ n) (rows : I → ℕ)
    (hcost : ∀ i, rows i+4*(n-1)+4 ≤ p+4*(3*96+2*(n/20)+2*96*96))
    (hsources : ∀ i, m i ≤ rows i+4*(n-1)+(n+1+n/20))
    (hparam : ∀ i, DifferentiableOn ℝ (parameter i) (O i))
    (hdir : ∀ i, DifferentiableOn ℝ (directions i) (O i)) :
    ∀ᵐ a : RealChartSpace p, FourPointFiberRegular m O parameter directions (n-1-96*96) a := by
  exact ae_fourPointFiberRegular m O parameter directions
    (fun i => (hsources i).trans_lt (four_ordered_cost_after_direction_dimension hn (hcost i))) hparam hdir

end FourDirections

section ActualCubic

variable {X E J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    {I : Type*} {p d : ℕ}

local instance fourPointFiberHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- A qualifying bad tuple uses bases of the four actual left kernels
and of the four actual right kernels for one and the same material
operator. Intrinsic cubic failure quantifies over all complex pairs. -/
def qualifyingBadFourTuple (r : ℕ) (β : J → X) (mask : J → ℝ) (u : Fin 4 → X) : Prop :=
  (∃ (L : (i : Fin 4) → Basis (Fin r) ℝ (leftAt W C (u i)))
      (B : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C (u i))),
      LinearIndependent ℝ (fun k : Fin 4 × Fin r => (L k.1 k.2 : C.ker)) ∧
      LinearIndependent ℝ (fun k : Fin 4 × Fin r =>
        materialDirectionReading W (u k.1) (B k.1 k.2))) ∧
    ∀ i, allPairsCubicFailure W C (u i) β mask

/-- When the joint incidence maps cover qualifying actual bad tuples, a
regular rotation has a cubic-good direction in every nominated nonempty
immersed constant-corank patch. The eligible open set, its positive
measure in minor coordinates, the four-dimensional multiplicity of the
direction cost, and the basis-independent point all arise in the proof. -/
theorem exists_good_cubic_direction_of_fourPointFiberRegular
    (m : I → ℕ) (O : ∀ i, Set (RealChartSpace (m i)))
    (parameter : ∀ i, RealChartSpace (m i) → RealChartSpace p)
    (directions : ∀ i, RealChartSpace (m i) → Fin 4 → X)
    (a : RealChartSpace p) (ha : FourPointFiberRegular m O parameter directions d a)
    (β : J → X) (mask : J → ℝ) {r : ℕ}
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hsquare : finrank ℝ C.ker = finrank ℝ X)
    (hsym : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (J₀ R : ℕ) (hsingle : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J₀)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J₀)
    (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (U : Set (RealChartSpace d)) (hU : IsOpen U) (hne : U.Nonempty)
    (φ : RealChartSpace d → X) (hφ : ContDiffOn ℝ ∞ φ U) (hi : ∀ z ∈ U,Function.Injective (fderiv ℝ φ z))
    (ell : StrongDual ℝ X) (hn : ∀ z ∈ U,ell (φ z)=1)
    (hlevel : ∀ z ∈ U,finrank ℝ (rightAt W C (φ z))=r)
    (hleft : r*4+finrank ℝ X < d+R) (hright : r*4+J₀ < d)
    (hcover : ∀ u : Fin 4 → X, (∀ i, u i ∈ φ '' U) → qualifyingBadFourTuple W C r β mask u →
      ∃ i w, w ∈ O i ∧ parameter i w = a ∧ directions i w = u) :
    ∃ y ∈ U, ¬ allPairsCubicFailure W C (φ y) β mask := by
  classical
  obtain ⟨V,hV,⟨z,hz⟩,_,he⟩ := exists_open_independent_projective_direction_tuples
    W C hW hsquare hsym J₀ R hsingle hdouble hrank U hU hne φ hφ hi ell hn hlevel 4 hleft hright
  let F := fun w : Fin 4 → RealChartSpace d => fun i : Fin 4 => φ (w i)
  have hf : ContDiffAt ℝ ∞ F z := by
    apply contDiffAt_pi.mpr
    intro i
    exact (hφ.contDiffAt (hU.mem_nhds ((he z hz).1 i))).comp z
      (ContinuousLinearMap.proj i : (Fin 4 → RealChartSpace d) →L[ℝ] RealChartSpace d).contDiff.contDiffAt
  obtain ⟨w,hw,houtside⟩ := ha V F z hV hz hf (he z hz).2.1
  by_contra h
  push_neg at h
  have hbad : qualifyingBadFourTuple W C r β mask (F w) :=
    ⟨(he w hw).2.2,fun i => h (w i) ((he w hw).1 i)⟩
  obtain ⟨i,b,hb,hpa,hu⟩ := hcover (F w) (fun i => mem_image_of_mem φ ((he w hw).1 i)) hbad
  exact houtside i b hb hpa hu

end ActualCubic

end CriticalEmbedding.SignedPencils.P03
