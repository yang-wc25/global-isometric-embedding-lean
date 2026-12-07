import CriticalEmbedding.Coefficients.PhysicalCoefficientWindow
import CriticalEmbedding.Stress.ReferenceNormalSprayLeadingRows
import GlobalEmbedding.Paper.SymmetricSquareFinrank
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The actual stress fiber in the C05 coordinate model

The Euclidean model below changes only the coordinates of the original
stress core. Its transition maps are the conjugates of the original
transition maps, pulled back along the actual material foot. The fiber
map is recorded explicitly. The inner product is transported from the
given metric on the actual stress bundle.

In the same tangent chart, the genuine stress quadratic evaluated on
the chart coframe has constant coefficients in the inverse stress
frame. This proves the native continuity input without introducing a
global tangent frame or an unrelated stress space.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped ContDiff TensorProduct Topology BigOperators Bundle

namespace CriticalEmbedding.Coefficients.NativeStress

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNormed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

section CoreTransport

variable {B M S T ι : Type*} [TopologicalSpace B] [TopologicalSpace M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The original transition maps, in fixed new model coordinates and
over the prescribed base map. -/
def recoordinatePullbackCore (Z : VectorBundleCore ℝ M S ι) (e : S ≃L[ℝ] T)
    (foot : B → M) (hfoot : Continuous foot) : VectorBundleCore ℝ B T ι where
  baseSet i := foot ⁻¹' Z.baseSet i
  isOpen_baseSet i := (Z.isOpen_baseSet i).preimage hfoot
  indexAt z := Z.indexAt (foot z)
  mem_baseSet_at z := Z.mem_baseSet_at (foot z)
  coordChange i j z := e.toContinuousLinearMap.comp
    ((Z.coordChange i j (foot z)).comp e.symm.toContinuousLinearMap)
  coordChange_self i z hz u := by
    simp only [ContinuousLinearMap.comp_apply]
    change e (Z.coordChange i i (foot z) (e.symm u)) = u
    rw [Z.coordChange_self i (foot z) hz, e.apply_symm_apply]
  continuousOn_coordChange i j := by
    have h := (Z.continuousOn_coordChange i j).comp hfoot.continuousOn
      (fun _ hz => hz)
    exact continuousOn_const.clm_comp (h.clm_comp continuousOn_const)
  coordChange_comp i j k z hz u := by
    change e (Z.coordChange j k (foot z) (e.symm (e (Z.coordChange i j (foot z) (e.symm u))))) =
      e (Z.coordChange i k (foot z) (e.symm u))
    rw [e.symm_apply_apply]
    exact congrArg e (Z.coordChange_comp i j k (foot z) hz (e.symm u))

/-- The pointwise equivalence lands in the original fiber at the actual
material point. It is used in every reading and metric below. -/
def inverseFiber (Z : VectorBundleCore ℝ M S ι) (e : S ≃L[ℝ] T)
    (foot : B → M) (hfoot : Continuous foot) (z : B) :
    (recoordinatePullbackCore Z e foot hfoot).Fiber z ≃L[ℝ] Z.Fiber (foot z) :=
  e.symm

/-- Inverse local frames commute with the actual fiber identification. -/
theorem inverseFiber_on_local_frame (Z : VectorBundleCore ℝ M S ι) (e : S ≃L[ℝ] T)
    (foot : B → M) (hfoot : Continuous foot) (z₀ z : B)
    (hz : foot z ∈ (trivializationAt S Z.Fiber (foot z₀)).baseSet) (u : T) :
    inverseFiber Z e foot hfoot z
      ((trivializationAt T (recoordinatePullbackCore Z e foot hfoot).Fiber z₀).symmL ℝ z u) =
    (trivializationAt S Z.Fiber (foot z₀)).symmL ℝ (foot z) (e.symm u) := by
  have hz' : z ∈ (trivializationAt T (recoordinatePullbackCore Z e foot hfoot).Fiber z₀).baseSet := hz
  rw [(recoordinatePullbackCore Z e foot hfoot).trivializationAt_symmL hz',
    Z.trivializationAt_symmL hz]
  change e.symm (e (Z.coordChange (Z.indexAt (foot z₀)) (Z.indexAt (foot z)) (foot z)
    (e.symm u))) = _
  exact e.symm_apply_apply _

end CoreTransport

section GenuineCoframe

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "S" => SymmetricSquare E

private local instance fiberNormed (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)

private local instance fiberSpace (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)

private local instance fiberFinite (x : M) : FiniteDimensional ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ S)

def nativeChartCovector (ξ : E →L[ℝ] ℝ) (c x : M) : TangentSpace I x →L[ℝ] ℝ :=
  ξ.comp (mvfderiv I (extChartAt I c) x)

/-- The coframe used in C05 is exactly the dual of the actual tangent
trivialization at the same anchor. -/
theorem chartCovector_inverse_frame (ξ : E →L[ℝ] ℝ) (c x : M)
    (hx : x ∈ (extChartAt I c).source) (v : E) :
    nativeChartCovector (I := I) ξ c x
      ((trivializationAt E (TangentSpace I) c).symmL ℝ x v) = ξ v := by
  let t := trivializationAt E (TangentSpace I) c
  have hc : x ∈ (chartAt H c).source := by simpa only [extChartAt_source] using hx
  have ht : x ∈ t.baseSet := by simpa only [t,TangentBundle.trivializationAt_baseSet] using hc
  have hd : t.continuousLinearMapAt ℝ x = mvfderiv I (extChartAt I c) x := by
    change (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ x = _
    exact (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hc).trans
      (ContinuousLinearMap.ext (fun _ => rfl))
  change ξ ((mvfderiv I (extChartAt I c) x) (t.symmL ℝ x v)) = ξ v
  rw [← hd,Trivialization.continuousLinearMapAt_symmL t ht]

/-- The genuine square reading is the original model square reading in
the original inverse stress chart. The proof uses the actual quotient. -/
theorem square_in_native_chart (c x : M) (hx : x ∈ (extChartAt I c).source)
    (q : S) (ξ : E →L[ℝ] ℝ) :
    Stress.referenceNormalSprayStressQuadratic I M x
      ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ x q) (nativeChartCovector (I := I) ξ c x) =
      supportedRankCovectorSquare ξ.toLinearMap q := by
  let e := trivializationAt S (stressBundleCore I M).Fiber c
  let t := trivializationAt E (TangentSpace I) c
  have ht : x ∈ t.baseSet := by
    simpa only [t,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx
  have hp (u v : E) :
      Stress.referenceNormalSprayStressQuadratic I M x
        (e.symmL ℝ x (symmetricSquareProduct E u v)) (nativeChartCovector (I := I) ξ c x) =
        supportedRankCovectorSquare ξ.toLinearMap (symmetricSquareProduct E u v) := by
    rw [(Stress.referenceNormalSprayStressQuadratic_spec (I := I) (M := M) x).2]
    dsimp only [e]
    rw [stressBundleCore_trivializationAt_symmL_product c x ht,
      LinearEquiv.apply_symm_apply,supportedRankCovectorSquare_product,supportedRankCovectorSquare_product]
    change nativeChartCovector (I := I) ξ c x (t.symmL ℝ x u) *
      nativeChartCovector (I := I) ξ c x (t.symmL ℝ x v) = ξ u*ξ v
    rw [chartCovector_inverse_frame ξ c x hx u,chartCovector_inverse_frame ξ c x hx v]
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    induction a using TensorProduct.inductionOn with
    | tmul u v => exact hp u v
    | add a b ha hb =>
      have hadd : symmetricSquareQuotient E (a+b) = symmetricSquareQuotient E a + symmetricSquareQuotient E b :=
        map_add (symmetricSquareRelations E).mkQ a b
      change Stress.referenceNormalSprayStressQuadratic I M x
        (e.symmL ℝ x (symmetricSquareQuotient E (a+b))) (nativeChartCovector (I := I) ξ c x) =
          supportedRankCovectorSquare ξ.toLinearMap (symmetricSquareQuotient E (a+b))
      rw [hadd,map_add,map_add,QuadraticMap.add_apply,map_add]
      exact congrArg₂ (·+·) ha hb

/-- The model polar row is a continuous linear functional of the same
stress tensor, with the two original covectors fixed. -/
def modelPolarRow (ξ η : E →L[ℝ] ℝ) : S →L[ℝ] ℝ :=
  (supportedRankCovectorSquare (ξ+η).toLinearMap - supportedRankCovectorSquare ξ.toLinearMap -
    supportedRankCovectorSquare η.toLinearMap).toContinuousLinearMap

theorem polar_in_native_chart (c x : M) (hx : x ∈ (extChartAt I c).source)
    (q : S) (ξ η : E →L[ℝ] ℝ) :
    (Stress.referenceNormalSprayStressQuadratic I M x
      ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ x q)).polarBilin
      (nativeChartCovector (I := I) ξ c x) (nativeChartCovector (I := I) η c x) =
      modelPolarRow ξ η q := by
  have hadd : nativeChartCovector (I := I) ξ c x+nativeChartCovector (I := I) η c x =
      nativeChartCovector (I := I) (ξ+η) c x := by ext v; rfl
  rw [QuadraticMap.polarBilin_apply_apply]
  let Q := Stress.referenceNormalSprayStressQuadratic I M x
    ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ x q)
  change Q (nativeChartCovector (I := I) ξ c x + nativeChartCovector (I := I) η c x) -
    Q (nativeChartCovector (I := I) ξ c x) - Q (nativeChartCovector (I := I) η c x) = _
  dsimp only [Q]
  rw [hadd,square_in_native_chart c x hx q (ξ+η),square_in_native_chart c x hx q ξ,
    square_in_native_chart c x hx q η]
  rfl

end GenuineCoframe

section ExactModel

variable {E H M Mark : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace Mark] {n : ℕ}

local notation "S" => SymmetricSquare E
local notation "Y" => StressCoordinateModel n

private local instance fiberNormed' (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)

private local instance fiberSpace' (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)

/-- The exact model dimension is n(n+1)/2, including n=0. -/
def coordinateEquiv (b : Module.Basis (Fin n) ℝ E) : S ≃L[ℝ] Y :=
  (LinearEquiv.ofFinrankEq S Y (by
    have hd : Module.finrank ℝ E = n := by simpa using b.equivFun.finrank_eq
    rw [symmetricSquare_finrank,hd]
    simp [StressCoordinateModel,Nat.choose_two_right,Nat.mul_comm])).toContinuousLinearEquiv

def core (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot) :
    VectorBundleCore ℝ (ℝ × Mark) Y (atlas H M) :=
  recoordinatePullbackCore (stressBundleCore I M) (coordinateEquiv b)
    (fun z : ℝ × Mark => foot z.2) (hfoot.comp continuous_snd)

def fiberEquiv (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)
    (z : ℝ × Mark) : (core (I := I) b foot hfoot).Fiber z ≃L[ℝ] (stressBundleCore I M).Fiber (foot z.2) :=
  inverseFiber (stressBundleCore I M) (coordinateEquiv b)
    (fun z : ℝ × Mark => foot z.2) (hfoot.comp continuous_snd) z

def reading (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)
    (z : ℝ × Mark) : (core (I := I) b foot hfoot).Fiber z →ₗ[ℝ]
      QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ) :=
  (Stress.referenceNormalSprayStressQuadratic I M (foot z.2)).comp
    (fiberEquiv (I := I) b foot hfoot z).toLinearEquiv.toLinearMap

theorem reading_injective (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M)
    (hfoot : Continuous foot) (z : ℝ × Mark) : Function.Injective (reading (I := I) b foot hfoot z) :=
  (Stress.referenceNormalSprayStressQuadratic_spec (I := I) (M := M) (foot z.2)).1.comp
    (fiberEquiv (I := I) b foot hfoot z).injective

/-- Literal identity of the C05 square reading with the actual original
stress contraction; every fiber is identified by the recorded map. -/
theorem reading_square (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)
    (z : ℝ × Mark) (Q : (core (I := I) b foot hfoot).Fiber z)
    (ξ : TangentSpace I (foot z.2) →L[ℝ] ℝ) :
    reading (I := I) b foot hfoot z Q ξ = supportedRankCovectorSquare ξ.toLinearMap
      (stressFiberEquiv I M (foot z.2) (fiberEquiv (I := I) b foot hfoot z Q)) :=
  (Stress.referenceNormalSprayStressQuadratic_spec (I := I) (M := M) (foot z.2)).2 _ ξ

theorem reading_polar_in_local_frame (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M)
    (hfoot : Continuous foot) (mark : Mark) (z : ℝ × Mark)
    (hz : foot z.2 ∈ (extChartAt I (foot mark)).source) (u : Y) (i j : Fin n) :
    (reading (I := I) b foot hfoot z
      ((trivializationAt Y (core (I := I) b foot hfoot).Fiber (0,mark)).symmL ℝ z u)).polarBilin
      (chartCotangent (I := I) b (foot mark) (foot z.2) i)
      (chartCotangent (I := I) b (foot mark) (foot z.2) j) =
    modelPolarRow (b.coord i).toContinuousLinearMap (b.coord j).toContinuousLinearMap
      ((coordinateEquiv b).symm u) := by
  have hb : foot z.2 ∈ (trivializationAt S (stressBundleCore I M).Fiber (foot mark)).baseSet := by
    change foot z.2 ∈ (chartAt H (foot mark)).source
    simpa only [extChartAt_source] using hz
  have he : fiberEquiv (I := I) b foot hfoot z
      ((trivializationAt Y (core (I := I) b foot hfoot).Fiber (0,mark)).symmL ℝ z u) =
      (trivializationAt S (stressBundleCore I M).Fiber (foot mark)).symmL ℝ (foot z.2) ((coordinateEquiv b).symm u) :=
    inverseFiber_on_local_frame (stressBundleCore I M) (coordinateEquiv b)
      (fun w : ℝ × Mark => foot w.2) (hfoot.comp continuous_snd) (0,mark) z hb u
  change (Stress.referenceNormalSprayStressQuadratic I M (foot z.2)
    (fiberEquiv (I := I) b foot hfoot z
      ((trivializationAt Y (core (I := I) b foot hfoot).Fiber (0,mark)).symmL ℝ z u))).polarBilin _ _ = _
  rw [he]
  exact polar_in_native_chart (foot mark) (foot z.2) hz ((coordinateEquiv b).symm u)
    (b.coord i).toContinuousLinearMap (b.coord j).toContinuousLinearMap

/-- The actual polar components are locally constant in these matching
inverse charts, including when the material mark moves. -/
theorem continuousAt_native_polar (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M)
    (hfoot : Continuous foot) (mark : Mark) (u : Y) (i j : Fin n) :
    ContinuousAt (fun z : ℝ × Mark =>
      (reading (I := I) b foot hfoot z
        ((trivializationAt Y (core (I := I) b foot hfoot).Fiber (0,mark)).symmL ℝ z u)).polarBilin
        (chartCotangent (I := I) b (foot mark) (foot z.2) i)
        (chartCotangent (I := I) b (foot mark) (foot z.2) j)) (0,mark) := by
  apply (continuousAt_const : ContinuousAt (fun _ : ℝ × Mark =>
    modelPolarRow (b.coord i).toContinuousLinearMap (b.coord j).toContinuousLinearMap
      ((coordinateEquiv b).symm u)) (0,mark)).congr_of_eventuallyEq
  have hp : ContinuousAt (fun z : ℝ × Mark => foot z.2) (0,mark) := hfoot.continuousAt.comp continuousAt_snd
  have h := hp.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := I) (foot mark)).mem_nhds (mem_extChartAt_source (I := I) (foot mark)))
  filter_upwards [h] with z hz
  exact reading_polar_in_local_frame b foot hfoot mark z hz u i j

private def metricInner
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot) (z : ℝ × Mark) :
    (core (I := I) b foot hfoot).Fiber z →L[ℝ]
      (core (I := I) b foot hfoot).Fiber z →L[ℝ] ℝ := by
  letI : NormedAddCommGroup ((core (I := I) b foot hfoot).Fiber z) := inferInstanceAs (NormedAddCommGroup Y)
  letI : NormedSpace ℝ ((core (I := I) b foot hfoot).Fiber z) := inferInstanceAs (NormedSpace ℝ Y)
  letI : FiniteDimensional ℝ ((core (I := I) b foot hfoot).Fiber z) := inferInstanceAs (FiniteDimensional ℝ Y)
  let e := (fiberEquiv (I := I) b foot hfoot z).toLinearEquiv.toLinearMap
  let L := (stressMetricForm g (foot z.2)).comp e e
  exact LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)

private theorem metricInner_apply
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot) (z : ℝ × Mark)
    (v w : (core (I := I) b foot hfoot).Fiber z) :
    metricInner g b foot hfoot z v w = stressMetricForm g (foot z.2)
      (fiberEquiv (I := I) b foot hfoot z v) (fiberEquiv (I := I) b foot hfoot z w) := rfl

/-- The metric is the original prescribed stress metric through the
actual fiber equivalence. Its unit ball uses the original topology. -/
def metric (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot) :
    RiemannianMetric (core (I := I) b foot hfoot).Fiber where
  inner := metricInner g b foot hfoot
  symm z v w := by
    simp only [metricInner_apply]
    exact stressMetricForm_symm g (foot z.2) _ _
  pos z v hv := by
    rw [metricInner_apply]
    let e := fiberEquiv (I := I) b foot hfoot z
    exact stressMetricForm_pos g (foot z.2) _ (fun h => hv (e.injective (h.trans (map_zero e).symm)))
  continuousAt z := by
    letI : NormedAddCommGroup ((core (I := I) b foot hfoot).Fiber z) := inferInstanceAs (NormedAddCommGroup Y)
    letI : NormedSpace ℝ ((core (I := I) b foot hfoot).Fiber z) := inferInstanceAs (NormedSpace ℝ Y)
    exact ((metricInner g b foot hfoot z).continuous.clm_apply continuous_id).continuousAt
  isVonNBounded z := by
    let e := fiberEquiv (I := I) b foot hfoot z
    refine ((stressMetricForm_isVonNBounded g (foot z.2)).image e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    exact ⟨e v,by simpa only [Set.mem_setOf_eq,metricInner_apply] using hv,e.symm_apply_apply v⟩

private theorem continuousAt_stressMetric_inverse
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (c : M) (q r : S) :
    ContinuousAt (fun x => stressMetricCLM g x
      ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ x q)
      ((trivializationAt S (stressBundleCore I M).Fiber c).symmL ℝ x r)) c := by
  have h := (contMDiff_stressMetricCLM g).continuous.continuousAt (x := c)
  rw [continuousAt_hom_bundle] at h
  have hs := (h.2.clm_apply (continuousAt_const (y := q))).clm_apply
    (continuousAt_const (y := r))
  apply hs.congr_of_eventuallyEq
  filter_upwards [(trivializationAt S (stressBundleCore I M).Fiber c).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt S (stressBundleCore I M).Fiber c)] with x hx
  simpa only [Trivialization.symmL_apply _ hx,Trivial.fiberBundle_trivializationAt',
    Trivial.linearMapAt_trivialization,LinearMap.id_coe,id_eq] using
    (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ)
      (ϕ := stressMetricCLM g x) (v := q) (w := r) hx hx (Set.mem_univ x)).symm

/-- Continuity is checked in the genuine pulled-back inverse frames.
The metric is never replaced by the constant norm of the coordinate model. -/
theorem continuous_metricInner
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot) :
    Continuous (fun z : ℝ × Mark => TotalSpace.mk' (Y →L[ℝ] Y →L[ℝ] ℝ)
      z (metricInner g b foot hfoot z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z₀
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  apply continuousAt_clm_apply.mpr
  intro u
  apply continuousAt_clm_apply.mpr
  intro v
  let old := trivializationAt S (stressBundleCore I M).Fiber (foot z₀.2)
  let new := trivializationAt Y (core (I := I) b foot hfoot).Fiber z₀
  have hbase := (hfoot.comp continuous_snd).continuousAt (x := z₀)
  have hs : ContinuousAt (fun z : ℝ × Mark => stressMetricCLM g (foot z.2)
      (old.symmL ℝ (foot z.2) ((coordinateEquiv b).symm u))
      (old.symmL ℝ (foot z.2) ((coordinateEquiv b).symm v))) z₀ :=
    (continuousAt_stressMetric_inverse g (foot z₀.2) ((coordinateEquiv b).symm u) ((coordinateEquiv b).symm v)).tendsto.comp hbase
  apply hs.congr_of_eventuallyEq
  have hnb := hbase.preimage_mem_nhds
    (old.open_baseSet.mem_nhds (mem_baseSet_trivializationAt S (stressBundleCore I M).Fiber (foot z₀.2)))
  filter_upwards [hnb] with z hz
  have hn : z ∈ new.baseSet := hz
  have transport (v : Y) : fiberEquiv (I := I) b foot hfoot z (new.symmL ℝ z v) =
      old.symmL ℝ (foot z.2) ((coordinateEquiv b).symm v) :=
    inverseFiber_on_local_frame (stressBundleCore I M) (coordinateEquiv b)
      (fun w : ℝ × Mark => foot w.2) (hfoot.comp continuous_snd) z₀ z hz v
  calc
    _ = metricInner g b foot hfoot z (new.symmL ℝ z u) (new.symmL ℝ z v) := by
      simpa only [new.symmL_apply hn,new,Trivial.fiberBundle_trivializationAt',
        Trivial.linearMapAt_trivialization,LinearMap.id_coe,id_eq] using
        (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : ℝ × Mark => ℝ)
          (ϕ := metricInner g b foot hfoot z) (v := u) (w := v) hn hn (Set.mem_univ z))
    _ = stressMetricForm g (foot z.2)
        (old.symmL ℝ (foot z.2) ((coordinateEquiv b).symm u))
        (old.symmL ℝ (foot z.2) ((coordinateEquiv b).symm v)) := by
      rw [metricInner_apply,transport,transport]
    _ = _ := rfl

/-- The continuous metric on the exact-dimensional C05 model is the
transport of the independently prescribed metric on the original stress fiber. -/
def continuousMetric
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot) :
    ContinuousRiemannianMetric Y (core (I := I) b foot hfoot).Fiber where
  inner := (metric g b foot hfoot).inner
  symm := (metric g b foot hfoot).symm
  pos := (metric g b foot hfoot).pos
  isVonNBounded := (metric g b foot hfoot).isVonNBounded
  continuous := by simpa only [metric] using continuous_metricInner g b foot hfoot

/-- The topology and scalar action on a recoordinated core fiber are
the original model topology and model operation. These instances give
the Riemannian bundle construction its two topological inputs. -/
instance coreFiberAddTopology (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)
    (z : ℝ × Mark) : IsTopologicalAddGroup ((core (I := I) b foot hfoot).Fiber z) :=
  inferInstanceAs (IsTopologicalAddGroup Y)

instance coreFiberConstSMul (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)
    (z : ℝ × Mark) : ContinuousConstSMul ℝ ((core (I := I) b foot hfoot).Fiber z) :=
  inferInstanceAs (ContinuousConstSMul ℝ Y)

/-- Specialize the usual bundle norm and inner product to this core,
keeping the exact Riemannian metric chosen over the material foot. -/
instance coreFiberMetricNorm (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)
    [h : RiemannianBundle (core (I := I) b foot hfoot).Fiber] (z : ℝ × Mark) :
    NormedAddCommGroup ((core (I := I) b foot hfoot).Fiber z) := fast_instance%
  (h.g.toCore z).toNormedAddCommGroupOfTopology (h.g.continuousAt z) (h.g.isVonNBounded z)

instance coreFiberMetricInner (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)
    [h : RiemannianBundle (core (I := I) b foot hfoot).Fiber] (z : ℝ × Mark) :
    InnerProductSpace ℝ ((core (I := I) b foot hfoot).Fiber z) := fast_instance%
  .ofCoreOfTopology (h.g.toCore z) (h.g.continuousAt z) (h.g.isVonNBounded z)

/-- The native continuity premise is proved for the actual pulled-back
stress fiber with the transported prescribed metric, rather than assumed
as an extra property of an abstract stress family. -/
theorem nativeStressContinuous
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot) :
    letI : RiemannianBundle (core (I := I) b foot hfoot).Fiber :=
      ⟨(continuousMetric g b foot hfoot).toRiemannianMetric⟩;
    NativeStressContinuous (I := I) (V := (core (I := I) b foot hfoot).Fiber) b foot (reading (I := I) b foot hfoot) := by
  letI : RiemannianBundle (core (I := I) b foot hfoot).Fiber :=
    ⟨(continuousMetric g b foot hfoot).toRiemannianMetric⟩
  intro mark u i j
  exact continuousAt_native_polar b foot hfoot mark u i j

end ExactModel

#print axioms reading_square
#print axioms continuousAt_native_polar
#print axioms continuous_metricInner
#print axioms nativeStressContinuous

end CriticalEmbedding.Coefficients.NativeStress
