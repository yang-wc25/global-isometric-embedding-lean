import CriticalEmbedding.SignedPencils.P03.MarkedSchurFiberElection
import CriticalEmbedding.SignedPencils.P03.KernelGraphFrameLift
import CriticalEmbedding.SignedPencils.P03.NestedDefiniteFrames

/-! # The Schur tuple exclusion for original raw kernel graphs

A graph and an invertible change of its domain frame give arbitrary
ordered-frame derivatives. After the marked matching argument the
change of frame is removed on its positive-measure open set. The result
quantifies over the original raw parameter alone.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set MeasureTheory
open scoped ContDiff

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
private local instance rawSchurGraphWAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

section Relabel

variable {K H : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

/-- The entire eligible failure tuple depends only on the ordered
frame up to invertible relabeling, including both independence tests. -/
theorem orderedSchurFailureTuple_reindex {G r : ℕ} (T : K →ₗ[ℝ] W) (v : Fin G → X) (e : K ≃ₗ[ℝ] H) :
    orderedSchurFailureTuple W P r T v →
      orderedSchurFailureTuple W P r (T.comp e.symm.toLinearMap) v := by
  rintro ⟨hi,L,R,hL,hR,hur,hbad⟩
  let T' := T.comp e.symm.toLinearMap
  let l := fun i => reindexFrameLeft W e T (v i)
  let t := fun i => reindexFrameRight W e T (v i)
  refine ⟨hi.comp e.symm.injective,fun i => (L i).map (l i),fun i => (R i).map (t i),
    hL.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective),hR,?_,?_⟩
  · intro i h
    exact hur i ((t i).symm ⟨v i,h⟩).property
  · exact fun i hs => hbad i ((framedSchurNormal_reindex_onto W P e T (v i)).mp hs)

end Relabel

section Graph

variable {K H : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  (j : (K × H) ≃ₗ[ℝ] W)

private def graphCoordinates :
    (K →L[ℝ] (K × H)) ≃L[ℝ] CubicKernelCoordinates (K →ₗ[ℝ] W) :=
  (LinearMap.toContinuousLinearMap.symm.trans (((LinearEquiv.refl ℝ K).arrowCongr j).trans
    (cubicKernelCoordinatesEquiv (K →ₗ[ℝ] W)))).toContinuousLinearEquiv

def unshearedSchurFrame (T : K →L[ℝ] H) : K →ₗ[ℝ] W :=
  j.toLinearMap.comp ((ContinuousLinearMap.id ℝ K).prod T).toLinearMap

private abbrev Gauge := K →L[ℝ] K

private abbrev GaugeCoordinates (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] :=
  RealChartSpace (finrank ℝ (Gauge (K := K)))

private def gaugeReadout : GaugeCoordinates K ≃L[ℝ] Gauge (K := K) :=
  (finBasis ℝ (Gauge (K := K))).equivFun.toContinuousLinearEquiv.symm

private def combinedRawEquiv (k : ℕ) :
    (RealChartSpace k × GaugeCoordinates K) ≃L[ℝ]
      RealChartSpace (finrank ℝ (RealChartSpace k × GaugeCoordinates K)) :=
  (finBasis ℝ _).equivFun.toContinuousLinearEquiv

variable {k b : ℕ} (D : Set (RealChartSpace k × RealChartSpace b)) (hD : IsOpen D)
  (T : RealChartSpace k × RealChartSpace b → K →L[ℝ] H) (hT : ContDiffOn ℝ ∞ T D)
  (ht : ∀ x ∈ D, Function.Surjective (fderiv ℝ (fun q => T (q,x.2)) x.1))

private abbrev BigRaw (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] (k : ℕ) :=
  RealChartSpace (finrank ℝ (RealChartSpace k × GaugeCoordinates K))

private def graphInputs (z : BigRaw K k × RealChartSpace b) :
    (RealChartSpace k × RealChartSpace b) × Gauge (K := K) :=
  let a := (combinedRawEquiv (K := K) k).symm z.1
  ((a.1,z.2),gaugeReadout a.2)

private theorem graphInputs_smooth : ContDiff ℝ ∞ (graphInputs (K := K) (k := k) (b := b)) := by
  let e := (combinedRawEquiv (K := K) k).symm
  have ha : ContDiff ℝ ∞ (fun z : BigRaw K k × RealChartSpace b => e z.1) :=
    e.contDiff.comp contDiff_fst
  exact (ha.fst.prodMk contDiff_snd).prodMk ((gaugeReadout (K := K)).contDiff.comp ha.snd)

private def graphDomain : Set (BigRaw K k × RealChartSpace b) :=
  {z | (graphInputs z).1 ∈ D ∧ (graphInputs (K := K) z).2.IsInvertible}

private def graphReadout (z : BigRaw K k × RealChartSpace b) :=
  graphCoordinates W j (liftedKernelGraphFrame (T (graphInputs z).1) (graphInputs (K := K) z).2)

include hD in
private theorem graphDomain_open : IsOpen (graphDomain (K := K) D) :=
  (hD.preimage (graphInputs_smooth (K := K)).continuous.fst).inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (graphInputs_smooth (K := K)).continuous.snd)

include hT in
private theorem graphReadout_smooth : ContDiffOn ℝ ∞ (graphReadout W j T) (graphDomain (K := K) D) := by
  have ha := graphInputs_smooth (K := K) (k := k) (b := b)
  have hread := hT.comp ha.fst.contDiffOn (fun z (hz : z ∈ graphDomain (K := K) D) => hz.1)
  let g := fun z : BigRaw K k × RealChartSpace b => (graphInputs z).2
  have hg : ContDiffOn ℝ ∞ g (graphDomain (K := K) D) := ha.snd.contDiffOn
  have hprod := (joinKernelFrame (K := K) (Y := H)).contDiff.comp_contDiffOn
    (hg.prodMk (hread.clm_comp hg))
  exact (graphCoordinates W j).contDiff.comp_contDiffOn hprod

include hD hT ht in
private theorem graphReadout_submersive (z : BigRaw K k × RealChartSpace b) (hz : z ∈ graphDomain (K := K) D) :
    Function.Surjective ((fderiv ℝ (graphReadout W j T) z).comp
      (ContinuousLinearMap.inl ℝ (BigRaw K k) (RealChartSpace b))) := by
  let e := (combinedRawEquiv (K := K) k).symm.trans
    ((ContinuousLinearEquiv.refl ℝ (RealChartSpace k)).prodCongr (gaugeReadout (K := K)))
  let a := e z.1
  let f := fun q : RealChartSpace k => T (q,z.2)
  let L := fun w : RealChartSpace k × Gauge (K := K) => liftedKernelGraphFrame (f w.1) w.2
  have hbase : (a.1,z.2) ∈ D := hz.1
  have hi : HasFDerivAt (fun q : RealChartSpace k => (q,z.2))
      (ContinuousLinearMap.inl ℝ (RealChartSpace k) (RealChartSpace b)) a.1 :=
    (hasFDerivAt_id a.1).prodMk (hasFDerivAt_const z.2 a.1)
  have hd : DifferentiableAt ℝ f a.1 :=
    (((hT.contDiffAt (hD.mem_nhds hbase)).differentiableAt (by simp)).hasFDerivAt.comp a.1 hi).differentiableAt
  have hs : Function.Surjective (fderiv ℝ L a) :=
    liftedKernelGraphFrame_parameter_submersion f a.1 hd (ht _ hbase) a.2 hz.2
  have hL : DifferentiableAt ℝ L a := by
    have h₁ := hd.comp a differentiableAt_fst
    exact (joinKernelFrame (K := K) (Y := H)).differentiableAt.comp a
      (differentiableAt_snd.prodMk (h₁.clm_comp differentiableAt_snd))
  have hF := ((graphReadout_smooth W j D T hT).contDiffAt ((graphDomain_open D hD).mem_nhds hz)).differentiableAt (by simp)
  have hinc : HasFDerivAt (fun q : BigRaw K k => (q,z.2))
      (ContinuousLinearMap.inl ℝ (BigRaw K k) (RealChartSpace b)) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hleft := hF.hasFDerivAt.comp z.1 hinc
  have hright := (graphCoordinates W j).hasFDerivAt.comp z.1 (hL.hasFDerivAt.comp z.1 e.hasFDerivAt)
  have hh := hleft.unique hright
  rw [hh]
  exact (graphCoordinates W j).surjective.comp (hs.comp e.surjective)

private theorem graphInputs_at (q : RealChartSpace k) (g : GaugeCoordinates K) (b₀ : RealChartSpace b) :
    graphInputs ((combinedRawEquiv (K := K) k (q,g)),b₀) = ((q,b₀),gaugeReadout g) := by
  simp only [graphInputs,ContinuousLinearEquiv.symm_apply_apply]

private theorem graphReadout_at (q : RealChartSpace k) (g : GaugeCoordinates K) (b₀ : RealChartSpace b) :
    (cubicKernelCoordinatesEquiv _).symm
        (graphReadout W j T ((combinedRawEquiv (K := K) k (q,g)),b₀)) =
      (unshearedSchurFrame W j (T (q,b₀))).comp (gaugeReadout g).toLinearMap := by
  simp only [graphReadout,graphInputs_at]
  change (cubicKernelCoordinatesEquiv _).symm (cubicKernelCoordinatesEquiv _
    (j.toLinearMap.comp (liftedKernelGraphFrame (T (q,b₀)) (gaugeReadout g)).toLinearMap)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

include hD hT ht in
/-- At almost every original raw parameter, a single tuple in any
later-selected immersed family escapes the simultaneous marked Schur
failure. The only parameter derivative used is that of the true kernel
graph readout. The auxiliary square-dimensional basis change has been
removed from both the hypotheses and the conclusion. -/
theorem ae_original_marked_kernelGraph_schur {G r J d : ℕ}
    (hsym : ∀ w : W, ∀ x y : X, (w : LinearMap.BilinForm ℝ X) x y = (w : LinearMap.BilinForm ℝ X) y x)
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (schurDoubleStressKernel W v w) ≤ J)
    (hcost : G*finrank ℝ X+b < G*d+G*(finrank ℝ P-(J+G*r+1))) :
    ∀ᵐ q : RealChartSpace k, ∀ (V : Set (Fin G → RealChartSpace d))
      (φ : (Fin G → RealChartSpace d) → (Fin G → CubicKernelCoordinates X)) (z : Fin G → RealChartSpace d),
      IsOpen V → z ∈ V → ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
      ∃ y ∈ V, ∀ a : RealChartSpace b, (q,a) ∈ D →
        ¬ orderedSchurFailureTuple W P r (unshearedSchurFrame W j (T (q,a)))
          (fun i => (cubicKernelCoordinatesEquiv X).symm (φ y i)) := by
  let e := combinedRawEquiv (K := K) k
  have h := ae_markedSchurFailure_avoids_immersed W P hsym hW hn hdouble
    (graphDomain (K := K) D) (graphDomain_open D hD) (graphReadout W j T)
    (graphReadout_smooth W j D T hT) (graphReadout_submersive W j D hD T hT ht) hcost
  let μ : Measure (RealChartSpace k × GaugeCoordinates K) :=
    (volume : Measure (RealChartSpace k)).prod volume
  haveI : (Measure.map e μ).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have he : QuasiMeasurePreserving e μ volume :=
    ⟨e.continuous.measurable,absolutelyContinuous_of_isAddLeftInvariant
      (Measure.map e μ) volume (NeZero.ne _)⟩
  have hGL : IsOpen {g : GaugeCoordinates K | (gaugeReadout g).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (gaugeReadout (K := K)).continuous
  have hne : ({g : GaugeCoordinates K | (gaugeReadout g).IsInvertible} : Set _).Nonempty := by
    refine ⟨(gaugeReadout (K := K)).symm (ContinuousLinearMap.id ℝ K),?_⟩
    change (gaugeReadout ((gaugeReadout (K := K)).symm (ContinuousLinearMap.id ℝ K))).IsInvertible
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (he.ae h)] with q hq
  obtain ⟨g,hg,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hGL.measure_pos volume hne).ne' (ae_restrict_of_ae hq)
  obtain ⟨c,hc⟩ := (show (gaugeReadout g).IsInvertible from hg)
  intro V φ z hV hz hφ hi
  obtain ⟨y,hy,hmiss⟩ := hgood V φ z hV hz hφ hi
  refine ⟨y,hy,?_⟩
  intro a ha bad
  have hd : (e (q,g),a) ∈ graphDomain (K := K) D := by
    change (graphInputs (K := K) (e (q,g),a)).1 ∈ D ∧ (graphInputs (K := K) (e (q,g),a)).2.IsInvertible
    rw [graphInputs_at]
    exact ⟨ha,hg⟩
  apply hmiss a hd
  rw [graphReadout_at,← hc]
  exact orderedSchurFailureTuple_reindex W P _ _ c.toLinearEquiv.symm bad

end Graph

end CriticalEmbedding.SignedPencils.P03
