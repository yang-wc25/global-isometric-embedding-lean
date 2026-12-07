import CriticalEmbedding.SignedPencils.P03.MovingSchurFrameAtlas
import GlobalEmbedding.Paper.SupportedKernelParametrization

/-! # Election for the measured kernel in moving material coordinates

The mark changes the material forms and the tested angular plane. The
raw readout is the actual kernel graph, expressed in a fixed splitting
of its source. Appending an invertible basis change makes the ordered
frame derivative onto. Fubini removes that basis change after all marks
and all later-selected immersed patches have been treated.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set MeasureTheory GlobalEmbedding.Paper
open scoped ContDiff

section Readout

variable {K H Z S : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {p : ℕ} (j : K × H ≃L[ℝ] Z)

private abbrev GaugeSpace (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] :=
  RealChartSpace (finrank ℝ (K →L[ℝ] K))

private def gaugeIso : GaugeSpace K ≃L[ℝ] (K →L[ℝ] K) :=
  (finBasis ℝ (K →L[ℝ] K)).equivFun.toContinuousLinearEquiv.symm

private def rawIso (p : ℕ) : (RealChartSpace p × GaugeSpace K) ≃L[ℝ]
    RealChartSpace (finrank ℝ (RealChartSpace p × GaugeSpace K)) :=
  (finBasis ℝ _).equivFun.toContinuousLinearEquiv

private abbrev RawWithGauge (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K] (p : ℕ) :=
  RealChartSpace (finrank ℝ (RealChartSpace p × GaugeSpace K))

private def decode : RawWithGauge K p ≃L[ℝ] (RealChartSpace p × (K →L[ℝ] K)) :=
  (rawIso (K := K) p).symm.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr (gaugeIso (K := K)))

private def frameIso :
    (K →L[ℝ] (K × H)) ≃L[ℝ] CubicKernelCoordinates (K →ₗ[ℝ] Z) :=
  (LinearMap.toContinuousLinearMap.symm.trans (((LinearEquiv.refl ℝ K).arrowCongr j.toLinearEquiv).trans
    (cubicKernelCoordinatesEquiv _))).toContinuousLinearEquiv

def originalGraphFrame (T : K →L[ℝ] H) : K →ₗ[ℝ] Z :=
  j.toLinearMap.comp ((ContinuousLinearMap.id ℝ K).prod T).toLinearMap

variable (D : Set (RealChartSpace p × S)) (hD : IsOpen D) (T : RealChartSpace p × S → K →L[ℝ] H)
  (hT : ContDiffOn ℝ ∞ T D)
  (hsub : ∀ x ∈ D, Function.Surjective (fderiv ℝ (fun q => T (q,x.2)) x.1))

private def data (w : RawWithGauge K p × S) : (RealChartSpace p × S) × (K →L[ℝ] K) :=
  (((decode (K := K) w.1).1,w.2),(decode w.1).2)

private theorem data_smooth : ContDiff ℝ ∞ (data (K := K) (S := S) (p := p)) := by
  have h : ContDiff ℝ ∞ (fun x : RawWithGauge K p × S => decode x.1) :=
    (decode (K := K) (p := p)).contDiff.comp contDiff_fst
  exact (h.fst.prodMk contDiff_snd).prodMk h.snd

private def liftDomain : Set (RawWithGauge K p × S) :=
  {w | (data (K := K) w).1 ∈ D ∧ (data (K := K) w).2.IsInvertible}

private def orderedReadout (w : RawWithGauge K p × S) :=
  frameIso j (liftedKernelGraphFrame (T (data (K := K) w).1) (data (K := K) w).2)

include hD in
private theorem liftDomain_open : IsOpen (liftDomain (K := K) D) :=
  (hD.preimage (data_smooth (K := K)).continuous.fst).inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (data_smooth (K := K)).continuous.snd)

include hT in
private theorem orderedReadout_smooth : ContDiffOn ℝ ∞ (orderedReadout j T) (liftDomain (K := K) D) := by
  let V := liftDomain (K := K) D
  have h := data_smooth (K := K) (S := S) (p := p)
  have ht := hT.comp h.fst.contDiffOn (fun w (hw : w ∈ V) => hw.1)
  have hg := h.snd.contDiffOn (s := V)
  exact (frameIso j).contDiff.comp_contDiffOn
    ((joinKernelFrame (K := K) (Y := H)).contDiff.comp_contDiffOn (hg.prodMk (ht.clm_comp hg)))

include hD hT hsub in
private theorem orderedReadout_fixed_mark_onto (w : RawWithGauge K p × S) (hw : w ∈ liftDomain (K := K) D) :
    Function.Surjective (fderiv ℝ (fun z => orderedReadout j T (z,w.2)) w.1) := by
  let c := decode (K := K) (p := p)
  let a := c w.1
  let f := fun q : RealChartSpace p => T (q,w.2)
  let L := fun v : RealChartSpace p × (K →L[ℝ] K) => liftedKernelGraphFrame (f v.1) v.2
  have ha : (a.1,w.2) ∈ D := hw.1
  have hi : HasFDerivAt (fun q : RealChartSpace p => (q,w.2))
      (ContinuousLinearMap.inl ℝ (RealChartSpace p) S) a.1 :=
    (hasFDerivAt_id a.1).prodMk (hasFDerivAt_const w.2 a.1)
  have hf : DifferentiableAt ℝ f a.1 :=
    (((hT.contDiffAt (hD.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt.comp a.1 hi).differentiableAt
  have hl : DifferentiableAt ℝ L a := (joinKernelFrame (K := K) (Y := H)).differentiableAt.comp a
    (differentiableAt_snd.prodMk ((hf.comp a differentiableAt_fst).clm_comp differentiableAt_snd))
  have hs : Function.Surjective (fderiv ℝ L a) :=
    liftedKernelGraphFrame_parameter_submersion f a.1 hf (hsub _ ha) a.2 hw.2
  have h := (frameIso j).hasFDerivAt.comp w.1 (hl.hasFDerivAt.comp w.1 c.hasFDerivAt)
  change Function.Surjective (fderiv ℝ (frameIso j ∘ L ∘ c) w.1)
  rw [h.fderiv]
  exact (frameIso j).surjective.comp (hs.comp c.surjective)

private theorem data_at (q : RealChartSpace p) (g : GaugeSpace K) (s : S) :
    data (rawIso (K := K) p (q,g),s) = ((q,s),gaugeIso g) := by
  simp only [data,decode,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.prodCongr_apply,ContinuousLinearEquiv.refl_apply]

private theorem orderedReadout_at (q : RealChartSpace p) (g : GaugeSpace K) (s : S) :
    (cubicKernelCoordinatesEquiv _).symm (orderedReadout j T (rawIso (K := K) p (q,g),s)) =
      (originalGraphFrame j (T (q,s))).comp (gaugeIso g).toLinearMap := by
  simp only [orderedReadout,data_at]
  change (cubicKernelCoordinatesEquiv _).symm (cubicKernelCoordinatesEquiv _
    (j.toLinearMap.comp (liftedKernelGraphFrame (T (q,s)) (gaugeIso g)).toLinearMap)) = _
  rw [LinearEquiv.symm_apply_apply] <;> rfl

end Readout

section Election

variable {K H Z S X Y : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {p G r J d : ℕ} (j : K × H ≃L[ℝ] Z)
  (M : S → MaterialCubicOperator Z X) (τ : S → Y →L[ℝ] X)
  (O : Set S) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O) (hτ : ContDiffOn ℝ ∞ τ O)
  (hZ : finrank ℝ Z = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
  (D : Set (RealChartSpace p × S)) (hD : IsOpen D) (T : RealChartSpace p × S → K →L[ℝ] H)
  (hT : ContDiffOn ℝ ∞ T D) (hsub : ∀ x ∈ D, Function.Surjective (fderiv ℝ (fun q => T (q,x.2)) x.1))

include hO hM hτ hZ hn hD hT hsub in
/-- The original marked kernel graph meets no full-dimensional immersed
family of eligible Schur failures for almost every raw parameter,
simultaneously for all marks. -/
theorem ae_movingSchur_original_kernelGraph
    (hcost : finrank ℝ S+G*finrank ℝ X < G*d+G*(finrank ℝ Y-(J+G*r+1))) :
    ∀ᵐ q : RealChartSpace p, ∀ (V : Set (Fin G → RealChartSpace d))
      (φ : (Fin G → RealChartSpace d) → Fin G → CubicKernelCoordinates X) (z : Fin G → RealChartSpace d),
      IsOpen V → z ∈ V → ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
      ∃ w ∈ V, ∀ s ∈ O, (q,s) ∈ D → ¬ movingSchurFailureTuple M τ r J s
        (originalGraphFrame j (T (q,s))) (fun i => (cubicKernelCoordinatesEquiv X).symm (φ w i)) := by
  let e := rawIso (K := K) p
  have hall := ae_movingMaterialSchur_same_mark M τ O hO hM hτ hZ hn (liftDomain (K := K) D)
    (liftDomain_open D hD) (orderedReadout j T) (orderedReadout_smooth j D T hT)
    (orderedReadout_fixed_mark_onto j D hD T hT hsub) hcost
  let μ : Measure (RealChartSpace p × GaugeSpace K) := (volume : Measure (RealChartSpace p)).prod volume
  have he : QuasiMeasurePreserving e μ volume :=
    ⟨e.continuous.measurable,absolutelyContinuous_of_isAddLeftInvariant (Measure.map e μ) volume (NeZero.ne _)⟩
  have hopen : IsOpen {g : GaugeSpace K | (gaugeIso g).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (gaugeIso (K := K)).continuous
  have hne : ({g : GaugeSpace K | (gaugeIso g).IsInvertible} : Set _).Nonempty := by
    refine ⟨(gaugeIso (K := K)).symm (ContinuousLinearMap.id ℝ K),?_⟩
    change (gaugeIso ((gaugeIso (K := K)).symm (ContinuousLinearMap.id ℝ K))).IsInvertible
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (he.ae hall)] with q hq
  obtain ⟨g,hg,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hopen.measure_pos volume hne).ne' (ae_restrict_of_ae hq)
  obtain ⟨c,hc⟩ := (show (gaugeIso g).IsInvertible from hg)
  intro V φ z hV hz hφ hi
  obtain ⟨w,hw,hmiss⟩ := hgood V φ z hV hz hφ hi
  refine ⟨w,hw,?_⟩
  intro s hs hD' bad
  have hDom : (e (q,g),s) ∈ liftDomain (K := K) D := by
    change (data (K := K) (e (q,g),s)).1 ∈ D ∧ (data (K := K) (e (q,g),s)).2.IsInvertible
    rw [data_at]
    exact ⟨hD',hg⟩
  apply hmiss s hs hDom
  rw [orderedReadout_at,← hc]
  rcases bad with ⟨hm,ht,hy,hJ,hbad⟩
  refine ⟨hm,ht,hy,hJ,?_⟩
  exact orderedSchurFailureTuple_reindex _ _ _ _ c.toLinearEquiv.symm hbad

end Election

section Measured

variable {S Z V X Y A : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {p G r J d : ℕ} (B : Z →L[ℝ] V) (hB : Function.Surjective B)

/-- On the true supported-kernel chart, the required ordered frame is
precisely the original kernel parametrization. -/
theorem originalGraphFrame_supported (C : Z →L[ℝ] V) :
    originalGraphFrame (supportedRankKernelCoordinates B) (supportedRankKernelGraph B hB C) =
      (supportedKernelParametrization B hB C).toLinearMap := by
  ext1 x
  exact supportedRankKernelCoordinates_apply B x (supportedRankKernelGraph B hB C x)

/-- Apply the two-reading submersion of the measured reference spray.
The first component is the graph of the original compression and the
second is its actual additional readout. Surjectivity of their joint raw
derivative supplies the kernel graph derivative internally. -/
theorem ae_measured_movingSchur_kernel_frames
    (M : S → MaterialCubicOperator Z X) (τ : S → Y →L[ℝ] X)
    (O : Set S) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O) (hτ : ContDiffOn ℝ ∞ τ O)
    (hZ : finrank ℝ Z = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
    (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
    (C : RealChartSpace p × S → Z →L[ℝ] V) (second : RealChartSpace p × S → A)
    (hΨ : ContDiffOn ℝ ∞ (fun x => (supportedRankKernelGraph B hB (C x),second x)) D)
    (hraw : ∀ x ∈ D, let Ψ := fun q : RealChartSpace p => (supportedRankKernelGraph B hB (C (q,x.2)),second (q,x.2))
      HasFDerivAt Ψ (fderiv ℝ Ψ x.1) x.1 ∧ Function.Surjective (fderiv ℝ Ψ x.1))
    (hcost : finrank ℝ S+G*finrank ℝ X < G*d+G*(finrank ℝ Y-(J+G*r+1))) :
    ∀ᵐ q : RealChartSpace p, ∀ (U : Set (Fin G → RealChartSpace d))
      (φ : (Fin G → RealChartSpace d) → Fin G → CubicKernelCoordinates X) (z : Fin G → RealChartSpace d),
      IsOpen U → z ∈ U → ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
      ∃ w ∈ U, ∀ s ∈ O, (q,s) ∈ D → ¬ movingSchurFailureTuple M τ r J s
        (supportedKernelParametrization B hB (C (q,s))).toLinearMap
        (fun i => (cubicKernelCoordinatesEquiv X).symm (φ w i)) := by
  let T := fun x => supportedRankKernelGraph B hB (C x)
  have hT : ContDiffOn ℝ ∞ T D := hΨ.fst
  have ht (x : RealChartSpace p × S) (hx : x ∈ D) :
      Function.Surjective (fderiv ℝ (fun q => T (q,x.2)) x.1) := by
    let f := fun q : RealChartSpace p => (T (q,x.2),second (q,x.2))
    have hf : HasFDerivAt f (fderiv ℝ f x.1) x.1 := (hraw x hx).1
    let π := ContinuousLinearMap.fst ℝ (B.ker →L[ℝ] B.kerᗮ) A
    have h := π.hasFDerivAt.comp x.1 hf
    change Function.Surjective (fderiv ℝ (π ∘ f) x.1)
    rw [h.fderiv]
    intro y
    obtain ⟨v,hv⟩ := (hraw x hx).2 (y,0)
    exact ⟨v,congrArg Prod.fst hv⟩
  have h := ae_movingSchur_original_kernelGraph (supportedRankKernelCoordinates B) M τ O hO hM hτ hZ hn
    D hD T hT ht hcost
  simpa only [T,originalGraphFrame_supported] using h

end Measured

end CriticalEmbedding.SignedPencils.P03
