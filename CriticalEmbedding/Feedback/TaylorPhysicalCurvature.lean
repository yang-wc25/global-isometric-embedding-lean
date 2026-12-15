import CriticalEmbedding.Feedback.TaylorNormalCurvature

/-!
# The physical chart at a negative Taylor direction

The native reference has the same derivatives as its translation by
the value at the chart center. Recover the physical array at the exact
point of the original metric test. In the attained state the signed
residual uses the unsmoothed position and the array uses the paired,
smoothed position from the same transfer.
-/

noncomputable section
open Set Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

universe u w
variable {n : ℕ} {M : Type u} {idx : Type w} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {a : ℝ // 0 < a}

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Only a constant translation separates the two chart functions.
This comparison uses no injectivity of the differential. -/
theorem physical_second_form_at_site (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M)
    (i : idx) (z : X) (seen : z ∈ site.obs i) :
    let e := site.atlas.chart i
    let d := site.chart i
    let c := site.center i
    let s := site.scale
    let y := c + (s:ℝ) • z
    let f := site.reference ∘ (e.symm : X → M)
    let placed := site.G ∘ (d.symm : X → M)
    let centered := nativePosition f c s
    let offset := (s:ℝ)⁻¹ • f c
    y ∈ tsupport (site.atlas.cutoff i) ∧ d.symm z = e.symm y ∧
      centered = (fun t ↦ placed t - offset) ∧
      fderiv ℝ centered = fderiv ℝ placed ∧
      fderiv ℝ (fderiv ℝ centered) = fderiv ℝ (fderiv ℝ placed) ∧
      nativeSecondFormArray placed z = (s:ℝ) • chartSecondFormArray site.reference e y := by
  intro e d c s y f placed centered offset
  have support : y ∈ tsupport (site.atlas.cutoff i) := by
    change z ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff i) c s) at seen
    rwa [nativeOuterCutoff_tsupport] at seen
  have same : centered = (fun t ↦ placed t - offset) := by
    funext t
    exact smul_sub ((s:ℝ)⁻¹) (f (c + (s:ℝ) • t)) (f c)
  have first : fderiv ℝ centered = fderiv ℝ placed := by
    rw [same]
    funext t
    exact fderiv_sub_const offset
  have second : fderiv ℝ (fderiv ℝ centered) = fderiv ℝ (fderiv ℝ placed) :=
    congrArg (fun g : X → X →L[ℝ] CriticalEmbedding.E (criticalDim n) ↦ fderiv ℝ g) first
  have array : nativeSecondFormArray centered z = nativeSecondFormArray placed z := by
    unfold nativeSecondFormArray
    rw [first]
  exact ⟨support,rfl,same,first,second,array.symm.trans
    (nativeSecondFormArray_eq_scaled site.reference site.smooth e (site.atlas.smoothChart i)
      c s z (site.atlas.supportCutoff i support))⟩

variable [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- The chart radius occurs once in each physical curvature test. -/
theorem NegativeTaylorLayer.physical_curvature {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M}
    {depth N : ℕ} {family : Fin depth → PhysicalBand n M} {weights : Fin depth → ℝ}
    {k : Fin depth} {l : Fin (family k).normals} {i : idx} {z v : X}
    {B fee : ℝ} {width : Pos}
    (negative : NegativeTaylorLayer site family weights k l (B*‖v‖^2) (site.chart i) z v)
    (seen : z ∈ site.obs i) (pos : 0 < B*‖v‖^2)
    (books : ∀ j, Nonempty (LocalNormals S site (family j) N width fee))
    (book : LocalNormals S site (family k) N width fee) :
    let e := site.atlas.chart i
    let y := site.center i + (site.scale:ℝ) • z
    let x := e.symm y
    let H := chartSecondFormArray site.reference e y
    y ∈ tsupport (site.atlas.cutoff i) ∧ (site.chart i).symm z = x ∧
      x ∈ (site.chart (book.owner l)).symm '' (book.chart l).support ∧
      0 < fee ∧
      site.δ*|site.slope|*((B*‖v‖^2)/8) < fee*(site.scale:ℝ)*‖H v v‖ ∧
      site.δ*|site.slope|*(B/8) < fee*(site.scale:ℝ)*‖H‖ := by
  intro e y x H
  obtain ⟨support,point,_,_,_,shape⟩ := physical_second_form_at_site site i z seen
  obtain ⟨room,_,fp,direction⟩ := negative.curvature seen pos books book
  have whole := (negative.curvature_array seen pos books book).2
  refine ⟨support,point,point ▸ room,fp,?_,?_⟩
  · rw [shape,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      norm_smul,Real.norm_eq_abs,abs_of_pos site.scale.property,← mul_assoc] at direction
    exact direction
  rw [shape,norm_smul,Real.norm_eq_abs,abs_of_pos site.scale.property,← mul_assoc] at whole
  exact whole

private theorem long_physical_read (ag : BufferedScalarAtlas idx n M)
    (g : Reference.Draft.Metric n M) (Fn : M → CriticalEmbedding.E (criticalDim n))
    (c : idx → X) (s : Pos) {μ h L : ℝ} (hp : 0 < h) (mp : 0 < μ)
    (i : idx) (z v : X) (seen : z ∈ ag.observationSet c s i)
    (low : chartTensorField (ag.nativeCharts c s i)
      (originalTransferDemand g Fn ((s:ℝ)*μ) h).val z v v < -(L/2)) :
    let e := ag.chart i
    let y := c i + (s:ℝ) • z
    let u := inverseChartTangent e y v
    originalResidual g Fn (e.symm y) u u < -(μ^2*h*(L/2)) := by
  intro e y u
  have target := nativeOuterCutoff_support_in_chart (ag.supportCutoff i) (c i) s seen
  change h⁻¹ * chartHistoryTensor g ((s:ℝ)*μ) Fn (ag.nativeCharts c s i) z v v < -(L/2) at low
  rw [physicalMultiplier_nativeHistory g Fn μ (ag.chart i) (ag.smoothChart i) (c i) s target] at low
  change h⁻¹ * ((μ^2)⁻¹ * originalResidual g Fn (e.symm y) u u) < -(L/2) at low
  rw [← mul_assoc,← mul_inv_rev,← div_eq_inv_mul] at low
  exact ((div_lt_iff₀ (mul_pos (sq_pos_of_pos mp) hp)).mp low).trans_eq (by ring)

/-- At the original failed state the metric error is signed on the old
installed map, while the curvature is measured on the first component
of that very smoothing pair. The family and its prices precede the
direction and the layer selection. -/
theorem paired_taylor_curvature (ag : BufferedScalarAtlas idx n M)
    (windows : MixedPriceGeometry ag) (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (block : TransferBlock) (g : Reference.Draft.Metric n M)
    (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (stage m : ℕ)
    (β : ℝ) (bn : 0 ≤ β) (fine : 2*β ≤ blockExponent stage/4096)
    (ε : Pos) (cost : NativeGridSeedCosts)
    (p : PhysicalIterationState (n:=n) (M:=M))
    (phase : idx → (ℕ ⊕ ℕ) → X → ℝ) (wave : idx → (ℕ ⊕ ℕ) → ℝ) :
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let σ := (s:ℝ)*μ
    let Fn := installedPosition Fstar p.position σ
    let Din := originalTransferDemand g Fn σ p.amplitude
    let pair := smoothedCorrectionPair block.grade (p.width*p.amplitude^block.ε)
      atlas.part atlas.chart atlas.cutoff p.position Din
    let ref := installedPosition Fstar pair.1 σ
    let site := physicalMixedSite ag windows c s hs block g Fstar smooth μ positive unit
      stage β bn fine p phase wave
    let depth := (refinement_depth stage).choose
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let width : Pos := ⟨Real.sqrt (p.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
    let weights := fun j : Fin depth ↦ (p.amplitude^(blockExponent stage/4096))^j.val
    let fee := ((cost.mean 0).coefficient:ℝ)/2
    let B := (demandValueAllowance ag stage ε:ℝ)*p.amplitude^(9/8:ℝ)
    ∀ family : Fin depth → PhysicalBand n M,
      (∀ j, Nonempty (LocalNormals S site (family j) (N+2) width fee)) →
      ∀ (i : idx) (z v : X), z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius →
        let d := site.chart i
        let L := B*‖v‖^2
        SamePointTaylorSign g Fn σ p.amplitude pair.2 d z v L →
        quarticPacketComponent d v v pair.2.val z < -L →
        ∀ (k : Fin depth) (l : Fin (family k).normals)
          (book : LocalNormals S site (family k) (N+2) width fee),
          NegativeTaylorLayer site family weights k l L d z v →
          let e := ag.chart i
          let y := c i + (s:ℝ) • z
          let x := e.symm y
          let u := inverseChartTangent e y v
          let H := chartSecondFormArray ref e y
          let δ := p.amplitude^(blockExponent stage+2*β)
          y ∈ tsupport (ag.cutoff i) ∧ d.symm z = x ∧
            x ∈ (site.chart (book.owner l)).symm '' (book.chart l).support ∧
            originalResidual g Fn x u u < -(μ^2*p.amplitude*(L/2)) ∧
            0 < fee ∧ δ*μ*(L/8) < fee*(s:ℝ)*‖H v v‖ ∧
              δ*μ*(B/8) < fee*(s:ℝ)*‖H‖ := by
  intro atlas σ Fn Din pair ref site depth N width weights fee B family books i z v inside d L
    sign down k l book negative e y x u H δ
  have seen := ag.native_window_subset_cutoff c s hs i (subset_closure inside)
  have long := sign.2.2.resolve_left (fun short ↦
    (not_lt_of_ge ((neg_lt_zero.mpr sign.1).le.trans sign.1.le)) (short.1.trans down))
  have old := long_physical_read ag g Fn c s (L:=L) p.positive positive i z v seen long.2.1
  obtain ⟨support,point,room,paid,direction,whole⟩ :=
    NegativeTaylorLayer.physical_curvature (B:=B) negative seen sign.1 books book
  have slope : |site.slope| = μ := abs_of_pos positive
  rw [slope] at direction whole
  exact ⟨support,point,room,old,paid,direction,whole⟩

#print axioms physical_second_form_at_site
#print axioms NegativeTaylorLayer.physical_curvature
#print axioms paired_taylor_curvature

end CriticalEmbedding.Feedback.PhysicalBand
end
