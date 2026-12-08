import CriticalEmbedding.Coefficients.NativeSmoothedShapeJets
import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers

/-!
# Actual terminal shape sampling at every closed observation

The normalized-row estimate is reused on a neighborhood of each sample.
A fixed linear reconstruction retains the physical stress coordinates and
both the row and its spatial derivative. The low-position radius is chosen
before every smoothing order; the higher derivative price may depend on
that order.

The final consumer preserves the given low-class book, the actual reference,
the current state and the demand used by its smoothed correction. The
performed-history consumer supplies the old-map and normal-column entries
from the same applied last waveform. No reached-state sampling cover or
unconditional reference construction is assumed to have been completed here.
-/

noncomputable section

open Set Filter Function Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Installation.TerminalSampledShape

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q : ℕ}


/-- The public normalized-row price is used on a neighborhood of the
actual sample. Only this auxiliary neighborhood depends on the sample;
the row price is fixed first, including for closed observation boundaries. -/
private theorem native_comparison_synthesis_one_jet
    (B a R : ℝ) (ha : 0<a) :
    ∃ K>0, ∀ (f fbar : Eu n → Eu (criticalDim n)) (μ ρ : ℝ),
      0<μ → μ≤1 → 0≤ρ → ρ≤1 → ρ≤a/6 →
      ∀ (O : Set (Eu n)), IsOpen O →
      let u := μ⁻¹ • (fbar-f)
      ContDiffOn ℝ 3 f O → ContDiffOn ℝ 3 u O →
      ∀ (ν : Fin q → Eu n → Eu (criticalDim n)),
      (∀ i,ContDiffOn ℝ 1 (ν i) O) →
      (∀ i y,y∈O → ν i y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈O, fderiv ℝ f x∈firstJets B a →
      ‖ShapeResponse.rawHessian f x‖≤R → ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R →
      ‖fderiv ℝ u x‖≤ρ → ‖ShapeResponse.rawHessian u x‖≤ρ →
      ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖≤ρ →
      (∀ i,‖ν i x‖≤R ∧ ‖fderiv ℝ (ν i) x‖≤R) →
      let moved := fun i => ShapeResponse.transportedColumn f u μ (ν i)
      let difference := fun y => normalRowSynthesis μ fbar moved y-normalRowSynthesis μ f ν y
      ∀ v : Eu q, ‖v‖≤1 →
        DifferentiableAt ℝ (fun y => difference y v) x ∧
        ‖difference x v‖≤K*ρ ∧ ‖fderiv ℝ (fun y => difference y v) x‖≤K*ρ := by
  classical
  let Rp : ℝ := max R 1 + 1
  have strict : R < Rp := by
    dsimp only [Rp]
    linarith [le_max_left R (1 : ℝ)]
  obtain ⟨K,hK,price⟩ :=
    CriticalEmbedding.Coefficients.ReachedShape.normalized_rows_first_price (n := n) q B a Rp ha
  refine ⟨K,hK,?_⟩
  intro f fbar μ ρ hμ hμ1 hρ hρ1 hρa O openO u rf ru ν smooth normal x hx
    first second third du ddu dddu bound moved difference v hv
  have nearCols : ∀ᶠ z in 𝓝 x, ∀ i : Fin q,
      ‖ν i z‖ < Rp ∧ ‖fderiv ℝ (ν i) z‖ < Rp := by
    apply Filter.eventually_all.2
    intro i
    have cv : ContinuousAt (ν i) x := (smooth i).continuousOn.continuousAt (openO.mem_nhds hx)
    have cd : ContinuousAt (fderiv ℝ (ν i)) x :=
      ((smooth i).continuousOn_fderiv_of_isOpen openO le_rfl).continuousAt (openO.mem_nhds hx)
    exact (cv.norm.tendsto.eventually_lt_const ((bound i).1.trans_lt strict)).and
      (cd.norm.tendsto.eventually_lt_const ((bound i).2.trans_lt strict))
  let good : Set (Eu n) := {z | z ∈ O ∧ ∀ i : Fin q,
    ‖ν i z‖ < Rp ∧ ‖fderiv ℝ (ν i) z‖ < Rp}
  have goodN : good ∈ 𝓝 x := by
    filter_upwards [openO.mem_nhds hx,nearCols] with z hz hb
    exact ⟨hz,hb⟩
  obtain ⟨U,hUg,openU,hxU⟩ := mem_nhds_iff.mp goodN
  have sub : U ⊆ O := fun z hz => (hUg hz).1
  have colsU (i : Fin q) (z) (hz : z ∈ U) :
      DifferentiableAt ℝ (ν i) z ∧ ν i z ∈ firstJetNormal (fderiv ℝ f z) ∧
      ‖ν i z‖ ≤ Rp ∧ ‖fderiv ℝ (ν i) z‖ ≤ Rp :=
    ⟨((smooth i).contDiffAt (openO.mem_nhds (sub hz))).differentiableAt (by simp),
      normal i z (sub hz), ((hUg hz).2 i).1.le, ((hUg hz).2 i).2.le⟩
  have uf := ShapeResponse.raw_jet_norms u x
  have ff := ShapeResponse.raw_jet_norms f x
  have uJet (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) : ‖iteratedFDeriv ℝ k u x‖ ≤ ρ := by
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · simpa only [norm_iteratedFDeriv_one] using du
    · exact uf.1.symm.le.trans ddu
    · exact uf.2.symm.le.trans dddu
  have paid := price f u U openU (rf.mono sub) (ru.mono sub) μ ρ hμ hμ1 hρ hρ1 hρa
    ν colsU x hxU first (ff.1.symm.le.trans (second.trans strict.le))
    (ff.2.symm.le.trans (third.trans strict.le)) uJet v hv
  have update : f + μ • u = fbar := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
    abel
  simpa only [CriticalEmbedding.Coefficients.ReachedShape.rowDifference,update,
    difference,moved,ContinuousLinearMap.sub_apply] using paid

variable {S : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

-- This is the same linear assembly used by physicalMaterialShapeRow.
-- Its fixed operator norm retains the actual stress coordinates.
private def nativePhysicalRowAssembly (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    (Fin q → ShapeOperator.RowForm (Eu n)) →L[ℝ] (S →L[ℝ] Eu q) :=
  (show (Fin q → ShapeOperator.RowForm (Eu n)) →ₗ[ℝ] (S →L[ℝ] Eu q) from
    { toFun := fun rows => (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i => integerFeedbackStressRead j (rows i)),
      map_add' := by
        intro rows other
        ext v i
        change integerFeedbackStressRead j (rows i+other i) v=
          integerFeedbackStressRead j (rows i) v+integerFeedbackStressRead j (other i) v
        rw [map_add,ContinuousLinearMap.add_apply],
      map_smul' := by
        intro a rows
        ext v i
        change integerFeedbackStressRead j (a • rows i) v=a*integerFeedbackStressRead j (rows i) v
        rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] }).toContinuousLinearMap

private theorem nativePhysicalRowAssembly_actual
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (μ : ℝ) (f : Eu n → Eu (criticalDim n))
    (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu q →L[ℝ] Eu q)
    (x : Eu n) :
    nativePhysicalRowAssembly j (fun i => normalizedNormalShapeRow μ f
      (physicalShapeColumns frame strength i) x)=physicalMaterialShapeRow j μ f frame strength x := rfl

private theorem native_normal_synthesis_basis (μ : ℝ) (f : Eu n → Eu (criticalDim n))
    (ν : Fin q → Eu n → Eu (criticalDim n)) (x : Eu n) (i : Fin q) :
    normalRowSynthesis μ f ν x (EuclideanSpace.basisFun (Fin q) ℝ i)=
      normalizedNormalShapeRow μ f (ν i) x := by
  rw [normalRowSynthesis_apply]
  simp

private theorem native_physical_rows_of_synthesis_one_jet
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (μ : ℝ)
    (f fbar : Eu n → Eu (criticalDim n))
    (ν moved : Fin q → Eu n → Eu (criticalDim n)) (x : Eu n) (C : ℝ) (hC : 0≤C)
    (paid : ∀ v : Eu q, ‖v‖≤1 →
      DifferentiableAt ℝ (fun y => (normalRowSynthesis μ fbar moved y-normalRowSynthesis μ f ν y) v) x ∧
      ‖(normalRowSynthesis μ fbar moved x-normalRowSynthesis μ f ν x) v‖≤C ∧
      ‖fderiv ℝ (fun y => (normalRowSynthesis μ fbar moved y-normalRowSynthesis μ f ν y) v) x‖≤C) :
    let old := fun y => nativePhysicalRowAssembly j
      (fun i => normalizedNormalShapeRow μ f (ν i) y)
    let updated := fun y => nativePhysicalRowAssembly j
      (fun i => normalizedNormalShapeRow μ fbar (moved i) y)
    DifferentiableAt ℝ (updated-old) x ∧
      ‖updated x-old x‖≤‖nativePhysicalRowAssembly (q:=q) j‖*C ∧
      ‖fderiv ℝ (updated-old) x‖≤‖nativePhysicalRowAssembly (q:=q) j‖*C := by
  intro old updated
  let H := fun y i => normalizedNormalShapeRow μ fbar (moved i) y-normalizedNormalShapeRow μ f (ν i) y
  have read (i : Fin q) : (fun y => H y i)=fun y =>
      (normalRowSynthesis μ fbar moved y-normalRowSynthesis μ f ν y)
        (EuclideanSpace.basisFun (Fin q) ℝ i) := by
    funext y
    rw [ContinuousLinearMap.sub_apply,native_normal_synthesis_basis,native_normal_synthesis_basis]
  have components (i : Fin q) : DifferentiableAt ℝ (fun y => H y i) x ∧
      ‖H x i‖≤C ∧ ‖fderiv ℝ (fun y => H y i) x‖≤C := by
    have got := paid (EuclideanSpace.basisFun (Fin q) ℝ i) (by simp)
    refine ⟨?_,?_,?_⟩
    · rw [read i]
      exact got.1
    · rw [congrFun (read i) x]
      exact got.2.1
    · rw [read i]
      exact got.2.2
  let DH : Eu n →L[ℝ] (Fin q → ShapeOperator.RowForm (Eu n)) :=
    ContinuousLinearMap.pi fun i => fderiv ℝ (fun y => H y i) x
  have derivative : HasFDerivAt H DH x := hasFDerivAt_pi.mpr fun i => (components i).1.hasFDerivAt
  have values : ‖H x‖≤C := (pi_norm_le_iff_of_nonneg hC).mpr fun i => (components i).2.1
  have derivatives : ‖DH‖≤C := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
    intro v hv
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    change ‖fderiv ℝ (fun y => H y i) x v‖≤C
    have bound := ((fderiv ℝ (fun y => H y i) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (components i).2.2 (norm_nonneg v))
    simpa only [hv,mul_one] using bound
  let A := nativePhysicalRowAssembly (q:=q) j
  have same : updated-old=A ∘ H := by
    funext y
    exact (A.map_sub _ _).symm
  have all := A.hasFDerivAt.comp x derivative
  refine ⟨?_,?_,?_⟩
  · rw [same]
    exact all.differentiableAt
  · change ‖(updated-old) x‖≤_
    rw [same]
    exact (A.le_opNorm (H x)).trans (mul_le_mul_of_nonneg_left values (norm_nonneg A))
  · rw [same,all.fderiv]
    exact (A.opNorm_comp_le DH).trans (mul_le_mul_of_nonneg_left derivatives (norm_nonneg A))

private theorem native_transported_shape_columns
    (f fbar : Eu n → Eu (criticalDim n)) (μ : ℝ) (hμ : μ≠0)
    (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu q →L[ℝ] Eu q) :
    let u := μ⁻¹ • (fbar-f)
    (fun i => ShapeResponse.transportedColumn f u μ (physicalShapeColumns frame strength i))=
      physicalShapeColumns (carrierTransportedFrame f fbar frame) strength := by
  intro u
  have update : f+μ • u=fbar := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ,one_smul]
    abel
  funext i y
  unfold ShapeResponse.transportedColumn
  rw [update]
  rfl

private theorem native_comparison_row_sampling_radius
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (B a R η : ℝ) (ha : 0<a) (hη : 0<η) :
    ∃ δ>0, δ≤1 ∧ δ≤a/6 ∧
      ∀ (f fbar : Eu n → Eu (criticalDim n)) (μ : ℝ), 0<μ → μ≤1 →
      ∀ (O : Set (Eu n)), IsOpen O →
      let u := μ⁻¹ • (fbar-f)
      ContDiffOn ℝ 3 f O → ContDiffOn ℝ 3 u O →
      ∀ (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
        (strength : Eu n → Eu q →L[ℝ] Eu q),
      let ν := physicalShapeColumns frame strength
      (∀ i,ContDiffOn ℝ 1 (ν i) O) →
      (∀ i y,y∈O → ν i y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈O, fderiv ℝ f x∈firstJets B a →
      ‖ShapeResponse.rawHessian f x‖≤R → ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R →
      ‖fderiv ℝ u x‖≤δ → ‖ShapeResponse.rawHessian u x‖≤δ →
      ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖≤δ →
      (∀ i,‖ν i x‖≤R ∧ ‖fderiv ℝ (ν i) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      ‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η := by
  obtain ⟨K,hK,buy⟩ := native_comparison_synthesis_one_jet (n:=n) (q:=q) B a R ha
  let assembly := nativePhysicalRowAssembly (q:=q) j
  let cost := ‖assembly‖*K
  have cn : 0≤cost := mul_nonneg (norm_nonneg _) hK.le
  let δ := min 1 (min (a/6) (η/(2*(cost+1))))
  have hd : 0<δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have dOne : δ≤1 := min_le_left _ _
  have da : δ≤a/6 := (min_le_right _ _).trans (min_le_left _ _)
  have small : cost*δ<η := by
    have cap : δ≤η/(2*(cost+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have paid := (le_div_iff₀ (show 0<2*(cost+1) by positivity)).mp cap
    nlinarith only [paid,hd,cn,hη]
  refine ⟨δ,hd,dOne,da,?_⟩
  intro f fbar μ hμ hμOne O opened u rf ru frame strength ν rν normal x hx first
    oldSecond oldThird smallFirst smallSecond smallThird cols old updated oldReg
  have entries := buy f fbar μ δ hμ hμOne hd.le dOne da O opened rf ru ν rν normal x hx
    first oldSecond oldThird smallFirst smallSecond smallThird cols
  have whole := native_physical_rows_of_synthesis_one_jet j μ f fbar ν
    (fun i => ShapeResponse.transportedColumn f u μ (ν i)) x (K*δ)
    (mul_nonneg hK.le hd.le) entries
  have moved := native_transported_shape_columns f fbar μ hμ.ne' frame strength
  change (fun i => ShapeResponse.transportedColumn f u μ (ν i))=
    physicalShapeColumns (carrierTransportedFrame f fbar frame) strength at moved
  rw [moved] at whole
  change DifferentiableAt ℝ (updated-old) x ∧ ‖updated x-old x‖≤‖assembly‖*(K*δ) ∧
    ‖fderiv ℝ (updated-old) x‖≤‖assembly‖*(K*δ) at whole
  have fee : ‖assembly‖*(K*δ)<η := by simpa only [cost,mul_assoc] using small
  have updatedReg : DifferentiableAt ℝ updated x := by
    simpa only [sub_add_cancel] using whole.1.add oldReg
  refine ⟨whole.2.1.trans_lt fee,?_⟩
  rw [← fderiv_sub updatedReg oldReg]
  exact whole.2.2.trans_lt fee

section Physical

variable {ι M : Type*} [Fintype ι] [TopologicalSpace M]
  [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)


private theorem sampled_displacement_all_orders (A : BufferedScalarAtlas ι n M)
    (t : ℝ) (ht : 0 < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0 ≤ Hu ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (μ b : ℝ), 0 < μ → 0 < b → b ≤ 1 → 2*b ≤ A.radius → ∀ (F W : M → Y)
      (hW : ContMDiff IM IY ∞ W), ‖A.lowPosition c s W hW‖ ≤ ρ →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (i : ι),
      let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D
      let Fbar := installedPosition F pair.1 ((s : ℝ)*μ)
      let f := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
      let fbar := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
      let u := μ⁻¹ • (fbar-f)
      ∀ x ∈ A.observationSet c s i,
        (‖fderiv ℝ u x‖ ≤ t ∧ ‖ShapeResponse.rawHessian u x‖ ≤ t ∧ ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖ ≤ t) ∧
        ∀ k ≤ N, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖ ≤ Hu := by
  obtain ⟨ρ,hρ,hρ1,raw⟩ := A.exists_common_lowPosition_radius (F := Y) ht
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro m N
  obtain ⟨C,hC,high⟩ := exists_smoothed_displacement_first_array_gain A m (N+1)
  refine ⟨max C t,hC.trans (le_max_left ..),?_⟩
  intro c s hs μ b hμ hb hb1 hbuf F W hW low D i pair Fbar f fbar u x hx
  let E := A.nativeCharts c s i
  let SW := A.smoothMap c s m b W
  let U := SW ∘ (E.symm : X → M)
  have smooth := A.smoothMap_contMDiff c s m b hW
  have reg : ContDiffAt ℝ ∞ U x := ((smooth _).comp x (contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)
    (nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s hx))).contDiffAt
  have eq : pair.1 = SW := (A.smoothMap_eq_physical c s m hb W).symm
  have centered : u = U-fun _ ↦ U 0 := by
    change μ⁻¹ • (nativePosition (installedPosition F pair.1 ((s : ℝ)*μ) ∘ ((A.chart i).symm : X → M)) (c i) s -
      nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) = _
    rw [eq]
    funext y
    change μ⁻¹ • ((s : ℝ)⁻¹ • ((F (E.symm y)+((s : ℝ)*μ) • SW (E.symm y))-
      (F ((A.chart i).symm (c i))+((s : ℝ)*μ) • SW ((A.chart i).symm (c i))))-
      (s : ℝ)⁻¹ • (F (E.symm y)-F ((A.chart i).symm (c i)))) = U y-U 0
    have origin : E.symm (0 : X) = (A.chart i).symm (c i) := by
      change (A.chart i).symm (c i+(s : ℝ) • (0:X)) = _
      rw [smul_zero,add_zero]
    change _ = SW (E.symm y)-SW (E.symm (0:X))
    rw [origin,add_sub_add_comm,smul_add,add_sub_cancel_left,← smul_sub,smul_smul,← mul_assoc,
      inv_mul_cancel₀ s.property.ne',one_mul,smul_smul,inv_mul_cancel₀ hμ.ne',one_smul]
  have jets (j : ℕ) (hj : 1 ≤ j) : iteratedFDeriv ℝ j u x = iteratedFDeriv ℝ j U x := by
    have sj : ContDiffAt ℝ j U x := reg.of_le (by simp)
    rw [centered,iteratedFDeriv_sub_apply sj contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (U 0),
      Pi.zero_apply,sub_zero]
  have li := (raw c s hs m b hb hbuf W hW low).2
  have lowTable := (A.lowPosition_norm_le_iff c s SW smooth ht.le).mp li.le
  have pay (j : ℕ) (hj : 1 ≤ j) (top : j ≤ 3) : ‖iteratedFDeriv ℝ j u x‖ ≤ t := by
    rw [jets j hj]
    exact lowTable i j top x hx
  have h₁ : ‖fderiv ℝ u x‖ ≤ t := by simpa only [norm_iteratedFDeriv_one] using pay 1 (by decide) (by decide)
  have bounds := ShapeResponse.raw_jet_norms u x
  have h₂ := bounds.1.le.trans (pay 2 (by decide) (by decide))
  have h₃ := bounds.2.le.trans (pay 3 (by decide) (by decide))
  refine ⟨⟨h₁,h₂,h₃⟩,?_⟩
  intro k hk
  cases k with
  | zero =>
    simpa only [Nat.zero_sub,pow_zero,one_mul,norm_iteratedFDeriv_zero] using h₂.trans (le_max_right C t)
  | succ l =>
    have gain := high c s hs b hb hb1 hbuf W hW (l+2) (by omega) (by omega) i x hx
    have H : ‖iteratedFDeriv ℝ (l+1) (ShapeResponse.rawHessian u) x‖ = ‖iteratedFDeriv ℝ (l+3) U x‖ := by
      simp only [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv,jets (l+3) (by omega)]
    rw [H]
    have fee := (mul_le_mul_of_nonneg_left (low.trans hρ1) hC).trans_eq (mul_one C)
    simpa only [Nat.add_sub_cancel, Nat.succ_sub_one] using gain.trans (fee.trans (le_max_left C t))
-- This identity holds on the whole chart-coordinate type, so every
-- derivative field below is transported as a function, not at one point.
private theorem native_centered_position_eq
    (A : BufferedScalarAtlas ι n M) (c : ι → Eu n) (s : {r : ℝ // 0<r})
    (F : M → Eu (criticalDim n)) (i : ι) :
    nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s =
      nativeReferenceMap A c s F i - fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) := by
  funext y
  exact smul_sub (s:ℝ)⁻¹ _ _

private theorem native_divided_displacement_first_eq
    (f fbar : Eu n → Eu (criticalDim n)) (v vbar : Eu (criticalDim n)) (μ : ℝ) :
    fderiv ℝ (μ⁻¹ • ((fbar-fun _ => vbar)-(f-fun _ => v))) =
      fderiv ℝ (μ⁻¹ • (fbar-f)) := by
  have centered : μ⁻¹ • ((fbar-fun _ => vbar)-(f-fun _ => v)) =
      fun y => (μ⁻¹ • (fbar-f)) y-μ⁻¹ • (vbar-v) := by
    funext y
    change μ⁻¹ • ((fbar y-vbar)-(f y-v))=μ⁻¹ • (fbar y-f y)-μ⁻¹ • (vbar-v)
    rw [←smul_sub]
    congr 1
    abel
  funext y
  rw [centered,fderiv_sub_const]

private theorem native_reference_smooth_on_chart
    (A : BufferedScalarAtlas ι n M) (c : ι → Eu n) (s : {r : ℝ // 0<r})
    (F : M → Eu (criticalDim n)) (hF : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F)
    (i : ι) (O : Set (Eu n)) (inside : O⊆(A.nativeCharts c s i).target) :
    ContDiffOn ℝ ∞ (nativeReferenceMap A c s F i) O := by
  intro y hy
  have coordinate := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s) (inside hy)
  exact (((hF.contMDiffAt.comp y coordinate).contDiffAt).const_smul ((s:ℝ)⁻¹)).contDiffWithinAt

-- First select the row tolerance, then use the original smoothed
-- displacement theorem to buy its actual low-position radius. The
-- resulting radius precedes the state, its amplitude and its width.
-- R remains an honest early material price: its old-map/column entries
-- below must be paid by that same material, not by a later compactness choice.
private theorem native_actual_state_row_sampling_radius
    (A : BufferedScalarAtlas ι n M) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (B a R η : ℝ) (ha : 0<a) (hη : 0<η) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤1 ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
      ∀ (c : ι → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
      ∀ (μ b : ℝ), 0<μ → μ≤1 → 0<b → b≤1 → 2*b≤A.radius →
      ∀ (F : M → Eu (criticalDim n)),
      ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F →
      ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤ρ →
      ∀ (D : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M)) (i : ι),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position D
      let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
      let f := nativeReferenceMap A c s F i
      let fbar := nativeReferenceMap A c s Fbar i
      let u := μ⁻¹ • (fbar-f)
      ∀ (O : Set (Eu n)), IsOpen O → O⊆(A.nativeCharts c s i).target →
      ∀ (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
        (strength : Eu n → Eu q →L[ℝ] Eu q),
      let ν := physicalShapeColumns frame strength
      (∀ k,ContDiffOn ℝ 1 (ν k) O) →
      (∀ k y,y∈O → ν k y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈A.observationSet c s i, x∈O → fderiv ℝ f x∈firstJets B a →
      ‖ShapeResponse.rawHessian f x‖≤R → ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R →
      (∀ k,‖ν k x‖≤R ∧ ‖fderiv ℝ (ν k) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      (‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η) ∧
        ∀ k≤N, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖≤Hu := by
  obtain ⟨δ,hd,_,_,rowPrice⟩ := native_comparison_row_sampling_radius
    (q:=q) j B a R η ha hη
  obtain ⟨ρ,hρ,hρOne,orderPrice⟩ := sampled_displacement_all_orders A δ hd
  refine ⟨ρ,hρ,hρOne,?_⟩
  intro m N
  obtain ⟨Hu,hHu,samplePrice⟩ := orderPrice m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs μ b hμ hμOne hb hbOne hbuf F hF p low D i pair Fbar f fbar u O opened inside
    frame strength ν regular normal x hx xO first oldSecond oldThird cols old updated oldReg
  have hFbar : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fbar :=
    physicalComparison_contMDiff A s μ m b F p.position hF p.smooth D
  have rf : ContDiffOn ℝ ∞ f O := native_reference_smooth_on_chart A c s F hF i O inside
  have rb : ContDiffOn ℝ ∞ fbar O := native_reference_smooth_on_chart A c s Fbar hFbar i O inside
  have ru : ContDiffOn ℝ ∞ u O := (rb.sub rf).const_smul μ⁻¹
  let f₀ := nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  let fb₀ := nativePosition (Fbar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  let u₀ := μ⁻¹ • (fb₀-f₀)
  have oldCenter : f₀=f-fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s F i
  have newCenter : fb₀=fbar-fun _ => (s:ℝ)⁻¹ • Fbar ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s Fbar i
  have firstEq : fderiv ℝ u₀=fderiv ℝ u := by
    dsimp only [u₀]
    rw [oldCenter,newCenter]
    exact native_divided_displacement_first_eq f fbar _ _ μ
  have hessianEq : ShapeResponse.rawHessian u₀=ShapeResponse.rawHessian u := by
    unfold ShapeResponse.rawHessian
    rw [firstEq]
  have sampled := samplePrice c s hs μ b hμ hb hbOne hbuf F p.position p.smooth low D i x hx
  change (‖fderiv ℝ u₀ x‖≤δ ∧ ‖ShapeResponse.rawHessian u₀ x‖≤δ ∧
    ‖fderiv ℝ (ShapeResponse.rawHessian u₀) x‖≤δ) ∧
    (∀ k≤N,b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u₀) x‖≤Hu) at sampled
  rw [firstEq,hessianEq] at sampled
  refine ⟨?_,sampled.2⟩
  exact rowPrice f fbar μ hμ hμOne O opened (rf.of_le (by simp)) (ru.of_le (by simp))
    frame strength regular normal x xO first oldSecond oldThird
    sampled.1.1 sampled.1.2.1 sampled.1.2.2 cols oldReg

-- Consume the same low-class purchase already used by the installation.
-- Its constants are retained; the only new choice is a smaller positive
-- radius, still before all subsequent states, widths and references.
/-- The original low-class book and the actual terminal material prices
select one positive low radius before every smoothing and derivative order.
The same state and demand give the comparison class, the complete physical
row and its true first derivative, at every original observed point. -/
theorem exists_same_low_class_shape_sampling
    (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (L α ρ₀ R η : ℝ) (hα : 0<α) (hρ₀ : 0<ρ₀) (hρ₀One : ρ₀≤1)
    (book : UniformPhysicalComparisonLowJets g A (1/2) L α ρ₀)
    (oneR : 1≤R) (hη : 0<η) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤ρ₀ ∧ ρ≤1 ∧
      ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
      ∀ (c : ι → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
      ∀ (μ b : ℝ), 0<μ → μ≤1 → 0<b → b≤1 → 2*b≤A.radius →
      ∀ (F : M → Eu (criticalDim n)),
      ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F →
      (∀ x v,|originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c s (1/2) F →
      ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤ρ →
      ∀ (D : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M)),
      PhysicalComparisonLowJets A c s m b μ L α F p.position D ∧
      ∀ (i : ι),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position D
      let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
      let f := nativeReferenceMap A c s F i
      let fbar := nativeReferenceMap A c s Fbar i
      let u := μ⁻¹ • (fbar-f)
      ∀ (O : Set (Eu n)), IsOpen O → O⊆(A.nativeCharts c s i).target →
      ∀ (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
        (strength : Eu n → Eu q →L[ℝ] Eu q),
      let ν := physicalShapeColumns frame strength
      (∀ k,ContDiffOn ℝ 1 (ν k) O) →
      (∀ k y,y∈O → ν k y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈A.observationSet c s i, x∈O →
      (∀ k,‖ν k x‖≤R ∧ ‖fderiv ℝ (ν k) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      (‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η) ∧
        ∀ k≤N,b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖≤Hu := by
  obtain ⟨ρ₁,hρ₁,_,orderBuy⟩ := native_actual_state_row_sampling_radius
    (q:=q) A j L α R η hα hη
  let ρ := min ρ₀ ρ₁
  have ρpos : 0<ρ := lt_min hρ₀ hρ₁
  have ρold : ρ≤ρ₀ := min_le_left _ _
  have ρnew : ρ≤ρ₁ := min_le_right _ _
  refine ⟨ρ,ρpos,ρold,ρold.trans hρ₀One,?_⟩
  intro m N
  obtain ⟨Hu,hHu,buy⟩ := orderBuy m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs μ b hμ hμOne hb hbOne hbuf F hF relative source p low D
  have physical := book F hF relative c s hs source μ hμ hμOne
    p.position p.smooth (low.trans ρold) m b hb hbuf D
  refine ⟨physical,?_⟩
  intro i pair Fbar f fbar u O opened inside frame strength ν regular normal x hx xO cols old updated oldReg
  let fc := nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have centered : fc=f-fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s F i
  have df : fderiv ℝ fc=fderiv ℝ f := by
    funext y
    rw [centered,fderiv_sub_const]
  have ddf : ShapeResponse.rawHessian fc=ShapeResponse.rawHessian f := congrArg (fderiv ℝ) df
  have first : fderiv ℝ f x∈firstJets L α := by
    have raw := physical.referenceFirst i x hx
    change fderiv ℝ fc x∈firstJets L α at raw
    simpa only [df] using raw
  have rawNorms := ShapeResponse.raw_jet_norms fc x
  have oldJets := source i x hx
  have halfR : (1:ℝ)/2≤R := (by norm_num : (1:ℝ)/2≤1).trans oneR
  have two : ‖ShapeResponse.rawHessian f x‖≤R := by
    rw [←ddf]
    exact rawNorms.1.le.trans (oldJets.1.trans halfR)
  have three : ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R := by
    rw [←ddf]
    exact rawNorms.2.le.trans (oldJets.2.trans halfR)
  exact buy c s hs μ b hμ hμOne hb hbOne hbuf F hF p (low.trans ρnew) D i
    O opened inside frame strength regular normal x hx xO first two three cols oldReg


end Physical

section PerformedReferenceMaterials

universe vMat uMat
variable {J m : ℕ} {M : Type uMat} {ι : Type vMat}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, CompleteSpace (W x)]

/-- The same applied last waveform and its already purchased frame budget
pay the old map and all physical columns on the original samples. The
reference's absolute second and third rows are those of the performed history. -/
theorem performed_reference_material_rows
    (A : BufferedScalarAtlas ι n M) (c : ι → E n) (s : {v : ℝ // 0 < v})
    (F : ℕ → M → E (criticalDim n)) (i : ι) {z : E n}
    {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M} {sl : ℕ → ℝ}
    {T : TerminalFourierData Reg Res Mode (E n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (E n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor := Donor) (Copy := Copy) T data mat hist sh J q m
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    {F₀ E₀ Vr R : ℝ} (ops : TerminalFrameStrengthBudget app.window app.frame J F₀ E₀ Vr)
    (one : 1 ≤ J) (oneR : 1 ≤ R) (readerR : Vr ≤ R)
    (low : NativeReferenceSecondThird A c s (1/2) (F (m+1)))
    (O Z : Set (E n)) (observed : Z ⊆ A.observationSet c s i)
    (dom : MapsTo (fun y ↦ lastWaveOffset app.window.center (c i) s + y) O app.window.domain)
    (seen : MapsTo (fun y ↦ lastWaveOffset app.window.center (c i) s + y) Z app.window.observations) :
    let shift := fun y ↦ lastWaveOffset app.window.center (c i) s + y
    let f := nativeReferenceMap A c s (F (m+1)) i
    let frame := terminalCarrierFrame app.window app.frame ∘ shift
    let strength := terminalHeldStrength app.frame app.window.C ∘ shift
    let ν := physicalShapeColumns frame strength
    (∀ x ∈ Z, ‖ShapeResponse.rawHessian f x‖ ≤ R ∧ ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖ ≤ R) ∧
    (∀ j, ContDiffOn ℝ ∞ (ν j) O) ∧
    (∀ j, ∀ x ∈ O, ν j x ∈ firstJetNormal (fderiv ℝ f x)) ∧
    ∀ j, ∀ x ∈ Z, ‖ν j x‖ ≤ R ∧ ‖fderiv ℝ (ν j) x‖ ≤ R := by
  classical
  intro shift f frame strength ν
  let fc := nativePosition (F (m+1) ∘ ((A.chart i).symm : E n → M)) (c i) s
  let off := (s : ℝ)⁻¹ • F (m+1) ((A.chart i).symm (c i))
  have centered : fc = fun y ↦ f y - off := by funext y; exact smul_sub _ _ _
  have df : fderiv ℝ fc = fderiv ℝ f := by funext x; rw [centered, fderiv_sub_const]
  have ddf : ShapeResponse.rawHessian fc = ShapeResponse.rawHessian f :=
    congrArg (fderiv ℝ) df
  have dShift : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have col := terminal_carrier_column_budget app.window app.frame J app.shape.valid.μ_pos
    app.shape.valid.openDomain app.shape.valid.observed ops.reader
  obtain ⟨_, _, arrays⟩ := lastWave_native_arrays app
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have jet := low i x (observed hx)
    have norms := ShapeResponse.raw_jet_norms fc x
    have halfR : (1:ℝ)/2 ≤ R := (by norm_num : (1:ℝ)/2 ≤ 1).trans oneR
    simpa only [ddf] using And.intro (norms.1.le.trans (jet.1.trans halfR))
      (norms.2.le.trans (jet.2.trans halfR))
  · intro j
    exact (ops.frameReg.comp dShift.contDiffOn dom).clm_apply
      ((ops.strengthReg.comp dShift.contDiffOn dom).clm_apply contDiffOn_const)
  · intro j x hx
    rw [← df, (arrays x (dom hx)).1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ (app.window.old+app.window.Z) (shift x))).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  · intro j x hx
    let v := terminalCarrierColumn app.window app.frame j
    have h₀ := (col j).2.2 0 (Nat.zero_le _) (shift x) (seen hx)
    have h₁ := (col j).2.2 1 one (shift x) (seen hx)
    change ‖v (shift x)‖ ≤ R ∧ ‖fderiv ℝ (fun y ↦ v (lastWaveOffset app.window.center (c i) s + y)) x‖ ≤ R
    rw [fderiv_comp_add_left]
    constructor
    · apply le_trans _ readerR
      simpa only [DonorGramJets.nativeScale, one_pow, one_mul, norm_iteratedFDeriv_zero] using h₀
    · apply le_trans _ readerR
      simpa only [DonorGramJets.nativeScale, one_pow, one_mul, norm_iteratedFDeriv_one] using h₁

end PerformedReferenceMaterials


end CriticalEmbedding.Installation.TerminalSampledShape
end
