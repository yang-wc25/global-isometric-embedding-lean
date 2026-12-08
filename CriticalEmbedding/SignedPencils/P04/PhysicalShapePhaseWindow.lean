import CriticalEmbedding.SignedPencils.P04.PhysicalShapeContinuation
import CriticalEmbedding.NewBatch06.PhysicalRootSpectrum
import CriticalEmbedding.NewBatch06.PhysicalSpectralSmooth

/-! # Physical phase and endpoint guards under joint full-shape jet variation

The angular pivots continue an ordinary signed pencil when the complete
shape changes. Its actual kernel stresses are used for the position and
weighted covector tables of the same shape jet. A simple root, positive
graph and any open guard on the actual spectral ratio then persist.
-/

noncomputable section
open Module Filter Topology Set Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1
open scoped ContDiff InnerProductSpace ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N P ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] [DecidableEq ι]

/-- The position and covector matrices of the actual full jet, evaluated
at the two ambient stresses supplied by the moving true kernel. -/
def fullShapeJetTableFor {κ : Type*} (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (z : (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))
    (ξ β : StrongDual ℝ V) (Q : κ → S) : Matrix ι κ ℝ × Matrix ι κ ℝ :=
  (fun i k => (e.coord i) (contractionKernelCovectorOperator j.toLinearMap β (Q k)),
   fun i k => metricRowCoefficient metric z.1 (mixedStressCovector j ξ β) (z.2 (e i) (Q k)))

def fullShapeJetTable (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (z : (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))
    (ξ β : StrongDual ℝ V) (Q : Fin 2 → S) : Matrix ι (Fin 2) ℝ × Matrix ι (Fin 2) ℝ :=
  fullShapeJetTableFor j metric e z ξ β Q

theorem metricRowRightInverse_smooth (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (C : S →L[ℝ] N) (hC : Function.Surjective C) :
    ContDiffAt ℝ ∞ (metricRowRightInverse metric) C := by
  have hT : ContDiff ℝ ∞ (fun A : S →L[ℝ] N => metricRowTranspose A) := by
    apply contDiff_clm_apply_iff.mpr
    intro f
    exact (contDiff_const (c := f)).clm_comp contDiff_id
  have hG : ContDiff ℝ ∞ (metricRowGram metric (W := N)) :=
    contDiff_id.clm_comp (contDiff_const.clm_comp hT)
  have hi := (metricRowGram_isInvertible metric hm C hC).contDiffAt_map_inverse.comp C hG.contDiffAt
  exact contDiffAt_const.clm_comp (hT.contDiffAt.clm_comp hi)

theorem fullShapeJetTableFor_smooth {κ Y : Type*} [Fintype κ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C : Y → S →L[ℝ] N) (D : Y → V →L[ℝ] S →L[ℝ] N)
    (ξ β : Y → StrongDual ℝ V) (Q : Y → κ → S) (y : Y)
    (hC : Function.Surjective (C y)) (hCs : ContDiffAt ℝ ∞ C y) (hD : ContDiffAt ℝ ∞ D y)
    (hξ : ContDiffAt ℝ ∞ ξ y) (hβ : ContDiffAt ℝ ∞ β y)
    (hQ : ∀ k, ContDiffAt ℝ ∞ (fun x => Q x k) y) :
    ContDiffAt ℝ ∞ (fun x => (fullShapeJetTableFor j metric e (C x,D x) (ξ x) (β x) (Q x)).1) y ∧
    ContDiffAt ℝ ∞ (fun x => (fullShapeJetTableFor j metric e (C x,D x) (ξ x) (β x) (Q x)).2) y := by
  have hA := (contractionKernelCovectorOperator j.toLinearMap).contDiff.contDiffAt.comp y hβ
  have he := (hξ.clm_comp hA).clm_comp ((metricRowRightInverse_smooth metric hm (C y) hC).comp y hCs)
  constructor <;> apply contDiffAt_pi.mpr <;> intro i <;> apply contDiffAt_pi.mpr <;> intro k
  · exact (e.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp y (hA.clm_apply (hQ k))
  · exact he.clm_apply ((hD.clm_apply contDiffAt_const).clm_apply (hQ k))

theorem fullShapeJetTable_smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C : Y → S →L[ℝ] N) (D : Y → V →L[ℝ] S →L[ℝ] N)
    (ξ β : Y → StrongDual ℝ V) (Q : Y → Fin 2 → S) (y : Y)
    (hC : Function.Surjective (C y)) (hCs : ContDiffAt ℝ ∞ C y) (hD : ContDiffAt ℝ ∞ D y)
    (hξ : ContDiffAt ℝ ∞ ξ y) (hβ : ContDiffAt ℝ ∞ β y)
    (hQ : ∀ k, ContDiffAt ℝ ∞ (fun x => Q x k) y) :
    ContDiffAt ℝ ∞ (fun x => (fullShapeJetTable j metric e (C x,D x) (ξ x) (β x) (Q x)).1) y ∧
    ContDiffAt ℝ ∞ (fun x => (fullShapeJetTable j metric e (C x,D x) (ξ x) (β x) (Q x)).2) y :=
  fullShapeJetTableFor_smooth j metric hm e C D ξ β Q y hC hCs hD hξ hβ hQ

/-- Both complex matrices are still the real/imaginary encoding of two
real rows. A compatible pair with nonzero imaginary Hermitian entry
has a nonzero root derivative in its own recentered complex chart. -/
theorem simple_root_at_recentered_columns (U F : Matrix ι (Fin 2) ℂ)
    (hΩ : phaseCompatibilityMatrix U F = 0) (hi : (phaseRowGram U F 0 1).im ≠ 0) :
    let d : ℂ := ((-4 * (phaseRowGram U F 0 1).im : ℝ) : ℂ)
    HasDerivAt (physicalCompatibilityCurve U F) d 0 ∧ d ≠ 0 := by
  let b : Fin 2 → (Fin 2 → ℝ) := fun ν => Pi.single ν 1
  let M := fun A : Matrix ι (Fin 2) ℂ =>
    Fintype.linearCombination ℝ ![A.map Complex.re,A.map Complex.im]
  have hM (A : Matrix ι (Fin 2) ℂ) : physicalRightColumns (M A) b = A := by
    unfold physicalRightColumns
    simp only [M,b,Fintype.linearCombination_apply_single,one_smul] <;> rfl
  have hr : phaseCompatibilityMatrix (physicalRightColumns (M U) b) (physicalRightColumns (M F) b) 0 1 = 0 :=
    by rw [hM,hM,hΩ] <;> rfl
  obtain ⟨hd,hn,_⟩ := physicalCompatibility_simple_root (M U) (M F) b hr (by simpa only [hM] using hi)
  simpa only [hM] using And.intro hd hn

/-- A point of the continued physical phase in an open spectral interval.
The same jet and left/right null rows determine the returned positive
Hessian, material phase, recentered simple compatibility root and spectrum. -/
def OrdinaryShapePhaseIn (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (z : (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))
    (ξ₀ : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V) (τ : S) (s : ℝ) (G : Set ℝ) : Prop :=
  ∃ p : P, ∃ r : Fin 2 → StrongDual ℝ V, ∃ Q : Fin 2 → S, ∃ root : ℂ, ∃ H : Matrix ι ι ℂ,
    let ξ := ξ₀ + D p
    let tab := fun ν => fullShapeJetTable j metric e z ξ (r ν) Q
    let U := rightChartColumns (openedRightTable fun ν => (tab ν).1) root
    let F := rightChartColumns (openedRightTable fun ν => (tab ν).2) root
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) U
    let d : ℂ := ((-4 * (phaseRowGram U F 0 1).im : ℝ) : ℂ)
    let grad := ξ.comp e.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let φ := materialScalarPhase grad H
    finrank ℝ (mixedStressPencil j z.1 ξ).ker = 2 ∧ τ ∈ z.1.ker ∧
      0 < s * mixedStressCovector j ξ ξ τ ∧ (∀ i, mixedStressPencil j z.1 ξ (r i) = 0) ∧
      (∀ i, Q i ∈ z.1.ker ∧ ∀ β, mixedStressCovector j ξ β (Q i) = 0) ∧
      ‖root‖ < 1 ∧ phaseCompatibilityMatrix U F = 0 ∧ (phaseRowGram U F).PosDef ∧
      HasDerivAt (physicalCompatibilityCurve U F) d 0 ∧ d ≠ 0 ∧
      H.transpose = H ∧ H * U = F ∧ (phaseImaginaryWeight H).PosDef ∧ twoColumnGram Z = phaseRowGram U F ∧
      fderiv ℝ φ 0 = Complex.ofRealCLM.comp grad ∧
      (∀ v, fderiv ℝ (fderiv ℝ φ) v = materialPhaseBilinear H) ∧
      spectralPlus (gramCross Z) (gramDet Z) / |spectralMinus (gramCross Z) (gramDet Z)| ∈ G

/-- Continue an endpoint of the physical window for all nearby complete
shape jets. The pivot adjusts the actual angular mark in the allowed plane
and the shape-kernel graph supplies the transported signed stress. -/
theorem eventually_ordinary_shape_phase_in (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (e : Basis ι ℝ V) (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (ξ₀ : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ ξ₀)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (h₂ : finrank ℝ (mixedStressPencil j C₀ ξ₀).ker = 2)
    (b : Fin 2 → (mixedStressRieszPencil j C₀ ξ₀).ker)
    (a : Fin 2 → (mixedStressRieszPencil j C₀ ξ₀).rangeᗮ) (σ : C₀.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C₀ ξ₀ ξ₀ σ) (G : Set ℝ) (hG : IsOpen G)
    (hphase :
      let tab := fun ν => fullShapeJetTable j metric e (C₀,d₀) ξ₀ (b ν) (fun i => ((a i : C₀.ker) : S))
      let U := openedRightTable fun ν => (tab ν).1
      let F := openedRightTable fun ν => (tab ν).2
      let T := phaseRowGram U F
      phaseCompatibilityMatrix U F 0 1 = 0 ∧ (T 0 1).im ≠ 0 ∧ T.PosDef ∧ spectralRatio (T 0 1).im T.det.re ∈ G) :
    ∀ᶠ z in 𝓝 (C₀,d₀), OrdinaryShapePhaseIn j metric e z ξ₀ D (rankQKernelGraph C₀ z.1 σ) s G := by
  obtain ⟨p,r,Q,hp,hr₀,hQ₀,htrue⟩ := exists_ordinary_mark_for_nearby_shapes j C₀ hC ξ₀ D hn h₂ b a σ s hsign
  let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
  let z₀ : J := (C₀,d₀)
  let ξ := fun C => ξ₀ + D (p C)
  let tab := fun (z : J) ν => fullShapeJetTable j metric e z (ξ z.1) (r z.1 ν) (Q z.1)
  let X := fun (z : J) => Fintype.linearCombination ℝ (fun ν => (tab z ν).1)
  let F := fun (z : J) => Fintype.linearCombination ℝ (fun ν => (tab z ν).2)
  let b' : Fin 2 → (Fin 2 → ℝ) := fun ν => Pi.single ν 1
  have hx (z : J) (ν : Fin 2) : X z (b' ν) = (tab z ν).1 :=
    (Fintype.linearCombination_apply_single ℝ _ ν 1).trans (one_smul ℝ _)
  have hf (z : J) (ν : Fin 2) : F z (b' ν) = (tab z ν).2 :=
    (Fintype.linearCombination_apply_single ℝ _ ν 1).trans (one_smul ℝ _)
  have hgeom := (continuous_fst.continuousAt (x := z₀)).tendsto.eventually htrue
  have htab (ν : Fin 2) : ∀ᶠ z in 𝓝 z₀,
      ContDiffAt ℝ ∞ (fun y => (tab y ν).1) z ∧ ContDiffAt ℝ ∞ (fun y => (tab y ν).2) z := by
    filter_upwards [hgeom] with z hz
    exact fullShapeJetTable_smooth j metric hm e Prod.fst Prod.snd (fun y : J => ξ y.1) (fun y : J => r y.1 ν)
      (fun y : J => Q y.1) z hz.1 contDiffAt_fst contDiffAt_snd (hz.2.1.comp z contDiffAt_fst)
      ((hz.2.2.1 ν).comp z contDiffAt_fst) (fun i => (hz.2.2.2.1 i).comp z contDiffAt_fst)
  have hX (ν : Fin 2) : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (fun y => X y (b' ν)) z := by
    simpa only [hx] using (htab ν).mono fun _ h => h.1
  have hF (ν : Fin 2) : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (fun y => F y (b' ν)) z := by
    simpa only [hf] using (htab ν).mono fun _ h => h.2
  let U₀ := physicalRightColumns (X z₀) b'
  let F₀ := physicalRightColumns (F z₀) b'
  have hQfun : Q C₀ = fun i => ((a i : C₀.ker) : S) := funext hQ₀
  have hξ₀ : ξ C₀ = ξ₀ := by simp [ξ,hp]
  have hbase : phaseCompatibilityMatrix U₀ F₀ 0 1 = 0 ∧ (phaseRowGram U₀ F₀ 0 1).im ≠ 0 ∧
      (phaseRowGram U₀ F₀).PosDef ∧ spectralRatio (phaseRowGram U₀ F₀ 0 1).im (phaseRowGram U₀ F₀).det.re ∈ G := by
    change phaseCompatibilityMatrix (openedRightTable fun ν => (tab z₀ ν).1)
      (openedRightTable fun ν => (tab z₀ ν).2) 0 1 = 0 ∧ _
    simpa only [U₀,F₀,X,F,b',tab,z₀,hξ₀,hr₀,hQfun,openedRightTable] using hphase
  obtain ⟨g,H,hg₀,hwin,_⟩ := exists_nearby_physical_root_spectrum X F b' z₀ hX hF hbase.1 hbase.2.1 hbase.2.2.1
  let U := fun z => rightChartColumns (physicalRightColumns (X z) b') (g z)
  let W := fun z => rightChartColumns (physicalRightColumns (F z) b') (g z)
  let Z := fun z => sqrtWeightedColumns (phaseImaginaryWeight (H z)) (U z)
  let ratio := fun z => spectralPlus (gramCross (Z z)) (gramDet (Z z)) / |spectralMinus (gramCross (Z z)) (gramDet (Z z))|
  have hU₀ : U z₀ = U₀ := by simp [U,U₀,hg₀,rightChartColumns]
  have hW₀ : W z₀ = F₀ := by simp [W,F₀,hg₀,rightChartColumns]
  have base := hwin.self_of_nhds
  obtain ⟨_,_,hUs,hWs,_,_,_,_,_,_,_,_,hdet,_,_,_,_,hR,_⟩ := base
  have heq : ratio z₀ = spectralRatio (phaseRowGram U₀ F₀ 0 1).im (phaseRowGram U₀ F₀).det.re := by
    simpa only [← hU₀,← hW₀] using hR
  have hgraph : ∀ᶠ z in 𝓝 z₀, (H z).transpose = H z ∧ H z * U z = W z ∧ (phaseImaginaryWeight (H z)).PosSemidef := by
    filter_upwards [hwin] with z hz
    obtain ⟨_,_,_,_,_,_,hs,hx,hp,_⟩ := hz
    exact ⟨hs,hx,hp.posSemidef⟩
  have hratio := (contDiffAt_physical_signed_spectrum_and_ratio U W H z₀ hUs hWs hgraph hdet).2.2
  have rmem : ratio z₀ ∈ G := by rw [heq]; exact hbase.2.2.2
  have rcont : ContinuousAt ratio z₀ := hratio.continuousAt
  have hguard : ∀ᶠ z in 𝓝 z₀, ratio z ∈ G := rcont.eventually (hG.mem_nhds rmem)
  have him : ∀ᶠ z in 𝓝 z₀, (phaseRowGram (U z) (W z) 0 1).im ≠ 0 := by
    have entry (A B : J → Matrix ι (Fin 2) ℂ) (i k : Fin 2)
        (ha : ContDiffAt ℝ ∞ A z₀) (hb : ContDiffAt ℝ ∞ B z₀) :
        ContDiffAt ℝ ∞ (fun z => ∑ t, star (A z t i) * B z t k) z₀ := by
      apply ContDiffAt.sum
      intro t _
      exact (Complex.conjCLE.contDiff.contDiffAt.comp z₀
        (contDiffAt_pi.mp (contDiffAt_pi.mp ha t) i)).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hb t) k)
    have hsmooth : ContDiffAt ℝ ∞ (fun z => phaseRowGram (U z) (W z) 0 1) z₀ := by
      simpa only [phaseRowGram,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,
        Matrix.conjTranspose_apply,smul_eq_mul] using
        (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : J => ((2 * Complex.I)⁻¹)) z₀).mul
          ((entry U W 0 1 hUs hWs).sub (entry W U 0 1 hWs hUs))
    have hcont : ContinuousAt (fun z => (phaseRowGram (U z) (W z) 0 1).im) z₀ :=
      (Complex.imCLM.contDiff.contDiffAt.comp z₀ hsmooth).continuousAt
    exact hcont.eventually_ne (by simpa only [hU₀,hW₀] using hbase.2.1)
  filter_upwards [hgeom,hwin,hguard,him] with z hz hw hrat hij
  obtain ⟨_,_,_,_,h₂,hσ,hsg,hr,hq⟩ := hz
  obtain ⟨_,hroot,_,_,hΩ,_,hs,hXF,hpos,_,hT,hGram,_⟩ := hw
  obtain ⟨hder,hnz⟩ := simple_root_at_recentered_columns (U z) (W z) hΩ hij
  let grad := (ξ z.1).comp e.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨_,hgrad,hess,_,_⟩ := materialScalarPhase_jet_and_decay grad (H z) hs hpos
  exact ⟨p z.1,r z.1,Q z.1,g z,H z,h₂,hσ,hsg,hr,hq,hroot,hΩ,hT,hder,hnz,hs,hXF,hpos,hGram,hgrad,hess,hrat⟩


private theorem product_guard_ball {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (a : A) (b : B) (O : Set (A × B)) (hO : O ∈ 𝓝 (a,b)) :
    ∃ ε > 0, Metric.ball (a,b) ε ⊆ O :=
  Metric.mem_nhds_iff.mp hO

private def endpointRatioRegion (i : Fin 2) (q : ℚ) (η : ℝ) : Set ℝ :=
  if i=0 then Iio (quadraticSurd q-η) else Ioi (quadraticSurd q+η)

private theorem endpointRatioRegion_open (i : Fin 2) (q : ℚ) (η : ℝ) :
    IsOpen (endpointRatioRegion i q η) := by
  unfold endpointRatioRegion
  split
  · exact isOpen_Iio
  · exact isOpen_Ioi

private theorem mem_endpointRatioRegion (i : Fin 2) (q : ℚ) (η R : ℝ)
    (h : if i=0 then R+η<quadraticSurd q else quadraticSurd q+η<R) :
    R∈endpointRatioRegion i q η := by
  by_cases hi : i=0
  · rw [if_pos hi] at h
    simpa only [endpointRatioRegion,if_pos hi,mem_Iio] using lt_sub_iff_add_lt.mpr h
  · rw [if_neg hi] at h
    simpa only [endpointRatioRegion,if_neg hi,mem_Ioi] using h

private theorem pair_guard_ball {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (a : A) (b : B) (P : Fin 2 → A × B → Prop) (h : ∀ i, ∀ᶠ z in 𝓝 (a,b), P i z) :
    ∃ ε>0,∀ z∈Metric.ball (a,b) ε,P 0 z ∧ P 1 z := by
  obtain ⟨ε,pos,inside⟩ := product_guard_ball a b {z | P 0 z ∧ P 1 z} ((h 0).and (h 1))
  exact ⟨ε,pos,fun _ hz => inside hz⟩

private theorem two_endpoint_phase_ball {J : Type*} [PseudoMetricSpace J]
    (o : J) (q : ℚ) (η : ℝ) (F : Fin 2 → Set ℝ → J → Prop)
    (holds : ∀ i, ∀ᶠ z in 𝓝 o,F i (endpointRatioRegion i q η) z) :
    ∃ ε>0,∀ z∈Metric.ball o ε,
      F 0 (Iio (quadraticSurd q-η)) z ∧ F 1 (Ioi (quadraticSurd q+η)) z := by
  have region₀ : endpointRatioRegion (0 : Fin 2) q η = Iio (quadraticSurd q-η) := by
    unfold endpointRatioRegion
    exact if_pos rfl
  have h₀ : ∀ᶠ z in 𝓝 o,F 0 (Iio (quadraticSurd q-η)) z := by
    simpa only [region₀] using holds 0
  have h₁ : ∀ᶠ z in 𝓝 o,F 1 (Ioi (quadraticSurd q+η)) z := by
    simpa only [endpointRatioRegion,if_neg (show (1:Fin 2) ≠ 0 by decide)] using holds 1
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp (h₀.and h₁)
  exact ⟨ε,pos,fun _ hz => sub hz⟩

private theorem single_endpoint_phase_germ
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S,q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (onto : Function.Surjective C)
    (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
      ((mixedStressRieszPencil j C).comp D)))
    (h₂ : finrank ℝ (mixedStressPencil j C u).ker = 2)
    (b : Fin 2 → (mixedStressRieszPencil j C u).ker)
    (a : Fin 2 → (mixedStressRieszPencil j C u).rangeᗮ) (σ : C.ker) (s : ℝ)
    (hs : 0 < s * mixedStressPencil j C u u σ) (i : Fin 2) (q : ℚ) (η : ℝ)
    (initial :
      let tab := fun ν => fullShapeJetTable j metric e (C,dC) u (b ν) (fun h => ((a h : C.ker) : S))
      let U := openedRightTable fun ν => (tab ν).1
      let F := openedRightTable fun ν => (tab ν).2
      let T := phaseRowGram U F
      let R := spectralRatio (T 0 1).im T.det.re
      phaseCompatibilityMatrix U F 0 1 = 0 ∧ (T 0 1).im ≠ 0 ∧ T.PosDef ∧
        (if i=0 then R+η<quadraticSurd q else quadraticSurd q+η<R)) :
    ∀ᶠ z in 𝓝 (C,dC),OrdinaryShapePhaseIn j metric e z u D
      (rankQKernelGraph C z.1 σ) s (endpointRatioRegion i q η) := by
  let tab := fun ν => fullShapeJetTable j metric e (C,dC) u (b ν) (fun h => ((a h : C.ker) : S))
  let U := openedRightTable fun ν => (tab ν).1
  let F := openedRightTable fun ν => (tab ν).2
  let T := phaseRowGram U F
  let R := spectralRatio (T 0 1).im T.det.re
  have hR : R ∈ endpointRatioRegion i q η :=
    mem_endpointRatioRegion i q η R initial.2.2.2
  exact eventually_ordinary_shape_phase_in j metric hm e C dC onto u D hn h₂ b a σ s hs
    (endpointRatioRegion i q η) (endpointRatioRegion_open i q η)
    ⟨initial.1,initial.2.1,initial.2.2.1,hR⟩

/-- Intersect the two actual endpoint germs in the *same full jet space*.
The nominated target and its two strict margins stay fixed. Each endpoint
is an actual signed ordinary mark with its continued phase and spectrum. -/
theorem eventually_full_shape_spectral_endpoints (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (e : Basis ι ℝ V) (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (u : Fin 2 → StrongDual ℝ V) (D : Fin 2 → P →L[ℝ] StrongDual ℝ V)
    (hn : ∀ i, Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ (u i))).comp
      ((mixedStressRieszPencil j C₀).comp (D i))))
    (h₂ : ∀ i, finrank ℝ (mixedStressPencil j C₀ (u i)).ker = 2)
    (b : (i : Fin 2) → Fin 2 → (mixedStressRieszPencil j C₀ (u i)).ker)
    (a : (i : Fin 2) → Fin 2 → (mixedStressRieszPencil j C₀ (u i)).rangeᗮ)
    (σ : C₀.ker) (s : ℝ) (hs : ∀ i, 0 < s * mixedStressPencil j C₀ (u i) (u i) σ)
    (q : ℚ) (η : ℝ) (hη : 0 < η)
    (hphase : ∀ i : Fin 2,
      let tab := fun ν => fullShapeJetTable j metric e (C₀,d₀) (u i) (b i ν) (fun h => ((a i h : C₀.ker) : S))
      let U := openedRightTable fun ν => (tab ν).1
      let F := openedRightTable fun ν => (tab ν).2
      let T := phaseRowGram U F
      let R := spectralRatio (T 0 1).im T.det.re
      phaseCompatibilityMatrix U F 0 1 = 0 ∧ (T 0 1).im ≠ 0 ∧ T.PosDef ∧
        (if i = 0 then R + η < quadraticSurd q else quadraticSurd q + η < R)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.ball (C₀,d₀) ε,
      let τ := rankQKernelGraph C₀ z.1 σ
      OrdinaryShapePhaseIn j metric e z (u 0) (D 0) τ s (Set.Iio (quadraticSurd q - η)) ∧
      OrdinaryShapePhaseIn j metric e z (u 1) (D 1) τ s (Set.Ioi (quadraticSurd q + η)) := by
  exact two_endpoint_phase_ball (C₀,d₀) q η
    (fun i G z => OrdinaryShapePhaseIn j metric e z (u i) (D i)
      (rankQKernelGraph C₀ z.1 σ) s G)
    (fun i => single_endpoint_phase_germ j metric hm e C₀ d₀ hC (u i) (D i)
      (hn i) (h₂ i) (b i) (a i) σ s (hs i) i q η (hphase i))

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.metricRowRightInverse_smooth
#print axioms CriticalEmbedding.SignedPencils.P04.eventually_ordinary_shape_phase_in
#print axioms CriticalEmbedding.SignedPencils.P04.eventually_full_shape_spectral_endpoints
