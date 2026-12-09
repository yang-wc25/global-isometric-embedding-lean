import CriticalEmbedding.SignedPencils.P04.NativeSpectralSampling

/-! # The actual varied jet supplies the source curve for Haar sampling

The raw jet and the chosen compactly supported source law need not live at
the nominal shape. The same Schur window provides a smooth ordinary
time-path, the coupled physical frames and a nonzero ratio derivative for
each actual shape jet inside its original radius.
-/

noncomputable section
open Set Filter Topology Module MeasureTheory Measure
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff Matrix.Norms.Elementwise InnerProductSpace ENNReal ComplexOrder

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N P K ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype ι] [DecidableEq ι]

theorem physical_crossing_traces_in_full_jet_reserve (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ V) (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : C₀.ker) (sg : ℝ)
    (b₀ : Fin 2 → StrongDual ℝ V) (δ : ℝ) (U : Set P)
    (win : FullShapeSpectralWindow j metric e C₀ d₀ (chart (1,0)) (affineAngularSlice chart slice) σ sg b₀ δ
      ((fun v => (chart.symm v).2) ⁻¹' U)) :
    let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
    ∃ ρ k : ℝ, ∃ q : ℚ, ∃ τ : J → ℝ, ∃ angle : J × ℝ → P,
    ∃ b : J × ℝ → Fin 2 → StrongDual ℝ V, ∃ Q : J × ℝ → Fin 2 → S, ∃ H : J × ℝ → Matrix ι ι ℂ,
      0 < ρ ∧ 0 < k ∧ ∀ jet : J, dist jet (C₀,d₀) ≤ ρ →
        let t₀ := τ jet
        let y := fun t => (jet,t)
        let x := fun t => angle (y t)
        let ξ := fun t => chart (1,x t)
        let cols := nativePhysicalPair j metric e jet.1 jet.2 (ξ t₀) (b (y t₀)) (Q (y t₀))
        let Z := sqrtWeightedColumns (phaseImaginaryWeight (H (y t₀))) cols.1
        Function.Surjective jet.1 ∧ ContDiffAt ℝ ∞ τ jet ∧ ContDiffAt ℝ ∞ x t₀ ∧ x t₀ ∈ U ∧
        0 < sg * mixedStressCovector j (ξ t₀) (ξ t₀) (rankQKernelGraph C₀ jet.1 σ) ∧
        NativePhysicalCrossingTrace j metric e jet.1 jet.2 ξ (b ∘ y) (Q ∘ y) (H ∘ y) t₀ ∧
        nativePhysicalRatio j metric e jet.1 jet.2 (ξ t₀) (b (y t₀)) (Q (y t₀)) (H (y t₀)) = quadraticSurd q ∧
        OpenedScalarCorrection e (ξ t₀) (H (y t₀)) cols.1 cols.2 ∧
        ∀ n m : ℕ, k / ((n:ℝ)+1)^2 ≤ |((n:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z) +
          ((m:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)| := by
  intro J
  obtain ⟨p,r,Q,g,H,τ,q,L,R,η,ρ,μ,k,_,_,_,_,_,hρ,hμ,hk,window⟩ := win
  let s := ρ/2
  let w := fun z : J × ℝ => ((z.1,s),z.2)
  let θ := fun z : J × ℝ => slice (p (w z))
  let ξ := fun z => chart (1,θ z)
  let b := fun z => realRowsOfChart (r (w z)) (g (w z))
  let T := fun z => nativePhysicalPair j metric e z.1.1 z.1.2 (ξ z) (b z) (Q (w z))
  let windowAngle := fun z : (J × ℝ) × ℝ => chart (1,0) + affineAngularSlice chart slice (p z)
  let table := fun (z : (J × ℝ) × ℝ) (i : Fin 2) =>
    fullShapeJetTable j metric e z.1.1 (windowAngle z) (r z i) (Q z)
  let leftCol := fun z => rightChartColumns (openedRightTable (fun i => (table z i).1)) (g z)
  let rightCol := fun z => rightChartColumns (openedRightTable (fun i => (table z i).2)) (g z)
  let weighted := fun z => sqrtWeightedColumns (phaseImaginaryWeight (H z)) (leftCol z)
  let windowRate := fun z => spectralRatio (gramCross (weighted z)) (gramDet (weighted z))
  have hang (z : J × ℝ) : chart (1,0) + affineAngularSlice chart slice (p (w z)) = ξ z :=
    affineAngularSlice_add chart slice _
  have col (z : J × ℝ) :=
    opened_fullShapeJetTable_chart j metric z.1.1 z.1.2 e (ξ z) (r (w z)) (Q (w z)) (g (w z))
  have hU (z : J × ℝ) : (T z).1 = leftCol (w z) := by
    dsimp only [leftCol, table, windowAngle]
    rw [hang z]
    exact (col z).1
  have hF (z : J × ℝ) : (T z).2 = rightCol (w z) := by
    dsimp only [rightCol, table, windowAngle]
    rw [hang z]
    exact (col z).2
  refine ⟨ρ,k,q,fun jet => τ (jet,s),θ,b,Q ∘ w,H ∘ w,hρ,hk,?_⟩
  intro jet hj
  let y := fun t : ℝ => (jet,t)
  let wj := w ∘ y
  let t₀ := τ (jet,s)
  have hangj (t : ℝ) : chart (1,0) + affineAngularSlice chart slice (p ((jet,s),t)) = ξ (y t) := hang (y t)
  have hws : ContDiff ℝ ∞ wj := by
    change ContDiff ℝ ∞ (fun t : ℝ => ((jet,s),t))
    have fixed : ContDiff ℝ ∞ (fun _ : ℝ => (jet,s)) := contDiff_const
    exact fixed.prodMk (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ))
  obtain ⟨hon,_,_,hτ,_,_,point,ht,hhit,_,_,hdiv,gauss⟩ :=
    window jet hj s (half_pos hρ) (half_le_self hρ.le)
  have he : ∀ᶠ t in 𝓝 t₀, t ∈ Icc L R := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht'
    exact ⟨ht'.1.le,ht'.2.le⟩
  have h₀ := point t₀ ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hangle,hrs,hQs,_,hsg,_,_,hgs,_,_,_,_,_,_,_,_,_,_,hslope,_,_,hguard⟩ := h₀
  have hangle' : ContDiffAt ℝ ∞ (ξ ∘ y) t₀ := by
    simpa only [Function.comp_def,hangj] using hangle.comp t₀ hws.contDiffAt
  have hθ : ContDiffAt ℝ ∞ (θ ∘ y) t₀ := by
    have h := contDiff_snd.contDiffAt.comp t₀ (chart.symm.contDiff.contDiffAt.comp t₀ hangle')
    simpa only [Function.comp_def,ξ,ContinuousLinearEquiv.symm_apply_apply] using h
  have hmem : θ (y t₀) ∈ U := by
    change (chart.symm (chart (1,0) + affineAngularSlice chart slice (p (w (y t₀))))).2 ∈ U at hguard
    simpa only [hang,ξ,ContinuousLinearEquiv.symm_apply_apply] using hguard
  let rate := fun t => nativePhysicalRatio j metric e jet.1 jet.2 (ξ (y t)) (b (y t)) (Q (wj t)) (H (wj t))
  have hrate : rate = fun t => windowRate ((jet,s),t) := by
    funext t
    exact congrArg (fun M : Matrix ι (Fin 2) ℂ =>
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H ((jet,s),t))) M
      spectralRatio (gramCross Z) (gramDet Z)) (hU (y t))
  have hslope' : 0 < deriv rate t₀ := by
    rw [hrate]
    exact lt_trans hμ (show μ < deriv (fun t => windowRate ((jet,s),t)) t₀ from hslope)
  refine ⟨hon,hτ.comp jet (contDiffAt_id.prodMk contDiffAt_const),hθ,hmem,?_,?_,?_,?_,?_⟩
  · simpa only [hangj] using hsg
  · refine ⟨fun i => ⟨realRowsOfChart_continuousAt (r ∘ wj) (g ∘ wj) t₀
      (fun k => ContinuousAt.comp (f := wj) (g := fun z => r z k)
        (hrs k).continuousAt hws.continuous.continuousAt)
      (ContinuousAt.comp (f := wj) (g := g) hgs.continuousAt hws.continuous.continuousAt) i,
      ContinuousAt.comp (f := wj) (g := fun z => Q z i)
        (hQs i).continuousAt hws.continuous.continuousAt⟩,hslope',?_⟩
    filter_upwards [he] with t ht
    obtain ⟨_,_,_,hd,_,hr,hQ,_,_,hΩ,_,hdne,_,hH,hHU,hp,hG,_⟩ := point t ht
    have hdim : finrank ℝ (mixedStressPencil j jet.1 (ξ (y t))).ker = 2 :=
      (congrArg (fun u : StrongDual ℝ V => finrank ℝ (mixedStressPencil j jet.1 u).ker)
        (hangj t)).symm.trans hd
    have hb (i) : b (y t) i ∈ (mixedStressPencil j jet.1 (ξ (y t))).ker :=
      realRowsOfChart_mem _ _ _ (fun i => by
        change mixedStressPencil j jet.1 (ξ (y t)) (r ((jet,s),t) i) = 0
        rw [← hangj t]
        exact hr i) i
    have hleft (i : Fin 2) : Q ((jet,s),t) i ∈ jet.1.ker ∧
        ∀ v, mixedStressCovector j (ξ (y t)) v (Q ((jet,s),t) i) = 0 := by
      rw [← hangj t]
      exact hQ i
    change _ ∧ _ ∧ _ ∧ phaseCompatibilityMatrix (T (y t)).1 (T (y t)).2 = 0 ∧ _
    refine ⟨hdim,hb,hleft,?_,?_,?_,hH,?_,hp⟩
    · rw [hU,hF]
      exact hΩ
    · change (phaseRowGram (T (y t)).1 (T (y t)).2 0 1).im ≠ 0
      rw [hU,hF]
      intro hz
      apply hdne
      change (((-4 * (phaseRowGram (leftCol (w (y t))) (rightCol (w (y t))) 0 1).im : ℝ) : ℂ)) = 0
      rw [hz,mul_zero,Complex.ofReal_zero]
    · change (phaseRowGram (T (y t)).1 (T (y t)).2).PosDef
      rw [hU,hF]
      exact hG
    · change H (wj t) * (T (y t)).1 = (T (y t)).2
      rw [hU,hF]
      exact hHU
  · change rate t₀ = quadraticSurd q
    rw [hrate]
    exact hhit
  · change OpenedScalarCorrection e (ξ (y t₀)) (H (wj t₀)) (T (y t₀)).1 (T (y t₀)).2
    rw [hU,hF,← hangj t₀]
    exact gauss
  · intro n m
    let Z := sqrtWeightedColumns (phaseImaginaryWeight (H ((jet,s),t₀))) (T (y t₀)).1
    change k / ((n : ℝ)+1)^2 ≤ |((n : ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z) +
      ((m : ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)|
    have hz : Z = weighted ((jet,s),t₀) :=
      congrArg (sqrtWeightedColumns (phaseImaginaryWeight (H ((jet,s),t₀)))) (hU (y t₀))
    rw [hz]
    exact hdiv n m

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.physical_crossing_traces_in_full_jet_reserve
