import CriticalEmbedding.SignedPencils.P04.NativeSpectralSection

/-! # A full material jet reserve on the native ordinary Haar source

Start at the elected high physical tensor, choose the Gaussian crossing
inside the native angular domain, and nominate its immersed H/Ψ chart.
The physical curve in this very chart generates one open source for both
the actual full-jet Gaussian correction and the Haar spectral sampling.
-/

noncomputable section
open Set Filter Topology Module MeasureTheory Measure Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise ENNReal

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N P K A M ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem NativePhysicalCrossingTrace.congr_angle
    {j : S ≃ₗ[ℝ] SymmetricSquare V} {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Basis ι ℝ V}
    {C : S →L[ℝ] N} {D : V →L[ℝ] S →L[ℝ] N} {ξ ξ' : ℝ → StrongDual ℝ V}
    {b : ℝ → Fin 2 → StrongDual ℝ V} {Q : ℝ → Fin 2 → S} {H : ℝ → Matrix ι ι ℂ} {t₀ : ℝ}
    (h : NativePhysicalCrossingTrace j metric e C D ξ b Q H t₀) (he : ξ' =ᶠ[𝓝 t₀] ξ) :
    NativePhysicalCrossingTrace j metric e C D ξ' b Q H t₀ := by
  obtain ⟨hc,hd,hg⟩ := h
  have hr : (fun t => nativePhysicalRatio j metric e C D (ξ' t) (b t) (Q t) (H t)) =ᶠ[𝓝 t₀]
      (fun t => nativePhysicalRatio j metric e C D (ξ t) (b t) (Q t) (H t)) :=
    he.mono fun t ht => congrArg (fun v => nativePhysicalRatio j metric e C D v (b t) (Q t) (H t)) ht
  have hslope : 0 < deriv (fun t => nativePhysicalRatio j metric e C D (ξ' t) (b t) (Q t) (H t)) t₀ :=
    (congrArg (fun s : ℝ => 0 < s) hr.deriv_eq).mpr hd
  refine ⟨hc,hslope,?_⟩
  filter_upwards [he,hg] with t ht hg
  refine ⟨(congrArg (fun u : StrongDual ℝ V => finrank ℝ (mixedStressPencil j C u).ker = 2)
    ht).mpr hg.1, ?_⟩
  simpa only [ht] using hg.2

/-- Positive full-jet radius and one measured source for an entire
neighborhood of actual tensors. The native angular right/left inverse
is retained on all its domains. Every Gaussian in the radius uses the
same positive Hessian as the Haar ratio on that source. -/
theorem exists_smooth_native_full_jet_gaussian_sampling {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hon : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : C₀.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C₀ (chart (1,0)) (chart (1,0)) σ)
    (hcor : finrank ℝ (mixedStressPencil j C₀ (chart (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ (chart (1,0)))).comp
      ((mixedStressRieszPencil j C₀).comp (affineAngularSlice chart slice))))
    (b₁ b₂ : (mixedStressRieszPencil j C₀ (chart (1,0))).ker)
    (target : Basis κ ℝ (mixedStressRieszPencil j C₀ (chart (1,0))).rangeᗮ)
    (hgood :
      let u := chart (1,0)
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C₀ d₀ e u b₁ row
      let B := materialShapeTables j metric C₀ d₀ e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧ ∃ a : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i a))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (p₀ : A) (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base) :
    let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
    let Raw := A × J
    let v₀ : Raw := (p₀,(C₀,d₀))
    let rank := fun v : Raw => fun y : P => finrank ℝ (mixedStressPencil j v.2.1 (chart (1,y))).ker
    ∃ d : ℕ,
      let Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
      ∃ Φ : OpenPartialHomeomorph Z {v : P // rank v₀ v = 2}, ∃ Ψ : P → Z, ∃ z₀ : Z,
      ∃ U : Set Raw, ∃ W : Set Z, ∃ X : Set P, ∃ ψ : Raw × Z → P, ∃ q : ℚ,
        finrank ℝ Z + 5 = finrank ℝ V ∧ z₀ ∈ Φ.source ∧ IsOpen U ∧ v₀ ∈ U ∧ IsOpen W ∧
        z₀ ∈ W ∧ W ⊆ Φ.source ∧ IsOpen X ∧ (Φ z₀).val ∈ X ∧ ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
        (∀ z ∈ W, ψ (v₀,z) = (Φ z).val) ∧
        (∀ v ∈ U, ∀ z ∈ W, ψ (v,z) ∈ X ∧ Ψ (ψ (v,z)) = z ∧ ∀ y ∈ X, (rank v y = 2 ∧ Ψ y = z) ↔ ψ (v,z) = y) ∧
        ∀ μ : Measure Z, IsAddHaarMeasure μ →
        ∃ b : Raw × Z → Fin 2 → StrongDual ℝ V, ∃ Q : Raw × Z → Fin 2 → S,
        ∃ H : Raw × Z → Matrix ι ι ℂ, ∃ z : Raw → Z, ∃ G : Set (Raw × Z), ∃ ρ : ℝ,
          let ξ := fun w => chart (1,ψ w)
          let rate := fun w : Raw × Z => nativePhysicalRatio j metric e w.1.2.1 w.1.2.2 (ξ w) (b w) (Q w) (H w)
          0 < ρ ∧ IsOpen G ∧ (v₀,z₀) ∈ G ∧ G ⊆ U ×ˢ W ∧ z v₀ = z₀ ∧
          (∀ w ∈ G, NativePhysicalSampleAt j metric e w.1.2.1 w.1.2.2 (ξ w) (b w) (Q w) (H w) ∧ ContDiffAt ℝ ∞ rate w) ∧
          (∀ i, ContDiffOn ℝ ∞ (fun w => b w i) G) ∧
          (∀ i, ContDiffOn ℝ ∞ (fun w => Q w i) G) ∧ ContDiffOn ℝ ∞ H G ∧
          (∀ support : Set Z, IsCompact support → NativeHaarSampling μ rate v₀ z₀ G support) ∧
          ∀ p : A, dist p p₀ ≤ ρ → ∀ C : S →L[ℝ] N, ‖C-C₀‖ ≤ ρ → ∀ D : V →L[ℝ] S →L[ℝ] N,
          ‖D-d₀‖ ≤ ρ →
            let v : Raw := (p,(C,D))
            let w := (v,z v)
            let T := nativePhysicalPair j metric e C D (ξ w) (b w) (Q w)
            w ∈ G ∧ ContDiffAt ℝ ∞ z v ∧ Ψ (ψ w) = z v ∧ rank v (ψ w) = 2 ∧
            rankQKernelGraph C₀ C σ ∈ C.ker ∧
            0 < sign * mixedStressCovector j (ξ w) (ξ w) (rankQKernelGraph C₀ C σ) ∧
            rate w = quadraticSurd q ∧ (∀ i, mixedStressPencil j C (ξ w) (b w i) = 0) ∧
            (∀ i, Q w i ∈ C.ker ∧ ∀ y, mixedStressCovector j (ξ w) y (Q w i) = 0) ∧
            OpenedScalarCorrection e (ξ w) (H w) T.1 T.2 := by
  intro J Raw v₀ rank
  letI : NormedAddCommGroup (S →L[ℝ] N) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (V →L[ℝ] S →L[ℝ] N) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup J :=
    @Prod.normedAddCommGroup (S →L[ℝ] N) (V →L[ℝ] S →L[ℝ] N) _ _
  letI : NormedAddCommGroup Raw := @Prod.normedAddCommGroup A J _ _
  letI : CompleteSpace J := FiniteDimensional.complete ℝ J
  let B := fun v : Raw => v.2.1
  let u := chart (1,0)
  let cut := affineAngularSlice chart slice
  have hfull : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp (mixedStressRieszPencil j C₀)) := by
    intro L
    obtain ⟨x,hx⟩ := hn L
    exact ⟨cut x,hx⟩
  have hB : ContDiff ℝ ∞ B := contDiff_fst.comp contDiff_snd
  obtain ⟨d,U₀,hOp,h₀,_,hsiz,hosts⟩ := exists_native_ordinary_family_at_elected_mixedStress_angle
    (M := M) hr j B v₀ isOpen_univ (mem_univ _) hB.contDiffOn hon hdim chart hcor hfull
  let guard := (fun v : StrongDual ℝ V => (chart.symm v).2) ⁻¹' U₀
  have hguardOpen : IsOpen guard := hOp.preimage (continuous_snd.comp chart.symm.continuous)
  have hguardMem : u ∈ guard := by
    change (chart.symm (chart (1,0))).2 ∈ U₀
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h₀
  have hguard := hguardOpen.mem_nhds hguardMem
  obtain ⟨b₀,_,win⟩ := exists_full_shape_spectral_time_of_rank_and_readings_in j metric hm e C₀ d₀ hon hdim u cut
    σ sign hsign hn b₁ b₂ target hgood zero_lt_one guard hguard
  obtain ⟨ρ,k,q,τ,X,b,Q,H,hρ,_,witness⟩ := physical_crossing_traces_in_full_jet_reserve
    j metric e C₀ d₀ chart slice σ sign _ 1 U₀ win
  let o : J := (C₀,d₀)
  let t₀ := τ o
  let y := fun t : ℝ => (o,t)
  let x := X ∘ y
  have hoDist : dist o o ≤ ρ := by
    calc
      dist o o = 0 := @dist_self J (@Prod.pseudoMetricSpaceMax (S →L[ℝ] N)
        (V →L[ℝ] S →L[ℝ] N) ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toPseudoMetricSpace) o
      _ ≤ ρ := hρ.le
  obtain ⟨_,_,hx,hxU,hsg,trace,hit,_,_⟩ := witness o hoDist
  have hnode := trace.2.2.mono fun t ht => ht.1
  obtain ⟨Φ,Ψ,z₀,hzΦ,hΦ,hΨ,host⟩ := hosts (x t₀) hxU hnode.self_of_nhds
  let Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
  let material := fun v : Raw => base v.1
  have hpr : ContDiff ℝ ∞ (fun v : Raw => v.1) := contDiff_fst
  have hprM : ContMDiff 𝓘(ℝ,Raw) 𝓘(ℝ,A) ∞ (fun v : Raw => v.1) := hpr.contMDiff
  have hbases : ContMDiff 𝓘(ℝ,Raw) 𝓘(ℝ,V) ∞ material := hbase.comp hprM
  obtain ⟨U,W,E,ψ,_,hU,hvU,_,hW,hzW,hWΦ,hE,hxE,_,_,_,hψ,href,hpts,_,hunit,_⟩ :=
    host g material univ isOpen_univ (mem_univ _) hbases.contMDiffOn
  have hexact (v) (hv : v ∈ U) (z) (hz : z ∈ W) : rank v (ψ (v,z)) = 2 := by
    have h := hunit (v,z) ⟨hv,hz⟩
    have hh := h.2.2
    rw [h.2.1] at hh
    exact hh
  let ξ := fun w : Raw × Z => chart (1,ψ w)
  have hchartCenter : ψ (v₀,z₀) = x t₀ := (href z₀ hzW).trans hΦ
  have hbaseΨ : Ψ (x t₀) = z₀ := (congrArg Ψ hchartCenter).symm.trans (hpts v₀ hvU z₀ hzW).2.1
  have hcΨ : ContinuousAt (Ψ ∘ x) t₀ :=
    ContinuousAt.comp (f := x) (g := Ψ) hΨ.continuousAt hx.continuousAt
  have hΨW : W ∈ 𝓝 ((Ψ ∘ x) t₀) := by
    change W ∈ 𝓝 (Ψ (x t₀))
    rw [hbaseΨ]
    exact hW.mem_nhds hzW
  have hsame : (fun t => ξ (v₀,Ψ (x t))) =ᶠ[𝓝 t₀] (fun t => chart (1,x t)) := by
    filter_upwards [hnode,hx.continuousAt.eventually (hE.mem_nhds hxE),
      hcΨ.eventually hΨW] with t ht he hw
    have hh := ((hpts v₀ hvU _ hw).2.2 _ he).mp ⟨ht,rfl⟩
    exact congrArg (fun v : P => chart (1,v)) hh
  have hcenterAngle : ξ (v₀,Ψ (x t₀)) = chart (1,x t₀) := hsame.self_of_nhds
  have ho : (v₀,Ψ (x t₀)) ∈ U ×ˢ W := ⟨hvU,hbaseΨ.symm ▸ hzW⟩
  have hξ (w : Raw × Z) (hw : w ∈ U ×ˢ W) : ContDiffAt ℝ ∞ ξ w ∧ rank w.1 (ψ w) = 2 := by
    exact ⟨chart.contDiff.contDiffAt.comp w (contDiffAt_const.prodMk
      (hψ.contDiffAt ((hU.prod hW).mem_nhds hw))),hexact w.1 hw.1 w.2 hw.2⟩
  let center := (v₀,Ψ (x t₀))
  let shape := fun w : Raw × Z => w.1.2.1
  let stress := fun w : Raw × Z => rankQKernelGraph C₀ (shape w) σ
  have hCs : ContDiff ℝ ∞ shape := ((contDiff_fst.comp contDiff_snd).comp contDiff_fst)
  have hpivot : (rankQBlockA C₀ C₀).IsInvertible := by rw [rankQBlockA_self]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hσ : ContinuousAt stress center :=
    (((schur_graphs_smooth_at_pivot C₀ C₀ hpivot).1.comp center hCs.contDiffAt).clm_apply contDiffAt_const).continuousAt
  have hσK : ∀ᶠ w in 𝓝 center, stress w ∈ (shape w).ker := by
    have hpi := (ContinuousAt.comp (f := shape) (g := rankQBlockA C₀)
      (rankQBlockA_contDiff C₀).continuous.continuousAt (hCs.continuous.continuousAt (x := center))).eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hpivot)
    filter_upwards [hpi] with w hw
    rw [← shape_kernel_graph_range C₀ (shape w) hon hw]
    exact ⟨σ,rfl⟩
  have hξc := (hξ center ho).1.continuousAt
  have hsigned : ContinuousAt (fun w => sign * mixedStressCovector j (ξ w) (ξ w) (stress w)) center :=
    continuousAt_const.mul (((ContinuousAt.comp (f := ξ) (g := ⇑(ambientMixedAngularPencil j))
      (ambientMixedAngularPencil j).continuous.continuousAt hξc).clm_apply hξc).clm_apply hσ)
  have hp₀ : 0 < sign * mixedStressCovector j (ξ center) (ξ center) (stress center) := by
    exact (congrArg (fun u : StrongDual ℝ V =>
      0 < sign * mixedStressCovector j u u (rankQKernelGraph C₀ C₀ σ)) hcenterAngle).mpr hsg
  have hdomain : ∀ᶠ w in 𝓝 center, w ∈ U ×ˢ W := (hU.prod hW).mem_nhds ho
  obtain ⟨V',hV',hoV,hcenter⟩ := mem_nhds_iff.mp
    (hdomain.and (hσK.and (hsigned.eventually (isOpen_Ioi.mem_nhds hp₀))))
  refine ⟨d,Φ,Ψ,z₀,U,W,E,ψ,q,hsiz,hzΦ,hU,hvU,hW,hzW,hWΦ,hE,hΦ.symm ▸ hxE,hψ,href,hpts,?_⟩
  intro μ hμ
  letI := hμ
  obtain ⟨b',Q',H',z,G,ρ',hr,hG,hoG,hsub,hz₀,_,hphase,hbSmooth,hQSmooth,hHSmooth,hHaar,hmarks⟩ :=
    smooth_full_jet_native_sampling_reserve μ j metric hm e C₀ d₀ hon hdim p₀ Ψ x t₀
      (hx.differentiableAt (by simp)) hΨ.differentiableAt q ξ V' hoV hcenter (fun w hw => hξ w (hV' hw).1)
      (b ∘ y) (Q ∘ y) (H ∘ y) (trace.congr_angle hsame)
      ((congrArg (fun u : StrongDual ℝ V =>
        nativePhysicalRatio j metric e C₀ d₀ u (b (y t₀)) (Q (y t₀)) (H (y t₀))) hcenterAngle).trans hit)
  refine ⟨b',Q',H',z,G,ρ',hr,hG,hbaseΨ ▸ hoG,(fun w hw => (hV' (hsub hw)).1),hz₀.trans hbaseΨ,hphase,hbSmooth,hQSmooth,hHSmooth,hbaseΨ ▸ hHaar,?_⟩
  intro p hp C hC D hD
  obtain ⟨hg,hreg,hq,hb,hQ,hcorrection⟩ := hmarks p hp C hC D hD
  obtain ⟨hdom,hσ',hpos⟩ := hV' (hsub hg)
  exact ⟨hg,hreg,(hpts _ hdom.1 _ hdom.2).2.1,hexact _ hdom.1 _ hdom.2,hσ',hpos,hq,hb,hQ,hcorrection⟩
/-- The original sampling statement uses the very same smooth frames,
Hessian, section and measure window. -/
theorem exists_native_full_jet_gaussian_sampling {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hon : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : C₀.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C₀ (chart (1,0)) (chart (1,0)) σ)
    (hcor : finrank ℝ (mixedStressPencil j C₀ (chart (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ (chart (1,0)))).comp
      ((mixedStressRieszPencil j C₀).comp (affineAngularSlice chart slice))))
    (b₁ b₂ : (mixedStressRieszPencil j C₀ (chart (1,0))).ker)
    (target : Basis κ ℝ (mixedStressRieszPencil j C₀ (chart (1,0))).rangeᗮ)
    (hgood :
      let u := chart (1,0)
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C₀ d₀ e u b₁ row
      let B := materialShapeTables j metric C₀ d₀ e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧ ∃ a : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i a))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (p₀ : A) (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base) :
    let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
    let Raw := A × J
    let v₀ : Raw := (p₀,(C₀,d₀))
    let rank := fun v : Raw => fun y : P => finrank ℝ (mixedStressPencil j v.2.1 (chart (1,y))).ker
    ∃ d : ℕ,
      let Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
      ∃ Φ : OpenPartialHomeomorph Z {v : P // rank v₀ v = 2}, ∃ Ψ : P → Z, ∃ z₀ : Z,
      ∃ U : Set Raw, ∃ W : Set Z, ∃ X : Set P, ∃ ψ : Raw × Z → P, ∃ q : ℚ,
        finrank ℝ Z + 5 = finrank ℝ V ∧ z₀ ∈ Φ.source ∧ IsOpen U ∧ v₀ ∈ U ∧ IsOpen W ∧
        z₀ ∈ W ∧ W ⊆ Φ.source ∧ IsOpen X ∧ (Φ z₀).val ∈ X ∧ ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
        (∀ z ∈ W, ψ (v₀,z) = (Φ z).val) ∧
        (∀ v ∈ U, ∀ z ∈ W, ψ (v,z) ∈ X ∧ Ψ (ψ (v,z)) = z ∧ ∀ y ∈ X, (rank v y = 2 ∧ Ψ y = z) ↔ ψ (v,z) = y) ∧
        ∀ μ : Measure Z, IsAddHaarMeasure μ →
        ∃ b : Raw × Z → Fin 2 → StrongDual ℝ V, ∃ Q : Raw × Z → Fin 2 → S,
        ∃ H : Raw × Z → Matrix ι ι ℂ, ∃ z : Raw → Z, ∃ G : Set (Raw × Z), ∃ ρ : ℝ,
          let ξ := fun w => chart (1,ψ w)
          let rate := fun w : Raw × Z => nativePhysicalRatio j metric e w.1.2.1 w.1.2.2 (ξ w) (b w) (Q w) (H w)
          0 < ρ ∧ IsOpen G ∧ (v₀,z₀) ∈ G ∧ G ⊆ U ×ˢ W ∧ z v₀ = z₀ ∧
          (∀ w ∈ G, NativePhysicalSampleAt j metric e w.1.2.1 w.1.2.2 (ξ w) (b w) (Q w) (H w) ∧ ContDiffAt ℝ ∞ rate w) ∧
          (∀ support : Set Z, IsCompact support → NativeHaarSampling μ rate v₀ z₀ G support) ∧
          ∀ p : A, dist p p₀ ≤ ρ → ∀ C : S →L[ℝ] N, ‖C-C₀‖ ≤ ρ → ∀ D : V →L[ℝ] S →L[ℝ] N,
          ‖D-d₀‖ ≤ ρ →
            let v : Raw := (p,(C,D))
            let w := (v,z v)
            let T := nativePhysicalPair j metric e C D (ξ w) (b w) (Q w)
            w ∈ G ∧ ContDiffAt ℝ ∞ z v ∧ Ψ (ψ w) = z v ∧ rank v (ψ w) = 2 ∧
            rankQKernelGraph C₀ C σ ∈ C.ker ∧
            0 < sign * mixedStressCovector j (ξ w) (ξ w) (rankQKernelGraph C₀ C σ) ∧
            rate w = quadraticSurd q ∧ (∀ i, mixedStressPencil j C (ξ w) (b w i) = 0) ∧
            (∀ i, Q w i ∈ C.ker ∧ ∀ y, mixedStressCovector j (ξ w) y (Q w i) = 0) ∧
            OpenedScalarCorrection e (ξ w) (H w) T.1 T.2 := by
  intro J Raw v₀ rank
  obtain ⟨d,Φ,Ψ,z₀,U,W,X,ψ,q,hsize,hsource,hU,ho,hW,hz,hWsource,hX,hXzero,hψ,href,hpoint,hfamily⟩ :=
    exists_smooth_native_full_jet_gaussian_sampling hr j metric hm e C₀ d₀ hon hdim chart slice σ sign
      hsign hcor hn b₁ b₂ target hgood g p₀ base hbase
  refine ⟨d,Φ,Ψ,z₀,U,W,X,ψ,q,hsize,hsource,hU,ho,hW,hz,hWsource,hX,hXzero,hψ,href,hpoint,?_⟩
  intro μ hμ
  obtain ⟨b,Q,H,z,G,ρ,hρ,hG,hcenter,hsub,hz₀,hphase,_,_,_,hhaar,hmarks⟩ := hfamily μ hμ
  exact ⟨b,Q,H,z,G,ρ,hρ,hG,hcenter,hsub,hz₀,hphase,hhaar,hmarks⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_native_full_jet_gaussian_sampling

#print axioms CriticalEmbedding.SignedPencils.P04.exists_smooth_native_full_jet_gaussian_sampling
