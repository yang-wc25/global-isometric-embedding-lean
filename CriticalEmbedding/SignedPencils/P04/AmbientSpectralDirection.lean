import CriticalEmbedding.SignedPencils.P04.OrdinaryFrameRatio

/-! # A genuine angular derivative of the ambient physical spectrum

The compact opening window chooses an ordinary angle at a quadratic
irrational ratio. The curve and the local ambient phase use the same
kernel rows at that angle. Equality of their physical ratio germs
transports the strictly positive time derivative to the ambient
differential in the tangent direction of the ordinary stratum.
-/

noncomputable section
open Set Filter Module Topology GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1
open scoped InnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N P K ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def ambientFrameRatio (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (b : P → Fin 2 → StrongDual ℝ V) (Q : P → Fin 2 → S) (g₀ : ℂ) (g : P → ℂ)
    (H : P → Matrix ι ι ℂ) (x : P) : ℝ :=
  let U := openedRightTable (fun i => (fullShapeJetTable j metric e (C,dC) (chart (1,x)) (b x i) (Q x)).1)
  let Z := sqrtWeightedColumns (phaseImaginaryWeight (H x)) (rightChartColumns (rightChartColumns U g₀) (g x))
  spectralRatio (gramCross Z) (gramDet Z)

/-- A positive angular differential evaluated on the actual curve through
the ordinary hit in the nominated slice. The witness includes the Gaussian,
finite quadratic jet test, positive graph, and signed ordinary neighborhood
at that same angle. -/
def AmbientSpectralDirectionOn (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ) (path : ℝ → K) (t₀ : ℝ) : Prop :=
  ∃ b : P → Fin 2 → StrongDual ℝ V, ∃ Q : P → Fin 2 → S,
    ∃ g₀ : ℂ, ∃ g : P → ℂ, ∃ H : P → Matrix ι ι ℂ, ∃ q : ℚ, ∃ c : ℝ,
      let x := fun t => slice (path t)
      let R := ambientFrameRatio j metric C dC e chart b Q g₀ g H
      AmbientOrdinaryPhaseAt r j metric C dC e chart σ sign (x t₀) b Q g₀ g H q c ∧
      ContDiffAt ℝ ∞ x t₀ ∧
      (∀ᶠ t in 𝓝 t₀, finrank ℝ (mixedStressPencil j C (chart (1,x t))).ker = 2) ∧
      0 < deriv (fun t => R (x t)) t₀ ∧ 0 < fderiv ℝ R (x t₀) (deriv x t₀)

def AmbientOrdinarySpectralDirection (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ) : Prop :=
  ∃ path : ℝ → K, ∃ t₀ : ℝ, AmbientSpectralDirectionOn r j metric C dC e chart slice σ sign path t₀

theorem transverse_ambient_direction_of_guarded_window (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ) (U : Set P)
    (hosts : ∀ x ∈ U, finrank ℝ (mixedStressPencil j C (chart (1,x))).ker = 2 →
      AmbientOrdinaryJetHost r j C chart σ sign x)
    (b₀ : Fin 2 → StrongDual ℝ V) (δ : ℝ)
    (win : FullShapeSpectralWindow j metric e C dC (chart (1,0)) (affineAngularSlice chart slice)
      σ sign b₀ δ ((fun v => (chart.symm v).2) ⁻¹' U)) :
    ∃ path : ℝ → K, ∃ t₀ : ℝ,
      AmbientSpectralDirectionOn r j metric C dC e chart slice σ sign path t₀ ∧
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,slice (path t₀))))).comp
        ((mixedStressRieszPencil j C).comp (chart.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ P)))) := by
  obtain ⟨p,b,Q,g,H,τ,q,L,T,η,ρ,μ,k,_,_,_,_,_,hρ,hμ,_,window⟩ := win
  let s := ρ/2
  let y := ((C,dC),s)
  let z := fun t : ℝ => (y,t)
  let t₀ := τ y
  let x := fun t => slice (p (z t))
  let θ := fun t => chart (1,x t)
  have hang (t : ℝ) :
      chart (1,0) + affineAngularSlice chart slice (p (((C,dC),s),t)) = θ t :=
    affineAngularSlice_add chart slice _
  obtain ⟨_,_,_,_,_,_,point,hτ,hhit,_,_,_,hGaussian⟩ :=
    window (C,dC) (by simpa using hρ.le) s (half_pos hρ) (half_le_self hρ.le)
  have inInterval : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo L T := isOpen_Ioo.mem_nhds hτ
  have hevent : ∀ᶠ t in 𝓝 t₀, t ∈ Icc L T :=
    inInterval.mono fun t ht => ⟨ht.1.le,ht.2.le⟩
  have hpoint := point
  have h₀ := hpoint t₀ ⟨hτ.1.le,hτ.2.le⟩
  obtain ⟨hθ,hbs,hQs,h₂,hsg,hb,hQ,hgs,hg,hΩ,hd,hdne,hHs,hs,hHU,hHpos,hgram,_,hslope,hsmall,_,hguard⟩ := h₀
  have hz : ContDiff ℝ ∞ z := contDiff_const.prodMk contDiff_id
  have hθs : ContDiffAt ℝ ∞ θ t₀ := by
    simpa only [Function.comp_def,z,y,hang] using (hθ.comp t₀ hz.contDiffAt)
  have hx : ContDiffAt ℝ ∞ x t₀ := by
    have hh := contDiff_snd.contDiffAt.comp t₀ (chart.symm.contDiff.contDiffAt.comp t₀ hθs)
    simpa only [Function.comp_def,θ,ContinuousLinearEquiv.symm_apply_apply] using hh
  have h₂' : finrank ℝ (mixedStressPencil j C (θ t₀)).ker = 2 := hang t₀ ▸ h₂
  have hU₀ : x t₀ ∈ U := by
    change (chart.symm (chart (1,0) + affineAngularSlice chart slice (p (z t₀)))).2 ∈ U at hguard
    simpa only [z,y,hang,θ,ContinuousLinearEquiv.symm_apply_apply] using hguard
  have seed : OrdinarySpectralSeed r j metric C dC e chart σ sign (x t₀) (b (z t₀)) (Q (z t₀))
      (g (z t₀)) (H (z t₀)) q := by
    have hsg' : 0 < sign * mixedStressPencil j C (θ t₀) (θ t₀) σ := by
      change 0 < sign * mixedStressCovector j (θ t₀) (θ t₀) (σ : S)
      simpa only [z,y,hang,openedKernelGraph_self] using hsg
    exact ⟨hosts _ hU₀ h₂',h₂',hsg',by simpa only [z,y,hang] using hb,
      by simpa only [z,y,hang] using hQ,hg,by simpa only [z,y,hang] using hΩ,by simpa only [z,y,hang] using hgram,
      by simpa only [z,y,hang] using hd,by simpa only [z,y,hang] using hdne,
      by simpa only [z,y,hang] using hhit,by simpa only [z,y,hang] using hGaussian⟩
  obtain ⟨b',Q',g',H',c,heb,heQ,heH,hbc,hphase⟩ :=
    exists_ambient_phase_at_elected_rows r j metric hm C dC e hC chart σ sign (x t₀) _ _ _ _ _ seed
  let g₀ := g (z t₀)
  let a := fun t => realRowsOfChart (b (z t)) (g (z t))
  let a' := fun t => realRowsOfChart (realRowsOfChart (b' (x t)) g₀) (g' (x t))
  let X := fun t (v : Fin 2 → StrongDual ℝ V) (f : Fin 2 → S) =>
    openedRightTable (fun i => (fullShapeJetTable j metric e (C,dC) (θ t) (v i) f).1)
  let F := fun t (v : Fin 2 → StrongDual ℝ V) (f : Fin 2 → S) =>
    openedRightTable (fun i => (fullShapeJetTable j metric e (C,dC) (θ t) (v i) f).2)
  have hX (t) (v : Fin 2 → StrongDual ℝ V) (f : Fin 2 → S) (w : ℂ) :
      X t (realRowsOfChart v w) f = rightChartColumns (X t v f) w :=
    (opened_fullShapeJetTable_chart j metric C dC e (θ t) v f w).1
  have hF (t) (v : Fin 2 → StrongDual ℝ V) (f : Fin 2 → S) (w : ℂ) :
      F t (realRowsOfChart v w) f = rightChartColumns (F t v f) w :=
    (opened_fullShapeJetTable_chart j metric C dC e (θ t) v f w).2
  have hnode : ∀ᶠ t in 𝓝 t₀, finrank ℝ (mixedStressPencil j C (θ t)).ker = 2 := by
    filter_upwards [hevent] with t ht
    rw [← hang t]
    exact (hpoint t ht).2.2.2.1
  have host := hphase.2.2.2.2.2
  have halong := ((hx.continuousAt.tendsto.eventually host).and hnode).mono fun t ht => ht.1 ht.2
  have hbref : a' t₀ = a t₀ := by simp only [a',a,hphase.2.1,realRowsOfChart_zero,heb,g₀]
  have hcs (i : Fin 2) : ContinuousAt (fun t => a t i) t₀ ∧ ContinuousAt (fun t => a' t i) t₀ ∧
      ContinuousAt (fun t => Q (z t) i) t₀ ∧ ContinuousAt (fun t => Q' (x t) i) t₀ := by
    have hg' := halong.self_of_nhds.2.2.2.1.continuousAt.comp hx.continuousAt
    exact ⟨realRowsOfChart_continuousAt _ _ _ (fun k => (hbs k).continuousAt.comp hz.continuous.continuousAt)
        (hgs.continuousAt.comp hz.continuous.continuousAt) i,
      realRowsOfChart_continuousAt _ _ _ (fun k => realRowsOfChart_continuousAt _ _ _
        (fun n => (hbc n).1.comp hx.continuousAt) continuousAt_const k) hg' i,
      (hQs i).continuousAt.comp hz.continuous.continuousAt,(hbc i).2.comp hx.continuousAt⟩
  have hker : ∀ᶠ t in 𝓝 t₀, finrank ℝ (mixedStressPencil j C (θ t)).ker = 2 ∧
      (∀ i, mixedStressPencil j C (θ t) (a t i) = 0 ∧ mixedStressPencil j C (θ t) (a' t i) = 0) ∧
      (∀ i, Q (z t) i ∈ C.ker ∧ ∀ β, mixedStressCovector j (θ t) β (Q (z t) i) = 0) ∧
      ∀ i, Q' (x t) i ∈ C.ker ∧ ∀ β, mixedStressCovector j (θ t) β (Q' (x t) i) = 0 := by
    filter_upwards [hevent,hnode,halong] with t ht ht₂ hh
    obtain ⟨_,_,_,_,_,hr,hq,_⟩ := hpoint t ht
    have hrr (i) : b (z t) i ∈ (mixedStressPencil j C (θ t)).ker := by
      change mixedStressPencil j C (θ t) _ = 0
      rw [← hang t]
      exact hr i
    have hrr' (i) : b' (x t) i ∈ (mixedStressPencil j C (θ t)).ker := hh.1 i
    have hinner := realRowsOfChart_mem _ (b' (x t)) g₀ hrr'
    refine ⟨ht₂,fun i => ⟨realRowsOfChart_mem _ _ _ hrr i,
      realRowsOfChart_mem _ _ (g' (x t)) hinner i⟩,?_,hh.2.1⟩
    rw [← hang t]
    exact hq
  have foldX (t) (v : Fin 2 → StrongDual ℝ V) (f : Fin 2 → S) :
      openedRightTable (fun i => (fullShapeJetTable j metric e (C,dC) (θ t) (v i) f).1) = X t v f := rfl
  have foldF (t) (v : Fin 2 → StrongDual ℝ V) (f : Fin 2 → S) :
      openedRightTable (fun i => (fullShapeJetTable j metric e (C,dC) (θ t) (v i) f).2) = F t v f := rfl
  have hcompare := actual_ordinary_curve_ratio_deriv_eq j metric C dC e hC hdim θ a a' (Q ∘ z) (Q' ∘ x)
    (H ∘ z) (H' ∘ x) t₀ hbref heQ hcs hker (by
      dsimp only
      simp only [Function.comp_apply,foldX,foldF,a,a',hX,hF]
      constructor
      · simpa only [z,y,hang t₀] using hgram
      · filter_upwards [hevent,halong] with t ht hh
        obtain ⟨_,_,_,_,_,_,_,_,_,hΩ,_,hd,_,hs,hHU,hHp,_⟩ := hpoint t ht
        obtain ⟨_,_,_,_,_,hs',hHU',hHp',hΩ',_⟩ := hh
        have him : (phaseRowGram (rightChartColumns (X t (b (z t)) (Q (z t))) (g (z t)))
            (rightChartColumns (F t (b (z t)) (Q (z t))) (g (z t))) 0 1).im ≠ 0 := by
          intro he
          have hn : ((-4 * (phaseRowGram (rightChartColumns (X t (b (z t)) (Q (z t))) (g (z t)))
              (rightChartColumns (F t (b (z t)) (Q (z t))) (g (z t))) 0 1).im : ℝ) : ℂ) ≠ 0 := by
            simpa only [z,y,hang t] using hd
          exact hn (by simp only [he,mul_zero,Complex.ofReal_zero])
        exact ⟨by simpa only [z,y,hang t] using hΩ,him,hΩ',hs,by simpa only [z,y,hang t] using hHU,hHp,hs',hHU',hHp'⟩)
  let R := ambientFrameRatio j metric C dC e chart b' Q' g₀ g' H'
  let R₀ := fun t =>
    let Z := sqrtWeightedColumns (phaseImaginaryWeight (H (z t)))
      (rightChartColumns (X t (b (z t)) (Q (z t))) (g (z t)))
    spectralRatio (gramCross Z) (gramDet Z)
  have he : deriv (fun t => R (x t)) t₀ = deriv R₀ t₀ := by
    dsimp only at hcompare
    have hderiv := hcompare.2
    simp only [Function.comp_apply,foldX,a,a',hX] at hderiv
    simpa only [R,R₀,ambientFrameRatio,X,θ] using hderiv
  have hpos : 0 < deriv (fun t => R (x t)) t₀ := by
    rw [he]
    exact hμ.trans (by simpa only [z,y,hang] using hslope)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hR⟩ := halong.self_of_nhds
  have hRR : ContDiffAt ℝ ∞ R (x t₀) := hR
  have hf := ((hRR.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
    (hx.differentiableAt (by simp)).hasDerivAt).deriv
  have hdf : deriv (fun t => R (x t)) t₀ = fderiv ℝ R (x t₀) (deriv x t₀) := hf
  refine ⟨p ∘ z,t₀,⟨b',Q',g₀,g',H',q,c,hphase,hx,hnode,hpos,hdf ▸ hpos⟩,?_⟩
  intro M
  have hs : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (θ t₀))).comp
      ((mixedStressRieszPencil j C).comp (affineAngularSlice chart slice))) := by
    rw [← hang t₀]
    exact hsmall
  obtain ⟨v,hv⟩ := hs M
  exact ⟨slice v,hv⟩
theorem ambient_direction_of_guarded_window (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ) (U : Set P)
    (hosts : ∀ x ∈ U, finrank ℝ (mixedStressPencil j C (chart (1,x))).ker = 2 →
      AmbientOrdinaryJetHost r j C chart σ sign x)
    (b₀ : Fin 2 → StrongDual ℝ V) (δ : ℝ)
    (win : FullShapeSpectralWindow j metric e C dC (chart (1,0)) (affineAngularSlice chart slice)
      σ sign b₀ δ ((fun v => (chart.symm v).2) ⁻¹' U)) :
    AmbientOrdinarySpectralDirection r j metric C dC e chart slice σ sign := by
  obtain ⟨p,t,h,_⟩ := transverse_ambient_direction_of_guarded_window r j metric hm C dC e hC hdim
    chart slice σ sign U hosts b₀ δ win
  exact ⟨p,t,h⟩

/-- The high-node rank and independent physical readings produce an ordinary
angular direction with strictly positive ambient spectral derivative. -/
theorem exists_transverse_ambient_spectral_direction_of_rank_and_readings {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (C : S →L[ℝ] N)
    (dC : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C (chart (1,0)) (chart (1,0)) σ)
    (hcor : finrank ℝ (mixedStressPencil j C (chart (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,0)))).comp
      ((mixedStressRieszPencil j C).comp (affineAngularSlice chart slice))))
    (b₁ b₂ : (mixedStressRieszPencil j C (chart (1,0))).ker)
    (target : Basis κ ℝ (mixedStressRieszPencil j C (chart (1,0))).rangeᗮ)
    (hgood :
      let u := chart (1,0)
      let red := (mixedStressRieszPencil j C u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C dC e u b₁ row
      let B := materialShapeTables j metric C dC e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
        ∃ h : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i h)) :
    ∃ path : ℝ → K, ∃ t₀ : ℝ,
      AmbientSpectralDirectionOn r j metric C dC e chart slice σ sign path t₀ ∧
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,slice (path t₀))))).comp
        ((mixedStressRieszPencil j C).comp (chart.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ P)))) := by
  let u := chart (1,0)
  let D := affineAngularSlice chart slice
  have hnfull : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
      (mixedStressRieszPencil j C)) := by
    intro Y
    obtain ⟨p,hp⟩ := hn Y
    exact ⟨D p,hp⟩
  obtain ⟨U,hU,hU₀,hhost,hquad,hmix⟩ :=
    exists_signed_angular_jet_host_neighborhood hr j C hC hdim chart σ sign hsign hcor hnfull
  let guard := (fun v : StrongDual ℝ V => (chart.symm v).2) ⁻¹' U
  have hopen : IsOpen guard := hU.preimage (continuous_snd.comp chart.symm.continuous)
  have hmem : u ∈ guard := by simpa [guard,u] using hU₀
  obtain ⟨b,_,win⟩ := exists_full_shape_spectral_time_of_rank_and_readings_in j metric hm e C dC hC hdim
    u D σ sign hsign hn b₁ b₂ target hgood zero_lt_one guard (hopen.mem_nhds hmem)
  exact transverse_ambient_direction_of_guarded_window r j metric hm C dC e hC hdim chart slice σ sign U
    (fun x hx h₂ => hhost x ⟨hx,h₂⟩) _ 1 win

theorem exists_ambient_spectral_direction_of_rank_and_readings {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (C : S →L[ℝ] N)
    (dC : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C (chart (1,0)) (chart (1,0)) σ)
    (hcor : finrank ℝ (mixedStressPencil j C (chart (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,0)))).comp
      ((mixedStressRieszPencil j C).comp (affineAngularSlice chart slice))))
    (b₁ b₂ : (mixedStressRieszPencil j C (chart (1,0))).ker)
    (target : Basis κ ℝ (mixedStressRieszPencil j C (chart (1,0))).rangeᗮ)
    (hgood :
      let u := chart (1,0)
      let red := (mixedStressRieszPencil j C u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C dC e u b₁ row
      let B := materialShapeTables j metric C dC e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
        ∃ h : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i h)) :
    AmbientOrdinarySpectralDirection r j metric C dC e chart slice σ sign := by
  obtain ⟨p,t,h,_⟩ := exists_transverse_ambient_spectral_direction_of_rank_and_readings hr j metric hm e
    C dC hC hdim chart slice σ sign hsign hcor hn b₁ b₂ target hgood
  exact ⟨p,t,h⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_ambient_spectral_direction_of_rank_and_readings
