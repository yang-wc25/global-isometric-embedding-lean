import CriticalEmbedding.SignedPencils.P04.MovingHostSublevel
import CriticalEmbedding.SignedPencils.P04.MovingHostCoverage

/-! # The perturbed physical Gaussian lies in the same moving angular host

The shape, its first material derivative and the Schur opening may all
vary. The spectral time and the host coordinate refer to the same actual
ordinary angle. The positive graph, the divisor floor, and the sublevel
estimate therefore apply on one family of marked data.
-/

noncomputable section
open Set Filter Topology Module MeasureTheory Measure GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise ComplexOrder

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N P K ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Physical tables, Hessian and divisor reserve computed at the stated
angle of the actual full jet. -/
def ActualGaussianSpectralMark (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (jet : (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))
    (ξ : StrongDual ℝ V) (q : ℚ) (k : ℝ) (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S)
    (g : ℂ) (H : Matrix ι ι ℂ) : Prop :=
    let tab := fun i => fullShapeJetTable j metric e jet ξ (b i) Q
    let U := rightChartColumns (openedRightTable (fun i => (tab i).1)) g
    let F := rightChartColumns (openedRightTable (fun i => (tab i).2)) g
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) U
    finrank ℝ (mixedStressPencil j jet.1 ξ).ker = 2 ∧
    (∀ i, mixedStressPencil j jet.1 ξ (b i) = 0) ∧
    (∀ i, Q i ∈ jet.1.ker ∧ ∀ β, mixedStressCovector j ξ β (Q i) = 0) ∧
    ‖g‖ < 1 ∧ phaseCompatibilityMatrix U F = 0 ∧ (phaseRowGram U F).PosDef ∧
    spectralRatio (gramCross Z) (gramDet Z) = quadraticSurd q ∧
    (∀ n m : ℕ, k / ((n:ℝ)+1)^2 ≤ |((n:ℝ)+1) * spectralPlus (gramCross Z) (gramDet Z) +
      ((m:ℝ)+1) * spectralMinus (gramCross Z) (gramDet Z)|) ∧
    OpenedScalarCorrection e ξ H U F

/-- Retain the moving hitting angle of the reference spectral window. Its
central angle has the fixed ordinary host and four real angular pivots.
The same quadratic irrational and divisor reserve hold throughout the
joint neighborhood of full jets and opening sizes. -/
theorem exists_moving_gaussian_mark_with_guard (good : P → Prop) (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ) (U : Set P)
    (hosts : ∀ x ∈ U, finrank ℝ (mixedStressPencil j C (chart (1,x))).ker = 2 →
      good x)
    (b₀ : Fin 2 → StrongDual ℝ V) (δ : ℝ)
    (win : FullShapeSpectralWindow j metric e C dC (chart (1,0)) (affineAngularSlice chart slice)
      σ sign b₀ δ ((fun v => (chart.symm v).2) ⁻¹' U)) :
    let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
    ∃ p : (J × ℝ) × ℝ → K, ∃ τ : J × ℝ → ℝ, ∃ s k : ℝ, ∃ q : ℚ,
      let o := ((C,dC),s)
      let x := fun y => slice (p (y,τ y))
      0 < s ∧ 0 < k ∧ ContDiffAt ℝ ∞ τ o ∧ ContDiffAt ℝ ∞ x o ∧
      good (x o) ∧
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,x o)))).comp
        ((mixedStressRieszPencil j C).comp (chart.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ P)))) ∧
      ∃ b : J × ℝ → Fin 2 → StrongDual ℝ V, ∃ Q : J × ℝ → Fin 2 → S, ∃ g : J × ℝ → ℂ,
        ∃ H : J × ℝ → Matrix ι ι ℂ,
        ∀ᶠ y in 𝓝 o, ContDiffAt ℝ ∞ τ y ∧ ContDiffAt ℝ ∞ x y ∧
          (∀ i, ContDiffAt ℝ ∞ (fun w => b w i) y ∧ ContDiffAt ℝ ∞ (fun w => Q w i) y) ∧
          ContDiffAt ℝ ∞ g y ∧ ContDiffAt ℝ ∞ H y ∧
          ActualGaussianSpectralMark j metric e y.1 (chart (1,x y)) q k (b y) (Q y) (g y) (H y) := by
  obtain ⟨p,b,Q,g,H,τ,q,L,T,η,ρ,μ,k,_,_,_,_,_,hρ,_,hk,window⟩ := win
  let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
  let s := ρ/2
  let o : J × ℝ := ((C,dC),s)
  let tick := fun y : J × ℝ => (y,τ y)
  let x := fun y => slice (p (tick y))
  let u := chart (1,0)
  let D := affineAngularSlice chart slice
  let θ := fun z => u + D (p z)
  have hang (z) : θ z = chart (1,slice (p z)) := affineAngularSlice_add chart slice _
  have hparam : ∀ᶠ y in 𝓝 o, dist y.1 (C,dC) ≤ ρ ∧ 0 < y.2 ∧ y.2 ≤ ρ := by
    have h1 := continuous_fst.continuousAt (x := o) |>.eventually (Metric.ball_mem_nhds (C,dC) hρ)
    have h2 := continuous_snd.continuousAt (x := o) |>.eventually (Ioo_mem_nhds (half_pos hρ) (half_lt_self hρ))
    exact (h1.and h2).mono fun y hy => ⟨(Metric.mem_ball.mp hy.1).le,hy.2.1,hy.2.2.le⟩
  have hwork (y : J × ℝ) (hy : dist y.1 (C,dC) ≤ ρ ∧ 0 < y.2 ∧ y.2 ≤ ρ) :=
    window y.1 hy.1 y.2 hy.2.1 hy.2.2
  have hnear : ∀ᶠ y in 𝓝 o, ContDiffAt ℝ ∞ τ y ∧ ContDiffAt ℝ ∞ x y ∧
      (∀ i, ContDiffAt ℝ ∞ (fun w => b (tick w) i) y ∧ ContDiffAt ℝ ∞ (fun w => Q (tick w) i) y) ∧
      ContDiffAt ℝ ∞ (g ∘ tick) y ∧ ContDiffAt ℝ ∞ (H ∘ tick) y ∧
      ActualGaussianSpectralMark j metric e y.1 (chart (1,x y)) q k (b (tick y)) (Q (tick y)) (g (tick y)) (H (tick y)) := by
    filter_upwards [hparam] with y hy
    obtain ⟨_,_,_,hτ,_,_,point,ht,hhit,_,_,hdiv,hgauss⟩ := hwork y hy
    obtain ⟨hθ,hb,hQ,h₂,_,hr,hl,hgs,hg,hΩ,_,_,hHs,_,_,_,hgram,_⟩ := point (τ y) ⟨ht.1.le,ht.2.le⟩
    have htick : ContDiffAt ℝ ∞ tick y := contDiffAt_id.prodMk hτ
    have hc : ContDiffAt ℝ ∞ (fun v => θ (tick v)) y :=
      ContDiffAt.comp (f := tick) (g := θ) y hθ htick
    have hx : ContDiffAt ℝ ∞ x y := by
      have h : ContDiffAt ℝ ∞ (fun v => (chart.symm (θ (tick v))).2) y :=
        contDiff_snd.contDiffAt.comp y (chart.symm.contDiff.contDiffAt.comp y hc)
      simpa only [hang,ContinuousLinearEquiv.symm_apply_apply] using h
    have frames (i : Fin 2) : ContDiffAt ℝ ∞ (fun w => b (tick w) i) y ∧
        ContDiffAt ℝ ∞ (fun w => Q (tick w) i) y :=
      ⟨ContDiffAt.comp (f := tick) (g := fun z => b z i) y (hb i) htick,
       ContDiffAt.comp (f := tick) (g := fun z => Q z i) y (hQ i) htick⟩
    have mark : ActualGaussianSpectralMark j metric e y.1 (θ (tick y)) q k
        (b (tick y)) (Q (tick y)) (g (tick y)) (H (tick y)) :=
      ⟨h₂,hr,hl,hg,hΩ,hgram,hhit,hdiv,hgauss⟩
    have angle : θ (tick y) = chart (1,x y) := hang (tick y)
    exact ⟨hτ,hx,frames,ContDiffAt.comp (f := tick) (g := g) y hgs htick,
      ContDiffAt.comp (f := tick) (g := H) y hHs htick,angle ▸ mark⟩
  obtain ⟨_,_,_,_,_,_,point,ht,_⟩ := hwork o hparam.self_of_nhds
  obtain ⟨_,_,_,h₂,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_,hguard⟩ := point (τ o) ⟨ht.1.le,ht.2.le⟩
  have hU : x o ∈ U := by
    change (chart.symm (θ (tick o))).2 ∈ U at hguard
    simpa only [hang,ContinuousLinearEquiv.symm_apply_apply] using hguard
  have h₂' : finrank ℝ (mixedStressPencil j C (chart (1,x o))).ker = 2 := hang (tick o) ▸ h₂
  refine ⟨p,τ,s,k,q,half_pos hρ,hk,hnear.self_of_nhds.1,hnear.self_of_nhds.2.1,hosts _ hU h₂',?_,b ∘ tick,Q ∘ tick,g ∘ tick,H ∘ tick,hnear⟩
  intro M
  have hn' : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,x o)))).comp
      ((mixedStressRieszPencil j C).comp D)) := hang (tick o) ▸ hn
  obtain ⟨v,hv⟩ := hn' M
  exact ⟨slice v,hv⟩

theorem exists_moving_gaussian_mark_in_guard (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ) (U : Set P)
    (hosts : ∀ x ∈ U, finrank ℝ (mixedStressPencil j C (chart (1,x))).ker = 2 →
      AmbientOrdinaryJetHost r j C chart σ sign x)
    (b₀ : Fin 2 → StrongDual ℝ V) (δ : ℝ)
    (win : FullShapeSpectralWindow j metric e C dC (chart (1,0)) (affineAngularSlice chart slice)
      σ sign b₀ δ ((fun v => (chart.symm v).2) ⁻¹' U)) :
    let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
    ∃ p : (J × ℝ) × ℝ → K, ∃ τ : J × ℝ → ℝ, ∃ s k : ℝ, ∃ q : ℚ,
      let o := ((C,dC),s)
      let x := fun y => slice (p (y,τ y))
      0 < s ∧ 0 < k ∧ ContDiffAt ℝ ∞ τ o ∧ ContDiffAt ℝ ∞ x o ∧
      AmbientOrdinaryJetHost r j C chart σ sign (x o) ∧
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,x o)))).comp
        ((mixedStressRieszPencil j C).comp (chart.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ P)))) ∧
      ∃ b : J × ℝ → Fin 2 → StrongDual ℝ V, ∃ Q : J × ℝ → Fin 2 → S, ∃ g : J × ℝ → ℂ,
        ∃ H : J × ℝ → Matrix ι ι ℂ,
        ∀ᶠ y in 𝓝 o, ContDiffAt ℝ ∞ τ y ∧ ContDiffAt ℝ ∞ x y ∧
          (∀ i, ContDiffAt ℝ ∞ (fun w => b w i) y ∧ ContDiffAt ℝ ∞ (fun w => Q w i) y) ∧
          ContDiffAt ℝ ∞ g y ∧ ContDiffAt ℝ ∞ H y ∧
          ActualGaussianSpectralMark j metric e y.1 (chart (1,x y)) q k (b y) (Q y) (g y) (H y) :=
  exists_moving_gaussian_mark_with_guard (AmbientOrdinaryJetHost r j C chart σ sign) j metric C dC e
    chart slice σ sign U hosts b₀ δ win

/-- One angular chart contains the actual Gaussian spectral mark of every
nearby complete shape jet and opening size. Both the all-quadratic sublevel
bound and the scalar inverse use the displayed label in those coordinates. -/
def MovingGaussianHostHit (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ) : Prop :=
  let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
  ∃ d : ℕ,
    let Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
    ∃ ψ : (S →L[ℝ] N) × Z → P, ∃ z : Z, ∃ ρ δ : ℝ, ∃ p : (J × ℝ) × ℝ → K, ∃ τ : J × ℝ → ℝ,
      ∃ s k : ℝ, ∃ q : ℚ, ∃ loc : J × ℝ → Z, ∃ b : J × ℝ → Fin 2 → StrongDual ℝ V,
      ∃ Q : J × ℝ → Fin 2 → S, ∃ g : J × ℝ → ℂ, ∃ H : J × ℝ → Matrix ι ι ℂ,
      let o := ((C,dC),s)
      let x := fun y => slice (p (y,τ y))
      MovingOrdinarySublevelOn j C chart σ sign (x o) ψ z ρ δ ∧ 0 < s ∧ 0 < k ∧
      loc o = z ∧ ContinuousAt loc o ∧
      ∀ᶠ y in 𝓝 o, y.1.1 ∈ Metric.closedBall C ρ ∧ loc y ∈ Metric.ball z δ ∧
        ψ (y.1.1,loc y) = x y ∧ ContDiffAt ℝ ∞ τ y ∧ ContDiffAt ℝ ∞ x y ∧
        (∀ i, ContDiffAt ℝ ∞ (fun w => b w i) y ∧ ContDiffAt ℝ ∞ (fun w => Q w i) y) ∧
        ContDiffAt ℝ ∞ g y ∧ ContDiffAt ℝ ∞ H y ∧
        ActualGaussianSpectralMark j metric e y.1 (chart (1,ψ (y.1.1,loc y))) q k (b y) (Q y) (g y) (H y)

theorem moving_gaussian_host_hit_of_window {r : ℕ} (hr : 4 ≤ r) (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (hC : Function.Surjective C) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P)
    (σ : C.ker) (sign : ℝ) (U : Set P)
    (hosts : ∀ x ∈ U, finrank ℝ (mixedStressPencil j C (chart (1,x))).ker = 2 →
      AmbientOrdinaryJetHost r j C chart σ sign x)
    (b₀ : Fin 2 → StrongDual ℝ V) (δ₀ : ℝ)
    (win : FullShapeSpectralWindow j metric e C dC (chart (1,0)) (affineAngularSlice chart slice)
      σ sign b₀ δ₀ ((fun v => (chart.symm v).2) ⁻¹' U)) :
    MovingGaussianHostHit r j metric e C dC chart slice σ sign := by
  obtain ⟨p,τ,s,k,q,hs,hk,_,hx,hhost,hn,b,Q,g,H,hnear⟩ :=
    exists_moving_gaussian_mark_in_guard r j metric C dC e chart slice σ sign U hosts b₀ δ₀ win
  let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
  let o : J × ℝ := ((C,dC),s)
  let x := fun y : J × ℝ => slice (p (y,τ y))
  obtain ⟨d,ψ,z,δ,menu,n,c,hfloor,coord,hcoord,hcont,hcovered⟩ :=
    exists_covering_moving_ordinary_quadratic_floor r j C hC chart σ sign (x o) hn hhost
  obtain ⟨ρ,hbound⟩ := moving_ordinary_sublevel_on_of_quadratic_floor_on hr j C chart σ sign (x o)
    d ψ z δ menu n c hfloor
  let loc := fun y : J × ℝ => coord (y.1.1,x y)
  have hshape : ContinuousAt (fun y : J × ℝ => y.1.1) o := (continuous_fst.comp continuous_fst).continuousAt
  have hmap : ContinuousAt (fun y : J × ℝ => (y.1.1,x y)) o := hshape.prodMk hx.continuousAt
  have hloc : ContinuousAt loc o :=
    ContinuousAt.comp (f := fun y : J × ℝ => (y.1.1,x y)) (g := coord) hcont hmap
  have hcenter : loc o = z := hcoord
  have hball₀ : Metric.ball z δ ∈ 𝓝 (loc o) := by
    rw [hcenter]
    exact Metric.ball_mem_nhds z hbound.2.2.2.1
  have hball : ∀ᶠ y in 𝓝 o, loc y ∈ Metric.ball z δ := hloc.eventually hball₀
  have hCb := hshape.eventually (Metric.closedBall_mem_nhds C hbound.2.2.1)
  refine ⟨d,ψ,z,ρ,δ,p,τ,s,k,q,loc,b,Q,g,H,hbound,hs,hk,hcoord,hloc,?_⟩
  filter_upwards [hnear,hball,hCb,hmap.tendsto.eventually hcovered] with y hh hw hCw hcv
  obtain ⟨hτ,hx,he,hg,hH,hdata⟩ := hh
  have heq : ψ (y.1.1,loc y) = x y := hcv hdata.1
  exact ⟨hCw,hw,heq,hτ,hx,he,hg,hH,heq.symm ▸ hdata⟩

/-- The high-node physical inputs produce one joint local installation
window, including an actual coordinate of each moving Gaussian hit. -/
theorem exists_moving_gaussian_host_hit_of_rank_and_readings {r : ℕ} (hr : 4 ≤ r)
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
    MovingGaussianHostHit r j metric e C dC chart slice σ sign := by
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
  exact moving_gaussian_host_hit_of_window hr j metric C dC e hC chart slice σ sign U
    (fun x hx h₂ => hhost x ⟨hx,h₂⟩) _ 1 win

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_moving_gaussian_mark_in_guard
#print axioms CriticalEmbedding.SignedPencils.P04.exists_moving_gaussian_host_hit_of_rank_and_readings
