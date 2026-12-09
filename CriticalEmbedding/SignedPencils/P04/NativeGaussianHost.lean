import CriticalEmbedding.SignedPencils.P04.MovingSpectralHostHit
import CriticalEmbedding.NewBatch01.NativeOrdinaryFamily.Reference

/-! # The material Gaussian inside the immersed native ordinary chart

Nominate the ordinary angle inside the NativeOrdinaryFamily neighborhood
using the physical spectral crossing. The native angular inverse is
evaluated at that same crossing, including after the raw parameter moves.
Its partial differential is a left inverse of the moving chart differential.
-/
noncomputable section
open Set Filter Topology Module MeasureTheory Measure Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff Matrix.Norms.Elementwise InnerProductSpace ENNReal

namespace CriticalEmbedding.SignedPencils.P04

variable {Y P Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Compute the coordinate of a moving ordinary mark with the native
inverse itself. Fiberwise uniqueness identifies its image, and
differentiating the native inverse relation gives a left inverse.
Completeness of the coordinate space allows the inverse power series to
be recentered at nearby marks. -/
theorem native_coordinates_of_ordinary_path [CompleteSpace Z] (θ : Y → P) (y₀ : Y) (κ : Y → P → ℕ)
    (ψ : Y × Z → P) (Ψ : P → Z) (z₀ : Z) (U : Set Y) (W : Set Z) (X : Set P)
    (hU : IsOpen U) (hyU : y₀ ∈ U) (hW : IsOpen W) (hzW : z₀ ∈ W)
    (hX : IsOpen X) (hθX : θ y₀ ∈ X) (hψ : ContDiffOn ℝ ∞ ψ (U ×ˢ W))
    (hcenter : ψ (y₀,z₀) = θ y₀) (hinv : AnalyticAt ℝ Ψ (θ y₀))
    (hchart : ∀ y ∈ U, ∀ z ∈ W, ψ (y,z) ∈ X ∧ Ψ (ψ (y,z)) = z ∧
      ∀ v ∈ X, (κ y v = 2 ∧ Ψ v = z) ↔ ψ (y,z) = v)
    (hpath : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ θ y ∧ κ y (θ y) = 2) :
    let loc := Ψ ∘ θ
    loc y₀ = z₀ ∧ ∀ᶠ y in 𝓝 y₀, y ∈ U ∧ loc y ∈ W ∧ ψ (y,loc y) = θ y ∧
      ContDiffAt ℝ ∞ loc y ∧ (fderiv ℝ Ψ (θ y)).comp (fderiv ℝ (fun z => ψ (y,z)) (loc y)) =
        ContinuousLinearMap.id ℝ Z := by
  let loc := Ψ ∘ θ
  have hloc : loc y₀ = z₀ := by
    change Ψ (θ y₀) = z₀
    rw [← hcenter]
    exact (hchart y₀ hyU z₀ hzW).2.1
  have ht := hpath.self_of_nhds.1.continuousAt
  have hcont : ContinuousAt loc y₀ := hinv.continuousAt.comp ht
  have hw := hcont.eventually (hloc.symm ▸ hW.mem_nhds hzW)
  refine ⟨hloc,?_⟩
  filter_upwards [hpath,hU.mem_nhds hyU,hw,ht.eventually (hX.mem_nhds hθX),
    ht.tendsto.eventually hinv.eventually_analyticAt] with y hp hy hz hx hΨ
  have he : ψ (y,loc y) = θ y := ((hchart y hy (loc y) hz).2.2 (θ y) hx).mp ⟨hp.2,rfl⟩
  have hslice : ContDiffAt ℝ ∞ (fun z => ψ (y,z)) (loc y) := by
    have atPair : ContDiffAt ℝ ∞ ψ (y,loc y) :=
      hψ.contDiffAt ((hU.prod hW).mem_nhds (show (y,loc y) ∈ U ×ˢ W from ⟨hy,hz⟩))
    exact atPair.comp (loc y) (contDiffAt_const.prodMk contDiffAt_id)
  have hge : Ψ ∘ (fun z => ψ (y,z)) =ᶠ[𝓝 (loc y)] id := by
    filter_upwards [hW.mem_nhds hz] with z hzw
    exact (hchart y hy z hzw).2.1
  have hΨ' : DifferentiableAt ℝ Ψ (ψ (y,loc y)) := he.symm ▸ hΨ.differentiableAt
  have hD := hΨ'.hasFDerivAt.comp (loc y) (hslice.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hy,hz,he,hΨ.contDiffAt.comp y hp.1,?_⟩
  simpa only [he] using hD.unique ((hasFDerivAt_id (loc y)).congr_of_eventuallyEq hge)

variable {V S N K A M ι ι' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [FiniteDimensional ℝ P] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

private abbrev nativeChartCometric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (m₀ m : M) : QuadraticForm ℝ (StrongDual ℝ V) :=
  let Fib : M → Type _ := TangentSpace 𝓘(ℝ,V)
  let form : V →L[ℝ] StrongDual ℝ V := ContinuousLinearMap.inCoordinates V Fib
    (StrongDual ℝ V) (fun y : M => StrongDual ℝ (Fib y)) m₀ m m₀ m (g.inner m)
  LinearMap.BilinMap.toQuadraticMap (dualMetricInCoordinates form).toLinearMap₁₂

/-- At a high physical point satisfying the two cubic tests, the original
smooth raw family and its material jet produce a single native host.
The physical Gaussian uses the unnormalized covector inside the same
unit-cometric radial chart on which the Haar sublevel bound holds. -/
theorem exists_native_gaussian_host_of_rank_and_readings {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C : A → S →L[ℝ] N) (dC : A → V →L[ℝ] S →L[ℝ] N) (p₀ : A)
    {O : Set A} (hO : IsOpen O) (hpO : p₀ ∈ O) (hC : ContDiffOn ℝ ∞ C O) (hdC : ContDiffOn ℝ ∞ dC O)
    (hon : Function.Surjective (C p₀)) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : (C p₀).ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j (C p₀) (chart (1,0)) (chart (1,0)) σ)
    (hcor : finrank ℝ (mixedStressPencil j (C p₀) (chart (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j (C p₀) (chart (1,0)))).comp
      ((mixedStressRieszPencil j (C p₀)).comp (affineAngularSlice chart slice))))
    (b₁ b₂ : (mixedStressRieszPencil j (C p₀) (chart (1,0))).ker)
    (target : Basis ι' ℝ (mixedStressRieszPencil j (C p₀) (chart (1,0))).rangeᗮ)
    (hgood :
      let u := chart (1,0)
      let red := (mixedStressRieszPencil j (C p₀) u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let t₁ := materialShapeTables j metric (C p₀) (dC p₀) e u b₁ row
      let t₂ := materialShapeTables j metric (C p₀) (dC p₀) e u b₂ row
      let U := columnsOfRealImag t₁.1 t₂.1
      let F := columnsOfRealImag t₁.2 t₂.2
      9 ≤ ((phaseRowGram U F).map Complex.re).rank ∧ ∃ a : ι' → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms U F i a))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (base : A → M) (hbase : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base O) :
    let κ := fun (p : A) (v : P) => finrank ℝ (mixedStressPencil j (C p) (chart (1,v))).ker
    let G := fun p : A => nativeChartCometric g (base p₀) (base p)
    ∃ d : ℕ,
      let Z₀ := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
      ∃ H : OpenPartialHomeomorph Z₀ {v : P // κ p₀ v = 2}, ∃ Ψ : P → Z₀, ∃ z₀ : Z₀,
      ∃ U : Set A, ∃ W : Set Z₀, ∃ X : Set P, ∃ ψ : A × Z₀ → P, ∃ δ : ℝ,
      ∃ τ : A → ℝ, ∃ θ : A → P, ∃ q : ℚ, ∃ k : ℝ, ∃ b : A → Fin 2 → StrongDual ℝ V,
      ∃ Q : A → Fin 2 → S, ∃ root : A → ℂ, ∃ Hess : A → Matrix ι ι ℂ,
        let loc := Ψ ∘ θ
        let ξ := fun (p : A) (z : Z₀) => chart (1,ψ (p,z))
        let ν := fun (p : A) (z : Z₀) => (Real.sqrt (G p (ξ p z)))⁻¹ • ξ p z
        finrank ℝ Z₀ + 5 = finrank ℝ V ∧ z₀ ∈ H.source ∧ (H z₀).val = θ p₀ ∧
        IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ z₀ ∈ W ∧ W ⊆ H.source ∧ IsOpen X ∧ θ p₀ ∈ X ∧
        0 < δ ∧ IsCompact (Metric.closedBall z₀ δ) ∧ Metric.closedBall z₀ δ ⊆ W ∧
        ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧ (∀ z ∈ W, ψ (p₀,z) = (H z).val) ∧
        (∀ p ∈ U, ∀ z ∈ W, ψ (p,z) ∈ X ∧ Ψ (ψ (p,z)) = z ∧ ∀ y ∈ X, (κ p y = 2 ∧ Ψ y = z) ↔ ψ (p,z) = y) ∧
        (∀ p ∈ U, ∀ z ∈ W, G p (ν p z) = 1 ∧ (mixedStressPencil j (C p) (ν p z)).ker =
          (mixedStressPencil j (C p) (ξ p z)).ker ∧ finrank ℝ (mixedStressPencil j (C p) (ν p z)).ker = 2) ∧
        (∀ T : Set A, IsCompact T → T ⊆ U → ∀ μ : Measure Z₀, IsAddHaarMeasure μ →
          ∃ D ε : ℝ, ∃ m : ℕ, 0 < D ∧ 0 < ε ∧ 0 < m ∧ ∀ p ∈ T, ∀ q : QuadraticForm ℝ (StrongDual ℝ V),
            homogeneousCoefficientNorm (q.comp chart.toLinearMap) = 1 → ∀ t : ℝ, 0 < t → t < ε →
              μ {z ∈ Metric.closedBall z₀ δ | |q (ν p z)| ≤ t} ≤ ENNReal.ofReal (D * t ^ ((m:ℝ)⁻¹))) ∧
        0 < k ∧ loc p₀ = z₀ ∧ ∀ᶠ p in 𝓝 p₀, p ∈ U ∧ loc p ∈ Metric.ball z₀ δ ∧ ψ (p,loc p) = θ p ∧
          ContDiffAt ℝ ∞ τ p ∧ ContDiffAt ℝ ∞ θ p ∧ ContDiffAt ℝ ∞ loc p ∧
          (fderiv ℝ Ψ (θ p)).comp (fderiv ℝ (fun z => ψ (p,z)) (loc p)) = ContinuousLinearMap.id ℝ Z₀ ∧
          ActualGaussianSpectralMark j metric e (C p,dC p) (ξ p (loc p)) q k (b p) (Q p) (root p) (Hess p) := by
  intro κ G
  let u := chart (1,0)
  let D := affineAngularSlice chart slice
  have hfull : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j (C p₀) u)).comp (mixedStressRieszPencil j (C p₀))) := by
    intro T
    obtain ⟨v,hv⟩ := hn T
    exact ⟨D v,hv⟩
  obtain ⟨d,U₀,hU₀,h₀,_,hd,hosts⟩ := exists_native_ordinary_family_at_elected_mixedStress_angle
    (M := M) hr j C p₀ hO hpO hC hon hdim chart hcor hfull
  let guard := (fun v : StrongDual ℝ V => (chart.symm v).2) ⁻¹' U₀
  have mem : guard ∈ 𝓝 u := (hU₀.preimage (continuous_snd.comp chart.symm.continuous)).mem_nhds
    (by simpa [guard,u] using h₀)
  obtain ⟨b₀,_,hw⟩ := exists_full_shape_spectral_time_of_rank_and_readings_in j metric hm e
    (C p₀) (dC p₀) hon hdim u D σ sign hsign hn b₁ b₂ target hgood zero_lt_one guard mem
  obtain ⟨path,t,s,k,q,hs,hk,_,hθ,hu,_,b,Q,root,Hess,hnear⟩ := exists_moving_gaussian_mark_with_guard
    (fun y => y ∈ U₀ ∧ κ p₀ y = 2) j metric (C p₀) (dC p₀) e chart slice σ sign U₀
    (fun y hy h2 => ⟨hy,h2⟩) b₀ 1 hw
  let jet := fun p : A => ((C p,dC p),s)
  let angle := fun y => slice (path (y,t y))
  let θ := angle ∘ jet
  have hjet (p) (hp : p ∈ O) : ContDiffAt ℝ ∞ jet p :=
    ((hC.contDiffAt (hO.mem_nhds hp)).prodMk (hdC.contDiffAt (hO.mem_nhds hp))).prodMk contDiffAt_const
  have hactive := (hjet p₀ hpO).continuousAt.tendsto.eventually hnear
  have hψdir : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ θ p ∧ κ p (θ p) = 2 := by
    filter_upwards [hactive,hO.mem_nhds hpO] with p hp ho
    exact ⟨hp.2.1.comp p (hjet p ho),hp.2.2.2.2.2.1⟩
  obtain ⟨H,Ψ,z₀,hz₀,hcenter,hΨ,host⟩ := hosts (θ p₀) hu.1 hu.2
  obtain ⟨U,W,X,ψ,δ,hU,hpU,_,hW,hzW,hWH,hX,hθX,hδ,hK,hKW,hψ,href,hpoints,_,hunit,hmeasure⟩ :=
    host g base O hO hpO hbase
  have center : ψ (p₀,z₀) = θ p₀ := (href z₀ hzW).trans hcenter
  obtain ⟨hcoord,hmaterial⟩ := native_coordinates_of_ordinary_path θ p₀ κ ψ Ψ z₀ U W X
    hU hpU hW hzW hX hθX hψ center hΨ hpoints hψdir
  let loc := Ψ ∘ θ
  have hc : ContinuousAt loc p₀ := hmaterial.self_of_nhds.2.2.2.1.continuousAt
  have hb := hc.eventually (hcoord.symm ▸ Metric.ball_mem_nhds z₀ hδ)
  refine ⟨d,H,Ψ,z₀,U,W,X,ψ,δ,t ∘ jet,θ,q,k,b ∘ jet,Q ∘ jet,root ∘ jet,Hess ∘ jet,hd,hz₀,hcenter,
    hU,hpU,hW,hzW,hWH,hX,hθX,hδ,hK,hKW,hψ,href,hpoints,fun p hp z hz => hunit (p,z) ⟨hp,hz⟩,hmeasure,
    hk,hcoord,?_⟩
  filter_upwards [hactive,hmaterial,hb,hO.mem_nhds hpO] with p hp hc hb ho
  obtain ⟨hτ,hθ,_,_,_,hg⟩ := hp
  obtain ⟨hU',_,he,hl,hD⟩ := hc
  refine ⟨hU',hb,he,hτ.comp p (hjet p ho),hθ.comp p (hjet p ho),hl,hD,?_⟩
  change ActualGaussianSpectralMark j metric e (C p,dC p) (chart (1,ψ (p,loc p))) q k _ _ _ _
  rw [he]
  exact hg

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.native_coordinates_of_ordinary_path
#print axioms CriticalEmbedding.SignedPencils.P04.exists_native_gaussian_host_of_rank_and_readings
