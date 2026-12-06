import CriticalEmbedding.NewBatch01.MovingSchur.Transport
import CriticalEmbedding.NewBatch01.RecenteredSchur.Physical
import CriticalEmbedding.NewBatch01.ImmersedPencils.MixedStress
import CriticalEmbedding.NewBatch01.HostRefinements.QuadraticNormalization
import CriticalEmbedding.NewBatch01.NativeRadialSublevel.Reference
import CriticalEmbedding.NewBatch01.MovingGram.Family

/-! A local readout for the actual moving corank-two stratum and its
prescribed-cometric angular sublevel estimate, through a supplied ordinary mark. -/

noncomputable section

open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation Bundle Manifold
open Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff ENNReal

namespace CriticalEmbedding.NewBatch01

private theorem normal_target_dimension_at_double
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (T : X →L[ℝ] Y) (hs : finrank ℝ X = finrank ℝ Y) (hk : finrank ℝ T.ker = 2) :
    finrank ℝ (T.ker →L[ℝ] T.rangeᗮ) = 4 := by
  have hnull := T.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ T.range + finrank ℝ T.ker = finrank ℝ X at hnull
  have horth := T.range.finrank_add_finrank_orthogonal
  have hcod : finrank ℝ T.rangeᗮ = 2 := by omega
  let a : (T.ker →ₗ[ℝ] T.rangeᗮ) ≃ₗ[ℝ] (T.ker →L[ℝ] T.rangeᗮ) := LinearMap.toContinuousLinearMap
  rw [← a.finrank_eq, Module.finrank_linearMap, hk, hcod]

private theorem schur_zero_iff_same_nullity
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A T : X →L[ℝ] Y) (hp : (rankQBlockA A T).IsInvertible) :
    rankQSchur A T = 0 ↔ finrank ℝ T.ker = finrank ℝ A.ker := by
  rw [rankQSchur_eq_zero_iff_rank A T hp]
  have hT := T.toLinearMap.finrank_range_add_finrank_ker
  have hA := A.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ T.range + finrank ℝ T.ker = finrank ℝ X at hT
  change finrank ℝ A.range + finrank ℝ A.ker = finrank ℝ X at hA
  omega

private theorem chart_quadratic_germ_of_physical_jets
    {E Z V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V) (σ : Z → E) (z : Z)
    (hjets : ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
      homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
        ∃ (n : ℕ) (v : Z),
          iteratedFDeriv ℝ n (fun y => Q (e (1, σ y))) z (fun _ => v) ≠ 0)
    (q : QuadraticForm ℝ (ℝ × E)) (hq : q ≠ 0) :
    ¬ (fun y => q (1, σ y)) =ᶠ[𝓝 z] 0 := by
  apply original_quadratic_germ_of_unit_directional_jets σ z _ q hq
  intro f hf
  let Q := f.comp e.symm.toLinearMap
  have hQ (v : ℝ × E) : Q (e v) = f v := congrArg f (e.symm_apply_apply v)
  have heq : Q.comp e.toLinearMap = f := QuadraticMap.ext hQ
  have hnorm : homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 := heq ▸ hf
  obtain ⟨n, v, hn⟩ := hjets Q hnorm
  have hread : (fun y => Q (e (1, σ y))) = fun y => f (1, σ y) :=
    funext fun y => hQ (1, σ y)
  exact ⟨n, v, hread ▸ hn⟩

set_option maxSynthPendingDepth 4 in
theorem exists_native_ordinary_family_at_elected_mixedStress_angle
    {D E V S Y M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y) (p₀ : D)
    {O : Set D} (hO : IsOpen O) (hpO : p₀ ∈ O)
    (hB : ContDiffOn ℝ ∞ B O) (honto : Function.Surjective (B p₀))
    (hsquare : finrank ℝ S = finrank ℝ Y + finrank ℝ V)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (hcorank : finrank ℝ (mixedStressPencil j (B p₀) (e (1,0))).ker = r)
    (hn : Function.Surjective
      ((rankQNormalBlock (mixedStressRieszPencil j (B p₀) (e (1,0)))).comp
        (mixedStressRieszPencil j (B p₀)))) :
    let κ := fun p : D => fun θ : E =>
      finrank ℝ (mixedStressPencil j (B p) (e (1,θ))).ker
    ∃ (d : ℕ) (U₀ : Set E), IsOpen U₀ ∧ (0 : E) ∈ U₀ ∧
      (0 : E) ∈ closure (U₀ ∩ {θ : E | κ p₀ θ = 2}) ∧
      let Z := RectPivotData (r - 2) 2 2 × (Fin d → ℝ)
      finrank ℝ Z + 5 = finrank ℝ V ∧
      ∀ θ ∈ U₀, κ p₀ θ = 2 →
        ∃ (H : OpenPartialHomeomorph Z {y : E // κ p₀ y = 2})
          (Ψ : E → Z) (z₀ : Z),
          z₀ ∈ H.source ∧ (H z₀).val = θ ∧ AnalyticAt ℝ Ψ θ ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
              (TangentSpace 𝓘(ℝ, V) : M → Type _))
            (x : D → M) (P : Set D), IsOpen P → p₀ ∈ P →
            ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P →
            let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
            let i := x p₀
            let P' := P ∩ x ⁻¹' (trivializationAt V Fₜ i).baseSet
            let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
              (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
              i (x p) i (x p) (g.inner (x p))
            let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
              (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
            ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E) (δ : ℝ),
              IsOpen U ∧ p₀ ∈ U ∧ U ⊆ O ∩ P' ∧
              IsOpen W ∧ z₀ ∈ W ∧ W ⊆ H.source ∧ IsOpen X ∧ θ ∈ X ∧
              0 < δ ∧ IsCompact (Metric.closedBall z₀ δ) ∧
              Metric.closedBall z₀ δ ⊆ W ∧ ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
              (∀ z ∈ W, ψ (p₀,z) = (H z).val) ∧
              (∀ p ∈ U, ∀ z ∈ W, ψ (p,z) ∈ X ∧ Ψ (ψ (p,z)) = z ∧
                ∀ y ∈ X, (κ p y = 2 ∧ Ψ y = z) ↔ ψ (p,z) = y) ∧
              let ξ := fun q : D × Z => e (1, ψ q)
              let ν := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
              ContDiffOn ℝ ∞ ν (U ×ˢ W) ∧
              (∀ q ∈ U ×ˢ W, G q.1 (ν q) = 1 ∧
                (mixedStressPencil j (B q.1) (ν q)).ker =
                  (mixedStressPencil j (B q.1) (ξ q)).ker ∧
                finrank ℝ (mixedStressPencil j (B q.1) (ν q)).ker = 2) ∧
              ∀ T : Set D, IsCompact T → T ⊆ U → ∀ μ : Measure Z, IsAddHaarMeasure μ →
                ∃ (C₀ ε : ℝ) (N : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < N ∧
                  ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                    homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < ε →
                      μ {z ∈ Metric.closedBall z₀ δ | |Q (ν (p,z))| ≤ t} ≤
                        ENNReal.ofReal (C₀ * t ^ ((N : ℝ)⁻¹)) := by
  intro κ
  obtain ⟨c, L, hcO, _, _, hL, hL₀, hframe, hcharts⟩ :=
    exists_central_kernel_mixedStress_joint_schur_data (P := E) j B p₀ hO hpO hB honto
  obtain ⟨Uₙ, hUₙ, h0n, hrec⟩ := exists_mixedStress_recentered_schur_neighborhood j (B p₀) e hn
  obtain ⟨d, U_H, hUH, h0H, hsize, hacc, hosts⟩ :=
    exists_immersed_physical_mixed_stress_host_estimates hr j (B p₀) honto hsquare e hcorank hn
  let U₀ := Uₙ ∩ U_H
  have hU₀ : IsOpen U₀ := hUₙ.inter hUH
  have h0 : (0 : E) ∈ U₀ := ⟨h0n,h0H⟩
  refine ⟨d,U₀,hU₀,h0,hU₀.inter_closure ⟨h0,hacc⟩,?_⟩
  intro Z
  refine ⟨hsize,?_⟩
  intro θ hθ hkθ
  obtain ⟨H, Ψ, z₀, δH, s, N₀, c₀, hδH, hzH, hHz, _, hsubH, _, hreg, hc₀, hfloor, _⟩ :=
    hosts θ hθ.2 hkθ
  let σ₀ : Z → E := fun z => (H z).val
  have hmark : σ₀ z₀ = θ := hHz
  obtain ⟨hσ, hΨ, hleft, _, _⟩ := hreg z₀ hzH
  let Bz := Metric.ball z₀ δH
  have hBz : IsOpen Bz := Metric.isOpen_ball
  have hzBz : z₀ ∈ Bz := Metric.mem_ball_self hδH
  have hBH : Bz ⊆ H.source := Metric.ball_subset_closedBall.trans hsubH
  have hquad (q : QuadraticForm ℝ (ℝ × E)) (hq : q ≠ 0) (z : Z) (hz : z ∈ Bz) :
      ¬ (fun y => q (1, σ₀ y)) =ᶠ[𝓝 z] 0 := by
    apply chart_quadratic_germ_of_physical_jets e σ₀ z _ q hq
    intro Q hQ
    obtain ⟨i, _, _, hi⟩ := hfloor Q hQ z (Metric.ball_subset_closedBall hz)
    exact ⟨i.1,i.2,abs_pos.mp (hc₀.trans hi)⟩
  let Mop := fun w : D × E => L w.1 (e (1,w.2))
  let Cstar := Mop (p₀,θ)
  let R := fun w : D × E => rankQSchur Cstar (Mop w)
  let Ω := (c.domain ×ˢ (univ : Set E)) ∩ Mop ⁻¹' {T | (rankQBlockA Cstar T).IsInvertible}
  obtain ⟨hΩ, hbase, hR, _⟩ := hcharts e θ
  obtain ⟨hderiv, hrankGerm⟩ := hrec θ hθ.1
  rw [← hL₀] at hderiv hrankGerm
  have hderiv' : Function.Surjective (fderiv ℝ (fun y => R (p₀,y)) (σ₀ z₀)) := by
    rw [hmark]
    exact hderiv
  have hroot : (fun z => R (p₀, σ₀ z)) =ᶠ[𝓝 z₀] 0 := by
    have hcont : ContinuousAt σ₀ z₀ := hσ.continuousAt
    have ht : Tendsto σ₀ (𝓝 z₀) (𝓝 θ) := hmark ▸ hcont.tendsto
    filter_upwards [ht.eventually hrankGerm] with z hz
    exact hz.mpr ((H z).property.trans hkθ.symm)
  have hκ (p : D) (hp : p ∈ c.domain) (y : E) :
      finrank ℝ (Mop (p,y)).ker = κ p y :=
    congrArg (fun K : Submodule ℝ (StrongDual ℝ V) => finrank ℝ K)
      (hframe p hp (e (1,y))).2
  have hkC : finrank ℝ Cstar.ker = 2 := (hκ p₀ c.center_mem θ).trans hkθ
  let dualEquiv : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V := LinearMap.toContinuousLinearMap
  have hdual : finrank ℝ (StrongDual ℝ V) = finrank ℝ V :=
    dualEquiv.symm.finrank_eq.trans Subspace.dual_finrank_eq
  have hshape : finrank ℝ (B p₀).range = finrank ℝ Y := by
    rw [show (B p₀).range = ⊤ from LinearMap.range_eq_top.mpr honto, finrank_top]
  have hsnull := (B p₀).toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ (B p₀).range + finrank ℝ (B p₀).ker = finrank ℝ S at hsnull
  have hs : finrank ℝ (StrongDual ℝ V) = finrank ℝ (B p₀).ker := by omega
  have hF := normal_target_dimension_at_double Cstar hs hkC
  have he := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod,Module.finrank_self] at he
  have hmodel : finrank ℝ Z + 5 = finrank ℝ V := hsize
  have hdim : finrank ℝ E = finrank ℝ (Cstar.ker →L[ℝ] Cstar.rangeᗮ) + finrank ℝ Z := by
    omega
  let : Nontrivial Z := ordinary_pivot_model_nontrivial hr
  refine ⟨H,Ψ,z₀,hzH,hHz,hHz ▸ hΨ,?_⟩
  intro g x P hP hpP hx Fₜ i P' A G
  have hbase' : (p₀,σ₀ z₀) ∈ Ω := by rw [hmark]; exact hbase
  obtain ⟨_, _, _, Uψ, W, X, ψ, hUψ, hpUψ, hW, hzW, hWB, hX, hθX,
    hpatch, hψ, hpoints, href, _, _, δ, hδ, hK, hKW, V₀, hV₀, hpV₀,
    hVin, _, hmeasure⟩ :=
    exists_reference_family_tangent_cometric_radial_sublevel_guard R σ₀ Ψ p₀ z₀ hΩ hbase' hR
      hσ hΨ hroot hleft hderiv' hdim hBz hzBz hquad j (B p₀) e g x hP hpP hx
  let U₁ := (Uψ ∩ c.domain) ∩ P'
  obtain ⟨hU₁,hpU₁,_,hν,_,_,hunit⟩ :=
    tangent_cometric_on_moving_kernel_chart j B p₀ c L hL hframe e g x hP hpP hx ψ hUψ hpUψ hψ
  let U := V₀ ∩ U₁
  have hU : IsOpen U := hV₀.inter hU₁
  have hUP : U ⊆ O ∩ P' := fun p hp => ⟨hcO hp.2.1.2, hp.2.2⟩
  have hUψsub : U ⊆ Uψ := fun p hp => (hVin hp.1).1
  have hU₁sub : U ⊆ U₁ := inter_subset_right
  have hiff (p : D) (hp : p ∈ Uψ) (y : E) (hy : y ∈ X) :
      R (p,y) = 0 ↔ κ p y = 2 := by
    have hdom : (p,y) ∈ Ω := hpatch ⟨hp,hy⟩
    exact (schur_zero_iff_same_nullity Cstar (Mop (p,y)) hdom.2).trans (by rw [hκ p hdom.1.1 y,hkC])
  refine ⟨U,W,X,ψ,δ,hU,⟨hpV₀,hpU₁⟩,hUP,hW,hzW,hWB.trans hBH,hX,hmark ▸ hθX,
    hδ,hK,hKW,hψ.mono (Set.prod_mono hUψsub Subset.rfl),href,?_,?_⟩
  · intro p hp z hz
    obtain ⟨hy,_,hΨz,hunique⟩ := hpoints p (hUψsub hp) z hz
    refine ⟨hy,hΨz,?_⟩
    intro y hyX
    rw [← hiff p (hUψsub hp) y hyX]
    exact hunique y hyX
  · intro ξ ν
    refine ⟨hν.mono (Set.prod_mono hU₁sub Subset.rfl),?_,?_⟩
    · intro q hq
      obtain ⟨_,hGν,_,_,_,hker,_,_⟩ := hunit q ⟨hU₁sub hq.1,hq.2⟩
      obtain ⟨hy,hzero,_,_⟩ := hpoints q.1 (hUψsub hq.1) q.2 hq.2
      refine ⟨hGν,hker,?_⟩
      rw [hker]
      exact (hiff q.1 (hUψsub hq.1) (ψ q) hy).mp hzero
    · intro T hT hTU μ hμ
      obtain ⟨C₀, ε, N, hC₀, hε, hN, hangular, _⟩ :=
        hmeasure T hT (hTU.trans inter_subset_left) μ hμ
      exact ⟨C₀,ε,N,hC₀,hε,hN,hangular⟩

end CriticalEmbedding.NewBatch01
