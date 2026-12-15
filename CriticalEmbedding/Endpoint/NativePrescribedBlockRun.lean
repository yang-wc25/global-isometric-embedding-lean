import CriticalEmbedding.Endpoint.InstalledQuarticEndpoint

/-!
# Continue the blocks of the actual measured installation

The height reserve is purchased before a block family is supplied.  The
continuation then uses that very family, its observation estimates, its
entrance and its physical returns.  No second election of transfer blocks
or of the installed map is made.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] {ι : Type v} [Fintype ι]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Purchase the geometric allowance first, then continue any actual
priced block family with its own closed-observation estimates.  The
result is the series of position differences of this same attained run. -/
theorem exists_native_prescribed_block_run (g auxiliary : MetricData)
    (A : BufferedScalarAtlas ι n M) (cut : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧
      ∀ {a : ℕ} (project : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
      ∃ reserve : ℝ, 0 < reserve ∧ (‖project‖ * price) * reserve < cb ∧
        2 * ((‖project‖ * price) * reserve) < db ∧
      ∀ (B : PhysicalTransferBlocks A),
        (∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r)) →
        (∀ r, (B.block r).ε = blockExponent r / 2048) →
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
      ∀ (analytic β : ℕ → ℝ), (∀ r, 0 < analytic r) → (∀ r, 0 ≤ β r) →
        (∀ r, 2 * β r ≤ blockExponent r / 4096) →
      ∀ (Fstar : M → V), ContMDiff IM IV ∞ Fstar →
      ∀ (c : ι → X) (s : {s : ℝ // 0 < s}) (hs : (s : ℝ) ≤ 1),
        (∀ r i z, z ∈ A.observationSet c s i → ExitObservation
          (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B.block r) (B.block (r+1)).grade
          (A.nativeCharts c s i) z) →
      ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1),
        let σ := (s : ℝ) * μ
        let cap := finiteExitCap A B analytic ρ hρ
        let start := PhysicalIterationState.first (n := n) (M := M) h hp hsmall
        PhysicalIterationStandard A c s hs B.block g Fstar σ 0 start → h ≤ cap 0 →
        QuarticReturnAvailable A c s hs B.block g Fstar σ β cap ρ →
        letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
        Reference.Draft.heightMargins (project ∘ Fstar)
          (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
        FixedScaleQuarticResult A B.block g Fstar c s hs μ β cap ρ h hp hsmall := by
  obtain ⟨price, positive, uniform⟩ := exists_uniform_local_physical_pair_series.{u,v} g auxiliary A
  refine ⟨price, positive, ?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve, hr, hc, hv, use⟩ := uniform project hcb hdb
  refine ⟨reserve, hr, hc, hv, ?_⟩
  intro B grades exponents ρ hρ within analytic β hα hβ₀ hβ Fstar smooth c s hs observe
    μ hμ hμ₁ h hp hsmall σ cap start standard entry produce
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  let D := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let α := physicalUniformThreshold A B.block analytic ρ hρ
  have continuation := finiteExitContinuation_of_quartic A cut B grades exponents c s hs observe
    g Fstar smooth σ (mul_pos s.property hμ).ne' analytic β hα hβ₀ hβ ρ hρ produce
  have edges (r : ℕ) (p q : State) (op : D.raw r p q) :
      Nonempty (LocalPhysicalPairEdge A (B.block r) g Fstar ((s : ℝ) • p.position)
        ((s : ℝ) • q.position) ((s : ℝ) • p.move q) r c s hs μ p.amplitude
        (B.block r).velocityPrice (β r)) := by
    have higher : (B.block r).grade ≤ (B.block (r+1)).grade := by
      rw [grades r, grades (r+1)]
      exact physicalOutputGrade_mono r
    have paid := physicalPairBounds_of_finite_step A g c s hs B.block Fstar smooth μ hμ
      β cap ρ r p q higher op
    exact ⟨physicalPairEdge_of_finite_return op grades (exponents r) (hβ₀ r) (hβ r) paid.1 paid.2⟩
  have reference : D.position start = D.reference :=
    PhysicalIterationState.first_low A c s h hp hsmall
  have startSmooth : ContMDiff IM IV ∞ ((s : ℝ) • start.position) := by
    change ContMDiff IM IV ∞ ((s : ℝ) • (0 : M → V))
    rw [smul_zero]
    exact contMDiff_const
  have startHeight : Reference.Draft.heightMargins
      (fun x ↦ project (installedPosition Fstar ((s : ℝ) • start.position) μ x))
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db := by
    have same : (fun x : M ↦ project (installedPosition Fstar ((s : ℝ) • start.position) μ x)) =
        (project : V → E a) ∘ Fstar := by
      funext x
      simp only [start, PhysicalIterationState.first, Pi.smul_apply, Pi.zero_apply,
        smul_zero, installedPosition, add_zero, Function.comp_apply]
    rw [same]
    exact height
  obtain ⟨H, witness⟩ := use B State (A.JetSpace c s 0 3 V) ρ hρ within D α β
    (fun r ↦ (physicalUniformThreshold_spec A B.block analytic ρ hρ hα r).1) hβ₀ hβ c s hs μ hμ hμ₁
    start standard hp hsmall entry reference continuation Fstar (fun p ↦ (s : ℝ) • p.position)
    (fun _ p q ↦ (s : ℝ) • p.move q) smooth startSmooth edges startHeight
  refine ⟨H, ?_⟩
  rwa [physicalSeries_first_eq_installedQuarticSeries H Fstar s μ] at witness

/-- The metric witness is on the displayed series of this exact run,
with the current installed map as its initial value. -/
theorem FixedScaleQuarticResult.exists_prescribed_metric
    {A : BufferedScalarAtlas ι n M} {b : ℕ → TransferBlock} {g : MetricData}
    {Fstar : M → V} {c : ι → X} {s : {s : ℝ // 0 < s}} {hs : (s : ℝ) ≤ 1}
    {μ : ℝ} {β cap : ℕ → ℝ} {ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    (run : FixedScaleQuarticResult A b g Fstar c s hs μ β cap ρ h hp hsmall) :
    ∃ F : M → V, PrescribedMetricWitness g F := by
  obtain ⟨H, witness⟩ := run
  exact ⟨installedQuarticSeries Fstar H.state s μ, witness⟩

#print axioms exists_native_prescribed_block_run
#print axioms FixedScaleQuarticResult.exists_prescribed_metric

end CriticalEmbedding.Endpoint
