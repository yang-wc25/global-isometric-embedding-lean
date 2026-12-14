import CriticalEmbedding.Feedback.PhysicalHaarLift
import CriticalEmbedding.Coefficients.NativeMaterialHaarJointPrice

/-! Recover the physical packet on the actual product of the elected
angular bodies. The same unit extension works for all orders, weights
and pre-purchased bounds, including every label of the joint rule. -/
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

noncomputable section

open Set Filter Function MeasureTheory Module Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 SignedPencils.P04 Installation Convergence
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary _root_.CriticalEmbedding.Endpoint.SpatialGaussianFamily

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open scoped NativeRadialOperators

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
  [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}



local notation "Model" => CriticalEmbedding.E n
variable {H : Type*} {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : H → ∀ k, Set (NativeMarkSource 96 k)} {y : CriticalEmbedding.E n}
  {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
  (P : MaterialHaarRoom μ body N y)

/-- The original singleton mark at gain one is exactly the physical
field evaluated on this shift. The identity holds at all widths. -/
theorem MaterialHaarRoom.physical_singleton (j : Fin P.count) (s : ℕ)
    (z : Model) (δ : NativeMarkSource 96 (P.arity j)) (r : ℝ) :
    let sheet := P.original j
    let p := sheet.angular.physicalShape sheet.offset z δ
    repeatGroundCoefficient s (P.sheetPolynomial j 1 (z,sheet.offset z + δ) r) =
      ⟨r,1,p.1,p.2.1,p.2.2.1,fun _ => p.2.2.2.1,fun _ => p.2.2.2.2⟩ := by
  exact P.physical_full_mark j s z δ r

#print axioms MaterialHaarRoom.physical_singleton

variable {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
  {i : «ι»} {k : ℕ} {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)}
  {D₀ : NormalMeanChart Vg k F (site.chart i) σ}

/-- Build one set of unit coefficients of the given Gaussian family.
Only the original volume factors and the uncut point values are supplied.
The centre, phase, angular law and projection remain unchanged. -/
theorem MaterialHaarRoom.physical_haar_input
    (compact : IsCompact (closure D₀.domain)) (fits : closure D₀.domain ⊆ P.window) :
    let Θ := (j : Fin P.count) → NativeMarkSource 96 (P.arity j)
    let K : Set Θ := Set.univ.pi (fun j => body (P.sheet j) (P.arity j))
    let read : ∀ j, Θ →L[ℝ] NativeMarkSource 96 (P.arity j) := fun j => ContinuousLinearMap.proj j
    let shape := fun j => (P.original j).angular.physicalShape (P.original j).offset
    Convex ℝ K → (0 : Θ) ∈ K →
    ∀ {A : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 K}
      (G : SpatialGaussianFamily A (Fin P.count)) (mass : Fin P.count → ℝ),
      (∀ j, D₀.domain ⊆ G.centers j) →
      (∀ j, ∀ z ∈ D₀.domain, ∀ θ : K, G.jacobian j z * (G.weights j z θ : ℝ) = mass j) →
      (∀ j, ∀ θ : K, ∀ z ∈ D₀.domain, ∀ r : ℝ, (G.menu j).mark θ (r,z) =
        repeatGroundCoefficient (G.menu j).size (P.sheetPolynomial j 1
          (z,(P.original j).offset z + P.samplingRadius • θ.val j) r)) →
    ∃ unit : ∀ j, G.Coefficients j unitIntensity, ∀ j,
      closure D₀.domain ⊆ interior (unit j).compactCenters ∧
      (unit j).buffer = (Prod.snd : ℝ × Model → Model) ⁻¹' D₀.domain ∧
      (unit j).density = (fun _ => mass j) ∧ (unit j).compactCenters ⊆ P.window ∧
      (∀ t, ((unit j).raw t).width = t.2.1 ∧ ((unit j).raw t).weight = 1) ∧
      (∀ x ∈ (unit j).compactCenters, ∀ θ : K, ∀ r : ℝ,
        (unit j).raw =ᶠ[𝓝 (θ.val,(r,x))] fun t =>
          let p := shape j t.2.2 (P.samplingRadius • read j t.1)
          ⟨t.2.1,1,p.1,p.2.1,p.2.2.1,fun _ => p.2.2.2.1,fun _ => p.2.2.2.2⟩) ∧
      ‖read j‖ ≤ 1 ∧
      (∀ z ∈ P.window, ∀ θ : K, (z,(P.original j).offset z + P.samplingRadius • read j θ.val) ∈
        (P.original j).angular.guard) ∧
      (∀ (J : ℕ) (v : {t : ℝ // 0 < t}) (fee : ℝ), P.JointCoefficientPrice J v D₀.domain fee →
        ∀ l : Fin (G.menu j).size, WeightedJetBound J v {t : Θ × (ℝ × Model) |
          t.1 ∈ K ∧ t.2.2 ∈ D₀.domain} (fun t => broadEntries l ((unit j).raw t)) fee) ∧
      ∀ (m : ℕ) (angular radius rate value : ℝ), P.FrozenAngularJets m angular →
        P.samplingRadius ≤ radius → P.PolynomialGaussianBounds radius rate value →
        ∀ z ∈ (unit j).compactCenters, ∀ θ : K, ∀ t ∈ Icc 0 P.samplingRadius,
          let p := t • read j θ.val
          (∀ b ≤ m, ‖iteratedFDeriv ℝ b (shape j z) p‖ ≤ angular) ∧
          (∀ u : Model, rate*‖u‖^2 ≤ (shape j z p).2.1 u u) ∧ ‖shape j z p‖ ≤ value := by
  intro Θ K read shape convex zero A G mass placed volumeFactor menu
  obtain ⟨unit,all⟩ := P.physical_haar_lift (D₀:=D₀) compact fits convex zero G mass
    placed volumeFactor menu
  refine ⟨unit,?_⟩
  intro j
  obtain ⟨thick,cylinder,density,sub,allPoints,germ,short,guard,full,ray⟩ := all j
  refine ⟨thick,cylinder,density,sub,allPoints,germ,short,guard,?_,ray⟩
  intro J v fee paid l
  refine paid j _ (unit j).raw ?_ l
  intro θ ht z hz r
  exact full z ((unit j).contains hz) ⟨θ,ht⟩ r

#print axioms MaterialHaarRoom.physical_haar_input
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
