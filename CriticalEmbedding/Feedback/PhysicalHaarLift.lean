import CriticalEmbedding.Feedback.PhysicalFrozenAngularJets
import CriticalEmbedding.Feedback.PhysicalUnitLift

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
theorem MaterialHaarRoom.physical_full_mark (j : Fin P.count) (s : ℕ)
    (z : Model) (δ : NativeMarkSource 96 (P.arity j)) (r : ℝ) :
    let sheet := P.original j
    let p := sheet.angular.physicalShape sheet.offset z δ
    let m := P.sheetPolynomial j 1 (z,sheet.offset z + δ) r
    (⟨m.width,m.weight,m.frequency,m.damping,m.chirp,fun _ => m.realCoeff 0,fun _ => m.imagCoeff 0⟩ :
      PolynomialMark (Fin s) n (criticalDim n)) =
      ⟨r,1,p.1,p.2.1,p.2.2.1,fun _ => p.2.2.2.1,fun _ => p.2.2.2.2⟩ := by
  simp only [MaterialHaarRoom.sheetPolynomial,
    NativeAngularField.physicalShape,one_smul]

#print axioms MaterialHaarRoom.physical_full_mark

variable {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
  {i : «ι»} {k : ℕ} {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)}
  {D₀ : NormalMeanChart Vg k F (site.chart i) σ}

/-- Build one set of unit coefficients of the given Gaussian family.
Only the original volume factors and the uncut point values are supplied.
The centre, phase, angular law and projection remain unchanged. -/
theorem MaterialHaarRoom.physical_haar_lift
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
        let p := P.sheetPolynomial j 1 (z,(P.original j).offset z + P.samplingRadius • θ.val j) r
        ⟨p.width,p.weight,p.frequency,p.damping,p.chirp,fun _ => p.realCoeff 0,fun _ => p.imagCoeff 0⟩) →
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
      (∀ x ∈ (unit j).compactCenters, ∀ θ : K, ∀ r : ℝ,
        (unit j).raw =ᶠ[𝓝 (θ.val,(r,x))] fun t =>
          let p := P.sheetPolynomial j 1
            (t.2.2,(P.original j).offset t.2.2 + P.samplingRadius • t.1 j) t.2.1
          ⟨p.width,p.weight,p.frequency,p.damping,p.chirp,fun _ => p.realCoeff 0,fun _ => p.imagCoeff 0⟩) ∧
      ∀ (m : ℕ) (angular radius rate value : ℝ), P.FrozenAngularJets m angular →
        P.samplingRadius ≤ radius → P.PolynomialGaussianBounds radius rate value →
        ∀ z ∈ (unit j).compactCenters, ∀ θ : K, ∀ t ∈ Icc 0 P.samplingRadius,
          let p := t • read j θ.val
          (∀ b ≤ m, ‖iteratedFDeriv ℝ b (shape j z) p‖ ≤ angular) ∧
          (∀ u : Model, rate*‖u‖^2 ≤ (shape j z p).2.1 u u) ∧ ‖shape j z p‖ ≤ value := by
  intro Θ K read shape convex zero A G mass placed volumeFactor menu
  have guard (j : Fin P.count) (z : Model) (hz : z ∈ P.window) (θ : K) :
      (z,(P.original j).offset z + P.samplingRadius • read j θ.val) ∈ (P.original j).angular.guard :=
    (P.original j).inside z hz ⟨θ.val j,θ.property j (mem_univ j)⟩
  have lift (j : Fin P.count) := G.physical_unit_lift j (P.original j).angular
    (P.original j).offset P.window P.openWindow (P.original j).offsetSmooth convex zero
    (read j) P.samplingRadius P.radius_pos.le (guard j) compact fits (placed j)
    (mass j) (volumeFactor j) (fun θ z hz r =>
      (menu j θ z hz r).trans (P.physical_full_mark j (G.menu j).size z (P.samplingRadius • θ.val j) r))
  choose unit ok using lift
  refine ⟨unit,?_⟩
  intro j
  obtain ⟨thick,cylinder,density,sub,allPoints,germ⟩ := ok j
  refine ⟨thick,cylinder,density,sub,allPoints,germ,?_,guard j,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    rw [one_mul]
    exact norm_le_pi_norm θ j
  · intro z hz θ r
    filter_upwards [germ z hz θ r] with t eq
    exact eq.trans (P.physical_full_mark j (G.menu j).size t.2.2 (P.samplingRadius • t.1 j) t.2.1).symm
  · intro m angular radius rate value frozen cap paid z hz θ t ht p
    exact (frozen.sampled_rays cap paid j z (sub hz) ⟨θ.val j,θ.property j (mem_univ j)⟩ t ht).2

#print axioms MaterialHaarRoom.physical_haar_lift
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
