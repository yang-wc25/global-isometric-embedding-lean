import CriticalEmbedding.Feedback.PhysicalHaarInput
import CriticalEmbedding.Feedback.HistoryGroundJet

/-! Apply the all-width unit lift to the actual plateau of the original
room. All price specializations and all sampled positive widths read the
same extension that supplies the signed recurrence. -/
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

variable {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
  {i : «ι»} {k : ℕ} {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)}
  {D₀ : NormalMeanChart Vg k F (site.chart i) σ}


/-- The physical plateau absorbs the gain of the original sheet before
any price is used. Only the measured sheet density remains. The germ
and every derivative estimate are for this very same extension. -/
theorem MaterialHaarRoom.physical_haar_prices (compact : IsCompact (closure D₀.domain))
    (gate : Model → ℝ) (gateSupport : tsupport gate ⊆ P.window)
    (plateau : ∀ x ∈ closure D₀.domain, gate =ᶠ[𝓝 x] fun _ => 1) :
    let Θ := (j : Fin P.count) → NativeMarkSource 96 (P.arity j)
    let K : Set Θ := Set.univ.pi (fun j => body (P.sheet j) (P.arity j))
    let read : ∀ j, Θ →L[ℝ] NativeMarkSource 96 (P.arity j) := fun j => ContinuousLinearMap.proj j
    let shape := fun j => (P.original j).angular.physicalShape (P.original j).offset
    Convex ℝ K → (0 : Θ) ∈ K →
    ∀ {A : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 K}
      (G : SpatialGaussianFamily A (Fin P.count)) (mass : Fin P.count → ℝ≥0),
      (∀ j, G.centers j = closure D₀.domain) →
      (∀ j, ∀ x ∈ D₀.domain, G.jacobian j x = 1) →
      (∀ j, ∀ x ∈ D₀.domain, ∀ θ : K, G.weights j x θ = mass j) →
      (∀ j, ∀ θ : K, ∀ z ∈ D₀.domain, ∀ r : ℝ, (G.menu j).mark θ (r,z) =
        repeatGroundCoefficient (G.menu j).size (P.sheetPolynomial j (gate z)
          (z,(P.original j).offset z + P.samplingRadius • θ.val j) r)) →
    ∃ unit : ∀ j, G.Coefficients j unitIntensity, ∀ j,
      closure D₀.domain ⊆ interior (unit j).compactCenters ∧
      (unit j).buffer = (Prod.snd : ℝ × Model → Model) ⁻¹' D₀.domain ∧
      (unit j).density = (fun _ => (mass j : ℝ)) ∧ (unit j).compactCenters ⊆ P.window ∧
      ‖read j‖ ≤ 1 ∧
      (∀ z ∈ P.window, ∀ θ : K, (z,(P.original j).offset z + P.samplingRadius • read j θ.val) ∈
        (P.original j).angular.guard) ∧
      (∀ x ∈ (unit j).compactCenters, ∀ θ : K, ∀ r : ℝ,
        (unit j).raw =ᶠ[𝓝 (θ.val,(r,x))] fun t =>
          let p := shape j t.2.2 (P.samplingRadius • read j t.1)
          ⟨t.2.1,1,p.1,p.2.1,p.2.2.1,fun _ => p.2.2.2.1,fun _ => p.2.2.2.2⟩) ∧
      (∀ x ∈ D₀.domain, ∀ θ : K, ∀ d : {s : ℝ // 0 < s},
        (unit j).raw (θ.val,((d:ℝ),x)) =
          broadMark (G.menu j).size d (shape j x (P.samplingRadius • read j θ.val))) ∧
      (∀ r : ℝ, ∀ θ : K, ∀ x ∈ D₀.domain, ∀ᶠ t in 𝓝 (θ.val,(r,x)),
        ((unit j).raw t).width = t.2.1 ∧ ((unit j).raw t).weight = 1) ∧
      (∀ (J : ℕ) (v : {t : ℝ // 0 < t}) (fee : ℝ), P.JointCoefficientPrice J v D₀.domain fee →
        ∀ l : Fin (G.menu j).size, WeightedJetBound J v {t : Θ × (ℝ × Model) |
          t.1 ∈ K ∧ t.2.2 ∈ D₀.domain} (flightRawShape l (unit j).raw) fee) ∧
      ∀ (m : ℕ) (angular radius rate value : ℝ), P.FrozenAngularJets m angular →
        P.samplingRadius ≤ radius → P.PolynomialGaussianBounds radius rate value →
        (∀ z ∈ (unit j).compactCenters, ∀ θ : K, ∀ t ∈ Icc 0 P.samplingRadius,
          ∀ b ≤ m, ‖iteratedFDeriv ℝ b (shape j z) (t • read j θ.val)‖ ≤ angular) ∧
        (∀ z ∈ (unit j).compactCenters, ∀ θ : K, ∀ t ∈ Icc 0 P.samplingRadius, ∀ u : Model,
          rate*‖u‖^2 ≤ (shape j z (t • read j θ.val)).2.1 u u) ∧
        (∀ r : ℝ, ∀ θ : K, ∀ z ∈ D₀.domain, ∀ u : Model,
          rate*‖u‖^2 ≤ ((unit j).raw (θ.val,(r,z))).damping u u) ∧
        ∀ r : ℝ, ∀ θ : K, ∀ z ∈ D₀.domain, ∀ l,
          ‖broadEntries l ((unit j).raw (θ.val,(r,z)))‖ ≤ value := by
  intro Θ K read shape convex zero A G mass centers jac weights menu
  have fits : closure D₀.domain ⊆ P.window := by
    intro z hz
    apply gateSupport
    apply subset_tsupport
    exact (plateau z hz).self_of_nhds.trans_ne one_ne_zero
  have placed (j : Fin P.count) : D₀.domain ⊆ G.centers j := by
    rw [centers]
    exact subset_closure
  have volumeFactor (j : Fin P.count) (z : Model) (hz : z ∈ D₀.domain) (θ : K) :
      G.jacobian j z * (G.weights j z θ : ℝ) = (mass j : ℝ) := by
    rw [jac j z hz,weights j z hz θ,one_mul]
  obtain ⟨unit,same⟩ := P.physical_haar_input (D₀:=D₀) compact fits convex zero G
    (fun j => (mass j : ℝ)) placed volumeFactor (fun j θ z hz r => by
      rw [menu j θ z hz r,(plateau z (subset_closure hz)).self_of_nhds])
  refine ⟨unit,?_⟩
  intro j
  obtain ⟨thick,tube,density,sub,allPoints,germ,normRead,guard,joint,frozen⟩ := same j
  refine ⟨thick,tube,density,sub,normRead,guard,germ,?_,?_,joint,?_⟩
  · intro x hx θ d
    exact (germ x ((unit j).contains hx) θ d).self_of_nhds
  · exact fun _ _ _ _ => Filter.Eventually.of_forall allPoints
  · intro m angular radius rate value old cap paid
    have ray := frozen m angular radius rate value old cap paid
    refine ⟨fun z hz θ t ht => (ray z hz θ t ht).1,
      fun z hz θ t ht => (ray z hz θ t ht).2.1,?_,?_⟩
    · intro r θ z hz u
      rw [(germ z ((unit j).contains hz) θ r).self_of_nhds]
      exact (ray z ((unit j).contains hz) θ P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩).2.1 u
    · intro r θ z hz l
      rw [(germ z ((unit j).contains hz) θ r).self_of_nhds]
      exact (ray z ((unit j).contains hz) θ P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩).2.2

#print axioms MaterialHaarRoom.physical_haar_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
