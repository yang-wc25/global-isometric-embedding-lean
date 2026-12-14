import CriticalEmbedding.Coefficients.NativeMaterialHaarReadings
import CriticalEmbedding.Feedback.PhysicalNativeFamily

/-! Realize the product Haar room with the scheduled width. Its
angular law, named marks and row geometry are the original ones, so
no physical energy or preselected family is an additional input. -/
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

noncomputable section

open Set Metric Filter Function MeasureTheory Module Manifold GlobalEmbedding.Paper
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
  {i : «ι»} {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)}
  {D₀ : NormalMeanChart Vg qFrame F (site.chart i) σ}

local notation "Pos" => {s : ℝ // 0 < s}
local notation "laws" => (fun j : Fin P.count => μ (P.sheet j) (P.arity j))
local notation "bodies" => (fun j : Fin P.count => body (P.sheet j) (P.arity j))

/-- The unweighted product Haar measure is retained. Only the inverse
mass of unused coordinates is assigned to a label. This factor is
unchanged throughout the whole signed-width history. -/
theorem MaterialHaarRoom.physical_haar_source
    (haar : ∀ j, (laws j).IsAddHaarMeasure) (compact : ∀ j, IsCompact (bodies j))
    (stress : N.stress = D₀.stress) (frame : N.frame = D₀.frame)
    (row : N.row = D₀.row) (metric : N.metric = D₀.metric)
    (gate : Model → ℝ) (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate ⊆ P.window)
    (plateau : ∀ z ∈ closure D₀.domain, gate =ᶠ[𝓝 z] fun _ => 1)
    (u : Pos) (sub : D₀.domain ⊆ ball y (32*(u:ℝ)))
    (collar : closedBall y (64*(u:ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site i)
    (d : Pos) (R : ℝ) (hr : R ∈ Ioc (0:ℝ) 1) (short : (d:ℝ)/R ≤ u) (order : ℕ) :
    let Θ := (j : Fin P.count) → NativeMarkSource 96 (P.arity j)
    let K : Set Θ := Set.univ.pi bodies
    let mass := fun j => ((∏ b ∈ Finset.univ.erase j, laws b (bodies b))⁻¹).toNNReal
    ∀ {A : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 K}
      (labels : ∀ z : D₀.domain, Fin P.count ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count)),
      (∀ z : D₀.domain, ∀ j, ((A z).menu (labels z j).1).law (labels z j).2 =
        (compactMaterialHaar K (Measure.pi laws)).withDensity (fun _ => (mass j : ℝ≥0∞))) →
      (∀ z : D₀.domain, ∀ j, ∀ θ : K, ((A z).menu (labels z j).1).mark (labels z j).2 θ =
        P.mark j z.1 ⟨θ.val j,θ.property j (mem_univ j)⟩) →
    ∃ G : SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count),
      (∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a)) ∧
      G.labels = labels ∧ G.law₀ = compactMaterialHaar K (Measure.pi laws) ∧ G.order = order ∧
      ∀ j, (G.plan j).cap = (d:ℝ) ∧ (G.plan j).tube.cap = 4*(u:ℝ) ∧
        G.radius j d = R ∧ G.centers j = closure D₀.domain ∧
        G.offsets j = closedBall (0:Model) 1 ∧ G.transport j = ContinuousLinearEquiv.refl ℝ _ ∧
        G.jacobian j = (fun _ => 1) ∧ G.weights j = (fun _ _ => mass j) ∧
        (G.menu j).size = 1 ∧ (G.menu j).grade = (fun _ => 0) ∧
        (G.menu j).multi = (fun _ _ => 0) ∧ (G.menu j).cutoff = physicalGroundCutoff n ∧
        (G.menu j).coordinate = (fun b => (ContinuousLinearMap.proj b).comp
          (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap) ∧
        ∀ θ : K, ∀ z : Model, ∀ r : ℝ,
          let p := P.sheetPolynomial j (gate z)
            (z,(P.original j).offset z + P.samplingRadius • θ.val j) r
          (G.menu j).mark θ (r,z) = ⟨p.width,p.weight,p.frequency,p.damping,p.chirp,
            fun _ => p.realCoeff 0,fun _ => p.imagCoeff 0⟩ := by
  intro Θ K mass A labels law marks
  letI (j : Fin P.count) : (laws j).IsAddHaarMeasure := haar j
  let read : ∀ j, Θ →L[ℝ] NativeMarkSource 96 (P.arity j) := fun j => ContinuousLinearMap.proj j
  have one (z : Model) (hz : z ∈ D₀.domain) : gate z = 1 :=
    (plateau z (subset_closure hz)).self_of_nhds
  have live (z : Model) (hz : z ∈ D₀.domain) : z ∈ P.window :=
    gs (subset_tsupport gate ((one z hz).trans_ne one_ne_zero))
  have guard (j : Fin P.count) (z : Model) (hz : z ∈ P.window) (θ : K) :
      (z,(P.original j).offset z + P.samplingRadius • read j θ.val) ∈ (P.original j).angular.guard :=
    (P.original j).inside z hz ⟨θ.val j,θ.property j (mem_univ j)⟩
  have ground (z : Model) (_ : z ∈ D₀.domain) : N.groundVector z = D₀.groundVector z := by
    funext ξ b
    simp only [NormalMeanChart.groundVector,stress,frame,row,metric]
  have agreement (z : D₀.domain) (j : Fin P.count) (θ : K) :
      let sheet := P.original j
      let p := (z.1,sheet.offset z.1 + P.samplingRadius • read j θ.val)
      let β := sheet.angular.right p
      ((A z).menu (labels z j).1).mark (labels z j).2 θ =
        D₀.complexColumnMark z.1 (sheet.frequency p) (β 0) (β 1) (sheet.angular.gaussianMass p) := by
    intro sheet p β
    rw [marks z j θ]
    have agree : N.complexColumnMark z.1 = D₀.complexColumnMark z.1 := by
      funext ξ bR bI m
      simp only [NormalMeanChart.complexColumnMark,NormalMeanChart.columnPolarization,
        NormalMeanChart.groundEnergy,ground z.1 z.2]
    rw [← agree]
    exact sheet.realizes z.1 (live z.1 z.2) ⟨θ.val j,θ.property j (mem_univ j)⟩
  obtain ⟨G,energy,menu,names,measure,level,data⟩ := physical_native_family (A:=A)
    labels (Measure.pi laws) inferInstance (isCompact_univ_pi compact) mass law
    (fun j => (P.original j).angular) (fun j => (P.original j).offset) read
    P.window P.openWindow (fun j => (P.original j).offsetSmooth) P.samplingRadius
    guard gate sg gs one ground agreement y u sub collar d R hr short order
  refine ⟨G,energy,names,measure,level,?_⟩
  intro j
  obtain ⟨cap,allowance,radius,centers,offsets,transport,jac,weight⟩ := data j
  refine ⟨cap,allowance,radius,centers,offsets,transport,jac,weight,?_⟩
  rw [menu]
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ _ => rfl⟩

#print axioms MaterialHaarRoom.physical_haar_source
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
