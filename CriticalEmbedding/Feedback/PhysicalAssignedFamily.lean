import CriticalEmbedding.Feedback.PhysicalHaarCover
import CriticalEmbedding.Feedback.PhysicalHaarGate
import CriticalEmbedding.Feedback.PhysicalHaarSource

/-! The realized family of an actual assigned room. The angular
measure is the original product law and the only density is the
inverse complementary sheet mass. Every band uses the same original
named columns for selection, transport and evaluation. -/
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
open _root_.CriticalEmbedding.Endpoint.PhysicalAngles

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
  (D₀ : NormalMeanChart Vg qFrame F (site.chart i) σ)

local notation "Pos" => {s : ℝ // 0 < s}
local notation "laws" => (fun j : Fin P.count => μ (P.sheet j) (P.arity j))
local notation "bodies" => (fun j : Fin P.count => body (P.sheet j) (P.arity j))


namespace MaterialHaarRoom
variable (u : Pos) (active : D₀.domain = ball y (32*(u:ℝ)))
  (window : P.window = ball y (128*(u:ℝ)))

include active window in
theorem assigned_buffer : closure D₀.domain ⊆ P.window := by
  rw [active,window]
  exact (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
    (closedBall_subset_ball (by linarith only [u.property]))

#print axioms assigned_buffer

theorem physical_assigned_family
    [haar : ∀ j, (laws j).IsAddHaarMeasure] (compact : ∀ j, IsCompact (bodies j))
    (stress : N.stress = D₀.stress) (frame : N.frame = D₀.frame)
    (row : N.row = D₀.row) (metric : N.metric = D₀.metric)
    (sign : ∀ z ∈ D₀.domain, ∀ v : Model, v ≠ 0 → ∃ j, 0 < inner ℝ (P.originalVectors z j) v)
    (collar : closedBall y (64*(u:ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site i)
    (d : Pos) (R : ℝ) (hr : R ∈ Ioc (0:ℝ) 1) (short : (d:ℝ)/R ≤ u) (order : ℕ) :
    let Θ := (j : Fin P.count) → NativeMarkSource 96 (P.arity j)
    let K : Set Θ := Set.univ.pi bodies
    let mass := fun j => ((∏ b ∈ Finset.univ.erase j, laws b (bodies b))⁻¹).toNNReal
    let sub := subset_closure.trans (P.assigned_buffer D₀ u active window)
    let gate := assignedGate y u
    let A := P.assignedCover D₀ stress frame row metric sub compact sign
    let labels := P.assignedLabels D₀ stress frame row metric sub compact sign
    ∃ G : SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count),
      (∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a)) ∧
      G.labels = labels ∧ G.law₀ = compactMaterialHaar K (Measure.pi laws) ∧ G.order = order ∧
      IsCompact (closure D₀.domain) ∧ closure D₀.domain ⊆ P.window ∧
      closure D₀.domain ⊆ (site.chart i).target ∧
      tsupport gate ⊆ P.window ∧
      (∀ x ∈ closure D₀.domain, gate =ᶠ[𝓝 x] fun _ => 1) ∧
      (∀ z : D₀.domain, ∀ b, (A z).mask b = 1 ∧ (A z).guard b = 1) ∧
      ∀ j, D₀.domain ⊆ (G.plan j).tube.centerWindow ∧
        (G.plan j).cap = (d:ℝ) ∧ (G.plan j).tube.cap = 4*(u:ℝ) ∧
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
  intro Θ K mass sub gate A labels
  obtain ⟨smooth,live,closed,one,_,_⟩ := assigned_gate y u D₀.domain active.le
  have gateSupport : tsupport gate ⊆ P.window := by
    rw [window]
    exact live.trans (ball_subset_ball (by linarith only [u.property]))
  have safe : closure D₀.domain ⊆ (site.chart i).target := by
    have within : closure D₀.domain ⊆ closedBall y (64*(u:ℝ)) :=
      (closure_minimal (active.le.trans ball_subset_closedBall) isClosed_closedBall).trans
        (closedBall_subset_closedBall (by linarith only [u.property]))
    intro z hz
    have here : z ∈ (site.chart i).target ∩ ((site.chart i).symm ⁻¹' site.window i) :=
      interior_subset (collar (within hz))
    exact here.1
  obtain ⟨G,energy,names,law,level,data⟩ :=
    P.physical_haar_source (site:=site) (i:=i) (D₀:=D₀) haar compact stress frame row metric
      gate smooth gateSupport one u active.le collar d R hr short order (A:=A) labels
      (fun _ _ => rfl) (fun _ _ _ => rfl)
  refine ⟨G,energy,names,law,level,closed,P.assigned_buffer D₀ u active window,
    safe,gateSupport,one,fun _ _ => ⟨rfl,rfl⟩,?_⟩
  intro j
  refine ⟨?_,data j⟩
  have centers : G.centers j = closure D₀.domain := (data j).2.2.2.1
  have inside : D₀.domain ⊆ G.centers j := by rw [centers]; exact subset_closure
  exact inside.trans (G.plan j).tube.centers

#print axioms physical_assigned_family

end MaterialHaarRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
