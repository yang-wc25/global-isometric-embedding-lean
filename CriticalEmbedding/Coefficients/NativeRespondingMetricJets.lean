import CriticalEmbedding.Coefficients.NativeCriticalGraphColumns
import CriticalEmbedding.Installation.H2SingleWitness
import CriticalEmbedding.Installation.H1FixedCoverTransport
import CriticalEmbedding.Installation.NativeResidualNorm

/-! After the amplitude and terminal slope have been set, the H2 accuracy
pays the full zeroth-order bilinear error. The absolute radius is chosen
after a single smooth horizontal response. All higher derivatives of the
physical critical graph and its original metric discrepancy are read in
the same finite family of charts. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Set Manifold Topology Bundle GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
  CriticalEmbedding.Reference Installation Installation.FiniteInstallationFamily
open scoped ContDiff Topology InnerProductSpace Classical

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Nrm" f:arg x:arg => normalSpace (I := IM) f x
local notation "Target" => CriticalEmbedding.E (criticalDim n)

variable (g₀ g : Draft.Metric n M) (h₇ : 7≤n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
  (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (lim P : M → ReferenceAmbient n)
  (H : Phase1.CovariantTwoTensorField n M) (A price η : ℝ) (u : M → ReferenceAmbient n)

/- The placement estimate uses only the defining inequalities, before
any four-direction election. These abbreviations expand the predicates
of NativeReferenceNormalWindow and NativeRespondingGraphNormal verbatim. -/
open Stress in
private abbrev jetDerivativeBound (g : Draft.Metric n M) (f P : M → Amb) (a : ℝ) : Prop :=
  ∀ x (v : TangentSpace IM x),
    ‖mvfderiv IM P x v-mvfderiv IM f x v‖^2≤a^2*g.inner x v v

abbrev metricJetResponse (f P : M → Amb) (H : ℝ → Phase1.CovariantTwoTensorField n M) (A η price : ℝ) : Prop :=
  ∃ u : M → Amb, ∃ hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u,
    ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x), ∃ door : ProjectionDoor (n := n) P u,
    let F := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
    (∀ x,‖u x-f x‖≤price*A) ∧ jetDerivativeBound g₀ f u (price*A) ∧
    (∀ x,‖(Nrm u x).starProjection-(Nrm P x).starProjection‖≤1/2) ∧
    ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
    (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) F x)) ∧
    Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) dist cb db ∧ Draft.heightMargins F dist cb db ∧
    (∀ x v w,g.inner x v w-inducedMetric (I := IM) F x v w=g₀.inner x v w-inducedMetric (I := IM) u x v w) ∧
    (∀ x (v : TangentSpace IM x),v≠0 →
      let error := g.inner x v v-inducedMetric (I := IM) F x v v-H A x v v
      0<error ∧ error<η*g₀.inner x v v) ∧
    ∀ {pos : 0<n} («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (x : M),
      ∃ e : WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm P x) ≃ₗᵢ[ℝ] Nrm F x,
      ∀ z w,(e (WithLp.toLp 2 (z,w))).val = inventoryGraphCoordinates «D» h₇
        (graphVerticalReader (actualGraphSlope (n := n) (d := 2*n-1) (m := «D».beforePulse) u (inventoryHeight «D» height) s inj x) z +
          graphHorizontalReader («D».beforePulse+1) (horizontalPolarReader (n := n) (d := 2*n-1) P u door x) w)

local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)

/-- The witnesses of the response are available for evaluation of a
subsequent finite history. The normal comparison uses its actual two
horizontal placements and the same measured vertical coordinates. -/
structure OriginalGraphAt : Prop where
  smooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ u
  immersive : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)
  door : ProjectionDoor (n := n) P u
  position : ∀ x,‖u x-lim x‖≤price*A
  derivative : jetDerivativeBound g₀ lim u (price*A)
  projection : ∀ x,‖(Nrm u x).starProjection-(Nrm P x).starProjection‖≤1/2
  graph_smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ physical
  graph_closed : IsClosedEmbedding physical
  graph_immersive : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) physical x)
  height_margin : Draft.heightMargins (criticalHeightReadout n h₇ ∘ physical) dist cb db
  graph_margin : Draft.heightMargins physical dist cb db
  tensor : ∀ x v w,g.inner x v w-inducedMetric (I := IM) physical x v w =
    g₀.inner x v w-inducedMetric (I := IM) u x v w
  error : ∀ x (v : TangentSpace IM x), v≠0 →
    let r := g.inner x v v-inducedMetric (I := IM) physical x v v-H x v v
    0<r ∧ r<η*g₀.inner x v v
  split : ∀ {pos : 0<n} («D» : NativeInventory IM M n pos) (x : M),
    ∃ e : WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm P x) ≃ₗᵢ[ℝ] Nrm physical x,
    ∀ z w,(e (WithLp.toLp 2 (z,w))).val=inventoryGraphCoordinates «D» h₇
      (graphVerticalReader (actualGraphSlope (n := n) (d := 2*n-1) (m := «D».beforePulse) u (inventoryHeight «D» height) s immersive x) z +
        graphHorizontalReader («D».beforePulse+1) (horizontalPolarReader (n := n) (d := 2*n-1) P u door x) w)

local notation "Placed" U:arg H':arg η':arg => OriginalGraphAt g₀ g h₇ height s dist cb db lim P H' A price η' U

section ReadPlacement
variable {g₀ g h₇ height s dist cb db lim P A price η}

theorem RespondingGraph.placement {debit : ℝ → Phase1.CovariantTwoTensorField n M}
    (paid : metricJetResponse g₀ g h₇ height s dist cb db lim P debit A η price) :
    ∃ u : M → Amb, Placed u (debit A) η := by
  obtain ⟨u,sm,inj,door,hp,hd,gap,gsm,cl,gin,hmargin,gmargin,balance,err,split⟩ := paid
  exact ⟨u,sm,inj,door,hp,hd,gap,gsm,cl,gin,hmargin,gmargin,balance,err,split⟩

end ReadPlacement

section Charts
set_option synthInstance.maxHeartbeats 120000
variable {«ι» : Type*} [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (CriticalEmbedding.E n))
  (maximal : ∀ i,chart i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M)
  (K : «ι» → Set (CriticalEmbedding.E n))
  (compact : ∀ i,IsCompact (K i)) (within : ∀ i,K i⊆(chart i).target)
  (μ tol : ℝ) (F : M → CriticalEmbedding.E (criticalDim n))

/-- Bounds on the native maps and the original normalized symmetric
two-tensor over every block. The absolute radius may be further reduced
without changing the smooth placement or any of the coefficients. -/
def OriginalMetricJets : Prop :=
  ∀ J : ℕ,∃ r₀> (0:ℝ),∀ i,∀ r : {r : ℝ // 0<r},(r:ℝ)≤r₀ →
    ∀ center y : X, center+(r:ℝ) • y∈K i →
      (∀ k,2≤k → k≤J →
        ‖iteratedFDeriv ℝ k (nativePosition (u ∘ ((chart i).symm : X → M)) center r) y‖/μ≤tol ∧
        ‖iteratedFDeriv ℝ k (nativePosition (F ∘ ((chart i).symm : X → M)) center r) y‖/μ≤tol) ∧
      ∀ j≤J,‖iteratedFDeriv ℝ j (fun z : X => (μ^2)⁻¹ •
        initialSlowDefectCoordinates g H F (chart i) (center+(r:ℝ) • z)) y‖≤tol

section CoordinateEquality
variable {g₀ g h₇ height s dist cb db lim P H A price η u}

theorem OriginalGraphAt.coordinates_eq (placed : Placed u H η)
    (e : OpenPartialHomeomorph M X) (z : X) :
    initialSlowDefectCoordinates g H physical e z=initialSlowDefectCoordinates g₀ H u e z := by
  ext v w
  rw [initialSlowDefectCoordinates_apply,initialSlowDefectCoordinates_apply]
  have balance := placed.tensor (e.symm z) (inverseChartDifferential e z v) (inverseChartDifferential e z w)
  linarith only [balance]

end CoordinateEquality

include maximal compact within in
/-- The finite-atlas constant precedes the amplitude and the responding
map. It comes from the given reserved metric on the actual inverse
tangents, including both slots of the tensor. -/
theorem exists_original_chart_ceiling :
    ∃ B> (0:ℝ),∀ i,∀ z∈K i,∀ v : X, let d := inverseChartDifferential (chart i) z
      g₀.inner ((chart i).symm z) (d v) (d v)≤B^2*‖v‖^2 := by
  obtain ⟨B,hB,_,_,bounds⟩ := exists_finite_native_metric_bounds g₀ chart maximal K compact within
  exact ⟨B,hB,fun i z hz v => (bounds i z hz v).2⟩

section PurchasedJets
variable {g₀ g h₇ height s dist cb db lim P H A price η u}

include maximal compact within in
theorem OriginalGraphAt.metric_jets (placed : Placed u H η)
    (smoothH : Phase1.IsSmoothSymmetricTensor H) (hη : 0≤η) (hμ : 0<μ) (htol : 0<tol)
    (B : ℝ) (ceiling : ∀ i,∀ z∈K i,∀ v : X,let d := inverseChartDifferential (chart i) z
      g₀.inner ((chart i).symm z) (d v) (d v)≤B^2*‖v‖^2)
    (budget : η*B^2/μ^2≤tol) : OriginalMetricJets g H u chart K μ tol physical := by
  intro J
  have er (x : M) (v : TangentSpace IM x) (hv : v≠0) :
      let d := g₀.inner x v v-H x v v-inducedMetric (I := IM) u x v v
      0<d ∧ d<η*g₀.inner x v v := by
    have h := placed.error x v hv
    have t := placed.tensor x v v
    dsimp only at h ⊢
    constructor <;> linarith only [h.1,h.2,t]
  obtain ⟨a,ha,left⟩ := exists_finite_initialSlowDefect_all_orders g₀ g₀
    (fun _ _ => le_rfl) H smoothH u placed.smooth chart maximal K compact within
    (η := η) (B := B) (μ := μ) (ε := tol) hη hμ htol budget ceiling er J
  obtain ⟨b,hb,right⟩ := exists_finite_initialSlowDefect_radius g H smoothH physical placed.graph_smooth
    chart maximal K compact within μ tol hμ htol J
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro i r hr center y hy
  have first := left i r (hr.trans (min_le_left _ _)) center y hy
  have second := right i r (hr.trans (min_le_right _ _)) center y hy
  constructor
  · intro k low high
    exact ⟨first.1 k low high,second.1 k low high⟩
  · intro j hj
    have same : (fun z : X => (μ^2)⁻¹ • initialSlowDefectCoordinates g H physical (chart i) (center+(r:ℝ) • z)) =
        (fun z : X => (μ^2)⁻¹ • initialSlowDefectCoordinates g₀ H u (chart i) (center+(r:ℝ) • z)) :=
      funext fun z => congrArg (fun t => (μ^2)⁻¹ • t) (placed.coordinates_eq (chart i) _)
    rw [same]
    exact first.2 j hj

end PurchasedJets

include maximal compact within in
/-- The target tolerance and terminal slope prescribe the H2 accuracy
before choosing the responding map. All derivative orders then use that
single map, with a separate radius for each requested finite order. -/
theorem responding_graph_at_jet_accuracy {debit : ℝ → Phase1.CovariantTwoTensorField n M}
    (smoothH : Phase1.IsSmoothSymmetricTensor (debit A))
    (buy : ∀ η> (0:ℝ),metricJetResponse g₀ g h₇ height s dist cb db lim P debit A η price)
    (hμ : 0<μ) (htol : 0<tol) :
    ∃ η> (0:ℝ),∃ u : M → Amb,Placed u (debit A) η ∧
      OriginalMetricJets g (debit A) u chart K μ tol (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) := by
  obtain ⟨B,hB,ceil⟩ := exists_original_chart_ceiling g₀ chart maximal K compact within
  let η := tol*μ^2/B^2
  have hp : 0<η := div_pos (mul_pos htol (sq_pos_of_pos hμ)) (sq_pos_of_pos hB)
  have payment : η*B^2/μ^2=tol := by
    dsimp only [η]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hB.ne'),mul_div_cancel_right₀ _ (pow_ne_zero _ hμ.ne')]
  obtain ⟨u,placed⟩ := RespondingGraph.placement (buy η hp)
  exact ⟨η,hp,u,placed,OriginalGraphAt.metric_jets (chart := chart) (maximal := maximal)
    (K := K) (compact := compact) (within := within) (μ := μ) (tol := tol)
    placed smoothH hp.le hμ htol B ceil payment.le⟩

end Charts
#print axioms OriginalGraphAt.coordinates_eq
#print axioms OriginalGraphAt.metric_jets
#print axioms responding_graph_at_jet_accuracy
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
