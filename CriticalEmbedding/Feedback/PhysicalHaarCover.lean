import CriticalEmbedding.Feedback.MaterialHaarRoom
import CriticalEmbedding.Feedback.PhysicalProductColumns

/-! The actual material graph reads every covector of the assigned
chart. A change of its forcing, support or reference scale preserves
the original signed columns whenever the row geometry agrees. -/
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

variable {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
  (D₀ : NormalMeanChart Vg qFrame F e σ)
local notation "laws" => (fun j : Fin P.count => μ (P.sheet j) (P.arity j))
local notation "bodies" => (fun j : Fin P.count => body (P.sheet j) (P.arity j))


namespace MaterialHaarRoom

def originalCovectors (z : Model) (j : Fin P.count) : StrongDual ℝ Vg :=
  N.primaryColumn z (compactMaterialHaar (bodies j) (laws j)) (P.mark j z)

def originalCoordinates (z : Model) : StrongDual ℝ Vg →L[ℝ] Model :=
  nativeMeanGraphRead N P.graph P.coordinates z

def originalVectors (z : Model) (j : Fin P.count) : Model :=
  P.originalCoordinates z (P.originalCovectors z j)

theorem original_vectors_smooth (j : Fin P.count) :
    ContDiffOn ℝ ∞ (fun z => P.originalVectors z j) P.window :=
  nativeMeanGraphColumn_smooth N P.graph P.coordinates P.window id contDiffOn_id
    (fun _ hz => P.inDomain hz) _ (P.regular j)

#print axioms originalCovectors
#print axioms originalCoordinates
#print axioms originalVectors
#print axioms original_vectors_smooth

private def matchKernel (U V : Submodule ℝ Vg) (h : U = V) : U ≃L[ℝ] V := by
  subst V
  exact ContinuousLinearEquiv.refl ℝ U

private theorem matchKernel_val (U V : Submodule ℝ Vg) (h : U = V) (x : U) :
    (matchKernel U V h x : Vg) = (x : Vg) := by
  subst V
  rfl

variable (stress : N.stress = D₀.stress) (frame : N.frame = D₀.frame)
  (row : N.row = D₀.row) (metric : N.metric = D₀.metric)
  (sub : D₀.domain ⊆ P.window)

def assignedCoordinates (z : D₀.domain) : (D₀.row z.val).ker ≃L[ℝ] Model :=
  (matchKernel (D₀.row z.val).ker (N.row z.val).ker (by rw [row])).trans
    ((P.graph.fiberEquiv z.val (P.inGraph (sub z.property))).symm.trans P.coordinates)

include metric in
theorem assigned_coordinates_read (z : D₀.domain) (T : StrongDual ℝ Vg) :
    P.originalCoordinates z.val T =
      P.assignedCoordinates D₀ row sub z (D₀.projectMean z.val z.property T) := by
  rw [originalCoordinates,nativeMeanGraphRead_same N P.graph P.coordinates z.val
    (P.inDomain (sub z.property)) (P.inGraph (sub z.property))]
  unfold assignedCoordinates
  simp only [ContinuousLinearEquiv.trans_apply]
  apply congrArg P.coordinates
  apply congrArg (P.graph.fiberEquiv z.val (P.inGraph (sub z.property))).symm
  apply Subtype.ext
  rw [matchKernel_val]
  change metricKernelProjection (N.metric z.val) (N.row z.val) ((N.metric z.val).symm T) =
    metricKernelProjection (D₀.metric z.val) (D₀.row z.val) ((D₀.metric z.val).symm T)
  rw [metric,row]

#print axioms assignedCoordinates
#print axioms assigned_coordinates_read

include stress frame row metric in
theorem assigned_integrand (z : Model) (m : MeanAngularMark n) :
    D₀.primaryIntegrand z m = N.primaryIntegrand z m := by
  simp only [NormalMeanChart.primaryIntegrand,NormalMeanChart.primaryVector,stress,frame,row,metric]

#print axioms assigned_integrand

variable [haar : ∀ j : Fin P.count, (μ (P.sheet j) (P.arity j)).IsAddHaarMeasure]
  (compact : ∀ j : Fin P.count, IsCompact (body (P.sheet j) (P.arity j)))

def assignedMenu (z : D₀.domain) : PhysicalMeanMenu D₀ z.val z.property (univ.pi bodies) :=
  productColumnMenu (N:=D₀) laws bodies compact P.mass z.val z.property P.positiveCount
    (P.assignedCoordinates D₀ row sub z) (fun j => P.mark j z.val)
    (by
      intro j
      have same : D₀.primaryIntegrand z.val = N.primaryIntegrand z.val :=
        funext (assigned_integrand D₀ stress frame row metric z.val)
      rw [same]
      exact P.integrable z.val (sub z.property) j)

local notation "Q" => P.assignedMenu D₀ stress frame row metric sub compact

theorem assigned_column (z : D₀.domain) (j : Fin P.count) :
    (Q z).column j = P.originalCovectors z.val j := by
  unfold assignedMenu
  rw [product_column_projection]
  have same : D₀.primaryIntegrand z.val = N.primaryIntegrand z.val :=
    funext (assigned_integrand D₀ stress frame row metric z.val)
  unfold originalCovectors NormalMeanChart.primaryColumn
  rw [same]

theorem assigned_vector (z : D₀.domain) (j : Fin P.count) :
    (Q z).vector j = P.originalVectors z.val j := by
  unfold PhysicalMeanMenu.vector originalVectors
  rw [assigned_column,P.assigned_coordinates_read D₀ row metric sub] <;> rfl

#print axioms assignedMenu
#print axioms assigned_column
#print axioms assigned_vector

variable (sign : ∀ z ∈ D₀.domain, ∀ u : CriticalEmbedding.E n, u ≠ 0 → ∃ j, 0 < inner ℝ (P.originalVectors z j) u)

def assignedCover (z : D₀.domain) : PhysicalMeanCover D₀ z.val z.property (univ.pi bodies) where
  count := 1
  menu := fun _ => Q z
  signed := by
    intro _ u hu
    obtain ⟨j,hj⟩ := sign z.val z.property u hu
    refine ⟨j,?_⟩
    rw [assigned_vector]
    exact hj
  mask := fun _ => 1
  guard := fun _ => 1
  partition := by simp

local notation "Ac" => P.assignedCover D₀ stress frame row metric sub compact sign

def assignedLabels (z : D₀.domain) :
    Fin P.count ≃ ((b : Fin (Ac z).count) × Fin ((Ac z).menu b).count) where
  toFun j := ⟨(0 : Fin 1),j⟩
  invFun x := x.2
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨b,j⟩
    have uniq : ∀ t : Fin 1, t = 0 := fun _ => Subsingleton.elim _ _
    have single : b = (0 : Fin 1) := uniq b
    subst b
    rfl

#print axioms assignedCover
#print axioms assignedLabels

end MaterialHaarRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
