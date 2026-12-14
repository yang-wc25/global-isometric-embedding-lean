import CriticalEmbedding.Feedback.PhysicalHaarCover
import CriticalEmbedding.Feedback.PhysicalTemplateTransfer

/-! The assigned menu needs no new choice of labels, projected vectors
or smooth readers. The actual material coordinates give its template
and every component of the selected geometry. -/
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

variable {m : ℕ} (slots : Fin m ≃ Fin P.count)

def originalTemplate (z : Model) : PhysicalTemplate (StrongDual ℝ Vg) n m :=
  fun _ => (fun j => P.originalCovectors z (slots j),P.originalCoordinates z,1,1)

theorem original_template_smooth : ContDiffOn ℝ ∞ (P.originalTemplate slots) P.window := by
  have cols : ContDiffOn ℝ ∞ (fun z j => P.originalCovectors z (slots j)) P.window :=
    contDiffOn_pi.mpr (fun j => P.regular (slots j))
  have reader : ContDiffOn ℝ ∞ P.originalCoordinates P.window :=
    (nativeMeanGraphRead_smooth N P.graph P.coordinates).mono P.inDomain
  exact contDiffOn_pi.mpr fun _ =>
    cols.prodMk (reader.prodMk (contDiffOn_const.prodMk contDiffOn_const))

theorem original_template_body (U : Set Model) (cap δ : ℝ)
    (bounded : ∀ z ∈ U, ‖P.originalTemplate slots z‖ ≤ cap)
    (visible : ∀ z ∈ U, ∀ u : Model, ‖u‖ = 1 → ∃ j, δ ≤ inner ℝ (P.originalVectors z j) u)
    (a : Fin m) :
    MapsTo (P.originalTemplate slots) U (PhysicalTemplate.body a cap δ) := by
  intro z hz
  refine ⟨bounded z hz,?_⟩
  intro u hu
  obtain ⟨j,hj⟩ := visible z hz u hu
  obtain ⟨l,rfl⟩ := slots.surjective j
  exact ⟨l,hj⟩

theorem original_signed_of_gap (U : Set Model) (δ : ℝ) (hd : 0 < δ)
    (visible : ∀ z ∈ U, ∀ u : Model, ‖u‖ = 1 → ∃ j, δ ≤ inner ℝ (P.originalVectors z j) u) :
    ∀ z ∈ U, ∀ u : Model, u ≠ 0 → ∃ j, 0 < inner ℝ (P.originalVectors z j) u := by
  intro z hz u hu
  have h : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have unit : ‖‖u‖⁻¹ • u‖ = 1 := by
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),h.ne']
  obtain ⟨j,hj⟩ := visible z hz _ unit
  have hit : 0 < ‖u‖⁻¹ * inner ℝ (P.originalVectors z j) u := by
    simpa only [real_inner_smul_right] using hd.trans_le hj
  refine ⟨j,?_⟩
  by_contra! non
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr h).le non)) hit

#print axioms originalTemplate
#print axioms original_template_smooth
#print axioms original_template_body
#print axioms original_signed_of_gap

variable (stress : N.stress = D₀.stress) (frame : N.frame = D₀.frame)
  (row : N.row = D₀.row) (metric : N.metric = D₀.metric)
  (sub : D₀.domain ⊆ P.window)
  [haar : ∀ j, (μ (P.sheet j) (P.arity j)).IsAddHaarMeasure] (compact : ∀ j, IsCompact (body (P.sheet j) (P.arity j)))
  (sign : ∀ z ∈ D₀.domain, ∀ u : CriticalEmbedding.E n, u ≠ 0 → ∃ j, 0 < inner ℝ (P.originalVectors z j) u)


variable (G : SpatialGaussianFamily (site:=site) (i:=i)
    (P.assignedCover D₀ stress frame row metric sub compact sign) (Fin P.count))
  (named : G.labels = P.assignedLabels D₀ stress frame row metric sub compact sign)

include named in
theorem assigned_label_index (z : D₀.domain) (j : Fin P.count) :
    j = (G.labels z j).2 := by
  have same : G.labels z j = P.assignedLabels D₀ stress frame row metric sub compact sign z j :=
    congrArg (fun f => f j) (congrFun named z)
  rw [same] <;> rfl

#print axioms assigned_label_index

variable (U : Set (CriticalEmbedding.E n)) (op : IsOpen U) (covers : D₀.domain ⊆ U)
  (inside : U ⊆ P.window)
  (positive : ∀ z ∈ U, ∀ u : CriticalEmbedding.E n, u ≠ 0 → ∃ j, 0 < inner ℝ (P.originalVectors z j) u)
  (gate : CriticalEmbedding.E n → ℝ) (smooth : ContDiff ℝ ∞ gate) (live : tsupport gate ⊆ U)
  (one : ∀ z ∈ D₀.domain, gate z = 1)

def assignedGeometry (a : Fin P.count) : G.SelectedLabelGeometry a where
  dim := n
  count := P.count
  count_pos := P.positiveCount
  label := a
  domain := U
  openDomain := op
  contains := covers
  columns := P.originalVectors
  read := P.originalCoordinates
  mask := fun _ => 1
  guard := fun _ => 1
  smoothColumns := fun j => (P.original_vectors_smooth j).mono inside
  smoothRead := (nativeMeanGraphRead_smooth N P.graph P.coordinates).mono (inside.trans P.inDomain)
  smoothMask := contDiffOn_const
  smoothGuard := contDiffOn_const
  signed := positive
  enumeration := fun _ => Equiv.refl (Fin P.count)
  coordinates := fun _ => ContinuousLinearEquiv.refl ℝ Model
  named := fun z => P.assigned_label_index D₀ stress frame row metric sub compact sign G named z a
  sameColumns := fun z j => (P.assigned_vector D₀ stress frame row metric sub compact z j).symm
  sameRead := fun z T => P.assigned_coordinates_read D₀ row metric sub z T
  sameMask := fun _ => rfl
  sameGuard := fun _ => rfl
  cutoff := gate
  smoothCutoff := smooth
  supportCutoff := live
  plateau := one

#print axioms assignedGeometry

end MaterialHaarRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
