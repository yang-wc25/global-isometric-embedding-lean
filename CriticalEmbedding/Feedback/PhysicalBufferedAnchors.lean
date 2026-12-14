import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates

/-! Choose the finite stems with room to close each selected window.
Only the material cover is refined. The original cells, charts, laws,
angular radii and all tests on their full perturbation boxes are retained. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Bundle Manifold Set Function Module Filter Topology GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 GlobalEmbedding.Upgrade NewBatch01 NewBatch06
open scoped Classical ContDiff BigOperators TensorProduct InnerProductSpace Matrix.Norms.Elementwise
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev anchorMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev anchorMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev anchorMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] anchorMapNorm anchorMapSeminorm anchorMapSpace

private abbrev anchorMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev anchorMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := anchorMapNorm A B
  infer_instance

attribute [local instance 2300] anchorMapOpNorm anchorMapTopology

variable {n h : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "Model" => CriticalEmbedding.E n
open MeasureTheory Metric SignedPencils.P04
variable {A₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁]
  {ambient paid : ℕ} {embed : M→CriticalEmbedding.E ambient}
  {B₁ : Set A₁} {material : A₁→M}
  {names₁ : Fin h ≃ Fin paid ⊕ (Unit ⊕ Fin (ambient-n))}
  {room : ReferenceOutputRoom embed B₁ material names₁}
local notation "Out₁" => CriticalEmbedding.E h
local notation "Full₁" => (CriticalEmbedding.E (paid+1) × CriticalEmbedding.E ambient)
local notation "Stem₁" => (A₁ × (Out₁ →L[ℝ] Out₁))
local notation "Raw₁" => (Stem₁ × ((Fibre →L[ℝ] Out₁) × (Model →L[ℝ] Fibre →L[ℝ] Out₁)))

/-- One finite cover, with its original labels and a closed neighborhood in each test. -/
theorem ReferenceOutputRoom.SamplingTemplate.buffered_anchors
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre≃L[ℝ]StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁→Fibre→L[ℝ]Full₁} {angular : A₁→Model→L[ℝ]Fibre→L[ℝ]Full₁}
    {stress : A₁→Fibre} {sign : A₁→ℝ} {r₀ : ℝ}
    {law : B₁→∀ d,Measure (NativeMarkSource 96 d)}
    {body : B₁→∀ d,Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room tensor metric basis packet angular stress sign law body r₀)
    : ∃ A : T.AnchoredFamily, ∀ i, closure (A.window i) ⊆ T.window (A.index i) := by
  classical
  let Z := room.core ×ˢ orthogonalOutputActions Out₁
  letI : CompactSpace Z :=
    isCompact_iff_compactSpace.mp (room.compact.prod (isCompact_orthogonalOutputActions (N:=Out₁)))
  have pos : 0 < r₀ := T.positive
  choose pick hit using T.cover
  let U (z : Z) := T.window (pick z) ∩ Metric.ball z (r₀/3)
  have openU (z : Z) : IsOpen (U z) := (T.paid (pick z)).1.inter Metric.isOpen_ball
  choose b bp fits using fun z : Z =>
    Metric.isOpen_iff.mp (openU z) z ⟨hit z,Metric.mem_ball_self (by positivity)⟩
  let V (z : Z) := Metric.ball z (b z / 2)
  have openV (z : Z) : IsOpen (V z) := Metric.isOpen_ball
  have center (z : Z) : z ∈ V z := Metric.mem_ball_self (half_pos (bp z))
  have safe (z : Z) : closure (V z) ⊆ T.window (pick z) ∩ Metric.ball z (r₀/3) :=
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball (half_lt_self (bp z))).trans (fits z))
  have total : (Set.univ : Set Z) ⊆ ⋃ z : Z, V z := fun z _ => mem_iUnion.mpr ⟨z,center z⟩
  obtain ⟨anchors,covered⟩ := isCompact_univ.elim_finite_subcover V openV total
  let code : Fin (Fintype.card anchors) ≃ anchors := (Fintype.equivFin anchors).symm
  let W (l : Fin (Fintype.card anchors)) := V (code l).val
  have openW (l : Fin (Fintype.card anchors)) : IsOpen (W l) := openV _
  have coverW : (Set.univ : Set Z) ⊆ ⋃ l, W l := by
    intro z _
    obtain ⟨a,ha,hz⟩ := mem_iUnion₂.mp (covered (mem_univ z))
    refine mem_iUnion.mpr ⟨code.symm ⟨a,ha⟩,?_⟩
    change z ∈ V (code (code.symm ⟨a,ha⟩)).val
    simpa only [Equiv.apply_symm_apply] using hz
  obtain ⟨δ,hδ,lebesgue⟩ := lebesgue_number_lemma_of_metric isCompact_univ openW coverW
  let radius := min (δ/2) (r₀/3)
  have radPos : 0 < radius := lt_min (half_pos hδ) (by positivity)
  have radSmall : radius < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have covers (z : Z) : ∃ l, Metric.closedBall z radius ⊆ W l := by
    obtain ⟨l,hl⟩ := lebesgue z (mem_univ z)
    exact ⟨l,(Metric.closedBall_subset_ball radSmall).trans hl⟩
  let A : T.AnchoredFamily :=
    { count := Fintype.card anchors
      anchor := fun l => (code l).val
      index := fun l => pick (code l).val
      window := W
      open_window := openW
      at_anchor := fun l => center _
      inside := fun l z hz => (safe (code l).val (subset_closure hz)).1
      «near» := fun l z hz => Metric.mem_ball.mp (safe (code l).val (subset_closure hz)).2
      radius := radius
      positive := radPos
      small := min_le_right _ _
      cover := covers }
  exact ⟨A,fun l z hz => (safe (code l).val hz).1⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.buffered_anchors
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
