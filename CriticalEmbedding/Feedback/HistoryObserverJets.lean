import CriticalEmbedding.Feedback.HistoryChartSecond
import CriticalEmbedding.Feedback.MeasuredMaterialGeometry
import CriticalEmbedding.Coefficients.NativeMaterialTensorPullback

/-! # Jet prices on the actual observed room

Read both covariant slots of the normalized second form on the common
overlap. The high and low estimates below use the same chart, domain
and frame. The value at an isolated sample never substitutes for a
neighborhood equality.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Convergence.Smoothing Installation Endpoint CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

private abbrev historyFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)
private abbrev historyFormSemi (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)
attribute [local instance 2400] historyFormNorm historyFormSemi
private abbrev historyFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)
attribute [local instance 2400] historyFormSpace

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {v : ℝ // 0 < v}

theorem history_observer_columns (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (ob own : OpenPartialHomeomorph M X)
    (o : ob ∈ maximalAtlas IM ∞ M) (i : own ∈ maximalAtlas IM ∞ M)
    (σ : ℝ) (N : NormalMeanChart S k F own σ) (O Z : Set X)
    (opened : IsOpen O) (body : Z ⊆ O) (inside : O ⊆ ob.target ∩ ob.symm ⁻¹' own.source)
    (v : Pos) (small : (v:ℝ) ≤ 1) (J : ℕ) (A row : ℝ) (one : 1 ≤ A) :
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let idn := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let col := fun l : Fin k => normalizedNormalShapeRow σ (F ∘ (ob.symm : X → M))
      (physicalShapeColumns (N.frame ∘ back) idn l)
    MapsTo back O N.domain → WeightedJetBound J v (back '' Z) N.row row →
    (∀ z ∈ Z, ∀ j, 1 ≤ j → j ≤ J+1 → ‖iteratedFDeriv ℝ j back z‖ ≤ A^j) →
    ∀ l, ContDiffOn ℝ ∞ (col l) O ∧ WeightedJetBound J v Z (col l)
      (materialTensorPullbackPrice J A*(‖physicalNormalColumnRead N.stress l‖*row)) := by
  intro back idn col maps rows transition l
  let actual := normalizedNormalShapeRow σ (F ∘ (own.symm : X → M))
    (physicalShapeColumns N.frame idn l)
  let pulled := fun y => (actual (back y)).bilinearComp (fderiv ℝ back y) (fderiv ℝ back y)
  have reg : ContDiffOn ℝ ∞ back O := (maximalTransition_contDiffOn i o).mono inside
  have image : back '' Z ⊆ N.domain := by
    rintro _ ⟨z,hz,rfl⟩
    exact maps (body hz)
  have owned := measured_column_jet_on N N.openDomain Subset.rfl image v J rows l
  have original : ContDiffOn ℝ ∞ actual N.domain := owned.smooth
  have equal : EqOn (col l) pulled O := by
    intro z hz
    have second := (history_chart_second F smooth ob own o i z
      (inside hz).1 (inside hz).2).2
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change normalizedNormalShapeRow σ (F ∘ (ob.symm : X → M))
        (physicalShapeColumns (N.frame ∘ back) idn l) z a b =
      normalizedNormalShapeRow σ (F ∘ (own.symm : X → M))
        (physicalShapeColumns N.frame idn l) (back z) (fderiv ℝ back z a) (fderiv ℝ back z b)
    let v := N.frame (back z) (idn z (EuclideanSpace.single l 1))
    change σ⁻¹ * inner ℝ v (nativeSecondFormArray (F ∘ (ob.symm : X → M)) z a b) =
      σ⁻¹ * inner ℝ v (nativeSecondFormArray (F ∘ (own.symm : X → M))
        (back z) (fderiv ℝ back z a) (fderiv ℝ back z b))
    exact congrArg (fun w => σ⁻¹ * inner ℝ v w) (second a b)
  have pull : ContDiffOn ℝ ∞ pulled O := by
    have jac := reg.fderiv_of_isOpen opened (m:=∞) (by simp)
    let flip := ContinuousLinearMap.flipₗᵢ ℝ X X ℝ
    have left := (original.comp reg maps).clm_comp jac
    exact flip.contDiff.comp_contDiffOn ((flip.contDiff.comp_contDiffOn left).clm_comp jac)
  have estimate := material_tensor_pullback_price back actual opened N.openDomain reg original
    body (fun _ hz => maps (body hz)) v small J one owned.budget.2 transition
  refine ⟨pull.congr equal,weighted_jet_of_germs pulled (col l) Z v J estimate ?_⟩
  exact fun _ hz => equal.eventuallyEq_of_mem (opened.mem_nhds (body hz))

theorem history_observer_frame {F : M → Y} {own : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S k F own σ) (back : X → X) {O Z : Set X}
    (opened : IsOpen O) (body : Z ⊆ O)
    (reg : ContDiffOn ℝ ∞ back O) (maps : MapsTo back O N.domain)
    (v : Pos) (small : (v:ℝ) ≤ 1) (J : ℕ) (A : ℝ) (one : 1 ≤ A)
    (frames : WeightedJetBound J v (back '' Z) N.frame 2)
    (transition : ∀ z ∈ Z, ∀ j, 1 ≤ j → j ≤ J → ‖iteratedFDeriv ℝ j back z‖ ≤ A^j) :
    ContDiffOn ℝ ∞ (N.frame ∘ back) O ∧
      WeightedJetBound J v Z (N.frame ∘ back) (((J.factorial:ℝ)*A^J)*2) := by
  have nn := zero_le_one.trans one
  refine ⟨N.frameSmooth.comp reg maps,by positivity,?_⟩
  intro j hj z hz
  have here : WeightedJetBound J v {back z} N.frame 2 := by
    refine ⟨frames.1,?_⟩
    intro l hl y hy
    rw [mem_singleton_iff.mp hy]
    exact frames.2 l hl _ ⟨z,hz,rfl⟩
  exact (weighted_jet_coordinate_composition_at back N.frame opened N.openDomain reg N.frameSmooth
    z (body hz) (maps (body hz)) v small J one here (transition z hz)).2 j hj z (mem_singleton _)

#print axioms history_observer_columns
#print axioms history_observer_frame

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
