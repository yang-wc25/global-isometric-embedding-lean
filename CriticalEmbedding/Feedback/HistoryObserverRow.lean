import CriticalEmbedding.Feedback.HistoryChartSecond
import CriticalEmbedding.Feedback.HistoryStressTransfer
import CriticalEmbedding.Feedback.MeasuredMaterialGeometry

/-! # The measured observer row and its section

A single transition carries the two stress arguments, the frame and
the right inverse. The fee is fixed for every section of every room
on this atlas, before the amplitude or its first failed state.
-/

noncomputable section
open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Installation Endpoint CriticalEmbedding.Phase1
open Installation.PolarGap
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)

theorem history_observer_row {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (A : ℝ) :
    ∃ price : ℝ, 0 ≤ price ∧ ∀ {k : ℕ} (F : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ F →
    ∀ (ob own : OpenPartialHomeomorph M X), ob ∈ maximalAtlas IM ∞ M → own ∈ maximalAtlas IM ∞ M →
    ∀ (σ : ℝ) (N : NormalMeanChart S k F own σ), N.stress = tensor →
    ∀ z ∈ ob.target, ob.symm z ∈ own.source →
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let inv := (ob : M → X) ∘ (own.symm : X → M)
    let G := F ∘ (ob.symm : X → M)
    let frame := N.frame ∘ back
    let idn := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let row := physicalMaterialShapeRow tensor σ G frame idn z
    back z ∈ N.domain →
    row = (N.row (back z)).comp (historyStress tensor (fderiv ℝ back z)) ∧
    (∀ v, frame z v ∈ firstJetNormal (fderiv ℝ G z)) ∧ Surjective row ∧
    ∀ (K : ℝ) (section₀ : CriticalEmbedding.E k →L[ℝ] S),
      RightInverse section₀ (N.row (back z)) → ‖section₀‖ ≤ K → ‖fderiv ℝ inv (back z)‖ ≤ A →
      ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv row‖ ≤
        1+price*K := by
  obtain ⟨price,nn,cap⟩ := history_stress_price tensor A
  refine ⟨price,nn,?_⟩
  intro k F smooth ob own o i σ N same z hz active back inv G frame idn row here
  let pull := historyStress tensor (fderiv ℝ back z)
  let push := historyStress tensor (fderiv ℝ inv (back z))
  obtain ⟨normal,second⟩ := history_chart_second F smooth ob own o i z hz active
  have reg : ContDiffAt ℝ ∞ G z :=
    ((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas o)).contDiffOn).contDiffAt
      (ob.open_target.mem_nhds hz)
  have reading : PhysicalRowReading tensor σ G frame idn
      (fun x => (N.row (back x)).comp (historyStress tensor (fderiv ℝ back x))) z := by
    intro u v
    simp only [ContinuousLinearMap.comp_apply,history_stress_slot,idn,ContinuousLinearMap.comp_id]
    rw [←same,N.shape (back z) here]
    change σ⁻¹ • (N.frame (back z)).adjoint
        (nativeSecondFormArray (F ∘ (own.symm : X → M)) (back z) (fderiv ℝ back z u) (fderiv ℝ back z v)) =
      σ⁻¹ • (N.frame (back z)).adjoint (nativeSecondFormArray G z u v)
    exact congrArg (fun w => σ⁻¹ • (N.frame (back z)).adjoint w) (second u v).symm
  have equal : row = (N.row (back z)).comp pull := (reading.eq_material reg).symm
  have cancel : RightInverse push pull :=
    history_stress_inverse tensor _ _ (history_chart_differentials ob own o i z hz active).1
  refine ⟨equal,?_,?_,?_⟩
  · intro v
    rw [show firstJetNormal (fderiv ℝ G z) = _ from normal]
    exact N.normal _ here v
  · rw [equal]
    exact (N.onto (back z) here).comp cancel.surjective
  · intro K section₀ right bounded jac
    have witness : RightInverse (push.comp section₀) row := by
      intro v
      rw [equal]
      change N.row (back z) (pull (push (section₀ v))) = v
      rw [show pull (push (section₀ v)) = section₀ v from cancel (section₀ v)]
      exact right v
    exact measured_riesz_section_price row (push.comp section₀) witness
      ((push.opNorm_comp_le section₀).trans (mul_le_mul (cap _ jac) bounded (norm_nonneg _) nn))

#print axioms history_observer_row

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
