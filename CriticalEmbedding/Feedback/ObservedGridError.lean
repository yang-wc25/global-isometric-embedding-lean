import CriticalEmbedding.Endpoint.MeanSamplingAssembly

/-!
# A common tensor estimate for the two observed sampling errors

The continuum read is available through its scalar slot comparisons
on an open source window. These comparisons yield the finite regularity
of the whole tensor, even if their individual derivative neighborhoods
are different. The spatial grid and angular error can then be added in
the operator norm before evaluating the two slots of the actual error.
-/

noncomputable section
open Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff

namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) gridChartFormSeminorm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n k : ℕ} {δ : ℝ}
local notation "Form" => ChartForm (CriticalEmbedding.E n)

/-- Each comparison supplies its own open window. Its regularity at the
center suffices for each slot and hence for the bilinear map. -/
theorem continuum_regular_of_component_jets
    {O : Set (CriticalEmbedding.E n)}
    {leading physical : CriticalEmbedding.E n → Form}
    (regular : ContDiffOn ℝ k leading O)
    {cost : ℝ} (components : ∀ z ∈ O, ∀ u v : CriticalEmbedding.E n,
      Nonempty (QuarticComponentJet (fun y ↦ (leading y - physical y) u v)
        z k δ (cost * (‖u‖*‖v‖)))) :
    ContDiffOn ℝ k physical O := by
  have gap : ContDiffOn ℝ k (leading-physical) O := by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v z hz
    obtain ⟨jet⟩ := components z hz u v
    exact (jet.reg.contDiffAt (jet.isOpen.mem_nhds jet.mem)).contDiffWithinAt
  have recovered : ContDiffOn ℝ k (leading-(leading-physical)) O := regular.sub gap
  rwa [sub_sub_cancel] at recovered

/-- Use one grid, one continuum and the same sample. No lower bound on
a density enters the composition of these jet estimates. -/
theorem observed_grid_component_jet
    {O : Set (CriticalEmbedding.E n)} (opened : IsOpen O)
    {z : CriticalEmbedding.E n} (inside : z ∈ O) (nonneg : 0 ≤ δ)
    {leading physical grid sampled gap : CriticalEmbedding.E n → Form}
    {continuousCost gridCost angularCost total : ℝ}
    (regular : ContDiffOn ℝ k leading O)
    (continuum : ∀ y ∈ O, ∀ u v : CriticalEmbedding.E n,
      Nonempty (QuarticComponentJet (fun x ↦ (leading x-physical x) u v)
        y k δ (continuousCost * (‖u‖*‖v‖))))
    (gridReg : ContDiffAt ℝ k grid z) (sampleReg : ContDiffAt ℝ k sampled z)
    (read : gap =ᶠ[𝓝 z] grid-physical)
    (spatial : δ^k * ‖iteratedFDeriv ℝ k gap z‖ ≤ gridCost)
    (angular : δ^k * ‖iteratedFDeriv ℝ k (sampled-grid) z‖ ≤ angularCost)
    (budget : gridCost+angularCost ≤ total) (u v : CriticalEmbedding.E n) :
    Nonempty (QuarticComponentJet (fun x ↦ (physical x-sampled x) u v)
      z k δ (total * (‖u‖*‖v‖))) ∧
    Nonempty (QuarticComponentJet (fun x ↦ (leading x-physical x) u v)
      z k δ (continuousCost * (‖u‖*‖v‖))) := by
  refine ⟨?_,continuum z inside u v⟩
  have whole := continuum_regular_of_component_jets regular continuum
  have physReg := whole.contDiffAt (opened.mem_nhds inside)
  refine quadrature_bilinear_jet opened inside (f:=physical-sampled)
    (physReg.sub sampleReg).contDiffWithinAt nonneg ?_ u v
  rw [(read.iteratedFDeriv ℝ k).eq_of_nhds] at spatial
  have gridError : ContDiffAt ℝ k (grid-physical) z := gridReg.sub physReg
  have angleError : ContDiffAt ℝ k (sampled-grid) z := sampleReg.sub gridReg
  have split : physical-sampled = -((grid-physical)+(sampled-grid)) := by abel
  rw [split,iteratedFDeriv_neg_apply,iteratedFDeriv_add_apply gridError angleError,norm_neg]
  calc
    _ ≤ δ^k * (‖iteratedFDeriv ℝ k (grid-physical) z‖ +
        ‖iteratedFDeriv ℝ k (sampled-grid) z‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg nonneg _)
    _ ≤ total := by rw [mul_add]; exact (add_le_add spatial angular).trans budget

end CriticalEmbedding.Endpoint
