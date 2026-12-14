import CriticalEmbedding.Feedback.HistoryRetainedWords
import CriticalEmbedding.Feedback.PhysicalRevisits

/-! # Actual fields of the installed multilayer list

Each real and imaginary field is the retained global Hermite field
multiplied by the mass factor and the layer factor. Hence its support
is contained in the original closed body, even at zero mass.
-/

noncomputable section
open Set Function Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Endpoint Installation CriticalEmbedding.Phase1
variable {n levels : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

theorem history_measured_fields (P : PhysicalBand n M) (W : QuarticWeight n M)
    (slot : Fin P.count → Fin W.count)
    (smooth : ∀ i, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ (W.imagField (slot i)))
    (weight : Fin P.count → ℝ) (i : Fin P.count) (body : Set M)
    (live : tsupport (W.realField (slot i)) ⊆ body ∧ tsupport (W.imagField (slot i)) ⊆ body) :
    let F := P.measured W slot smooth weight
    F.wavelength i = P.wavelength i ∧
    F.primary.realPosition i = Real.sqrt (weight i) • W.realField (slot i) ∧
    F.primary.imagPosition i = Real.sqrt (weight i) • W.imagField (slot i) ∧
    tsupport (F.primary.realPosition i) ⊆ body ∧ tsupport (F.primary.imagPosition i) ⊆ body :=
  ⟨rfl,rfl,rfl,
    (tsupport_smul_subset_right (fun _ : M => Real.sqrt (weight i)) (W.realField (slot i))).trans live.1,
    (tsupport_smul_subset_right (fun _ : M => Real.sqrt (weight i)) (W.imagField (slot i))).trans live.2⟩

#print axioms history_measured_fields

theorem history_total_fields
    (family : Fin levels → PhysicalBand n M) (s : Fin levels → ℝ) (sn : ∀ i, 0 ≤ s i)
    (a : Fin (Fintype.card (Label family))) (body : Set M) :
    let pos := read family a
    let F := (family pos.1).primary
    let U := total family s
    let c := Real.sqrt (s pos.1)
    tsupport (F.realPosition pos.2) ⊆ body → tsupport (F.imagPosition pos.2) ⊆ body →
    U.label a = sampledPrimaryLabel a ∧
    U.weight.realField a = c • F.realPosition pos.2 ∧
    U.weight.imagField a = c • F.imagPosition pos.2 ∧
    tsupport (U.weight.realField a) ⊆ body ∧ tsupport (U.weight.imagField a) ⊆ body := by
  intro pos F U c re im
  have fields := positions family s sn
  have r : U.weight.realField a = c • F.realPosition pos.2 :=
    congrArg (fun G : GlobalSamplingPrimary (Fin (Fintype.card (Label family))) n M => G.realPosition a) fields
  have t : U.weight.imagField a = c • F.imagPosition pos.2 :=
    congrArg (fun G : GlobalSamplingPrimary (Fin (Fintype.card (Label family))) n M => G.imagPosition a) fields
  refine ⟨rfl,r,t,?_,?_⟩
  · rw [r]
    exact (tsupport_smul_subset_right (fun _ : M => c) (F.realPosition pos.2)).trans re
  · rw [t]
    exact (tsupport_smul_subset_right (fun _ : M => c) (F.imagPosition pos.2)).trans im

#print axioms history_total_fields

end CriticalEmbedding.Feedback.PhysicalBand
