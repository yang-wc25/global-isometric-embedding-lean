import CriticalEmbedding.Endpoint.FundedPairInvoices
import CriticalEmbedding.Coefficients.NativeElectedHistoryBalance

/-! Payment of each measured first in the actual copy partition used by
the elected terminal map. The coupling interval precedes every choice of
copy weight. In particular the graph and the invoice share one positive
coupling and one partition. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint
open Bundle Set Function Filter Manifold Matrix GlobalEmbedding.Paper
open Coefficients Coefficients.Continuation Coefficients.FlagStarRows Coefficients.DenseRewrittenFunding
open Coefficients.DenseFundedCharacters Coefficients.DirectedMasterFunding
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.SharpBaseline
open Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.PhysicalRegister
open Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
open Installation.TerminalShapeBudget Installation.FiniteInstallationFamily Installation.ElectedHarmonics
open Convergence Convergence.Smoothing
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open Incidence.ActualCopies Incidence.DetectorElection

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
variable («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Src" => Eu n
local notation "Groups" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

private theorem first_in_material_chart (e : OpenPartialHomeomorph M (Eu n))
    (chart : e∈IsManifold.maximalAtlas 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M) {x : Eu n} (inside : x∈e.target)
    (f : M → ℝ) (reg : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ f) :
    DifferentiableAt ℝ (f ∘ (e.symm : Eu n → M)) x :=
  mdifferentiableAt_iff_differentiableAt.mp ((reg.mdifferentiableAt (by simp)).comp x
    ((contMDiffAt_symm_of_mem_maximalAtlas chart inside).mdifferentiableAt (by simp)))

/-- The measured implications are uniform in the copy weights. The true
old residual, directed master and receiver have separately elected
firsts at every point where the corresponding weight is active. -/
theorem fixed_elected_payment_firsts {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (Cdrop : ℕ) (f₀ : «D».Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ Src) (g : ContMDiffRiemannianMetric 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ Src (TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : Site → Set M) (cut η : Site → M → ℝ)
    (w : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (floor lo hi δ : ℝ)
    (sites : InstalledRewrittenSites (I:=𝓘(ℝ,EuclideanSpace ℝ (Fin n))) pos «D».name (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) w ρ sf θ sw K O cut η floor)
    (tubes : NestedBankTubes (intrinsicBankLoss (I:=𝓘(ℝ,EuclideanSpace ℝ (Fin n))) pos (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)))
      (fun _ => univ) θ sw)
    (hθ : ∀ a, ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (cand : NativeFourierCandidate «D» Cdrop f₀ t b g ρ sf θ sw cut η lo hi C code z choices)
    :
    let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let base (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z choices «D».name ρ θ raw i x
    ∃ a > (0:ℝ), ∀ ε ∈ Ioc 0 a, ∀ ψ : Groups → Fin 2 → M → ℝ,
      WholePaymentFirsts «D» z choices raw sf cut η C code ψ ε
        (solvedScalarFamily (nativeMeasuring «D») η base ε) := by
  classical
  intro raw base
  obtain ⟨a,ha,rows⟩ := elected_funded_firsts «D» z choices Cdrop f₀ hf t b g ρ sf θ sw K O cut η w floor lo hi δ
    sites tubes hθ code C cand
  have win := cand.2.2.2.2.1 δ
  obtain ⟨bnd,hb,equations⟩ := nativePaid_scalar_interval «D» z choices raw ρ sf θ cut η b g lo hi δ C _ win
  refine ⟨min a bnd,lt_min ha hb,?_⟩
  intro ε interval ψ
  let Φ := solvedScalarFamily (nativeMeasuring «D») η base ε
  have ok₁ : ε∈Ioc 0 a := ⟨interval.1,interval.2.trans (min_le_left _ _)⟩
  have ok₂ : ε∈Ioc 0 bnd := ⟨interval.1,interval.2.trans (min_le_right _ _)⟩
  obtain ⟨five,three⟩ := rows ε ok₁
  obtain ⟨smooth,solve,_⟩ := equations ε ok₂
  unfold WholePaymentFirsts
  intro G V N Ord W nw iw cw T debit L strength e chart inv data F old pairs recvs physical initial price width v y _ target
  let x := v.point y
  have hs (j : «D».Inputs) : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (raw j) :=
    (hf j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  have hg (i : PhysicalVertices n (Fin «D».ordinaryCount)) : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (G i) :=
    linearMaterialPotential_smooth _ _ (fun j => hs (.inl j))
  let sup (j : Edge (oldIncidence pos)) (u : M) := oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * raw (.inr (.inl j)) u
  let ex (a : Fin 2) (j : PaidName (Quints n) (Triples n)) (u : M) := (z.masterScale a:ℝ)*raw (.inr (.inr (a,j))) u
  have zero := installed_receiver_zero pos «D».name raw w ρ sf θ sw K O cut η floor sites tubes
  have eligible := nativeOptionalMask_enabled «D» raw w ρ sf θ sw K O cut η floor sites
  let paidPair := fun a j c u => ψ (a,.inr j) c u
  let base' := withNativeResidualMasks «D» debit sf η inv
  intro evt copy
  cases evt with
  | inr o =>
    apply receiverPlan_firsts_of_elected «D» T z choices raw base' cut C V L strength ε Φ inv _ x
    intro s p c active
    exact five s p c e chart x target active
  | inl o =>
    rcases o with ⟨⟨⟨i,h⟩,⟨j,k⟩⟩,ch⟩
    cases i with
    | inl r =>
      cases j with
      | inl s =>
        apply registeredResidualPair_firsts «D» T z choices raw debit ρ sf cut η C V L strength Φ inv x eligible paidPair
        · intro l
          exact first_in_material_chart e chart target _ (hg _)
        · intro ij l r on₁ on₂
          exact (solved_old_pair_firsts «D» z choices G ρ sup θ ex hg sites.layout.flag_smooth
            (fun i u => ((sites.layout.flag_range i) (mem_range_self u)).1) (fun j => contMDiff_const.mul (hs _))
            η ε Φ smooth solve ij l r e chart x target on₁ on₂).2
      | inr s =>
        intro charged
        have nz := (pair_invoice_data v.main v.receiverSize (.inl r,h) (.inr s,k) ch x
          (fun hz => charged (by rw [hz,mul_zero]))).2
        exact (nz (mixed_pair_invoices_zero F data L id r s h k ch x).1).elim
    | inr r =>
      cases j with
      | inl s =>
        intro charged
        have nz := (pair_invoice_data v.main v.receiverSize (.inr r,h) (.inl s,k) ch x
          (fun hz => charged (by rw [hz,mul_zero]))).2
        exact (nz (mixed_pair_invoices_zero F data L id s r k h ch x).2).elim
      | inr s =>
        apply registeredMasterPair_firsts «D» T z choices raw base' cut C V L strength Φ inv x θ zero paidPair
        · intro a q
          exact first_in_material_chart e chart target _ (linearMaterialPotential_smooth _ _ (fun j => hg (.inr (a,j))))
        · intro a j l r hon
          exact three a j l r e chart x target hon
        · exact old

/-- Choose the graph and the physical firsts on the same coupling.
The copy weights are the actual protected partition occurring in the
native terminal invoice. -/
theorem original_copy_firsts_and_election {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (Cdrop : ℕ) (f₀ : «D».Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ Src) (g : ContMDiffRiemannianMetric 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ Src (TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : Site → Set M) (cut η : Site → M → ℝ)
    (w : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (floor lo hi δ : ℝ)
    (sites : InstalledRewrittenSites (I:=𝓘(ℝ,EuclideanSpace ℝ (Fin n))) pos «D».name (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) w ρ sf θ sw K O cut η floor)
    (tubes : NestedBankTubes (intrinsicBankLoss (I:=𝓘(ℝ,EuclideanSpace ℝ (Fin n))) pos (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)))
      (fun _ => univ) θ sw)
    (hθ : ∀ a, ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1)
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (cand : NativeFourierCandidate «D» Cdrop f₀ t b g ρ sf θ sw cut η lo hi C code z choices)
    (copies : ClosedCopyPrograms «D».name K cut η)
    {P : ℝ → Prop} (elect : ∀ upper > (0:ℝ), ∃ ε ∈ Ioo 0 upper, P ε) :
    let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let base (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z choices «D».name ρ θ raw i x
    ∀ upper > (0:ℝ), ∃ ε ∈ Ioo 0 upper, P ε ∧
      WholePaymentFirsts «D» z choices raw sf cut η C code (originalPaidCopyWeight K copies) ε
        (solvedScalarFamily (nativeMeasuring «D») η base ε) := by
  intro raw base upper hup
  obtain ⟨a,ha,pay⟩ := fixed_elected_payment_firsts «D» z choices Cdrop f₀ hf t b g ρ sf θ sw
    K O cut η w floor lo hi δ sites tubes hθ code C cand
  obtain ⟨ε,hε,stage⟩ := elect (min upper a) (lt_min hup ha)
  exact ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,stage,
    pay ε ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩ (originalPaidCopyWeight K copies)⟩

#print axioms original_copy_firsts_and_election
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
