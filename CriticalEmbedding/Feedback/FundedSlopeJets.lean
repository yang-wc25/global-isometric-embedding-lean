import CriticalEmbedding.Feedback.FundedSlopeWindow
import CriticalEmbedding.Feedback.FundedInverseFailure

noncomputable section
namespace CriticalEmbedding.Endpoint

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
  Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.TerminalMetricBudget.InstalledPacket CriticalEmbedding.Phase1
  Correction.Phase1 Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
open Installation.DonorGramJets (nativeScale)
open Installation.NativeTangentialLeakageJets
open CriticalEmbedding.Reference CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n q : ℕ} {M idx S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Remove the slope normalization on the old chart without narrowing
its domain. The full jet price is the posted price times the actual slope. -/
theorem funded_old_second_form_budget {V : Set X} {J : ℕ} {f : X → Y} {μ C : ℝ}
    (op : IsOpen V) (hp : 0 < μ)
    (row : Installation.TerminalSampledShape.NativeFundedFullNormalRoomJet J V μ f C) :
    JetBudget J nativeScale V V (nativeSecondFormArray f) (μ * C) := by
  unfold Installation.TerminalSampledShape.NativeFundedFullNormalRoomJet at row
  have paid := JetBudget.const_smul op (Subset.refl V) μ row
  have undo : μ • (fun y ↦ μ⁻¹ • nativeSecondFormArray f y) = nativeSecondFormArray f := by
    funext y
    rw [Pi.smul_apply,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  rw [undo,abs_of_pos hp] at paid
  exact paid

/-- Consume the simultaneous power bound recorded by the selected installation. -/
theorem funded_old_second_form_sqrt {I : Type*} [Fintype I] {P : I → ℝ}
    {V : Set X} {J : ℕ} {f : X → Y} {μ : ℝ}
    (op : IsOpen V) (hp : 0 < μ) (one : 1 ≤ J)
    (cheap : μ * (1 + ∑ i, |P i|)^(J+1) < 1) (l : I)
    (row : Installation.TerminalSampledShape.NativeFundedFullNormalRoomJet J V μ f (P l)) :
    JetBudget J nativeScale V V (nativeSecondFormArray f) (Real.sqrt μ) :=
  JetBudget.le (funded_old_second_form_budget op hp row)
    (funded_room_sqrt_price hp one cheap l)

/-- Constant rescaling of the norm of an iterated derivative does not
require smoothness. The Fréchet derivative uses the field convention. -/
private theorem funded_rescale_iterated_norm {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (c : ℝ) (f : X → V) (x : X) (d : ℕ) :
    ‖iteratedFDeriv ℝ d (c • f) x‖ = |c| * ‖iteratedFDeriv ℝ d f x‖ := by
  induction d generalizing V with
  | zero =>
    rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  | succ d ih =>
    rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,fderiv_const_smul_field]
    apply ih

/-- The full Hessian of the actual increment has the posted high price
times the same slope. This includes derivative orders zero and one. -/
theorem funded_change_hessian_price {μ b C : ℝ} (hp : 0 < μ) {d : ℕ} {z : X} {f : X → Y}
    (row : b^(d-1) * ‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • f)) z‖ ≤ C) :
    b^(d-1) * ‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian f) z‖ ≤ μ * C := by
  have undo : ShapeResponse.rawHessian f = μ • ShapeResponse.rawHessian (μ⁻¹ • f) := by
    change fderiv ℝ (fderiv ℝ f) = μ • fderiv ℝ (fderiv ℝ (μ⁻¹ • f))
    rw [fderiv_const_smul_field,fderiv_const_smul_field,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  rw [undo,funded_rescale_iterated_norm,abs_of_pos hp,mul_left_comm]
  exact mul_le_mul_of_nonneg_left row hp.le

#print axioms funded_old_second_form_budget
#print axioms funded_old_second_form_sqrt
#print axioms funded_change_hessian_price

/-- Keep both the normalized and original prices at the same reached
state, in the original rooms. Pick the block and derivative order before
calling the slope window when both costs are to be small. -/
theorem FundedNormalInverseRows.at_reached_priced_sites
    {ag : BufferedScalarAtlas idx n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {F : M → Y} {s : {v : ℝ // 0 < v}} {μ guard rowBound : ℝ}
    {J : ℕ} {high : ℕ → ℕ → ℝ} {rooms : Finset M} {chart : ↥rooms → idx}
    {fullPrice : ↥rooms → ℝ}
    (funded : FundedNormalInverseRows ag j q F s μ guard rowBound J high rooms chart fullPrice)
    (blocks : PhysicalTransferBlocks ag) (g : Reference.Draft.Metric n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {κ : Type*} [DecidableEq κ] :
    ∃ part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M), (∀ x : M, ∑ l, part l x = 1) ∧
      (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
      ∀ (c : idx → X) (r NOrd : ℕ) (l : ↥rooms),
        let i := chart l
        let ep := ag.nativeCharts c s i
        let f₀ := nativeReferenceMap ag c s F i
        ∃ (old : NormalMeanChart S q F ep ((s:ℝ)*μ))
          (ef : X → CriticalEmbedding.E q →L[ℝ] Y)
          (gainF : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q),
          old.support = ep '' tsupport (part l) ∧ old.stress = j ∧
          old.frame = (fun z ↦ (ef z).comp (gainF z)) ∧
          old.row = physicalMaterialShapeRow j μ f₀ ef gainF ∧
          Installation.TerminalSampledShape.NativeFundedFullNormalRoomJet J old.domain μ f₀ (fullPrice l) ∧
          JetBudget J nativeScale old.domain old.domain (nativeSecondFormArray f₀) (μ * fullPrice l) ∧
          ∀ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (p : PhysicalIterationState (n:=n) (M:=M)),
            p.amplitude ≤ finiteExitCap ag blocks budget guard hg r → ‖p.low ag c s‖ ≤ guard →
            ∀ (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ),
            let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ r sampling p windows
            let fbar := nativeReferenceMap ag c s site.reference i
            let moved := carrierTransportedFrame f₀ fbar ef
            ∃ upd : NormalMeanChart S q site.reference ep ((s:ℝ)*μ),
              upd.domain = old.domain ∧ upd.support = old.support ∧ upd.metric = old.metric ∧
              upd.stress = old.stress ∧ upd.frame = (fun z ↦ (moved z).comp (gainF z)) ∧
              upd.row = physicalMaterialShapeRow j μ fbar moved gainF ∧
              upd.support ⊆ site.obs i ∧
              FundedShapeLow upd.domain (site.obs i) μ f₀ fbar ∧
              (∀ x ∈ upd.domain, ∀ d ≤ NOrd,
                (p.width*p.amplitude^(blocks.block r).ε)^(d-1) *
                  ‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (fbar-f₀))) x‖ ≤
                    high (blocks.block r).grade NOrd) ∧
              (∀ x ∈ upd.domain, ∀ d ≤ NOrd,
                (p.width*p.amplitude^(blocks.block r).ε)^(d-1) *
                  ‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (fbar-f₀)) x‖ ≤
                    μ * high (blocks.block r).grade NOrd) ∧
              ∀ x ∈ upd.domain, ‖upd.row x‖ ≤ rowBound ∧
                ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (upd.row x)‖ ≤ rowBound ∧ ‖upd.frame x‖ ≤ 1 ∧
                ‖fderiv ℝ (fun y ↦ metricKernelProjection
                  (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (upd.row y)) x‖ ≤ rowBound ∧
                ∀ h v, v ∈ (upd.row x).ker → ‖fderiv ℝ upd.row x h v‖ ≤ rowBound * ‖h‖ * ‖v‖ := by
  obtain ⟨part,total,inside,updates⟩ := funded
  refine ⟨part,total,inside,?_⟩
  intro c r NOrd l i ep f₀
  obtain ⟨old,ef,gainF,support,stress,frame,row,normal,move⟩ :=
    updates (blocks.block r).grade NOrd c l
  refine ⟨old,ef,gainF,support,stress,frame,row,normal,
    funded_old_second_form_budget old.openDomain hμ normal,?_⟩
  intro hs budget p entry low sampling windows site
  let b := p.width*p.amplitude^(blocks.block r).ε
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg r p.positive
    (entry.trans (finiteExitCap_le_uniform ag blocks budget guard hg r)) p.width_pos p.width_le_one
  let σ := (s:ℝ)*μ
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have placement : site.reference = physicalSourceComparison ag s (blocks.block r) g F μ p :=
    (physicalMixedSite_sourceComparison ag windows.geometry c s hs (blocks.block r) g F smooth μ hμ hμ₁
      r sampling.β sampling.beta_pos.le sampling.fine_width p windows.phase windows.wavelength).1
  rw [placement]
  obtain ⟨upd,domain,supp,metric,st,fr,rr,seen,shapeLow,highPrices,prices⟩ :=
    move p low b width.1 width.2.1 width.2.2 demand
  exact ⟨upd,domain,supp,metric,st,fr,rr,seen,shapeLow,highPrices,
    fun x hx d hd ↦ funded_change_hessian_price hμ (highPrices x hx d hd),prices⟩

#print axioms FundedNormalInverseRows.at_reached_priced_sites

end CriticalEmbedding.Endpoint
end
