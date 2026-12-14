import CriticalEmbedding.Feedback.BandAssembly
import CriticalEmbedding.Feedback.ClockVisits

/-! A primary can be replaced by its measured Hermite visits while its
normal summands and wavelength table stay fixed. The estimate acts on
the tensor, before the stress projection and before normalization. -/

noncomputable section
open Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096


open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers
variable {count stage : ℕ}

private local instance finiteChartMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

def takeSamples (P : PhysicalBand n M) (W : QuarticWeight n M)
    (slot : Fin P.count → Fin W.count)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (slot i))) :
    GlobalSamplingPrimary (Fin P.count) n M :=
  ⟨fun i => W.realField (slot i),fun i => W.imagField (slot i),
    fun i => W.realSmooth _,smooth⟩

def measured (P : PhysicalBand n M) (W : QuarticWeight n M)
    (slot : Fin P.count → Fin W.count)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (slot i)))
    (mass : Fin P.count → ℝ) : PhysicalBand n M :=
  { P with primary := (P.takeSamples W slot smooth).reweight mass }

theorem measured_tensor (P : PhysicalBand n M) (W : QuarticWeight n M)
    (slot : Fin P.count → Fin W.count)
    (smooth : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (slot i)))
    (mass : Fin P.count → ℝ) (nn : ∀ i, 0 ≤ mass i)
    (e : OpenPartialHomeomorph M X) (z : X) :
    chartTensorField e (P.measured W slot smooth mass).gramSection.val z =
      ∑ i, mass i • bandGram W (slot i) e z := by
  let Q := P.measured W slot smooth mass
  let A := P.takeSamples W slot smooth
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  change quarticPacketComponent e u w Q.gramSection.val z = _
  rw [read_gram]
  simp only [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun T : ChartForm X => T u w) (A.chartMean_reweight mass nn e i z)

private theorem sum_weighted_diff {E₀ : Type} [AddCommGroup E₀] [Module ℝ E₀]
    {k : ℕ} (mass : Fin k → ℝ) (f g : Fin k → E₀) :
    (∑ i, mass i • (f i - g i)) = (∑ i, mass i • f i) - ∑ i, mass i • g i := by
  simp only [smul_sub,Finset.sum_sub_distrib]

theorem measured_difference (P : PhysicalBand n M) (site : Site) (T : Tensor)
    (W U : QuarticWeight n M) (j : Fin P.count → Fin W.count) (l : Fin P.count → Fin U.count)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (j i)))
    (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField (l i)))
    (mass : Fin P.count → ℝ) (nn : ∀ i, 0 ≤ mass i)
    (e : OpenPartialHomeomorph M X) :
    let A := P.measured W j sw mass
    let R := P.measured U l su mass
    chartTensorField e (R.defect site T).val =
      chartTensorField e (A.defect site T).val -
        fun x => ∑ i, mass i • (bandGram U (l i) e x - bandGram W (j i) e x) := by
  intro A R
  funext x
  change chartTensorField e (T.val - R.gramSection.val - (P.normalSection site).val) x =
    chartTensorField e (T.val - A.gramSection.val - (P.normalSection site).val) x -
      (∑ i, mass i • (bandGram U (l i) e x - bandGram W (j i) e x))
  have expand : (∑ i, mass i • (bandGram U (l i) e x - bandGram W (j i) e x)) =
      (∑ i, mass i • bandGram U (l i) e x) - ∑ i, mass i • bandGram W (j i) e x := by
    exact sum_weighted_diff mass (fun i => bandGram U (l i) e x) (fun i => bandGram W (j i) e x)
  rw [expand]
  simp only [chartTensorField_sub,Pi.sub_apply]
  rw [show chartTensorField e R.gramSection.val x = _ from P.measured_tensor U l su mass nn e x,
    show chartTensorField e A.gramSection.val x = _ from P.measured_tensor W j sw mass nn e x]
  abel

#print axioms measured_tensor
#print axioms measured_difference

/-- If a measured old diagonal on the same labels pays its one-step
comparison, all later visits fit by additionally charging the two
mixed terms and their square. Each observer may use its own phase. -/
theorem revisited_defect (par : PhysicalFeedbackParameters n stage)
    (smallAngle : par.η < blockExponent stage/400000) (J : ℕ)
    {P B : ℝ} (cp : 0 < P) (bn : 0 ≤ B) (d : Pos) (A : PhysicalBand n M)
    (site : Site) (T : Tensor)
    (W U : QuarticWeight n M) (j : Fin A.count → Fin W.count) (l : Fin A.count → Fin U.count)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (j i)))
    (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField (l i)))
    (mass : Fin A.count → ℝ) (nn : ∀ i, 0 ≤ mass i)
    (C : ℝ) :
    let h := site.amplitude
    let gain := h^(3*blockExponent stage/8192)
    let before := A.measured W j sw mass
    let after := A.measured U l su mass
    Priced site (before.defect site T) J d (C * gain) →
    (∀ a : idx, let e := site.chart a
      ∃ (early : WeightCarrierTable W) (late : WeightCarrierTable U)
        (O K : Fin A.count → Set X),
      (∀ i, IsOpen (O i)) ∧ (∀ i, IsClosed (K i)) ∧ (∀ i, K i ⊆ O i) ∧
      (∀ i, O i ⊆ e.target) ∧
      (∀ i, ∀ x ∈ e.target, x ∉ K i → bandGram U (l i) e x = bandGram W (j i) e x) ∧
      (∀ x, (∑ i : Fin A.count with x ∈ K i, |mass i|) ≤ B*h^(-(n:ℝ)*par.β)) ∧
      (∀ i, ∀ x ∈ K i, registeredPackSize (bandVelocity W (j i) e x) ≤ P*h^(-par.η)) ∧
      (∀ i, ∀ x ∈ K i, registeredPackSize
        (bandVelocity U (l i) e x - bandVelocity W (j i) e x) ≤ P*h^(blockExponent stage/1024)) ∧
      (∀ i, RegisteredClockJet (8*(J+1)) d (O i)
        (fun x => fullIntegerVelocityOperators early e x (some (j i))) (P*h^(-par.η))) ∧
      ∀ i, RegisteredClockJet (8*(J+1)) d (O i)
        (fun x => fullIntegerVelocityOperators late e x (some (l i))) (P*h^(-par.η))) →
    Priced site (after.defect site T) J d
      ((C + B*(visitGramPrice J P*(32^(8*(J+1)))^J))*gain) := by
  intro h gain before after initial visits a
  let e := site.chart a
  obtain ⟨early,late,O,K,op,closed,inside,guard,off,count,first,again,base,last⟩ := visits a
  have paid := paid_gram_revisits par smallAngle J cp bn site.positive site.small
    d e early late j l mass O K op closed inside guard off count first again base last
  have sub : site.obs a ⊆ e.target :=
    fun _ hx => nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hx
  let shift := fun x => ∑ i, mass i • (bandGram U (l i) e x - bandGram W (j i) e x)
  have jet : ForcingJet J d e.target (site.obs a) shift
      (B*(visitGramPrice J P*(32^(8*(J+1)))^J)*gain) :=
    ⟨paid.smooth,paid.budget.1,paid.budget.2.1,
      fun k hk x hx => paid.budget.2.2 k hk x (sub hx)⟩
  unfold after
  rw [measured_difference A site T W U j l sw su mass nn (site.chart a),add_mul]
  exact ForcingJet.sub e.open_target sub (initial a) jet

#print axioms revisited_defect

end PhysicalBand
end CriticalEmbedding.Feedback
