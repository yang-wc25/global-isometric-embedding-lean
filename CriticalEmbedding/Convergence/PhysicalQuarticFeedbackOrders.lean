import CriticalEmbedding.Convergence.PhysicalSourceRowGeometry
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import CriticalEmbedding.Convergence.PhysicalQuarticWeights

/-!
# Derivative orders for all three successive mixed weights

A word returned at velocity order g consumes a source at order g+1+L,
where L is the number of additional returns. The next quartic forcing
contains the actual velocities just constructed. Thus the three mixed
weights cannot all be constructed at the final output order.

For final velocity order m+2, their base orders are m+2(L+1), m+(L+1),
and m. The largest source order is m+5+3L. This order, the reference map
order one higher, and the reference Hessian order two higher are selected
before the initial amplitude and the installation. Lowering the eventual
output order leaves the chosen fields and their prices unchanged.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

/-- Indices zero, one and two denote the actual mixed weights two, three
and four. The last weight fixes the requested output base order. -/
def quarticFeedbackBase (m L : ℕ) (i : Fin 3) : ℕ := m+(2-i.val)*(L+1)

def quarticFeedbackSourceOrder (m L : ℕ) (i : Fin 3) : ℕ :=
  quarticFeedbackBase m L i+3+L

/-- Common highest source order, before any of the three mixed solves. -/
def quarticFeedbackOrder (m L : ℕ) : ℕ := m+5+3*L

theorem quarticFeedbackBase_values (m L : ℕ) :
    quarticFeedbackBase m L 0 = m+2*(L+1) ∧
    quarticFeedbackBase m L 1 = m+(L+1) ∧ quarticFeedbackBase m L 2 = m := by
  simp [quarticFeedbackBase]

theorem quarticFeedbackSourceOrder_values (m L : ℕ) :
    quarticFeedbackSourceOrder m L 0 = m+5+3*L ∧
    quarticFeedbackSourceOrder m L 1 = m+4+2*L ∧
    quarticFeedbackSourceOrder m L 2 = m+3+L := by
  simp only [quarticFeedbackSourceOrder,quarticFeedbackBase]
  norm_num <;> omega

theorem quarticFeedbackBase_ge (m L : ℕ) (i : Fin 3) : m ≤ quarticFeedbackBase m L i :=
  Nat.le_add_right m _

theorem quarticFeedbackSourceOrder_le (m L : ℕ) (i : Fin 3) :
    quarticFeedbackSourceOrder m L i ≤ quarticFeedbackOrder m L := by
  fin_cases i <;> simp [quarticFeedbackSourceOrder,quarticFeedbackBase,quarticFeedbackOrder] <;> omega

/-- The immediately preceding mixed weight supplies exactly the velocity
order read by the next source. This is a derivative price, not just an
assertion that the field is smooth. -/
theorem quarticFeedback_successive_orders (m L : ℕ) (i : Fin 2) :
    quarticFeedbackBase m L i.castSucc+2 = quarticFeedbackSourceOrder m L i.succ := by
  fin_cases i <;> simp [quarticFeedbackSourceOrder,quarticFeedbackBase] <;> omega

theorem quarticFeedback_earlier_order (m L : ℕ) (i k : Fin 3) (before : i < k) :
    quarticFeedbackSourceOrder m L k ≤ quarticFeedbackBase m L i+2 := by
  rcases i with ⟨i,hi⟩
  rcases k with ⟨k,hk⟩
  change i < k at before
  have cases' : (i=0 ∧ k=1) ∨ (i=0 ∧ k=2) ∨ (i=1 ∧ k=2) := by omega
  rcases cases' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [quarticFeedbackSourceOrder,quarticFeedbackBase] <;> omega

/-- Every pass of every mixed weight uses no more than the common source
order. Its last pass is at that weight's selected output grade. -/
theorem quarticFeedback_pass_orders (m L : ℕ) (i : Fin 3) (a : Fin (L+1)) :
    integerReturnGrade (quarticFeedbackBase m L i) L a+1 ≤ quarticFeedbackOrder m L ∧
    integerReturnGrade (quarticFeedbackBase m L i) L (Fin.last L) = quarticFeedbackBase m L i+2 := by
  constructor
  · have paid := quarticFeedbackSourceOrder_le m L i
    unfold integerReturnGrade quarticFeedbackSourceOrder at *
    omega
  · simp [integerReturnGrade]

/-- A single-word order is strictly smaller than the common first source
order, even when no extra return is made. The two intervening quadratic
sources consume two further derivative rows. -/
theorem singleWord_order_lt_quartic (m L : ℕ) : m+3+L < quarticFeedbackOrder m L := by
  unfold quarticFeedbackOrder
  omega

theorem quarticFeedback_reference_orders (m L : ℕ) :
    quarticFeedbackOrder m L+1 = m+6+3*L ∧
    quarticFeedbackOrder m L+2 = m+7+3*L := by
  unfold quarticFeedbackOrder
  omega

/-- Choose the return depth first. Every coefficient depending on any of
the three source orders may then be entered into the common finite loss
table before the sampling exponents are chosen. -/
theorem exists_quarticFeedback_parameters (n r m : ℕ) :
    ∃ L : ℕ, 4 < ((L+1 : ℕ) : ℝ)*physicalFeedbackMargin r ∧
      3 ≤ physicalFeedbackGain r*((L+1 : ℕ) : ℝ) ∧
      ∀ {«D» : Type*} (I : Finset «D») (loss : Fin 3 → ℕ → «D» → ℝ),
        ∃ P : PhysicalFeedbackParameters n r, ∀ i d, d ∈ I →
          loss i (quarticFeedbackSourceOrder m L i) d*(P.β+P.η) ≤ 1/160 := by
  classical
  obtain ⟨L,depth,gain,buy⟩ := exists_physicalFeedback_parameters n r
  refine ⟨L,depth,gain,?_⟩
  intro «D» I loss
  obtain ⟨P,paid⟩ := buy (Finset.univ ×ˢ I)
    (fun id : Fin 3 × «D» ↦ loss id.1 (quarticFeedbackSourceOrder m L id.1) id.2)
  exact ⟨P,fun i d hd ↦ paid (i,d) (Finset.mem_product.mpr ⟨Finset.mem_univ _,hd⟩)⟩

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev quarticOrderDualSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ)

attribute [local instance 2300] quarticOrderDualSeminorm

private abbrev quarticOrderFormSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ)

attribute [local instance 2300] quarticOrderFormSeminorm


/-- The common order is expressed using the next block's output grade.
The kernel moment order remains the present block's original grade. -/
def physicalQuarticFeedbackOrder (r L : ℕ) : ℕ :=
  quarticFeedbackOrder (Checks.outputGrade (blockExponent (r+1))) L

theorem exists_quarticFeedback_first_block (A : BufferedScalarAtlas «ι» n M) (L : ℕ)
    (comparison velocity : ℝ≥0) :
    ∃ first : TransferBlock, first.grade = Checks.outputGrade (blockExponent 0) ∧
      first.ε = blockExponent 0/2048 ∧ first.comparisonPrice = comparison ∧
      first.velocityPrice = velocity ∧
      CorrectionSourceObservation A first (physicalQuarticFeedbackOrder 0 L) :=
  exists_correctionOrder_block A 0 (physicalQuarticFeedbackOrder 0 L) comparison velocity

/-- Keep the first paid block while constructing all later chart prices.
The prices at the largest order pay every stage with the same charts. -/
theorem exists_quarticFeedback_blockFamily_with_first (A : BufferedScalarAtlas «ι» n M)
    (returns : ℕ → ℕ) (first : TransferBlock) (comparison velocity : ℕ → ℝ≥0)
    (firstGrade : first.grade = Checks.outputGrade (blockExponent 0))
    (firstExp : first.ε = blockExponent 0/2048)
    (firstComp : first.comparisonPrice = comparison 0) (firstVel : first.velocityPrice = velocity 0)
    (firstObs : CorrectionSourceObservation A first (physicalQuarticFeedbackOrder 0 (returns 0))) :
    ∃ B : ℕ → TransferBlock, B 0 = first ∧
      (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
        (B r).comparisonPrice = comparison r ∧ (B r).velocityPrice = velocity r) ∧
      (∀ r, CorrectionSourceObservation A (B r) (quarticFeedbackOrder (B (r+1)).grade (returns r))) ∧
      ∀ r i, CorrectionSourceObservation A (B r)
        (quarticFeedbackSourceOrder (B (r+1)).grade (returns r) i) := by
  obtain ⟨B,same,shape,paid⟩ := exists_correctionOrder_blockFamily_with_first A
    (fun r ↦ physicalQuarticFeedbackOrder r (returns r)) first comparison velocity
    firstGrade firstExp firstComp firstVel firstObs
  have all (r : ℕ) : CorrectionSourceObservation A (B r)
      (quarticFeedbackOrder (B (r+1)).grade (returns r)) := by
    rw [(shape (r+1)).1]
    exact paid r
  refine ⟨B,same,shape,all,?_⟩
  intro r i c s hs a z hz
  exact (all r c s hs a z hz).lower_grade (quarticFeedbackSourceOrder_le _ _ i)

/-- The larger source table restricts to every pass of every successive
weight. Its demand fee stays the one actually prepaid at the common N. -/
theorem PhysicalCorrectionOrderAt.quartic_feedback_rows
    {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : {r : ℝ // 0 < r}}
    (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → Y} {μ R α ρ : ℝ} {r m L : ℕ} {p : State}
    (source : PhysicalCorrectionOrderAt A c s B g F μ R α ρ r (quarticFeedbackOrder m L) p) :
    let b := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade b G.part G.chart G.cutoff p.position «D»
    let Fbar := installedPosition F Q.1 σ
    ∀ i : Fin 3, ∀ a z, z ∈ A.observationSet c s a → ∀ q : Fin (L+1),
      let grade := integerReturnGrade (quarticFeedbackBase m L i) L q
      let f := nativePosition (Fbar ∘ ((A.chart a).symm : X → M)) (c a) s
      (∀ k : ℕ, 2 ≤ k → k ≤ grade+1 → b^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖ ≤ 1) ∧
      (∀ k : ℕ, 3 ≤ k → k ≤ grade+2 → b^(k-2)*‖iteratedFDeriv ℝ k f z‖ ≤ 1) ∧
      ∀ k ≤ grade+1, b^k*‖iteratedFDeriv ℝ k
        (fun y ↦ chartComparisonDemand p.amplitude (G.chart a) Q.2 y) z‖ ≤
        p.amplitude*exitGainPrice (n := n) (B r) (quarticFeedbackOrder m L) ρ := by
  intro b σ «D» G Q Fbar i a z hz q
  exact source.feedback_source_rows hs (quarticFeedbackBase m L i) L
    (quarticFeedbackSourceOrder_le m L i) a z hz q

/-- Reference and normal geometry are the same objects at each lower
stage order. No further rescaling or new model comparison is used. -/
theorem PhysicalSourceRowGeometry.quartic_feedback {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {q : ℕ}
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y}
    {frame : X → E q →L[ℝ] Y} {strength : X → E q →L[ℝ] E q} {Ω Z : Set X}
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {m L : ℕ}
    (geometry : PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ
      (quarticFeedbackOrder m L) cG G₀ R₀ R_B F₀ E₀) (i : Fin 3) :
    PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ
      (quarticFeedbackSourceOrder m L i) cG G₀ R₀ R_B F₀ E₀ :=
  geometry.lower (quarticFeedbackSourceOrder_le m L i)

/-- Discarding derivative rows preserves the exact field, width and fee. -/
theorem NativePacketBound.lower_order {e : OpenPartialHomeomorph M X} {z : X} {d N : ℕ}
    {δ price : ℝ} {F : M → Y} (bound : NativePacketBound e z N δ F price) (hd : d ≤ N) :
    NativePacketBound e z d δ F price := ⟨bound.1,fun k hk ↦ bound.2 k (hk.trans hd)⟩

/-- Only the inspected order changes. The principal, forcing, chosen
weight and all component prices are kept literally fixed. -/
def QuarticWeightPrices.lower_order {i : Fin 4} {H : TensorSection (I := IM) (M := M)}
    {W : QuarticWeight n M} {F : M → Y} {e : OpenPartialHomeomorph M X} {z : X}
    {m N : ℕ} {t σ h v K L : ℝ} (q : QuarticWeightPrices i H W F e z N t σ h v K L) (hm : m ≤ N) :
    QuarticWeightPrices i H W F e z m t σ h v K L where
  meanPrice := q.meanPrice
  packetPrice := q.packetPrice
  errorPrice := q.errorPrice
  mean := q.mean.lower_order (by omega)
  packet := fun a ↦ (q.packet a).lower_order (by omega)
  degree := q.degree
  error := fun k hk ↦ q.error k (hk.trans hm)
  slot := fun k hk ↦ q.slot k (hk.trans hm)

/-- The actual previous weight supplies the full next source order,
with its existing mean and nonzero-mode fees. Imaginary fields are read
separately from their actual placed packets by the source producer. -/
theorem QuarticWeightPrices.next_source_rows {H : TensorSection (I := IM) (M := M)}
    {W : QuarticWeight n M} {F : M → Y} {e : OpenPartialHomeomorph M X} {z : X}
    {m depth : ℕ} {t σ h v K L : ℝ} (i : Fin 2)
    (q : QuarticWeightPrices i.castSucc.succ H W F e z
      (quarticFeedbackBase m depth i.castSucc) t σ h v K L) :
    NativePacketBound e z (quarticFeedbackSourceOrder m depth i.succ) v W.mean q.meanPrice ∧
      ∀ a, NativePacketBound e z (quarticFeedbackSourceOrder m depth i.succ) v (W.realField a) (q.packetPrice a) := by
  rw [← quarticFeedback_successive_orders m depth i]
  exact ⟨q.mean,q.packet⟩

/-- The first scalar and tensor purchase is performed at the common
quartic source order. The already chosen installation pays its extra
Hessian row through the original stage quarter table, and h₀ is retained
when the later block caps are chosen. -/
theorem exists_prepaid_quarticCorrectionOrderClass (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (g : Reference.Draft.Metric n M) :
    ∃ R α lowCap : ℝ, 0 < R ∧ 0 < α ∧ 0 < lowCap ∧ lowCap ≤ 1 ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ lowCap →
      ∀ (first : TransferBlock) (nextGrade : ℕ) (returns : ℕ → ℕ),
        let N₀ := quarticFeedbackOrder nextGrade (returns 0)
        ∃ firstCap : ℝ, 0 < firstCap ∧
          ∀ (initial : ℕ → ℝ) (hi : ∀ r, 0 < initial r), initial 0 ≤ firstCap →
          ∀ (B : ℕ → TransferBlock), B 0 = first → (B 1).grade = nextGrade →
          (∀ r, (B r).grade ≤ (B (r+1)).grade) →
          (∀ r, CorrectionSourceObservation A (B r) (quarticFeedbackOrder (B (r+1)).grade (returns r))) →
          ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
            (F V : ℕ → M → Y) (slope : ℕ → ℝ) (t : ℕ),
          (∀ i < t, F (i+1) = F i + ((s : ℝ)*slope i) • V i) →
          ContMDiff IM IY ∞ (F 0) → (∀ i < t, ContMDiff IM IY ∞ (V i)) →
          NativeReferenceSecondThird A c s (1/2) (F t) → ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
          let h₀ := physicalInitialAmplitude A B initial ρ hρ
          let hp := (physicalInitialAmplitude_spec A B initial ρ hρ hi).1
          let hsmall : h₀ < 1 := (physicalInitialAmplitude_spec A B initial ρ hρ hi).2.1.trans_lt (by norm_num)
          let start := PhysicalIterationState.first (n := n) (M := M) h₀ hp hsmall
          NativeSourcePositiveJets A (F 0) μ h₀ (N₀+2) s →
          FeedbackStageJetQuarters A c s V slope t N₀ (h₀^(B 0).ε) →
          BlockEntrance (PhysicalIterationStandard A c s hs B g (F t) ((s : ℝ)*μ))
            PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
            (physicalUniformThreshold A B initial ρ hρ) ρ 0 start →
          ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
            analytic 0 = h₀ ∧ physicalUniformThreshold A B analytic ρ hρ 0 = h₀ ∧
            physicalInitialAmplitude A B analytic ρ hρ = h₀ ∧
            BlockEntrance (PhysicalIterationStandard A c s hs B g (F t) ((s : ℝ)*μ))
              PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
              (physicalUniformThreshold A B analytic ρ hρ) ρ 0 start ∧
            PhysicalCorrectionOrderClass A c s hs B
              (fun r ↦ quarticFeedbackOrder (B (r+1)).grade (returns r)) g (F t) μ R α analytic ρ hρ ∧
            FeedbackReferenceTables A c s (F t) h₀ (B 0).ε N₀ := by
  obtain ⟨R,α,lowCap,hR,hα,hLow,hLow1,book⟩ := exists_prepaid_physicalCorrectionOrderClass A hA g (1/2)
  refine ⟨R,α,lowCap,hR,hα,hLow,hLow1,?_⟩
  intro ρ hρ paid first nextGrade returns N₀
  obtain ⟨firstCap,hCap,buy⟩ := book ρ hρ paid first nextGrade N₀
  refine ⟨firstCap,hCap,?_⟩
  intro initial hi entry B same next monotone observations c s hs F V slope t step raw smooth low μ hμ hμ1
    h₀ hp hsmall start graph quarters entrance
  let orders := fun r ↦ quarticFeedbackOrder (B (r+1)).grade (returns r)
  have firstOrder : orders 0 = N₀ := by dsimp only [orders,N₀]; rw [next]
  have enough (r : ℕ) : (B (r+1)).grade ≤ orders r := by dsimp [orders,quarticFeedbackOrder]; omega
  have width : 0 ≤ h₀^(B 0).ε := Real.rpow_nonneg hp.le _
  have unit : h₀^(B 0).ε ≤ 1 := Real.rpow_le_one hp.le hsmall.le (B 0).ε_pos.le
  have graphFirst : NativeSourcePositiveJets A (F 0) μ h₀ (N₀+1) s :=
    fun a d r hr z hz k hk hN ↦ graph a d r hr z hz k hk (by omega)
  obtain ⟨analytic,fees,zero,threshold,amplitude,entered,source⟩ :=
    buy initial hi entry B orders same next firstOrder monotone enough observations c s hs
      F V slope t step raw smooth low μ hμ hμ1 graphFirst (quarters.firstArray width unit) entrance
  refine ⟨analytic,fees,zero,threshold,amplitude,entered,source,?_⟩
  exact FeedbackStageJetQuarters.installed_tables A c s B initial hi ρ hρ F V slope t N₀
    step raw smooth μ hμ hμ1 graph low quarters

#print axioms exists_quarticFeedback_parameters
#print axioms exists_quarticFeedback_blockFamily_with_first
#print axioms PhysicalCorrectionOrderAt.quartic_feedback_rows
#print axioms QuarticWeightPrices.next_source_rows
#print axioms exists_prepaid_quarticCorrectionOrderClass

end CriticalEmbedding.Convergence
end
