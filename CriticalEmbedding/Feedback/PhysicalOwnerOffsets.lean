import CriticalEmbedding.Feedback.PhysicalOwnerSource

/-! Read all owner offsets paid by the installed Hermite schedule.
Keep the original active ball and the normalized position, with the
same high-order source as the first history. Each layer reads its
own rectangle and the extra derivative of the receiving section. -/

noncomputable section
open Set Function Metric IsManifold Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths Correction.IntegerCarriers

variable {n stage levels : ℕ} {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

theorem physical_owner_offsets
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (request : ℕ → Finset (ℕ × ℕ)) (par : PhysicalFeedbackParameters n stage)
    (N grid budget : ℕ)
    (paid : selectedMaterialGrade request par N grid (fun _ : Fin levels => grid) 0+1 ≤ budget)
    (blocks aux : ℕ → TransferBlock)
    (centers : idx → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (F : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (μ L α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
    (p : PhysicalIterationState (n:=n) (M:=M))
    (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ) :
    let charges := fun k => { (blocks k) with
      overlap := (aux k).overlap, partitionPrice := (aux k).partitionPrice,
      transitionPrice := (aux k).transitionPrice }
    let Q := max (blocks (stage+1)).grade (max 1 budget+514)
    let grade := selectedMaterialGrade request par N grid (fun _ : Fin levels => grid)
    let ℓ := 2*nativeGridFeedbackDepth n stage+1
    let need := fun t : Fin levels => historyProfileOrder request (historyProfileMoments par)
      (8*(grade t.succ+1)+1) (ℓ+1+1)
    PhysicalCorrectionOrderAt atlas centers scale charges g F μ L α ρ stage Q p →
    PhysicalIterationStandard atlas centers scale hs charges g F ((scale:ℝ)*μ) stage p →
    (charges stage).ε = blockExponent stage/2048 →
    let site := physicalMixedSite atlas win centers scale hs (charges stage) g F sm μ mp unit stage
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let τ := 33*h^(blockExponent stage/2-blockExponent stage/640)
    ∀ u : Pos, (u:ℝ) = τ/128 →
    ∀ t : Fin levels, ∀ (i : idx) (y : X) (radius : ℝ), radius = τ/4 →
      ball y radius ⊆ site.obs i →
      let G := site.G ∘ ((site.chart i).symm : X → M)
      let O := ball y radius
      ContDiffOn ℝ ∞ G O ∧ (∀ z ∈ O, Injective (fderiv ℝ G z)) ∧
      (∀ z ∈ O, ∀ v : X, α^2*‖v‖^2 ≤ ‖fderiv ℝ G z v‖^2) ∧
      ∀ j ≤ need t+1, ∀ z ∈ O, (u:ℝ)^j*‖iteratedFDeriv ℝ (j+1) G z‖ ≤ max L 1 := by
  intro charges Q grade ℓ need source std eps site h τ u width t i y radius size seen G O
  have actual : PhysicalIterationStandard atlas centers scale hs blocks g F ((scale:ℝ)*μ) stage p :=
    ⟨⟨std.1.tensor,std.1.position⟩,std.2⟩
  let e := blockExponent stage
  let r := (1+32:ℝ)*h^(e/2-par.β-(e/640-par.β))
  have exactWidth : r = τ := by
    dsimp only [r,τ,e]
    rw [show blockExponent stage/2-par.β-(blockExponent stage/640-par.β) =
      blockExponent stage/2-blockExponent stage/640 by ring]
    norm_num
  have w : (u:ℝ) = r/128 := width.trans (by rw [exactWidth])
  have reach : ball y (r/4) ⊆ site.obs i := by rw [exactWidth,← size]; exact seen
  have eq : O = ball y (32*(u:ℝ)) := by
    unfold O
    rw [show radius = 32*(u:ℝ) by rw [size,width]; ring]
  have rows := physical_owner_source atlas win centers scale hs blocks aux g F sm μ L α ρ
    mp unit floor par request N grid budget paid p actual eps source phase tune u w
  obtain ⟨smooth,inj,gram,_,_,layers⟩ := rows.2.2 i y reach
  have all := selected_material_orders request par N grid (fun _ : Fin levels => grid) 0
  have enough : need t+1 ≤ grade t.castSucc := (all.2.2.2.2.2 t).1
  rw [eq]
  exact ⟨smooth,inj,gram,fun j hj => layers t j ((hj.trans enough).trans (Nat.le_succ _))⟩

#print axioms physical_owner_offsets
end CriticalEmbedding.Feedback.PhysicalBand
