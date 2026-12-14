import CriticalEmbedding.Feedback.PhysicalOwnerSource
import CriticalEmbedding.Feedback.PhysicalOwnerPolar
import CriticalEmbedding.Feedback.PhysicalOwnerGram

/-! A single physical owner, with its original frame and smoothing map.
The true polar isometry keeps every inner product of the centre vectors.
For the actual moving columns at all the sites, projection back to that
centre loses only twice the exponent of the first-jet variation. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths Correction.IntegerCarriers
open CriticalEmbedding.Installation.PolarGap

variable {n stage levels k : ℕ} {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

theorem physical_owner_transport
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (blocks aux : ℕ → TransferBlock) (L α ρ : ℝ) (floor : 0 < α)
    (par : PhysicalFeedbackParameters n stage)
    (request : ℕ → Finset (ℕ × ℕ)) (N grid budget : ℕ)
    (paid : selectedMaterialGrade request par N grid (fun _ : Fin levels => grid) 0+1 ≤ budget) :
    let charges := fun j => { (blocks j) with
      overlap := (aux j).overlap, partitionPrice := (aux j).partitionPrice,
      transitionPrice := (aux j).transitionPrice }
    let Q := max (blocks (stage+1)).grade (max 1 budget+514)
    let grade := selectedMaterialGrade request par N grid (fun _ : Fin levels => grid)
    let cost := 64*max L 1/α
    let entry := (owner_polar_entry stage L α floor).2.choose
    ∀ (centers : idx → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (g : Reference.Draft.Metric n M) (F : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
      (μ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (p : PhysicalIterationState (n:=n) (M:=M)),
    PhysicalIterationStandard atlas centers scale hs blocks g F ((scale:ℝ)*μ) stage p →
    (blocks stage).ε = blockExponent stage/2048 →
    PhysicalCorrectionOrderAt atlas centers scale charges g F μ L α ρ stage Q p →
    p.amplitude ≤ (entry:ℝ) →
    ∀ (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
    let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F sm μ mp unit stage
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let e := blockExponent stage
    let t := (1+32:ℝ)*h^(e/2-par.β-(e/640-par.β))
    let gain := h^(e/640)
    ∀ (u : Pos), (u:ℝ) = t/128 →
    ∀ (i : idx) (y : X), ball y (t/4) ⊆ site.obs i →
    let O := ball y (32*(u:ℝ))
    let G := site.G ∘ ((site.chart i).symm : X → M)
    let normal := fun z => firstJetNormal (fderiv ℝ G z)
    let P := (normal y).starProjection
    (∀ z ∈ O, ‖(normal z).starProjection-P‖ ≤ cost*gain ∧
      ∃ polar : normal y ≃ₗᵢ[ℝ] normal z,
        (∀ v, (polar v : Y) = actualAmbientPolar (normal z).starProjection P (v : Y)) ∧
        (∀ v, ‖(polar v : Y)-(v : Y)‖ ≤ (7/3:ℝ)*(cost*gain)*‖v‖) ∧
        ∀ v w, inner ℝ (polar v : Y) (polar w : Y) = inner ℝ (v : Y) (w : Y)) ∧
    ∀ (A : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (met : S ≃L[ℝ] StrongDual ℝ S) (B I : ℝ),
      ball y t ⊆ A.domain →
      (∀ j ≤ budget, PurchasedNormalRowBounds A met j (ball y t) (min t (1/2)) B I) →
      ∀ {«ι» κ : Type*} [Fintype «ι»] [Fintype κ] (x : «ι» → X) (z : κ → X)
        (b : «ι» → CriticalEmbedding.E k) (c : κ → CriticalEmbedding.E k),
        (∀ a, x a ∈ O) → (∀ a, z a ∈ O) →
        let v := ∑ a, A.frame (x a) (b a)
        let w := ∑ a, A.frame (z a) (c a)
        |inner ℝ v w - inner ℝ (P v) (P w)| ≤
          4*cost^2*h^(e/320)*(∑ a, ‖b a‖)*(∑ a, ‖c a‖) := by
  intro charges Q grade cost entry centers scale hs g F sm μ mp unit p std eps source small
    phase tune site h e t gain u width i y seen O G normal P
  have bought := physical_owner_source atlas win centers scale hs blocks aux g F sm μ L α ρ mp unit
    floor par request N grid budget paid p std eps source phase tune u width
  obtain ⟨_,_,gram,_,motion,_⟩ := bought.2.2 i y seen
  have moving := owner_polar_transport stage L α floor h site.positive small G y u gram motion
  refine ⟨fun z hz => ⟨(moving z hz).1,(moving z hz).2.2⟩,?_⟩
  intro A met B I domain rows «ι» κ _ _ x z b c hx hz v w
  have reference : site.reference = (scale:ℝ) • site.G := by
    funext a
    exact (smul_inv_smul₀ scale.property.ne' (site.reference a)).symm
  let divided := divideNormalChart (G:=site.G) (τ:=site.slope) A (scale:ℝ)
    scale.property.ne' reference rfl
  have invoice : PurchasedNormalRowBounds divided met (grade 0+1) (ball y t)
      (min t (1/2)) B I := rows _ paid
  have outer : O ⊆ ball y t := ball_subset_ball (by linarith only [u.property,width])
  have hp : 0 < h := site.positive
  have one : (u:ℝ) ≤ 1 := by
    have ep : 0 < e := blockExponent_pos _
    have short : h^(e/2-e/640) ≤ 1 :=
      Real.rpow_le_one hp.le p.small.le (by linarith only [ep])
    have equal : (u:ℝ) = 33*h^(e/2-e/640)/128 := bought.1
    linarith only [equal,short]
  have fit : (u:ℝ) ≤ 2*min t (1/2) := by
    rcases le_total t (1/2) with hsmall | hbig
    · rw [min_eq_left hsmall]
      linarith only [u.property,width]
    · rw [min_eq_right hbig]
      linarith only [one]
  have nn : 0 ≤ cost*gain :=
    mul_nonneg (owner_polar_entry stage L α floor).1.le (Real.rpow_nonneg hp.le _)
  have measured := paid_owner_gram divided invoice u fit O outer (outer.trans domain)
    (normal y) (cost*gain) nn (fun a ha => (moving a ha).1) x z b c hx hz
  have squared : gain^2 = h^(e/320) := by
    unfold gain
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
    congr 1
    push_cast
    ring
  refine measured.trans_eq ?_
  rw [mul_pow,squared]
  ring

#print axioms physical_owner_transport
end CriticalEmbedding.Feedback.PhysicalBand
