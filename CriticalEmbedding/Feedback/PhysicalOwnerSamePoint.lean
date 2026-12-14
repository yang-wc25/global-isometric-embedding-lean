import CriticalEmbedding.Feedback.PhysicalOwnerSource
import CriticalEmbedding.Feedback.PhysicalOwnerPolar
import CriticalEmbedding.Feedback.RoomResidual
import CriticalEmbedding.Installation.NativeNaturality

/-! # One physical normal space for all owners

Every original owner chart gives the same normal space at one physical
point. The paid first jet variation controls projection from every
lattice site to that normal space with twice the original price.
The price and entry gate precede the physical state.
-/

noncomputable section
open Set Function Metric IsManifold Manifold
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Installation.PolarGap

variable {n stage levels : ℕ} {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

theorem installed_owner_normal (site : MixedPhysicalSite Key idx n M)
    (i : idx) (x : M) (hx : x ∈ (site.chart i).source) :
    firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart i).symm : X → M)) ((site.chart i) x)) =
      normalSpace (I:=IM) site.G x := by
  have smooth : MDifferentiableAt IM 𝓘(ℝ,Y) site.G x :=
    ((installed_G_smooth site) x).mdifferentiableAt (by simp)
  have back : (site.chart i).symm ((site.chart i) x) = x := (site.chart i).left_inv hx
  have atPoint : MDifferentiableAt IM 𝓘(ℝ,Y) site.G
      ((site.chart i).symm ((site.chart i) x)) := by
    simpa only [back] using smooth
  have same := chart_firstJetNormal_eq site.G (site.chart i)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale)
    ((site.chart i) x) ((site.chart i).map_source hx) atPoint
  simpa only [back] using same

theorem installed_owner_overlap (site : MixedPhysicalSite Key idx n M)
    (i j : idx) (x : M) (hi : x ∈ (site.chart i).source)
    (hj : x ∈ (site.chart j).source) :
    firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart i).symm : X → M)) ((site.chart i) x)) =
      firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart j).symm : X → M)) ((site.chart j) x)) :=
  (installed_owner_normal site i x hi).trans (installed_owner_normal site j x hj).symm

theorem physical_owner_same_point
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (blocks aux : ℕ → TransferBlock) (L α ρ : ℝ) (floor : 0 < α)
    (par : PhysicalFeedbackParameters n stage)
    (request : ℕ → Finset (ℕ × ℕ)) (N grid budget : ℕ)
    (paid : selectedMaterialGrade request par N grid (fun _ : Fin levels => grid) 0+1 ≤ budget) :
    let charges := fun j => { (blocks j) with
      overlap := (aux j).overlap, partitionPrice := (aux j).partitionPrice,
      transitionPrice := (aux j).transitionPrice }
    let Q := max (blocks (stage+1)).grade (max 1 budget+514)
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
    let normal := fun z => firstJetNormal (fderiv ℝ
      (site.G ∘ ((site.chart i).symm : X → M)) z)
    ∀ x : M, x ∈ (site.chart i).source → (site.chart i) x ∈ O →
    let K := normalSpace (I:=IM) site.G x
    normal ((site.chart i) x) = K ∧
      ∀ z ∈ O, ‖(normal z).starProjection-K.starProjection‖ ≤ 2*cost*gain := by
  intro charges Q cost entry centers scale hs g F sm μ mp unit p std eps source small
    phase tune site h e t gain u width i y seen O normal x active hit K
  have bought := physical_owner_source atlas win centers scale hs blocks aux g F sm μ L α ρ mp unit
    floor par request N grid budget paid p std eps source phase tune u width
  have owner := bought.2.2 i y seen
  have moving := owner_polar_transport stage L α floor h site.positive small
    (site.G ∘ ((site.chart i).symm : X → M)) y u owner.2.2.1 owner.2.2.2.2.1
  have same : normal ((site.chart i) x) = K := installed_owner_normal site i x active
  refine ⟨same,?_⟩
  intro z hz
  rw [← same]
  calc
    _ ≤ ‖(normal z).starProjection-(normal y).starProjection‖ +
        ‖(normal y).starProjection-(normal ((site.chart i) x)).starProjection‖ :=
      by simpa only [dist_eq_norm] using
        dist_triangle (normal z).starProjection (normal y).starProjection
          (normal ((site.chart i) x)).starProjection
    _ ≤ cost*gain + cost*gain := add_le_add (moving z hz).1 (by
      rw [norm_sub_rev]
      exact (moving ((site.chart i) x) hit).1)
    _ = 2*cost*gain := by ring

#print axioms installed_owner_normal
#print axioms installed_owner_overlap
#print axioms physical_owner_same_point
end CriticalEmbedding.Feedback.PhysicalBand
