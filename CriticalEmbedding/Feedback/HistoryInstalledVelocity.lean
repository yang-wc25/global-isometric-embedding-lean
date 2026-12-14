import CriticalEmbedding.Feedback.HistoryOwnerEnvelope
import CriticalEmbedding.Feedback.HistoryObservedPrimary

/-! # Installed primary observations directly from the retained profiles

Choose a single gate from the finite profile schedule and the original
cell-mass prices. The cover, lattice points, angular values and realized
return slots are all later data. One application buys the three velocity
windows at the original full derivative budget.
-/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary CriticalEmbedding.Feedback

variable {n r levels : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

@[reducible] private local instance historyChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance historyChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

variable {M ι₀ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] [T2Space M] [CompactSpace M]
  [Fintype ι₀] [DecidableEq ι₀]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k ℓ : ℕ}

open Endpoint.SpatialGaussianFamily CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.PolarGap Installation.NativeAccelerationJets

local notation "Reg" => (ℕ⊕ℕ)

/-- Keep the actual two weighted fields, the selected row and every
profile estimate together at the instantiated site. -/
def HistoryInstalledProfile (par : PhysicalFeedbackParameters n r)
    (order : ℕ) (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : S ≃L[ℝ] StrongDual ℝ S) (row inverse freq right : ℝ)
    (grade : Fin levels → ℕ → ℕ)
    (fee solution : Fin levels → Fin (ℓ+1) → ℝ) (initial atom : Fin levels → ℝ)
    (site : MixedPhysicalSite Reg ι₀ n M) (family : Fin levels → PhysicalBand n M)
    (s : Fin levels → ℝ) (width : Fin levels → Pos)
    (cover : MixedPrimaryCover site (total family s))
    (owner : Fin (Fintype.card (Label family)) → ι₀)
    (center point : Fin (Fintype.card (Label family)) → X)
    (ξ : Fin (Fintype.card (Label family)) → StrongDual ℝ X) : Prop :=
  let h := site.amplitude
  let rad := blockExponent r
  let R := 33*h^(rad/2-rad/640)
  let w := R/128
  let U := total family s
  ∀ j : Fin (Fintype.card (Label family)),
      let t := (read family j).1
      let d := width t
      let d₀ := registeredPrimaryWidth d
      let ob := site.chart (owner j)
      let O := ball (center j) (8*w)
      let Z := ball (center j) R
      let vals := registeredFineValues (fee t) h par.η (7*(rad/5120)) (initial t)
      point j ∈ closedBall (center j) (4*w) ∧
      (∀ x ∈ ob.symm '' cover.body j, x ∈ site.window (owner j) ∧
        ‖ob x-point j‖ ≤ (d:ℝ)*(2/h^par.β)) ∧
      ball (center j) (R/4) ⊆ site.obs (owner j) ∧
      ∃ N : NormalMeanChart S k site.reference ob site.σ,
        N.stress = stress ∧ N.metric (point j) = met ∧ Z ⊆ N.domain ∧
        PurchasedNormalRowBounds N met order Z R row inverse ∧
      ∃ (weight : ℝ) (f g₁ : M → Y) (mark : PolynomialMark (Fin 1) n (criticalDim n))
        (trace : (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
          (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop),
        weight ≤ (((d:ℝ)*h^par.β)/(d:ℝ))^n*atom t ∧
        U.weight.realField j = Real.sqrt (s t) • Real.sqrt weight • f ∧
        U.weight.imagField j = Real.sqrt (s t) • Real.sqrt weight • g₁ ∧
        mark.frequency = ξ j ∧ ‖broadEntries 0 mark‖ ≤ freq ∧
        PlacedReturn (site:=site) (i:=owner j) N ℓ (h^par.β) O (point j) d mark trace f g₁ ∧
        ∀ β A D₁ a b, trace β A D₁ a b → ‖β‖ ≤ right ∧
          ∀ l : Fin (ℓ+1), ∀ q ≤ grade t l.val, RegisteredProfileCosts (grade t l.val) q
            (A l.val) (D₁ l.val) (a l.val) (b l.val)
            (solution t l*h^(-par.η)*((d₀:ℝ)^3*vals l.val))

#print axioms HistoryInstalledProfile

theorem history_installed_velocity (par : PhysicalFeedbackParameters n r) (pos : 0 < levels)
    (angle : par.η < blockExponent r/400000) (m order : ℕ)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (L α row inverse freq right : ℝ) (floor : 0 < α)
    (need : Fin levels → ℕ) (grade : Fin levels → ℕ → ℕ)
    (fee solution : Fin levels → Fin (ℓ+1) → ℝ) (initial atom : Fin levels → ℝ)
    (nf : ∀ t a, 0 ≤ fee t a) (ns : ∀ t a, 0 ≤ solution t a)
    (start : ∀ t, 0 ≤ initial t) (an : ∀ t, 0 ≤ atom t) :
    let depth := nativeGridFeedbackDepth n r
    let J := quarticFeedbackOrder m depth
    let rad := blockExponent r
    let τ := par.β+par.η
    J+2 ≤ order → (∀ t p, J+1 ≤ grade t p ∧ grade t p ≤ need t) →
    ∃ limit : Pos,
    ∀ (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
      (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : ι₀ → Reg → X → ℝ) (tune₀ : ι₀ → Reg → ℝ),
    ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r Q p →
    order ≤ Q → PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale:ℝ)*μ) r p →
    (blocks r).ε = rad/2048 → p.amplitude ≤ (limit:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ mp unit r
      par.β par.beta_pos.le par.fine_width p phase tune₀
    let h := site.amplitude
    let s := fun t : Fin levels => (h^(rad/4096))^t.val
    let width := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    ∀ (collar : MaterialPhaseCollar atlas win.window) (family : Fin levels → PhysicalBand n M),
    let U := total family s
    (∀ t j, (family t).wavelength j = (width t:ℝ)^2) →
    ∀ (cover : MixedPrimaryCover site U) (owner : Fin (Fintype.card (Label family)) → ι₀),
    cover.source = owner →
    ∀ (center point : Fin (Fintype.card (Label family)) → X)
      (ξ : Fin (Fintype.card (Label family)) → StrongDual ℝ X),
    let offset := fun j => -(ξ j (point j))
    let φ := historyPad (fun j =>
      (collar.affine site.center site.scale (owner j) (ξ j) (offset j)).phase) 0
    let tune := historyPad (wave family) 1
    let live := site.withMaterialPhases φ tune
    ∀ (count : ForcingSeedRate) (mass intensity shape frequency : ℝ≥0),
    1 ≤ mass → 1 ≤ intensity → 1 ≤ shape →
    cover.countRate ≤ count.coefficient → (cover.loss:ℝ) ≤ (count.loss:ℝ)*τ →
    HistoryInstalledProfile (k:=k) par order stress met row inverse freq right grade fee solution
      initial atom site family s width cover owner center point ξ →
    let v : Pos := ⟨Real.sqrt (h^(rad+2*par.β)),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    let chart := returnedVelocityAtlasBudget atlas win.window win.closed win.inside m depth
    let price := sampledPrimarySeedRate count (mass*intensity) shape frequency chart J
    ∀ (i : Fin 3) b z, z ∈ site.obs b →
      live.observedVelocityWindow U b (quarticFeedbackSourceOrder m depth i) v price τ 0 z := by
  intro depth J rad τ ord orders
  let base := fun t => historyOwnerPrice par J (need t) k stress L α row inverse freq right
    (fee t) (solution t) (initial t)
  let each := fun t : Fin levels => history_owner_envelope (M:=M) (ι₀:=ι₀) (k:=k)
    par angle J order (need t) ord stress L α row inverse freq right floor
    (fee t) (solution t) (initial t) (nf t) (ns t) (start t) (grade t)
    (fun p => (orders t p).1) (fun p => (orders t p).2)
  let gate := fun t => (each t).choose
  obtain ⟨first,_,least⟩ := Finset.exists_min_image Finset.univ (fun t => (gate t:ℝ))
    (show (Finset.univ : Finset (Fin levels)).Nonempty from ⟨⟨0,pos⟩,Finset.mem_univ _⟩)
  obtain ⟨limit,observe⟩ := history_observed_primary (M:=M) (L:=ι₀) par pos m freq base atom an
  refine ⟨⟨min (gate first:ℝ) (limit:ℝ),lt_min (gate first).property limit.property⟩,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ ρ mp unit p phase tune₀ Q source large
    std exp small site h s width collar family U scheduled cover owner same
  rw [← same]
  intro center point ξ offset φ tune live count mass intensity shape frequency high thick
    strong amount loss retained v chart price
  let R := 33*h^(rad/2-rad/640)
  have bounds : h ≤ (gate first:ℝ) ∧ h ≤ (limit:ℝ) := le_min_iff.mp small
  refine observe site bounds.2 collar family scheduled cover center point ξ
    count mass intensity shape frequency high thick strong amount loss ?_
  intro j t d ob O
  obtain ⟨hit,body,visible,N,tensor,metric,inside,rows,weight,f,g₁,mark,trace,
    wc,re,im,readFrequency,tuple,placed,paid⟩ := retained j
  have rp : 0 < R := mul_pos (by norm_num) (Real.rpow_pos_of_pos site.positive _)
  have sub : O ⊆ ball (center j) R := ball_subset_ball (by
    change 8*(R/128) ≤ R
    linarith only [rp])
  have seen : O ⊆ site.obs (cover.source j) :=
    (ball_subset_ball (by linarith only [rp] : 8*(R/128) ≤ R/4)).trans visible
  have cap : (d:ℝ) ≤ Real.sqrt (h^rad) :=
    (band_range par pos site.positive site.small t.succ.val (Nat.succ_le_of_lt t.isLt)).2.2.1
  have result := (each t).choose_spec atlas win centers scale hs blocks
    g F₀ sm μ ρ mp unit p phase tune₀ Q source large std exp
    (bounds.1.trans (least t (Finset.mem_univ t))) (cover.source j)
    N met (ball (center j) R) (center j) (point j) d tensor metric hit sub inside seen cap rows
    mark trace f g₁ tuple placed paid
  refine ⟨hit,body,result.2.2.1,result.1,?_,weight,f,g₁,wc,re,im,?_⟩
  · rw [← readFrequency]
    exact result.2.1
  · rw [← readFrequency]
    exact result.2.2.2.1

#print axioms history_installed_velocity

end CriticalEmbedding.Feedback.PhysicalBand
