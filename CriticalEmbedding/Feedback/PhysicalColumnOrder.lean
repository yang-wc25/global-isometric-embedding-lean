import CriticalEmbedding.Feedback.InstalledColumn

/-! The charged correction is available through Q. The physical
row and the scalar cutoff need only the material order. Restrict the
map derivatives to that order while keeping the original high price
and the map supplied by the correction. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)

open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 3000000


variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
variable {r : ℕ}

open CriticalEmbedding.Feedback
variable {I : Type*} [Fintype I]

open CriticalEmbedding.Feedback.PhysicalBand
variable {ℓ : ℕ}

open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets

@[reducible] private local instance orderChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance orderChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))


theorem reached_owner_geometry_at
    (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
    (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
    (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
    (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M))
    (par : PhysicalFeedbackParameters n r)
    (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ)
    (Q : ℕ)
    (source : PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r Q p)
    (ord : ℕ) (le : ord ≤ Q) :
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ positive unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    ∀ (i : ι₀) (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (met : S ≃L[ℝ] StrongDual ℝ S) (Z O : Set X),
    IsOpen O → O ⊆ Z → Z ⊆ N.domain → O ⊆ site.obs i →
    ∀ t B K : ℝ, PurchasedNormalRowBounds N met ord Z t B K →
    ∀ v : Pos, (v:ℝ) ≤ 2*t → (v:ℝ) ≤ p.width*p.amplitude^(blocks r).ε →
    let G := site.G ∘ ((site.chart i).symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let fee := ∑ j : Fin k, ‖physicalNormalColumnRead N.stress j‖
    PhysicalSourceRowGeometry N.stress site.slope G N.frame str O O v 1 ord
      (α^2) (max L 1) (fee*B) (1+K) 2 1 := by
  intro site i N met Z O op sub dom seen t B K purchased v fit window G str fee
  have mapPrice := source.carrier_map_prices hs floor i O O Subset.rfl seen (v:ℝ)
    v.property.le window
  change ContDiffOn ℝ ∞ G O ∧ (∀ x ∈ O,Injective (fderiv ℝ G x)) ∧
    (∀ x ∈ O,∀ u : X, α^2*‖u‖^2 ≤ ‖fderiv ℝ G x u‖^2) ∧
    (∀ j ≤ Q,∀ x ∈ O,(v:ℝ)^j*‖iteratedFDeriv ℝ (j+1) G x‖ ≤ max L 1) at mapPrice
  have ref : site.reference = (scale:ℝ) • site.G := by
    funext x
    exact (smul_inv_smul₀ scale.property.ne' (site.reference x)).symm
  let D₁ := divideNormalChart (G:=site.G) (τ:=site.slope) N (scale:ℝ) scale.property.ne' ref rfl
  obtain ⟨rows,der,frame⟩ := purchased.2 v fit O sub
  have low := measured_first_row rows der
  have sections (x : X) (hx : x ∈ O) : ∃ R : CriticalEmbedding.E k →L[ℝ] S,
      Function.RightInverse R (D₁.row x) ∧ ‖R‖ ≤ K := by
    have price := purchased.1 x (sub hx)
    exact ⟨_,price.2.1,price.2.2.1⟩
  have paid := geometry_of_measured_sections D₁ O O op (sub.trans dom) Subset.rfl ord v v 1
    (α^2) (max L 1) B B 2 K v.property.le le_rfl ((div_le_one v.property).mpr le_rfl)
    low rows frame sections mapPrice.1 mapPrice.2.1 mapPrice.2.2.1
    (fun j hj => mapPrice.2.2.2 j (hj.trans le))
  exact paid.2.2

#print axioms reached_owner_geometry_at

theorem installed_column_at (par : PhysicalFeedbackParameters n r)
    (angle : par.η < blockExponent r/400000) (radius C : ℝ) (cn : 0 ≤ C) :
    ∃ limit : Pos,
    ∀ (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
      (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ),
    ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r Q p →
    ∀ order : ℕ, order ≤ Q →
    ∀ {μStd : ℝ}, PhysicalIterationStandard atlas centers scale hs blocks g F₀ μStd r p →
    (blocks r).ε = blockExponent r/2048 →
    p.amplitude ≤ (limit:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ positive unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    ∀ (J : ℕ), 8*(J+1)+1+1 ≤ order → ∀ (price : ℝ) (w : Pos),
    (w:ℝ) ≤ Real.sqrt (h^blockExponent r) →
    ∀ (i : ι₀) (W T : QuarticWeight n M) (j : Fin W.count) (l : Fin T.count),
      ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j) → ContMDiff IM 𝓘(ℝ,Y) ∞ (T.imagField l) →
    ∀ D₀ : Set M, IsClosed D₀ → D₀ ⊆ (site.chart i).source →
      (tsupport (W.realField j) ⊆ D₀ ∧ tsupport (W.imagField j) ⊆ D₀) →
      (tsupport (T.realField l) ⊆ D₀ ∧ tsupport (T.imagField l) ⊆ D₀) →
    SolvedColumn (W:=W) (T:=T) S par J order radius C L α price site w i j l D₀ →
    let e := site.chart i
    ForcingJet J (registeredPrimaryWidth w) e.target (e '' D₀)
      (chartTensorField e (gramChange (W:=W) (U:=T) j l))
      (visitOrderMass J price * h^incomingExponent par) := by
  obtain ⟨c₀,reach⟩ := uniform_charged_column (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par angle radius C cn
  obtain ⟨c₁,window⟩ := installed_draw_width (M:=M) par
  refine ⟨⟨min (c₀:ℝ) (c₁:ℝ),lt_min c₀.property c₁.property⟩,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase tune Q
    source order le μStd std exp small site h J ord price w width i W T j l sw su D₀ closed owned old live plan e
  obtain ⟨wp,ws⟩ := window p _ std.2 exp (small.trans (min_le_right ..)) w width
  rcases plan with ⟨k,ℓ,I,ft,rest⟩
  letI : Fintype I := ft
  rcases rest with ⟨z,N,Z,O,rowCost,inverseCost,B,inside,convex,hz,op,incl,dom,seen,
    region,purchase,one,lift,curvature,reserve,rest⟩
  rcases rest with ⟨m,β,damping,ρ₁,moments,count,pd,freq,norms,form,rp,rs,high,decays,
    magnitude,left,right,coord,weight,mesh,χ,U,V,rest⟩
  rcases rest with ⟨fit,mask,seller,smooth,plateau,center,fullReal,fullImag,oldReal,oldImag,
    fee,solution,initial,nf,ns,start,allowed,cap,A,D₁,a,b,orders,rest⟩
  rcases rest with ⟨noImag,lead,solved⟩
  let d := registeredPrimaryWidth w
  have geo := reached_owner_geometry_at (S:=S) (k:=k) atlas win centers scale hs blocks g F₀
    sm μ L α ρ positive unit floor r p par phase tune Q source order le i N (N.metric z) Z O
    op dom inside seen _ rowCost inverseCost purchase d wp ws
  have damp (x : X) : 0 ≤ m.damping x x :=
    (mul_nonneg pd.le (sq_nonneg _)).trans (decays x)
  have pos : 0 < α^2 := sq_pos_of_pos floor
  have nonneg : 0 ≤ max L 1 := zero_le_one.trans (le_max_right ..)
  have paid := reach k ℓ I atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit
    floor p phase tune source.1 (small.trans (min_le_left ..)) i z w width N Z inside convex
    hz order (by omega) rowCost inverseCost purchase B one lift curvature reserve m β freq norms
    damp form damping ρ₁ moments count pd rp rs high decays magnitude left right coord weight
    mask seller χ U V O smooth plateau center J fee solution nf ns initial start allowed O d 1
    (α^2) (max L 1) _ (1+inverseCost) 2 1 mesh pos nonneg fit le_rfl wp geo ord W T j l sw su
    D₀ closed owned old live O op incl ((dom.trans inside).trans N.inside)
    Subset.rfl Subset.rfl dom (fun x hx => ⟨seen (incl hx),region x hx⟩)
    fullReal fullImag oldReal oldImag A D₁ a b orders noImag lead solved
  have nn : 0 ≤ coveredColumnCost par J k N.stress fee solution initial L α B rowCost inverseCost
      damping ρ₁ moments count pd := zero_le_one.trans (le_max_left ..)
  exact paid.increase (mul_le_mul_of_nonneg_right (visit_mass_mono nn cap)
    (Real.rpow_nonneg p.positive.le _))

#print axioms installed_column_at

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
