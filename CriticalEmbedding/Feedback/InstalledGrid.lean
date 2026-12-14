import CriticalEmbedding.Feedback.InstalledColumn

/-! Transfer an approximation by the nominal Gaussian grid to the actual
charged Hermite columns on the same installation and at the same masses. -/

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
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


variable [T2Space M] [CompactSpace M]
local notation "Raw" => TensorSection (I:=IM) (M:=M)


open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers
variable [BoundarylessManifold 𝓘(ℝ,E n) M] {stage ℓ : ℕ}



universe uVisit

/-- Data supplied at a single refinement width. The only approximation
assumed here concerns the old Gaussian quadrature. The resulting installed
tensor uses the actual solutions in each column. -/
def SolvedGrid (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (par : PhysicalFeedbackParameters n stage)
    (J order : ℕ) (radius C L α quote : ℝ) (site : Site) (T : Tensor)
    (d : Pos) (result : PhysicalBand n M) : Prop :=
  let h := site.amplitude
  ∃ (A : PhysicalBand n M) (W U : QuarticWeight n M)
    (j : Fin A.count → Fin W.count) (l : Fin A.count → Fin U.count)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (j i)))
    (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField (l i)))
    (mass : Fin A.count → ℝ),
    (∀ i, 0 ≤ mass i) ∧ result = A.measured U l su mass ∧
    ∃ (Room : Type*) (_fin : Fintype Room)
      (room : Fin A.count → Room) (sheet angle : Fin A.count → ℕ)
      (index : Fin A.count → Fin n → ℤ) (rooms sheets angles : ℕ)
      (owner : Room → idx) (D₀ : Fin A.count → Set M) (step : Pos) (K R atom E₀ : ℝ),
    Injective (fun i => (room i,sheet i,angle i,index i)) ∧
    (∀ i, sheet i < sheets) ∧ (∀ i, angle i < angles) ∧
    (∀ i, IsClosed (D₀ i)) ∧ (∀ i, D₀ i ⊆ site.window (owner (room i))) ∧
    (∀ i, tsupport (W.realField (j i)) ⊆ D₀ i ∧ tsupport (W.imagField (j i)) ⊆ D₀ i) ∧
    (∀ i, tsupport (U.realField (l i)) ⊆ D₀ i ∧ tsupport (U.imagField (l i)) ⊆ D₀ i) ∧
    (step:ℝ) ≤ d ∧ 0 ≤ R ∧ 0 ≤ atom ∧
    (∀ x : M, ∃ kept : Finset Room, kept.card ≤ rooms ∧ ∀ i, x ∈ D₀ i → room i ∈ kept) ∧
    (∀ i, ∀ x ∈ D₀ i, ∀ k,
      |(site.chart (owner (room i)) x - physicalLatticeSite (step:ℝ) (index i)) k| ≤
        (d:ℝ)*(R/site.amplitude^par.β)) ∧
    (∀ i, mass i ≤ ((step:ℝ)/d)^n * atom) ∧
    (∀ i, SolvedColumn.{_,_,_,uVisit} (W:=W) (T:=U) S par J order radius C L α K site d
      (owner (room i)) (j i) (l i) (D₀ i)) ∧
    gridCoefficient n J K rooms sheets angles R atom E₀ (site.transition J) ≤ quote ∧
    Priced site ((A.measured W j sw mass).defect site T) J d (E₀*h^(3*blockExponent stage/8192))

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

theorem installed_grid (par : PhysicalFeedbackParameters n stage)
    (angle : par.η < blockExponent stage/400000) (radius C : ℝ) (cn : 0 ≤ C) :
    ∃ limit : Pos,
    ∀ (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
      (centers : idx → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
    ∀ order : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ stage order p →
    PhysicalIterationStandard atlas centers scale hs blocks g F₀ μ stage p →
    (blocks stage).ε = blockExponent stage/2048 → p.amplitude ≤ (limit:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ positive unit stage
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    ∀ J : ℕ, 8*(J+1)+1+1 ≤ order → ∀ (quote : ℝ) (T : Tensor) (d : Pos) (A : PhysicalBand n M),
    (d:ℝ) ≤ Real.sqrt (h^blockExponent stage) →
    SolvedGrid S par J order radius C L α quote site T d A →
      Priced site (A.defect site T) J d (quote*h^(3*blockExponent stage/8192)) := by
  obtain ⟨limit,field⟩ := installed_column (M:=M) (S:=S) (ι₀:=idx) (κ:=Key) par angle radius C cn
  obtain ⟨gate,entry⟩ := draw_room_entry par radius
  refine ⟨⟨min (limit:ℝ) (gate:ℝ),lt_min limit.property gate.property⟩,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase tune
    order source std exp small site h J high quote T d result width grid
  rcases grid with ⟨A,W,U,j,l,sw,su,mass,nn,rfl,Room,finite,room,sheet,dir,index,
    rooms,sheets,angles,owner,D₀,step,K,R,atom,E₀,unique,ls,la,closed,inside,old,live,
    fine,nr,na,overlap,close,cap,columns,bill,before⟩
  letI : Fintype Room := finite
  let w := registeredPrimaryWidth d
  have wide : (d:ℝ) ≤ w := by
    unfold w
    nlinarith only [registeredPrimaryWidth_sq d,d.property,(registeredPrimaryWidth d).property,
      sq_nonneg (d:ℝ)]
  have tight : (w:ℝ) ≤ 2*(d:ℝ) := by
    unfold w
    nlinarith only [registeredPrimaryWidth_sq d,d.property,sq_nonneg (d:ℝ)]
  obtain ⟨_,_,_,_,_,widths⟩ := entry h p.positive (small.trans (min_le_right ..))
  have short : (w:ℝ) ≤ 1 := (widths d width).1
  have run := field atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p
    phase tune order source std exp (small.trans (min_le_left ..)) J high K d width
  have actual := grid_defect_of_columns par angle J K site T A W U j l sw su mass nn room sheet
    dir index unique rooms sheets angles ls la owner D₀ closed inside old live step d w fine wide
    tight short R atom E₀ nr na overlap close cap
    (fun i => run (owner (room i)) W U (j i) (l i) (sw i) (su i) (D₀ i) (closed i)
      ((inside i).trans (site.inside _)) (old i) (live i) (columns i)) before
  intro b
  exact (actual b).increase (mul_le_mul_of_nonneg_right bill (Real.rpow_nonneg p.positive.le _))

#print axioms installed_grid

end PhysicalBand
end CriticalEmbedding.Feedback
