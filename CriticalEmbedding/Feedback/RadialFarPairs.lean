import CriticalEmbedding.Feedback.RadialFarColumns
import CriticalEmbedding.Feedback.SlowSlotSupport
import CriticalEmbedding.Feedback.MatchedColumn

/-! Exterior prices for the complete finite visit sum, followed by a
near/exterior comparison on the original observer. The enlarged cutoff
is not required to fit the old comparison radius. -/

noncomputable section
open Set Function Filter Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Convergence.Smoothing Endpoint Installation Correction.Phase1
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open Installation.FirstJetClass Installation.PolarGap

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {L I : Type*} [Fintype L] [Fintype I]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

/-- Sum exactly the original visits. Only the actual active cutoffs
are counted, and the same constant multiplier is kept in both phases. -/
theorem radial_far_layer
    {dim J ord grade p : ℕ} {κ : Type*} [DecidableEq κ]
    {site : MixedPhysicalSite κ L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ bill R : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope
      (site.G ∘ ((site.chart o).symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J+1+1 ≤ ord)
    (fits : (d₀:ℝ) ≤ mesh) (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (A B : I → SchwartzMap X ℂ) (a b : I → SchwartzMap X (StrongDual ℝ X))
    (χ : I → X → ℝ) (hi : J+1 ≤ grade)
    (cut : ∀ i, ForcingJet (grade+1) mesh U₀ U₀ (χ i) Cχ)
    (profiles : ∀ i, RegisteredProfileCosts grade p (A i) (B i) (a i) (b i) ((d₀:ℝ)^3*bill))
    (bn : 0 ≤ bill) (rp : 0 < R)
    (far : p = 0 ∨ ∀ x ∈ U₀, R ≤ ‖(d₀:ℝ)⁻¹ • (x-c)‖)
    (U V : I → M → Y) (count : ℕ) (gain : ℝ) (ok : |gain| ≤ 1)
    (few : ∀ x ∈ U₀, (Finset.univ.filter fun i => x ∈ tsupport (χ i)).card ≤ count) :
    let ob := site.chart o
    let carrier := doubleVisitPhase d₀ c ξ
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let price := registeredFineSlowLiftPrice N₁.stress dim (J+1) cG G₀ Cχ freq Bβ B₁ invoice
    (∀ i, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω (χ i)
      (ordinaryReturnCovectors c d₀ β carrier (A i) (B i) (a i) (b i)) carrier 0 0 (U i) (V i)) →
    SlowPair J d₀ c ξ U₀ ((gain • ∑ i, U i) ∘ (ob.symm : X → M))
      ((gain • ∑ i, V i) ∘ (ob.symm : X → M)) ((count:ℝ)*price*(bill/R^p)) := by
  intro ob carrier G str price placed
  have pn : 0 ≤ price := abs_nonneg _
  have qn : 0 ≤ bill/R^p := div_nonneg bn (pow_nonneg rp.le p)
  rw [mul_assoc (count:ℝ)]
  apply masked_slow_positions op c ξ χ count gain ok ob U V
    (mul_nonneg pn qn) _ few
  · intro i x hx missing
    exact slot_pair_off _ _ _ _ _ _ _ _ _ _ _ _ _ (placed i)
      (mem_of_superset (op.mem_nhds hx) inside) missing
  · intro i
    obtain ⟨re,im,hr,hi,rep⟩ := radial_fine_far_fields (J:=J+1)
      N₁ met c hc metric geo op inside sample dom room order fits narrow small fit cg hg rows
      β ξ right hf (A i) (B i) (a i) (b i) (χ i) hi (cut i) (profiles i) rp far
      (U i) (V i) (placed i)
    have fee : price*(d₀:ℝ)^2*(bill/R^p) = (d₀:ℝ)^2*(price*(bill/R^p)) := by ring
    change ForcingJet (J+1) d₀ U₀ U₀ re (price*(d₀:ℝ)^2*(bill/R^p)) at hr
    change ForcingJet (J+1) d₀ U₀ U₀ im (price*(d₀:ℝ)^2*(bill/R^p)) at hi
    rw [fee] at hr hi
    exact ⟨re,im,hr,hi,rep⟩

#print axioms radial_far_layer

/-- Using half the comparison radius makes the entire closed exterior
available to the open-set derivative estimates. -/
def radialFarRegion (O : Set X) (c : X) (d : Pos) (R : ℝ) : Set X :=
  O ∩ {x | R/2 < ‖(d:ℝ)⁻¹ • (x-c)‖}

theorem radial_far_region_open {O : Set X} (op : IsOpen O)
    (c : X) (d : Pos) (R : ℝ) : IsOpen (radialFarRegion O c d R) := by
  exact op.inter (isOpen_lt continuous_const
    (((continuous_id.sub continuous_const).const_smul ((d:ℝ)⁻¹)).norm))

theorem radial_far_region_contains {O : Set X} {c x : X} {d : Pos} {R : ℝ}
    (rp : 0 < R) (hx : x ∈ O) (far : R ≤ ‖(d:ℝ)⁻¹ • (x-c)‖) :
    x ∈ radialFarRegion O c d R :=
  ⟨hx,(half_lt_self rp).trans_le far⟩

/-- On the exterior both actual pairs are paid separately. Their
carriers need not agree for this point-value comparison. -/
theorem radial_far_pair_gap {d : Pos} {c : X} {ξ ζ : StrongDual ℝ X}
    {O : Set X} {F H P Q : X → Y} {K₀ K₁ : ℝ}
    (old : SlowPair 0 d c ξ O P Q K₀)
    (new : SlowPair 0 d c ζ O F H K₁) {x : X} (hx : x ∈ O) :
    ‖F x-P x‖ ≤ (d:ℝ)^2*(2*K₁+2*K₀) ∧
    ‖H x-Q x‖ ≤ (d:ℝ)^2*(2*K₁+2*K₀) := by
  have earlier := old.positions hx
  have later := new.positions hx
  rw [mul_add]
  exact ⟨(norm_sub_le _ _).trans (add_le_add later.1 earlier.1),
    (norm_sub_le _ _).trans (add_le_add later.2 earlier.2)⟩

#print axioms radial_far_region_open
#print axioms radial_far_region_contains
#print axioms radial_far_pair_gap

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n stage : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

/-- Feed the exterior prices into the actual Gram-change consumer.
The old comparison is used only within its original radius. The same
two actual fields and the same observer occur in both regions. -/
theorem matched_column_with_far (par : PhysicalFeedbackParameters n stage) (J : ℕ)
    {K E₀ freq h R K₀ K₁ : ℝ} (kn : 0 ≤ K) (en : 0 ≤ E₀) (hp : 0 < h) (unit : h ≤ 1)
    (d : Pos) (small : (d:ℝ) ≤ 1) (guard : (d:ℝ)*h^(-par.η) ≤ 2*h^(blockExponent stage/1024))
    (c : X) (ξ : StrongDual ℝ X) (hf : ‖ξ‖ ≤ freq) (rp : 0 < R)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    {W U : QuarticWeight n M} (j : Fin W.count) (l : Fin U.count)
    (sw : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j)) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField l))
    (S : Set M) (closed : IsClosed S) (owned : S ⊆ e.source)
    (old : tsupport (W.realField j) ⊆ S ∧ tsupport (W.imagField j) ⊆ S)
    (live : tsupport (U.realField l) ⊆ S ∧ tsupport (U.imagField l) ⊆ S)
    (O : Set X) (op : IsOpen O) (inside : e '' S ⊆ O) (target : O ⊆ e.target)
    (earlier : SlowSlot (8*(J+1)) d c ξ e O W j (K*h^(-par.η)))
    (later : SlowSlot (8*(J+1)) d c ξ e O U l (K*h^(-par.η)))
    (near : ∀ x ∈ e '' S, ‖(d:ℝ)⁻¹ • (x-c)‖ ≤ R →
      ‖U.realField l (e.symm x)-W.realField j (e.symm x)‖ ≤ (d:ℝ)^2*(E₀*h^(blockExponent stage/1024)) ∧
      ‖U.imagField l (e.symm x)-W.imagField j (e.symm x)‖ ≤ (d:ℝ)^2*(E₀*h^(blockExponent stage/1024)))
    (oldFar : SlowSlot 0 d c ξ e (radialFarRegion O c d R) W j K₀)
    (newFar : SlowSlot 0 d c ξ e (radialFarRegion O c d R) U l K₁)
    (tailPaid : 2*K₁+2*K₀ ≤ E₀*h^(blockExponent stage/1024)) :
    let P := matchedVelocityPrice (8*(J+1)) K E₀ freq
    ForcingJet J d e.target (e '' S) (chartTensorField e (gramChange (W:=W) (U:=U) j l))
      (visitOrderMass J P * h^incomingExponent par) := by
  apply matched_column par J kn en hp unit d small guard c ξ hf e he j l sw su
    S closed owned old live O op inside target earlier later
  intro x hx
  by_cases close : ‖(d:ℝ)⁻¹ • (x-c)‖ ≤ R
  · exact near x hx close
  have exterior := radial_far_region_contains rp (inside hx) (le_of_lt (lt_of_not_ge close))
  have both := radial_far_pair_gap oldFar newFar exterior
  have paid := mul_le_mul_of_nonneg_left tailPaid (sq_nonneg (d:ℝ))
  exact ⟨both.1.trans paid,both.2.trans paid⟩

#print axioms matched_column_with_far

end CriticalEmbedding.Feedback.PhysicalBand
