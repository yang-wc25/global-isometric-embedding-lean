import CriticalEmbedding.Feedback.FundedShapeEscape
import CriticalEmbedding.Feedback.FundedMetricPull
import CriticalEmbedding.Feedback.FundedOwnerPositions
import CriticalEmbedding.Feedback.FundedBandValue

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedMetricEscape
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9600000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedMetricEscapeFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedMetricEscapeFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx Room M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M

/-- A single inverse bound for the physical metric, fixed before the stage
or the price book. The additive slack permits an open chart restriction. -/
def fundedMetricFee (q : ℕ) (ag : BufferedScalarAtlas idx n M)
    (g : Reference.Draft.Metric n M) (reader : S ≃ₗ[ℝ] SymmetricSquare X) (B : ℝ) : ℝ :=
  (fundedMetricChart_domain_price (q:=q) ag g reader).choose * B + 1

def FundedMetricReceipt (q : ℕ) (ag : BufferedScalarAtlas idx n M)
    (g : Reference.Draft.Metric n M) (reader : S ≃ₗ[ℝ] SymmetricSquare X)
    (B : ℝ) (r m : ℕ) (cost : NativeGridSeedCosts) (t target : ℝ) : Prop :=
  let C := fundedMetricFee q ag g reader B
  (∃ k : ℕ, 1 ≤ k ∧ FundedAllMeansPaid (n:=n) r m k cost ∧
    fundedOwnerPrice ag reader r C ≤ (k:ℝ)) ∧
  t ≤ (fundedFourthValueLimit C ‖integerFeedbackStressRead reader‖ cost:ℝ) ∧
  FundedMotionReceipt ag reader C r m cost t target

def fundedMetricEscapeReserve (q : ℕ) (ag : BufferedScalarAtlas idx n M)
    (g : Reference.Draft.Metric n M) (reader : S ≃ₗ[ℝ] SymmetricSquare X)
    (B : ℝ) (r m : ℕ) : ℝ :=
  let C := fundedMetricFee q ag g reader B
  max 1 (max (fundedOwnerPrice ag reader r C) (fundedQuadraticPrice ag reader r m C))

theorem FundedAllMeansPaid.metric_window
    {r m k : ℕ} {B : ℝ} {cost : NativeGridSeedCosts}
    (paid : FundedAllMeansPaid (n:=n) r m k cost)
    {ag : BufferedScalarAtlas idx n M} {reader : S ≃ₗ[ℝ] SymmetricSquare X}
    {g : Reference.Draft.Metric n M} (reserve : fundedMetricEscapeReserve q ag g reader B r m ≤ (k:ℝ))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
      ∀ t : ℝ, t ≤ η → FundedMetricReceipt q ag g reader B r m cost t t := by
  let C := fundedMetricFee q ag g reader B
  have ready : 1 ≤ (k:ℝ) ∧ fundedOwnerPrice ag reader r C ≤ (k:ℝ) ∧
      fundedQuadraticPrice ag reader r m C ≤ (k:ℝ) :=
    ⟨(le_max_left _ _).trans reserve,(le_max_left _ _).trans ((le_max_right _ _).trans reserve),
      (le_max_right _ _).trans ((le_max_right _ _).trans reserve)⟩
  have one : 1 ≤ k := by exact_mod_cast ready.1
  let cap := fundedFourthValueLimit C ‖integerFeedbackStressRead reader‖ cost
  obtain ⟨η,hη,small,motion⟩ := paid.motion ready.2.2 (lt_min pos cap.2)
  refine ⟨η,hη,small.trans (min_le_left _ _),?_⟩
  intro t ht
  exact ⟨⟨k,one,paid,ready.2.1⟩,ht.trans (small.trans (min_le_right _ _)),motion t ht⟩

#print axioms FundedAllMeansPaid.metric_window

variable {J F : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (site : Site) (r m : ℕ)
  (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
  (chart : Room → idx) (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "params" => pricedGridParameters (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis site.atlas
  (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m
  (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i)) cost

local notation "owner" => (fun l ↦ site.chart (chart l))
local notation "τ₀" => ((params).β + (params).η)
local notation "V₀" => (cost.mean 0).value site.amplitude site.δ τ₀ 1
local notation "A₀" => ((cost.mean 0).coefficient:ℝ)
local notation "G₄" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
local notation "G₀" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0

/-- A legal solve using a single underlying metric. Only domains may
shrink. On every live room all jet tests can be evaluated without
partition derivatives. -/
def FundedMetricEscape (g : Reference.Draft.Metric n M) (B τ : ℝ) (price : ℝ≥0) : Prop :=
  let C := fundedMetricFee q site.atlas g j B
  ∃ D₀ : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ,
    (∀ l, (D₀ l).domain ⊆ (N l).domain ∧ (D₀ l).support = (N l).support ∧
      (D₀ l).stress = (N l).stress ∧ (D₀ l).row = (N l).row ∧ (D₀ l).frame = (N l).frame) ∧
    let W := fun l ↦ fundedMetricChart site g (chart l) (D₀ l)
    ∃ means returned : Room → QuarticMeanField n M,
      let name := (Fintype.equivFin Room).symm
      let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
      let K := fundedRoomResidual site part owner W site.demand
      FundedOwnerFormula site part owner W site.demand means ∧
      FundedOwnerFormula site part owner W (fundedNegativeGram P) returned ∧
      FundedInverseContact site part owner W j C cost means returned ∧
      FundedShapeEscape (fundedShapePrice j C) site chart part W P K r m τ cost price ∧
      ∀ a z, z ∈ site.obs a →
        let x := (site.chart a).symm z
        let A := fundedReturnOperator site chart part W a
        (∃ l, 0 < part l x) ∧ ∀ l, x ∈ tsupport (part l) →
          let single := fundedMetricOwnerPull site g a (chart l) (D₀ l)
          (A =ᶠ[𝓝 z] single ∧ ∀ d, iteratedFDeriv ℝ d A z = iteratedFDeriv ℝ d single z) ∧
          ∀ (T : SymmetricTensorSection (I:=IM) (M:=M)) (u v : X),
            let whole := fundedRoomResidual site part owner W T a u v
            let one := fundedMetricKernelPull site g a (chart l) (D₀ l) T u v
            whole =ᶠ[𝓝 z] one ∧ ∀ d, iteratedFDeriv ℝ d whole z = iteratedFDeriv ℝ d one z

theorem funded_metric_escape_of_actual
    (g : Reference.Draft.Metric n M) {B L α : ℝ} {order : ℕ} {tol : {t : ℝ // 0 < t}}
    (ha : 0 < α) (price : ℝ≥0)
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (band : FundedBandRows site.atlas (params) cost.buffered order L tol site)
    (width : site.exponent = blockExponent r + 2*(params).β)
    (obstruction : ∀ phase wave, FundedNormalTest (q:=q) j dual basis site phase wave r m inverse cost)
    (total : ∀ x : M, ∑ l, part l x = 1)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (covered : ∀ l, (N l).support ⊆ site.obs (chart l))
    (stress : ∀ l, (N l).stress = j)
    (frame : ∀ l, ∀ p ∈ (N l).domain, ‖(N l).frame p‖ ≤ 1)
    (inv : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (regular : ∀ e : OpenPartialHomeomorph M X, e ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField e site.demand.val) e.target)
    (lower : ∀ a z, z ∈ site.obs a → ∀ v, α * ‖v‖ ≤
      ‖fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z v‖)
    (enough : G₀ + 3 ≤ order)
    (receipt : FundedMetricReceipt q site.atlas g j B r m cost site.amplitude (tol:ℝ))
    (limit : site.amplitude ≤ (fundedEscapeLimit site.atlas m (params) cost L α ha price:ℝ)) :
    FundedMetricEscape j site r m cost chart part N g B τ₀ price := by
  classical
  let C := fundedMetricFee q site.atlas g j B
  let purchase := fundedMetricChart_domain_price (q:=q) site.atlas g j
  choose base keep using fun l ↦ purchase.choose_spec.2 site rfl (chart l) (N l) (stress l)
    (covered l) B (inv l)
  let W := fun l ↦ fundedMetricChart site g (chart l) (base l)
  have same (l : Room) : (W l).support = owner l '' tsupport (part l) :=
    (keep l).2.1.trans (mapped l)
  have live (l : Room) : (W l).support ⊆ site.obs (chart l) := by
    change (base l).support ⊆ _
    rw [(keep l).2.1]
    exact covered l
  have reader (l : Room) : (W l).stress = j := (keep l).2.2.1.trans (stress l)
  have unit (l : Room) (p : X) (hp : p ∈ (W l).domain) : ‖(W l).frame p‖ ≤ 1 := by
    change ‖(base l).frame p‖ ≤ 1
    rw [(keep l).2.2.2.2.1]
    exact frame l p ((keep l).1 hp)
  have bounded (l : Room) : ∀ p ∈ (W l).domain,
      ‖metricRowRightInverse ((W l).metric p) ((W l).row p)‖ ≤ C :=
    (keep l).2.2.2.2.2.2.2
  have valid (a : idx) : site.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have own := fun l ↦ valid (chart l)
  have smooth := fun a ↦ regular _ (valid a)
  obtain ⟨means,first,test,returned,second,supply⟩ :=
    funded_room_pair site part owner W total src own same regular r m cost
  have contact := funded_inverse_contact site part owner W j C cost src own same reader bounded
    means returned first second
  refine ⟨base,fun l ↦ ⟨(keep l).1,(keep l).2.1,(keep l).2.2.1,(keep l).2.2.2.1,
    (keep l).2.2.2.2.1⟩,means,returned,first,second,contact,?_,?_⟩
  swap
  · intro a z hz x A
    have applyRoom := fundedReturnOperator_observed_pull site g chart part base
      dim imm src same a z hz
    refine ⟨applyRoom.1,?_⟩
    intro l hl one
    exact ⟨applyRoom.2 l hl,fundedRoomResidual_owner_pull site g chart part base
      dim imm src same a z hz l hl⟩
  obtain ⟨⟨k,hk,bought,reserve⟩,cap,motion⟩ := receipt
  let P := finiteNormalMean Finset.univ (fun i ↦ means ((Fintype.equivFin Room).symm i))
  let residual := fundedRoomResidual site part owner W site.demand
  have paid : ∀ a z, z ∈ site.obs a →
      (Real.sqrt site.amplitude)^2 * ‖P.field ((site.chart a).symm z)‖ ≤
        ((cost.meanMovement 0:ℝ)*(site.amplitude^(1-1/40:ℝ)*site.δ^(-3/2:ℝ))) := by
    intro a z hz
    apply le_of_not_gt
    intro big
    obtain ⟨l,_,_,_,support,domain,_,amount⟩ := contact.demand a z hz big
    have positive : 0 ≤ C := (norm_nonneg _).trans (bounded l _ domain)
    exact (not_le_of_gt amount)
      (fundedOwnerPrice_covers band bought reserve (chart l) _ (live l support) positive (unit l _ domain))
  have excess (lost : ¬ Nonempty (FundedFourthPlacement site r m cost P.field)) :
      FundedFourthRoomExcess site part owner W P r m cost returned := by
    by_contra quiet
    obtain ⟨last,_⟩ := supply quiet
    exact lost ⟨last⟩
  suffices measured : FundedMeasuredMotion site chart part W P residual r m τ₀ cost by
    have seed : 1 ≤ ((cost.mean 0).coefficient:ℝ) := by
      have ready : 1 ≤ (cost.mean 0).coefficient :=
        (show (1:ℝ≥0) ≤ (k:ℝ≥0) by exact_mod_cast hk).trans (bought.2.2.2 0)
      exact_mod_cast ready
    have normal := funded_normal_escape_of_measured j dual basis site r m inverse cost chart part W
      means returned ha band motion.2.1 motion.1 width src same live reader unit bounded
      (bought.fourth_unit hk) motion.2.2 seed price limit lower enough smooth P first second residual measured
    exact funded_shape_escape_of_normal j dual basis site r m inverse cost chart part W ha band
      motion.2.1 width dim imm total src same reader unit bounded (bought.fourth_unit hk)
      seed price limit smooth P residual normal
  have single := test.combine dim imm part owner W total src own same
  let phase : (ℕ ⊕ ℕ) → M → ℝ := fun _ _ ↦ 0
  let wave : (ℕ ⊕ ℕ) → ℝ := fun _ ↦ 0
  have reduced := FundedPlacementTest.failed (q:=q) single j dual basis phase wave r m inverse cost
    width bought.2.2.1 bought.1 (obstruction phase wave)
  have one := funded_single_excess reduced paid
  by_cases velocity : FundedTotalVelocity site P r m τ₀ cost
  · exact Or.inr (Or.inl (funded_quadratic_motion_of_total site chart part W band motion.2.1
      width j m C motion.1 src same live reader unit bounded smooth means first velocity))
  rcases one with kernel | speed | ⟨lost,witness⟩
  · exact Or.inl kernel
  · exact (velocity speed).elim
  have totalFourth := funded_fourth_after_total j dual basis site r m inverse cost chart part W
    means returned contact live unit (bought.fourth_unit hk) cap (excess lost)
  have fourth := funded_fourth_motion_of_total j dual basis site r m inverse cost chart part W
    means returned contact src same live reader unit (bought.fourth_unit hk) motion.2.2
    width second totalFourth
  exact Or.inr (Or.inr ⟨lost,witness,velocity,fourth velocity⟩)

#print axioms funded_metric_escape_of_actual

end FundedMetricEscape
end CriticalEmbedding.Convergence
end
