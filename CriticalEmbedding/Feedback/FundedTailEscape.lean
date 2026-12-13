import CriticalEmbedding.Feedback.FundedMetricEscape

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedTailEscape
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9600000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedTailEscapeFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedTailEscapeFormSpace (n : ℕ) :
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


local notation "Form" => ChartForm X
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "AType" => idx → X → Form →L[ℝ] Y

/-- Only the endpoint width is needed to exclude motion. The bound
does not include the extra gain from the determinant scale. -/
def FundedTailOperatorPaid (site : Site) (A : AType) (r Q : ℕ) (price : ℝ≥0) : Prop :=
  ∀ a z, z ∈ site.obs a → ∀ i : ℕ, 1 ≤ i → i ≤ Q →
    Real.sqrt (site.amplitude^(blockExponent r)) ^ i *
      ‖iteratedFDeriv ℝ i (A a) z‖ ≤ (price:ℝ)

variable {site : Site} {chart : Room → idx}
  {part : SmoothPartitionOfUnity Room IM M (univ : Set M)}
  {N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ}
  {A : AType} {C s fee τ : ℝ} {price : ℝ≥0} {r m d Q : ℕ}

theorem fundedTailOperatorPaid_of_small {t : ℝ} (le : t ≤ (price:ℝ))
    (small : ∀ a z, z ∈ site.obs a → ∀ h : ℝ,
      0 ≤ h → h ≤ Real.sqrt (site.amplitude^(blockExponent r)) →
      ∀ i : ℕ, 1 ≤ i → i ≤ Q → h^i * ‖iteratedFDeriv ℝ i (A a) z‖ ≤ t) :
    FundedTailOperatorPaid site A r Q price :=
  fun a z hz i hi iq ↦ (small a z hz _ (Real.sqrt_nonneg _) le_rfl i hi iq).trans le

theorem FundedShapeNormalJet.false_of_paid {T : RoomTensor}
    (bad : FundedShapeNormalJet site chart part N C A T r d s fee price)
    (order : d+3 ≤ Q) (paid : FundedTailOperatorPaid site A r Q price) : False := by
  obtain ⟨a,z,hz,k,hk,_,⟨i,hi,ik,excess⟩,_,_⟩ := bad
  have unit : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have bound := paid a z hz i hi (by omega)
  exact (not_lt_of_ge ((mul_le_of_le_one_left
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg (site.amplitude^(blockExponent r))) i)
      (norm_nonneg (iteratedFDeriv ℝ i (A a) z))) unit).trans bound)) excess

/-- The same degree budget also covers the negative Gram branch. -/
theorem fundedTailEscape_order (n r m : ℕ) :
    quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3 ≤
      quarticFeedbackOrder m (nativeGridFeedbackDepth n r) := by
  rw [(quarticFeedbackBase_values m _).1]
  unfold quarticFeedbackOrder
  omega

/-- The two original residual tests, with the original observation point,
derivative order, pair of vectors and strict inequality. -/
def FundedTailKernelEscape (site : Site) (K R : idx → X → X → X → ℝ)
    (P : QuarticMeanField n M) (r m : ℕ) (τ : ℝ) (cost : NativeGridSeedCosts) : Prop :=
  (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0,
    ∃ u v : X, ((cost.meanError 0:ℝ)*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖) <
      site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖) ∨
  (¬ FundedTotalVelocity site P r m τ cost ∧
    ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2,
      ∃ u v : X, ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖) <
        site.δ^k * ‖iteratedFDeriv ℝ k (R a u v) z‖)

theorem FundedShapeEscape.kernels_of_paid
    {K : idx → X → X → X → ℝ} {P : QuarticMeanField n M} {cost : NativeGridSeedCosts}
    (bad : FundedShapeEscape C site chart part N P K r m τ cost price)
    (order : quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3 ≤ Q)
    (paid : FundedTailOperatorPaid site (fundedReturnOperator site chart part N) r Q price) :
    FundedTailKernelEscape site K
      (fundedRoomResidual site part (fun l ↦ site.chart (chart l)) N (fundedNegativeGram P))
      P r m τ cost := by
  rcases bad with kernel | motion | ⟨lost,motion | kernel⟩
  · exact Or.inl kernel
  · exact (motion.false_of_paid order paid).elim
  · have fourth : quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2 + 3 ≤ Q := by
      rw [(quarticFeedbackBase_values m _).2.2]
      exact le_trans (Nat.add_le_add_right (quarticFeedbackBase_ge m _ 0) 3) order
    exact (motion.false_of_paid fourth paid).elim
  · exact Or.inr ⟨lost,kernel⟩

#print axioms FundedShapeNormalJet.false_of_paid
#print axioms FundedShapeEscape.kernels_of_paid

/-- The charged global derivative is witnessed, without changing either
argument, in every room meeting the support at the original point. -/
def FundedTailKernelHit (site : Site)
    (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
    (K : idx → X → X → X → ℝ) (L : Room → idx → X → X → X → ℝ)
    (d : ℕ) (b : ℝ) : Prop :=
  ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d, ∃ u v : X,
    b * (‖u‖ * ‖v‖) < site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖ ∧
    (∃ l, 0 < part l ((site.chart a).symm z)) ∧
    ∀ l, (site.chart a).symm z ∈ tsupport (part l) →
      b * (‖u‖ * ‖v‖) < site.δ^k * ‖iteratedFDeriv ℝ k (L l a u v) z‖

/-- A single active room suffices for the upper bound. A surviving
kernel test holds on all active rooms, including mask boundaries. -/
theorem FundedMetricEscape.kernels_of_owner
    {g : Reference.Draft.Metric n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {B : ℝ} {cost : NativeGridSeedCosts}
    (bad : FundedMetricEscape j site r m cost chart part N g B τ price)
    (order : quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3 ≤ Q)
    (paid : ∀ l, ∀ D : NormalMeanChart S q site.reference (site.chart (chart l)) site.σ,
      D.support = (N l).support → D.stress = (N l).stress →
      ∀ a z, z ∈ site.obs a → (site.chart a).symm z ∈ tsupport (part l) →
      ∀ i : ℕ, 1 ≤ i → i ≤ Q →
        Real.sqrt (site.amplitude^(blockExponent r)) ^ i *
          ‖iteratedFDeriv ℝ i (fundedMetricOwnerPull site g a (chart l) D) z‖ ≤ (price:ℝ)) :
    ∃ D₀ : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ,
      (∀ l, (D₀ l).domain ⊆ (N l).domain ∧ (D₀ l).support = (N l).support ∧
        (D₀ l).stress = (N l).stress ∧ (D₀ l).row = (N l).row ∧ (D₀ l).frame = (N l).frame) ∧
      let W := fun l ↦ fundedMetricChart site g (chart l) (D₀ l)
      let owner := fun l ↦ site.chart (chart l)
      let K := fundedRoomResidual site part owner W
      let L := fun (T : RoomTensor) l a ↦ fundedMetricKernelPull site g a (chart l) (D₀ l) T
      ∃ means returned : Room → QuarticMeanField n M,
        let name := (Fintype.equivFin Room).symm
        let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
        let R := fundedNegativeGram P
        FundedOwnerFormula site part owner W site.demand means ∧
        FundedOwnerFormula site part owner W R returned ∧
        FundedInverseContact site part owner W j (fundedMetricFee q site.atlas g j B) cost means returned ∧
        FundedTailOperatorPaid site (fundedReturnOperator site chart part W) r Q price ∧
        (FundedTailKernelHit site part (K site.demand) (L site.demand)
          (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0)
          ((cost.meanError 0:ℝ) * site.amplitude^(9/8:ℝ)) ∨
        (¬ FundedTotalVelocity site P r m τ cost ∧
          FundedTailKernelHit site part (K R) (L R)
            (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2)
            ((cost.meanError 2:ℝ) * site.amplitude^(1/8:ℝ)))) := by
  obtain ⟨D₀,keep,means,returned,first,second,contact,shape,germs⟩ := bad
  let W := fun l ↦ fundedMetricChart site g (chart l) (D₀ l)
  let A₀ := fundedReturnOperator site chart part W
  have buy : FundedTailOperatorPaid site A₀ r Q price := by
    intro a z hz i hi iq
    obtain ⟨l,live⟩ := (germs a z hz).1
    have hit : (site.chart a).symm z ∈ tsupport (part l) := subset_tsupport _ live.ne'
    have same : iteratedFDeriv ℝ i (A₀ a) z =
        iteratedFDeriv ℝ i (fundedMetricOwnerPull site g a (chart l) (D₀ l)) z :=
      ((germs a z hz).2 l hit).1.2 i
    rw [same]
    exact paid l (D₀ l) (keep l).2.1 (keep l).2.2.1 a z hz hit i hi iq
  refine ⟨D₀,keep,means,returned,first,second,contact,buy,?_⟩
  let K := fundedRoomResidual site part (fun l ↦ site.chart (chart l)) W
  let L := fun (T : RoomTensor) l a ↦ fundedMetricKernelPull site g a (chart l) (D₀ l) T
  have localize (T : RoomTensor) (d : ℕ) (b : ℝ)
      (high : ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d, ∃ u v : X,
        b * (‖u‖ * ‖v‖) < site.δ^k * ‖iteratedFDeriv ℝ k (K T a u v) z‖) :
      FundedTailKernelHit site part (K T) (L T) d b := by
    obtain ⟨a,z,hz,k,hk,u,v,test⟩ := high
    refine ⟨a,z,hz,k,hk,u,v,test,(germs a z hz).1,?_⟩
    intro l hit
    have same : iteratedFDeriv ℝ k (K T a u v) z = iteratedFDeriv ℝ k (L T l a u v) z :=
      (((germs a z hz).2 l hit).2 T u v).2 k
    rw [← same]
    exact test
  rcases shape.kernels_of_paid order buy with kernel | ⟨lost,kernel⟩
  · exact Or.inl (localize site.demand _ _ kernel)
  · exact Or.inr ⟨lost,localize _ _ _ kernel⟩

#print axioms FundedMetricEscape.kernels_of_owner
end FundedTailEscape
end CriticalEmbedding.Convergence
end
