import CriticalEmbedding.Feedback.SignedColumnScale

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

section FreshAggregateMotion
open GlobalEmbedding.Upgrade Installation.PolarGap Installation.NativeAccelerationJets
variable {site : Site} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
  {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
    (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)
open GlobalEmbedding.Paper.SymmetricSquareNorms

set_option maxHeartbeats 9600000 in
/-- Pay the normal field of one global signed target, not a sum of
pointwise changes of packet columns. This incurs neither a mesh count nor
an active-sheet count. -/
theorem ReachedGaussianPartition.registered_fresh_aggregate_motion
    (p N : ℕ) (d w : Pos) (one : (d:ℝ) ≤ 1) (wide : site.δ ≤ d)
    (bumps : E₀.PhysicalBumps R w)
    (P : Fin (p+1) → ↥E₀.labels → QuarticMeanField n M)
    (supp : ∀ j i, tsupport (P j i).field ⊆ tsupport (E₀.amplitude R i))
    (A K : Fin (p+1) → ℝ) (nnA : ∀ j, 0 ≤ A j) (nnK : ∀ j, 0 ≤ K j)
    (native : ∀ j i, (∀ y ∈ (E₀.equation R i).domain,
        ‖(P j i).field ((site.chart (owner i.val)).symm y)‖ ≤ A j / (d:ℝ)^j.val) ∧
      ForcingJet (N+2) d (E₀.equation R i).domain (E₀.equation R i).domain
        (fderiv ℝ ((P j i).field ∘ ((site.chart (owner i.val)).symm : X → M)))
        (K j / (d:ℝ)^(j.val+1))) :
    let V := fun j => finiteNormalMean Finset.univ (P j)
    let normal := finiteNormalMean Finset.univ
      (fun j : Fin (p+1) => registeredSignedMeanScale ((d:ℝ)^j.val) (V j))
    let value := (physicalMaterialOverlap (n:=n) M L:ℝ) * ∑ j, A j
    let speed := ((physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site (N+2):ℝ) /
      (d:ℝ)) * ∑ j, K j
    ∀ o z, z ∈ site.obs o →
      meanObservationPrice (normal.field ∘ ((site.chart o).symm : X → M)) z N site.δ ≤
        max value (((N+3:ℕ):ℝ)*speed) := by
  classical
  intro V normal value speed o z hz
  let e := site.chart o
  have position : ‖normal.field (e.symm z)‖ ≤ value := by
    let fee := fun j : Fin (p+1) => A j / (d:ℝ)^j.val
    have bound := E₀.registered_fourth_signed_position R P (fun j => (d:ℝ)^j.val)
      fee w bumps supp (fun j => div_nonneg (nnA j) (pow_nonneg d.property.le _))
      (fun j i => (native j i).1) (e.symm z)
    have same : (∑ j : Fin (p+1), |(d:ℝ)^j.val| * fee j) = ∑ j, A j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_of_pos (pow_pos d.property _)]
      dsimp only [fee]
      field_simp [d.property.ne'] <;> ring
    rw [same] at bound
    exact bound
  have velocity (t : ℕ) (ht : t ≤ N+2) :
      (d:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) (normal.field ∘ (e.symm : X → M)) z‖ ≤ speed := by
    have eq := signedNormalJets (site:=site) V (fun j => (d:ℝ)^j.val) o z hz t
    change iteratedFDeriv ℝ (t+1) (normal.field ∘ (e.symm : X → M)) z = _ at eq
    rw [eq]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg d.property.le t)).trans
    dsimp only [speed]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have unit := E₀.placed_observed_grade R (N+2) d w one bumps (P j) (K j/(d:ℝ)^(j.val+1))
      (div_nonneg (nnK j) (pow_nonneg d.property.le _)) (supp j)
      (fun i => (native j i).2) o z hz t ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos d.property _),mul_left_comm]
    refine (mul_le_mul_of_nonneg_left unit (pow_nonneg d.property.le j.val)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by field_simp [d.property.ne'] <;> ring)
  apply max_le_max position
  calc
    _ ≤ ∑ _ : Fin (N+3), speed := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_iteratedFDeriv_fderiv]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.rpow_nonneg site.positive.le _) wide _) (norm_nonneg _)).trans
        (velocity i.val (by omega))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

#print axioms ReachedGaussianPartition.registered_fresh_aggregate_motion

set_option maxHeartbeats 13000000 in
/-- With the germs produced by the intrinsic triangle, the only native
inputs are the scaled target and local primary jets. The exponent loss
is exactly one inverse packet width, independently of the order. -/
theorem ReachedGaussianTarget.registered_fresh_motion_of_rows
    (T : ReachedGaussianTarget R E₀) (order p N : ℕ) (d w : Pos)
    (one : (d:ℝ) ≤ 1) (wide : site.δ ≤ d) (within : (d:ℝ) ≤ w)
    (bumps : E₀.PhysicalBumps R w)
    (P : Fin (p+1) → ↥E₀.labels → QuarticMeanField n M)
    (supp : ∀ j i, tsupport (P j i).field ⊆ tsupport (E₀.amplitude R i))
    (germs : ∀ j, E₀.PlacedMaterialGerms R order 1 0
      (T.registeredSignedStage R E₀ order j.val).tensorField (P j))
    (B K : ℝ) (nonneg : 0 ≤ K)
    (row : ∀ i : ↥E₀.labels,
      WeightedJetBound (N+2+1) d (R i.val).active (R i.val).normal.row B)
    (frame : ∀ i : ↥E₀.labels,
      WeightedJetBound (N+2+1) d (R i.val).active (R i.val).normal.frame 2)
    (full : ∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).active,
      FullMetricRowJetPrice metric 0 K ((R i.val).normal.row z))
    (Dₜ Dₙ : Fin (p+1) → ℝ)
    (target : ∀ (j : Fin (p+1)) (i : ↥E₀.labels),
      WeightedJetBound (N+2+1) d (E₀.equation R i).domain (fun z => (d:ℝ)^j.val •
        (T.registeredSignedStage R E₀ order j.val).chartRead i z) (Dₜ j))
    (primary : ∀ (j : Fin (p+1)) (i : ↥E₀.labels),
      WeightedJetBound (N+2+1) d (E₀.equation R i).domain (fun z => (d:ℝ)^j.val •
        (T.registeredSignedStage R E₀ order j.val).localPrimary R E₀ order 1 0 0 i z) (Dₙ j)) :
    let J := N+2
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let force := fun j => (2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ j+‖integerFeedbackStressRead tensor‖*Dₙ j
    let val := fun j => |K * force j|
    let vel := fun j => |originalMeanGeometryFee (h:=h) tensor J B 2 K * force j|
    let overlap := (physicalMaterialOverlap (n:=n) M L:ℝ)
    let price := max (overlap * ∑ j, val j)
      (((N+3:ℕ):ℝ)*((overlap * (normalMeanChartPrice site J:ℝ) / (d:ℝ)) * ∑ j, vel j))
    let normal := finiteNormalMean Finset.univ (fun j : Fin (p+1) =>
      registeredSignedMeanScale ((d:ℝ)^j.val) (finiteNormalMean Finset.univ (P j)))
    ∀ o z, z ∈ site.obs o →
      meanObservationPrice (normal.field ∘ ((site.chart o).symm : X → M)) z N site.δ ≤ price := by
  intro J amp force val vel overlap price normal
  refine E₀.registered_fresh_aggregate_motion R p N d w one wide bumps P supp
    val vel (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) ?_
  intro j i
  have estimate := (T.registeredSignedStage R E₀ order j.val).registered_signed_native
    R E₀ order p J (P j) (germs j) i j d w within bumps site.smallScale B K (Dₜ j) (Dₙ j)
    nonneg (row i) (frame i) (full i) (target j i) (primary j i)
  constructor
  · intro y hy
    exact (estimate.1 y hy).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg d.property.le _))
  · apply estimate.2.increase
    apply div_le_div_of_nonneg_right _ (pow_nonneg d.property.le _)
    dsimp only [vel,force,originalMeanGeometryFee]
    rw [← mul_assoc]
    exact le_abs_self _

#print axioms ReachedGaussianTarget.registered_fresh_motion_of_rows

/-- Absorb the two aggregate fees before choosing the amplitude, allowing
the position sum to grow as δ^(-9/2) and the native speed sum as δ^(-4).
There is no loss in the number of sampled sites or signed sheets. -/
theorem exists_fresh_aggregate_motion_payment (N : ℕ) (overlap chart : ℝ≥0)
    (A₀ K₀ : ℝ) :
    ∃ threshold > (0:ℝ), ∀ a > (0:ℝ), a ≤ threshold →
    ∀ δ > (0:ℝ), ∀ (C : ℝ≥0), C ≤ chart → ∀ A K : ℝ, 0 ≤ K →
      A ≤ δ^(-9/2:ℝ)*A₀ → K ≤ δ^(-4:ℝ)*K₀ →
      max ((overlap:ℝ)*A)
        (((N+3:ℕ):ℝ)*(((overlap:ℝ)*(C:ℝ)/Real.sqrt δ)*K)) ≤
      3*a^(-(1/40:ℝ))*δ^(-9/2:ℝ) := by
  let t := ((N+3:ℕ):ℝ)
  let B := max ((overlap:ℝ)*|A₀|) (t*(overlap:ℝ)*(chart:ℝ)*|K₀|)
  have bn : 0 ≤ B := (mul_nonneg overlap.2 (abs_nonneg A₀)).trans (le_max_left _ _)
  have cut := fixedSourceThreshold_spec bn (by norm_num : (0:ℝ)<1/40) (by norm_num : (0:ℝ)<1)
  refine ⟨fixedSourceThreshold B (1/40) 1,cut.1,?_⟩
  intro a ha entry δ hδ C cc A K kn av kv
  have raw := cut.2.2 a 1 ha entry one_pos le_rfl 1 le_rfl B bn le_rfl
  have paid : B ≤ a^(-(1/40:ℝ)) := by
    rw [Real.rpow_neg ha.le,← one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos ha _)).mpr
    simpa only [one_mul,mul_one,pow_one,mul_comm] using raw
  have prepaid : B ≤ 3*a^(-(1/40:ℝ)) :=
    paid.trans (le_mul_of_one_le_left (Real.rpow_nonneg ha.le _) (by norm_num))
  have divide : δ^(-4:ℝ)/Real.sqrt δ = δ^(-9/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg hδ.le,← Real.rpow_add hδ]
    norm_num
  refine le_trans (max_le ?_ ?_)
    (mul_le_mul_of_nonneg_right prepaid (Real.rpow_nonneg hδ.le _))
  · have av' := av.trans (mul_le_mul_of_nonneg_left (le_abs_self A₀) (Real.rpow_nonneg hδ.le _))
    exact (mul_le_mul_of_nonneg_left av' overlap.2).trans
      ((le_of_eq (show (overlap:ℝ)*(δ^(-9/2:ℝ)*|A₀|) = ((overlap:ℝ)*|A₀|)*δ^(-9/2:ℝ) by ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)))
  · have kv' := kv.trans (mul_le_mul_of_nonneg_left (le_abs_self K₀) (Real.rpow_nonneg hδ.le _))
    have c : (overlap:ℝ)*(C:ℝ)/Real.sqrt δ ≤ (overlap:ℝ)*(chart:ℝ)/Real.sqrt δ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cc overlap.2) (Real.sqrt_nonneg _)
    have product := mul_le_mul c kv' kn
      (div_nonneg (mul_nonneg overlap.2 chart.2) (Real.sqrt_nonneg _))
    calc
      _ ≤ t*(((overlap:ℝ)*(chart:ℝ)/Real.sqrt δ)*(δ^(-4:ℝ)*|K₀|)) :=
        mul_le_mul_of_nonneg_left product (Nat.cast_nonneg _)
      _ = (t*(overlap:ℝ)*(chart:ℝ)*|K₀|) * (δ^(-4:ℝ)/Real.sqrt δ) := by ring
      _ ≤ _ := by
        rw [divide]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)

#print axioms exists_fresh_aggregate_motion_payment

end FreshAggregateMotion
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
