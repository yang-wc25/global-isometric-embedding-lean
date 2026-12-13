import CriticalEmbedding.Feedback.RadialReconstruction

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

private theorem registered_first_mean_sum {p : ℕ} (q : Fin (p+1) → ℝ)
    (K T : ℝ) {G : ℝ} {w d : ℝ} (wp : 0 < w) (w1 : w ≤ 1)
    (hd : 0 ≤ d) (dw : d ≤ w) {O V m : ℝ} (o : 0 ≤ O) (v : 0 ≤ V) (mc : 0 ≤ m)
    {price : ℝ}
    (paid : price ≤ max (O * ∑ j : Fin (p+1), (d/w)^j.val * |K*q j|)
      (m * ((O*V/w) * ∑ j : Fin (p+1), (d/w)^j.val * |G*(T*q j)|))) :
    price ≤ max (O * ∑ j, |K*q j|) (m * ((O*V) * ∑ j, |G*T*q j|)) / w := by
  have shrink (P : Fin (p+1) → ℝ) :
      (∑ j : Fin (p+1), (d/w)^j.val * |P j|) ≤ ∑ j, |P j| :=
    Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (div_nonneg hd wp.le) ((div_le_one wp).mpr dw))
  apply paid.trans
  apply max_le
  · apply (le_div_iff₀ wp).mpr
    apply le_trans _ (le_max_left _ _)
    have reduced := mul_le_mul_of_nonneg_left (shrink (fun j ↦ K*q j)) o
    exact (mul_le_mul_of_nonneg_right reduced wp.le).trans
      (mul_le_of_le_one_right (mul_nonneg o (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) w1)
  · apply (le_div_iff₀ wp).mpr
    apply le_trans _ (le_max_right _ _)
    simp_rw [← mul_assoc G T]
    have reduced := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (shrink (fun j ↦ G*T*q j)) (div_nonneg (mul_nonneg o v) wp.le)) mc
    apply (mul_le_mul_of_nonneg_right reduced wp.le).trans_eq
    rw [mul_assoc m, mul_right_comm _ _ w, div_mul_cancel₀ _ wp.ne']

/-- At the first mean the exact admissible width still appears on the
right of the scalar test. This lets a small observation radius buy the
movement even when the nominal fee exceeds the unit-width quote. -/
theorem registered_first_mean_paid_exact {h δ w C : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (wp : 0 < w) (A₀ : ℝ)
    (gate : C*h^(1/40:ℝ)*δ^(3/2:ℝ) ≤ A₀*w) :
    (Real.sqrt h)^2 * (C/w) ≤ A₀ * (h^((1+1:ℝ)/2-1/40) * δ^(-3*(1:ℝ)/2)) := by
  have reduce : C*h^(1/40:ℝ) ≤ A₀*w*δ^(-(3/2:ℝ)) := by
    rw [Real.rpow_neg dp.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos dp _)).mpr gate
  rw [Real.sq_sqrt hp.le, ← mul_div_assoc]
  apply (div_le_iff₀ wp).mpr
  have split : h^(1/40:ℝ)*h^((1+1:ℝ)/2-1/40) = h := by
    rw [← Real.rpow_add hp, show (1/40:ℝ)+((1+1:ℝ)/2-1/40)=1 by norm_num, Real.rpow_one]
  calc
    h*C = C*h^(1/40:ℝ)*h^((1+1:ℝ)/2-1/40) := by rw [mul_assoc,split,mul_comm]
    _ ≤ (A₀*w*δ^(-(3/2:ℝ)))*h^((1+1:ℝ)/2-1/40) :=
      mul_le_mul_of_nonneg_right reduce (Real.rpow_pos_of_pos hp _).le
    _ = _ := by rw [show (-3*(1:ℝ)/2) = -(3/2:ℝ) by norm_num]; ring

theorem registered_first_mean_paid {h δ w C : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (dw : δ ≤ w) (one : w ≤ 1)
    (A₀ : ℝ≥0) (gate : C*h^(1/40:ℝ) ≤ (A₀:ℝ)) :
    (Real.sqrt h)^2 * (C/w) ≤ (A₀:ℝ) * (h^((1+1:ℝ)/2-1/40) * δ^(-3*(1:ℝ)/2)) := by
  have small : δ^(3/2:ℝ) ≤ w :=
    (Real.rpow_le_rpow_of_exponent_ge dp (dw.trans one)
      (show (1:ℝ) ≤ 3/2 by norm_num)).trans ((Real.rpow_one δ).le.trans dw)
  exact registered_first_mean_paid_exact hp dp (dp.trans_le dw) A₀
    ((mul_le_mul_of_nonneg_right gate (Real.rpow_pos_of_pos dp _).le).trans
      (mul_le_mul_of_nonneg_left small A₀.property))

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

/-- This price depends only on the original atlas, windows, observation
grade and the purchased material constants. It precedes the state,
the partition, the Gaussian order and the choice of physical band. -/
def registeredFirstMeanPrice (h : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (p N count : ℕ) (rate value mass joint : ℝ) (positive : 0 < rate)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ) : ℝ :=
  let J := N+2
  let A := materialNativeAmplitudePrice atlas geometry (J+1+1)
  let V := nativeMaterialCoefficientPrice n count (J+1) 0 A mass joint rate value positive
  let q := fun j : Fin (p+1) ↦ (2:ℝ)^(J+1)*(2^(J+1)*A*A)*(fee j.val).1 +
    ‖integerFeedbackStressRead tensor‖*((1+mass*|(fee j.val).2|)*V)
  let O : ℝ := physicalMaterialOverlap (n:=n) M L
  let trans : ℝ := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside J) J
  let geom := originalMeanGeometryFee (h:=h) tensor J B 2 K
  max (O * ∑ j, |K*q j|) (((N+3:ℕ):ℝ) * ((O*trans) * ∑ j, |geom*q j|))

/-- The purchased inverse, row and frame all concern the same rooms.
The field being estimated is the actual triangular mean on this partition. -/
theorem ReachedGaussianPartition.registered_first_mean_bound
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order p N J : ℕ) (enough : N+p+5 ≤ J)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K) :
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstMeanPrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    Real.sqrt site.δ ≤ (w:ℝ) → ∀ d : ℝ, 0 ≤ d → d ≤ (w:ℝ) →
    ∀ a z, z ∈ site.obs a →
      meanObservationPrice ((E₀.triangleMean R order p scalar d).field ∘
        ((site.chart a).symm : CriticalEmbedding.E n → M)) z N site.δ ≤ C / (w:ℝ) := by
  intro w C rooms targets fine d hd dw a z hz
  have one : (w:ℝ) ≤ 1 := bumps.choose_spec.1
  have w2 : (w:ℝ) ≤ 2*t := by
    change t/128 ≤ 2*t
    linarith only [hw]
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have δw : site.δ ≤ (w:ℝ) := by
    calc
      site.δ = (Real.sqrt site.δ)^2 := (Real.sq_sqrt dp.le).symm
      _ ≤ (w:ℝ)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) fine _
      _ ≤ (w:ℝ) := by rw [pow_two]; exact mul_le_of_le_one_right w.property.le one
  let x₀ := (site.chart a).symm z
  have hK : 0 ≤ K := (norm_nonneg _).trans ((rows x₀).section_at
    ((R x₀).subset (Metric.mem_ball_self (R x₀).positive))).2
  have rank : N+2+1 ≤ J := by omega
  have shape (i : ↥E₀.labels) :
      WeightedJetBound (N+2+1) w (R i.val).active (R i.val).normal.row B ∧
      WeightedJetBound (N+2+1) w (R i.val).active (R i.val).normal.frame 2 ∧
      (∀ y ∈ (R i.val).active, FullMetricRowJetPrice metric 0 K ((R i.val).normal.row y)) := by
    obtain ⟨row,_,frame⟩ := (rows i.val).2 w w2 (R i.val).active (R i.val).subset
    refine ⟨⟨row.1,fun k hk ↦ row.2 k (hk.trans rank)⟩,
      ⟨frame.1,fun k hk ↦ frame.2 k (hk.trans rank)⟩,?_⟩
    intro y hy
    obtain ⟨onto,right,bound,jets⟩ := (rows i.val).1 y ((R i.val).subset hy)
    exact ⟨onto,right,bound,fun k hk ↦ jets k (hk.trans (Nat.zero_le _))⟩
  have obs := E₀.triangleMean_observation_from_paid_sources R order p (N+2) J
    (by omega) scalar w one bumps site.smallScale count (fun i ↦ counts i.val)
    (fun i ↦ (rooms i.val).1) rate value mass joint positive (fun i ↦ (rooms i.val).2.1)
    mpos B K hK fee shape (fun i ↦ (rooms i.val).2.2.1.1) (fun i ↦ (rooms i.val).2.2.1.2)
    (fun i ↦ (rooms i.val).2.2.2) targets d hd a z hz
  let A := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+2+1+1)
  let V := nativeMaterialCoefficientPrice n count (N+2+1) 0 A mass joint rate value positive
  let q := fun j : Fin (p+1) ↦ (2:ℝ)^(N+2+1)*(2^(N+2+1)*A*A)*(fee j.val).1 +
    ‖integerFeedbackStressRead tensor‖*((1+mass*|(fee j.val).2|)*V)
  have result := registered_first_mean_sum (p:=p) q K ‖normalMeanStressReader tensor‖
    w.property one hd dw (Nat.cast_nonneg (physicalMaterialOverlap (n:=n) M L))
    (normalMeanChartPrice site (N+2)).property (Nat.cast_nonneg (N+3))
    (obs.2 N le_rfl site.δ dp.le δw)
  exact result

/-- This is the exact first paid-position inequality on the installed
chart. The same constant rate can be used for every observation point. -/
theorem OriginalChargedRowReturnAt.registered_first_paidPosition
    {k : ℕ} {par : PhysicalFeedbackParameters n k} {det : {t:ℝ // 0<t}}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    (row : OriginalChargedRowReturnAt par det site.amplitude)
    (exponent : site.exponent = blockExponent k + 2*par.β)
    (raw : NativeGridSeedCosts) (C : ℝ)
    (gate : C * site.amplitude^(1/40:ℝ) ≤ (raw.meanMovement (0:Fin 2).castSucc:ℝ)) :
    let i := (0:Fin 2).castSucc
    let t := (1+32:ℝ)*site.amplitude^(blockExponent k/2-par.β-(blockExponent k/640-par.β))
    (Real.sqrt site.amplitude)^(i.succ.val+1) * (C/(t/128)) ≤
      (raw.meanMovement i:ℝ) *
        (site.amplitude^(((i.succ.val:ℝ)+1)/2-1/40) * site.δ^(-3*(i.succ.val:ℝ)/2)) := by
  intro i t
  have one : t/128 ≤ 1 := row.registered_width.2.2.1
  have fine : Real.sqrt site.δ ≤ t/128 := (row.registered_width.2.2.2 site.exponent (.inr exponent)).1
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have fit : site.δ ≤ t/128 := by
    rw [← Real.sq_sqrt dp.le, pow_two]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (fine.trans one)).trans fine
  rw [show i.succ.val = 1 by rfl, Nat.cast_one]
  exact registered_first_mean_paid site.positive dp fit one (raw.meanMovement i) gate

/-- Any larger early movement quote covers the first mean at every
positive stage amplitude at most one. -/
theorem registered_first_mean_gate {C h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    {price : ℝ≥0} (cover : C.toNNReal ≤ price) : C*h^(1/40:ℝ) ≤ (price:ℝ) := by
  have bound : C ≤ (price:ℝ) := (Real.le_coe_toNNReal C).trans (show (C.toNNReal:ℝ) ≤ price from cover)
  exact (mul_le_mul_of_nonneg_right bound (Real.rpow_pos_of_pos hp _).le).trans
    (mul_le_of_le_one_right price.property (Real.rpow_le_one hp.le small (by norm_num)))

#print axioms OriginalChargedRowReturnAt.registered_first_paidPosition
#print axioms registered_first_mean_gate

#print axioms registered_first_mean_paid_exact
#print axioms registered_first_mean_paid
#print axioms ReachedGaussianPartition.registered_first_mean_bound

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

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

private theorem registered_first_weighted_shrink {n J «D» : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set (CriticalEmbedding.E n)}
    {v w : {s : ℝ // 0 < s}} (width : (v:ℝ) ≤ w) (rank : J ≤ «D»)
    (j : ℕ) (f : CriticalEmbedding.E n → V) (smooth : ContDiff ℝ ∞ f)
    {P : ℝ} (paid : WeightedJetBound «D» w O (fun z ↦ (w:ℝ)^j • f z) P) :
    WeightedJetBound J v O (fun z ↦ (v:ℝ)^j • f z) P ∧
    WeightedJetBound J v O f (P/(v:ℝ)^j) := by
  have wp := pow_pos w.property j
  have vp := pow_pos v.property j
  have shrink : WeightedJetBound J v O (fun z ↦ (v:ℝ)^j • f z) P := by
    refine ⟨paid.1,?_⟩
    intro k hk z hz
    have original := paid.2 k (hk.trans rank) z hz
    have reg : ContDiffAt ℝ k f z := smooth.contDiffAt.of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs,abs_of_pos wp] at original
    rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs,abs_of_pos vp]
    exact (mul_le_mul (pow_le_pow_left₀ v.property.le width k)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le width j) (norm_nonneg _))
      (mul_nonneg vp.le (norm_nonneg _)) (pow_nonneg w.property.le k)).trans original
  refine ⟨shrink,div_nonneg paid.1 vp.le,?_⟩
  intro k hk z hz
  have scaled := shrink.2 k hk z hz
  rw [iteratedFDeriv_const_smul_apply' (smooth.contDiffAt.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos vp] at scaled
  apply (le_div_iff₀ vp).mpr
  simpa only [mul_comm,mul_left_comm,mul_assoc] using scaled

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

/-- The coefficient of the first mean that the later receivers read.
The observation amplitude and the selected partition do not enter. -/
def registeredFirstSourcePrice (h : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (p N count : ℕ) (rate value mass joint : ℝ) (positive : 0 < rate)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ) : ℝ :=
  let J := N+2
  let A := materialNativeAmplitudePrice atlas geometry (J+2)
  let V := nativeMaterialCoefficientPrice n count (J+1) 0 A mass joint rate value positive
  let Q := fun j : Fin (p+1) ↦ (2:ℝ)^(J+1)*(2^(J+1)*A*A)*(fee j.val).1 +
    ‖integerFeedbackStressRead tensor‖*((1+mass*|(fee j.val).2|)*V)
  let O : ℝ := physicalMaterialOverlap (n:=n) M L
  let trans : ℝ := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside J) J
  let geom := originalMeanGeometryFee (h:=h) tensor J B 2 |K|
  O * trans * ∑ j, |geom * Q j|

/-- Rebuild all the normal summands at the coarse radius using the
row estimates and the very same fine-band target and density tables. -/
theorem ReachedGaussianPartition.registered_first_mean_sources
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (stage m order p J : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (coarse : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (exp : blockExponent stage ≤ site.exponent) (loss : (raw.mean 0).loss = 0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstSourcePrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    N+p+5 ≤ J → C ≤ ((raw.mean 0).coefficient:ℝ) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    let d := Real.sqrt site.δ
    let I₁ := Fin (p+1) × ↥E₀.labels
    let enum : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
    let means := fun a : Fin (Fintype.card I₁) ↦
      let P := E₀.triangleFields R order p scalar (enum a).1 (enum a).2
      let gain := d^(enum a).1.val
      (⟨gain • P.field,P.smooth.const_smul gain⟩ : QuarticMeanField n M)
    Nonempty (SpatialNormalMeanSources (q:=q) tensor dual basis site phase wave stage m rates raw
      (0:Fin 2).castSucc (Fintype.card I₁) means 0) := by
  intro N w C enough bought rooms targets d I₁ enum means
  let v : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  have vw : (v:ℝ) ≤ w := coarse
  have v1 : (v:ℝ) ≤ 1 := vw.trans bumps.choose_spec.1
  have fit : d ≤ v := Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small exp)
  have small : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have v2 : (v:ℝ) ≤ 2*t := vw.trans (show t/128 ≤ 2*t by linarith only [hw])
  let D₀ := N+2
  let A := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (D₀+2)
  let V := nativeMaterialCoefficientPrice n count (D₀+1) 0 A mass joint rate value positive
  let TF := fun j : Fin (p+1) ↦ (fee j.val).1
  let PF := fun j : Fin (p+1) ↦ (1+mass*|(fee j.val).2|)*V
  let cost := fun j : Fin (p+1) ↦ |originalMeanGeometryFee (h:=h) tensor D₀ B 2 (abs K) *
    ((2:ℝ)^(D₀+1)*(2^(D₀+1)*A*A)*TF j + ‖integerFeedbackStressRead tensor‖*PF j)|
  have rank : D₀+1 ≤ J := by dsimp only [D₀]; omega
  have high (j : Fin (p+1)) : D₀+1 ≤ J-j.val := by
    have hj := j.isLt
    dsimp only [D₀]
    omega
  have geometry (i : ↥E₀.labels) := (rows i.val).2 v v2 (R i.val).active (R i.val).subset
  refine E₀.triangle_normal_sources_of_material_prices (q:=q) R dual basis phase wave
    stage m order p 0 scalar rates raw w bumps site.smallScale B 2 |K| (abs_nonneg _)
    TF PF cost (fun _ ↦ abs_nonneg _) vw fit small loss ?_ ?_ ?_ ?_ ?_ ?_ bought
  · intro i
    exact ⟨(geometry i).1.1,fun k hk ↦ (geometry i).1.2 k (hk.trans rank)⟩
  · intro i
    exact ⟨(geometry i).2.2.1,fun k hk ↦ (geometry i).2.2.2 k (hk.trans rank)⟩
  · intro i z hz
    have met : (E₀.equation R i).metric z = metric := congrFun (R i.val).metric_eq z
    rw [met]
    obtain ⟨onto,right,bound,jets⟩ := (rows i.val).1 z ((R i.val).subset hz)
    exact ⟨onto,right,bound.trans (le_abs_self _),fun k hk ↦
      (jets k (hk.trans (Nat.zero_le _))).trans (le_abs_self _)⟩
  · intro j i
    have hj : j.val ≤ J := by have hj := j.isLt; omega
    let T := E₀.sharedTargets R order scalar j.val
    exact (registered_first_weighted_shrink vw (high j) j.val (T.chartRead i) (T.smooth i)
      (targets j.val hj i).1).1
  · intro j i
    have hj : j.val ≤ J := by have hj := j.isLt; omega
    let T := E₀.sharedTargets R order scalar j.val
    have density (a : Fin (R i.val).packet.count) :
        WeightedJetBound (D₀+1) v (E₀.equation R i).domain
          (T.densityRead R E₀ order j.val scalar i a) (|(fee j.val).2| / (v:ℝ)^j.val) := by
      have paid := (targets j.val hj i).2 a
      have unscaled := (registered_first_weighted_shrink vw (high j) j.val
        (T.densityRead R E₀ order j.val scalar i a)
        (T.densityRead_spec R E₀ order j.val scalar i a).1 paid).2
      exact ⟨div_nonneg (abs_nonneg _) (pow_nonneg v.property.le _),fun k hk y hy ↦
        (unscaled.2 k hk y hy).trans (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg v.property.le _))⟩
    have jointPrice : ∀ Z ⊆ (R i.val).packet.window,
        (R i.val).packet.JointCoefficientPrice (D₀+1+0) v Z joint := by
      intro Z hZ a count₀ field same ix
      have old := (rooms i.val).2.2.2 Z hZ a count₀ field same ix
      exact ⟨old.1,fun k hk y hy ↦
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le vw k) (norm_nonneg _)).trans
          (old.2 k (hk.trans rank) y hy)⟩
    exact T.normalized_native_tensor R E₀ order j.val 0 scalar i count (counts i.val)
      (rooms i.val).1 rate value positive (rooms i.val).2.1 (D₀+1) w v vw v1 bumps site.smallScale
      mass |(fee j.val).2| joint mpos (abs_nonneg _) (rooms i.val).2.2.1.1 (rooms i.val).2.2.1.2
      density jointPrice
  · intro A₀ j i
    have stress : (E₀.equation R i).stress = tensor := (R i.val).tensor_eq
    rw [stress]
    exact le_abs_self _

#print axioms registeredFirstSourcePrice
#print axioms ReachedGaussianPartition.registered_first_mean_sources

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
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

/-- The frozen fine-band comparison supplies the two error terms on
these same atoms. The normal summands and their later receiver jets
are obtained from the purchased room and coefficient tables. -/
theorem ReachedGaussianPartition.registered_first_mean_data
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (stage m order p J : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (coarse : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (exp : blockExponent stage ≤ site.exponent) (loss : (raw.mean 0).loss = 0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstSourcePrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    N+p+5 ≤ J → C ≤ ((raw.mean 0).coefficient:ℝ) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    ∀ (chart : L → M),
    (∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)) →
    (∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i)) →
    ∀ (par : PhysicalFeedbackParameters n stage)
      (fine : site.exponent = blockExponent stage + 2*par.β)
      (step : {s : ℝ // 0 < s})
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀) (eps : ℝ),
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let params := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis site.atlas win stage m rates raw
    site.exponent = blockExponent stage + 2*params.β →
    ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 →
    2*eps+eps ≤ (raw.meanError 0:ℝ) →
    let band : site.exponent = blockExponent stage ∨ site.exponent = blockExponent stage+2*par.β :=
      Or.inr fine
    let d := Real.sqrt site.δ
    let prim := fun i ↦ E₀.chargedGridPrimary R order p scalar par band i d step
    (∀ o : L, let ob := site.chart o
      let physical := fun z ↦ ∑ i : ↥E₀.labels,
        chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
      let sampled := fun z ↦ ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let leading := chartTensorField ob site.demand.val - chartTensorField ob
        (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference
          (E₀.triangleMean R order p scalar d).field)
      ∀ z ∈ site.obs o, ∀ k ≤ N, ∀ u v : CriticalEmbedding.E n,
        Nonempty (QuarticComponentJet (fun y ↦ (physical y-sampled y) u v) z k site.δ
          ((2*eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y ↦ (leading y-physical y) u v) z k site.δ
          ((eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀ waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin (atoms j.1 j.2).count) → ℝ,
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates raw
      U U U (0:Fin 2).castSucc) := by
  intro N w C enough bought rooms targets chart charted cover par fine step atoms eps win params
    width movement budget band d prim components waves U
  have inside (o : L) : site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart charted cover o
  obtain ⟨source⟩ := E₀.registered_first_mean_sources (q:=q) R dual basis phase wave
    stage m order p J rates raw scalar t hw bumps count counts rate value mass joint positive mpos
    B K fee rows coarse exp loss enough bought rooms targets
  refine E₀.charged_grid_sitewise_mean_data_by_room_at_grade (q:=q) R dual basis phase wave
    stage m order p N scalar rates raw par band step atoms (2*eps) eps width loss movement
    le_rfl budget inside source ?_ waves
  intro o ob physical sampled leading z hz _ k hk u v
  exact components o z hz k hk u v

#print axioms ReachedGaussianPartition.registered_first_mean_data

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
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

/-- The same angular table supplies the registered carrier, the full
first-mean data and both bands of later observations. The grid parameters
agree with the early calibrated choice before any late price is read. -/
theorem ReachedGaussianPartition.registered_first_receivers
    {Test : Type*} [Fintype Test]
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (stage m order p J angles : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0<s})
    (meanPosition meanVelocity : ℝ≥0)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value capMass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ capMass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (coarse : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (loss : (costs.mean 0).loss = 0) (eps : ℝ) (budget : 2*eps+eps ≤ (costs.meanError 0:ℝ)) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let pre := registeredFirstSourcePrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value capMass joint positive B K fee
    N+p+5 ≤ J →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ capMass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ capMass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    ∀ (chart : L → M),
    (∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)) →
    (∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i)) →
    let μcap : ℝ≥0 := ⟨capMass,zero_le_one.trans mpos⟩
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((μcap:ℝ)*physicalDensityPolynomialFee p 0 fee),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let meanSource := pre.toNNReal
    let purchased := originalFirstMeanSeedCosts costs N meanSource meanPosition meanVelocity
    let raw := calibratedSpatialMomentGaussianSeedCosts purchased site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*count) angles dimension exponent mass intensity tariff.toNNReal value.toNNReal
    let start := calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) tensor dual basis m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    actual=fixed ∧ ∀fine:site.exponent=blockExponent stage+2*fixed.β,
    let band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*fixed.β:=Or.inr fine
    let d:{t:ℝ//0<t}:=⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ i a, E₀.admitsBand R order fixed site.exponent site.amplitude i a) →
    ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
    ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
      (∀i l,(atoms i l).count≤angles) →
      let prim:=fun i=>E₀.chargedGridPrimary R order p scalar fixed band i d step
      (∀o:L,let ob:=site.chart o
        let physical:=fun z=>∑i:↥E₀.labels,
          chartTensorField ob (E₀.integratedRoomTensor R order p scalar fixed band i d).val z
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
        let leading:=chartTensorField ob site.demand.val-chartTensorField ob
          (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
        ∀z∈site.obs o,∀k≤N,∀u v:CriticalEmbedding.E n,
          Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
            ((2*eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
          Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
            ((eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
      ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave:=chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=((n:ℝ≥0)*2)*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            (cover.loss:ℝ)≤(raw.primaryCount.loss:ℝ)*(fixed.β+fixed.η) ∧
            E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
            Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave
              stage m rates raw U U U (0:Fin 2).castSucc) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro N w pre enough rooms targets chart charted carries μcap depth H₀ geometry mass intensity tariff
    meanSource purchased raw start actual fixed book
  have fitOrder : p ≤ J := by omega
  obtain ⟨eqn,select⟩ := E₀.charged_grid_priced_primary_receivers_calibrated (codim₁:=q) R
    dual basis stage m order p J count angles scalar rates costs dimension exponent meanSource
    meanPosition meanVelocity rate value positive μcap μcap fee w bumps site.smallScale
    (fun i ↦ counts i.val) (fun i ↦ (rooms i.val).1) (fun i ↦ (rooms i.val).2.1)
    (fun i ↦ (rooms i.val).2.2.1.1) (fun i ↦ (rooms i.val).2.2.1.2)
    (fun i a j hj ↦ (targets j (hj.trans fitOrder) i).2 a)
  refine ⟨eqn,?_⟩
  intro fine band d admitted step spacing atoms slots prim components other later U wave
  have meanReceipt := originalFirstMeanSeedCosts_paid costs N meanSource meanPosition meanVelocity
  have bought : pre ≤ ((raw.mean 0).coefficient:ℝ) :=
    (Real.le_coe_toNNReal pre).trans (show (meanSource:ℝ) ≤ ((raw.mean 0).coefficient:ℝ) from meanReceipt.1)
  have movement : ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 := meanReceipt.2.2.2.1
  have expLe : blockExponent stage ≤ site.exponent :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) fixed.beta_pos.le)).trans_eq fine.symm
  have fit : (d:ℝ) ≤ Real.sqrt (site.amplitude^(blockExponent stage)) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small expLe)
  obtain ⟨src,cover,hc,hl,counted,layout,vel⟩ :=
    select site.exponent band (fit.trans coarse) admitted step spacing atoms slots other later
  let phase := chargedPhaseRegister src other
  have realFine : site.exponent = blockExponent stage+2*actual.β := by rw [eqn]; exact fine
  have data := E₀.registered_first_mean_data (q:=q) R dual basis phase wave stage m order p J
    rates raw scalar t hw bumps count counts rate value capMass joint positive mpos B K fee
    rows coarse expLe loss enough bought rooms targets chart charted carries fixed fine step atoms eps
    realFine movement budget components (fun _ ↦ (d:ℝ)^2)
  exact ⟨src,cover,hc,hl,counted,layout,data,vel⟩

#print axioms ReachedGaussianPartition.registered_first_receivers

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
