import CriticalEmbedding.Feedback.UniformJointCost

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
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore

section KCost

theorem registered_K_trig (ξ : StrongDual ℝ X) (z : X) (δ : Pos) (N : ℕ) :
    let t := fun x => GaussianPrimary.phase ξ z x / (δ:ℝ)
    let B := max 1 ‖ξ‖
    ForcingJet N δ univ univ (fun x => Real.cos (t x)) (B^N) ∧
    ForcingJet N δ univ univ (fun x => Real.sin (t x)) (B^N) := by
  intro t B
  let L := (δ:ℝ)⁻¹ • ξ
  have dt (x : X) : HasFDerivAt t L x := by
    have d : HasFDerivAt (GaussianPrimary.phase ξ z) ξ x := by
      simpa only [ContinuousLinearMap.comp_id] using
        (ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z))
    simpa only [t,div_eq_inv_mul,smul_eq_mul] using d.const_smul (δ:ℝ)⁻¹
  have st : ContDiff ℝ ∞ t :=
    (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _
  let c := fun x => Real.cos (t x)
  let s := fun x => Real.sin (t x)
  let H : ℝ →L[ℝ] StrongDual ℝ X := (ContinuousLinearMap.id ℝ ℝ).smulRight L
  have hn : ‖H‖ ≤ ‖L‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    change ‖a • L‖ ≤ ‖L‖*‖a‖
    rw [norm_smul,mul_comm]
  have hz : (δ:ℝ)*‖H‖ ≤ B := by
    apply (mul_le_mul_of_nonneg_left hn δ.property.le).trans
    rw [show ‖L‖ = _ from norm_smul (δ:ℝ)⁻¹ ξ,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr δ.property),
      ← mul_assoc,mul_inv_cancel₀ δ.property.ne',one_mul]
    exact le_max_right _ _
  have dc : fderiv ℝ c = -(H ∘ s) := by
    funext x
    change fderiv ℝ c x = -(s x • L)
    rw [← neg_smul]
    exact (dt x).cos.fderiv
  have ds : fderiv ℝ s = H ∘ c := funext fun x => (dt x).sin.fderiv
  have big : 1 ≤ B := le_max_left _ _
  have bp := zero_le_one.trans big
  have cap (k : ℕ) (x : X) :
      (δ:ℝ)^k*‖iteratedFDeriv ℝ k c x‖ ≤ B^k ∧
      (δ:ℝ)^k*‖iteratedFDeriv ℝ k s x‖ ≤ B^k := by
    induction k with
    | zero =>
      simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul,Real.norm_eq_abs]
      exact ⟨Real.abs_cos_le_one _,Real.abs_sin_le_one _⟩
    | succ k ih =>
      have pay (f : X → ℝ) (sf : ContDiff ℝ ∞ f)
          (held : (δ:ℝ)^k*‖iteratedFDeriv ℝ k f x‖ ≤ B^k) :
          (δ:ℝ)^(k+1)*‖iteratedFDeriv ℝ k (H ∘ f) x‖ ≤ B^(k+1) := by
        have hf : ContDiffAt ℝ k f x := sf.contDiffAt.of_le (by simp)
        rw [H.iteratedFDeriv_comp_left hf le_rfl]
        calc
          _ ≤ (δ:ℝ)^(k+1)*(‖H‖*‖iteratedFDeriv ℝ k f x‖) :=
            mul_le_mul_of_nonneg_left (H.norm_compContinuousMultilinearMap_le _) (pow_nonneg δ.property.le _)
          _ = ((δ:ℝ)^k*‖iteratedFDeriv ℝ k f x‖)*((δ:ℝ)*‖H‖) := by ring
          _ ≤ B^(k+1) := by
            rw [pow_succ]
            exact mul_le_mul held hz (mul_nonneg δ.property.le (norm_nonneg _)) (pow_nonneg bp _)
      rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,dc,ds,
        iteratedFDeriv_neg_apply,norm_neg]
      exact ⟨pay s st.sin ih.2,pay c st.cos ih.1⟩
  refine ⟨⟨st.cos.contDiffOn,st.cos.contDiffOn.of_le (by simp),pow_nonneg bp _,?_⟩,
    ⟨st.sin.contDiffOn,st.sin.contDiffOn.of_le (by simp),pow_nonneg bp _,?_⟩⟩
  · exact fun k hk x _ => (cap k x).1.trans (pow_le_pow_right₀ big hk)
  · exact fun k hk x _ => (cap k x).2.trans (pow_le_pow_right₀ big hk)

def registeredKVelocity (N : ℕ) (shape freq : ℝ) : ℝ :=
  2*(2:ℝ)^(N+1)*(max 1 freq)^(N+1)*shape

set_option maxHeartbeats 5600000 in
/-- Use the paid sampled profile itself. Its envelope representation
need not be unique, and no comparison to a second set of jets is used. -/
theorem registered_K_velocity {site : Site} (T : FixedGaussianMaterial site)
    (δ : Pos) (width : (T.width:ℝ)^2 = (δ:ℝ)) (small : (δ:ℝ) ≤ 1)
    {J : ℕ} (N : ℕ) (grade : N ≤ J)
    (raw : SampledGaussianMaterial T.chart T.body (T.onManifold T.nativeReal) (T.onManifold T.nativeImag)
      (T.extension.phase ∘ (T.chart.symm : X → M)) ((T.width:ℝ)^2) J)
    (shape freq : ℝ) (sh : (raw.profile:ℝ) ≤ shape) (fr : ‖raw.frequency‖ ≤ freq) :
    ForcingJet N δ T.chart.target T.body (fderiv ℝ T.nativeReal) (registeredKVelocity N shape freq) := by
  have sq : (raw.spatial:ℝ)^2 = (δ:ℝ) := raw.width.symm.trans width
  have fit : (δ:ℝ) ≤ raw.spatial := by
    have h := raw.spatial.property
    have b := (Real.sqrt_le_sqrt small).trans_eq Real.sqrt_one
    rw [← sq,Real.sqrt_sq h.le] at b
    rw [← sq,pow_two]
    exact mul_le_of_le_one_right h.le b
  have slow (a : X → Y)
      (jet : ForcingJet (J+1) ⟨1,one_pos⟩ raw.normalized
        (GaussianPrimary.offset raw.center raw.spatial '' T.body)
        (fun y => GaussianPrimary.envelope y • a y) raw.profile) :
      ForcingJet (N+1) δ raw.native T.body
        (GaussianPrimary.positionAmplitude a raw.center raw.spatial) ((δ:ℝ)*shape) := by
    have amp := gaussianPrimary_positionAmplitude_slow (J+1) raw.spatial raw.center a raw.native
      raw.normalized T.body raw.openNormalized raw.maps raw.marked shape (jet.increase sh)
    simpa only [max_eq_left ((div_le_one raw.spatial.property).mpr fit),one_pow,one_mul,sq] using
      amp.change_width (v:=δ) (Nat.succ_le_succ grade) (Subset.refl raw.native) (Subset.refl T.body)
  obtain ⟨c,s⟩ := registered_K_trig raw.frequency raw.center δ (N+1)
  have up := pow_le_pow_left₀ (zero_le_one.trans (le_max_left 1 ‖raw.frequency‖))
    (max_le_max_left 1 fr) (N+1)
  have joint := ForcingJet.sub raw.openNative raw.marked
    (ForcingJet.product raw.openNative raw.marked
      (registered_trim_jet (c.increase up) (subset_univ _) (subset_univ _)) (slow _ raw.realJets))
    (ForcingJet.product raw.openNative raw.marked
      (registered_trim_jet (s.increase up) (subset_univ _) (subset_univ _)) (slow _ raw.imagJets))
  have price : ForcingJet (N+1) δ raw.native T.body T.nativeReal
      ((δ:ℝ)*registeredKVelocity N shape freq) := by
    apply ForcingJet.congr raw.openNative raw.marked
      (joint.increase («D»:=(δ:ℝ)*registeredKVelocity N shape freq) (by unfold registeredKVelocity; exact le_of_eq (by ring)))
    intro y hy
    have same : T.nativeReal y = GaussianPrimary.realPosition raw.frequency raw.realShape
        raw.imagShape raw.center raw.spatial y :=
      (T.real_spec.2.2 y (raw.target hy)).eq_of_nhds.symm.trans (raw.realPosition hy)
    rw [same,← sq]
    exact (GaussianPrimary.position_rotation raw.frequency raw.realShape raw.imagShape raw.center raw.spatial y).1
  have nn : 0 ≤ registeredKVelocity N shape freq := by
    by_contra! neg
    exact (mul_neg_of_pos_of_neg δ.property neg).not_ge price.budget.2.1
  have sm : ContDiff ℝ ∞ T.nativeReal := T.spatialSite.local_smooth.1
  apply ForcingJet.derivative T.chart.open_target sm.contDiffOn nn
  intro k hk y hy
  apply le_of_mul_le_mul_left _ δ.property
  rw [← mul_assoc,mul_comm (δ:ℝ) ((δ:ℝ)^k),← pow_succ]
  exact price.budget.2.2 _ (Nat.succ_le_succ hk) y hy

#print axioms registered_K_velocity

def registeredKRead : (X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) →L[ℝ] ChartForm X :=
  (LinearMap.mk₂ ℝ (fun (A B : X →L[ℝ] Y) =>
    (innerSL ℝ (E:=Y)).bilinearComp A B)
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_left])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_left])
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_right])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_right])).toContinuousBilinearMap

theorem registered_K_norm : ‖registeredKRead (n:=n)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro B
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖inner ℝ (A u) (B v)‖ ≤ 1*‖A‖*‖B‖*‖u‖*‖v‖
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (A.le_opNorm _) (B.le_opNorm _)
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

private theorem registered_joint_velocity_cross (f g : X → Y)
    (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (off : ∀ x y, inner ℝ (f x) (g y - f y) = 0) (x y u v : X) :
    inner ℝ (fderiv ℝ f x u) (fderiv ℝ (g-f) y v) = 0 := by
  have row (t : X) : inner ℝ (fderiv ℝ f x u) ((g-f) t) = 0 := by
    have h : (fun z => inner ℝ (f z) ((g-f) t)) = fun _ => (0:ℝ) :=
      funext fun z => off z t
    have q : fderiv ℝ (fun z => inner ℝ (f z) ((g-f) t)) x u = 0 := by rw [h]; simp
    rw [fderiv_inner_apply ℝ (sf.differentiable (by simp) x)
      (differentiableAt_const ((g-f) t))] at q
    simpa using q
  have h : (fun t => inner ℝ (fderiv ℝ f x u) ((g-f) t)) = fun _ => (0:ℝ) := funext row
  have q : fderiv ℝ (fun t => inner ℝ (fderiv ℝ f x u) ((g-f) t)) y v = 0 := by rw [h]; simp
  rw [fderiv_inner_apply ℝ (differentiableAt_const (fderiv ℝ f x u))
    ((sg.sub sf).differentiable (by simp) y)] at q
  simpa using q

def registeredJointPairGram (f g : X → Y) (x u v : X) : ℝ :=
  (1/2:ℝ) * (inner ℝ (fderiv ℝ f x u) (fderiv ℝ f x v) +
    inner ℝ (fderiv ℝ g x u) (fderiv ℝ g x v))

theorem registered_joint_gram_split {site : Site} (B T : FixedGaussianMaterial site)
    (off : RegisteredJointCross B T) :
    let gain := registeredJointPairGram (T.nativeReal-B.nativeReal) (T.nativeImag-B.nativeImag)
    (∀ x y u v : X,
      inner ℝ (fderiv ℝ B.nativeReal x u) (fderiv ℝ (T.nativeReal-B.nativeReal) y v) = 0 ∧
      inner ℝ (fderiv ℝ B.nativeImag x u) (fderiv ℝ (T.nativeImag-B.nativeImag) y v) = 0) ∧
    (∀ x u v, registeredJointPairGram T.nativeReal T.nativeImag x u v -
      registeredJointPairGram B.nativeReal B.nativeImag x u v = gain x u v) ∧
    ∀ x u, 0 ≤ gain x u u := by
  intro gain
  have sr : ContDiff ℝ ∞ B.nativeReal := B.spatialSite.local_smooth.1
  have si : ContDiff ℝ ∞ B.nativeImag := B.spatialSite.local_smooth.2
  have tr : ContDiff ℝ ∞ T.nativeReal := T.spatialSite.local_smooth.1
  have ti : ContDiff ℝ ∞ T.nativeImag := T.spatialSite.local_smooth.2
  have re := registered_joint_velocity_cross _ _ sr tr (fun x y => (off x y).1)
  have im := registered_joint_velocity_cross _ _ si ti (fun x y => (off x y).2)
  refine ⟨fun x y u v => ⟨re x y u v,im x y u v⟩,?_,?_⟩
  · intro x u v
    have pair (f g : X → Y) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
        (cross : ∀ a b : X, inner ℝ (fderiv ℝ f x a) (fderiv ℝ (g-f) x b) = 0) :
        inner ℝ (fderiv ℝ g x u) (fderiv ℝ g x v) =
          inner ℝ (fderiv ℝ f x u) (fderiv ℝ f x v) +
          inner ℝ (fderiv ℝ (g-f) x u) (fderiv ℝ (g-f) x v) := by
      have decomp (w : X) : fderiv ℝ g x w = fderiv ℝ f x w + fderiv ℝ (g-f) x w := by
        rw [fderiv_sub (sg.differentiable (by simp) x) (sf.differentiable (by simp) x),
          ContinuousLinearMap.sub_apply]
        abel
      rw [decomp u,decomp v,inner_add_left,inner_add_right,inner_add_right,cross u v,
        real_inner_comm (fderiv ℝ (g-f) x u) (fderiv ℝ f x v),cross v u,add_zero,zero_add]
    unfold gain registeredJointPairGram
    rw [pair _ _ sr tr (re x x),pair _ _ si ti (im x x)]
    ring
  · intro x u
    unfold gain registeredJointPairGram
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    positivity

#print axioms registered_joint_gram_split

/-- At a physical point the change in the two charged Grams is exactly
the Gram of the two corrections. Each offset uses its own positive width. -/
theorem registered_joint_native_gram {site : Site} (B U : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask)
    (off : RegisteredJointCross (B.masked mask sm) U)
    (y u v : X) :
    chargedMaskedGram U (fun _ => 1) (primaryOffset U.center U.width y) u v -
      chargedMaskedGram B mask (primaryOffset B.center B.width y) u v =
    registeredJointPairGram (U.nativeReal - (B.masked mask sm).nativeReal)
      (U.nativeImag - (B.masked mask sm).nativeImag) y u v := by
  have read (A : FixedGaussianMaterial site) (g : X → ℝ) (sg : ContDiff ℝ ∞ g) :
      chargedMaskedGram A g (primaryOffset A.center A.width y) u v =
        registeredJointPairGram (A.masked g sg).nativeReal (A.masked g sg).nativeImag y u v := by
    let w := primaryOffset A.center A.width y
    have back : A.center + (A.width:ℝ) • w = y := by
      dsimp only [w,primaryOffset]
      rw [smul_inv_smul₀ A.width.property.ne',add_comm,sub_add_cancel]
    have hit : registeredJointPairGram (A.masked g sg).nativeReal (A.masked g sg).nativeImag
        (A.center + (A.width:ℝ) • w) u v = chargedMaskedGram A g w u v :=
      (Endpoint.charged_masked_native_estimate A g sg w u v).1
    rw [back] at hit
    exact hit.symm
  let one : X → ℝ := fun _ => 1
  have sone : ContDiff ℝ ∞ one := contDiff_const
  have re : (U.masked one sone).nativeReal = U.nativeReal :=
    funext fun z => (U.masked_positions one sone z).1.trans (one_smul ℝ (U.nativeReal z))
  have im : (U.masked one sone).nativeImag = U.nativeImag :=
    funext fun z => (U.masked_positions one sone z).2.trans (one_smul ℝ (U.nativeImag z))
  change chargedMaskedGram U one (primaryOffset U.center U.width y) u v - _ = _
  rw [read U one sone,read B mask sm,re,im]
  exact (registered_joint_gram_split (B.masked mask sm) U off).2.1 y u v

#print axioms registered_joint_native_gram

set_option maxHeartbeats 5000000 in
/-- In the sum of the two differentiated Grams the rotation cancels.
Only the derivative of the profile carries the width factor. -/
theorem registered_joint_wave_gram (R I A : X → Y) (ξ : StrongDual ℝ X) (z : X) (d : Pos)
    (smooth : ContDiff ℝ ∞ A) (x u v : X) :
    let w := GaussianPrimary.offset z d
    let t := fun y => GaussianPrimary.phase ξ z y / (d:ℝ)^2
    let f := fun y => (d:ℝ)^2 • A (w y)
    R = (fun y => Real.cos (t y) • f y) →
    I = (fun y => Real.sin (t y) • f y) →
    registeredJointPairGram R I x u v =
      ((d:ℝ)^2 * inner ℝ (fderiv ℝ A (w x) u) (fderiv ℝ A (w x) v) +
        ξ u * ξ v * ‖A (w x)‖^2) / 2 := by
  intro w t f re im
  let L := (d:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X
  have dw : HasFDerivAt w L x := ((hasFDerivAt_id x).sub_const z).const_smul _
  have df : HasFDerivAt f ((d:ℝ)^2 • (fderiv ℝ A (w x)).comp L) x :=
    ((smooth.differentiable (by simp) (w x)).hasFDerivAt.comp x dw).const_smul _
  have row (l : X) : fderiv ℝ f x l = (d:ℝ) • fderiv ℝ A (w x) l := by
    rw [df.fderiv]
    simp only [L,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,map_smul,smul_smul,pow_two,mul_assoc,
      mul_inv_cancel₀ d.property.ne',mul_one]
  have dt : HasFDerivAt t (((d:ℝ)^2)⁻¹ • ξ) x := by
    have h : HasFDerivAt (GaussianPrimary.phase ξ z) ξ x := by
      simpa only [ContinuousLinearMap.comp_id] using
        (ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z))
    simpa only [t,div_eq_inv_mul,smul_eq_mul] using h.const_smul ((d:ℝ)^2)⁻¹
  have phaseRow (a : ℝ) (l : X) :
      (a * (((d:ℝ)^2)⁻¹ * ξ l)) • f x = a • (ξ l • A (w x)) := by
    dsimp only [f]
    rw [smul_smul,smul_smul]
    apply congrArg (fun b : ℝ => b • A (w x))
    field_simp [d.property.ne'] <;> ring
  have dr (l : X) : fderiv ℝ R x l =
      Real.cos (t x) • ((d:ℝ) • fderiv ℝ A (w x) l) -
      Real.sin (t x) • (ξ l • A (w x)) := by
    rw [re,fderiv_fun_smul dt.cos.differentiableAt df.differentiableAt,dt.cos.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul,row,phaseRow]
    rw [neg_smul] <;> abel
  have di (l : X) : fderiv ℝ I x l =
      Real.sin (t x) • ((d:ℝ) • fderiv ℝ A (w x) l) +
      Real.cos (t x) • (ξ l • A (w x)) := by
    rw [im,fderiv_fun_smul dt.sin.differentiableAt df.differentiableAt,dt.sin.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul,row,phaseRow] <;> abel
  have cancelPair (a b p q : Y) (θ : ℝ) :
      inner ℝ (Real.cos θ • a - Real.sin θ • b) (Real.cos θ • p - Real.sin θ • q) +
      inner ℝ (Real.sin θ • a + Real.cos θ • b) (Real.sin θ • p + Real.cos θ • q) =
      inner ℝ a p + inner ℝ b q := by
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right]
    linear_combination (inner ℝ a p + inner ℝ b q) * Real.cos_sq_add_sin_sq θ
  unfold registeredJointPairGram
  rw [dr u,dr v,di u,di v,cancelPair]
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

/-- The actual profile difference is smooth because both material profiles are smooth. -/
theorem registered_joint_profile_gram {site : Site} (B T : FixedGaussianMaterial site)
    (center : T.center = B.center) (width : T.width = B.width) (freq : T.frequency = B.frequency)
    (A : X → Y)
    (re : registeredCoreProfile T false = registeredCoreProfile B false + A)
    (im : registeredCoreProfile T true = registeredCoreProfile B true) (x u v : X) :
    let w := GaussianPrimary.offset B.center B.width x
    registeredJointPairGram (T.nativeReal-B.nativeReal) (T.nativeImag-B.nativeImag) x u v =
      ((B.width:ℝ)^2 * inner ℝ (fderiv ℝ A w u) (fderiv ℝ A w v) +
        B.frequency u * B.frequency v * ‖A w‖^2) / 2 := by
  have profile (U : FixedGaussianMaterial site) : ContDiff ℝ ∞ (registeredCoreProfile U false) :=
    GaussianPrimary.envelope_smooth.smul (U.regular.smul U.cosine_regular)
  have smooth : ContDiff ℝ ∞ A := by
    have eq : A = registeredCoreProfile T false - registeredCoreProfile B false := by rw [re]; abel
    rw [eq]
    exact (profile T).sub (profile B)
  obtain ⟨r,i⟩ := registered_joint_profile_fields B T center width freq A re im
  exact registered_joint_wave_gram _ _ A B.frequency B.center B.width smooth x u v r i

/-- The charged difference with the old mask included in the old profile. -/
theorem registered_joint_charged_gram_formula {site : Site} (B U : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (A : X → Y)
    (center : U.center = B.center) (width : U.width = B.width) (freq : U.frequency = B.frequency)
    (re : registeredCoreProfile U false = registeredCoreProfile (B.masked mask sm) false + A)
    (im : registeredCoreProfile U true = registeredCoreProfile (B.masked mask sm) true)
    (off : RegisteredJointCross (B.masked mask sm) U)
    (x u v : X) :
    let w := GaussianPrimary.offset B.center B.width x
    chargedMaskedGram U (fun _ => 1) (primaryOffset U.center U.width x) u v -
      chargedMaskedGram B mask (primaryOffset B.center B.width x) u v =
      ((B.width:ℝ)^2 * inner ℝ (fderiv ℝ A w u) (fderiv ℝ A w v) +
        B.frequency u * B.frequency v * ‖A w‖^2) / 2 := by
  intro w
  rw [registered_joint_native_gram B U mask sm off x u v]
  exact registered_joint_profile_gram (B.masked mask sm) U center width freq A re im x u v

#print axioms registered_joint_profile_fields
#print axioms registered_joint_wave_gram
#print axioms registered_joint_profile_gram
#print axioms registered_joint_charged_gram_formula

/-- Both inputs are evaluated at the offset. The derivative acts on the
profile before composition with the offset. -/
def registeredJointSlowForm (A : X → Y) (ξ : StrongDual ℝ X) (z : X) (d : Pos)
    (x : X) : ChartForm X :=
  let w := GaussianPrimary.offset z d x
  let V := fderiv ℝ A w
  let W := ContinuousLinearMap.smulRightL ℝ X Y ξ (A w)
  (1/2:ℝ) • ((d:ℝ)^2 • registeredKRead V V + registeredKRead W W)

theorem registered_joint_slow_apply (A : X → Y) (ξ : StrongDual ℝ X) (z : X) (d : Pos)
    (x u v : X) :
    let w := GaussianPrimary.offset z d x
    registeredJointSlowForm A ξ z d x u v =
      ((d:ℝ)^2 * inner ℝ (fderiv ℝ A w u) (fderiv ℝ A w v) +
        ξ u * ξ v * ‖A w‖^2) / 2 := by
  intro w
  change (1/2:ℝ) * ((d:ℝ)^2 * inner ℝ (fderiv ℝ A w u) (fderiv ℝ A w v) +
    inner ℝ (ξ u • A w) (ξ v • A w)) = _
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

/-- A fixed frequency is a linear map on the profile. Only the two
quadratic pairings use the order-J product estimate. -/
theorem registered_joint_slow_jet {J : ℕ} {δ : Pos} {O Z : Set X} {P₀ P₁ : ℝ}
    (op : IsOpen O) (sub : Z ⊆ O) (A : X → Y) (ξ : StrongDual ℝ X) (z : X) (d : Pos)
    (value : ForcingJet J δ O Z (A ∘ GaussianPrimary.offset z d) P₀)
    (slope : ForcingJet J δ O Z (fderiv ℝ A ∘ GaussianPrimary.offset z d) P₁) :
    let K := (2:ℝ)^J * ((d:ℝ)^2 * P₁^2 + ‖ξ‖^2 * P₀^2) / 2
    ForcingJet J δ O Z (registeredJointSlowForm A ξ z d) K ∧
      registeredWindowCost J δ Z (registeredJointSlowForm A ξ z d) ≤ K := by
  intro K
  let L := ContinuousLinearMap.smulRightL ℝ X Y ξ
  have short : ‖L‖ ≤ ‖ξ‖ :=
    ((ContinuousLinearMap.smulRightL ℝ X Y).le_opNorm ξ).trans
      (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_smulRightL_le)
  have row := (ForcingJet.linear op sub L value).increase
    (mul_le_mul_of_nonneg_right short value.budget.2.1)
  have first := ForcingJet.bilinear op sub registeredKRead registered_K_norm slope slope
  have second := ForcingJet.bilinear op sub registeredKRead registered_K_norm row row
  have both := ForcingJet.scale op sub (1/2:ℝ)
    (ForcingJet.add op sub (ForcingJet.scale op sub ((d:ℝ)^2) first) second)
  have paid : ForcingJet J δ O Z (registeredJointSlowForm A ξ z d) K := by
    apply both.increase
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),abs_of_nonneg (sq_nonneg _)]
    exact le_of_eq (by unfold K; ring)
  refine ⟨paid,?_⟩
  unfold registeredWindowCost
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  intro t ht
  rcases ht with rfl | ⟨k,hk,x,hx,rfl⟩
  · exact paid.budget.2.1
  · exact paid.budget.2.2 k hk x hx

/-- The actual prices on an arbitrary compact observation window. -/
theorem registered_joint_slow_price (J : ℕ) (δ : Pos) (O Z : Set X)
    (op : IsOpen O) (sub : Z ⊆ O) (compact : IsCompact Z)
    (A : X → Y) (sm : ContDiff ℝ ∞ A) (ξ : StrongDual ℝ X) (z : X) (d : Pos) :
    let w := GaussianPrimary.offset z d
    let P₀ := registeredWindowCost J δ Z (A ∘ w)
    let P₁ := registeredWindowCost J δ Z (fderiv ℝ A ∘ w)
    let K := (2:ℝ)^J * ((d:ℝ)^2 * P₁^2 + ‖ξ‖^2 * P₀^2) / 2
    ForcingJet J δ O Z (registeredJointSlowForm A ξ z d) K ∧
      registeredWindowCost J δ Z (registeredJointSlowForm A ξ z d) ≤ K := by
  intro w P₀ P₁ K
  have sw : ContDiff ℝ ∞ w := (contDiff_id.sub contDiff_const).const_smul _
  have value := (registered_window_jet J δ Z O (A ∘ w) compact op sub
    (sm.comp sw).contDiffOn).1
  have slope := (registered_window_jet J δ Z O (fderiv ℝ A ∘ w) compact op sub
    ((sm.fderiv_right (m:=∞) (by simp)).comp sw).contDiffOn).1
  exact registered_joint_slow_jet op sub A ξ z d value slope

#print axioms registered_joint_slow_apply
#print axioms registered_joint_slow_jet
#print axioms registered_joint_slow_price

/-- A single changed angle, with the old mask, true frequency, true
width, and same derivative window. No oscillatory derivatives are charged. -/
theorem registered_joint_diagonal_price {site : Site} (B U : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) {N : ℕ} {K : ℝ}
    (data : RegisteredJointReceipt B mask sm N K U)
    (split : registeredCoreProfile U true = registeredCoreProfile (B.masked mask sm) true ∧
      RegisteredJointCross (B.masked mask sm) U)
    (J : ℕ) (δ : Pos) (Z : Set X) (compact : IsCompact Z) :
    let A := registeredCoreProfile U false - registeredCoreProfile (B.masked mask sm) false
    let w := GaussianPrimary.offset B.center B.width
    let V := registeredJointSlowForm A B.frequency B.center B.width
    let P₀ := registeredWindowCost J δ Z (A ∘ w)
    let P₁ := registeredWindowCost J δ Z (fderiv ℝ A ∘ w)
    let cap := (2:ℝ)^J * ((B.width:ℝ)^2 * P₁^2 + ‖B.frequency‖^2 * P₀^2) / 2
    (∀ x u v, chargedMaskedGram U (fun _ => 1) (primaryOffset U.center U.width x) u v -
      chargedMaskedGram B mask (primaryOffset B.center B.width x) u v = V x u v) ∧
    (∀ x u, 0 ≤ V x u u) ∧
    ForcingJet J δ univ Z V cap ∧ registeredWindowCost J δ Z V ≤ cap := by
  intro A w V P₀ P₁ cap
  obtain ⟨_,_,center,width,freq,_⟩ := data
  have regular (T : FixedGaussianMaterial site) : ContDiff ℝ ∞ (registeredCoreProfile T false) :=
    GaussianPrimary.envelope_smooth.smul (T.regular.smul T.cosine_regular)
  have smooth : ContDiff ℝ ∞ A := (regular U).sub (regular (B.masked mask sm))
  have re : registeredCoreProfile U false = registeredCoreProfile (B.masked mask sm) false + A := by
    unfold A
    abel
  refine ⟨?_,?_,registered_joint_slow_price J δ univ Z isOpen_univ (subset_univ _) compact
    A smooth B.frequency B.center B.width⟩
  · intro x u v
    unfold V
    rw [registered_joint_slow_apply]
    exact registered_joint_charged_gram_formula B U mask sm A center width freq re split.1 split.2 x u v
  intro x u
  unfold V
  rw [registered_joint_slow_apply,real_inner_self_eq_norm_sq,← pow_two]
  positivity

#print axioms registered_joint_diagonal_price

def registeredKPrice (N : ℕ) (shape freq L₀ slope : ℝ) : ℝ :=
  |slope⁻¹| * (2*2^N*L₀*registeredKVelocity N shape freq)

/-- A direct receipt for the actual joint tensor, at its own wavelength.
The spatial factor from normalizing the comparison map cancels exactly. -/
theorem registered_K_direct {site : Site} (T : FixedGaussianMaterial site)
    (N : ℕ) (δ scale : Pos) (L₀ slope : ℝ)
    {J : ℕ} (grade : N ≤ J)
    (raw : SampledGaussianMaterial T.chart T.body (T.onManifold T.nativeReal) (T.onManifold T.nativeImag)
      (T.extension.phase ∘ (T.chart.symm : X → M)) ((T.width:ℝ)^2) J)
    (shape freq : ℝ) (sh : (raw.profile:ℝ) ≤ shape) (fr : ‖raw.frequency‖ ≤ freq)
    (width : (T.width:ℝ)^2 = (δ:ℝ)) (small : (δ:ℝ) ≤ 1)
    (relation : site.σ = (scale:ℝ)*slope) :
    let G := (scale:ℝ)⁻¹ • (site.reference ∘ (T.chart.symm : X → M))
    ForcingJet N δ T.chart.target T.body (fderiv ℝ G) L₀ →
    ForcingJet N δ T.chart.target T.body (registeredJointForm T) (registeredKPrice N shape freq L₀ slope) := by
  intro G ref
  let F := site.reference ∘ (T.chart.symm : X → M)
  have sm : ContDiffOn ℝ ∞ F T.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas T.spatialSite.maximal)).contDiffOn
  have op := T.chart.open_target
  have vel := registered_K_velocity T δ width small N grade raw shape freq sh fr
  have first := ForcingJet.bilinear op T.target registeredKRead registered_K_norm ref vel
  have second := ForcingJet.bilinear op T.target registeredKRead registered_K_norm vel ref
  have both := ForcingJet.scale op T.target slope⁻¹ (ForcingJet.add op T.target first second)
  apply ForcingJet.congr op T.target (both.increase («D»:=registeredKPrice N shape freq L₀ slope) (by unfold registeredKPrice; exact le_of_eq (by ring)))
  intro y hy
  have df := (sm.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
  have dg : fderiv ℝ G y = (scale:ℝ)⁻¹ • fderiv ℝ F y :=
    (df.hasFDerivAt.const_smul _).fderiv
  ext u v : 2
  let «D» := fderiv ℝ T.nativeReal y
  change site.σ⁻¹ * (inner ℝ (fderiv ℝ F y u) («D» v) + inner ℝ (fderiv ℝ F y v) («D» u)) =
    slope⁻¹ * (inner ℝ (fderiv ℝ G y u) («D» v) + inner ℝ («D» u) (fderiv ℝ G y v))
  rw [relation,dg,real_inner_comm («D» u)]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,mul_inv_rev]
  ring

#print axioms registered_K_direct

theorem registered_K_of_joint {site : Site} (T : FixedGaussianMaterial site)
    (m : ℕ) (δ : Pos) (C : ℝ)
    (joint : ForcingJet (max m 2) δ T.chart.target T.body (registeredJointForm T) C) :
    (δ:ℝ)^2*registeredJointCurvature T m δ ≤ C ∧
    ∀ x ∈ T.body, ∀ u v : X, ForcingJet m δ T.chart.target {x}
      (T.spatialSite.sourceProjection site.reference site.σ u v) (C*(‖u‖*‖v‖)) := by
  let A := registeredJointForm T
  have compact : IsCompact T.body := primaryCutoffBody_compact T.cutoff T.compact T.center T.width
  have sp := sq_pos_of_pos δ.property
  have op := T.chart.open_target
  constructor
  · rw [mul_comm,← le_div_iff₀ sp]
    have reg := (joint.smooth.fderiv_of_isOpen op (m:=∞) (by simp)).fderiv_of_isOpen op (m:=∞) (by simp)
    refine (registered_window_jet (m-2) δ T.body T.chart.target (fderiv ℝ (fderiv ℝ A))
      compact op T.target reg).2 _ ⟨reg,reg.of_le (by simp),div_nonneg joint.budget.2.1 sp.le,?_⟩
    intro k hk y hy
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv,le_div_iff₀ sp,
      mul_right_comm,← pow_add]
    exact joint.budget.2.2 (k+2) (by omega) y hy
  intro x hx u v
  have sub := singleton_subset_iff.mpr (T.target hx)
  have slot : ForcingJet m δ T.chart.target {x} A C := by
    refine ⟨joint.smooth,joint.smooth.of_le (by simp),joint.budget.2.1,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    exact joint.budget.2.2 k (by omega) x hx
  exact ForcingJet.congr op sub (ForcingJet.bilinear_component op sub slot u v)
    ((registered_joint_form_data T).2.2 u v)

#print axioms registered_K_of_joint

set_option maxHeartbeats 11000000 in
/-- Use the actual observation and diameter records at the failed exit.
The bound uses only the numerical quote, the comparison weight, the slope
and the width. It also pays the full projection directly on every node. -/
theorem RegisteredFailedStage.radial_room_K
    {weightL α : ℝ}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (reply : RegisteredPhysicalQuote)
    {owner : M → L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let site := roomSite
    let exit : Site := {(site.fourthExit stage) with demand := T}
    let δ : Pos := ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩
    let P₀ := registeredKPrice (max m 2) reply.shape reply.frequency (max 1 weightL) μ
    ∀ (F : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) exit (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x) (E₀ : ReachedGaussianPartition F),
    ∀ (i : ↥E₀.labels) (B : FixedGaussianMaterial exit),
    (F i.val).active ⊆ site.obs (owner i.val) →
    B.source = owner i.val → (B.width:ℝ) = Real.sqrt exit.δ →
    B.chart.symm '' B.body ⊆ tsupport (E₀.amplitude F i) →
    ∀ raw : SampledGaussianMaterial B.chart B.body (B.onManifold B.nativeReal) (B.onManifold B.nativeImag)
      (B.extension.phase ∘ (B.chart.symm : X → M)) ((B.width:ℝ)^2) (quarticFeedbackOrder m depth),
    raw.profile ≤ reply.shape → ‖raw.frequency‖ ≤ reply.frequency →
    registeredJointCurvature B m δ ≤ P₀/(δ:ℝ)^2 ∧
    ∀ x ∈ B.body, ∀ u v : X, ForcingJet m δ B.chart.target {x}
      (B.spatialSite.sourceProjection site.reference site.σ u v) (P₀*(‖u‖*‖v‖)) := by
  intro stage m depth site exit δ P₀ F E₀ i B active home width support raw profile freq
  have fit : (B.width:ℝ)^2 = (δ:ℝ) := by
    rw [width]
    exact Real.sq_sqrt δ.property.le
  have unit : (δ:ℝ) ≤ 1 := Real.rpow_le_one exit.positive.le exit.small exit.exponent_nonneg
  have grade : max m 2 ≤ quarticFeedbackOrder m depth := by unfold quarticFeedbackOrder; omega
  have one : 1 ≤ m := (chosen.block (stage+1)).grade_pos
  let G := (e:ℝ)⁻¹ • (site.reference ∘ (B.chart.symm : X → M))
  have seen (x : X) (hx : x ∈ B.body) : x ∈ site.obs B.source := by
    have live := support (show B.chart.symm x ∈ B.chart.symm '' B.body from ⟨x,hx,rfl⟩)
    rw [((E₀.amplitude_data F).1 i).2.2.1] at live
    have mem := (E₀.subordinate i live).2
    change (exit.chart (owner i.val)) (B.chart.symm x) ∈
      Metric.ball (F i.val).center (E₀.width i.val/2) at mem
    rw [← home] at mem
    have smallBall : x ∈ Metric.ball (F i.val).center (E₀.width i.val/2) :=
      (B.chart.right_inv (B.target hx)) ▸ mem
    have inCell : x ∈ (F i.val).active := ((E₀.buffer i.val).2
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (half_le_self (E₀.buffer i.val).1.le) smallBall))).1
    rw [home]
    exact active inCell
  have sm : ContDiffOn ℝ ∞ G B.chart.target :=
    ((site.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas B.spatialSite.maximal)).contDiffOn).const_smul _
  have reg := sm.fderiv_of_isOpen B.chart.open_target (m:=∞) (by simp)
  have ref : ForcingJet (max m 2) δ B.chart.target B.body (fderiv ℝ G) (max 1 weightL) := by
    refine ⟨reg,reg.of_le (by simp),zero_le_one.trans (le_max_left _ _),?_⟩
    intro k hk x hx
    have first := (RegisteredFailedStage.radial_comparison failed smooth hμ hμ₁ P geometry
      phase₀ wave₀ exp source B.source x (seen x hx) B.chart.target B.chart.open_target (B.target hx) Subset.rfl).1
    exact first.budget.2.2 k (by change k ≤ m+1; omega) x (mem_singleton x)
  have direct := registered_K_direct B (max m 2) δ e (max 1 weightL) μ grade raw
    reply.shape reply.frequency (by exact_mod_cast profile) freq fit unit rfl ref
  obtain ⟨upper,allSlots⟩ := registered_K_of_joint B m δ P₀ direct
  exact ⟨(le_div_iff₀ (sq_pos_of_pos δ.property)).mpr (by rw [mul_comm]; exact upper),allSlots⟩

#print axioms RegisteredFailedStage.radial_room_K

end KCost

/-- A two-point necessary condition on the actual projection, including
the complete joint velocity. It also applies outside the cutoff because
the extended joint field is identically zero there. -/
theorem registered_K_pair_test {site : Site} (T : FixedGaussianMaterial site)
    (m : ℕ) (δ : Pos) (err : ℝ≥0) (u z p q : X) :
    let J := fun x => fderiv ℝ (site.reference ∘ (T.chart.symm : X → M)) x u
    let «D» := fun x => fderiv ℝ T.nativeReal x u
    let price := site.amplitude^(2:ℝ)*((err:ℝ)*‖u‖*‖u‖)
    (∀ x ∈ T.body, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ForcingJet m δ O {x}
      (T.spatialSite.sourceProjection site.reference site.σ u u) price) →
    |site.σ⁻¹ * inner ℝ (J z) («D» p - «D» q)| ≤ price +
      |site.σ⁻¹| * (‖J p + J q - (2:ℝ) • J z‖*‖«D» p‖ + ‖J q - J z‖*‖«D» p + «D» q‖) := by
  intro J «D» price paid
  have each (x : X) : |site.σ⁻¹ * (2 * inner ℝ (J x) («D» x))| ≤ price := by
    have eq : registeredJointForm T x u u = site.σ⁻¹ * (2 * inner ℝ (J x) («D» x)) := by
      rw [two_mul] <;> rfl
    rw [← eq]
    obtain ⟨_,off,read⟩ := registered_joint_form_data T
    by_cases hx : x ∈ T.body
    · obtain ⟨O,_,_,jet⟩ := paid x hx
      have val : |T.spatialSite.sourceProjection site.reference site.σ u u x| ≤ price := by
        simpa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using jet.budget.2.2 0 (by omega) x (mem_singleton x)
      rw [show T.spatialSite.sourceProjection site.reference site.σ u u x = _ from
        read u u (T.target hx)] at val
      exact val
    have zero : registeredJointForm T x = 0 := (off x hx).eq_of_nhds
    rw [zero]
    simp only [ContinuousLinearMap.zero_apply,abs_zero]
    exact mul_nonneg (Real.rpow_nonneg site.positive.le _) (by positivity)
  have triangle (x y : ℝ) : |x-y| ≤ |x| + |y| := by simpa only [Real.norm_eq_abs] using norm_sub_le x y
  let R := inner ℝ (J p + J q - (2:ℝ) • J z) («D» p) - inner ℝ (J q - J z) («D» p + «D» q)
  have cap : |R| ≤ ‖J p + J q - (2:ℝ) • J z‖*‖«D» p‖ + ‖J q - J z‖*‖«D» p + «D» q‖ :=
    (triangle _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  have eq : site.σ⁻¹ * inner ℝ (J z) («D» p - «D» q) =
      (site.σ⁻¹ * (2 * inner ℝ (J p) («D» p)) - site.σ⁻¹ * (2 * inner ℝ (J q) («D» q)))/2 -
        site.σ⁻¹ * R := by
    simp only [R,inner_sub_right,inner_sub_left,inner_add_left,inner_add_right,real_inner_smul_left]
    ring
  rw [eq]
  apply (triangle _ _).trans
  apply add_le_add
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      ((triangle _ _).trans ((add_le_add (each p) (each q)).trans_eq (by ring)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left cap (abs_nonneg _)

#print axioms registered_K_pair_test

theorem registered_K_rotation {site : Site} (T : FixedGaussianMaterial site) (x : X) :
    let t := GaussianPrimary.phase T.frequency T.center x/(T.width:ℝ)^2
    let y := GaussianPrimary.offset T.center T.width x
    T.nativeReal x = Real.cos t • ((T.width:ℝ)^2 • registeredCoreProfile T false y) -
      Real.sin t • ((T.width:ℝ)^2 • registeredCoreProfile T true y) :=
  (GaussianPrimary.position_rotation T.frequency T.realShape T.imagShape T.center T.width x).1

private theorem registered_K_quarter {site : Site} (B T : FixedGaussianMaterial site)
    (center : T.center = B.center) (width : T.width = B.width) (freq : T.frequency = B.frequency)
    (W : Y) (off : ∀ x, inner ℝ W (B.nativeReal x) = 0)
    (C : X →L[ℝ] X →L[ℝ] Y) (r : Pos)
    (re : registeredCoreProfile T false = registeredCoreProfile B false +
      (fun y => materialScaledBump 0 r y • ((-1/2:ℝ) • C y y)))
    (im : registeredCoreProfile T true = registeredCoreProfile B true)
    (u : X) (axis : B.frequency u = 1) (a : ℝ) (zero : Real.cos (a/(B.width:ℝ)) = 0) :
    let d := (B.width:ℝ)
    let x := B.center + d • (a • u)
    inner ℝ W (fderiv ℝ T.nativeReal x u) =
      Real.sin (a/d) * materialScaledBump 0 r (a • u) * a^2 * inner ℝ W (C u u) / 2 := by
  intro d x
  let y := GaussianPrimary.offset B.center d
  let t := fun p => GaussianPrimary.phase B.frequency B.center p/d^2
  let f := fun p => (d^2) • (materialScaledBump 0 r (y p) • ((-1/2:ℝ) • C (y p) (y p)))
  have pos : 0 < d := B.width.property
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have sf : ContDiff ℝ ∞ f :=
    (((materialScaledBump_contDiff 0 r).comp sy).smul
      (((C.contDiff.comp sy).clm_apply sy).const_smul _)).const_smul _
  have diff : T.nativeReal - B.nativeReal = fun p => Real.cos (t p) • f p := by
    funext p
    rw [Pi.sub_apply,registered_K_rotation T,registered_K_rotation B]
    try dsimp only
    rw [center,width,freq,re,im,Pi.add_apply,smul_add,smul_add]
    dsimp only [t,f,d,y]
    abel
  have dt : HasFDerivAt t ((d^2)⁻¹ • B.frequency) x := by
    have h : HasFDerivAt (GaussianPrimary.phase B.frequency B.center) B.frequency x := by
      simpa only [ContinuousLinearMap.comp_id] using
        (B.frequency.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const B.center))
    simpa only [t,div_eq_inv_mul,smul_eq_mul] using h.const_smul (d^2)⁻¹
  have tx : t x = a/d := by
    simp only [t,x,GaussianPrimary.phase,add_sub_cancel_left,map_smul,axis,smul_eq_mul,mul_one]
    field_simp [pos.ne'] <;> ring
  have atX : y x = a • u := GaussianPrimary.offset_centered pos.ne' B.center _
  have db : DifferentiableAt ℝ B.nativeReal x := B.spatialSite.local_smooth.1.differentiable (by simp) x
  have du : DifferentiableAt ℝ T.nativeReal x := T.spatialSite.local_smooth.1.differentiable (by simp) x
  have null : inner ℝ W (fderiv ℝ B.nativeReal x u) = 0 := by
    have eq : (fun p => inner ℝ W (B.nativeReal p)) = (fun _ => (0:ℝ)) := funext off
    have h : fderiv ℝ (fun p => inner ℝ W (B.nativeReal p)) x u = 0 := by rw [eq]; simp
    rw [fderiv_inner_apply ℝ (differentiableAt_const W) db] at h
    simpa using h
  have edge := DFunLike.congr_fun (congrArg (fun V : X → Y => fderiv ℝ V x) diff) u
  try dsimp only at edge
  rw [fderiv_sub du db,ContinuousLinearMap.sub_apply,
    fderiv_fun_smul dt.cos.differentiableAt (sf.differentiable (by simp) x),dt.cos.fderiv] at edge
  have subtract : inner ℝ W (fderiv ℝ T.nativeReal x u) =
      inner ℝ W (fderiv ℝ T.nativeReal x u - fderiv ℝ B.nativeReal x u) := by
    rw [inner_sub_right,null,sub_zero]
  rw [subtract,edge]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,tx,zero,zero_smul,zero_add,add_zero,axis,
    f,atX,map_smul,real_inner_smul_right,smul_eq_mul]
  field_simp [pos.ne'] <;> ring

set_option maxHeartbeats 6800000 in
/-- Exact quarter-wave test on the single-cosine correction above.
There is no lower bound on the cutoff or on its localization radius.
When both quarter points are on the plateau the two bump values sum to two. -/
theorem registered_K_cosine_test {site : Site} (B T : FixedGaussianMaterial site)
    (center : T.center = B.center) (width : T.width = B.width) (freq : T.frequency = B.frequency)
    (C : X →L[ℝ] X →L[ℝ] Y) (r : Pos)
    (re : registeredCoreProfile T false = registeredCoreProfile B false +
      (fun y => materialScaledBump 0 r y • ((-1/2:ℝ) • C y y)))
    (im : registeredCoreProfile T true = registeredCoreProfile B true)
    (u : X) (axis : B.frequency u = 1) (m : ℕ) (δ : Pos) (err : ℝ≥0) :
    let z := B.center
    let d := (B.width:ℝ)
    let a := d*(Real.pi/2)
    let p := z+d • (a • u)
    let q := z+d • ((-a) • u)
    let J := fun x => fderiv ℝ (site.reference ∘ (T.chart.symm : X → M)) x u
    let «D» := fun x => fderiv ℝ T.nativeReal x u
    let χ := materialScaledBump (0:X) r
    let price := site.amplitude^(2:ℝ)*((err:ℝ)*‖u‖*‖u‖)
    (∀ x, inner ℝ (J z) (B.nativeReal x) = 0) →
    (∀ x ∈ T.body, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ForcingJet m δ O {x}
      (T.spatialSite.sourceProjection site.reference site.σ u u) price) →
    |site.σ⁻¹ * ((χ (a • u) + χ ((-a) • u))*a^2*inner ℝ (J z) (C u u)/2)| ≤ price +
      |site.σ⁻¹| * (‖J p + J q - (2:ℝ) • J z‖*‖«D» p‖ + ‖J q - J z‖*‖«D» p + «D» q‖) := by
  intro z d a p q J «D» χ price orth paid
  have nz : d ≠ 0 := B.width.property.ne'
  have phase : a/d = Real.pi/2 := by dsimp only [a]; field_simp [nz]
  have plus := registered_K_quarter B T center width freq (J z) orth C r re im u axis a
    (by rw [phase,Real.cos_pi_div_two])
  have minus := registered_K_quarter B T center width freq (J z) orth C r re im u axis (-a)
    (by rw [neg_div,phase,Real.cos_neg,Real.cos_pi_div_two])
  have read : inner ℝ (J z) («D» p - «D» q) =
      (χ (a • u) + χ ((-a) • u))*a^2*inner ℝ (J z) (C u u)/2 := by
    change inner ℝ (J z) («D» p) = Real.sin (a/d)*χ (a • u)*a^2*inner ℝ (J z) (C u u)/2 at plus
    change inner ℝ (J z) («D» q) = Real.sin ((-a)/d)*χ ((-a) • u)*(-a)^2*inner ℝ (J z) (C u u)/2 at minus
    rw [inner_sub_right,plus,minus,neg_div,phase,Real.sin_neg,Real.sin_pi_div_two]
    ring
  rw [← read]
  exact registered_K_pair_test T m δ err u z p q paid

#print axioms registered_K_cosine_test

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
