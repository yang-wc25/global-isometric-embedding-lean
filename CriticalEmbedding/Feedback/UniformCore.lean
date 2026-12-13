import CriticalEmbedding.Feedback.TransitionPrice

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

/-- Iterating the mean value theorem in a ball at a dead point gains one
radius per derivative. No estimate on a reciprocal cutoff occurs. -/
theorem registered_dead_gain (m : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (sm : ContDiff ℝ ∞ f) (a : X) (off : f =ᶠ[𝓝 a] 0)
    (r : ℝ) (hr : 0 ≤ r) (P : ℝ) (hp : 0 ≤ P)
    (top : ∀ y ∈ Metric.closedBall a r, ‖iteratedFDeriv ℝ m f y‖ ≤ P) :
    ∀ x ∈ Metric.closedBall a r, ‖f x‖ ≤ r^m*P := by
  induction m generalizing V with
  | zero =>
    intro x hx
    simpa [norm_iteratedFDeriv_zero] using top x hx
  | succ k ih =>
    have gone : fderiv ℝ f =ᶠ[𝓝 a] 0 := by
      filter_upwards [off.fderiv (𝕜:=ℝ)] with y hy
      simpa using hy
    have bound := ih (fderiv ℝ f) (sm.fderiv_right (m:=∞) (by simp)) gone
      (fun y hy => by rw [norm_iteratedFDeriv_fderiv]; exact top y hy)
    intro x hx
    have e := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => sm.differentiable (by simp) y) bound (Metric.mem_closedBall_self hr) hx
    rw [show f a = 0 from off.eq_of_nhds,sub_zero,← dist_eq_norm] at e
    exact e.trans ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx)
      (mul_nonneg (pow_nonneg hr k) hp)).trans (by rw [pow_succ]; exact le_of_eq (by ring)))

#print axioms registered_dead_gain

set_option maxHeartbeats 4800000 in
/-- A single template fee controls every positive localization radius.
The tensor can depend on the center and width. -/
theorem registered_local_quadratic_fee (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : Pos), (r:ℝ) ≤ 1 →
      ∀ (C : X →L[ℝ] X →L[ℝ] Y) (P : ℝ), ‖C‖ ≤ (r:ℝ)^m*P →
        ForcingJet m ⟨1,one_pos⟩ univ univ
          (fun y => materialScaledBump 0 r y • ((-1/2:ℝ) • C y y)) (K*P) := by
  let ell : Pos := ⟨1,one_pos⟩
  let Z := Metric.closedBall (0:X) 4
  let A := registeredWindowCost m ell Z (id : X → X)
  have base : ForcingJet m ell univ Z (id : X → X) A :=
    (registered_window_jet m ell Z univ id (isCompact_closedBall _ _) isOpen_univ
      (subset_univ _) contDiff_id.contDiffOn).1
  obtain ⟨B,pos,bump⟩ := materialScaledBump_prices (n:=n) m
  let K := (2:ℝ)^m*B*(|(-1/2:ℝ)| * ((2:ℝ)^m*A*A))
  have ap := base.budget.2.1
  have kp : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,kp,?_⟩
  intro r small C P low
  have pp : 0 ≤ P := by
    by_contra! neg
    exact (mul_neg_of_pos_of_neg (pow_pos r.property m) neg).not_ge ((norm_nonneg C).trans low)
  let χ := materialScaledBump (0:X) r
  let f := fun y => (-1/2:ℝ) • C y y
  have sc : ContDiff ℝ ∞ χ := materialScaledBump_contDiff _ _
  have sf : ContDiff ℝ ∞ f := (C.contDiff.clm_apply contDiff_id).const_smul _
  have scale := pow_pos r.property m
  have price : ForcingJet m ell univ Z χ (B/(r:ℝ)^m) := by
    refine ⟨sc.contDiffOn,sc.contDiffOn.of_le (by simp), (div_pos pos scale).le,?_⟩
    intro k hk x _
    change (1:ℝ)^k * ‖iteratedFDeriv ℝ k χ x‖ ≤ _
    rw [one_pow,one_mul]
    rw [le_div_iff₀ scale,mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one r.property.le small hk)
      (norm_nonneg _)).trans ((bump 0 r).2 k hk _ (mem_univ x))
  have q := ForcingJet.bilinear isOpen_univ (subset_univ Z)
    (ContinuousLinearMap.id ℝ (X →L[ℝ] Y)) ContinuousLinearMap.norm_id_le
    (ForcingJet.linear isOpen_univ (subset_univ Z) C base) base
  have inside : ForcingJet m ell univ Z (fun y => χ y • f y) (K*P) := by
    have bill := ForcingJet.product isOpen_univ (subset_univ Z) price
      (ForcingJet.scale isOpen_univ (subset_univ Z) (-1/2:ℝ) q)
    apply bill.increase
    calc
      _ = (K/(r:ℝ)^m)*‖C‖ := by dsimp [K]; ring
      _ ≤ (K/(r:ℝ)^m)*((r:ℝ)^m*P) := mul_le_mul_of_nonneg_left low (div_nonneg kp scale.le)
      _ = K*P := by field_simp [scale.ne']
  refine ⟨inside.smooth,inside.budget.1,mul_nonneg kp pp,?_⟩
  intro k hk x _
  by_cases h : x ∈ Z
  · exact inside.budget.2.2 k hk x h
  have out : x ∉ tsupport χ := by
    rw [show tsupport χ = _ from materialScaledBump_tsupport (0:X) r]
    exact fun hx => h (Metric.closedBall_subset_closedBall (by linarith : 4*(r:ℝ) ≤ 4) hx)
  have gone : (fun y => χ y • f y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp out] with y hy
    simp [hy]
  change (ell:ℝ)^k*‖iteratedFDeriv ℝ k (fun y => χ y • f y) x‖ ≤ _
  rw [(gone.iteratedFDeriv ℝ k).eq_of_nhds]
  exact ((show ForcingJet m ell univ univ (0 : X → Y) 0 from ForcingJet.zero).budget.2.2
    k hk x (mem_univ _)).trans (mul_nonneg kp pp)

#print axioms registered_local_quadratic_fee

set_option maxHeartbeats 5800000 in
theorem registered_local_material {site : Site} (B : FixedGaussianMaterial site)
    (r : Pos) (inside : Metric.closedBall (0:X) (4*(r:ℝ)) ⊆ Function.support B.cutoff) (C : X →L[ℝ] X →L[ℝ] Y)
    (sym : ∀ u v, C u v = C v u) :
    let f := fun y => (-1/2:ℝ) • C y y
    let g := materialScaledBump (0:X) r
    let Z := GaussianPrimary.offset B.center B.width '' B.body
    ∃ T : FixedGaussianMaterial site,
      T.source = B.source ∧ T.center = B.center ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.cutoff = B.cutoff ∧ T.body = B.body ∧
      registeredCoreProfile T false = registeredCoreProfile B false + (fun y => g y • f y) ∧
      registeredCoreProfile T true = registeredCoreProfile B true ∧
      T.nativeReal B.center = B.nativeReal B.center ∧ T.nativeImag B.center = B.nativeImag B.center ∧
      fderiv ℝ T.nativeReal B.center = fderiv ℝ B.nativeReal B.center ∧
      fderiv ℝ T.nativeImag B.center = fderiv ℝ B.nativeImag B.center ∧
      (∀ u v, fderiv ℝ (fderiv ℝ T.nativeReal) B.center v u =
        fderiv ℝ (fderiv ℝ B.nativeReal) B.center v u - C v u) ∧
      ∀ N : ℕ, registeredTransitionShape T N ≤ registeredTransitionShape B N +
        registeredWindowCost (N+1) ⟨1,one_pos⟩ Z (fun y => g y • f y) := by
  intro f g Z
  obtain ⟨sf,fz,df,dd⟩ := registered_core_quadratic C sym
  let Ω := Function.support B.cutoff
  have op : IsOpen Ω := isOpen_ne_fun B.regular.continuous continuous_const
  have sg : ContDiff ℝ ∞ g := materialScaledBump_contDiff _ _
  have gz : g 0 = 1 := materialScaledBump_one (0:X) r (by rw [dist_self]; exact mul_nonneg (by norm_num) r.property.le)
  have sub : tsupport g ⊆ Ω := by rw [show tsupport g = _ from materialScaledBump_tsupport _ _]; exact inside
  let h := fun y => GaussianPrimary.envelope y * B.cutoff y
  have hn (y : X) (hy : y ∈ Ω) : h y ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' hy
  have si : ContDiffOn ℝ ∞ (fun y => (h y)⁻¹) Ω :=
    (GaussianPrimary.envelope_smooth.mul B.regular).contDiffOn.inv hn
  let a := fun y => g y • (h y)⁻¹
  have smooth : ContDiff ℝ ∞ a := Endpoint.ground_cut_extension Ω op _ si g sg sub
  have undo (y : X) : h y * a y = g y := by
    by_cases hy : g y = 0
    · simp [a,hy]
    have nz := hn y (sub (subset_tsupport _ hy))
    change h y * (g y * (h y)⁻¹) = g y
    rw [mul_left_comm,mul_inv_cancel₀ nz,mul_one]
  let T : FixedGaussianMaterial site := {B with
    cosine := B.cosine + (fun y => a y • f y)
    cosine_regular := B.cosine_regular.add (smooth.smul sf)}
  let P := registeredCoreProfile B false
  let A := fun y => g y • f y
  have sp : ContDiff ℝ ∞ P :=
    GaussianPrimary.envelope_smooth.smul (B.regular.smul B.cosine_regular)
  have sa : ContDiff ℝ ∞ A := sg.smul sf
  have re : registeredCoreProfile T false = P + A := by
    funext y
    change GaussianPrimary.envelope y • (B.cutoff y • (B.cosine y + a y • f y)) =
      GaussianPrimary.envelope y • (B.cutoff y • B.cosine y) + g y • f y
    rw [smul_add,smul_add,smul_smul (B.cutoff y) (a y),
      smul_smul (GaussianPrimary.envelope y) (B.cutoff y * a y),← mul_assoc]
    rw [show GaussianPrimary.envelope y * B.cutoff y = h y from rfl,undo]
  have im : registeredCoreProfile T true = registeredCoreProfile B true := rfl
  have fv : f 0 = 0 := fz
  have fd : fderiv ℝ f 0 = 0 := df
  have val : T.realShape 0 = B.realShape 0 := by
    change B.cutoff 0 • (B.cosine 0 + a 0 • f 0) = _
    rw [fv,smul_zero,add_zero] <;> rfl
  have der : fderiv ℝ T.realShape 0 = fderiv ℝ B.realShape 0 := by
    have cp := B.cosine_regular.differentiable (by simp) (0:X)
    have cf := sf.differentiable (by simp) (0:X)
    have cut := B.regular.differentiable (by simp) (0:X)
    change fderiv ℝ (fun y => B.cutoff y • (B.cosine y + a y • f y)) 0 =
      fderiv ℝ (fun y => B.cutoff y • B.cosine y) 0
    have da := smooth.differentiable (by simp) (0:X)
    have aa : HasFDerivAt (fun y => a y • f y) 0 0 := by
      simpa [fv,fd] using da.hasFDerivAt.smul cf.hasFDerivAt
    have joint : HasFDerivAt (fun y => B.cosine y + a y • f y) (fderiv ℝ B.cosine 0) 0 := by
      simpa using cp.hasFDerivAt.add aa
    rw [fderiv_fun_smul cut joint.differentiableAt,fderiv_fun_smul cut cp,joint.fderiv,fv]
    simp
  have vel (u : X) :
      fderiv ℝ T.nativeReal B.center u = fderiv ℝ B.nativeReal B.center u ∧
      fderiv ℝ T.nativeImag B.center u = fderiv ℝ B.nativeImag B.center u := by
    have pos (U : FixedGaussianMaterial site) :=
      GaussianPrimary.position_derivatives U.frequency U.realShape U.imagShape U.width.property.ne'
        U.center 0 u ((U.regular.smul U.cosine_regular).differentiable (by simp) 0)
        ((U.regular.smul U.sine_regular).differentiable (by simp) 0)
    have a := pos T
    have b := pos B
    simp only [smul_zero,add_zero,GaussianPrimary.realRow,GaussianPrimary.imagRow,
      GaussianPrimary.envelopeRow] at a b
    rw [der,val] at a
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  refine ⟨T,rfl,rfl,rfl,rfl,rfl,rfl,re,im,?_,?_,ContinuousLinearMap.ext (fun u => (vel u).1),
    ContinuousLinearMap.ext (fun u => (vel u).2),?_,?_⟩
  · change GaussianPrimary.realPosition B.frequency T.realShape B.imagShape B.center B.width B.center = _
    unfold FixedGaussianMaterial.nativeReal
    simp only [GaussianPrimary.realPosition,GaussianPrimary.positionAmplitude,
      GaussianPrimary.offset,sub_self,smul_zero,val]
  · change GaussianPrimary.imagPosition B.frequency T.realShape B.imagShape B.center B.width B.center = _
    unfold FixedGaussianMaterial.nativeImag
    simp only [GaussianPrimary.imagPosition,GaussianPrimary.positionAmplitude,
      GaussianPrimary.offset,sub_self,smul_zero,val]
  · intro u v
    have acc : fderiv ℝ (fderiv ℝ A) 0 v u = -C v u := by
      rw [show fderiv ℝ (fderiv ℝ A) 0 v u = _ from registered_core_smul g f 0 u v sg sf,
        gz,one_smul,fv,fd]
      simpa using dd u v
    have sum : fderiv ℝ (P + A) = fderiv ℝ P + fderiv ℝ A := funext fun y =>
      fderiv_add (sp.differentiable (by simp) y) (sa.differentiable (by simp) y)
    have h := registered_core_acceleration T u v
    have j := registered_core_acceleration B u v
    dsimp only at h j
    rw [re,im,sum,fderiv_add ((sp.fderiv_right (m:=∞) (by simp)).differentiable (by simp) 0)
      ((sa.fderiv_right (m:=∞) (by simp)).differentiable (by simp) 0),
      ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,acc,Pi.add_apply,
      show A 0 = 0 by simp [A,fv],add_zero] at h
    change fderiv ℝ (fderiv ℝ T.nativeReal) T.center v u = _
    rw [h,j]
    change _ = (fderiv ℝ (fderiv ℝ P) 0 v u - _ - _) - _
    dsimp only [T,P] <;> abel
  intro N
  let ell : Pos := ⟨1,one_pos⟩
  have so : ContDiff ℝ ∞ (GaussianPrimary.offset B.center B.width) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact Z :=
    (primaryCutoffBody_compact B.cutoff B.compact B.center B.width).image so.continuous
  have base := (registered_window_jet (N+1) ell Z univ P compact isOpen_univ
    (subset_univ _) sp.contDiffOn).1
  have extra := (registered_window_jet (N+1) ell Z univ A compact isOpen_univ
    (subset_univ _) sa.contDiffOn).1
  have plus := ForcingJet.add isOpen_univ (subset_univ Z) base extra
  have cap := (registered_window_jet (N+1) ell Z univ (P+A) compact isOpen_univ
    (subset_univ _) (sp.add sa).contDiffOn).2 _ plus
  change max (registeredWindowCost (N+1) ell Z (registeredCoreProfile T false))
    (registeredWindowCost (N+1) ell Z (registeredCoreProfile T true)) ≤ _
  rw [re,im]
  exact max_le (cap.trans (add_le_add (le_max_left _ _) le_rfl))
    ((le_max_right _ _).trans (le_add_of_nonneg_right extra.budget.2.1))

#print axioms registered_local_material


theorem registered_profile_global {site : Site} (B : FixedGaussianMaterial site)
    (m : ℕ) (im : Bool) :
    let P := registeredCoreProfile B im
    let S := registeredTransitionShape B m
    (∀ x ∉ tsupport B.cutoff, P =ᶠ[𝓝 x] 0) ∧
      ForcingJet (m+1) ⟨1,one_pos⟩ univ univ P S := by
  intro P S
  have off (x : X) (hx : x ∉ tsupport B.cutoff) : P =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    cases im <;> simp [P,registeredCoreProfile,FixedGaussianMaterial.realShape,
      FixedGaussianMaterial.imagShape,hy]
  let Z := GaussianPrimary.offset B.center B.width '' B.body
  have so : ContDiff ℝ ∞ (GaussianPrimary.offset B.center B.width) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact Z :=
    (primaryCutoffBody_compact B.cutoff B.compact B.center B.width).image so.continuous
  have sp : ContDiff ℝ ∞ P := by
    cases im
    · exact GaussianPrimary.envelope_smooth.smul (B.regular.smul B.cosine_regular)
    · exact GaussianPrimary.envelope_smooth.smul (B.regular.smul B.sine_regular)
  let ell : Pos := ⟨1,one_pos⟩
  have price : registeredWindowCost (m+1) ell Z P ≤ S := by
    cases im
    · exact le_max_left _ _
    · exact le_max_right _ _
  have old := (registered_window_jet (m+1) ell Z univ P compact isOpen_univ
    (subset_univ _) sp.contDiffOn).1.increase price
  refine ⟨off,old.smooth,old.budget.1,old.budget.2.1,?_⟩
  intro k hk x _
  by_cases h : x ∈ tsupport B.cutoff
  · exact old.budget.2.2 k hk x ⟨B.center + (B.width:ℝ) • x,⟨x,h,rfl⟩,
      GaussianPrimary.offset_centered B.width.property.ne' B.center x⟩
  rw [((off x h).iteratedFDeriv ℝ k).eq_of_nhds]
  exact ((show ForcingJet (m+1) ell univ univ (0 : X → Y) 0 from ForcingJet.zero).budget.2.2
    k hk x (mem_univ _)).trans old.budget.2.1

theorem registered_velocity_gain {site : Site} (B : FixedGaussianMaterial site)
    (m : ℕ) (r : Pos)
    («near» : 1 ≤ 8*(r:ℝ) ∨ ∃ a : X, ‖a‖ ≤ 8*(r:ℝ) ∧ a ∉ tsupport B.cutoff) :
    ‖fderiv ℝ B.nativeReal B.center‖ ≤ (r:ℝ)^m *
      (8^m * ((B.width:ℝ)+‖B.frequency‖) * registeredTransitionShape B m) := by
  let P := registeredCoreProfile B false
  let Q := registeredCoreProfile B true
  let S := registeredTransitionShape B m
  let d := (B.width:ℝ)
  have sp : ContDiff ℝ ∞ P :=
    GaussianPrimary.envelope_smooth.smul (B.regular.smul B.cosine_regular)
  have sq : ContDiff ℝ ∞ Q :=
    GaussianPrimary.envelope_smooth.smul (B.regular.smul B.sine_regular)
  obtain ⟨po,pj⟩ := registered_profile_global B m false
  obtain ⟨qo,qj⟩ := registered_profile_global B m true
  have sn : 0 ≤ S := pj.budget.2.1
  have rr : 0 < 8*(r:ℝ) := mul_pos (by norm_num) r.property
  let A := (8*(r:ℝ))^m*S
  have pay : ‖fderiv ℝ P 0‖ ≤ A ∧ ‖Q 0‖ ≤ A := by
    rcases «near» with far | ⟨a,ha,gone⟩
    · have big : S ≤ A := le_mul_of_one_le_left sn (one_le_pow₀ far)
      constructor
      · apply le_trans _ big
        simpa [norm_iteratedFDeriv_one] using pj.budget.2.2 1 (by omega) 0 (mem_univ _)
      · apply le_trans _ big
        simpa [norm_iteratedFDeriv_zero] using qj.budget.2.2 0 (by omega) 0 (mem_univ _)
    have inside : (0:X) ∈ Metric.closedBall a (8*(r:ℝ)) := by simpa [Metric.mem_closedBall] using ha
    have dp : fderiv ℝ P =ᶠ[𝓝 a] 0 := by
      filter_upwards [(po a gone).fderiv (𝕜:=ℝ)] with y hy
      simpa [P] using hy
    constructor
    · refine registered_dead_gain m _ (sp.fderiv_right (m:=∞) (by simp)) a dp _ rr.le S sn ?_ 0 inside
      intro y _
      rw [norm_iteratedFDeriv_fderiv]
      simpa using pj.budget.2.2 (m+1) le_rfl y (mem_univ _)
    · refine registered_dead_gain m Q sq a (qo a gone) _ rr.le S sn ?_ 0 inside
      intro y _
      simpa using qj.budget.2.2 m (by omega) y (mem_univ _)
  have read (u : X) : fderiv ℝ B.nativeReal B.center u =
      d • fderiv ℝ P 0 u - B.frequency u • Q 0 := by
    have cp : DifferentiableAt ℝ B.realShape 0 := (B.regular.smul B.cosine_regular).differentiable (by simp) (0:X)
    have cq : DifferentiableAt ℝ B.imagShape 0 := (B.regular.smul B.sine_regular).differentiable (by simp) (0:X)
    have h := (GaussianPrimary.position_derivatives B.frequency B.realShape B.imagShape
      B.width.property.ne' B.center 0 u cp cq).1
    have dp : fderiv ℝ P 0 = fderiv ℝ B.realShape 0 := by
      change fderiv ℝ (fun y => GaussianPrimary.envelope y • B.realShape y) 0 = _
      rw [fderiv_fun_smul (GaussianPrimary.envelope_smooth.differentiable (by simp) 0) cp]
      ext v : 1
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply,GaussianPrimary.envelope_derivative]
      simp [GaussianPrimary.envelope]
    rw [dp]
    simpa [d,Q,registeredCoreProfile,GaussianPrimary.phase,GaussianPrimary.realRow,
      GaussianPrimary.envelopeRow,GaussianPrimary.envelope] using h
  have dp : 0 < d := B.width.property
  have an : 0 ≤ A := (norm_nonneg _).trans pay.2
  change _ ≤ (r:ℝ)^m * (8^m * (d + ‖B.frequency‖) * S)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [read]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos dp]
  have a := ((fderiv ℝ P 0).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right pay.1 (norm_nonneg _))
  exact (add_le_add (mul_le_mul_of_nonneg_left a dp.le)
    (mul_le_mul (B.frequency.le_opNorm u) pay.2 (norm_nonneg _) (by positivity))).trans
    (by dsimp only [A]; rw [mul_pow]; exact le_of_eq (by ring))

#print axioms registered_velocity_gain

/-- Only the inner unit ball matters. Zeros in its interior must be
boundary points of the closed support, as for a physical round bump. -/
theorem registered_live_radius {site : Site} (B : FixedGaussianMaterial site)
    (live : B.cutoff 0 ≠ 0)
    (regular : interior (tsupport B.cutoff) ∩ Metric.ball 0 1 ⊆ Function.support B.cutoff) :
    ∃ r : Pos, (r:ℝ) ≤ 1 ∧ Metric.closedBall (0:X) (4*(r:ℝ)) ⊆ Function.support B.cutoff ∧
      (1 ≤ 8*(r:ℝ) ∨ ∃ a : X, ‖a‖ ≤ 8*(r:ℝ) ∧ a ∉ tsupport B.cutoff) := by
  let S := {t : ℝ | t ≤ 1 ∧ Metric.closedBall (0:X) (4*t) ⊆ Function.support B.cutoff}
  have bd : BddAbove S := ⟨1,fun _ h => h.1⟩
  have op : IsOpen (Function.support B.cutoff) := isOpen_ne_fun B.regular.continuous continuous_const
  obtain ⟨t,tp,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (show (0:X) ∈ Function.support B.cutoff from live))
  have hit : min 1 (t/8) ∈ S := by
    refine ⟨min_le_left _ _,(Metric.closedBall_subset_ball ?_).trans sub⟩
    linarith [min_le_right (1:ℝ) (t/8)]
  have pos : 0 < sSup S := (show 0 < min 1 (t/8) by positivity).trans_le (le_csSup bd hit)
  have take : ∃ r ∈ S, 2*sSup S < 3*r := by
    by_contra! h
    have low : sSup S ≤ 2*sSup S/3 := csSup_le ⟨_,hit⟩ (fun r hr => by linarith [h r hr])
    linarith
  obtain ⟨r,hr,good⟩ := take
  have rp : 0 < r := by linarith
  refine ⟨⟨r,rp⟩,hr.1,hr.2,?_⟩
  change 1 ≤ 8*r ∨ ∃ a : X, ‖a‖ ≤ 8*r ∧ a ∉ tsupport B.cutoff
  by_cases large : 1 ≤ 8*r
  · exact Or.inl large
  right
  by_contra! full
  have cover : Metric.ball (0:X) (8*r) ⊆ tsupport B.cutoff := by
    intro a ha
    exact full a (by simpa only [dist_zero_right] using (Metric.mem_ball.mp ha).le)
  have bigger : 3*r/2 ∈ S := by
    refine ⟨by linarith,fun a ha => regular ⟨?_,?_⟩⟩
    · exact interior_maximal cover Metric.isOpen_ball
        (Metric.closedBall_subset_ball (by linarith : 4*(3*r/2) < 8*r) ha)
    · exact Metric.closedBall_subset_ball (by linarith : 4*(3*r/2) < 1) ha
  linarith [le_csSup bd bigger]

#print axioms registered_live_radius

private theorem registered_bend_size (J «D» : X →L[ℝ] Y) (H E : X →L[ℝ] X →L[ℝ] Y)
    (off : ∀ u v, J.adjoint (E u v) = 0) :
    ‖registeredCoreBend J «D» H E‖ ≤ ‖freeGramRightInverse J‖*‖«D»‖*‖H‖ := by
  let R := freeGramRightInverse J
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖R («D».adjoint (H u v)) + R (J.adjoint (E u v))‖ ≤ _
  rw [off,map_zero,add_zero]
  have b := ((H u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg v))
  have g := («D».adjoint.le_opNorm (H u v)).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  rw [ContinuousLinearMap.adjoint.norm_map] at g
  exact (R.le_opNorm _).trans ((mul_le_mul_of_nonneg_left g (norm_nonneg _)).trans
    (by dsimp only [R]; exact le_of_eq (by ring)))

set_option maxHeartbeats 12500000 in
/-- A uniform repair with no minimum positive mask value. The original
profile fee is used at one additional derivative, on the original body. -/
theorem registered_uniform_repair (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {site : Site} (B : FixedGaussianMaterial site),
    B.cutoff 0 ≠ 0 →
    (interior (tsupport B.cutoff) ∩ Metric.ball 0 1 ⊆ Function.support B.cutoff) →
    let z := B.center
    let F := site.reference ∘ (B.chart.symm : X → M)
    let J := fderiv ℝ F z
    let H₀ := fderiv ℝ (fderiv ℝ F) z
    Function.Injective J → (∀ x u, inner ℝ (J u) (B.nativeReal x) = 0) →
    ∃ T : FixedGaussianMaterial site,
      T.source = B.source ∧ T.center = z ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.cutoff = B.cutoff ∧ T.body = B.body ∧
      T.nativeReal z = B.nativeReal z ∧ T.nativeImag z = B.nativeImag z ∧
      fderiv ℝ T.nativeReal z = fderiv ℝ B.nativeReal z ∧
      fderiv ℝ T.nativeImag z = fderiv ℝ B.nativeImag z ∧
      registeredTransitionShape T N ≤ registeredTransitionShape B N +
        K*(‖freeGramRightInverse J‖ * ((B.width:ℝ)+‖B.frequency‖) *
          registeredTransitionShape B (N+1) * ‖H₀‖) ∧
      ∀ δ u w, ForcingJet 1 δ T.chart.target {z}
        (T.spatialSite.sourceProjection site.reference site.σ u w) 0 := by
  obtain ⟨K,kp,buy⟩ := registered_local_quadratic_fee (n:=n) (N+1)
  refine ⟨K*8^(N+1),by positivity,?_⟩
  intro site B live regular z F J H₀ inj ortho
  obtain ⟨r,small,inside,«near»⟩ := registered_live_radius B live regular
  let «D» := fderiv ℝ B.nativeReal z
  let E := fderiv ℝ (fderiv ℝ B.nativeReal) z
  let C := registeredCoreBend J «D» H₀ E
  have mem : z ∈ B.body := ⟨0,subset_tsupport _ live,by simp [z]⟩
  have sf : ContDiffOn ℝ ∞ F B.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas B.spatialSite.maximal)).contDiffOn
  have h : ∀ u v, H₀ u v = H₀ v u :=
    ((sf.contDiffAt (B.chart.open_target.mem_nhds (B.target mem))).isSymmSndFDerivAt (by simp)).eq
  have sv : ContDiff ℝ ∞ B.nativeReal := B.spatialSite.local_smooth.1
  have e : ∀ u v, E u v = E v u :=
    ((sv.contDiffAt (x:=z)).isSymmSndFDerivAt (by simp)).eq
  have sym : ∀ u v, C u v = C v u := by
    intro u v
    let L := freeGramRightInverse J
    change L («D».adjoint (H₀ u v)) + L (J.adjoint (E u v)) =
      L («D».adjoint (H₀ v u)) + L (J.adjoint (E v u))
    rw [h u v,e u v]
  have normal (u v x : X) : inner ℝ (J u) (fderiv ℝ B.nativeReal x v) = 0 := by
    have off : (fun y => inner ℝ (J u) (B.nativeReal y)) = (fun _ => (0:ℝ)) :=
      funext fun y => ortho y u
    have null : fderiv ℝ (fun y => inner ℝ (J u) (B.nativeReal y)) x v = 0 := by rw [off]; simp
    rw [fderiv_inner_apply ℝ (differentiableAt_const (J u)) (sv.differentiable (by simp) x)] at null
    simpa using null
  have acc (u v : X) : J.adjoint (E u v) = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    rw [J.adjoint_inner_left,real_inner_comm]
    let l := J.adjoint (E u v)
    have off : (fun t => inner ℝ (J l) (fderiv ℝ B.nativeReal t v)) =
        (fun _ => (0:ℝ)) := funext (normal l v)
    have dr := (sv.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
    have null : fderiv ℝ (fun t => inner ℝ (J l) (fderiv ℝ B.nativeReal t v)) z u = 0 := by
      rw [off]; simp
    rw [fderiv_inner_apply ℝ (differentiableAt_const (J l)) (dr.clm_apply (differentiableAt_const v)),
      fderiv_clm_apply dr (differentiableAt_const v)] at null
    simpa [l,E] using null
  let P := ‖freeGramRightInverse J‖ * ((B.width:ℝ)+‖B.frequency‖) *
    registeredTransitionShape B (N+1) * ‖H₀‖
  have size : ‖C‖ ≤ (r:ℝ)^(N+1)*(8^(N+1)*P) := by
    have vv := registered_velocity_gain B (N+1) r «near»
    exact (registered_bend_size J «D» H₀ E acc).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vv (norm_nonneg _))
        (norm_nonneg _)).trans (by dsimp only [P]; exact le_of_eq (by ring)))
  have fee := buy r small C _ size
  obtain ⟨T,home,center,width,frequency,cut,body,_,_,vr,vi,dr,di,dd,price⟩ :=
    registered_local_material B r inside C sym
  refine ⟨T,home,center,width,frequency,cut,body,vr,vi,dr,di,?_,?_⟩
  · apply (price N).trans
    apply add_le_add le_rfl
    let Z := GaussianPrimary.offset z B.width '' B.body
    have so : ContDiff ℝ ∞ (GaussianPrimary.offset z B.width) :=
      (contDiff_id.sub contDiff_const).const_smul _
    have compact : IsCompact Z :=
      (primaryCutoffBody_compact B.cutoff B.compact z B.width).image so.continuous
    have cap := (registered_window_jet (N+1) ⟨1,one_pos⟩ Z univ _ compact isOpen_univ
      (subset_univ _) fee.smooth).2 _ ⟨fee.smooth,fee.budget.1,fee.budget.2.1,
      fun k hk y _ => fee.budget.2.2 k hk y (mem_univ _)⟩
    exact cap.trans (le_of_eq (mul_assoc K (8^(N+1)) P).symm)
  have chart : T.chart = B.chart := by rw [FixedGaussianMaterial.chart,home] <;> rfl
  have ready := registered_core_projection T (by rw [cut]; exact live)
  dsimp only at ready
  rw [chart,center,dr] at ready
  intro δ u w
  rw [chart]
  refine ready (fun l k => normal l k z) ?_ δ u w
  intro a b c
  rw [dd a b]
  exact registered_core_bend J «D» H₀ E inj a b c

#print axioms registered_uniform_repair

private theorem registered_round_live (a b : X → ℝ) (p z : X) (w d : Pos)
    (round : Function.support a = Metric.ball p (4*(w:ℝ)))
    (unit : ∀ y : X, ‖y‖ < 1 → b y = 1) :
    let f := fun y => a (z+(d:ℝ) • y)*b y
    interior (tsupport f) ∩ Metric.ball 0 1 ⊆ Function.support f := by
  intro f
  let c := (d:ℝ)⁻¹ • (p-z)
  let r := 4*(w:ℝ)/(d:ℝ)
  have same (x : X) : dist (z+(d:ℝ) • x) p = dist x c * (d:ℝ) := by
    have rel : z+(d:ℝ) • x-p = (d:ℝ) • (x-c) := by
      rw [smul_sub,show (d:ℝ) • c = p-z from smul_inv_smul₀ d.property.ne' _]
      abel
    rw [dist_eq_norm,rel,norm_smul,Real.norm_eq_abs,abs_of_pos d.property,dist_eq_norm,mul_comm]
  have hit (x : X) : a (z+(d:ℝ) • x) ≠ 0 ↔ x ∈ Metric.ball c r := by
    change z+(d:ℝ) • x ∈ Function.support a ↔ _
    rw [round,Metric.mem_ball,same,Metric.mem_ball]
    exact (lt_div_iff₀ d.property).symm
  have sub : tsupport f ⊆ Metric.closedBall c r := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    change a (z+(d:ℝ) • x)*b x ≠ 0 at hx
    exact Metric.ball_subset_closedBall ((hit x).mp (left_ne_zero_of_mul hx))
  intro x hx
  have h := interior_mono sub hx.1
  have rp : 0 < r := div_pos (mul_pos (by norm_num) w.property) d.property
  rw [interior_closedBall c rp.ne'] at h
  change a (z+(d:ℝ) • x)*b x ≠ 0
  exact mul_ne_zero ((hit x).mpr h) (by rw [unit x (by simpa [Metric.mem_ball] using hx.2)]; norm_num)

theorem ReachedGaussianPartition.registered_round_mask (i : ↥E₀.labels) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    Function.support (materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)) =
      Metric.ball (R i.val).center (4*(w:ℝ)) := by
  obtain ⟨hw,_,buffer,cover,_,_,law⟩ := bumps
  let e := site.chart (owner i.val)
  let q := fun j : ↥E₀.labels => materialPhysicalBump (site.chart (owner j.val)) (R j.val).center w
  have buf : Metric.closedBall (R i.val).center (4*(w:ℝ)) ⊆ e.target :=
    (buffer i).trans inter_subset_right
  have eq : materialChartPart e (q i) = materialScaledBump (R i.val).center w :=
    materialPhysicalBump_chart e _ w buf
  rw [← materialScaledBump_support (R i.val).center w,← eq]
  ext x : 1
  change materialChartPart e (E₀.amplitude R i) x ≠ 0 ↔ materialChartPart e (q i) x ≠ 0
  by_cases hx : x ∈ e.target
  · rw [materialChartPart_on_target e _ hx,materialChartPart_on_target e _ hx]
    have pos : 0 < ∑ j, (q j (e.symm x))^2 := by
      obtain ⟨j,hj⟩ := cover (e.symm x)
      have one : q j (e.symm x) = 1 := hj
      exact lt_of_lt_of_le (by rw [one];norm_num : 0 < (q j (e.symm x))^2)
        (Finset.single_le_sum (f:=fun k => (q k (e.symm x))^2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j))
    change E₀.amplitude R i (e.symm x) ≠ 0 ↔ q i (e.symm x) ≠ 0
    have read : E₀.amplitude R i (e.symm x) =
        q i (e.symm x)*(Real.sqrt (∑ j, (q j (e.symm x))^2))⁻¹ := law i _
    rw [read]
    exact ⟨left_ne_zero_of_mul,fun nz => mul_ne_zero nz (inv_ne_zero (Real.sqrt_pos.mpr pos).ne')⟩
  simp [materialChartPart,hx]

#print axioms ReachedGaussianPartition.registered_round_mask


/-- The constant is selected before the amplitude, partition and packet. -/
def registeredJointConstant (N : ℕ) : ℝ :=
  Classical.choose (registered_uniform_repair (M:=M) (n:=n) (L:=L) N)

set_option maxHeartbeats 13000000 in
theorem ReachedGaussianPartition.registered_uniform_atom_at_price (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    let K := registeredJointConstant (M:=M) (n:=n) (L:=L) N₀
    0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count)
    (small : h₀ ≤ 1) {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let θ := atoms.point j
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let B := plan.selected (d:ℝ) good z active θ
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let T := B.masked mask sm
    let F := site.reference ∘ (T.chart.symm : X → M)
    let J := fderiv ℝ F z
    let «D» := fderiv ℝ T.nativeReal z
    let H₀ := fderiv ℝ (fderiv ℝ F) z
    mask z ≠ 0 →
    ∃ U : FixedGaussianMaterial site,
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧
      U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
      U.nativeReal z = T.nativeReal z ∧ U.nativeImag z = T.nativeImag z ∧
      fderiv ℝ U.nativeReal z = «D» ∧ fderiv ℝ U.nativeImag z = fderiv ℝ T.nativeImag z ∧
      registeredTransitionShape U N₀ ≤ registeredTransitionShape T N₀ +
        K*(‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
          registeredTransitionShape T (N₀+1) * ‖H₀‖) ∧
      ∀ (δ : Pos) (u v : X), ForcingJet 1 δ U.chart.target {z}
        (U.spatialSite.sourceProjection site.reference site.σ u v) 0 := by
  intro K
  obtain ⟨kp,buy⟩ := Classical.choose_spec
    (registered_uniform_repair (M:=M) (n:=n) (L:=L) N₀)
  refine ⟨kp,?_⟩
  intro order i a stage par x h₀ band hp admitted z hz atoms j small weight α ha floor
  intro G d Q plan θ good active B mask sm T F J «D» H₀ nonzero
  let A := R i.val
  let field := A.packet.original a
  let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
  let N := fun k => field.angular.realGround k pt
  let mark := (G.menu a).mark θ ((d:ℝ),z)
  let χ := A.ground.cut
  let ρ := Q.radius a d
  have cut : B.cutoff = (fun y => χ (ρ • y)) := rfl
  have atCenter : T.cutoff 0 = mask z := by
    change mask (z+(d:ℝ) • (0:X)) * B.cutoff 0 = mask z
    simp only [cut,smul_zero,add_zero,show χ 0 = 1 from A.ground.unitCut _ (by simp),mul_one]
  have liveCut : T.cutoff 0 ≠ 0 := by rw [atCenter]; exact nonzero
  have live : pt ∈ field.angular.guard := A.packet.phasePoint_mem a θ z (A.subset hz)
  have gate : A.ground.gate z = 1 := (A.ground.plateau z (subset_closure hz)).eq_of_nhds
  have rc : mark.realCoeff 0 = N 0 := by
    change A.ground.gate z • N 0 = N 0
    rw [gate,one_smul]
  have ic : mark.imagCoeff 0 = N 1 := by
    change A.ground.gate z • N 1 = N 1
    rw [gate,one_smul]
  let c := registeredGroundCarrier mark χ ρ d z false
  let s := registeredGroundCarrier mark χ ρ d z true
  have real : B.nativeReal = registeredMovingPosition c (-s) z (mark.realCoeff 0) (mark.imagCoeff 0) 0 := by
    unfold FixedGaussianMaterial.nativeReal FixedGaussianMaterial.realShape FixedGaussianMaterial.imagShape
    rw [cut]
    exact (registered_moving_frozen mark χ (G.menu a).coordinate ρ d z).1
  have pos : T.spatialSite.localReal = (fun y => mask y • (c y • N 0 + (-s y) • N 1)) := by
    funext y
    change T.nativeReal y = _
    rw [show T.nativeReal y = _ from (B.masked_positions mask sm y).1,real,rc,ic]
    simp [registeredMovingPosition]
  have inj : Function.Injective J := by
    intro u v eq
    have bound : α * ‖u-v‖ ≤ ‖((site.scale:ℝ)⁻¹ • J) (u-v)‖ := floor.2 _
    rw [ContinuousLinearMap.smul_apply,map_sub,eq,sub_self,smul_zero,norm_zero] at bound
    by_contra ne
    exact (mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge bound
  have rho : ρ = h₀^par.β := ((physical_band_radius par band).2.2 h₀ hp).1
  have unit (y : X) (hy : ‖y‖ < 1) : B.cutoff y = 1 := by
    rw [cut]
    apply A.ground.unitCut
    rw [norm_smul,Real.norm_eq_abs,rho,abs_of_pos (Real.rpow_pos_of_pos hp _)]
    exact (mul_le_of_le_one_left (norm_nonneg y)
      (Real.rpow_le_one hp.le small par.beta_pos.le)).trans_lt hy
  have regular : interior (tsupport T.cutoff) ∩ Metric.ball 0 1 ⊆ Function.support T.cutoff :=
    registered_round_live mask B.cutoff A.center z w d (E₀.registered_round_mask R i w bumps) unit
  refine buy T liveCut regular inj ?_
  intro y l
  have orth (m : Fin 2) : inner ℝ (J l) (N m) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape m live).2 _ ⟨l,rfl⟩
  change inner ℝ (J l) (T.spatialSite.localReal y) = 0
  rw [pos]
  simp [real_inner_smul_right,inner_add_right,orth]

#print axioms ReachedGaussianPartition.registered_uniform_atom_at_price

set_option maxHeartbeats 13000000 in
theorem ReachedGaussianPartition.registered_uniform_atom (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count)
    (small : h₀ ≤ 1) {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let θ := atoms.point j
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let B := plan.selected (d:ℝ) good z active θ
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let T := B.masked mask sm
    let F := site.reference ∘ (T.chart.symm : X → M)
    let J := fderiv ℝ F z
    let «D» := fderiv ℝ T.nativeReal z
    let H₀ := fderiv ℝ (fderiv ℝ F) z
    mask z ≠ 0 →
    ∃ U : FixedGaussianMaterial site,
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧
      U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
      U.nativeReal z = T.nativeReal z ∧ U.nativeImag z = T.nativeImag z ∧
      fderiv ℝ U.nativeReal z = «D» ∧ fderiv ℝ U.nativeImag z = fderiv ℝ T.nativeImag z ∧
      registeredTransitionShape U N₀ ≤ registeredTransitionShape T N₀ +
        K*(‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
          registeredTransitionShape T (N₀+1) * ‖H₀‖) ∧
      ∀ (δ : Pos) (u v : X), ForcingJet 1 δ U.chart.target {z}
        (U.spatialSite.sourceProjection site.reference site.σ u v) 0 := by
  exact ⟨registeredJointConstant (M:=M) (n:=n) (L:=L) N₀,E₀.registered_uniform_atom_at_price R N₀ w bumps⟩

#print axioms ReachedGaussianPartition.registered_uniform_atom

/-- The full joint projection before taking any operator norm, extended
by zero where the true position has vanished. -/
def registeredJointForm {site : Site} (T : FixedGaussianMaterial site) (y : X) : ChartForm X :=
  let F := site.reference ∘ (T.chart.symm : X → M)
  let L := ((ContinuousLinearMap.compL ℝ X Y ℝ).flip (fderiv ℝ T.nativeReal y)).comp
    ((innerSL ℝ).comp (fderiv ℝ F y))
  site.σ⁻¹ • (L + L.flip)

theorem registered_joint_form_data {site : Site} (T : FixedGaussianMaterial site) :
    let A := registeredJointForm T
    ContDiff ℝ ∞ A ∧ (∀ x ∉ T.body, A =ᶠ[𝓝 x] 0) ∧
    ∀ u v, EqOn (T.spatialSite.sourceProjection site.reference site.σ u v)
      (fun y => A y u v) T.chart.target := by
  intro A
  let F := site.reference ∘ (T.chart.symm : X → M)
  let V := T.nativeReal
  have sf : ContDiffOn ℝ ∞ F T.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas T.spatialSite.maximal)).contDiffOn
  have sv : ContDiff ℝ ∞ V := T.spatialSite.local_smooth.1
  have eq (u v y : X) : A y u v = site.σ⁻¹ *
      (inner ℝ (fderiv ℝ F y u) (fderiv ℝ V y v) +
       inner ℝ (fderiv ℝ F y v) (fderiv ℝ V y u)) := rfl
  have off (x : X) (hx : x ∉ T.body) : A =ᶠ[𝓝 x] 0 := by
    have gone : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hx (T.spatialSite.local_support.1 h))
    filter_upwards [gone.fderiv (𝕜:=ℝ)] with y hy
    have zero : fderiv ℝ V y = 0 := by simpa using hy
    ext u v : 2
    simp [eq,zero]
  have sa : ContDiffOn ℝ ∞ A T.chart.target := by
    have sr := sf.fderiv_of_isOpen T.chart.open_target (m:=∞) (by simp)
    have sd : ContDiffOn ℝ ∞ (fderiv ℝ V) T.chart.target :=
      (sv.fderiv_right (m:=∞) (by simp)).contDiffOn
    have pair (u v : X) : ContDiffOn ℝ ∞
        (fun y => inner ℝ (fderiv ℝ F y u) (fderiv ℝ V y v)) T.chart.target :=
      (sr.clm_apply contDiffOn_const).inner ℝ (sd.clm_apply contDiffOn_const)
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    exact ((pair u v).add (pair v u)).const_smul site.σ⁻¹
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,off,?_⟩
  · intro y
    by_cases hy : y ∈ T.body
    · exact sa.contDiffAt (T.chart.open_target.mem_nhds (T.target hy))
    · exact contDiffAt_const.congr_of_eventuallyEq (off y hy)
  intro u v y hy
  rw [primaryGaussianProjection_metric T.spatialSite site.reference site.smooth site.σ y u v hy]
  have df := (sf.contDiffAt (T.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
  have read := (increments_inducedMetric_hasDerivAt F V y u v df (sv.differentiable (by simp) y)).deriv
  change incrementsCoordinateMetricVariation F V y u v = _ at read
  change site.σ⁻¹ * incrementsCoordinateMetricVariation F V y u v = A y u v
  rw [read,real_inner_comm (fderiv ℝ V y u) (fderiv ℝ F y v),eq] <;> rfl

private theorem registered_joint_zero {site : Site} (T : FixedGaussianMaterial site)
    (z : X) (inside : z ∈ T.body)
    (core : ∀ δ u v, ForcingJet 1 δ T.chart.target {z}
      (T.spatialSite.sourceProjection site.reference site.σ u v) 0) :
    registeredJointForm T z = 0 ∧ fderiv ℝ (registeredJointForm T) z = 0 := by
  let A := registeredJointForm T
  obtain ⟨sa,_,read⟩ := registered_joint_form_data T
  have pair (u v : X) : ForcingJet 1 ⟨1,one_pos⟩ T.chart.target {z} (fun y => A y u v) 0 :=
    ForcingJet.congr T.chart.open_target (singleton_subset_iff.mpr (T.target inside))
      (core _ u v) (read u v).symm
  constructor
  · ext u v : 2
    have h := (pair u v).budget.2.2 0 (by decide) z (mem_singleton z)
    simpa [norm_iteratedFDeriv_zero] using h
  ext w u v : 3
  have h := (pair u v).budget.2.2 1 le_rfl z (mem_singleton z)
  have zero : fderiv ℝ (fun y => A y u v) z = 0 := by
    simpa [norm_iteratedFDeriv_one] using h
  have da : DifferentiableAt ℝ A z := sa.differentiable (by simp) z
  have atW := DFunLike.congr_fun zero w
  rw [fderiv_clm_apply (da.clm_apply (differentiableAt_const u)) (differentiableAt_const v),
    fderiv_clm_apply da (differentiableAt_const u)] at atW
  simpa [A] using atW

/-- A true all-orders, off-center estimate. Both missing low orders
are paid by the same joint second derivative on the original body. -/
def registeredJointCurvature {site : Site} (T : FixedGaussianMaterial site)
    (m : ℕ) (δ : Pos) : ℝ :=
  registeredWindowCost (m-2) δ T.body (fderiv ℝ (fderiv ℝ (registeredJointForm T)))

set_option maxHeartbeats 5800000 in
theorem registered_joint_off_center_of_zero {site : Site} (T : FixedGaussianMaterial site)
    (z : X) (zero : registeredJointForm T z = 0 ∧ fderiv ℝ (registeredJointForm T) z = 0)
    (m : ℕ) (δ : Pos) :
    let K := registeredJointCurvature T m δ
    0 ≤ K ∧ ∀ x ∈ T.body, ∀ u v : X, ForcingJet m δ T.chart.target {x}
      (T.spatialSite.sourceProjection site.reference site.σ u v)
      ((max (dist x z) (δ:ℝ))^2 * K * (‖u‖*‖v‖)) := by
  intro K
  let A := registeredJointForm T
  obtain ⟨sa,off,read⟩ := registered_joint_form_data T
  obtain ⟨a₀,a₁⟩ := zero
  have sd : ContDiff ℝ ∞ (fderiv ℝ A) := sa.fderiv_right (m:=∞) (by simp)
  have se := sd.fderiv_right (m:=∞) (by simp)
  have compact : IsCompact T.body := primaryCutoffBody_compact T.cutoff T.compact T.center T.width
  have jet : ForcingJet (m-2) δ univ T.body (fderiv ℝ (fderiv ℝ A)) K :=
    (registered_window_jet (m-2) δ _ _ _ compact isOpen_univ (subset_univ _) se.contDiffOn).1
  have kp := jet.budget.2.1
  have bound (y : X) : ‖fderiv ℝ (fderiv ℝ A) y‖ ≤ K := by
    by_cases hy : y ∈ T.body
    · simpa [norm_iteratedFDeriv_zero] using jet.budget.2.2 0 (by omega) y hy
    have e : fderiv ℝ A =ᶠ[𝓝 y] 0 := by
      filter_upwards [(off y hy).fderiv (𝕜:=ℝ)] with t ht
      simpa [A] using ht
    rw [e.fderiv_eq]
    simpa using kp
  refine ⟨kp,?_⟩
  intro x hx u v
  let r := max (dist x z) (δ:ℝ)
  have rp : 0 < r := δ.property.trans_le (le_max_right _ _)
  have hit : x ∈ Metric.closedBall z r := Metric.mem_closedBall.mpr (le_max_left _ _)
  have low (y : X) (hy : y ∈ Metric.closedBall z r) : ‖fderiv ℝ A y‖ ≤ K*r := by
    have h := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => sd.differentiable (by simp) t) (fun t _ => bound t)
      (Metric.mem_closedBall_self rp.le) hy
    rw [show fderiv ℝ A z = 0 from a₁,sub_zero,← dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) kp)
  have base : ‖A x‖ ≤ r^2*K := by
    have h := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => sa.differentiable (by simp) t) low (Metric.mem_closedBall_self rp.le) hit
    rw [show A z = 0 from a₀,sub_zero,← dist_eq_norm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hit)
      (mul_nonneg kp rp.le)).trans (le_of_eq (by ring)))
  have sub := singleton_subset_iff.mpr (T.target hx)
  have paid : ForcingJet m δ T.chart.target {x} A (r^2*K) := by
    refine ⟨sa.contDiffOn,sa.contDiffOn.of_le (by simp),by positivity,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    have small : (δ:ℝ) ≤ r := le_max_right _ _
    match k, hk with
    | 0, _ => simpa [norm_iteratedFDeriv_zero] using base
    | 1, _ =>
      rw [norm_iteratedFDeriv_one,pow_one]
      exact (mul_le_mul small (low x hit) (norm_nonneg _) rp.le).trans (le_of_eq (by ring))
    | k+2, hk =>
      rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,pow_add]
      have cap := jet.budget.2.2 k (by omega) x hx
      rw [mul_comm ((δ:ℝ)^k) ((δ:ℝ)^2),mul_assoc]
      exact (mul_le_mul (pow_le_pow_left₀ δ.property.le small 2) cap
          (mul_nonneg (pow_nonneg δ.property.le _) (norm_nonneg _)) (sq_nonneg _))
  exact ForcingJet.congr T.chart.open_target sub
    (ForcingJet.bilinear_component T.chart.open_target sub paid u v) (read u v)

#print axioms registered_joint_off_center_of_zero

set_option maxHeartbeats 5800000 in
theorem registered_joint_off_center {site : Site} (T : FixedGaussianMaterial site)
    (z : X) (inside : z ∈ T.body)
    (core : ∀ δ u v, ForcingJet 1 δ T.chart.target {z}
      (T.spatialSite.sourceProjection site.reference site.σ u v) 0)
    (m : ℕ) (δ : Pos) :
    let K := registeredJointCurvature T m δ
    0 ≤ K ∧ ∀ x ∈ T.body, ∀ u v : X, ForcingJet m δ T.chart.target {x}
      (T.spatialSite.sourceProjection site.reference site.σ u v)
      ((max (dist x z) (δ:ℝ))^2 * K * (‖u‖*‖v‖)) := by
  exact registered_joint_off_center_of_zero T z (registered_joint_zero T z inside core) m δ

#print axioms registered_joint_off_center

/-- Every order of the joint form vanishes on the closure of the
complement of the body, including its boundary in the chart. -/
theorem registered_joint_boundary {site : Site} (T : FixedGaussianMaterial site)
    (z : X) (hz : z ∈ T.chart.target) (edge : z ∉ interior T.body) :
    ∀ (m : ℕ) (δ : Pos) (u v : X), ForcingJet m δ T.chart.target {z}
      (T.spatialSite.sourceProjection site.reference site.σ u v) 0 := by
  let A := registeredJointForm T
  obtain ⟨sa,off,read⟩ := registered_joint_form_data T
  have adherent : z ∈ closure ((T.body)ᶜ) := by rw [closure_compl]; exact edge
  have sub := singleton_subset_iff.mpr hz
  intro m δ u v
  have jet : ForcingJet m δ T.chart.target {z} A 0 := by
    refine ⟨sa.contDiffOn,sa.contDiffOn.of_le (by simp),le_rfl,?_⟩
    intro k _ x hx
    rw [mem_singleton_iff.mp hx]
    have outside : EqOn (iteratedFDeriv ℝ k A) (fun _ => 0) ((T.body)ᶜ) := by
      intro y hy
      simpa only [iteratedFDeriv_zero,Pi.zero_apply] using
        ((off y hy).iteratedFDeriv ℝ k).eq_of_nhds
    have gone : iteratedFDeriv ℝ k A z = 0 :=
      outside.closure (sa.continuous_iteratedFDeriv (m:=k) (by simp)) continuous_const adherent
    rw [gone,norm_zero,mul_zero] <;> exact le_rfl
  have pair := ForcingJet.bilinear_component T.chart.open_target sub jet u v
  rw [zero_mul] at pair
  exact ForcingJet.congr T.chart.open_target sub pair (read u v)

#print axioms registered_joint_boundary

/-- Equality of the two actual velocities preserves the original charged
mean at the center, even when that center is on the edge of a mask. -/
theorem registered_joint_center_gram {site : Site} (B U : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (home : U.center = B.center)
    (dr : fderiv ℝ U.nativeReal B.center = fderiv ℝ (B.masked mask sm).nativeReal B.center)
    (di : fderiv ℝ U.nativeImag B.center = fderiv ℝ (B.masked mask sm).nativeImag B.center)
    (u v : X) :
    chargedMaskedGram U (fun _ => 1) 0 u v = chargedMaskedGram B mask 0 u v := by
  let gram := fun (A : FixedGaussianMaterial site) (y : X) =>
    (1/2:ℝ)*(inner ℝ (fderiv ℝ A.nativeReal y u) (fderiv ℝ A.nativeReal y v) +
      inner ℝ (fderiv ℝ A.nativeImag y u) (fderiv ℝ A.nativeImag y v))
  have evalAt (A : FixedGaussianMaterial site) (g : X → ℝ) (sg : ContDiff ℝ ∞ g) :
      gram (A.masked g sg) A.center = chargedMaskedGram A g 0 u v := by
    have hit : gram (A.masked g sg) (A.center + (A.width:ℝ) • (0:X)) =
        chargedMaskedGram A g 0 u v := (Endpoint.charged_masked_native_estimate A g sg 0 u v).1
    rwa [smul_zero,add_zero] at hit
  let one : X → ℝ := fun _ => 1
  have sone : ContDiff ℝ ∞ one := contDiff_const
  have id (A : FixedGaussianMaterial site) : A.masked one sone = A := by
    have unit : (fun y : X => one (A.center + (A.width:ℝ) • y)) * A.cutoff = A.cutoff := by
      funext y
      exact one_mul _
    cases A
    unfold FixedGaussianMaterial.masked
    congr 1
    exact unit
  change chargedMaskedGram U one 0 u v = _
  rw [←evalAt U one sone,←evalAt B mask sm,id U,home]
  unfold gram
  rw [dr,di]

#print axioms registered_joint_center_gram

/-- Uniform material receipt for the masked packet before and after the
core correction. A zero value of the mask retains the complete old field. -/
def RegisteredJointReceipt {site : Site} (B : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (N₀ : ℕ) (K : ℝ)
    (U : FixedGaussianMaterial site) : Prop :=
  let z := B.center
  let d := B.width
  let T := B.masked mask sm
  let F := site.reference ∘ (T.chart.symm : X → M)
  let J := fderiv ℝ F z
  let «D» := fderiv ℝ T.nativeReal z
  let H₀ := fderiv ℝ (fderiv ℝ F) z
  (mask z = 0 → U = T ∧ ∀ (m : ℕ) (δ : Pos) (u v : X), ForcingJet m δ U.chart.target {z}
    (U.spatialSite.sourceProjection site.reference site.σ u v) 0) ∧
  U.source = T.source ∧ U.center = z ∧ U.width = d ∧
  U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
  U.nativeReal z = T.nativeReal z ∧ U.nativeImag z = T.nativeImag z ∧
  fderiv ℝ U.nativeReal z = «D» ∧ fderiv ℝ U.nativeImag z = fderiv ℝ T.nativeImag z ∧
  registeredTransitionShape U N₀ ≤ registeredTransitionShape T N₀ +
    K*(‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
      registeredTransitionShape T (N₀+1) * ‖H₀‖) ∧
  ∀ (δ : Pos) (u v : X), ForcingJet 1 δ U.chart.target {z}
    (U.spatialSite.sourceProjection site.reference site.σ u v) 0

set_option maxHeartbeats 19000000 in
/-- Choose the repair constant before any active packet, and one field
per repeated angle before evaluating any derivative. The original mean
is preserved at the center. On the whole body we retain the actual
curvature cost of that same field. -/
theorem ReachedGaussianPartition.registered_uniform_joint_packet_at_price (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    let K := registeredJointConstant (M:=M) (n:=n) (L:=L) N₀
    0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let pick := plan.selected (d:ℝ) good z active
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    ∃ (U : Fin atoms.count → FixedGaussianMaterial site)
        (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
      (∀ j k, atoms.point j = atoms.point k → U j = U k) ∧
      ∀ j, let B := pick (atoms.point j)
        let A := U j
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        RegisteredJointReceipt B mask sm N₀ K A ∧
        (atoms.positions P).realPosition j = amp • A.onManifold A.nativeReal ∧
        (atoms.positions P).imagPosition j = amp • A.onManifold A.nativeImag ∧
        (∀ u v : X, (atoms.positions P).chartMean A.chart j z u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram B mask 0 u v) ∧
        (∀ y ∈ A.chart.target, ∀ u v : X, (atoms.positions P).chartMean A.chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram A (fun _ => 1)
            (primaryOffset A.center A.width y) u v) ∧
        ∀ (m : ℕ) (δ : Pos), let C := registeredJointCurvature A m δ
          0 ≤ C ∧ ∀ y ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {y}
            (A.spatialSite.sourceProjection site.reference site.σ u v)
            ((max (dist y z) (δ:ℝ))^2 * C * (‖u‖*‖v‖)) := by
  classical
  intro K
  obtain ⟨kp,repair⟩ := E₀.registered_uniform_atom_at_price R N₀ w bumps
  refine ⟨kp,?_⟩
  intro order i a stage par x h₀ band hp admitted z hz atoms jac strength jp sp weight α ha floor
  intro G d Q plan good active pick mask sm
  have small : h₀ ≤ 1 := by
    have dx : 0 < x := by
      rcases band with h | h <;> rw [h] <;> linarith only [par.beta_pos,blockExponent_pos stage]
    exact le_of_not_gt fun h =>
      (Real.one_lt_rpow h dx).not_ge (Real.sqrt_le_one.mp admitted.1)
  let receipt := fun θ => RegisteredJointReceipt (pick θ) mask sm N₀ K
  have available (θ : (R i.val).packet.commonBody) (hit : θ ∈ range atoms.point) :
      ∃ U, receipt θ U := by
    obtain ⟨j,rfl⟩ := hit
    by_cases live : mask z ≠ 0
    · obtain ⟨U,price⟩ := repair order i a par band hp admitted z hz atoms j small ha floor live
      exact ⟨U,fun dead => (live dead).elim,price⟩
    have dead := not_not.mp live
    let B := pick (atoms.point j)
    let T := B.masked mask sm
    let F := site.reference ∘ (T.chart.symm : X → M)
    let J := fderiv ℝ F z
    let «D» := fderiv ℝ T.nativeReal z
    let H₀ := fderiv ℝ (fderiv ℝ F) z
    have boundary : z ∉ interior T.body := by
      have round : Function.support mask = Metric.ball (R i.val).center (4*(w:ℝ)) :=
        E₀.registered_round_mask R i w bumps
      have held : T.body ⊆ tsupport mask := fun _ hy => (B.masked_body_subset mask sm hy).2
      have sub : T.body ⊆ Metric.closedBall (R i.val).center (4*(w:ℝ)) := by
        refine held.trans (closure_minimal ?_ Metric.isClosed_closedBall)
        rw [round]
        exact Metric.ball_subset_closedBall
      intro hi
      have hit := interior_mono sub hi
      have rp : 0 < 4*(w:ℝ) := mul_pos (by norm_num) w.property
      rw [interior_closedBall _ rp.ne',←round] at hit
      exact (show mask z ≠ 0 from hit) dead
    have mem : z ∈ T.chart.target := (E₀.equation R i).inside hz
    have samePrice : registeredTransitionShape T N₀ ≤ registeredTransitionShape T N₀ +
        K*(‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
          registeredTransitionShape T (N₀+1) * ‖H₀‖) := by
      obtain ⟨data,_,profile⟩ := registered_transition_material T (N₀+1)
      have nextPrice : 0 ≤ registeredTransitionShape T (N₀+1) := data.profile.2.trans_eq profile
      exact le_add_of_nonneg_right (mul_nonneg kp (mul_nonneg
        (mul_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg d.property.le (norm_nonneg _)))
          nextPrice) (norm_nonneg _)))
    have zero := registered_joint_boundary T z mem boundary
    exact ⟨T,fun _ => ⟨rfl,zero⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,samePrice,zero 1⟩
  let one : X → ℝ := fun _ => 1
  have sone : ContDiff ℝ ∞ one := contDiff_const
  have id (A : FixedGaussianMaterial site) : A.masked one sone = A := by
    have unit : (fun y : X => one (A.center + (A.width:ℝ) • y)) * A.cutoff = A.cutoff := by
      funext y
      exact one_mul _
    cases A
    unfold FixedGaussianMaterial.masked
    congr 1
    exact unit
  obtain ⟨U,P,paid,same,read⟩ := registered_primary_marked_cell (site:=site) atoms one sone
    jac strength jp sp receipt available
  refine ⟨U,P,same,?_⟩
  intro j B A amp
  have place := read j
  try dsimp only at place
  rw [id] at place
  have got : RegisteredJointReceipt B mask sm N₀ K A := paid j
  refine ⟨got,place.1,place.2.1,?_,place.2.2,?_⟩
  · obtain ⟨_,home,center,_,_,_,_,_,_,dr,di,_,_⟩ := got
    have mem : z ∈ A.chart.target := by
      rw [FixedGaussianMaterial.chart,home]
      exact (E₀.equation R i).inside hz
    have align : A.center = z := center
    have equal := registered_joint_center_gram B A mask sm center dr di
    intro u v
    have loc : primaryOffset A.center A.width z = 0 := by simp [primaryOffset,align]
    exact (place.2.2 z mem u v).trans (congrArg
      (fun t : ℝ => atoms.weight j*(jac*strength)*t)
      ((congrArg (fun y => chargedMaskedGram A one y u v) loc).trans (equal u v)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,core⟩ := got
  have zeros : registeredJointForm A z = 0 ∧ fderiv ℝ (registeredJointForm A) z = 0 := by
    by_cases inside : z ∈ A.body
    · exact registered_joint_zero A z inside core
    have off := (registered_joint_form_data A).2.1 z inside
    exact ⟨off.eq_of_nhds,by rw [off.fderiv_eq]; simp⟩
  exact registered_joint_off_center_of_zero A z zeros

#print axioms ReachedGaussianPartition.registered_uniform_joint_packet_at_price

set_option maxHeartbeats 19000000 in
/-- Choose the repair constant before any active packet, and one field
per repeated angle before evaluating any derivative. The original mean
is preserved at the center. On the whole body we retain the actual
curvature cost of that same field. -/
theorem ReachedGaussianPartition.registered_uniform_joint_packet (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let pick := plan.selected (d:ℝ) good z active
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    ∃ (U : Fin atoms.count → FixedGaussianMaterial site)
        (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
      (∀ j k, atoms.point j = atoms.point k → U j = U k) ∧
      ∀ j, let B := pick (atoms.point j)
        let A := U j
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        RegisteredJointReceipt B mask sm N₀ K A ∧
        (atoms.positions P).realPosition j = amp • A.onManifold A.nativeReal ∧
        (atoms.positions P).imagPosition j = amp • A.onManifold A.nativeImag ∧
        (∀ u v : X, (atoms.positions P).chartMean A.chart j z u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram B mask 0 u v) ∧
        (∀ y ∈ A.chart.target, ∀ u v : X, (atoms.positions P).chartMean A.chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram A (fun _ => 1)
            (primaryOffset A.center A.width y) u v) ∧
        ∀ (m : ℕ) (δ : Pos), let C := registeredJointCurvature A m δ
          0 ≤ C ∧ ∀ y ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {y}
            (A.spatialSite.sourceProjection site.reference site.σ u v)
            ((max (dist y z) (δ:ℝ))^2 * C * (‖u‖*‖v‖)) := by
  exact ⟨registeredJointConstant (M:=M) (n:=n) (L:=L) N₀,E₀.registered_uniform_joint_packet_at_price R N₀ w bumps⟩

#print axioms ReachedGaussianPartition.registered_uniform_joint_packet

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
