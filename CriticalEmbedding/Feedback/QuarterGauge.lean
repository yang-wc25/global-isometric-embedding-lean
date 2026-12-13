import CriticalEmbedding.Feedback.HarmonicRectangles
import CriticalEmbedding.Feedback.UniformCore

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

section QuarterGauge

private theorem registered_quarter_first {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (sm : ContDiff ℝ ∞ f) {S : ℝ} (nn : 0 ≤ S)
    (top : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ S) (x : X) :
    ‖f x - f 0 - fderiv ℝ f 0 x‖ ≤ S*‖x‖^2 := by
  let L := fderiv ℝ f 0
  let g := f - (L : X → V)
  have reg := sm.fderiv_right (m:=∞) (by simp)
  have dg (y : X) : HasFDerivAt g (fderiv ℝ f y - L) y :=
    (sm.differentiable (by simp) y).hasFDerivAt.sub L.hasFDerivAt
  have bound (y : X) (hy : y ∈ Metric.closedBall (0:X) ‖x‖) : ‖fderiv ℝ g y‖ ≤ S*‖x‖ := by
    rw [(dg y).fderiv]
    have h := (convex_closedBall (0:X) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => reg.differentiable (by simp) t) (fun t _ => top t)
      (Metric.mem_closedBall_self (norm_nonneg x)) hy
    rw [← dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) nn)
  have h := (convex_closedBall (0:X) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (dg t).differentiableAt) bound (Metric.mem_closedBall_self (norm_nonneg x))
    (show x ∈ Metric.closedBall (0:X) ‖x‖ by simp)
  simpa only [g,L,Pi.sub_apply,map_zero,sub_zero,sub_right_comm (f x) (fderiv ℝ f 0 x),
    mul_assoc,pow_two] using h

private theorem registered_quarter_second (f : X → Y) (sm : ContDiff ℝ ∞ f) {S : ℝ} (nn : 0 ≤ S)
    (top : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ S) (x : X) :
    let H := fderiv ℝ (fderiv ℝ f) 0
    ‖f x - f 0 - fderiv ℝ f 0 x - (1/2:ℝ) • H x x‖ ≤ S*‖x‖^3 := by
  intro H
  let L := fderiv ℝ f 0
  let q := fun t => (1/2:ℝ) • H t t
  have sym (u v : X) : H u v = H v u := ((sm.contDiffAt (x:=0)).isSymmSndFDerivAt (by simp)).eq u v
  have dq (t : X) : HasFDerivAt q (H t) t := by
    have dh := (H.hasFDerivAt (x:=t)).differentiableAt
    have pair : DifferentiableAt ℝ (fun x => H x x) t := dh.clm_apply differentiableAt_id
    have d : DifferentiableAt ℝ q t := pair.const_smul _
    have eq : fderiv ℝ q t = H t := by
      ext u : 1
      unfold q
      rw [(pair.hasFDerivAt.const_smul (1/2:ℝ)).fderiv,ContinuousLinearMap.smul_apply,
        fderiv_clm_apply dh differentiableAt_id]
      simp [H.hasFDerivAt.fderiv,sym u t] <;> module
    exact eq ▸ d.hasFDerivAt
  let g := (f - (L : X → Y)) - q
  have dg (t : X) : HasFDerivAt g (fderiv ℝ f t - L - H t) t :=
    ((sm.differentiable (by simp) t).hasFDerivAt.sub L.hasFDerivAt).sub (dq t)
  have bound (t : X) (ht : t ∈ Metric.closedBall (0:X) ‖x‖) : ‖fderiv ℝ g t‖ ≤ S*‖x‖^2 := by
    rw [(dg t).fderiv]
    have h : ‖t‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall] using ht
    exact (registered_quarter_first _ (sm.fderiv_right (m:=∞) (by simp)) nn top t).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) nn)
  have h := (convex_closedBall (0:X) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (dg t).differentiableAt) bound (Metric.mem_closedBall_self (norm_nonneg x))
    (show x ∈ Metric.closedBall (0:X) ‖x‖ by simp)
  rw [show g x - g 0 = f x - f 0 - fderiv ℝ f 0 x - (1/2:ℝ) • H x x by
    simp only [g,L,q,Pi.sub_apply,map_zero,ContinuousLinearMap.zero_apply,smul_zero]; abel,
    sub_zero,mul_assoc,← pow_succ] at h
  exact h

private theorem registered_quarter_even (P Q : X → Y) (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q)
    {S : ℝ} (nn : 0 ≤ S)
    (tp : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ P)) y‖ ≤ S)
    (tq : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) y‖ ≤ S)
    (d : Pos) (u x : X) :
    let B := fun y => P y + (d:ℝ) • fderiv ℝ Q y u
    let H := fderiv ℝ (fderiv ℝ P) 0
    ‖B x+B (-x)-(2:ℝ) • B 0-H x x‖ ≤
      2*S*‖x‖^2*(‖x‖+(d:ℝ)*‖u‖) := by
  intro B H
  let A := fun y => P y - P 0 - fderiv ℝ P 0 y - (1/2:ℝ) • H y y
  let L := fderiv ℝ Q
  let R := fun y => L y - L 0 - fderiv ℝ L 0 y
  have ap (y : X) : ‖A y‖ ≤ S*‖y‖^3 := registered_quarter_second P sp nn tp y
  have ar (y : X) : ‖R y‖ ≤ S*‖y‖^2 :=
    registered_quarter_first L (sq.fderiv_right (m:=∞) (by simp)) nn tq y
  have eq : B x+B (-x)-(2:ℝ) • B 0-H x x =
      (A x+A (-x))+(d:ℝ) • ((R x+R (-x)) u) := by
    simp only [A,B,R,L,map_neg,ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply,neg_neg]
    module
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos d.property]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add (ap x) (ap (-x))))
    (mul_le_mul_of_nonneg_left (((R x+R (-x)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (ar x) (ar (-x))))
        (norm_nonneg u))) d.property.le)).trans_eq (by rw [norm_neg]; ring)

def registeredQuarterColumn {site : Site} (T : FixedGaussianMaterial site) (u y : X) : Y :=
  registeredCoreProfile T false y + (T.width:ℝ) • fderiv ℝ (registeredCoreProfile T true) y u

private theorem registered_quarter_row {site : Site} (T : FixedGaussianMaterial site)
    (u : X) (axis : T.frequency u = 1) (y : X) :
    let x := T.center+(T.width:ℝ) • y
    let t := GaussianPrimary.phase T.frequency T.center x/(T.width:ℝ)^2
    let B := registeredQuarterColumn T u y
    (Real.cos t = 0 → fderiv ℝ T.nativeReal x u = -(Real.sin t) • B) ∧
    (t = 0 → fderiv ℝ T.nativeImag x u = B) := by
  intro x t B
  have dp : DifferentiableAt ℝ T.realShape y := (T.regular.smul T.cosine_regular).differentiable (by simp) y
  have dq : DifferentiableAt ℝ T.imagShape y := (T.regular.smul T.sine_regular).differentiable (by simp) y
  have col : fderiv ℝ (registeredCoreProfile T true) y u =
      GaussianPrimary.envelope y • GaussianPrimary.envelopeRow T.imagShape y u := by
    change fderiv ℝ (fun a => GaussianPrimary.envelope a • T.imagShape a) y u = _
    rw [fderiv_fun_smul (GaussianPrimary.envelope_smooth.differentiable (by simp) y) dq]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,GaussianPrimary.envelope_derivative]
    unfold GaussianPrimary.envelopeRow
    module
  have eq : B = GaussianPrimary.envelope y • GaussianPrimary.imagRow T.frequency T.realShape
      T.imagShape T.width y u := by
    unfold B registeredQuarterColumn
    rw [col]
    change GaussianPrimary.envelope y • T.realShape y + _ = _
    rw [GaussianPrimary.imagRow,axis,one_smul,smul_add,smul_comm (T.width:ℝ)]
    exact add_comm _ _
  have h := GaussianPrimary.position_derivatives T.frequency T.realShape T.imagShape
    T.width.property.ne' T.center y u dp dq
  let R := GaussianPrimary.realRow T.frequency T.realShape T.imagShape T.width y u
  let I := GaussianPrimary.imagRow T.frequency T.realShape T.imagShape T.width y u
  have left : fderiv ℝ T.nativeReal x u =
      GaussianPrimary.envelope y • (Real.cos t • R - Real.sin t • I) := h.1
  have right : fderiv ℝ T.nativeImag x u =
      GaussianPrimary.envelope y • (Real.sin t • R + Real.cos t • I) := h.2
  constructor
  · intro zero
    rw [left,zero,zero_smul,zero_sub,smul_neg,smul_comm (GaussianPrimary.envelope y),neg_smul,eq] <;> rfl
  intro zero
  rw [right,zero,Real.sin_zero,Real.cos_zero,zero_smul,one_smul,zero_add,eq] <;> rfl

set_option maxHeartbeats 6600000 in
/-- Both quadratures are allowed to vary. At the two quarter points
all affine terms in the imaginary derivative cancel identically. -/
theorem registered_quarter_difference {site : Site} (T : FixedGaussianMaterial site)
    (u : X) (axis : T.frequency u = 1) :
    let z := T.center
    let d := (T.width:ℝ)
    let a := d*(Real.pi/2)
    let y := a • u
    let «D» := fun x => fderiv ℝ T.nativeReal x u
    let I := fderiv ℝ T.nativeImag z u
    let H := fderiv ℝ (fderiv ℝ (registeredCoreProfile T false)) 0
    let S := registeredTransitionShape T 2
    ‖«D» (z+d • y) - «D» (z+d • (-y)) + (2:ℝ) • I + a^2 • H u u‖ ≤
      2*S*‖y‖^2*(‖y‖+d*‖u‖) := by
  intro z d a y «D» I H S
  let B := registeredQuarterColumn T u
  let t := fun v => GaussianPrimary.phase T.frequency z (z+d • v)/d^2
  have pos : 0 < d := T.width.property
  have tp : t y = Real.pi/2 := by
    simp only [t,y,a,GaussianPrimary.phase,add_sub_cancel_left,map_smul,axis,smul_eq_mul]
    field_simp [pos.ne'] <;> ring
  have tq : t (-y) = -(Real.pi/2) := by
    rw [← tp]
    simp [t,GaussianPrimary.phase]
  have once (v : X) (zero : Real.cos (t v) = 0) :
      «D» (z+d • v) = -(Real.sin (t v)) • B v := (registered_quarter_row T u axis v).1 zero
  have plus : «D» (z+d • y) = -B y := by
    rw [once y (by rw [tp,Real.cos_pi_div_two]),tp,Real.sin_pi_div_two,neg_one_smul]
  have minus : «D» (z+d • (-y)) = B (-y) := by
    rw [once (-y) (by rw [tq,Real.cos_neg,Real.cos_pi_div_two]),tq,Real.sin_neg,Real.sin_pi_div_two,
      neg_neg,one_smul]
  have center : I = B 0 := by
    have h := (registered_quarter_row T u axis 0).2 (by simp [GaussianPrimary.phase])
    simpa only [smul_zero,add_zero] using h
  have left := (registered_profile_global T 2 false).2
  have right := (registered_profile_global T 2 true).2
  have top (im : Bool) (x : X) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (registeredCoreProfile T im))) x‖ ≤ S := by
    have h := (registered_profile_global T 2 im).2.budget.2.2 3 le_rfl x (mem_univ _)
    rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    simpa using h
  have bill := registered_quarter_even (registeredCoreProfile T false) (registeredCoreProfile T true)
    (contDiffOn_univ.mp left.smooth) (contDiffOn_univ.mp right.smooth)
    left.budget.2.1 (top false) (top true) T.width u y
  have yy : H y y = a^2 • H u u := by simp only [y,map_smul,ContinuousLinearMap.smul_apply,smul_smul,pow_two]
  rw [plus,minus,center,← yy,show -B y - B (-y) + (2:ℝ) • B 0 + H y y =
      -(B y + B (-y) - (2:ℝ) • B 0 - H y y) by abel,norm_neg]
  exact bill

#print axioms registered_quarter_difference

private theorem registered_quarter_acc {site : Site} (T : FixedGaussianMaterial site)
    (u : X) (axis : T.frequency u = 1) :
    let z := T.center
    let d := (T.width:ℝ)
    let I := fderiv ℝ T.nativeImag z u
    let H := fderiv ℝ (fderiv ℝ (registeredCoreProfile T false)) 0
    let E := fderiv ℝ (fderiv ℝ T.nativeReal) z
    H u u = E u u + (d^2)⁻¹ • ((2:ℝ) • I - registeredCoreProfile T false 0) := by
  intro z d I H E
  have center : I = registeredQuarterColumn T u 0 := by
    have h := (registered_quarter_row T u axis 0).2 (by simp [GaussianPrimary.phase])
    simpa only [smul_zero,add_zero] using h
  have acc := registered_core_acceleration T u u
  dsimp only at acc
  rw [ContinuousLinearMap.smul_apply,axis,smul_eq_mul,mul_one] at acc
  have pos : d ≠ 0 := T.width.property.ne'
  let P := registeredCoreProfile T false 0
  let B := fderiv ℝ (registeredCoreProfile T true) 0 u
  have exactE : E u u = H u u - (d⁻¹*d⁻¹) • P - (d⁻¹ • B + d⁻¹ • B) := acc
  change H u u = E u u + (d^2)⁻¹ • ((2:ℝ) • I - P)
  rw [exactE,show I = P + d • B from center]
  have cancel : (d^2)⁻¹*d = d⁻¹ := by field_simp [pos]
  have square : (d^2)⁻¹ = d⁻¹*d⁻¹ := by rw [pow_two,mul_inv_rev]
  rw [smul_sub,smul_comm _ (2:ℝ),smul_add,smul_smul _ d,cancel,square]
  module


/-- The obstruction is a scalar of the original value and the two
central velocities. Every same-carrier perturbation fixing those three
pieces of data has exactly the same obstruction. -/
def registeredQuarterLoad {site : Site} (T : FixedGaussianMaterial site) (u : X) : ℝ :=
  let z := T.center
  let d := (T.width:ℝ)
  let a := d*(Real.pi/2)
  let F := site.reference ∘ (T.chart.symm : X → M)
  let J := fderiv ℝ F z u
  let H := fderiv ℝ (fderiv ℝ F) z u u
  let «D» := fderiv ℝ T.nativeReal z u
  let I := fderiv ℝ T.nativeImag z u
  let V := (d^2)⁻¹ • T.nativeReal z
  site.σ⁻¹ * (a^2*inner ℝ H «D» - 2*inner ℝ J I -
    a^2*(d^2)⁻¹*inner ℝ J ((2:ℝ) • I - V))

theorem registered_quarter_invariant {site : Site} (B T : FixedGaussianMaterial site)
    (src : T.source = B.source) (cen : T.center = B.center) (wid : T.width = B.width)
    (val : T.nativeReal B.center = B.nativeReal B.center)
    (dr : fderiv ℝ T.nativeReal B.center = fderiv ℝ B.nativeReal B.center)
    (di : fderiv ℝ T.nativeImag B.center = fderiv ℝ B.nativeImag B.center) :
    registeredQuarterLoad T = registeredQuarterLoad B := by
  have chart : T.chart = B.chart := by rw [FixedGaussianMaterial.chart,src] <;> rfl
  funext u
  simp only [registeredQuarterLoad,chart,cen,wid,val,dr,di]

#print axioms registered_quarter_invariant

def registeredQuarterLoss {site : Site} (T : FixedGaussianMaterial site) (u : X) : ℝ :=
  let z := T.center
  let d := (T.width:ℝ)
  let y := (d*(Real.pi/2)) • u
  let p := z+d • y
  let q := z+d • (-y)
  let J := fun x => fderiv ℝ (site.reference ∘ (T.chart.symm : X → M)) x u
  let «D» := fun x => fderiv ℝ T.nativeReal x u
  let S := registeredTransitionShape T 2
  |site.σ⁻¹| * (‖J p + J q - (2:ℝ) • J z‖*‖«D» p‖ +
    ‖J q - J z‖*‖«D» p + «D» q‖ + ‖J z‖*(2*S*‖y‖^2*(‖y‖+d*‖u‖)))

private theorem registered_quarter_balance {site : Site} (T : FixedGaussianMaterial site)
    (u : X) (axis : T.frequency u = 1) :
    let z := T.center
    let d := (T.width:ℝ)
    let a := d*(Real.pi/2)
    let y := a • u
    let p := z+d • y
    let q := z+d • (-y)
    let F := site.reference ∘ (T.chart.symm : X → M)
    let J := fun x => fderiv ℝ F x u
    let «D» := fun x => fderiv ℝ T.nativeReal x u
    let H := fderiv ℝ (fderiv ℝ F) z u u
    let E := fderiv ℝ (fderiv ℝ T.nativeReal) z u u
    |registeredQuarterLoad T u| ≤ a^2*|site.σ⁻¹*(inner ℝ H («D» z)+inner ℝ (J z) E)| +
      |site.σ⁻¹*inner ℝ (J z) («D» p - «D» q)| +
      |site.σ⁻¹| * (‖J z‖*(2*registeredTransitionShape T 2*‖y‖^2*(‖y‖+d*‖u‖))) := by
  intro z d a y p q F J «D» H E
  let I := fderiv ℝ T.nativeImag z u
  let V := registeredCoreProfile T false 0
  let W := fderiv ℝ (fderiv ℝ (registeredCoreProfile T false)) 0 u u
  let R := «D» p - «D» q + (2:ℝ) • I + a^2 • W
  have origin : T.nativeReal z = d^2 • V := by
    rw [registered_K_rotation T]
    simp [z,d,V,GaussianPrimary.phase,GaussianPrimary.offset]
  have val : (d^2)⁻¹ • T.nativeReal z = V := by
    rw [origin,inv_smul_smul₀ (pow_ne_zero 2 T.width.property.ne')]
  have acc : W = E + (d^2)⁻¹ • ((2:ℝ) • I - V) := registered_quarter_acc T u axis
  have eq : registeredQuarterLoad T u =
      a^2*(site.σ⁻¹*(inner ℝ H («D» z)+inner ℝ (J z) E)) +
      site.σ⁻¹*inner ℝ (J z) («D» p-«D» q) - site.σ⁻¹*inner ℝ (J z) R := by
    change site.σ⁻¹*(a^2*inner ℝ H («D» z)-2*inner ℝ (J z) I -
      a^2*(d^2)⁻¹*inner ℝ (J z) ((2:ℝ) • I - (d^2)⁻¹ • T.nativeReal z)) = _
    rw [val]
    simp only [R,acc,inner_add_right,real_inner_smul_right]
    ring
  have triangle (x y : ℝ) : |x-y| ≤ |x| + |y| := by simpa only [Real.norm_eq_abs] using norm_sub_le x y
  rw [eq]
  apply (triangle _ _).trans
  refine add_le_add ((abs_add_le _ _).trans ?_) ?_
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (registered_quarter_difference T u axis) (norm_nonneg _))) (abs_nonneg _)

/-- A numerical certificate excluding the *full* target estimate for a
specified mark. It charges measured second differences, with no lower
bound on the aperture, amplitude, or frequency. -/
theorem registered_quarter_exclusion {site : Site} (T : FixedGaussianMaterial site)
    (u : X) (axis : T.frequency u = 1) (m : ℕ) (grade : 1 ≤ m) (δ : Pos) (err : ℝ≥0) :
    let a := (T.width:ℝ)*(Real.pi/2)
    let price := site.amplitude^(2:ℝ)*((err:ℝ)*‖u‖*‖u‖)
    price + a^2*(price*‖u‖/(2*(δ:ℝ))) + registeredQuarterLoss T u < |registeredQuarterLoad T u| →
    ¬ (∀ x ∈ T.body, ∀ l v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ForcingJet m δ O {x}
      (T.spatialSite.sourceProjection site.reference site.σ l v)
      (site.amplitude^(2:ℝ)*((err:ℝ)*‖l‖*‖v‖))) := by
  intro a price gap paid
  let z := T.center
  let d := (T.width:ℝ)
  let y := a • u
  let p := z+d • y
  let q := z+d • (-y)
  let F := site.reference ∘ (T.chart.symm : X → M)
  let J := fun x => fderiv ℝ F x u
  let «D» := fun x => fderiv ℝ T.nativeReal x u
  let H := fderiv ℝ (fderiv ℝ F) z u u
  let E := fderiv ℝ (fderiv ℝ T.nativeReal) z u u
  have bound : |site.σ⁻¹*(inner ℝ H («D» z)+inner ℝ (J z) E)| ≤ price*‖u‖/(2*(δ:ℝ)) := by
    by_cases hit : z ∈ T.body
    · obtain ⟨O,_,_,bill⟩ := paid z hit u u
      have b := registered_radial_frozen_test T u u z (T.target hit) m grade δ O _ bill
      change (δ:ℝ)*|site.σ⁻¹*(2*(inner ℝ H («D» z)+inner ℝ (J z) E))| ≤ price*‖u‖ at b
      rw [mul_left_comm site.σ⁻¹,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
      rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) δ.property)]
      exact le_trans (le_of_eq (by ring)) b
    have off : T.nativeReal =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hit (T.spatialSite.local_support.1 h))
    have first : fderiv ℝ T.nativeReal =ᶠ[𝓝 z] 0 := by
      filter_upwards [off.fderiv (𝕜:=ℝ)] with t ht
      simpa using ht
    have dp : «D» z = 0 := by simp [«D»,first.eq_of_nhds]
    have ep : E = 0 := by simp [E,first.fderiv_eq]
    rw [dp,ep,inner_zero_right,inner_zero_right,add_zero,mul_zero,abs_zero]
    have nn : 0 ≤ price := mul_nonneg (Real.rpow_nonneg site.positive.le _) (by positivity)
    exact div_nonneg (mul_nonneg nn (norm_nonneg _)) (mul_nonneg (by norm_num) δ.property.le)
  have pair := registered_K_pair_test T m δ err u z p q (fun x hx => paid x hx u u)
  let S := registeredTransitionShape T 2
  let A := ‖J p + J q - (2:ℝ) • J z‖*‖«D» p‖ + ‖J q - J z‖*‖«D» p + «D» q‖
  let B := ‖J z‖*(2*S*‖y‖^2*(‖y‖+d*‖u‖))
  change |site.σ⁻¹ * inner ℝ (J z) («D» p-«D» q)| ≤ price + |site.σ⁻¹| * A at pair
  apply (not_le.mpr gap)
  apply (registered_quarter_balance T u axis).trans
  change _ ≤ price + a^2*(price*‖u‖/(2*(δ:ℝ))) + |site.σ⁻¹| * (A+B)
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left bound (sq_nonneg a)) pair)
    (le_refl (|site.σ⁻¹| * B))).trans_eq (by ring)

#print axioms registered_quarter_exclusion

/-- The value and both first jets must move together to remove the
quarter-wave term. The slopes are linear in physical displacement. -/
def registeredGaugeSlope (ξ b : StrongDual ℝ X) (C G : Y) : X →L[ℝ] Y :=
  (1/2:ℝ) • (ξ.smulRight C + b.smulRight G)

def registeredGaugeField (c s : X → ℝ) (z : X) (δ : ℝ)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (x : X) : Y :=
  c x • (A + δ • C₁ - L₀ (x-z)) - s x • (B - δ • C₀ - L₁ (x-z))

def registeredGaugeChange (δ c s dc ds : ℝ) (C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (h u : X) : Y :=
  dc • (δ • C₁ - L₀ h) - ds • ((-δ) • C₀ - L₁ h) - c • L₀ u + s • L₁ u

theorem registered_gauge_derivative (c s : X → ℝ) (z : X) (δ : ℝ)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (x u : X)
    (dc : DifferentiableAt ℝ c x) (ds : DifferentiableAt ℝ s x) :
    fderiv ℝ (registeredGaugeField c s z δ A B C₀ C₁ L₀ L₁) x u =
      (fderiv ℝ c x u • A - fderiv ℝ s x u • B) +
      registeredGaugeChange δ (c x) (s x) (fderiv ℝ c x u) (fderiv ℝ s x u) C₀ C₁ L₀ L₁ (x-z) u := by
  have col (a : Y) (L : X →L[ℝ] Y) : HasFDerivAt (fun t => a - L (t-z)) (-L) x := by
    simpa [Function.comp_def] using
      (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_sub a
  have diff := (dc.hasFDerivAt.smul (col (A + δ • C₁) L₀)).sub
    (ds.hasFDerivAt.smul (col (B - δ • C₀) L₁))
  rw [show fderiv ℝ (registeredGaugeField c s z δ A B C₀ C₁ L₀ L₁) x = _ from diff.fderiv]
  simp only [registeredGaugeChange,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.neg_apply]
  module

set_option maxHeartbeats 7500000 in
/-- Insertion in the original single carrier, with the original chirp,
damping, radius, support, and two global fields. -/
theorem registered_gauge_material {site : Site} (T : FixedGaussianMaterial site)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (freq : T.frequency = m.frequency)
    (C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) :
    let z := T.center
    let d := T.width
    let c := registeredGroundCarrier m T.cutoff 1 d z false
    let s := registeredGroundCarrier m T.cutoff 1 d z true
    let V := fun a b => registeredGaugeField a b z ((d:ℝ)^2)
      (m.realCoeff 0) (m.imagCoeff 0) C₀ C₁ L₀ L₁
    ∃ U : FixedGaussianMaterial site, U.source = T.source ∧ U.center = z ∧ U.width = d ∧
      U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
      U.nativeReal = V c s ∧ U.nativeImag = V s (-c) := by
  intro z d c s V
  let A := m.realCoeff 0
  let B := m.imagCoeff 0
  let P := fun y : X => A + (d:ℝ)^2 • C₁ - L₀ ((d:ℝ) • y)
  let Q := fun y : X => B - (d:ℝ)^2 • C₀ - L₁ ((d:ℝ) • y)
  let t := fun y : X => m.chirp y y / 2
  let g := fun y : X => (GaussianPrimary.envelope y)⁻¹ * Real.exp (-(m.damping y y)/2)
  have sp : ContDiff ℝ ∞ P := contDiff_const.sub (L₀.contDiff.comp (contDiff_id.const_smul _))
  have sq : ContDiff ℝ ∞ Q := contDiff_const.sub (L₁.contDiff.comp (contDiff_id.const_smul _))
  have st : ContDiff ℝ ∞ t := (m.chirp.contDiff.clm_apply contDiff_id).div_const _
  have inv : ContDiff ℝ ∞ (fun y : X => (GaussianPrimary.envelope y)⁻¹) :=
    contDiffOn_univ.mp (GaussianPrimary.envelope_smooth.contDiffOn.inv
      (fun _ _ => (Real.exp_pos _).ne'))
  have sg : ContDiff ℝ ∞ g := inv.mul (((m.damping.contDiff.clm_apply contDiff_id).neg.div_const 2).exp)
  let R := fun y => Real.cos (t y) • P y - Real.sin (t y) • Q y
  let I := fun y => Real.sin (t y) • P y + Real.cos (t y) • Q y
  let U : FixedGaussianMaterial site := {T with
    cosine := fun y => g y • R y
    sine := fun y => g y • I y
    cosine_regular := sg.smul ((st.cos.smul sp).sub (st.sin.smul sq))
    sine_regular := sg.smul ((st.sin.smul sp).add (st.cos.smul sq))}
  let y := GaussianPrimary.offset z d
  let k := fun x => (d:ℝ)^2 * T.cutoff (y x) * Real.exp (-(m.damping (y x) (y x))/2)
  have read (f : X → Y) (x : X) :
      GaussianPrimary.positionAmplitude (fun v => T.cutoff v • (g v • f v)) z d x =
        k x • f (y x) := by
    have nz : GaussianPrimary.envelope (y x) ≠ 0 := (Real.exp_pos _).ne'
    change (d:ℝ)^2 • (GaussianPrimary.envelope (y x) • (T.cutoff (y x) •
      (g (y x) • f (y x)))) = _
    simp only [smul_smul,g,k]
    congr 1
    field_simp [nz] <;> ring
  have readR (x : X) : GaussianPrimary.positionAmplitude U.realShape z d x = k x • R (y x) :=
    read R x
  have readI (x : X) : GaussianPrimary.positionAmplitude U.imagShape z d x = k x • I (y x) :=
    read I x
  have back (x : X) : (d:ℝ) • y x = x-z := smul_inv_smul₀ d.property.ne' _
  let θ := fun x => GaussianPrimary.phase m.frequency z x/(d:ℝ)^2
  have hc (x : X) : c x = k x*Real.cos (θ x + t (y x)) := by
    simp only [c,registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false] <;> rfl
  have hs (x : X) : s x = k x*Real.sin (θ x + t (y x)) := by
    simp only [s,registeredGroundCarrier,one_smul,if_true] <;> rfl
  refine ⟨U,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · funext x
    change GaussianPrimary.realPosition T.frequency U.realShape U.imagShape z d x = _
    rw [freq,(GaussianPrimary.position_rotation m.frequency U.realShape U.imagShape z d x).1,
      readR,readI]
    simp only [V,registeredGaugeField,hc,hs,Real.cos_add,Real.sin_add,R,I,P,Q,back,A,B,θ]
    module
  funext x
  change GaussianPrimary.imagPosition T.frequency U.realShape U.imagShape z d x = _
  rw [freq,(GaussianPrimary.position_rotation m.frequency U.realShape U.imagShape z d x).2,
    readR,readI]
  simp only [V,registeredGaugeField,Pi.neg_apply,hc,hs,Real.cos_add,Real.sin_add,R,I,P,Q,back,A,B,θ]
  module

#print axioms registered_gauge_material

def registeredGaugeTail (F J H : X →L[ℝ] Y) (A B : Y)
    (c s : StrongDual ℝ X) (change : X → Y) (u v : X) : ℝ :=
  inner ℝ (F v - J v - H v) (c u • A - s u • B) + inner ℝ (F v - J v) (change u)

set_option maxHeartbeats 7000000 in
/-- Both orders of the symmetric product are needed. The two carrier
derivatives occur only through the slow combinations, even on the collar. -/
theorem registered_gauge_strain
    (F J H : X →L[ℝ] Y) (A B C₀ C₁ G : Y)
    (ξ b₀ b₁ : StrongDual ℝ X) (z x u v : X) (δ σ : ℝ)
    (c s : X → ℝ) (sc : DifferentiableAt ℝ c x) (ss : DifferentiableAt ℝ s x)
    (normal : ∀ w, inner ℝ (J w) A = 0 ∧ inner ℝ (J w) B = 0)
    (lift : ∀ w, σ⁻¹ * inner ℝ (J w) C₀ = b₀ w ∧
      σ⁻¹ * inner ℝ (J w) C₁ = b₁ w ∧ σ⁻¹ * inner ℝ (J w) G = ξ w)
    (pair : ∀ w, σ⁻¹ * inner ℝ (H w) A = (1/2:ℝ)*(ξ (x-z)*b₀ w + ξ w*b₀ (x-z)) ∧
      σ⁻¹ * inner ℝ (H w) B = (1/2:ℝ)*(ξ (x-z)*b₁ w + ξ w*b₁ (x-z))) :
    let L₀ := registeredGaugeSlope ξ b₀ C₀ G
    let L₁ := registeredGaugeSlope ξ b₁ C₁ G
    let V := registeredGaugeField c s z δ A B C₀ C₁ L₀ L₁
    let dc := fderiv ℝ c x
    let ds := fderiv ℝ s x
    let change := fun w => registeredGaugeChange δ (c x) (s x) (dc w) (ds w) C₀ C₁ L₀ L₁ (x-z) w
    let tail := registeredGaugeTail F J H A B dc ds change
    let slow := fun w t => (δ*dc w+s x*ξ w)*b₁ t + (δ*ds w-c x*ξ w)*b₀ t
    σ⁻¹*(inner ℝ (F v) (fderiv ℝ V x u) + inner ℝ (F u) (fderiv ℝ V x v)) =
      σ⁻¹*(tail u v+tail v u) + slow u v+slow v u := by
  intro L₀ L₁ V dc ds change tail slow
  have row (w t : X) :
      σ⁻¹ * (inner ℝ (F t) (fderiv ℝ V x w) - tail w t) =
        δ*dc w*b₁ t + δ*ds w*b₀ t -
        c x*((1/2:ℝ)*(ξ w*b₀ t+ξ t*b₀ w)) + s x*((1/2:ℝ)*(ξ w*b₁ t+ξ t*b₁ w)) := by
    have exactV : fderiv ℝ V x w = dc w • A - ds w • B + change w :=
      registered_gauge_derivative c s z δ A B C₀ C₁ L₀ L₁ x w sc ss
    have read : inner ℝ (F t) (fderiv ℝ V x w) - tail w t =
        inner ℝ (H t) (dc w • A - ds w • B) + inner ℝ (J t) (change w) := by
      rw [exactV]
      simp only [tail,registeredGaugeTail,inner_sub_left,inner_add_right,inner_sub_right,
        real_inner_smul_right,(normal t).1,(normal t).2]
      ring
    rw [read]
    simp only [change,registeredGaugeChange,L₀,L₁,registeredGaugeSlope,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
      inner_sub_right,inner_add_right,real_inner_smul_right]
    linear_combination dc w * (pair t).1 - ds w * (pair t).2 +
      (δ*ds w - 1/2*dc w*ξ (x-z) - 1/2*c x*ξ w) * (lift t).1 +
      (δ*dc w + 1/2*ds w*ξ (x-z) + 1/2*s x*ξ w) * (lift t).2.1 +
      (-1/2*dc w*b₀ (x-z) + 1/2*ds w*b₁ (x-z) - 1/2*c x*b₀ w + 1/2*s x*b₁ w) * (lift t).2.2
  unfold slow
  linear_combination row u v + row v u

#print axioms registered_gauge_strain

set_option maxHeartbeats 15000000 in
/-- The exact source projection for the original selected atom. This works
also for a dead center. In particular the price no longer divides by any
value of the angular mask. -/
theorem ReachedGaussianPartition.registered_gauge_atom
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α) :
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
    let A := R i.val
    let field := A.packet.original a
    let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
    let N := fun k => field.angular.realGround k pt
    let m := (G.menu a).mark θ ((d:ℝ),z)
    let ξ := m.frequency
    let b := field.angular.right pt
    let lift := registeredSlowColumn (site:=site) (owner i.val) z
    let C := fun k => lift (b k)
    let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
    let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
    let c := registeredGroundCarrier m T.cutoff 1 d z false
    let s := registeredGroundCarrier m T.cutoff 1 d z true
    let δ := (d:ℝ)^2
    let V := fun g f => registeredGaugeField g f z δ (N 0) (N 1) (C 0) (C 1) L₀ L₁
    ∃ U : FixedGaussianMaterial site,
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧ U.frequency = T.frequency ∧
      U.cutoff = T.cutoff ∧ U.body = T.body ∧ U.nativeReal = V c s ∧ U.nativeImag = V s (-c) ∧
      (∀ β, ‖lift β‖ ≤ |site.slope| * (‖β‖/α)) ∧
      ∀ y ∈ U.chart.target, ∀ u v : X,
        let dc := fderiv ℝ c y
        let ds := fderiv ℝ s y
        let change := fun w => registeredGaugeChange δ (c y) (s y) (dc w) (ds w) (C 0) (C 1) L₀ L₁ (y-z) w
        let tail := registeredGaugeTail (fderiv ℝ F y) J (fderiv ℝ (fderiv ℝ F) z (y-z))
          (N 0) (N 1) dc ds change
        let slow := fun w t => (δ*dc w+s y*ξ w)*b 1 t + (δ*ds w-c y*ξ w)*b 0 t
        U.spatialSite.sourceProjection site.reference site.σ u v y =
          site.σ⁻¹*(tail u v+tail v u) + slow u v+slow v u := by
  intro G d Q plan θ good active B mask sm T F J A field pt N m ξ b lift C L₀ L₁ c s δ V
  have live : pt ∈ field.angular.guard := A.packet.phasePoint_mem a θ z (A.subset hz)
  have gate : A.ground.gate z = 1 := (A.ground.plateau z (subset_closure hz)).eq_of_nhds
  have rf : ξ = field.frequency pt := by
    change A.ground.gate z • field.frequency pt = _
    rw [gate,one_smul]
  have rc : m.realCoeff 0 = N 0 := by
    change A.ground.gate z • N 0 = N 0
    rw [gate,one_smul]
  have ic : m.imagCoeff 0 = N 1 := by
    change A.ground.gate z • N 1 = N 1
    rw [gate,one_smul]
  obtain ⟨U,home,center,width,freq,cut,body,vr,vi⟩ := registered_gauge_material T m rfl
    (C 0) (C 1) L₀ L₁
  try dsimp only at vr vi
  rw [rc,ic] at vr vi
  have real : U.nativeReal = V c s := vr
  refine ⟨U,home,center,width,freq,cut,body,real,vi,?_,?_⟩
  · exact fun β => (registered_slow_column (site:=site) (owner i.val) z β ha floor).1
  intro y hy u v
  let off := GaussianPrimary.offset z d
  let t := fun x => m.frequency (x-z)/δ + m.chirp (off x) (off x)/2
  let amp := fun x => δ*T.cutoff (off x)*Real.exp (-(m.damping (off x) (off x))/2)
  have so : ContDiff ℝ ∞ off := (contDiff_id.sub contDiff_const).const_smul _
  have st : ContDiff ℝ ∞ t :=
    ((m.frequency.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _).add
      (((m.chirp.contDiff.comp so).clm_apply so).div_const _)
  have sa : ContDiff ℝ ∞ amp := (contDiff_const.mul (T.regular.comp so)).mul
    ((((m.damping.contDiff.comp so).clm_apply so).neg.div_const 2).exp)
  have sc : ContDiff ℝ ∞ c := by
    have eq : c = fun x => amp x*Real.cos (t x) := by
      funext x
      simp only [c,registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false] <;> rfl
    rw [eq]
    exact sa.mul st.cos
  have ss : ContDiff ℝ ∞ s := by
    have eq : s = fun x => amp x*Real.sin (t x) := by
      funext x
      simp only [s,registeredGroundCarrier,one_smul,if_true] <;> rfl
    rw [eq]
    exact sa.mul st.sin
  have orth (k : Fin 2) (w : X) : inner ℝ (J w) (N k) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape k live).2 _ ⟨w,rfl⟩
  have right (β : StrongDual ℝ X) (w : X) : site.σ⁻¹ * inner ℝ (J w) (lift β) = β w := by
    have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    have eq : inner ℝ (J w) (lift β) = site.σ * β w :=
      (registered_slow_column (site:=site) (owner i.val) z β ha floor).2 w
    rw [eq,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have hess (k : Fin 2) (w : X) :
      site.σ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ F) z (y-z) w) (N k) =
        (1/2:ℝ)*(ξ (y-z)*b k w+ξ w*b k (y-z)) := by
    rw [rf]
    exact field.angular.realGround_hessian_pairing k live (y-z) w
  have chart : U.chart = T.chart := by rw [FixedGaussianMaterial.chart,home] <;> rfl
  have read := (registered_joint_form_data U).2.2 u v hy
  rw [read]
  change site.σ⁻¹*(inner ℝ (fderiv ℝ (site.reference ∘ (U.chart.symm : X → M)) y u)
    (fderiv ℝ U.nativeReal y v) + inner ℝ (fderiv ℝ (site.reference ∘ (U.chart.symm : X → M)) y v)
    (fderiv ℝ U.nativeReal y u)) = _
  rw [chart,real,add_comm]
  exact registered_gauge_strain (fderiv ℝ F y) J (fderiv ℝ (fderiv ℝ F) z (y-z)) (N 0) (N 1)
    (C 0) (C 1) (lift ξ) ξ (b 0) (b 1) z y u v δ site.σ c s
    (sc.differentiable (by simp) y) (ss.differentiable (by simp) y)
    (fun w => ⟨orth 0 w,orth 1 w⟩) (fun w => ⟨right _ w,right _ w,right _ w⟩)
    (fun w => ⟨hess 0 w,hess 1 w⟩)

#print axioms ReachedGaussianPartition.registered_gauge_atom

/-- The two combinations in the preceding receipt differentiate only
the amplitude and chirp. No derivative of the affine phase survives. -/
theorem registered_gauge_channels (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (d : Pos) (z x u : X) :
    let δ := (d:ℝ)^2
    let y := GaussianPrimary.offset z d
    let a := fun v => χ (y v) * Real.exp (-(m.damping (y v) (y v))/2)
    let b := fun v => m.chirp (y v) (y v)/2
    let t := fun v => m.frequency (v-z)/δ + b v
    let c := registeredGroundCarrier m χ 1 d z false
    let s := registeredGroundCarrier m χ 1 d z true
    δ*fderiv ℝ c x u+s x*m.frequency u =
      δ^2*(fderiv ℝ a x u*Real.cos (t x) - a x*Real.sin (t x)*fderiv ℝ b x u) ∧
    δ*fderiv ℝ s x u-c x*m.frequency u =
      δ^2*(fderiv ℝ a x u*Real.sin (t x) + a x*Real.cos (t x)*fderiv ℝ b x u) := by
  intro δ y a b t c s
  have nz : δ ≠ 0 := pow_ne_zero 2 d.property.ne'
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have sa : ContDiff ℝ ∞ a := (sc.comp sy).mul ((((m.damping.contDiff.comp sy).clm_apply sy).neg.div_const 2).exp)
  have sb : ContDiff ℝ ∞ b := ((m.chirp.contDiff.comp sy).clm_apply sy).div_const _
  have dt : HasFDerivAt t (δ⁻¹ • m.frequency + fderiv ℝ b x) x := by
    have affine : HasFDerivAt (fun v => m.frequency (v-z)/δ) (δ⁻¹ • m.frequency) x := by
      simpa [div_eq_inv_mul,Function.comp_def] using
        (m.frequency.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_mul δ⁻¹
    exact affine.add (sb.differentiable (by simp) x).hasFDerivAt
  have da := (sa.differentiable (by simp) x).hasFDerivAt.const_mul δ
  have rc : c = fun v => δ*a v*Real.cos (t v) := by
    funext v
    simp only [c,registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false,δ,a,y,t,b,mul_assoc]
  have rs : s = fun v => δ*a v*Real.sin (t v) := by
    funext v
    simp only [s,registeredGroundCarrier,one_smul,if_true,δ,a,y,t,b,mul_assoc]
  rw [rc,rs,(da.mul dt.cos).fderiv,(da.mul dt.sin).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  constructor <;> field_simp [nz] <;> ring

#print axioms registered_gauge_channels

set_option maxHeartbeats 5400000 in
/-- The chosen two-column perturbation changes the quarter-wave load
by exactly the term that the fixed value and velocity could not remove.
The displayed scale is δ = d². Both derivatives of the local mask are
retained via the actual directional number l. -/
theorem registered_gauge_center (ξ b₀ b₁ : StrongDual ℝ X) (z u : X) (axis : ξ u = 1)
    (δ σ k l a : ℝ) (nz : δ ≠ 0) (A B C₀ C₁ G J H : Y)
    (c s : X → ℝ) (sc : DifferentiableAt ℝ c z) (ss : DifferentiableAt ℝ s z)
    (cz : c z = δ*k) (sz : s z = 0) (dc : fderiv ℝ c z u = δ*l) (ds : fderiv ℝ s z u = k)
    (ja : inner ℝ J A = 0) (jb : inner ℝ J B = 0)
    (jc : σ⁻¹*inner ℝ J C₀ = b₀ u) (je : σ⁻¹*inner ℝ J C₁ = b₁ u)
    (jg : σ⁻¹*inner ℝ J G = 1)
    (ha : σ⁻¹*inner ℝ H A = b₀ u) (hb : σ⁻¹*inner ℝ H B = b₁ u) :
    let L₀ := registeredGaugeSlope ξ b₀ C₀ G
    let L₁ := registeredGaugeSlope ξ b₁ C₁ G
    let V := registeredGaugeField c s z δ A B C₀ C₁ L₀ L₁
    let W := registeredGaugeField s (-c) z δ A B C₀ C₁ L₀ L₁
    let «D» := fderiv ℝ V z u
    let I := fderiv ℝ W z u
    let change := k • (C₀-L₀ u) + (δ*l) • C₁
    «D» = (δ*l) • A - k • B + δ • change ∧
    I = k • A + (δ*l) • B + δ • (k • (C₁-L₁ u) - (δ*l) • C₀) ∧
    σ⁻¹ * (a^2*inner ℝ H «D» - 2*inner ℝ J I -
      a^2*δ⁻¹*inner ℝ J ((2:ℝ) • I - δ⁻¹ • V z)) =
      a^2*δ*(σ⁻¹*inner ℝ H change + 3*l*b₀ u) + 2*δ^2*l*b₀ u := by
  intro L₀ L₁ V W «D» I change
  have d : «D» = (δ*l) • A - k • B + δ • change := by
    unfold «D» V
    rw [registered_gauge_derivative c s z δ A B C₀ C₁ L₀ L₁ z u sc ss]
    simp only [registeredGaugeChange,cz,sz,dc,ds,sub_self,map_zero,change]
    module
  have i : I = k • A + (δ*l) • B + δ • (k • (C₁-L₁ u) - (δ*l) • C₀) := by
    unfold I W
    rw [registered_gauge_derivative s (-c) z δ A B C₀ C₁ L₀ L₁ z u ss sc.neg]
    rw [show fderiv ℝ (-c) z = -fderiv ℝ c z from sc.hasFDerivAt.neg.fderiv]
    simp only [registeredGaugeChange,Pi.neg_apply,ContinuousLinearMap.neg_apply,cz,sz,dc,ds,sub_self,map_zero]
    module
  refine ⟨d,i,?_⟩
  have norm : δ⁻¹ • V z = k • (A + δ • C₁) := by
    simp only [V,registeredGaugeField,cz,sz,sub_self,map_zero,sub_zero,zero_smul,
      smul_smul,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have flat : σ⁻¹*inner ℝ J (C₁-L₁ u) = 0 := by
    simp only [L₁,registeredGaugeSlope,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply,axis,one_smul,inner_sub_right,inner_add_right,real_inner_smul_right]
    linear_combination 1/2*je - b₁ u/2*jg
  have HD : σ⁻¹ * inner ℝ H «D» =
      δ*l*b₀ u - k*b₁ u + δ*(σ⁻¹ * inner ℝ H change) := by
    rw [d]
    simp only [inner_add_right,inner_sub_right,real_inner_smul_right]
    linear_combination δ*l*ha - k*hb
  have JI : σ⁻¹ * inner ℝ J I = -(δ^2*l*b₀ u) := by
    rw [i]
    simp only [inner_add_right,inner_sub_right,real_inner_smul_right,ja,jb] at flat ⊢
    linear_combination δ*k*flat - δ^2*l*jc
  have JV : σ⁻¹ * inner ℝ J (δ⁻¹ • V z) = k*δ*b₁ u := by
    rw [norm]
    simp only [inner_add_right,real_inner_smul_right,ja]
    linear_combination k*δ*je
  rw [inner_sub_right,real_inner_smul_right]
  calc
    _ = a^2*(σ⁻¹ * inner ℝ H «D») - 2*(σ⁻¹ * inner ℝ J I) -
        a^2*δ⁻¹*(2*(σ⁻¹ * inner ℝ J I) - σ⁻¹ * inner ℝ J (δ⁻¹ • V z)) := by ring
    _ = _ := by rw [HD,JI,JV]; field_simp [nz] <;> ring

#print axioms registered_gauge_center

section SupportPrice

def registeredGaugeSignal (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (im : Bool) (y : X) : ℝ :=
  χ y * Real.exp (-(m.damping y y)/2) *
    (if im then Real.sin (m.chirp y y/2) else Real.cos (m.chirp y y/2))

theorem registered_gauge_signal_smooth (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (im : Bool) (smooth : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (registeredGaugeSignal m χ im) := by
  have a : ContDiff ℝ ∞ (fun y => χ y * Real.exp (-(m.damping y y)/2)) := smooth.mul (((m.damping.contDiff.clm_apply contDiff_id).neg.div_const 2).exp)
  have t : ContDiff ℝ ∞ (fun y => m.chirp y y / 2) :=
    (m.chirp.contDiff.clm_apply contDiff_id).div_const _
  cases im
  · exact a.mul t.cos
  · exact a.mul t.sin

set_option maxHeartbeats 3800000 in
/-- Recover both normalized profiles from the physical fields, even when
the material is only specified by its native output. -/
theorem registered_gauge_profiles {site : Site} (T : FixedGaussianMaterial site)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (freq : T.frequency = m.frequency)
    (C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) :
    let z := T.center
    let d := T.width
    let c := registeredGroundCarrier m T.cutoff 1 d z false
    let s := registeredGroundCarrier m T.cutoff 1 d z true
    let V := fun a b => registeredGaugeField a b z ((d:ℝ)^2)
      (m.realCoeff 0) (m.imagCoeff 0) C₀ C₁ L₀ L₁
    let P := fun y : X => m.realCoeff 0 + (d:ℝ)^2 • C₁ - L₀ ((d:ℝ) • y)
    let Q := fun y : X => m.imagCoeff 0 - (d:ℝ)^2 • C₀ - L₁ ((d:ℝ) • y)
    let g := registeredGaugeSignal m T.cutoff false
    let j := registeredGaugeSignal m T.cutoff true
    T.nativeReal = V c s → T.nativeImag = V s (-c) →
      registeredCoreProfile T false = (fun y => g y • P y - j y • Q y) ∧
      registeredCoreProfile T true = (fun y => j y • P y + g y • Q y) := by
  intro z d c s V P Q g j re im
  let δ := (d:ℝ)^2
  have nz : δ ≠ 0 := pow_ne_zero _ d.property.ne'
  have read (y : X) :
      registeredCoreProfile T false y = g y • P y - j y • Q y ∧
      registeredCoreProfile T true y = j y • P y + g y • Q y := by
    let x := z+(d:ℝ) • y
    let t := GaussianPrimary.phase m.frequency z x/δ
    have yy : GaussianPrimary.offset z d x = y := GaussianPrimary.offset_centered d.property.ne' z y
    have back : x-z = (d:ℝ) • y := add_sub_cancel_left _ _
    have hc : c x = δ*(Real.cos t*g y - Real.sin t*j y) := by
      simp only [c,registeredGroundCarrier,one_smul,yy,g,j,registeredGaugeSignal,
        Bool.false_eq_true,if_false,if_true,t,GaussianPrimary.phase,δ,Real.cos_add]
      ring
    have hs : s x = δ*(Real.sin t*g y + Real.cos t*j y) := by
      simp only [s,registeredGroundCarrier,one_smul,yy,g,j,registeredGaugeSignal,
        Bool.false_eq_true,if_false,if_true,t,GaussianPrimary.phase,δ,Real.sin_add]
      ring
    have r : T.nativeReal x = Real.cos t • (δ • registeredCoreProfile T false y) -
        Real.sin t • (δ • registeredCoreProfile T true y) := by
      rw [← yy]
      change GaussianPrimary.realPosition T.frequency T.realShape T.imagShape z d x = _
      rw [freq]
      exact (GaussianPrimary.position_rotation m.frequency T.realShape T.imagShape z d x).1
    have i : T.nativeImag x = Real.sin t • (δ • registeredCoreProfile T false y) +
        Real.cos t • (δ • registeredCoreProfile T true y) := by
      rw [← yy]
      change GaussianPrimary.imagPosition T.frequency T.realShape T.imagShape z d x = _
      rw [freq]
      exact (GaussianPrimary.position_rotation m.frequency T.realShape T.imagShape z d x).2
    have undo (a : Y) : (Real.cos t ^ 2 + Real.sin t ^ 2) • (δ • a) = δ • a := by
      rw [Real.cos_sq_add_sin_sq,one_smul]
    have cancel {a b : Y} (h : δ • a = δ • b) : a = b := by
      simpa only [inv_smul_smul₀ nz] using congrArg (fun w : Y => δ⁻¹ • w) h
    constructor
    · apply cancel
      calc
        _ = Real.cos t • T.nativeReal x + Real.sin t • T.nativeImag x := by
          rw [← undo (registeredCoreProfile T false y),r,i]
          module
        _ = _ := by
          rw [re,im,← undo (g y • P y - j y • Q y)]
          simp only [V,registeredGaugeField,Pi.neg_apply,hc,hs,back,P,Q,δ]
          module
    apply cancel
    calc
      _ = Real.cos t • T.nativeImag x - Real.sin t • T.nativeReal x := by
        rw [← undo (registeredCoreProfile T true y),r,i]
        module
      _ = _ := by
        rw [re,im,← undo (j y • P y + g y • Q y)]
        simp only [V,registeredGaugeField,Pi.neg_apply,hc,hs,back,P,Q,δ]
        module
  exact ⟨funext fun y => (read y).1,funext fun y => (read y).2⟩

#print axioms registered_gauge_profiles

set_option maxHeartbeats 3300000 in
theorem registered_gauge_profile_cost {site : Site} (T : FixedGaussianMaterial site)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (freq : T.frequency = m.frequency)
    (C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (N : ℕ) :
    let z := T.center
    let d := T.width
    let c := registeredGroundCarrier m T.cutoff 1 d z false
    let s := registeredGroundCarrier m T.cutoff 1 d z true
    let V := fun a b => registeredGaugeField a b z ((d:ℝ)^2)
      (m.realCoeff 0) (m.imagCoeff 0) C₀ C₁ L₀ L₁
    let Z := GaussianPrimary.offset z d '' T.body
    let ell : Pos := ⟨1,one_pos⟩
    let K := fun im => registeredWindowCost (N+1) ell Z (registeredGaugeSignal m T.cutoff im)
    let r := registeredWindowCost (N+1) ell Z (id : X → X)
    let P := ‖m.realCoeff 0 + (d:ℝ)^2 • C₁‖ + ‖L₀‖*(|d.val| * r)
    let Q := ‖m.imagCoeff 0 - (d:ℝ)^2 • C₀‖ + ‖L₁‖*(|d.val| * r)
    T.nativeReal = V c s → T.nativeImag = V s (-c) →
      registeredTransitionShape T N ≤ max
        (2^(N+1)*K false*P + 2^(N+1)*K true*Q)
        (2^(N+1)*K true*P + 2^(N+1)*K false*Q) := by
  intro z d c s V Z ell K r P Q re im
  have off : ContDiff ℝ ∞ (GaussianPrimary.offset z d) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact Z :=
    (primaryCutoffBody_compact T.cutoff T.compact z d).image off.continuous
  have sig (i : Bool) : ForcingJet (N+1) ell univ Z (registeredGaugeSignal m T.cutoff i) (K i) :=
    (registered_window_jet (N+1) ell Z univ _ compact isOpen_univ (subset_univ _)
      (registered_gauge_signal_smooth m T.cutoff i T.regular).contDiffOn).1
  have coord := ForcingJet.scale isOpen_univ (subset_univ Z) (d:ℝ)
    (registered_window_jet (N+1) ell Z univ id compact isOpen_univ (subset_univ _)
      contDiff_id.contDiffOn).1
  have p := ForcingJet.sub isOpen_univ (subset_univ Z) (ForcingJet.const (m.realCoeff 0 + (d:ℝ)^2 • C₁))
    (ForcingJet.linear isOpen_univ (subset_univ Z) L₀ coord)
  have q := ForcingJet.sub isOpen_univ (subset_univ Z) (ForcingJet.const (m.imagCoeff 0 - (d:ℝ)^2 • C₀))
    (ForcingJet.linear isOpen_univ (subset_univ Z) L₁ coord)
  obtain ⟨a,b⟩ := registered_gauge_profiles T m freq C₀ C₁ L₀ L₁ re im
  change max (registeredWindowCost (N+1) ell Z (registeredCoreProfile T false))
    (registeredWindowCost (N+1) ell Z (registeredCoreProfile T true)) ≤ _
  rw [a,b]
  have left := ForcingJet.sub isOpen_univ (subset_univ Z)
    (ForcingJet.product isOpen_univ (subset_univ Z) (sig false) p)
    (ForcingJet.product isOpen_univ (subset_univ Z) (sig true) q)
  have right := ForcingJet.add isOpen_univ (subset_univ Z)
    (ForcingJet.product isOpen_univ (subset_univ Z) (sig true) p)
    (ForcingJet.product isOpen_univ (subset_univ Z) (sig false) q)
  exact max_le_max
    ((registered_window_jet (N+1) ell Z univ _ compact isOpen_univ (subset_univ _) left.smooth).2 _ left)
    ((registered_window_jet (N+1) ell Z univ _ compact isOpen_univ (subset_univ _) right.smooth).2 _ right)

#print axioms registered_gauge_profile_cost

set_option maxHeartbeats 3200000 in
theorem registered_gauge_slow_rotation (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (d : Pos) (z x u : X) :
    let δ := (d:ℝ)^2
    let y := GaussianPrimary.offset z d
    let t := GaussianPrimary.phase m.frequency z x/δ
    let g := registeredGaugeSignal m χ false ∘ y
    let j := registeredGaugeSignal m χ true ∘ y
    let c := registeredGroundCarrier m χ 1 d z false
    let s := registeredGroundCarrier m χ 1 d z true
    δ*fderiv ℝ c x u+s x*m.frequency u =
      δ^2*(Real.cos t*fderiv ℝ g x u - Real.sin t*fderiv ℝ j x u) ∧
    δ*fderiv ℝ s x u-c x*m.frequency u =
      δ^2*(Real.cos t*fderiv ℝ j x u + Real.sin t*fderiv ℝ g x u) := by
  intro δ y t g j c s
  let a := fun v => χ (y v) * Real.exp (-(m.damping (y v) (y v))/2)
  let b := fun v => m.chirp (y v) (y v)/2
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have sa : ContDiff ℝ ∞ a := (sc.comp sy).mul ((((m.damping.contDiff.comp sy).clm_apply sy).neg.div_const 2).exp)
  have sb : ContDiff ℝ ∞ b := ((m.chirp.contDiff.comp sy).clm_apply sy).div_const _
  have da := (sa.differentiable (by simp) x).hasFDerivAt
  have db := (sb.differentiable (by simp) x).hasFDerivAt
  have dg : g = fun v => a v * Real.cos (b v) := rfl
  have dj : j = fun v => a v * Real.sin (b v) := rfl
  obtain ⟨r,i⟩ := registered_gauge_channels m χ sc d z x u
  change δ*fderiv ℝ c x u+s x*m.frequency u =
      δ^2*(fderiv ℝ a x u*Real.cos (t+b x) - a x*Real.sin (t+b x)*fderiv ℝ b x u) at r
  change δ*fderiv ℝ s x u-c x*m.frequency u =
      δ^2*(fderiv ℝ a x u*Real.sin (t+b x) + a x*Real.cos (t+b x)*fderiv ℝ b x u) at i
  rw [r,i,dg,dj,(da.mul db.cos).fderiv,(da.mul db.sin).fderiv,Real.cos_add,Real.sin_add]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  constructor <;> ring

private theorem registered_gauge_pull {N : ℕ} (d : Pos) (z : X) (Z : Set X) (g : X → ℝ)
    (K : ℝ) (jet : ForcingJet N ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z) g K) :
    ForcingJet N d univ Z (g ∘ GaussianPrimary.offset z d) K := by
  let f := g ∘ GaussianPrimary.offset z d
  have off : ContDiff ℝ ∞ (GaussianPrimary.offset z d) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have sm : ContDiff ℝ ∞ f := (contDiffOn_univ.mp jet.smooth).comp off
  have same : (fun y => f (z+(d:ℝ) • y)) = g :=
    funext fun y => congrArg g (GaussianPrimary.offset_centered d.property.ne' z y)
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),jet.budget.2.1,?_⟩
  intro k hk x hx
  let y := GaussianPrimary.offset z d x
  have back : z+(d:ℝ) • y = x := by
    change z+(d:ℝ) • ((d:ℝ)⁻¹ • (x-z)) = x
    rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
  have b : (1:ℝ)^k * ‖iteratedFDeriv ℝ k g y‖ ≤ K :=
    jet.budget.2.2 k hk y ⟨x,hx,rfl⟩
  rw [one_pow,one_mul,← same,registered_affine_jet_norm,back] at b
  exact b

private theorem registered_gauge_deriv_cost {N : ℕ} {d : Pos} {Z : Set X} {g : X → ℝ}
    {K : ℝ} (jet : ForcingJet (N+1) d univ Z g K) (u : X) :
    ForcingJet N d univ Z (fun x => fderiv ℝ g x u) (‖u‖*(K/(d:ℝ))) := by
  have raw : ForcingJet N d univ Z (fderiv ℝ g) (K/(d:ℝ)) := by
    apply ForcingJet.derivative isOpen_univ jet.smooth (div_nonneg jet.budget.2.1 d.property.le)
    intro l hl x hx
    rw [le_div_iff₀ d.property]
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
      jet.budget.2.2 (l+1) (Nat.succ_le_succ hl) x hx
  let L : StrongDual ℝ X →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
  have cap : ‖L‖ ≤ ‖u‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    exact (a.le_opNorm u).trans_eq (mul_comm _ _)
  exact (ForcingJet.linear isOpen_univ (subset_univ Z) L raw).increase
    (mul_le_mul_of_nonneg_right cap raw.budget.2.1)

set_option maxHeartbeats 3500000 in
/-- The cutoff is differentiated at its actual slow width. The two
fast terms cancel before taking the jet, leaving the factor d³. -/
theorem registered_gauge_slow_cost (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (d : Pos) (small : (d:ℝ) ≤ 1)
    (z : X) (Z : Set X) (compact : IsCompact Z) (N : ℕ) (u : X) :
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let y := GaussianPrimary.offset z d
    let K := fun i => registeredWindowCost (N+1) ⟨1,one_pos⟩ (y '' Z)
      (registeredGaugeSignal m χ i)
    let C := (d:ℝ)^3*2^N*(max 1 ‖m.frequency‖)^N*‖u‖*(K false+K true)
    let c := registeredGroundCarrier m χ 1 d z false
    let s := registeredGroundCarrier m χ 1 d z true
    ForcingJet N δ univ Z (fun x => (δ:ℝ)*fderiv ℝ c x u+s x*m.frequency u) C ∧
    ForcingJet N δ univ Z (fun x => (δ:ℝ)*fderiv ℝ s x u-c x*m.frequency u) C := by
  intro δ y K C c s
  have off : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have fit : (δ:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.property.le small
  have paid (i : Bool) : ForcingJet N δ univ Z
      (fun x => fderiv ℝ (registeredGaugeSignal m χ i ∘ y) x u) (‖u‖*(K i/(d:ℝ))) := by
    have jet := (registered_window_jet (N+1) ⟨1,one_pos⟩ (y '' Z) univ _
      (compact.image off.continuous) isOpen_univ (subset_univ _)
      (registered_gauge_signal_smooth m χ i sc).contDiffOn).1
    have raw := registered_gauge_deriv_cost (registered_gauge_pull d z Z _ _ jet) u
    simpa only [max_eq_left ((div_le_one d.property).mpr fit),one_pow,one_mul] using
      raw.change_width (v:=δ) (le_refl N) (Subset.refl univ) (Subset.refl Z)
  obtain ⟨r,t⟩ := registered_K_trig m.frequency z δ N
  have a := registered_trim_jet r Subset.rfl (subset_univ Z)
  have b := registered_trim_jet t Subset.rfl (subset_univ Z)
  have left := ForcingJet.scale isOpen_univ (subset_univ Z) ((δ:ℝ)^2)
    (ForcingJet.sub isOpen_univ (subset_univ Z)
      (ForcingJet.product isOpen_univ (subset_univ Z) a (paid false))
      (ForcingJet.product isOpen_univ (subset_univ Z) b (paid true)))
  have right := ForcingJet.scale isOpen_univ (subset_univ Z) ((δ:ℝ)^2)
    (ForcingJet.add isOpen_univ (subset_univ Z)
      (ForcingJet.product isOpen_univ (subset_univ Z) a (paid true))
      (ForcingJet.product isOpen_univ (subset_univ Z) b (paid false)))
  have nz := d.property.ne'
  constructor
  · apply ForcingJet.congr isOpen_univ (subset_univ Z) (left.increase («D»:=C) (by
      rw [abs_of_nonneg (sq_nonneg _)]
      apply le_of_eq
      dsimp only [δ,C]
      field_simp [nz] <;> ring))
    exact fun x _ => (registered_gauge_slow_rotation m χ sc d z x u).1
  apply ForcingJet.congr isOpen_univ (subset_univ Z) (right.increase («D»:=C) (by
    rw [abs_of_nonneg (sq_nonneg _)]
    apply le_of_eq
    dsimp only [δ,C]
    field_simp [nz] <;> ring))
  exact fun x _ => (registered_gauge_slow_rotation m χ sc d z x u).2

#print axioms registered_gauge_slow_rotation
#print axioms registered_gauge_slow_cost

/-- Cost of the unsymmetrized Taylor term. The two reference increments
are charged separately at orders two and one. -/
def registeredGaugeTailCost (N : ℕ) (δ r R₁ R₂ «D» E : ℝ)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (u v : X) : ℝ :=
  let p := ‖u‖*(«D»/δ)
  let q := ‖u‖*(E/δ)
  let move := 2^N*p*(‖δ • C₁‖+‖L₀‖*r) + 2^N*q*(‖(-δ) • C₀‖+‖L₁‖*r)
    + 2^N*«D»*‖L₀ u‖ + 2^N*E*‖L₁ u‖
  2^N*(‖v‖*R₂)*(2^N*p*‖A‖+2^N*q*‖B‖) + 2^N*(‖v‖*R₁)*move

set_option maxHeartbeats 4300000 in
theorem registered_gauge_tail_cost (N : ℕ) (δ : Pos) (O Z : Set X)
    (op : IsOpen O) (sub : Z ⊆ O) (compact : IsCompact Z)
    (F : X → X →L[ℝ] Y) (sf : ContDiffOn ℝ ∞ F O)
    (J : X →L[ℝ] Y) (H : X →L[ℝ] X →L[ℝ] Y)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (z u v : X)
    (c s : X → ℝ) (sc : ContDiff ℝ ∞ c) (ss : ContDiff ℝ ∞ s) :
    let h := fun x => x-z
    let r := registeredWindowCost N δ Z h
    let R₁ := registeredWindowCost N δ Z (fun x => F x-J)
    let R₂ := registeredWindowCost N δ Z (fun x => F x-J-H (h x))
    let «D» := registeredWindowCost (N+1) δ Z c
    let E := registeredWindowCost (N+1) δ Z s
    let change := fun x w => registeredGaugeChange δ (c x) (s x)
      (fderiv ℝ c x w) (fderiv ℝ s x w) C₀ C₁ L₀ L₁ (h x) w
    ForcingJet N δ O Z (fun x => registeredGaugeTail (F x) J (H (h x)) A B
      (fderiv ℝ c x) (fderiv ℝ s x) (change x) u v)
      (registeredGaugeTailCost N δ r R₁ R₂ «D» E A B C₀ C₁ L₀ L₁ u v) := by
  intro h r R₁ R₂ «D» E change
  have sh : ContDiff ℝ ∞ h := contDiff_id.sub contDiff_const
  have coord := (registered_window_jet N δ Z O h compact op sub sh.contDiffOn).1
  have f₁ := (registered_window_jet N δ Z O (fun x => F x-J) compact op sub
    (sf.sub contDiffOn_const)).1
  have f₂ := (registered_window_jet N δ Z O (fun x => F x-J-H (h x)) compact op sub
    ((sf.sub contDiffOn_const).sub (H.contDiff.comp sh).contDiffOn)).1
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y v
  have cap : ‖ev‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    exact (a.le_opNorm v).trans_eq (mul_comm _ _)
  have first := (ForcingJet.linear op sub ev f₁).increase
    (mul_le_mul_of_nonneg_right cap f₁.budget.2.1)
  have second := (ForcingJet.linear op sub ev f₂).increase
    (mul_le_mul_of_nonneg_right cap f₂.budget.2.1)
  have jc := (registered_window_jet (N+1) δ Z univ c compact isOpen_univ (subset_univ Z) sc.contDiffOn).1
  have js := (registered_window_jet (N+1) δ Z univ s compact isOpen_univ (subset_univ Z) ss.contDiffOn).1
  have dc := registered_trim_jet (registered_gauge_deriv_cost jc u) (subset_univ O) (Subset.refl Z)
  have ds := registered_trim_jet (registered_gauge_deriv_cost js u) (subset_univ O) (Subset.refl Z)
  have a := registered_trim_jet (registered_lower_jet jc) (subset_univ O) (Subset.refl Z)
  have b := registered_trim_jet (registered_lower_jet js) (subset_univ O) (Subset.refl Z)
  have p := ForcingJet.sub op sub (ForcingJet.const ((δ:ℝ) • C₁)) (ForcingJet.linear op sub L₀ coord)
  have q := ForcingJet.sub op sub (ForcingJet.const ((-(δ:ℝ)) • C₀)) (ForcingJet.linear op sub L₁ coord)
  have base := ForcingJet.sub op sub (ForcingJet.product op sub dc (ForcingJet.const A))
    (ForcingJet.product op sub ds (ForcingJet.const B))
  have move := ForcingJet.add op sub (ForcingJet.sub op sub
    (ForcingJet.sub op sub (ForcingJet.product op sub dc p) (ForcingJet.product op sub ds q))
    (ForcingJet.product op sub a (ForcingJet.const (L₀ u))))
    (ForcingJet.product op sub b (ForcingJet.const (L₁ u)))
  let ip : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have bound : ‖ip‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => norm_inner_le_norm x y)
  exact ForcingJet.add op sub (ForcingJet.bilinear op sub ip bound second base)
    (ForcingJet.bilinear op sub ip bound first move)

#print axioms registered_gauge_tail_cost

set_option maxHeartbeats 5500000 in
/-- Apply directly to the identity returned by registered_gauge_atom. -/
theorem registered_gauge_support_cost (N : ℕ) (O Z : Set X)
    (op : IsOpen O) (sub : Z ⊆ O) (compact : IsCompact Z)
    (F : X → X →L[ℝ] Y) (sf : ContDiffOn ℝ ∞ F O)
    (J : X →L[ℝ] Y) (H : X →L[ℝ] X →L[ℝ] Y)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (χ : X → ℝ) (regular : ContDiff ℝ ∞ χ)
    (d : Pos) (small : (d:ℝ) ≤ 1) (z u v : X) (b : Fin 2 → StrongDual ℝ X)
    (σ : ℝ) (out : X → ℝ) :
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let h := fun x => x-z
    let c := registeredGroundCarrier m χ 1 d z false
    let s := registeredGroundCarrier m χ 1 d z true
    let r := registeredWindowCost N δ Z h
    let R₁ := registeredWindowCost N δ Z (fun x => F x-J)
    let R₂ := registeredWindowCost N δ Z (fun x => F x-J-H (h x))
    let «D» := registeredWindowCost (N+1) δ Z c
    let E := registeredWindowCost (N+1) δ Z s
    let K := fun i => registeredWindowCost (N+1) ⟨1,one_pos⟩ (GaussianPrimary.offset z d '' Z)
      (registeredGaugeSignal m χ i)
    let P := registeredGaugeTailCost N δ r R₁ R₂ «D» E A B C₀ C₁ L₀ L₁
    let W := fun w : X => (d:ℝ)^3*2^N*(max 1 ‖m.frequency‖)^N*‖w‖*(K false+K true)
    let S := fun w t : X => |b 1 t| * W w + |b 0 t| * W w
    (∀ x ∈ O,
      let dc := fderiv ℝ c x
      let ds := fderiv ℝ s x
      let change := fun w => registeredGaugeChange δ (c x) (s x) (dc w) (ds w) C₀ C₁ L₀ L₁ (h x) w
      let tail := registeredGaugeTail (F x) J (H (h x)) A B dc ds change
      let slow := fun w t => ((δ:ℝ)*dc w+s x*m.frequency w)*b 1 t + ((δ:ℝ)*ds w-c x*m.frequency w)*b 0 t
      out x = σ⁻¹*(tail u v+tail v u) + slow u v+slow v u) →
    ForcingJet N δ O Z out (|σ⁻¹| * (P u v+P v u) + S u v + S v u) := by
  intro δ h c s r R₁ R₂ «D» E K P W S eq
  let off := GaussianPrimary.offset z d
  let t := fun x => m.frequency (x-z)/(d:ℝ)^2 + m.chirp (off x) (off x)/2
  let amp := fun x => (d:ℝ)^2*χ (off x)*Real.exp (-(m.damping (off x) (off x))/2)
  have so : ContDiff ℝ ∞ off := (contDiff_id.sub contDiff_const).const_smul _
  have st : ContDiff ℝ ∞ t :=
    ((m.frequency.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _).add
      (((m.chirp.contDiff.comp so).clm_apply so).div_const _)
  have sa : ContDiff ℝ ∞ amp := (contDiff_const.mul (regular.comp so)).mul
    ((((m.damping.contDiff.comp so).clm_apply so).neg.div_const 2).exp)
  have sc : ContDiff ℝ ∞ c := by
    have same : c = fun x => amp x*Real.cos (t x) := by
      funext x
      simp only [c,registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false] <;> rfl
    rw [same]
    exact sa.mul st.cos
  have ss : ContDiff ℝ ∞ s := by
    have same : s = fun x => amp x*Real.sin (t x) := by
      funext x
      simp only [s,registeredGroundCarrier,one_smul,if_true] <;> rfl
    rw [same]
    exact sa.mul st.sin
  have tail (w k : X) := registered_gauge_tail_cost N δ O Z op sub compact F sf J H
    A B C₀ C₁ L₀ L₁ z w k c s sc ss
  have slow (w k : X) : ForcingJet N δ O Z
      (fun x => ((δ:ℝ)*fderiv ℝ c x w+s x*m.frequency w)*b 1 k +
        ((δ:ℝ)*fderiv ℝ s x w-c x*m.frequency w)*b 0 k) (S w k) := by
    obtain ⟨a,e⟩ := registered_gauge_slow_cost m χ regular d small z Z compact N w
    apply ForcingJet.congr op sub (ForcingJet.add op sub
      (ForcingJet.scale op sub (b 1 k) (registered_trim_jet a (subset_univ O) (Subset.refl Z)))
      (ForcingJet.scale op sub (b 0 k) (registered_trim_jet e (subset_univ O) (Subset.refl Z))))
    intro x _
    exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
  exact ForcingJet.congr op sub (ForcingJet.add op sub (ForcingJet.add op sub
    (ForcingJet.scale op sub σ⁻¹ (ForcingJet.add op sub (tail u v) (tail v u))) (slow u v))
    (slow v u)) (fun x hx => eq x hx)

#print axioms registered_gauge_support_cost

set_option maxHeartbeats 4200000 in
private theorem registered_gauge_scalar (N : ℕ)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (rate value : ℝ) (positive : 0 < rate)
    (floor : ∀ u : X, rate*‖u‖^2 ≤ m.damping u u)
    (size : ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ value)
    (w : Y) (unit : ‖w‖ = 1) (scale : ℝ) (hs : scale ∈ Icc (0:ℝ) 1)
    (Z : Set X) (im : Bool) :
    let A := groundParameterMenu n rate value positive
    ForcingJet N ⟨1,one_pos⟩ univ Z
      (registeredGaugeSignal m (fun y => A.cutoff (scale • y)) im) (A.positionPrice N) := by
  intro A
  let p : GroundParameterSpace n := ((0,0),0,m.damping,m.chirp,w,0)
  have inside : p ∈ A.parameters := by
    change p ∈ groundParameterBody n rate value
    refine ⟨?_,Set.mem_iInter.mpr floor⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    change max ‖m.frequency‖ (max ‖m.damping‖ (max ‖m.chirp‖ (max ‖m.realCoeff 0‖ ‖m.imagCoeff 0‖))) ≤ value at size
    change max (max ‖(0:ℝ)‖ ‖(0:ℝ)‖)
      (max ‖(0:StrongDual ℝ X)‖ (max ‖m.damping‖ (max ‖m.chirp‖ (max ‖w‖ ‖(0:Y)‖)))) ≤ max 1 value
    simp only [max_le_iff] at size
    simp only [abs_zero,norm_zero,unit,max_le_iff]
    have one : (1:ℝ) ≤ max 1 value := le_max_left _ _
    have z := zero_le_one.trans one
    have top : value ≤ max 1 value := le_max_right _ _
    exact ⟨⟨z,z⟩,z,size.2.1.trans top,size.2.2.1.trans top,one,z⟩
  let read : Y →L[ℝ] ℝ := innerSL ℝ w
  have short : ‖read‖ ≤ 1 := (ContinuousLinearMap.opNorm_le_bound read (norm_nonneg w)
    (fun z => norm_inner_le_norm w z)).trans_eq unit
  have field := (A.paid N hs inside Z).2 true im
  have jet := ForcingJet.linear isOpen_univ (subset_univ Z) read field
  apply ForcingJet.congr isOpen_univ (subset_univ Z) (jet.increase («D»:=(A.positionPrice N:ℝ))
    ((mul_le_mul_of_nonneg_right short field.budget.2.1).trans_eq (one_mul _)))
  intro y _
  have poly (f : Fin 1 → Y) :
      (A.mark p).polynomial A.coordinate A.grade A.powers f y = f 0 := by
    change (A.mark p).polynomial A.coordinate (fun _ => 0) (fun _ _ => 0) f y = _
    simp [PolynomialMark.polynomial,Fin.sum_univ_one]
  have real : (A.mark p).realCoeff 0 = w := rfl
  have imag : (A.mark p).imagCoeff 0 = 0 := rfl
  have damp : (A.mark p).damping = m.damping := rfl
  have chirp : (A.mark p).chirp = m.chirp := rfl
  rw [Function.comp_apply,growingPrimaryProfile_eq]
  simp only [PolynomialMark.chirped,poly,real,imag,damp,chirp,if_true,smul_zero,add_zero,sub_zero]
  change _ = inner ℝ w _
  cases im <;> simp only [registeredGaugeSignal,Bool.false_eq_true,if_true,if_false,
    real_inner_smul_right,real_inner_self_eq_norm_sq,unit,neg_div] <;> ring

set_option maxHeartbeats 4500000 in
theorem ReachedGaussianPartition.registered_gauge_signal (order N : ℕ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0<rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    (d w : Pos) (small : (d:ℝ)≤1) (within : (d:ℝ)≤w)
    (bumps : E₀.PhysicalBumps R w) (siteSmall : (site.scale:ℝ)≤1) (scale : ℝ)
    (hs : scale∈Icc (0:ℝ) 1) (c : X) (hc : c∈(E₀.equation R i).domain)
    (θ : (R i.val).packet.commonBody) (Z : Set X) :
    let G := E₀.gaussian R order i
    let mk : PolynomialMark (Fin 1) n (criticalDim n) := (G.menu a).mark θ ((d:ℝ),c)
    let A := groundParameterMenu n rate value positive
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let fee := (2:ℝ)^N * materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ N *
      (A.positionPrice N:ℝ)
    ∀ im : Bool, ForcingJet N ⟨1,one_pos⟩ univ Z
      (registeredGaugeSignal mk (fun y => mask (c+(d:ℝ) • y)*(R i.val).ground.cut (scale • y)) im) fee := by
  intro G mk A mask fee im
  have mark := (R i.val).gaussian_mark_bounds (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order rate value early a θ ⟨c,hc⟩ (d:ℝ)
  let S := R i.val
  let field := S.packet.original a
  let pt := (c,field.offset c + S.packet.samplingRadius • (S.packet.key a θ).val)
  have live : pt ∈ field.angular.guard := S.packet.phasePoint_mem a θ c (S.subset hc)
  obtain ⟨nz,ind⟩ := registered_native_polarizations (field.angular.physical pt live)
  obtain ⟨u,v,hu,ka,kb⟩ := registered_joint_directions (field.frequency pt) (field.angular.right pt) nz ind
  let W := field.angular.realGround 1 pt
  have ne : W ≠ 0 := by
    intro zero
    have key := (field.angular.realGround_hessian_pairing 1 live v u).trans kb
    have zw : field.angular.realGround 1 pt = 0 := zero
    simp [zw] at key
  have normW := norm_ne_zero_iff.mpr ne
  have unit : ‖(‖W‖⁻¹) • W‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ normW]
  have scalar := registered_gauge_scalar N mk rate value positive mark.1 mark.2 _ unit scale hs Z im
  have maskJet := E₀.charged_offset_mask_price R i N w d within bumps siteSmall c Z
  apply ForcingJet.congr isOpen_univ (subset_univ Z)
    (ForcingJet.product isOpen_univ (subset_univ Z) maskJet scalar)
  intro y _
  rw [cut]
  simp only [registeredGaugeSignal,smul_eq_mul,mul_assoc]
  <;> rfl

#print axioms ReachedGaussianPartition.registered_gauge_signal

set_option maxHeartbeats 3600000 in
/-- The two physical carrier fees in the Taylor estimate are each
quadratic in width before the single velocity division. -/
theorem registered_gauge_carrier_cost (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (d : Pos) (small : (d:ℝ) ≤ 1)
    (z : X) (Z : Set X) (compact : IsCompact Z) (N : ℕ) :
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let y := GaussianPrimary.offset z d
    let K := fun i => registeredWindowCost N ⟨1,one_pos⟩ (y '' Z)
      (registeredGaugeSignal m χ i)
    let C := 2^N*(max 1 ‖m.frequency‖)^N*(K false+K true)
    ∀ i, registeredWindowCost N δ Z (registeredGroundCarrier m χ 1 d z i) ≤ (δ:ℝ)*C := by
  intro δ y K C i
  have off : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have fit : (δ:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.property.le small
  have paid (j : Bool) : ForcingJet N δ univ Z
      (registeredGaugeSignal m χ j ∘ y) (K j) := by
    have jet := (registered_window_jet N ⟨1,one_pos⟩ (y '' Z) univ _
      (compact.image off.continuous) isOpen_univ (subset_univ _)
      (registered_gauge_signal_smooth m χ j sc).contDiffOn).1
    have raw := registered_gauge_pull d z Z _ _ jet
    simpa only [max_eq_left ((div_le_one d.property).mpr fit),one_pow,one_mul] using
      raw.change_width (v:=δ) (le_refl N) (Subset.refl univ) (Subset.refl Z)
  obtain ⟨r,t⟩ := registered_K_trig m.frequency z δ N
  have a := registered_trim_jet r (Subset.refl univ) (subset_univ Z)
  have b := registered_trim_jet t (Subset.refl univ) (subset_univ Z)
  have price : ForcingJet N δ univ Z (registeredGroundCarrier m χ 1 d z i) ((δ:ℝ)*C) := by
    cases i
    · have left := ForcingJet.scale isOpen_univ (subset_univ Z) (δ:ℝ)
        (ForcingJet.sub isOpen_univ (subset_univ Z)
          (ForcingJet.product isOpen_univ (subset_univ Z) a (paid false))
          (ForcingJet.product isOpen_univ (subset_univ Z) b (paid true)))
      apply ForcingJet.congr isOpen_univ (subset_univ Z) (left.increase («D»:=(δ:ℝ)*C) (by
        rw [abs_of_pos δ.property]
        unfold C
        exact le_of_eq (by ring)))
      intro x _
      simp only [registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false,if_true,
        Pi.smul_apply,Pi.sub_apply,Function.comp_apply,registeredGaugeSignal,GaussianPrimary.phase,
        Real.cos_add,smul_eq_mul,δ,y]
      ring
    have right := ForcingJet.scale isOpen_univ (subset_univ Z) (δ:ℝ)
      (ForcingJet.add isOpen_univ (subset_univ Z)
        (ForcingJet.product isOpen_univ (subset_univ Z) b (paid false))
        (ForcingJet.product isOpen_univ (subset_univ Z) a (paid true)))
    apply ForcingJet.congr isOpen_univ (subset_univ Z) (right.increase («D»:=(δ:ℝ)*C) (by
      rw [abs_of_pos δ.property]
      unfold C
      exact le_of_eq (by ring)))
    intro x _
    simp only [registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false,if_true,
      Pi.smul_apply,Pi.add_apply,Function.comp_apply,registeredGaugeSignal,GaussianPrimary.phase,
      Real.sin_add,smul_eq_mul,δ,y]
    ring
  exact (registered_window_jet N δ Z univ _ compact isOpen_univ (subset_univ _) price.smooth).2 _ price

#print axioms registered_gauge_carrier_cost

private theorem registered_gauge_primitive {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (δ : Pos) (z : X) (r : ℝ) (wide : (δ:ℝ) ≤ r) (O : Set X)
    (op : IsOpen O) (inside : Metric.closedBall z r ⊆ O)
    (f : X → V) (sf : ContDiffOn ℝ ∞ f O) (zero : f z = 0) {K : ℝ}
    (paid : ForcingJet N δ O (Metric.closedBall z r) (fderiv ℝ f) K) :
    ForcingJet N δ O (Metric.closedBall z r) f (r*K) := by
  have rp := δ.property.le.trans wide
  have kp := paid.budget.2.1
  have top (x : X) (hx : x ∈ Metric.closedBall z r) : ‖fderiv ℝ f x‖ ≤ K := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using paid.budget.2.2 0 (by omega) x hx
  refine ⟨sf,sf.of_le (by simp),mul_nonneg rp kp,?_⟩
  intro k hk x hx
  cases k with
  | zero =>
    have h := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (sf.contDiffAt (op.mem_nhds (inside hy))).differentiableAt (by simp))
      top (Metric.mem_closedBall_self rp) hx
    rw [zero,sub_zero,← dist_eq_norm] at h
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul,mul_comm r]
    exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) kp)
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv,pow_succ,mul_comm ((δ:ℝ)^k),mul_assoc]
    exact mul_le_mul wide (paid.budget.2.2 k (by omega) x hx)
      (mul_nonneg (pow_nonneg δ.property.le _) (norm_nonneg _)) rp

set_option maxHeartbeats 3400000 in
/-- Quantitative reference costs on a chart ball. Only the unmodified
reference derivatives on the ball enter their prices. -/
theorem registered_gauge_reference_cost {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (δ : Pos) (z : X) (r : ℝ) (wide : (δ:ℝ) ≤ r)
    (O Z : Set X) (op : IsOpen O) (compact : IsCompact Z)
    (cover : Z ⊆ Metric.closedBall z r) (inside : Metric.closedBall z r ⊆ O)
    (F : X → V) (sf : ContDiffOn ℝ ∞ F O) :
    let B := Metric.closedBall z r
    let K₁ := registeredWindowCost N δ B (fderiv ℝ F)
    let K₂ := registeredWindowCost N δ B (fderiv ℝ (fderiv ℝ F))
    registeredWindowCost N δ Z (fun x => F x-F z) ≤ r*K₁ ∧
    registeredWindowCost N δ Z (fun x => F x-F z-fderiv ℝ F z (x-z)) ≤ r^2*K₂ := by
  intro B K₁ K₂
  have cb : IsCompact B := isCompact_closedBall _ _
  have sub := cover.trans inside
  have one {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (g : X → W) (sg : ContDiffOn ℝ ∞ g O) :
      ForcingJet N δ O B (fun x => g x-g z)
        (r*registeredWindowCost N δ B (fderiv ℝ g)) := by
    have smooth := sg.fderiv_of_isOpen op (m:=∞) (by simp)
    have raw := (registered_window_jet N δ B O _ cb op inside smooth).1
    apply registered_gauge_primitive N δ z r wide O op inside _ (sg.sub contDiffOn_const) (sub_self _)
    apply ForcingJet.congr op inside raw
    intro x hx
    exact (((sg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.sub_const (g z)).fderiv
  have a := one F sf
  have b := one (fderiv ℝ F) (sf.fderiv_of_isOpen op (m:=∞) (by simp))
  constructor
  · exact (registered_window_jet N δ Z O _ compact op sub a.smooth).2 _
      (registered_trim_jet a (Subset.refl O) cover)
  let L := fderiv ℝ F z
  let f := fun x => F x-F z-L (x-z)
  have sm : ContDiffOn ℝ ∞ f O :=
    (sf.sub contDiffOn_const).sub (L.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have zero : f z = 0 := by simp [f]
  have paid : ForcingJet N δ O B f (r*(r*K₂)) := by
    apply registered_gauge_primitive N δ z r wide O op inside f sm zero
    apply ForcingJet.congr op inside b
    intro x hx
    have df := ((sf.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have dl : HasFDerivAt (fun y => L (y-z)) L x := by
      simpa only [ContinuousLinearMap.comp_id] using
        (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z))
    exact ((df.sub_const (F z)).sub dl).fderiv
  rw [pow_two,mul_assoc]
  exact (registered_window_jet N δ Z O f compact op sub sm).2 _
    (registered_trim_jet paid (Subset.refl O) cover)

#print axioms registered_gauge_reference_cost

/-- The floor is for the normalized derivative.  The right inverse here
belongs to the original derivative in the chart. -/
theorem registered_rotation_inverse (J : X →L[ℝ] Y) (s : Pos) {weight α : ℝ}
    (ha : 0 < α)
    (floor : (s:ℝ)⁻¹ • J ∈ Installation.FirstJetClass.firstJets weight α) :
    ‖freeGramRightInverse J‖ ≤ 1 / ((s:ℝ)*α) := by
  have pos := mul_pos s.property ha
  have lower (u : X) : (s:ℝ)*α*‖u‖ ≤ ‖J u‖ := by
    have h : α*‖u‖ ≤ ‖((s:ℝ)⁻¹ • J) u‖ := floor.2 u
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr s.property),← div_eq_inv_mul,le_div_iff₀ s.property] at h
    rw [mul_assoc,mul_comm (s:ℝ)]
    exact h
  have inj : Function.Injective J := by
    intro u w eq
    have bound := lower (u-w)
    rw [map_sub,eq,sub_self,norm_zero] at bound
    by_contra ne
    exact (mul_pos pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge bound
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg zero_le_one pos.le)
  intro x
  let e := InnerProductSpace.toDual ℝ X
  obtain ⟨u,hu⟩ := Installation.dualTangentLift_mem_range J (e x)
  change J u = freeGramRightInverse J (e.symm (e x)) at hu
  rw [e.symm_apply_apply] at hu
  have hit : J.adjoint (J u) = x := by
    rw [hu]
    exact DFunLike.congr_fun (freeGramRightInverse_spec J inj) x
  rw [← hu,one_div,← div_eq_inv_mul,le_div_iff₀ pos]
  by_cases zero : u = 0
  · simp [zero]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
  calc
    ‖J u‖ * ((s:ℝ)*α) * ‖u‖ = ‖J u‖ * ((s:ℝ)*α*‖u‖) := mul_assoc _ _ _
    _ ≤ ‖J u‖ * ‖J u‖ := mul_le_mul_of_nonneg_left (lower u) (norm_nonneg _)
    _ = inner ℝ (J u) (J u) := by rw [real_inner_self_eq_norm_sq,pow_two]
    _ = inner ℝ x u := by rw [← J.adjoint_inner_left,hit]
    _ ≤ ‖x‖ * ‖u‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)

#print axioms registered_rotation_inverse

/-- The reference is sampled on the chart ball. Only the derivative
support of the chosen cutoff is used in its own price. -/
def registeredTransitionBallPrice (F : X → Y) (v : Y) («D» : X →L[ℝ] Y)
    (z : X) (χ : X → ℝ) (σ L : ℝ) (m : ℕ) (δ b : Pos) (Z : Set X) : ℝ :=
  let B := Metric.closedBall z (b:ℝ)
  let K₁ := registeredWindowCost m δ B (fderiv ℝ F)
  let K₂ := registeredWindowCost m δ B (fderiv ℝ (fderiv ℝ F))
  let c := registeredWindowCost (m+1) b Z χ
  2*((2:ℝ)^m*c*|σ⁻¹|*((2:ℝ)^m*K₂*(‖v‖ + 2*‖«D»‖*L*((b:ℝ)*K₁)) + ‖«D»‖*((b:ℝ)*K₂)))

set_option maxHeartbeats 5000000 in
/-- Pay one cutoff derivative by the radius gained from a normal central
value. The remaining terms use the original velocity and inverse floor. -/
theorem registered_transition_ball_price (F : X → Y) (v : Y) («D» : X →L[ℝ] Y)
    (z : X) (χ : X → ℝ) (σ L : ℝ) (m : ℕ) (δ b : Pos) {Z O : Set X}
    (compact : IsCompact Z) (op : IsOpen O) (cover : Z ⊆ Metric.closedBall z (b:ℝ))
    (inside : Metric.closedBall z (b:ℝ) ⊆ O) (wide : (δ:ℝ) ≤ (b:ℝ))
    (sf : ContDiffOn ℝ ∞ F O) (sc : ContDiff ℝ ∞ χ) (K : Y →L[ℝ] Y)
    (low cost : ℝ) :
    let J := fderiv ℝ F z
    let osc := registeredWindowCost m δ Z (fun y => fderiv ℝ F y - J)
    let travel := registeredWindowCost m δ Z (fun x => F x - F z)
    let rem := registeredWindowCost m δ Z (fun y => F y - F z - J (y-z))
    J.adjoint v = 0 → ‖freeGramRightInverse J‖ ≤ L →
    ‖K‖ ≤ 2*‖«D»‖*‖freeGramRightInverse J‖ → ‖J.adjoint.comp K‖ = ‖«D»‖ →
    low ≤ |σ⁻¹|*(‖J.adjoint v‖ + (2:ℝ)^m*osc*(‖v‖ + ‖K‖*travel) + ‖J.adjoint.comp K‖*rem) →
    cost ≤ 2*((2:ℝ)^m*(registeredWindowCost (m+1) b Z χ/(b:ℝ))*low) →
    cost ≤ registeredTransitionBallPrice F v «D» z χ σ L m δ b Z := by
  intro J osc travel rem zero inv cap bill paid outer
  let B := Metric.closedBall z (b:ℝ)
  let K₁ := registeredWindowCost m δ B (fderiv ℝ F)
  let K₂ := registeredWindowCost m δ B (fderiv ℝ (fderiv ℝ F))
  let c := registeredWindowCost (m+1) b Z χ
  have sub := cover.trans inside
  have tc := registered_gauge_reference_cost m δ z (b:ℝ) wide O Z op compact cover inside F sf
  have slope : osc ≤ (b:ℝ)*K₂ := (registered_gauge_reference_cost m δ z (b:ℝ) wide O Z
    op compact cover inside (fderiv ℝ F) (sf.fderiv_of_isOpen op (m:=∞) (by simp))).1
  have cn : 0 ≤ c := (registered_window_jet (m+1) b Z O χ compact op sub sc.contDiffOn).1.budget.2.1
  have tn : 0 ≤ travel := (registered_window_jet m δ Z O (fun x => F x-F z) compact op sub
    (sf.sub contDiffOn_const)).1.budget.2.1
  have kn : 0 ≤ K₂ := (registered_window_jet m δ B O _ (isCompact_closedBall _ _) op inside
    ((sf.fderiv_of_isOpen op (m:=∞) (by simp)).fderiv_of_isOpen op (m:=∞) (by simp))).1.budget.2.1
  have kp := cap.trans (mul_le_mul_of_nonneg_left inv (show 0 ≤ 2*‖«D»‖ by positivity))
  have move : ‖v‖ + ‖K‖*travel ≤ ‖v‖ + 2*‖«D»‖*L*((b:ℝ)*K₁) :=
    add_le_add le_rfl (mul_le_mul kp tc.1 tn ((norm_nonneg K).trans kp))
  have bp := b.property
  rw [zero,norm_zero,zero_add,bill] at paid
  have innerBound := paid.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left slope (show 0 ≤ (2:ℝ)^m by positivity))
      move (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left tc.2 (norm_nonneg «D»)))
    (abs_nonneg _))
  refine (outer.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left innerBound (show 0 ≤ (2:ℝ)^m*(c/(b:ℝ)) by positivity))
    (by norm_num))).trans_eq ?_
  simp only [registeredTransitionBallPrice,c,K₁,K₂,B]
  field_simp [bp.ne'] <;> ring

#print axioms registered_transition_ball_price

set_option maxHeartbeats 12000000 in
/-- Every original masked angle has zero central tangential displacement and velocity. -/
theorem ReachedGaussianPartition.registered_transition_ground
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (θ : (R i.val).packet.commonBody) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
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
    let r₀ := (d:ℝ)/(h₀^par.β) * materialCutoffBound G a
    T.cutoff 0 = mask z ∧ J.adjoint (T.nativeReal z) = 0 ∧
    (∀ l k : X, inner ℝ (J l) («D» k) = 0) ∧
    (mask z ≠ 0 → T.body ⊆ Metric.closedBall z r₀ ∧ Metric.closedBall z r₀ ⊆ T.chart.target) := by
  intro G d Q plan good active B mask sm T F J «D» r₀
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
  have sv : ContDiff ℝ ∞ T.nativeReal := T.spatialSite.local_smooth.1
  have off (l : X) : (fun y => inner ℝ (J l) (T.nativeReal y)) = (fun _ => (0:ℝ)) := by
    have orth (m : Fin 2) : inner ℝ (J l) (N m) = 0 :=
      (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape m live).2 _ ⟨l,rfl⟩
    funext y
    change inner ℝ (J l) (T.spatialSite.localReal y) = 0
    rw [pos]
    simp [real_inner_smul_right,inner_add_right,orth]
  have central : J.adjoint (T.nativeReal z) = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    rw [J.adjoint_inner_left,real_inner_comm]
    exact congrFun (off (J.adjoint (T.nativeReal z))) z
  have orthogonal (l k y : X) : inner ℝ (J l) (fderiv ℝ T.nativeReal y k) = 0 := by
    have diff := sv.differentiable (by simp) y
    have null : fderiv ℝ (fun t => inner ℝ (J l) (T.nativeReal t)) y k = 0 := by
      rw [off l]; simp
    rw [fderiv_inner_apply ℝ (differentiableAt_const (J l)) diff] at null
    simpa using null
  refine ⟨atCenter,central,fun l k => orthogonal l k z,?_⟩
  intro nonzero
  let τ := h₀^par.β
  have tp : 0 < τ := Real.rpow_pos_of_pos hp _
  have rad : Q.radius a d = τ := ((physical_band_radius par band).2.2 h₀ hp).1
  have flight : r₀ ≤ E₀.width i.val/2 := by
    have native : (d:ℝ)/τ = h₀^(x/2-par.β) := par.growing_radius_identity hp
    change (d:ℝ)/τ * materialCutoffBound G a ≤ E₀.width i.val/2
    rw [native]
    exact admitted.2.2.2
  have centered : z ∈ Metric.ball (R i.val).center (E₀.width i.val/2) := by
    let e := site.chart (owner i.val)
    have same := ((E₀.amplitude_data R).1 i).2.2.1
    have src : tsupport (E₀.amplitude R i) ⊆ e.source := by
      rw [same]
      exact (E₀.subordinate i).trans inter_subset_left
    have live : z ∈ tsupport mask := subset_tsupport _ nonzero
    rw [show tsupport mask = e '' tsupport (E₀.amplitude R i) from
      materialChartPart_tsupport e _ src,same] at live
    obtain ⟨p,hp₀,eq⟩ := live
    rw [←eq]
    exact (E₀.subordinate i hp₀).2
  have inside : Metric.closedBall z r₀ ⊆ T.chart.target := by
    intro y hy
    apply (E₀.buffer i.val).2.trans inter_subset_right
    apply Metric.mem_closedBall.mpr
    exact (dist_triangle y z _).trans ((add_le_add
      ((Metric.mem_closedBall.mp hy).trans flight) (Metric.mem_ball.mp centered).le).trans
      (by rw [add_halves]))
  have cover : T.body ⊆ Metric.closedBall z r₀ := by
    intro y hy
    have base := (B.masked_body_subset mask sm hy).1
    change y ∈ primaryCutoffBody (fun v => (G.menu a).cutoff (Q.radius a d • v)) z d at base
    rw [rad] at base
    obtain ⟨w,hw,rfl⟩ := base
    have onCut : τ • w ∈ tsupport (G.menu a).cutoff :=
      (tsupport_comp_subset_preimage _ (continuous_const_smul τ)) hw
    have size : ‖τ • w‖ ≤ materialCutoffBound G a := materialCutoffBound_support G a _ onCut
    apply Metric.mem_closedBall.mpr
    change dist (z + (d:ℝ) • w) z ≤ r₀
    have move : dist (z + (d:ℝ) • w) z = (d:ℝ)/τ * ‖τ • w‖ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos d.property,abs_of_pos tp,←mul_assoc,div_mul_cancel₀ _ tp.ne']
    rw [move]
    exact mul_le_mul_of_nonneg_left size (div_pos d.property tp).le
  exact ⟨cover,inside⟩

#print axioms ReachedGaussianPartition.registered_transition_ground

set_option maxHeartbeats 18000000 in
/-- A single angular placement of the actual masked packet. Both original
widths fit the observation ball. Neither a cutoff price nor an error budget
is assumed, and both profile and projection are read on this placement. -/
theorem ReachedGaussianPartition.registered_transition_on_packet
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let B := fun θ => (plan.selected (d:ℝ) good z active θ).masked mask sm
    let r₀ := (d:ℝ)/(h₀^par.β) * materialCutoffBound G a
    mask z ≠ 0 →
    ∃ (b : Pos) (T : Fin atoms.count → FixedGaussianMaterial site) (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
      (rots : ↥(range atoms.point) → Y →L[ℝ] Y) (masks : ↥(range atoms.point) → X → ℝ)
      (radii : ↥(range atoms.point) → ℝ),
      (b:ℝ) = r₀ ∧ (d:ℝ) ≤ (b:ℝ) ∧ (d:ℝ)^2 ≤ (b:ℝ) ∧
      (∀ j k, atoms.point j = atoms.point k → T j = T k) ∧
      ∀ (m N : ℕ) (δ : Pos) (j : Fin atoms.count), (δ:ℝ) ≤ (b:ℝ) →
        let A := B (atoms.point j)
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        (atoms.positions P).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
        (atoms.positions P).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
        (∀ y ∈ (T j).chart.target, ∀ u v : X, (atoms.positions P).chartMean (T j).chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram (T j) (fun _ => 1)
            (primaryOffset (T j).center (T j).width y) u v) ∧
        (T j).source = A.source ∧ (T j).center = z ∧
        (T j).width = d ∧ (T j).frequency = A.frequency ∧ (T j).body = A.body ∧
        (T j).nativeReal z = A.nativeReal z ∧
        fderiv ℝ (T j).nativeReal z = fderiv ℝ A.nativeReal z ∧
        (T j).nativeImag =ᶠ[𝓝 z] A.nativeImag ∧
        let K := rots ⟨atoms.point j,mem_range_self j⟩
        let χ := masks ⟨atoms.point j,mem_range_self j⟩
        let r₁ := radii ⟨atoms.point j,mem_range_self j⟩
        let F := site.reference ∘ (A.chart.symm : X → M)
        let v := A.nativeReal z
        let «D» := fderiv ℝ A.nativeReal z
        let Z := A.body ∩ tsupport (fderiv ℝ χ)
        let price := registeredTransitionBallPrice F v «D» z χ site.σ
          (1/((site.scale:ℝ)*α)) m δ b Z
        (T j).nativeReal = (fun y => χ y • (v + K (F y - F z))) ∧
        (T j).nativeImag = (fun y => χ y • A.nativeImag y) ∧
        ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ A.body ∧
        0 < r₁ ∧ (∀ y ∈ Metric.closedBall z r₁, χ =ᶠ[𝓝 y] fun _ => 1) ∧
        (∃ data : SampledGaussianMaterial (T j).chart (T j).body
          ((T j).onManifold (T j).nativeReal) ((T j).onManifold (T j).nativeImag)
          ((T j).extension.phase ∘ ((T j).chart.symm : X → M)) (((T j).width:ℝ)^2) N,
          data.frequency = A.frequency ∧ (data.profile:ℝ) = registeredTransitionShape (T j) N) ∧
        ∀ y ∈ (T j).body, ∀ u w : X, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧
          ForcingJet m δ O {y} ((T j).spatialSite.sourceProjection site.reference site.σ u w)
            (price*(‖u‖*‖w‖)) := by
  classical
  intro G d Q plan good active mask sm B r₀ nonzero
  let τ := h₀^par.β
  have tp : 0 < τ := Real.rpow_pos_of_pos hp _
  have rad : Q.radius a d = τ := ((physical_band_radius par band).2.2 h₀ hp).1
  have tone : τ ≤ 1 := by
    have dx : 0 < x := by
      rcases band with h | h <;> rw [h] <;> linarith only [par.beta_pos,blockExponent_pos stage]
    rw [←rad]
    change (d:ℝ)^(2*par.β/x) ≤ 1
    exact Real.rpow_le_one d.property.le admitted.1
      (div_nonneg (mul_nonneg (by norm_num) par.beta_pos.le) dx.le)
  have widthFits : (d:ℝ) ≤ r₀ :=
    ((le_div_iff₀ tp).mpr (mul_le_of_le_one_right d.property.le tone)).trans
      (le_mul_of_one_le_right (div_pos d.property tp).le (materialCutoffBound_one G a))
  have squareFits : (d:ℝ)^2 ≤ r₀ := by
    rw [pow_two]
    exact (mul_le_of_le_one_right d.property.le admitted.1).trans widthFits
  let b : Pos := ⟨r₀,d.property.trans_le widthFits⟩
  have ready (θ : (R i.val).packet.commonBody) (_h : θ ∈ range atoms.point) :
      let A := B θ
      let J := fderiv ℝ (site.reference ∘ (A.chart.symm : X → M)) A.center
      A.cutoff 0 ≠ 0 ∧ Function.Injective J ∧
      ∀ u w, inner ℝ (J u) (fderiv ℝ A.nativeReal A.center w) = 0 := by
    intro A J
    have ground := E₀.registered_transition_ground R order i a par band hp admitted z hz θ
    refine ⟨(show A.cutoff 0 ≠ 0 from fun h => nonzero (ground.1.symm.trans h)),?_,ground.2.2.1⟩
    intro u w eq
    have bound : α * ‖u-w‖ ≤ ‖((site.scale:ℝ)⁻¹ • J) (u-w)‖ := floor.2 _
    rw [ContinuousLinearMap.smul_apply,map_sub,eq,sub_self,smul_zero,norm_zero] at bound
    by_contra ne
    exact (mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge bound
  obtain ⟨T,P,rots,masks,radii,same,read⟩ :=
    registered_transition_atoms_with_receipts atoms jac strength jp sp B ready
  refine ⟨b,T,P,rots,masks,radii,rfl,widthFits,squareFits,same,?_⟩
  intro m N δ j wide A amp
  obtain ⟨pr,pi₀,mean,home,center,width,freq,body,valR,velocity,germ,re,im,sc,supp,rp,flat,
    cap,bill,_,paid,outer,all,_⟩ := read m N δ j
  obtain ⟨data,label,profile⟩ := registered_transition_material (T j) N
  refine ⟨pr,pi₀,mean,home,center,width,freq,body,valR,velocity,germ,re,im,sc,supp,rp,flat,
    ⟨data,label.trans freq,profile⟩,?_⟩
  let K := rots ⟨atoms.point j,mem_range_self j⟩
  let χ := masks ⟨atoms.point j,mem_range_self j⟩
  let F := site.reference ∘ (A.chart.symm : X → M)
  let v := A.nativeReal z
  let «D» := fderiv ℝ A.nativeReal z
  let Z := A.body ∩ tsupport (fderiv ℝ χ)
  let U := fun y => v + K (F y - F z)
  let low := registeredWindowCost m δ Z (site.σ⁻¹ • primaryLowered F U)
  let cost := registeredWindowCost m δ Z (registeredTransitionForm F U χ site.σ)
  have sf : ContDiffOn ℝ ∞ F A.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas A.spatialSite.maximal)).contDiffOn
  have cp : IsCompact Z :=
    (primaryCutoffBody_compact A.cutoff A.compact A.center A.width).inter_right (isClosed_tsupport _)
  have ground := E₀.registered_transition_ground R order i a par band hp admitted z hz (atoms.point j)
  obtain ⟨cover,inside⟩ := ground.2.2.2 nonzero
  have held : Z ⊆ Metric.closedBall z (b:ℝ) := inter_subset_left.trans cover
  have inv := registered_rotation_inverse (fderiv ℝ F z) site.scale ha floor
  have fee := registered_transition_ball_price F v «D» z χ site.σ (1/((site.scale:ℝ)*α))
    m δ b cp A.chart.open_target held inside wide sf sc K low cost ground.2.1 inv cap bill
    paid (outer b wide)
  intro y hy u w
  obtain ⟨O,op,mem,jet⟩ := all y hy u w
  exact ⟨O,op,mem,jet.increase
    (mul_le_mul_of_nonneg_right fee (mul_nonneg (norm_nonneg u) (norm_nonneg w)))⟩

#print axioms ReachedGaussianPartition.registered_transition_on_packet

theorem registered_gauge_coordinate_cost (N : ℕ) (δ : Pos) (z : X) (r : ℝ)
    (wide : (δ:ℝ) ≤ r) (Z : Set X) (compact : IsCompact Z)
    (cover : Z ⊆ Metric.closedBall z r) :
    registeredWindowCost N δ Z (fun x => x-z) ≤ r := by
  let B := Metric.closedBall z r
  have h : ForcingJet N δ univ B (fun x => x-z) (r*1) := by
    apply registered_gauge_primitive N δ z r wide univ isOpen_univ (subset_univ B)
      _ (contDiff_id.sub contDiff_const).contDiffOn (sub_self _)
    apply ForcingJet.congr isOpen_univ (subset_univ B)
      ((ForcingJet.const (ContinuousLinearMap.id ℝ X)).increase ContinuousLinearMap.norm_id_le)
    exact fun x _ => ((hasFDerivAt_id x).sub_const z).fderiv
  rw [mul_one] at h
  exact (registered_window_jet N δ Z univ _ compact isOpen_univ (subset_univ _) h.smooth).2 _
    (registered_trim_jet h (Subset.refl univ) cover)

#print axioms registered_gauge_coordinate_cost

end SupportPrice

end QuarterGauge

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
