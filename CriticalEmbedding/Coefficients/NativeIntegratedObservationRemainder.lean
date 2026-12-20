import CriticalEmbedding.Coefficients.NativeSpatialJetReading

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section IntegratedObservationRemainder

open CriticalEmbedding.Convergence.Smoothing
open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

variable {Ω:Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

private theorem moving_joint_smooth (a:I) (E₁:G.Coefficients a t) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) :
    ContDiff ℝ ∞ (fun w:ℝ×(Model×Model)=>movingAngularSlot G a E₁ slot w.2.1 w.2.2 w.1) := by
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  have reg:ContDiff ℝ ∞ (translatedPacketSlot menu slot):=by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr v => exact (positionMassRead_price menu (G.menu a).plateau test v 0).1
  exact (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _ reg).comp
    (show ContDiff ℝ ∞ (fun w:ℝ×(Model×Model)=>((w.1,w.2.1-w.1•w.2.2),w.2.2)) by fun_prop)

private theorem moving_cut_joint_smooth (a:I) (E₁:G.Coefficients a t) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (d ρ:ℝ) :
    ContDiff ℝ ∞ (fun w:Model×Model=>movingCutAngularSlot G a E₁ slot d ρ w.1 w.2) := by
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  exact (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _
    (cutTranslatedPacketSlot_regular (originalPositionMenu G a E₁) test slot ρ)).comp
    (show ContDiff ℝ ∞ (fun w:Model×Model=>((d,w.1-d•w.2),w.2)) by fun_prop)

private theorem joint_width_polynomial_smooth {X B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f:ℝ×X→B) (hf:ContDiff ℝ ∞ f) (q:ℕ) (d:ℝ) :
    ContDiff ℝ ∞ (fun x:X=>materialTaylorPolynomial q (fun a:ℝ=>f (a,x)) d) :=
  ContDiff.sum (s:=Finset.range (q+1)) fun j _=>(zero_width_derivative_smooth f hf j).const_smul _

private theorem offset_partial_measurable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f:X×Model→ℝ) (sf:ContDiff ℝ ∞ f) (k:ℕ) (x:X) :
    AEStronglyMeasurable (fun y:Model=>iteratedFDeriv ℝ k (fun z:X=>f (z,y)) x) volume := by
  let L:=ContinuousLinearMap.inl ℝ X Model
  let pull : ((X×Model) [×k]→L[ℝ] ℝ)→L[ℝ](X [×k]→L[ℝ] ℝ):=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin k=>L)
  have eq (y:Model) : iteratedFDeriv ℝ k (fun z:X=>f (z,y)) x=pull (iteratedFDeriv ℝ k f (x,y)) := by
    have pair (z:X) : ((0:X),y)+L z=(z,y):=by simp [L]
    change iteratedFDeriv ℝ k (fun z:X=>f (z,y)) x = (iteratedFDeriv ℝ k f (x,y)).compContinuousLinearMap (fun _=>L)
    simpa only [pair] using material_affine_slice_jet f sf ((0:X),y) L x k
  simp_rw [eq]
  exact (pull.continuous.comp ((sf.iteratedFDeriv_right (m:=∞) (i:=k) (by simp)).continuous.comp
    (continuous_const.prodMk continuous_id))).aestronglyMeasurable

/-- All observed jets of the positive-width continuum Gaussian minus
its signed Taylor table. The finite sum contains the actual width
derivatives at zero of the original moving angle integral. The price
is bought before the width and applies to every point of the same
open half-ball. -/
private theorem offset_integral_finite_regular {O:Set Model} {f:Model→Model→ℝ} {l:ℕ}
    (R:MaterialIntegralRows l ⟨1,one_pos⟩ O volume f) :
    ContDiffOn ℝ l (fun x:Model=>∫y:Model,f y x) O := by
  let op:=R.openDomain
  let mean:=fun x:Model=>∫y:Model,f y x
  let g:=fun (j:ℕ) (x:Model)=>∫y:Model,iteratedFDeriv ℝ j (f y) x
  have germ (j : ℕ) (hj : j ≤ l) (x : Model) (hx : x ∈ O) :
      iteratedFDerivWithin ℝ j mean O =ᶠ[𝓝 x] g j :=
    Filter.eventually_of_mem (op.mem_nhds hx) fun w hw ↦ ((iteratedFDerivWithin_of_isOpen j op) hw).trans (R.integral_jet hj hw)
  have finiteReg : ContDiffOn ℝ l mean O := by
    apply (contDiffOn_nat_iff_continuousOn_differentiableOn op.uniqueDiffOn).2
    constructor
    · intro j hj x hx
      have cont : ContinuousAt (g j) x :=
        tendsto_integral_filter_of_dominated_convergence (R.envelope j)
          (Filter.eventually_of_mem (op.mem_nhds hx) fun w hw ↦ R.measurable j hj w hw)
          (Filter.eventually_of_mem (op.mem_nhds hx) fun w hw ↦ (R.bound j hj).mono fun y hy ↦ by
            simpa only [one_pow,one_mul] using hy w hw)
          (R.integrable j hj) (R.regular.mono fun y hy ↦
            ((hy.contDiffAt (op.mem_nhds hx)).continuousAt_iteratedFDeriv (k:=j) (by simp)))
      exact (cont.congr_of_eventuallyEq (germ j hj x hx)).continuousWithinAt
    · intro j hj x hx
      have next : j+1 ≤ l := hj
      let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ Model) ℝ
      have diff : HasFDerivAt (g j) (∫ y, fderiv ℝ (iteratedFDeriv ℝ j (f y)) x ∂volume) x := by
        apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=volume) (s:=O) (bound:=R.envelope (j+1)) (op.mem_nhds hx)
        · exact Filter.eventually_of_mem (op.mem_nhds hx) fun w hw ↦ R.measurable j hj.le w hw
        · exact R.jet_integrable hj.le hx
        · exact c.continuous.comp_aestronglyMeasurable (R.measurable (j+1) next x hx)
        · filter_upwards [R.bound (j+1) next] with y hy
          intro w hw
          simpa only [norm_fderiv_iteratedFDeriv,one_pow,one_mul] using hy w hw
        · exact R.integrable _ next
        · filter_upwards [R.regular] with y hy
          intro w hw
          exact (((hy.contDiffAt (op.mem_nhds hw)).of_le
            (by simp : ((j + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiableAt_iteratedFDeriv
            (Nat.cast_lt.mpr (Nat.lt_succ_self j))).hasFDerivAt
      exact (diff.congr_of_eventuallyEq (germ j hj.le x hx)).differentiableAt.differentiableWithinAt

  exact finiteReg

/-- At a nonzero physical radius the outer integral has compact support.
The angular integration uses the same mark at every translated center. -/
theorem moving_cut_integrable_at_radius (a:I) (row:G.Coefficients a t) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (z:Model) (d ρ:ℝ) (positive:0<ρ) :
    Integrable (movingCutAngularSlot G a row slot d ρ z) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a row
  let read:=movingCutAngularSlot G a row slot d ρ z
  have smooth:=cutTranslatedPacketSlot_regular menu test slot ρ
  have continuousRead:Continuous read :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _ smooth).continuous.comp
      (show Continuous (fun y:Model=>((d,z-d•y),y)) by fun_prop)
  let K:=(fun y:Model=>ρ⁻¹•y) '' tsupport (G.menu a).cutoff
  have compactK:IsCompact K:=(G.menu a).compactCutoff.image (continuous_id.const_smul ρ⁻¹)
  have included:Function.support read⊆K:=by
    intro y hy
    have hit:ρ•y∈tsupport (G.menu a).cutoff:=by
      by_contra off
      apply hy
      change (∫θ:Kθ,cutTranslatedPacketSlot menu slot ρ ((θ.val,(d,z-d•y)),y) ∂G.law₀)=0
      have zero (θ:Kθ):cutTranslatedPacketSlot menu slot ρ ((θ.val,(d,z-d•y)),y)=0:=
        cutTranslatedPacketSlot_off menu test slot off
      simp only [zero,integral_zero]
    exact ⟨ρ•y,hit,by simp [smul_smul,positive.ne']⟩
  exact continuousRead.integrable_of_hasCompactSupport
    (compactK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal included compactK.isClosed))


/-- Positive Taylor coefficients require exactly their own number of
width derivatives, also after the outer spatial integral. Both
derivative directions retain the original observation length. -/
theorem integrated_width_coefficient_price (a:I) (E₁:G.Coefficients a t)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J l:ℕ) (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1)
    (O:Set Model) (openO:IsOpen O) (rate B:ℝ) (positive:0<rate) (posB:0<B)
    (paid:∀θ∈Kθ,∀z∈O,∀y:Model,∀k≤J+l,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (translatedPacketSlot (originalPositionMenu G a E₁) slot)
        ((θ,((0:ℝ),z)),y)‖≤B*Real.exp (-(rate/2)*‖y‖^2)) :
    let field:=fun z:Model=>((l.factorial:ℝ)⁻¹*(∫y:Model,iteratedDeriv l (movingAngularSlot G a E₁ slot z y) 0))
    let fee:=(1+G.law₀.real univ)*B*Real.exp (1+1/rate)*
      ∫y:Model,Real.exp (-(rate/4)*‖y‖^2)
    ContDiffOn ℝ J field O ∧ WeightedJetBound J v O field (fee/(v:ℝ)^l) := by
  classical
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  intro field fee
  let read:=translatedPacketSlot (originalPositionMenu G a E₁) slot
  have sr:ContDiff ℝ ∞ read:=by cases slot with
    | inl uv=>exact (originalPositionMenu G a E₁).fullSlot_smooth _ _
    | inr dir=>exact (positionMassRead_price _ (G.menu a).plateau test dir 0).1
  let moving:=fun p:ℝ×(Model×Model)=>movingAngularSlot G a E₁ slot p.2.1 p.2.2 p.1
  let coeff:=fun p:Model×Model=>iteratedDeriv l (fun s:ℝ=>moving (s,p)) 0
  have sm:ContDiff ℝ ∞ moving:=moving_joint_smooth G a E₁ test slot
  have reg:ContDiff ℝ ∞ coeff:=zero_width_derivative_smooth moving sm l
  let env:=fun y:Model=>(1+G.law₀.real univ)*B*((l.factorial:ℝ)*Real.exp (1+1/rate))*
    Real.exp (-(rate/4)*‖y‖^2)
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have envPos (y:Model):0≤env y:=by dsimp [env]; positivity
  have intEnv:Integrable env:=(integrable_floor_gaussian n (by linarith:0<rate/4)).const_mul _
  have point (k:ℕ) (hk:k≤J) (y z:Model) (hz:z∈O):
      ‖iteratedFDeriv ℝ k (fun x=>coeff (x,y)) z‖≤((v:ℝ)^(k+l))⁻¹*env y:=by
    let fy:=fun p:ℝ×Model=>moving (p.1,(p.2,y))
    have sf:ContDiff ℝ ∞ fy:=sm.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have exchange:=smooth_width_spatial_exchange fy sf l k z
    change iteratedDeriv l (movingSlotSpatialJet G a E₁ slot k z y) 0=
      iteratedFDeriv ℝ k (fun x=>coeff (x,y)) z at exchange
    rw [←exchange]
    let jet:=packetCenterJet k read
    have sj:ContDiff ℝ ∞ jet:=packetCenterJet_smooth k sr
    have equal:movingSlotSpatialJet G a E₁ slot k z y=
        (fun s:ℝ=>∫θ:Kθ,jet ((θ.val,(s,z-s•y)),y) ∂G.law₀):=
      funext fun s=>angular_packetCenterJet G.law₀ G.compactAngle k read sr s y z
    rw [equal]
    let amount:=B/(v:ℝ)^(k+l)
    have amountPos:0<amount:=div_pos posB (pow_pos v.property _)
    have input:∀θ∈Kθ,∀s:ℝ,|s|≤0→∀x∈O,∀y:Model,∀b≤l,
        ‖iteratedFDeriv ℝ b jet ((θ,(s,x)),y)‖≤amount*Real.exp (-(rate/2)*‖y‖^2):=by
      intro θ hθ s hs x hx y b hb
      have eqs:s=0:=abs_eq_zero.mp (le_antisymm hs (abs_nonneg _))
      subst s
      apply (packetCenterJet_mixed_bound k b read sr _).trans
      have down: (v:ℝ)^(k+l)≤(v:ℝ)^(k+b):=
        pow_le_pow_of_le_one v.property.le small (Nat.add_le_add_left hb k)
      have enough: k+b≤J+l:=Nat.add_le_add hk hb
      have bound:=(mul_le_mul_of_nonneg_right down (norm_nonneg
        (iteratedFDeriv ℝ (k+b) read ((θ,((0:ℝ),x)),y)))).trans (paid θ hθ x hx y _ enough)
      have div:‖iteratedFDeriv ℝ (k+b) read ((θ,((0:ℝ),x)),y)‖≤
          (B*Real.exp (-(rate/2)*‖y‖^2))/(v:ℝ)^(k+l):=
        (le_div_iff₀ (pow_pos v.property (k+l))).2 (by simpa only [mul_comm] using bound)
      exact div.trans_eq (by dsimp [amount]; ring)
    let hlam:0<rate/2:=half_pos positive
    have result:=(angular_translated_line_price_fixed G.law₀ G.compactAngle jet sj O hlam amountPos l input).2.2
      z y 0 (by simp) (by simpa using hz) l le_rfl
    calc
      _ ≤ _ :=result
      _ = _ :=by
        dsimp only [amount,env]
        rw [show 2*(rate/2)=rate by ring,show rate/2/2=rate/4 by ring]
        ring
  let rows:MaterialIntegralRows J ⟨1,one_pos⟩ O volume (fun y z:Model=>coeff (z,y)) :=
    { openDomain:=openO
      regular:=ae_of_all _ (fun y=>(reg.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
      measurable:=fun k _ z _=>offset_partial_measurable coeff reg k z
      envelope:=fun k y=>((v:ℝ)^(k+l))⁻¹*env y
      nonnegative:=fun _ _=>ae_of_all _ (fun y=>mul_nonneg (inv_nonneg.mpr (pow_nonneg v.property.le _)) (envPos y))
      integrable:=fun k _=>intEnv.const_mul _
      bound:=fun k hk=>ae_of_all _ (fun y z hz=>by simpa using point k hk y z hz) }
  let mean:=fun z:Model=>∫y:Model,coeff (z,y)
  have rm:ContDiffOn ℝ J mean O:=offset_integral_finite_regular rows
  have it:0≤∫y:Model,Real.exp (-(rate/4)*‖y‖^2):=integral_nonneg (fun y=>(Real.exp_pos _).le)
  have fn:0≤fee:=by dsimp [fee]; positivity
  refine ⟨contDiffOn_const.mul rm,div_nonneg fn (pow_nonneg v.property.le _),?_⟩
  intro k hk z hz
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z=>(l.factorial:ℝ)⁻¹ • mean z) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((rm.contDiffAt (openO.mem_nhds hz)).of_le (by exact_mod_cast hk)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),rows.integral_jet hk hz]
  have bound:=norm_integral_le_of_norm_le (intEnv.const_mul (((v:ℝ)^(k+l))⁻¹))
    (ae_of_all _ (fun y=>point k hk y z hz))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
    (inv_nonneg.mpr (Nat.cast_nonneg _))) (pow_nonneg v.property.le _)).trans_eq
  dsimp only [env,fee]
  simp only [integral_const_mul,pow_add]
  field_simp [v.property.ne',show (l.factorial:ℝ)≠0 by positivity] <;> ring

/-- Differentiation and integration at the prescribed width keep the same
weighted multilinear estimate and the full Gaussian mass on the offset space. -/
theorem material_integrated_error_from_envelope (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ)
    (v:{s:ℝ//0<s}) (d:ℝ) (positive:0<d) (env:Model→ℝ) (env_pos:∀y,0≤env y) (env_int:Integrable env)
    (bound:∀k≤J,∀z∈closedBall c (r/2),∀y:Model,
      (v:ℝ)^k*‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤env y) :
    let f:=fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
      ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)
    ContDiffOn ℝ J f (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,(v:ℝ)^k*‖iteratedFDeriv ℝ k f z‖≤∫y:Model,env y := by
  classical
  intro f
  obtain ⟨η₀,h₀,_,_,scalar⟩:=power_integrated_spatial_remainder G ν hν small a E₁ c hr inside
  let read:=movingAngularSlot G a E₁ slot
  let cut:=movingCutAngularSlot G a E₁ slot d (d^ν)
  let joint:=fun p:ℝ×(Model×Model)=>read p.2.1 p.2.2 p.1
  let poly:=fun x y:Model=>materialTaylorPolynomial q (read x y) d
  let err:=fun p:Model×Model=>cut p.1 p.2-poly p.1 p.2
  let O:=ball c (r/2)
  have hcut:=moving_cut_joint_smooth G a E₁ test slot d (d^ν)
  have hjoint : ContDiff ℝ ∞ joint:=moving_joint_smooth G a E₁ test slot
  have hpoly : ContDiff ℝ ∞ (fun p:Model×Model=>poly p.1 p.2):=joint_width_polynomial_smooth joint hjoint q d
  have herr : ContDiff ℝ ∞ err:=hcut.sub hpoly
  have point (i:ℕ) (hi:i≤J) (y x:Model) (hx:x∈O) :
      ‖iteratedFDeriv ℝ i (fun u:Model=>err (u,y)) x‖≤((v:ℝ)^i)⁻¹*env y := by
    let fy:=fun w:ℝ×Model=>joint (w.1,(w.2,y))
    have sf : ContDiff ℝ ∞ fy:=hjoint.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have regC : ContDiff ℝ ∞ (fun u:Model=>cut u y):=hcut.comp (contDiff_id.prodMk contDiff_const)
    have regP : ContDiff ℝ ∞ (fun u:Model=>poly u y):=hpoly.comp (contDiff_id.prodMk contDiff_const)
    change ‖iteratedFDeriv ℝ i ((fun u:Model=>cut u y)-(fun u:Model=>poly u y)) x‖≤_
    rw [iteratedFDeriv_sub_apply (regC.contDiffAt.of_le (by simp)) (regP.contDiffAt.of_le (by simp))]
    rw [show iteratedFDeriv ℝ i (fun u:Model=>poly u y) x =
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot i x y) d from
      spatial_jet_width_polynomial fy sf q i d x]
    rw [mul_comm (((v:ℝ)^i)⁻¹) (env y),←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos v.property i)).mpr
    rw [mul_comm]
    exact bound i hi x (ball_subset_closedBall hx) y
  let rows:MaterialIntegralRows J ⟨1,one_pos⟩ O volume (fun y x:Model=>err (x,y)) :=
    { openDomain:=isOpen_ball
      regular:=ae_of_all _ (fun y=>(herr.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
      measurable:=fun i _ x _=>offset_partial_measurable err herr i x
      envelope:=fun i y=>((v:ℝ)^i)⁻¹*env y
      nonnegative:=fun _ _=>ae_of_all _ (fun y=>mul_nonneg (inv_nonneg.mpr (pow_nonneg v.property.le _)) (env_pos y))
      integrable:=fun i _=>env_int.const_mul _
      bound:=fun i hi=>ae_of_all _ (fun y x hx=>by simpa using point i hi y x hx) }
  obtain ⟨_,_,realTable⟩:=scalar test slot q
  have onO (x:Model) (hx:x∈O) :
      (∫y:Model,cut x y)-∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)=
        ∫y:Model,err (x,y) := by
    obtain ⟨_,ij,_⟩:=realTable η₀ ⟨h₀,le_rfl⟩ x (ball_subset_closedBall hx)
    have ic:=moving_cut_integrable_at_radius G a E₁ test slot x d (d^ν) (Real.rpow_pos_of_pos positive _)
    have it (j:ℕ) (h:j∈Finset.range (q+1)) :
        Integrable (fun y:Model=>(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0) := by
      change Integrable ((d^j*(j.factorial:ℝ)⁻¹) • fun y:Model=>iteratedDeriv j (read x y) 0) volume
      exact (ij j (by have := Finset.mem_range.mp h; omega)).smul _
    change _=∫y:Model,cut x y-∑j∈Finset.range (q+1),(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0
    rw [integral_sub ic (integrable_finsetSum _ it),integral_finsetSum _ it]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [smul_eq_mul,integral_const_mul,mul_assoc]
  refine ⟨(offset_integral_finite_regular rows).congr (fun x hx=>onO x hx),?_⟩
  intro z hz k hk
  have «near» : (fun x:Model=>(∫y:Model,cut x y)-∑j∈Finset.range (q+1),
      d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0))=ᶠ[𝓝 z]
      (fun x:Model=>∫y:Model,err (x,y)) := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) onO
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,cut x y)-
    ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)) z‖≤_
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds,rows.integral_jet hk hz]
  calc
    _ ≤ (v:ℝ)^k * ∫y:Model,((v:ℝ)^k)⁻¹*env y :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (env_int.const_mul _)
        (ae_of_all _ fun y=>point k hk y z hz)) (pow_nonneg v.property.le _)
    _ = ∫y:Model,env y := by
      rw [integral_const_mul,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ v.property.ne'),one_mul]

theorem power_integrated_observation_on_slab_at_floor (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,
      ContDiffOn ℝ J (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) := by
  classical
  have program:=power_spatial_jet_on_slab_at_floor G ν hν small a E₁ c hr W rate ratePos damping
  obtain ⟨η₀,h₀,_,_,scalar⟩:=power_integrated_spatial_remainder G ν hν small a E₁ c hr inside
  intro test slot J q
  choose C posC intC bound using fun k:ℕ=>program test slot k q
  let big:=1+∑i∈Finset.range (J+1),C i
  have sum_nonneg : 0≤∑i∈Finset.range (J+1),C i:=Finset.sum_nonneg fun i _=>(posC i).le
  have positive : 0<big:=by dsimp [big]; linarith
  have paid (i:ℕ) (hi:i≤J) : C i≤big:=by
    have sub:=Finset.single_le_sum (f:=C) (fun j _=>(posC j).le)
      (Finset.mem_range.mpr (show i<J+1 by omega))
    dsimp [big]
    linarith
  let env:=fun y:Model=>big*Real.exp (-(rate/16)*‖y‖^2)
  have env_pos (y:Model) : 0≤env y:=mul_nonneg positive.le (Real.exp_pos _).le
  have env_int : Integrable env:=
    (integrable_floor_gaussian n (div_pos ratePos (by norm_num : 0<(16:ℝ)))).const_mul big
  let fee:=∫y,env y
  have fee_nn : 0≤fee:=integral_nonneg env_pos
  refine ⟨1+fee,by linarith,?_⟩
  intro d hd
  let read:=movingAngularSlot G a E₁ slot
  let cut:=movingCutAngularSlot G a E₁ slot d (d^ν)
  let joint:=fun p:ℝ×(Model×Model)=>read p.2.1 p.2.2 p.1
  let poly:=fun x y:Model=>materialTaylorPolynomial q (read x y) d
  let err:=fun p:Model×Model=>cut p.1 p.2-poly p.1 p.2
  let O:=ball c (r/2)
  have hcut:=moving_cut_joint_smooth G a E₁ test slot d (d^ν)
  have hjoint : ContDiff ℝ ∞ joint:=moving_joint_smooth G a E₁ test slot
  have hpoly : ContDiff ℝ ∞ (fun p:Model×Model=>poly p.1 p.2):=joint_width_polynomial_smooth joint hjoint q d
  have herr : ContDiff ℝ ∞ err:=hcut.sub hpoly
  have point (i:ℕ) (hi:i≤J) (y x:Model) (hx:x∈O) :
      ‖iteratedFDeriv ℝ i (fun u:Model=>err (u,y)) x‖≤d^(q+1)*env y := by
    let fy:=fun w:ℝ×Model=>joint (w.1,(w.2,y))
    have sf : ContDiff ℝ ∞ fy:=hjoint.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have regC : ContDiff ℝ ∞ (fun u:Model=>cut u y):=hcut.comp (contDiff_id.prodMk contDiff_const)
    have regP : ContDiff ℝ ∞ (fun u:Model=>poly u y):=hpoly.comp (contDiff_id.prodMk contDiff_const)
    change ‖iteratedFDeriv ℝ i ((fun u:Model=>cut u y)-(fun u:Model=>poly u y)) x‖≤_
    rw [iteratedFDeriv_sub_apply (regC.contDiffAt.of_le (by simp)) (regP.contDiffAt.of_le (by simp))]
    rw [show iteratedFDeriv ℝ i (fun u:Model=>poly u y) x =
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot i x y) d from
      spatial_jet_width_polynomial fy sf q i d x]
    apply (bound i d hd x (ball_subset_closedBall hx) y).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (paid i hi) (Real.exp_pos _).le)
      (pow_nonneg hd.1.le _)
  let rows:MaterialIntegralRows J ⟨1,one_pos⟩ O volume (fun y x:Model=>err (x,y)) :=
    { openDomain:=isOpen_ball
      regular:=ae_of_all _ (fun y=>(herr.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
      measurable:=fun i _ x _=>offset_partial_measurable err herr i x
      envelope:=fun _ y=>d^(q+1)*env y
      nonnegative:=fun _ _=>ae_of_all _ (fun y=>mul_nonneg (pow_nonneg hd.1.le _) (env_pos y))
      integrable:=fun _ _=>env_int.const_mul _
      bound:=fun i hi=>ae_of_all _ (fun y x hx=>by simpa using point i hi y x hx) }
  obtain ⟨_,_,realTable⟩:=scalar test slot q
  have onO (x:Model) (hx:x∈O) :
      (∫y:Model,cut x y)-∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)=
        ∫y:Model,err (x,y) := by
    obtain ⟨_,ij,_⟩:=realTable η₀ ⟨h₀,le_rfl⟩ x (ball_subset_closedBall hx)
    have ic:=moving_cut_integrable_at_radius G a E₁ test slot x d (d^ν) (Real.rpow_pos_of_pos hd.1 _)
    have it (j:ℕ) (h:j∈Finset.range (q+1)) :
        Integrable (fun y:Model=>(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0) := by
      change Integrable ((d^j*(j.factorial:ℝ)⁻¹) • fun y:Model=>iteratedDeriv j (read x y) 0) volume
      exact (ij j (by have := Finset.mem_range.mp h; omega)).smul _
    change _=∫y:Model,cut x y-∑j∈Finset.range (q+1),(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0
    rw [integral_sub ic (integrable_finsetSum _ it),integral_finsetSum _ it]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [smul_eq_mul,integral_const_mul,mul_assoc]
  refine ⟨(offset_integral_finite_regular rows).congr (fun x hx=>onO x hx),?_⟩
  intro z hz k hk
  have «near» : (fun x:Model=>(∫y:Model,cut x y)-∑j∈Finset.range (q+1),
      d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0))=ᶠ[𝓝 z]
      (fun x:Model=>∫y:Model,err (x,y)) := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) onO
  change ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,cut x y)-
    ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)) z‖≤(1+fee)*d^(q+1)
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds,rows.integral_jet hk hz]
  calc
    _ ≤ ∫y:Model,d^(q+1)*env y :=
      norm_integral_le_of_norm_le (env_int.const_mul _) (ae_of_all _ fun y=>point k hk y z hz)
    _ = d^(q+1)*fee := integral_const_mul _ _
    _ ≤ _ := by nlinarith only [pow_nonneg hd.1.le (q+1)]

theorem power_integrated_observation_on_slab (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,
      ContDiffOn ℝ J (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) :=
  power_integrated_observation_on_slab_at_floor G ν hν small a E₁ c hr inside W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem power_integrated_observation_regular (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,
      ContDiffOn ℝ J (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) := by
  obtain ⟨η,W⟩:=exists_material_width_slab G ν small a E₁ c hr inside
  exact ⟨η,W.positive,W.one,W.buffer,power_integrated_observation_on_slab G ν hν small a E₁ c hr inside W⟩

theorem power_integrated_observation_remainder (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) := by
  obtain ⟨η,hη,one,buffer,program⟩:=power_integrated_observation_regular G ν hν small a E₁ c hr inside
  refine ⟨η,hη,one,buffer,?_⟩
  intro test slot J q
  obtain ⟨B,hB,price⟩:=program test slot J q
  exact ⟨B,hB,fun d hd=>(price d hd).2⟩


/-- Prices for multiplying the actual observed slot error by a
spatially varying amplitude. All derivatives of the factor are read
on the same original ball. -/
private theorem ball_multiplier_price (A₀:Model→ℝ) (smooth:ContDiff ℝ ∞ A₀)
    (c:Model) (r:ℝ) (J:ℕ) :
    ∃W>0,∀f:Model→ℝ,ContDiffOn ℝ J f (ball c r)→∀H:ℝ,0≤H→
      (∀x∈ball c r,∀i≤J,‖iteratedFDeriv ℝ i f x‖≤H)→
      ∀x∈ball c r,∀i≤J,‖iteratedFDeriv ℝ i (fun w=>A₀ w*f w) x‖≤W*H := by
  classical
  choose C bound using fun i:ℕ=>(isCompact_closedBall c r).exists_bound_of_continuousOn
    (f:=iteratedFDeriv ℝ i A₀) (smooth.iteratedFDeriv_right (m:=∞) (i:=i) (by simp)).continuous.continuousOn
  let W:=1+∑i∈Finset.range (J+1),|C i|
  let coeff (k:ℕ):=∑i∈Finset.range (k+1),(k.choose i:ℝ)
  let total:=1+∑k∈Finset.range (J+1),coeff k
  have pW : 0<W:=by dsimp [W]; positivity
  have pc (k:ℕ) : 0≤coeff k:=by dsimp [coeff]; positivity
  have ptotal : 0<total:=by dsimp only [total]; linarith [Finset.sum_nonneg (s:=Finset.range (J+1)) (fun k _=>pc k)]
  refine ⟨total*W,mul_pos ptotal pW,?_⟩
  intro f reg H hn hp x hx k hk
  have ob (i:ℕ) (hi:i≤J) : ‖iteratedFDeriv ℝ i A₀ x‖≤W:=by
    have inc:=Finset.single_le_sum (f:=fun j=>|C j|) (fun j _=>abs_nonneg (C j))
      (Finset.mem_range.mpr (show i<J+1 by omega))
    have here:=bound i x (ball_subset_closedBall hx)
    dsimp [W]
    linarith [le_abs_self (C i)]
  have ble:=norm_iteratedFDerivWithin_mul_le (smooth.contDiffOn.of_le (by simp)) reg
      isOpen_ball.uniqueDiffOn hx (show (k:ℕ∞ω)≤J by exact_mod_cast hk)
  simp only [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx] at ble
  apply ble.trans
  calc
    _ ≤ ∑i∈Finset.range (k+1),(k.choose i:ℝ)*W*H := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ob i (by have := Finset.mem_range.mp hi; omega)) (by positivity))
        (hp x hx (k-i) (by omega)) (norm_nonneg _) (by positivity)
    _ = coeff k*W*H := by simp only [coeff,Finset.sum_mul]
    _ ≤ total*W*H := by
      have inc:=Finset.single_le_sum (f:=coeff) (fun i _=>pc i)
        (Finset.mem_range.mpr (show k<J+1 by omega))
      apply mul_le_mul_of_nonneg_right _ hn
      apply mul_le_mul_of_nonneg_right _ pW.le
      dsimp [total]
      linarith

/-- The four entries are the original Hermitian term, the two
cross terms, and the squared-position term of the product rule. -/
def maskedMomentDegree : Fin 4→ℕ:=![0,3,3,4]

def maskedMomentSlot (u v:Model) : Fin 4→((Model×Model)⊕Option Model):=
  ![Sum.inl (u,v),Sum.inr (some v),Sum.inr (some u),Sum.inr none]

def maskedMomentMultiplier (α:Model→ℝ) (u v:Model) (i:Fin 4) (w:Model) : ℝ:=
  ![(α w)^2, (1/2:ℝ)*α w*(fderiv ℝ α w u), (1/2:ℝ)*α w*(fderiv ℝ α w v),
    (fderiv ℝ α w u)*(fderiv ℝ α w v)] i

theorem maskedMultiplier_smooth (α:Model→ℝ) (reg:ContDiff ℝ ∞ α) (u v:Model) (i:Fin 4) :
    ContDiff ℝ ∞ (maskedMomentMultiplier α u v i) := by
  have df (w:Model):ContDiff ℝ ∞ (fun x=>fderiv ℝ α x w):=
    (reg.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  fin_cases i <;> dsimp [maskedMomentMultiplier]
  · exact reg.pow 2
  · exact (contDiff_const.mul reg).mul (df u)
  · exact (contDiff_const.mul reg).mul (df v)
  · exact (df u).mul (df v)

def finiteWidthMaskedSlot (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (d ρ:ℝ) (z:Model) : ℝ:=
  ∑i:Fin 4,d^(maskedMomentDegree i)*
    (maskedMomentMultiplier α u v i z*(∫y:Model,movingCutAngularSlot G a E₁ (maskedMomentSlot u v i) d ρ z y))

def truncatedMaskedSlot (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (order:ℕ) (d:ℝ) (z:Model) : ℝ:=
  ∑i:Fin 4,if maskedMomentDegree i≤order then
    d^(maskedMomentDegree i)*(maskedMomentMultiplier α u v i z*
      ∑j∈Finset.range (order-maskedMomentDegree i+1),d^j*((j.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ (maskedMomentSlot u v i) z y) 0)) else 0


/-- Number of spatial amplitude derivatives in each of the four
Hermitian terms. The corresponding full width degrees are 0,3,3,4. -/
def maskedCutDerivativeCount : Fin 4→ℕ:=![0,1,1,2]

def scaledMaskedMultiplier (α:Model→ℝ) (scale:ℝ) (u v:Model) (i:Fin 4) (z:Model) : ℝ :=
  scale^(maskedCutDerivativeCount i)*maskedMomentMultiplier α u v i z

def integratedSlotError (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (q:ℕ) (d radius:ℝ) (z:Model) : ℝ :=
  (∫y:Model,movingCutAngularSlot G a E₁ slot d radius z y)-
    ∑l∈Finset.range (q+1),d^l*((l.factorial:ℝ)⁻¹*
      ∫y:Model,iteratedDeriv l (movingAngularSlot G a E₁ slot z y) 0)

/-- Reassemble the actual four physical slots at a specified width.
A differentiated amplitude consumes exactly one factor of the inverse
source radius. The two cross terms keep one such factor and the last
term keeps two, including after all observer derivatives. -/
theorem fixed_width_masked_slot_price (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ)
    (smooth:ContDiff ℝ ∞ α) (u₀ u₁:Model) (d radius:ℝ) (dpos:0<d) (J q:ℕ)
    (scale v:{s:ℝ//0<s}) (O Z:Set Model) (openO:IsOpen O) (inside:Z⊆O)
    (maskFee:ℝ) (slotFee:Fin 4→ℝ)
    (weights:∀i:Fin 4,WeightedJetBound J v Z (scaledMaskedMultiplier α scale u₀ u₁ i) maskFee)
    (rows:∀i:Fin 4,let k:=q+4-maskedMomentDegree i
      let f:=integratedSlotError G a E₁ (maskedMomentSlot u₀ u₁ i) k d radius
      ContDiffOn ℝ J f O ∧ WeightedJetBound J v Z f ((d/(v:ℝ))^(k+1)*slotFee i)) :
    let f:=finiteWidthMaskedSlot G a E₁ α u₀ u₁ d radius-truncatedMaskedSlot G a E₁ α u₀ u₁ (q+4) d
    ContDiffOn ℝ J f O ∧ WeightedJetBound J v Z f
      (∑i:Fin 4,d^(maskedMomentDegree i-maskedCutDerivativeCount i)*
        (d/(scale:ℝ))^(maskedCutDerivativeCount i)*
          (2^J*maskFee*((d/(v:ℝ))^(q+4-maskedMomentDegree i+1)*slotFee i))) := by
  classical
  intro f
  let k:=fun i=>q+4-maskedMomentDegree i
  let μ:=scaledMaskedMultiplier α (scale:ℝ) u₀ u₁
  let err:=fun i=>integratedSlotError G a E₁ (maskedMomentSlot u₀ u₁ i) (k i) d radius
  let gain:=fun i=>d^(maskedMomentDegree i-maskedCutDerivativeCount i)*(d/(scale:ℝ))^(maskedCutDerivativeCount i)
  let g:=fun i:Fin 4=>fun z:Model=>gain i • (μ i z*err i z)
  have hg (i:Fin 4):0≤gain i:=mul_nonneg (pow_nonneg dpos.le _) (pow_nonneg (div_nonneg dpos.le scale.property.le) _)
  have degrees (i:Fin 4):maskedCutDerivativeCount i≤maskedMomentDegree i:=by
    fin_cases i <;> decide
  have full (i:Fin 4):maskedMomentDegree i≤q+4:=by
    fin_cases i <;> simp [maskedMomentDegree] <;> omega
  have cancel (i:Fin 4):gain i*(scale:ℝ)^(maskedCutDerivativeCount i)=d^(maskedMomentDegree i):=by
    dsimp only [gain]
    rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ scale.property.ne'),
      ←pow_add,Nat.sub_add_cancel (degrees i)]
  have same:f=∑i:Fin 4,g i:=by
    funext z
    simp only [f,Pi.sub_apply,finiteWidthMaskedSlot,truncatedMaskedSlot,Finset.sum_apply,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos (full i)]
    dsimp only [g,μ,err,k,scaledMaskedMultiplier,integratedSlotError,smul_eq_mul]
    rw [←cancel i]
    ring
  have product (i:Fin 4):JetBudget J v O Z (fun z=>μ i z*err i z)
      (2^J*maskFee*((d/(v:ℝ))^(k i+1)*slotFee i)):=by
    have mreg:ContDiff ℝ ∞ (μ i):=contDiff_const.mul (maskedMultiplier_smooth α smooth u₀ u₁ i)
    have paidM:JetBudget J v O Z (μ i) maskFee:=
      ⟨mreg.contDiffOn.of_le (by simp),(weights i).1,(weights i).2⟩
    have paidE:JetBudget J v O Z (err i) ((d/(v:ℝ))^(k i+1)*slotFee i):=
      ⟨(rows i).1,(rows i).2.1,(rows i).2.2⟩
    exact JetBudget.bilinear openO inside
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ→L[ℝ]ℝ→L[ℝ]ℝ)
      ContinuousLinearMap.opNorm_lsmul_le paidM paidE
  have regular (i:Fin 4):ContDiffOn ℝ J (g i) O:=(product i).1.const_smul (gain i)
  rw [same]
  refine ⟨?_,Finset.sum_nonneg (fun i _=>mul_nonneg (hg i) (product i).2.1),?_⟩
  · rw [show (∑ i, g i) = fun x => ∑ i, g i x from funext fun x => Finset.sum_apply x _ _]
    exact ContDiffOn.sum (s:=Finset.univ) (fun i _=>regular i)
  intro k₀ enough z hz
  have here:=openO.mem_nhds (inside hz)
  rw [iteratedFDeriv_sum_apply (fun i _=>((regular i).contDiffAt here).of_le (by exact_mod_cast enough))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (v:ℝ)^k₀*‖iteratedFDeriv ℝ k₀ (fun z=>gain i • (μ i z*err i z)) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' (((product i).1.contDiffAt here).of_le (by exact_mod_cast enough)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (hg i),mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((product i).2.2 k₀ enough z hz) (hg i)

/-- The expansion ends at total degree q+4. In particular the two
cross terms use only q+1 further coefficients of this order and the
squared-position term uses q. The cutoff is not differentiated as
a formal constant in the native coordinate. -/
theorem power_masked_hermitian_on_slab_at_floor (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,ContDiffOn ℝ J (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) := by
  classical
  have prices:=power_integrated_observation_on_slab_at_floor G ν hν small a E₁ c hr inside W rate ratePos damping
  intro α reg u v test J q
  let m:=maskedMomentDegree
  let μ:=maskedMomentMultiplier α u v
  let σ₀:=maskedMomentSlot u v
  let O:=ball c (r/2)
  have hm (i:Fin 4) : m i≤q+4:=by fin_cases i <;> simp [m,maskedMomentDegree] <;> omega
  choose C hC prog using fun i:Fin 4=>prices test (σ₀ i) J (q+4-m i)
  choose W hW mult using fun i:Fin 4=>
    ball_multiplier_price (μ i) (maskedMultiplier_smooth α reg u v i) c (r/2) J
  let B:=1+∑i:Fin 4,W i*C i
  have total : 0≤∑i:Fin 4,W i*C i:=Finset.sum_nonneg fun i _=>mul_nonneg (hW i).le (hC i).le
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro d hd
  let err (i:Fin 4) (w:Model):=(∫y:Model,movingCutAngularSlot G a E₁ (σ₀ i) d (d^ν) w y)-
    ∑j∈Finset.range (q+4-m i+1),d^j*((j.factorial:ℝ)⁻¹*
      ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ (σ₀ i) w y) 0)
  let term (i:Fin 4) (w:Model):=d^(m i)*(μ i w*err i w)
  have sm (i:Fin 4) : ContDiffOn ℝ J (term i) O :=
    contDiffOn_const.mul (((maskedMultiplier_smooth α reg u v i).contDiffOn.of_le (by simp)).mul (prog i d hd).1)
  have exactErr : finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-truncatedMaskedSlot G a E₁ α u v (q+4) d=
      ∑i:Fin 4,term i:=by
    funext w
    simp only [Pi.sub_apply,finiteWidthMaskedSlot,truncatedMaskedSlot,Finset.sum_apply,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos (hm i)]
    dsimp only [term,err,m,μ,σ₀]
    ring
  refine ⟨?_,?_⟩
  · rw [exactErr, show (∑ i, term i) = fun w => ∑ i, term i w from funext fun w => Finset.sum_apply w _ _]
    exact ContDiffOn.sum (fun i _=>sm i)
  intro z hz k hk
  have each (i:Fin 4) : ‖iteratedFDeriv ℝ k (term i) z‖≤W i*C i*d^(q+5):=by
    have regs : ContDiffAt ℝ k (fun w=>μ i w*err i w) z:=
      (((maskedMultiplier_smooth α reg u v i).contDiffOn.of_le (by simp)).mul (prog i d hd).1
        |>.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk)
    change ‖iteratedFDeriv ℝ k (fun w=>(d^(m i)) • (μ i w*err i w)) z‖≤_
    rw [iteratedFDeriv_const_smul_apply' regs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hd.1.le _)]
    have e:=mult i (err i) (prog i d hd).1 _ (mul_nonneg (hC i).le (pow_nonneg hd.1.le _)) (prog i d hd).2 z hz k hk
    apply (mul_le_mul_of_nonneg_left e (pow_nonneg hd.1.le _)).trans_eq
    have deg:m i+(q+4-m i+1)=q+5:=by have := hm i; omega
    calc
      _ = W i*C i*(d^(m i)*d^(q+4-m i+1)):=by ring
      _ = _:=by rw [←pow_add,deg]
  rw [exactErr,iteratedFDeriv_sum_apply (fun i _=>((sm i).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _=>each i)).trans
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hd.1.le _)
  dsimp [B]
  linarith

theorem power_masked_hermitian_on_slab (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η) :
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,ContDiffOn ℝ J (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) :=
  power_masked_hermitian_on_slab_at_floor G ν hν small a E₁ c hr inside W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem power_masked_hermitian_regular (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,ContDiffOn ℝ J (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) := by
  obtain ⟨η,W⟩:=exists_material_width_slab G ν small a E₁ c hr inside
  exact ⟨η,W.positive,W.one,W.buffer,power_masked_hermitian_on_slab G ν hν small a E₁ c hr inside W⟩

theorem power_masked_hermitian_remainder (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) := by
  obtain ⟨η,hη,one,buf,fee⟩:=power_masked_hermitian_regular G ν hν small a E₁ c hr inside
  refine ⟨η,hη,one,buf,?_⟩
  intro α reg u v test J q
  obtain ⟨B,hB,paid⟩:=fee α reg u v test J q
  exact ⟨B,hB,fun d hd=>(paid d hd).2⟩

/-- Specialization at both physical exponents. The cutoff in the
positive-width positions is exactly h^β on this purchase, and the
Taylor coefficients are the readings of the original material table. -/
theorem physical_band_observation_remainder {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
      ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀z∈ball c (r/2),∀k≤J,
        let d₀:=Real.sqrt (h₀^x)
        ‖iteratedFDeriv ℝ k (fun w:Model=>(∫y:Model,movingCutAngularSlot Q a E' slot d₀ (h₀^P.β) w y)-
          ∑j∈Finset.range (q+1),d₀^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot w y) 0)) z‖
            ≤ B*h₀^(x*(q+1:ℕ)/2) := by
  intro ν Q E'
  have posν:0<ν:=(physical_band_radius P band).1
  have hiν:ν<1:=(physical_band_radius P band).2.1
  obtain ⟨u,hu,_,buffer,priced⟩:=power_integrated_observation_remainder Q ν posν hiν a E' c hr inside
  let η:=min u (Q.plan a).cap
  refine ⟨η,lt_min hu (Q.plan a).positive,min_le_right _ _,
    fun d hd z hz=>buffer d (hd.trans (min_le_left _ _)) z hz,?_⟩
  intro test slot J q
  obtain ⟨B,hB,fee⟩:=priced test slot J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh below z hz k hk d₀
  have hd:d₀∈Ioc (0:ℝ) u:=⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),below.trans (min_le_left _ _)⟩
  have b:=fee d₀ hd z hz k hk
  have hmatches : d₀^ν=h₀^P.β:=((physical_band_radius P band).2.2 h₀ hh).1
  have same (w y:Model) : movingAngularSlot Q a E' slot w y=movingAngularSlot G a E₁ slot w y := by
    funext d
    apply integral_congr_ae
    exact .of_forall fun θ=>powerGaussian_position_row G ν posν hiν E₁ slot θ d (w-d•y) y
  have power : d₀^(q+1)=h₀^(x*(q+1:ℕ)/2) := by
    dsimp [d₀]
    rw [←Real.rpow_natCast _ (q+1),Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    ring
  simpa only [hmatches,same,power] using b


/-- The density and the physical mean both use the translated center.
The two positions belong to the source plan before multiplication by
the actual manifold amplitude. -/
def materialPlanHermitianRead (a:I) (E₁:G.Coefficients a t) (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z y:Model) (θ:Kθ) : ℝ :=
  let x:=z-d•y
  E₁.density (θ.val,(d,x))*((G.menu a).mark θ (d,x)).weight*
    (materialAmplitudePrimary ((G.plan a).family d x) α reg).chartMean (site.chart index) θ z u v

private theorem native_diagonal_off {J':Type*} [Fintype J'] (m:PolynomialMark J' n (criticalDim n))
    (χ:Model→ℝ) (ξ:Fin n→Model→L[ℝ]ℝ) (g:J'→ℕ) (p:J'→Fin n→ℕ)
    (ρ d:ℝ) (y:Model) (off:ρ•y∉tsupport χ) (A₀:ℝ) (dA:Model→L[ℝ]ℝ) (u v:Model) :
    let c:=m.chartAmplitude χ ξ g p true
    spatialAmplitudeKernel m.frequency (c false ρ) (c true ρ) d y A₀ dA u v=0 := by
  intro c
  have «near» : ∀ᶠ w:Model in 𝓝 y,ρ•w∉tsupport χ :=
    (continuous_id.const_smul ρ).continuousAt.preimage_mem_nhds ((isClosed_tsupport χ).isOpen_compl.mem_nhds off)
  have vanish (b:Bool) : c b ρ=ᶠ[𝓝 y] fun _=>0 := by
    filter_upwards [«near»] with w hw
    simp [c,PolynomialMark.chartAmplitude,image_eq_zero_of_notMem_tsupport hw]
  simp [spatialAmplitudeKernel,kernel,realRow,imagRow,envelopeRow,(vanish false).fderiv_eq (𝕜:=ℝ),
    (vanish true).fderiv_eq (𝕜:=ℝ),(vanish false).eq_of_nhds,(vanish true).eq_of_nhds]

/-- Pointwise finite-radius identity for the actual pair of global
positions. Unoccupied centers and the open complement of the angular
cutoff separately give the zero physical row. -/
theorem materialPlanHermitianRead_slots (a:I) (E₁:G.Coefficients a t)
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z y:Model) (hz:z∈(site.chart index).target)
    (window:(G.radius a d)•y∈tsupport (G.menu a).cutoff→(d,z-d•y)∈E₁.buffer) (θ:Kθ) :
    let α₀:=materialChartPart (site.chart index) α
    let menu:=originalPositionMenu G a E₁
    materialPlanHermitianRead G a E₁ α reg u v d z y θ =
      ∑i:Fin 4,d^(maskedMomentDegree i)*(maskedMomentMultiplier α₀ u v i z*
        cutTranslatedPacketSlot menu (maskedMomentSlot u v i) (G.radius a d) ((θ.val,(d,z-d•y)),y)) := by
  intro α₀ menu
  let e:=site.chart index
  let x:=z-d•y
  let ρ:=G.radius a d
  let m:=(G.menu a).mark θ (d,x)
  let b:=m.chartAmplitude (G.menu a).cutoff (G.menu a).coordinate (G.menu a).grade (G.menu a).multi true
  have loc : α₀=ᶠ[𝓝 z] (α ∘ (e.symm:Model→M)) :=
    Filter.eventually_of_mem (e.open_target.mem_nhds hz) fun w hw=>materialChartPart_on_target e α hw
  have shift:x+d•y=z:=sub_add_cancel _ _
  have chart (hx:x∈(G.plan a).tube.centerWindow) :
      (materialAmplitudePrimary ((G.plan a).family d x) α reg).chartMean e θ z u v=
        spatialAmplitudeKernel m.frequency (b false ρ) (b true ρ) d y (α₀ z) (fderiv ℝ α₀ z) u v := by
    have h:=materialAmplitudePrimary_gaussian (G.plan a) α reg hd hx θ y u v (shift.symm ▸ hz)
    simpa only [shift,loc.eq_of_nhds,loc.fderiv_eq (𝕜:=ℝ),Function.comp_apply,e,m,b,ρ] using h
  by_cases hit : ρ•y∈tsupport (G.menu a).cutoff
  · have buf:=window hit
    have inside:=E₁.placed (d,x) buf
    let den:=E₁.density (θ.val,(d,x))
    have eq : menu.mark (θ.val,(d,x))=weightedGaussianMark den m :=
      congrArg (weightedGaussianMark den) (E₁.marks (d,x) buf θ)
    have identity:=cutTranslatedPacketSlot_masked menu test ρ (θ.val,(d,x)) y (α₀ z) (fderiv ℝ α₀ z) u v
    dsimp only at identity
    rw [eq] at identity
    change (den*m.weight)*_=_
    rw [chart inside]
    change den*m.weight*spatialAmplitudeKernel m.frequency (b false ρ) (b true ρ) d y
      (α₀ z) (fderiv ℝ α₀ z) u v=_
    apply identity.trans
    have hmw : (weightedGaussianMark den m).width = d := rfl
    simp [Fin.sum_univ_succ,maskedMomentDegree,maskedMomentSlot,maskedMomentMultiplier,hmw,ρ,x]
    ring
  · have zero (i:Fin 4) : cutTranslatedPacketSlot menu (maskedMomentSlot u v i) ρ ((θ.val,(d,x)),y)=0 :=
      cutTranslatedPacketSlot_off menu test _ hit
    change _=∑i:Fin 4,d^(maskedMomentDegree i)*(maskedMomentMultiplier α₀ u v i z*
      cutTranslatedPacketSlot menu (maskedMomentSlot u v i) ρ ((θ.val,(d,x)),y))
    simp only [zero,mul_zero,Finset.sum_const_zero]
    unfold materialPlanHermitianRead
    by_cases hx:x∈(G.plan a).tube.centerWindow
    · change _* (materialAmplitudePrimary ((G.plan a).family d x) α reg).chartMean e θ z u v=0
      rw [chart hx,native_diagonal_off m (G.menu a).cutoff (G.menu a).coordinate (G.menu a).grade
        (G.menu a).multi ρ d y hit]
      exact mul_zero _
    · let V:=(G.plan a).family d x
      let pair:=materialAmplitudePrimary V α reg
      have re : pair.realPosition θ = fun _ => 0 := by
        funext w
        simp [pair,V,materialAmplitudePrimary,GaussianSourcePlan.family,hx]
      have im : pair.imagPosition θ = fun _ => 0 := by
        funext w
        simp [pair,V,materialAmplitudePrimary,GaussianSourcePlan.family,hx]
      change _*((1/2:ℝ)*(inner ℝ (weightChartVelocity e (pair.realPosition θ) z u)
        (weightChartVelocity e (pair.realPosition θ) z v)+inner ℝ (weightChartVelocity e (pair.imagPosition θ) z u)
        (weightChartVelocity e (pair.imagPosition θ) z v)))=0
      rw [re,im]
      simp [weightChartVelocity,actualVelocity,mfderiv_const]


/-- Compare the full density of the continuum's actual global
positions, including the zero branch of their center indicator, to
the four native integrals at one and the same width. -/
theorem materialPlanHermitian_integral_regular (a:I) (E₁:G.Coefficients a t)
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z:Model) (hz:z∈(site.chart index).target)
    (window:∀y:Model,(G.radius a d)•y∈tsupport (G.menu a).cutoff→(d,z-d•y)∈E₁.buffer)
    (int:∀i:Fin 4,Integrable (movingCutAngularSlot G a E₁ (maskedMomentSlot u v i) d (G.radius a d) z)) :
    Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀) ∧
    (∫y:Model,∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀)=
    finiteWidthMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v d (G.radius a d) z := by
  classical
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  let slot:=maskedMomentSlot u v
  let gain (i:Fin 4):=d^(maskedMomentDegree i)*maskedMomentMultiplier (materialChartPart (site.chart index) α) u v i z
  let f (i:Fin 4) (y:Model) (θ:Kθ):=cutTranslatedPacketSlot menu (slot i) (G.radius a d) ((θ.val,(d,z-d•y)),y)
  have angular (y:Model) :
      (∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀)=
      ∑i:Fin 4,gain i*movingCutAngularSlot G a E₁ (slot i) d (G.radius a d) z y := by
    have continuousSample (i:Fin 4) : Continuous (f i y):=
      (cutTranslatedPacketSlot_regular menu test (slot i) (G.radius a d)).continuous.comp
        ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
    have integrableSample (i:Fin 4) : Integrable (f i y) G.law₀:=
      (continuousSample i).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    have same (θ:Kθ) : materialPlanHermitianRead G a E₁ α reg u v d z y θ=∑i:Fin 4,gain i*f i y θ := by
      rw [materialPlanHermitianRead_slots G a E₁ α reg test u v hd z y hz (window y) θ]
      simp only [gain,f,slot,menu,mul_assoc]
    simp_rw [same]
    rw [integral_finsetSum _ (fun i _=>(integrableSample i).const_mul _)]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_const_mul _ _
  have sm : Integrable (fun y=>∑i:Fin 4,gain i*movingCutAngularSlot G a E₁ (slot i) d (G.radius a d) z y) :=
    integrable_finsetSum _ (fun i _=>(int i).const_mul _)
  refine ⟨sm.congr (.of_forall fun y=>(angular y).symm),?_⟩
  simp_rw [angular]
  rw [integral_finsetSum _ (fun i _=>(int i).const_mul _)]
  unfold finiteWidthMaskedSlot
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact mul_assoc _ _ _

private theorem materialPlanHermitian_integral (a:I) (E₁:G.Coefficients a t)
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z:Model) (hz:z∈(site.chart index).target)
    (window:∀y:Model,(G.radius a d)•y∈tsupport (G.menu a).cutoff→(d,z-d•y)∈E₁.buffer)
    (int:∀i:Fin 4,Integrable (movingCutAngularSlot G a E₁ (maskedMomentSlot u v i) d (G.radius a d) z)) :
    (∫y:Model,∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀)=
    finiteWidthMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v d (G.radius a d) z := by
  exact (materialPlanHermitian_integral_regular G a E₁ α reg test u v hd z hz window int).2

/-- In each of the two installation bands the original Hermitian mean
of the manifold-valued positions is approximated by the Taylor rows
with their true total degrees. Every derivative is taken after the
two original integrations and the amplitude multiplication. -/
theorem physical_band_plan_rows_on_slab_at_floor {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r (2*P.β/x) η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→Real.sqrt (h₀^x)≤(Q.plan a).cap→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    (∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d z y θ ∂Q.law₀)) ∧
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  have posν:= (physical_band_radius P band).1
  have smallν:= (physical_band_radius P band).2.1
  have moved:MaterialWidthSlab Q a E' c r ν η:=
    ⟨W.positive,W.one,W.buffer,W.damping,W.track⟩
  have prices:=power_masked_hermitian_on_slab_at_floor Q ν posν smallν a E' c hr inside moved rate ratePos damping
  intro α reg smooth u v₁ test J q
  let α₀:=materialChartPart (site.chart index) α
  obtain ⟨B,hB,ready⟩:=prices α₀ smooth u v₁ test J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh below legal d err
  have dd : 0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have planWidth : d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨dd,legal⟩
  have radius : Q.radius a d=d^ν:=rfl
  have existing (w':Model) (hw':w'∈ball c (r/2)) :
      Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v₁ d w' y θ ∂Q.law₀) ∧
      (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v₁ d w' y θ ∂Q.law₀)=
        finiteWidthMaskedSlot Q a E' α₀ u v₁ d (d^ν) w' := by
    have full : w'∈closedBall c r:=
      closedBall_subset_closedBall (by linarith : r/2≤r) (ball_subset_closedBall hw')
    apply materialPlanHermitian_integral_regular Q a E' α reg test u v₁ planWidth w' (N.inside (inside full))
    · intro y hcut
      have offset:‖d^ν • y‖≤materialCutoffBound Q a:=materialCutoffBound_support Q a _ hcut
      have center:=moved.track d ⟨dd,below⟩ w' (ball_subset_closedBall hw') y offset d ⟨dd.le,le_rfl⟩
      exact moved.buffer d (by rwa [abs_of_pos dd]) _ center
    · intro i
      exact moving_cut_integrable_at_radius Q a E' test (maskedMomentSlot u v₁ i) w' d (d^ν)
        (Real.rpow_pos_of_pos dd _)
  have original (slot) (w' y:Model) : movingAngularSlot Q a E' slot w' y=movingAngularSlot G a E₁ slot w' y:=by
    funext s
    apply integral_congr_ae
    exact .of_forall fun θ=>powerGaussian_position_row G ν posν smallν E₁ slot θ s (w'-s•y) y
  have preserved (w':Model) : truncatedMaskedSlot Q a E' α₀ u v₁ (q+4) d w'=
      truncatedMaskedSlot G a E₁ α₀ u v₁ (q+4) d w':=by simp only [truncatedMaskedSlot,original]
  have fieldEq : EqOn err
      (finiteWidthMaskedSlot Q a E' α₀ u v₁ d (d^ν)-truncatedMaskedSlot Q a E' α₀ u v₁ (q+4) d) (ball c (r/2)) :=
    fun w' hw'=>congrArg₂ (·-·) (existing w' hw').2 (preserved w').symm
  have paid:=ready d ⟨dd,below⟩
  refine ⟨fun w' hw'=>(existing w' hw').1,paid.1.congr fieldEq,?_⟩
  intro z hz k hk
  have «near» : (fun w':Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v₁ d w' y θ ∂Q.law₀)-
      truncatedMaskedSlot G a E₁ α₀ u v₁ (q+4) d w')=ᶠ[𝓝 z]
      (finiteWidthMaskedSlot Q a E' α₀ u v₁ d (d^ν)-truncatedMaskedSlot Q a E' α₀ u v₁ (q+4) d):=by
    filter_upwards [isOpen_ball.mem_nhds hz] with w' hw'
    exact congrArg₂ (·-·) (existing w' hw').2 (preserved w').symm
  have b:=paid.2 z hz k hk
  have power : d^(q+5)=h₀^(x*(q+5:ℕ)/2) := by
    dsimp [d]
    rw [←Real.rpow_natCast _ (q+5),Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    ring
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds,←power]
  exact b

theorem physical_band_plan_rows_on_slab {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r (2*P.β/x) η) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→Real.sqrt (h₀^x)≤(Q.plan a).cap→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    (∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d z y θ ∂Q.law₀)) ∧
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) :=
  physical_band_plan_rows_on_slab_at_floor G P band E₁ c hr inside W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem physical_band_plan_rows_paid {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    (∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d z y θ ∂Q.law₀)) ∧
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  obtain ⟨cap,W⟩:=exists_material_width_slab G ν (physical_band_radius P band).2.1 a E₁ c hr inside
  let η:=min cap (Q.plan a).cap
  refine ⟨η,lt_min W.positive (Q.plan a).positive,min_le_right _ _,?_⟩
  intro α reg smooth u v test J q
  obtain ⟨B,hB,price⟩:=physical_band_plan_rows_on_slab G P band E₁ c hr inside W α reg smooth u v test J q
  exact ⟨B,hB,fun h₀ hh hd=>price h₀ hh (hd.trans (min_le_left _ _)) (hd.trans (min_le_right _ _))⟩

theorem physical_band_plan_hermitian_regular {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  obtain ⟨η,hη,cap,fee⟩:=physical_band_plan_rows_paid G P band E₁ c hr inside
  refine ⟨η,hη,cap,?_⟩
  intro α reg sm u v test J q
  obtain ⟨B,hB,paid⟩:=fee α reg sm u v test J q
  exact ⟨B,hB,fun h₀ hh hd=>(paid h₀ hh hd).2⟩

theorem physical_band_plan_hermitian_remainder {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
    ∀z∈ball c (r/2),∀k≤J,
      let d:=Real.sqrt (h₀^x)
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  obtain ⟨η,hη,cap,fee⟩:=physical_band_plan_hermitian_regular G P band E₁ c hr inside
  refine ⟨η,hη,cap,?_⟩
  intro α reg sm u v test J q
  obtain ⟨B,hB,paid⟩:=fee α reg sm u v test J q
  exact ⟨B,hB,fun h₀ hh hd=>(paid h₀ hh hd).2⟩

/-- The actual integrated material row at a positive width. The angular
law and the two functions placed by the source plan are retained. -/
def bandHermitianMean {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (a:I) (E₁:G.Coefficients a t) (α:M→ℝ) (regular:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z:Model) : ℝ :=
  let ν:=2*P.β/x
  let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
  let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
  ∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α regular u v d z y θ ∂Q.law₀

/-- Finite source summation preserves the full spatial jet estimate.
In particular, the width used by the two Hermitian cross terms is the
same width as the one used for the mass and Gram terms. -/
theorem physical_band_room_hermitian_regular {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (coeff:∀a,G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤1 ∧ (∀a,η≤(Q.plan a).cap) ∧
    ∀(α:M→ℝ) (regular:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
      let d:=Real.sqrt (h₀^x)
      let err:=fun z:Model=>(∑a,bandHermitianMean G P band a (coeff a) α regular u v d z)-
        ∑a,truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart index) α) u v (q+4) d z
      ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
        ‖iteratedFDeriv ℝ k err z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro Q
  choose cap pos legal price using fun a:I=>physical_band_plan_hermitian_regular G P band (coeff a) c hr inside
  have allCaps : ∀ᶠ d:ℝ in 𝓝[>] 0,∀a:I,d<cap a :=
    eventually_all.mpr (fun a=>(eventually_lt_nhds (pos a)).filter_mono nhdsWithin_le_nhds)
  have pos₀ : ∀ᶠ d:ℝ in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨δ,hδ,all⟩:=(pos₀.and allCaps).exists
  let η:=min 1 δ
  have less (a:I):η≤cap a:=(min_le_right _ _).trans (all a).le
  refine ⟨η,lt_min zero_lt_one hδ,min_le_left _ _,fun a=>(less a).trans (legal a),?_⟩
  intro α regular smooth u v test J q
  choose b hb paid using fun a:I=>price a α regular smooth u v test J q
  let B:=1+∑a,b a
  have nb:0≤∑a,b a:=Finset.sum_nonneg fun a _=>(hb a).le
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro h₀ hh hd d err
  let f (a:I) (z:Model):=bandHermitianMean G P band a (coeff a) α regular u v d z-
    truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart index) α) u v (q+4) d z
  have smoothAt (a:I):ContDiffOn ℝ J (f a) (ball c (r/2)) :=
    (paid a h₀ hh (hd.trans (less a))).1
  have same : err=∑a,f a:=by
    funext z
    simp only [err,Finset.sum_apply,f,Finset.sum_sub_distrib]
  rw [same]
  refine ⟨?_,?_⟩
  · rw [show (∑ a, f a) = fun z => ∑ a, f a z from funext fun z => Finset.sum_apply z _ _]
    exact ContDiffOn.sum (fun a _=>smoothAt a)
  intro z hz k hk
  rw [iteratedFDeriv_sum_apply (fun a _=>((smoothAt a).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun a _=>(paid a h₀ hh (hd.trans (less a))).2 z hz k hk)).trans
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.rpow_nonneg hh.le _)

/-- Outside the physical offset cutoff the full Hermitian observation
of the two original positions vanishes, including its density and
both amplitude derivatives. -/
theorem materialPlanHermitianRead_off (a:I) (E₁:G.Coefficients a t) (α:M→ℝ)
    (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z y:Model) (hz:z∈(site.chart index).target)
    (off:(G.radius a d)•y∉tsupport (G.menu a).cutoff) (θ:Kθ) :
    materialPlanHermitianRead G a E₁ α sm u v d z y θ=0 := by
  rw [materialPlanHermitianRead_slots G a E₁ α sm test u v hd z y hz (fun h=>False.elim (off h)) θ]
  apply Finset.sum_eq_zero
  intro i _
  rw [cutTranslatedPacketSlot_off _ test _ off,mul_zero,mul_zero]

/-- The unscaled angular measure and native volume factor accompany
the already reweighted pair. The positive part extends its constant
square-root intensity to centers outside the occupied window. -/
def reachedPositiveHermitianRead (a:I) (unit:G.Coefficients a SpatialGaussianFamily.unitIntensity)
    (strength:Model→ℝ) (α:M→ℝ) (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z y:Model) (θ:Kθ) : ℝ:=
  let center:=z-d•y
  let pair:=materialAmplitudePrimary ((G.plan a).family d center) α sm
  unit.density (θ.val,(d,center))*((G.menu a).mark θ (d,center)).weight*
    (pair.reweight (fun _=>max 0 (strength center))).chartMean (site.chart index) θ z u v

theorem reachedPositiveHermitianRead_scale (a:I) (unit:G.Coefficients a SpatialGaussianFamily.unitIntensity)
    (strength:Model→ℝ) (α:M→ℝ) (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z y:Model) (θ:Kθ) :
    reachedPositiveHermitianRead G a unit strength α sm u v d z y θ=
      max 0 (strength (z-d•y))*materialPlanHermitianRead G a unit α sm u v d z y θ := by
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let c:=z-d•y
  let pair:=materialAmplitudePrimary ((G.plan a).family d c) α sm
  have rescale:=pair.chartMean_reweight (fun _=>max 0 (strength c))
    (fun _=>le_max_left _ _) (site.chart index) θ z
  change _*(pair.reweight _).chartMean (site.chart index) θ z u v=_
  rw [rescale]
  unfold materialPlanHermitianRead
  dsimp only [pair,c]
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  ring

/-- The integrability price uses the true outer volume, including
centers outside the occupied offset region. It is simultaneous in
every subsequent basis direction. -/
theorem physical_band_integrable_positions {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧ ∀(α:M→ℝ) (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),
      ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→∀(test:Fin n) (u v:Model) (h₀:ℝ),
      0<h₀→Real.sqrt (h₀^x)≤η→∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,
        materialPlanHermitianRead Q a E' α sm u v (Real.sqrt (h₀^x)) z y θ ∂Q.law₀) := by
  intro ν Q E'
  obtain ⟨η,pos,cap,pay⟩:=physical_band_plan_rows_paid G P band E₁ c hr inside
  refine ⟨η,pos,cap,?_⟩
  intro α sm chart test u v
  obtain ⟨_,_,rows⟩:=pay α sm chart u v test 0 0
  exact fun h₀ hh hd z hz=>(rows h₀ hh hd).1 z hz


end IntegratedObservationRemainder
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
