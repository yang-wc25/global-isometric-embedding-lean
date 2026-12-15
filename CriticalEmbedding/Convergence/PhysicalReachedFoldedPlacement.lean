import CriticalEmbedding.Convergence.PhysicalReachedFoldedEnvelope
import CriticalEmbedding.Endpoint.PrimaryFeedbackAssembly

/-! Place a genuine metric mode from the two paid quadratures.
Only the displacement must be smooth; no global normal gauge is chosen. -/
noncomputable section
open Set Filter Function Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1 Smoothing
variable {n : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}
open Module Endpoint.PrimaryGaussianTransport NewBatch09

open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget GlobalEmbedding.Continuation
open scoped ComplexOrder
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
namespace ReachedNormal
open SignedPencils.P04 GlobalEmbedding.Upgrade NewBatch01 NewBatch06
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {q : ℕ}
local notation "Q" => E q
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- Extend only the already smooth displacement. No choice of globally
smooth columns for the frame bundle is needed over this chart. -/
theorem position_placed [T2Space M] {e : OpenPartialHomeomorph M X}
    (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    {O K : Set X} (op : IsOpen O) (inside : O ⊆ e.target) (compact : IsCompact K) (buffer : K ⊆ O)
    (position : X → Y) (regularPos : ContDiffOn ℝ ∞ position O)
    (zero : ∀ {z : X}, z ∈ O → z ∉ K → position z = 0) :
    ∃ P : QuarticMeanField n M, tsupport P.field ⊆ e.symm '' K ∧
      ∀ z ∈ O, P.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] position := by
  classical
  let f := O.indicator position
  have outside {z : X} (h : z ∉ K) : f z = 0 := by
    by_cases inside : z ∈ O
    · exact (indicator_of_mem inside position).trans (zero inside h)
    · exact indicator_of_notMem inside _
  have germ {z : X} (h : z ∈ O) : f =ᶠ[𝓝 z] position := by
    filter_upwards [op.mem_nhds h] with y hy
    exact indicator_of_mem hy _
  have regular : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases h : z ∈ O
    · exact (regularPos.contDiffAt (op.mem_nhds h)).congr_of_eventuallyEq (germ h)
    · have off : z ∉ K := fun hz ↦ h (buffer hz)
      have zeroGerm : f =ᶠ[𝓝 z] (fun _ ↦ (0 : Y)) := by
        filter_upwards [compact.isClosed.compl_mem_nhds off] with y hy
        exact outside hy
      exact (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq zeroGerm
  have supp : tsupport f ⊆ K := closure_minimal (fun _ hy ↦ by
    by_contra off
    exact hy (outside off)) compact.isClosed
  have image := compact.image_of_continuousOn (e.continuousOn_symm.mono (buffer.trans inside))
  have buffer₁ : closure (e.symm '' K) ⊆ e.source := by
    rw [image.isClosed.closure_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (inside (buffer hz))
  obtain ⟨smoo, support, _, same⟩ := CriticalEmbedding.NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer
    e chart f regular.contDiffOn supp buffer₁
  exact ⟨⟨_, smoo⟩, by simpa only [image.isClosed.closure_eq] using support,
    fun z hz ↦ (same z (inside hz)).symm.trans (germ hz)⟩

/-- The strain uses pointwise row readings and a smooth *synthesized*
field. The coordinate columns need not form a continuous global frame.
The chart Hessian, normal plane and divided strain all use the same F. -/
theorem position_strain {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM IY ∞ F) (hσ : σ ≠ 0)
    {O : Set X} (op : IsOpen O) (inside : O ⊆ e.target)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (f : X → Q →L[ℝ] Y) (u₀ : X → Q →L[ℝ] Q) (T : X → StrongDual ℝ S)
    (B : X → S →L[ℝ] Q)
    (read : ∀ y ∈ O, PhysicalRowReading j σ (F ∘ (e.symm : X → M)) f u₀ B y)
    (normalAt : ∀ y ∈ O, ∀ t, f y (u₀ y t) ∈ firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y))
    {z : X} (hz : z ∈ O) {P : QuarticMeanField n M} (u v : X) :
    let coeff := fun y ↦ (-1/2:ℝ) • metricRowCoefficient met (B y) (T y)
    let position := fun y ↦ f y (u₀ y ((InnerProductSpace.toDual ℝ Q).symm (coeff y)))
    let t := j.symm (symmetricSquareProduct X u v)
    ContDiffOn ℝ ∞ position O →
    P.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] position →
    quarticPacketComponent e u v (linearStrain (I := IM) σ F P.field) z =
      T z t - T z (metricKernelProjection met (B z) t) := by
  intro coeff position t regularPos placed
  let frame := fun y ↦ (f y).comp (u₀ y)
  let Fc := F ∘ (e.symm : X → M)
  let B2 := fderiv ℝ (fderiv ℝ Fc) z u v
  let II := (LinearMap.range (fderiv ℝ Fc z).toLinearMap)ᗮ.starProjection B2
  have FcSmooth : ContDiffOn ℝ ∞ Fc e.target :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn
  have normal : ∀ᶠ y in 𝓝 z, position y ∈ (LinearMap.range (fderiv ℝ Fc y).toLinearMap)ᗮ := by
    filter_upwards [op.mem_nhds hz] with y hy
    exact normalAt y hy ((InnerProductSpace.toDual ℝ Q).symm (coeff y))
  have cross := metricCrossTerm_chart_eqOn e chart F P.field smooth P.smooth u v (inside hz)
  have swap : inner ℝ B2 (position z) = inner ℝ II (position z) := by
    have repr := Submodule.starProjection_inner_eq_zero B2 (position z) normal.self_of_nhds
    rwa [inner_sub_left, sub_eq_zero] at repr
  have exactNormal := Installation.NormalStrain.mixed_terms_hessian Fc position z u v
    ((FcSmooth.contDiffAt (e.open_target.mem_nhds (inside hz))).of_le (by simp))
    ((regularPos.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)) normal
  change chartBilinCoefficient e (metricCrossTerm (I := IM) F P.field) u v z =
    inner ℝ (fderiv ℝ Fc z u) (fderiv ℝ (P.field ∘ (e.symm : X → M)) z v) +
      inner ℝ (fderiv ℝ (P.field ∘ (e.symm : X → M)) z u) (fderiv ℝ Fc z v) at cross
  rw [placed.fderiv_eq] at cross
  have shape : B z t = σ⁻¹ • (frame z).adjoint II := read z hz u v
  have pair : inner ℝ II (position z) = σ * coeff z (B z t) := by
    calc
      _ = inner ℝ ((frame z).adjoint II) ((InnerProductSpace.toDual ℝ Q).symm (coeff z)) :=
        ((frame z).adjoint_inner_left _ II).symm
      _ = coeff z ((frame z).adjoint II) := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
      _ = _ := by rw [shape, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]
  have recovered : metricRowCoefficient met (B z) (T z) (B z t) =
      T z t - T z (metricKernelProjection met (B z) t) := by
    change T z (metricRowRightInverse met (B z) (B z t)) =
      T z t - T z (t - metricRowRightInverse met (B z) (B z t))
    rw [map_sub,sub_sub_cancel]
  change σ⁻¹ * chartBilinCoefficient e (metricCrossTerm (I := IM) F P.field) u v z = _
  rw [cross, exactNormal, show inner ℝ (fderiv ℝ (fderiv ℝ Fc) z u v) (position z) = _ from swap, pair,
    ← recovered]
  let reading : ℝ := metricRowCoefficient met (B z) (T z) (B z t)
  change σ⁻¹ * -(2 * (σ * ((-1/2 : ℝ) * reading))) = reading
  calc
    _ = (σ⁻¹ * σ) * reading := by ring
    _ = reading := by rw [inv_mul_cancel₀ hσ, one_mul]

end ReachedNormal
end CriticalEmbedding.Convergence
end

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open Correction.Phase1
universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
open Module MeasureTheory Metric Filter IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
  CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1 Correction.IntegerCarriers Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open scoped BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget GlobalEmbedding.Continuation

private theorem folded_position_modulation
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] CriticalEmbedding.E q)
    (frame : CriticalEmbedding.E q →L[ℝ] Y) (strength : CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    (R I : StrongDual ℝ S) (a : ℂ) :
    let T := fun (σ : StrongDual ℝ S) ↦ frame (strength
      ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) • metricRowCoefficient met B σ)))
    T (a.re • R-a.im • I) = WithLp.toLp 2 (fun k : Fin (criticalDim n) ↦
      (a*((T R k:ℂ)+Complex.I*(T I k:ℂ))).re) ∧
    T (a.im • R+a.re • I) = WithLp.toLp 2 (fun k : Fin (criticalDim n) ↦
      (a*((T R k:ℂ)+Complex.I*(T I k:ℂ))).im) := by
  let lift := (ContinuousLinearMap.compL ℝ (CriticalEmbedding.E q) S ℝ).flip (metricRowRightInverse met B)
  let sharp := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T' := frame.comp (strength.comp (sharp.comp ((-1/2:ℝ) • lift)))
  change T' (a.re • R-a.im • I) = WithLp.toLp 2 (fun k : Fin (criticalDim n) ↦
      (a*((T' R k:ℂ)+Complex.I*(T' I k:ℂ))).re) ∧
    T' (a.im • R+a.re • I) = WithLp.toLp 2 (fun k : Fin (criticalDim n) ↦
      (a*((T' R k:ℂ)+Complex.I*(T' I k:ℂ))).im)
  simp only [map_sub, map_add, map_smul]
  constructor <;> ext k <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

private theorem indicator_eq_of_normal_position
    (e : OpenPartialHomeomorph M X) (Ω K : Set X) (inside : Ω ⊆ e.target) (buffer : K ⊆ Ω)
    (f : M → Y) (localField : X → Y) (supp : tsupport f ⊆ e.symm '' K)
    (germ : ∀ y ∈ Ω, f ∘ (e.symm : X → M) =ᶠ[𝓝 y] localField) :
    f = e.source.indicator (Ω.indicator localField ∘ (e : M → X)) := by
  classical
  funext x
  have outside (off : x ∉ e.symm '' K) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ off (supp h))
  by_cases hx : x ∈ e.source
  · rw [Set.indicator_of_mem hx,Function.comp_apply]
    by_cases h : e x ∈ Ω
    · rw [Set.indicator_of_mem h]
      have eq := (germ (e x) h).eq_of_nhds
      simpa only [Function.comp_apply,e.left_inv hx] using eq
    · rw [Set.indicator_of_notMem h]
      apply outside
      rintro ⟨y,hy,rfl⟩
      exact h (by rw [e.right_inv (inside (buffer hy))]; exact buffer hy)
  · rw [Set.indicator_of_notMem hx]
    apply outside
    rintro ⟨y,hy,rfl⟩
    exact hx (e.map_target (inside (buffer hy)))

private theorem placed_normal_component
    {«ι» : Type*} [Fintype «ι»]
    (site : MixedPhysicalSite Key «ι» n M) (e : OpenPartialHomeomorph M X)
    (Ω Z K : Set X) (op : IsOpen Ω) (inside : Ω ⊆ e.target) (sample : Z ⊆ Ω) (buffer : K ⊆ Ω)
    (w : {s : ℝ // 0 < s}) (m : ℕ) (value : ℝ) (a : X → ℂ) (unit : ∀ x ∈ Ω, a x ≠ 0)
    (principal : X → X → X → ℂ) (ν : Bool → X → Y) (mode : QuarticModeField n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ mode.imagField)
    (rs : tsupport mode.realField ⊆ e.symm '' K) (isupp : tsupport mode.imagField ⊆ e.symm '' K)
    (germs : ∀ y ∈ Ω, mode.realField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν false ∧
      mode.imagField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν true)
    (jets : ∀ im, ForcingJet (m+1) w Ω Z (ν im) value)
    (metric : ∀ y ∈ Ω, ∀ u v : X,
      let strain := fun (f : M → Y) ↦ quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G f) y
      ((strain mode.realField : ℝ):ℂ) + Complex.I*((strain mode.imagField : ℝ):ℂ) = a y*principal u v y) :
    Nonempty (PlacedIntegerMode site.G e Ω Z K site.slope w m value (value/(w:ℝ)) 0 a principal
      (fun _ _ _ ↦ 0) (ν false) (ν true)) := by
  have sreg : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun y : Y ↦ (site.scale:ℝ)⁻¹ • y) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  have price (im : Bool) (z : X) (hz : z ∈ Z) :
      ‖ν im z‖ ≤ value ∧ ∀ k ≤ m, (w:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ (ν im)) z‖ ≤ value/(w:ℝ) := by
    refine ⟨by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      (jets im).budget.2.2 0 (Nat.zero_le _) z hz,?_⟩
    intro k hk
    apply (le_div_iff₀ w.property).2
    rw [norm_iteratedFDeriv_fderiv,mul_right_comm,←pow_succ]
    exact (jets im).budget.2.2 (k+1) (Nat.succ_le_succ hk) z hz
  refine ⟨⟨mode,indicator_eq_of_normal_position e Ω K inside buffer _ _ rs (fun y hy ↦ (germs y hy).1),
    indicator_eq_of_normal_position e Ω K inside buffer _ _ isupp (fun y hy ↦ (germs y hy).2),
    smooth,rs,isupp,?_,?_,?_,?_⟩⟩
  · intro δ hδ y hy
    exact ⟨nativePacketBound_of_integer_mode e y (inside (sample hy)) _ _ (germs y (sample hy)).1
      w.property hδ m (price false y hy).1 (price false y hy).2,
      nativePacketBound_of_integer_mode e y (inside (sample hy)) _ _ (germs y (sample hy)).2
      w.property hδ m (price true y hy).1 (price true y hy).2⟩
  · intro u v
    simp only [mul_zero,Complex.zero_re]
    exact contDiffOn_const
  · intro δ hδ u v k hk y hy
    simp only [mul_zero,Complex.zero_re,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,zero_mul,le_refl]
  · intro y hy u v
    refine ⟨unit y hy,?_⟩
    let s := site.slope
    let strain := fun f ↦ quarticPacketComponent e u v (linearStrain (I:=IM) s site.G f) y
    have restore (f : M → Y) (hf : ContMDiff IM 𝓘(ℝ,Y) ∞ f) :
        primaryMetricSpeed site.G f e u v y = s*strain f := by
      have h := primaryMetricSpeed_divided site.G f sreg hf e u v y s
      calc
        _ = s*(s⁻¹*primaryMetricSpeed site.G f e u v y) := by rw [←mul_assoc,mul_inv_cancel₀ site.slope_ne,one_mul]
        _ = _ := congrArg (fun t : ℝ ↦ s*t) h
    change (a y)⁻¹*(((primaryMetricSpeed site.G mode.realField e u v y:ℝ):ℂ)+
      Complex.I*((primaryMetricSpeed site.G mode.imagField e u v y:ℝ):ℂ)) = _
    rw [restore _ mode.realSmooth,restore _ smooth]
    have read := metric y hy u v
    calc
      _ = (s:ℂ)*((a y)⁻¹*(((strain mode.realField:ℝ):ℂ)+Complex.I*((strain mode.imagField:ℝ):ℂ))) := by push_cast; ring
      _ = _ := by
        rw [read,←mul_assoc (a y)⁻¹ (a y) (principal u v y),inv_mul_cancel₀ (unit y hy),one_mul]
        simp only [s,mul_zero,add_zero]


private theorem folded_normal_trig_jet (im : Bool) (N : ℕ) (Ω Z : Set X)
    (op : IsOpen Ω) (sample : Z ⊆ Ω) (w b : {s : ℝ // 0 < s}) (wb : (w:ℝ) ≤ b) (b1 : (b:ℝ) ≤ 1)
    (ψ : X → ℝ) (R : X → Y) (reg : ContDiffOn ℝ ∞ ψ Ω) {M K : ℝ}
    (phase : ∀ k < N, ∀ x ∈ Z, (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ψ x‖ ≤ M)
    (paid : ForcingJet N b Ω Z R K) :
    let C := GlobalEmbedding.Continuation.euclideanTargetCoordinateCost (criticalDim n)*
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant N M
    ForcingJet N w Ω Z (GlobalEmbedding.Continuation.actualTrigModulation im ψ w R) (max 0 C*K) := by
  intro C
  have smooth := GlobalEmbedding.Continuation.actualTrigModulation_contDiffOn im ψ w R Ω reg paid.smooth
  refine ⟨smooth,smooth.of_le (by simp),mul_nonneg (le_max_left _ _) paid.budget.2.1,?_⟩
  intro k hk x hx
  exact (GlobalEmbedding.Continuation.actualTrigModulation_weighted_jet_bound im N k hk Ω op
    ψ R reg paid.smooth x (sample hx) w b M K w.property wb b1 paid.budget.2.1
    (fun l hl ↦ phase l hl x hx) (fun l hl ↦ paid.budget.2.2 l hl x hx)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ C) paid.budget.2.1)

private theorem folded_trig_read (ψ : X → ℝ) (w : ℝ) (slow : Bool → X → Y) (y : X)
    (z : ℂ) (angle : z = Complex.exp (((ψ y / w : ℝ) : ℂ)*Complex.I)) :
    let trig := fun (s im : Bool) ↦ GlobalEmbedding.Continuation.actualTrigModulation s ψ w (slow im)
    WithLp.toLp 2 (fun k : Fin (criticalDim n) ↦
      (z*(((slow false y k:ℝ):ℂ)+Complex.I*((slow true y k:ℝ):ℂ))).re) =
        (trig false false-trig true true) y ∧
    WithLp.toLp 2 (fun k : Fin (criticalDim n) ↦
      (z*(((slow false y k:ℝ):ℂ)+Complex.I*((slow true y k:ℝ):ℂ))).im) =
        (trig true false+trig false true) y := by
  intro trig
  constructor
  · ext k
    change (z*(((slow false y k:ℝ):ℂ)+Complex.I*((slow true y k:ℝ):ℂ))).re = _
    rw [Complex.mul_re,angle,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    simp [trig,GlobalEmbedding.Continuation.actualTrigModulation] <;> ring
  · ext k
    change (z*(((slow false y k:ℝ):ℂ)+Complex.I*((slow true y k:ℝ):ℂ))).im = _
    rw [Complex.mul_im,angle,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    simp [trig,GlobalEmbedding.Continuation.actualTrigModulation] <;> ring

private theorem folded_two_reads (z : ℂ) (r i p q₀ : ℝ) :
    ((z.re*r-z.im*i-(z.re*p-z.im*q₀) : ℝ) : ℂ) +
      Complex.I * ((z.im*r+z.re*i-(z.im*p+z.re*q₀) : ℝ) : ℂ) =
        z*((r:ℂ)+Complex.I*(i:ℂ)-((p:ℂ)+Complex.I*(q₀:ℂ))) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

/-- Price the true material integer mode, including the transport and
metric derivative, using phase control only on its live support. -/
theorem _root_.CriticalEmbedding.Endpoint.place_folded_normal_mode
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (m : ℕ) (slowFee Mφ : ℝ) {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    (site : MixedPhysicalSite Key «ι» n M) («D» : MixedIntegerWord Key «ι» S F n q) (ψ : X → ℝ) :
      let e := site.chart «D».source
      let w : {s : ℝ // 0 < s} := ⟨site.amplitude^«D».exponent,Real.rpow_pos_of_pos site.positive _⟩
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (w:ℝ),Real.sqrt_pos.2 w.property⟩
      let G := site.G ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow tensor site.slope G «D».frame «D».strength
      let P := fun x ↦ metricKernelProjection met (B x)
      let a := materialIntegerPhase «D».label (site.phase «D».source) (site.wavelength «D».source)
      let rhs := fun (im : Bool) (y : X) ↦ if im then
        (a y).im • «D».forcing.1 y+(a y).re • «D».forcing.2 y else
        (a y).re • «D».forcing.1 y-(a y).im • «D».forcing.2 y
      let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) • metricRowCoefficient met (B y) (rhs im y))))
      let principal := fun u v x ↦
        let t := tensor.symm (symmetricSquareProduct X u v)
        («D».forcing.1 x t : ℂ)+Complex.I*(«D».forcing.2 x t:ℂ)-
          ((«D».forcing.1 x (P x t):ℂ)+Complex.I*(«D».forcing.2 x (P x t):ℂ))
      let C := GlobalEmbedding.Continuation.euclideanTargetCoordinateCost (criticalDim n)*
        GlobalEmbedding.Paper.incrementsFastMultiplierConstant (m+1) Mφ
      let fee := 2*(max 0 C*slowFee)
      let value := fee*max 0 «D».seed
      ContDiffOn ℝ ∞ ψ «D».domain →
      (∀ k < m+1, ∀ x ∈ «D».samples ∩ «D».body, (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ψ x‖ ≤ Mφ) →
      (∀ y, a y = Complex.exp (((ψ y/(w:ℝ):ℝ):ℂ)*Complex.I)) →
      IntegerReturnInput «D».domain «D».samples «D».outerBody b (m+1) «D».seed «D».forcing →
      IsOpen «D».domain → «D».domain ⊆ e.target →
      «D».samples ⊆ «D».domain → IsCompact «D».outerBody → «D».outerBody ⊆ «D».domain →
      (w:ℝ) ≤ 1 →
      (∀ y ∈ «D».domain, PhysicalRowReading tensor site.slope G «D».frame «D».strength B y) →
      (∀ y ∈ «D».domain, ∀ t, «D».frame y («D».strength y t) ∈
        (LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ) →
      (∀ im : Bool, ForcingJet (m+1) b «D».domain «D».samples
        (fun y ↦ «D».frame y («D».strength y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
          ((-1/2:ℝ) • metricRowCoefficient met (B y) ((if im then «D».forcing.2 else «D».forcing.1) y)))))
        (slowFee*max 0 «D».seed)) →
      Nonempty (PlacedIntegerMode site.G e «D».domain «D».samples «D».body site.slope w m value (value/(w:ℝ)) 0
        a principal (fun _ _ _ ↦ 0) (ν false) (ν true)) := by
  classical
  intro e w b G B P a rhs ν principal C fee value ψreg phasePrice angle input op inside sample
    compact buffer small rowRead normal envelope
  let live := «D».samples ∩ «D».body
  have liveIn : live ⊆ «D».domain := fun _ hx ↦ sample hx.1
  have sq : (b:ℝ)^2 = w := Real.sq_sqrt w.property.le
  have b1 : (b:ℝ) ≤ 1 := by simpa only [b,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have atlas : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have wb : (w:ℝ) ≤ b := by rw [←sq, pow_two]; exact mul_le_of_le_one_right b.property.le b1
  have unit (x : X) (_ : x ∈ «D».domain) : a x ≠ 0 := by rw [angle]; exact Complex.exp_ne_zero _
  let slow := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
    ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) •
      metricRowCoefficient met (B y) ((if im then «D».forcing.2 else «D».forcing.1) y))))
  have paid (im : Bool) : ForcingJet (m+1) b «D».domain «D».samples (slow im) (slowFee*max 0 «D».seed) :=
    envelope im
  have localPaid (im : Bool) : ForcingJet (m+1) b «D».domain live (slow im) (slowFee*max 0 «D».seed) :=
    ⟨(paid im).smooth,(paid im).budget.1,(paid im).budget.2.1,fun k hk y hy ↦ (paid im).budget.2.2 k hk y hy.1⟩
  let trig := fun (s im : Bool) ↦ GlobalEmbedding.Continuation.actualTrigModulation s ψ w (slow im)
  have priced (s im : Bool) : ForcingJet (m+1) w «D».domain live (trig s im) (max 0 C*(slowFee*max 0 «D».seed)) :=
    folded_normal_trig_jet s (m+1) «D».domain live op liveIn w b wb b1 ψ (slow im) ψreg phasePrice (localPaid im)
  have realPart (y : X) : ν false y = (trig false false-trig true true) y := by
    refine Eq.trans (folded_position_modulation met (B y) («D».frame y) («D».strength y) («D».forcing.1 y) («D».forcing.2 y) (a y)).1 ?_
    exact (folded_trig_read ψ w slow y (a y) (angle y)).1
  have imagPart (y : X) : ν true y = (trig true false+trig false true) y := by
    refine Eq.trans (folded_position_modulation met (B y) («D».frame y) («D».strength y) («D».forcing.1 y) («D».forcing.2 y) (a y)).2 ?_
    exact (folded_trig_read ψ w slow y (a y) (angle y)).2
  have jetsLive (im : Bool) : ForcingJet (m+1) w «D».domain live (ν im) value := by
    have cost : max 0 C*(slowFee*max 0 «D».seed) + max 0 C*(slowFee*max 0 «D».seed) = value := by
      dsimp only [value,fee]; ring
    cases im
    · rw [←cost,funext realPart]
      exact ForcingJet.sub op liveIn (priced false false) (priced true true)
    · rw [←cost,funext imagPart]
      exact ForcingJet.add op liveIn (priced true false) (priced false true)
  have jets (im : Bool) : ForcingJet (m+1) w «D».domain «D».samples (ν im) value := by
    refine ⟨(jetsLive im).smooth,(jetsLive im).budget.1,(jetsLive im).budget.2.1,?_⟩
    intro k hk y hy
    by_cases h : y ∈ «D».body
    · exact (jetsLive im).budget.2.2 k hk y ⟨hy,h⟩
    · have closed : IsClosed «D».body := isClosed_closure
      have zero : ν im =ᶠ[𝓝 y] (fun _ ↦ (0 : Y)) := by
        filter_upwards [op.mem_nhds (sample hy),closed.compl_mem_nhds h] with z hz out
        obtain ⟨re,imag⟩ := mixedWordBody_exterior «D».forcing hz out
        cases im <;> simp [ν,rhs,re,imag,metricRowCoefficient]
      rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
      exact (jetsLive im).budget.2.1
  have sub : «D».body ⊆ «D».outerBody := mixedWordBody_subset «D».forcing compact.isClosed input.2.2.1
  have cc : IsCompact «D».body := compact.of_isClosed_subset isClosed_closure sub
  have zeroAt (im : Bool) {z : X} (hz : z ∈ «D».domain) (off : z ∉ «D».body) : ν im z = 0 := by
    obtain ⟨re,imag⟩ := mixedWordBody_exterior «D».forcing hz off
    cases im <;> simp [ν,rhs,re,imag,metricRowCoefficient]
  obtain ⟨realField,rs,rg⟩ := ReachedNormal.position_placed atlas op inside cc (sub.trans buffer)
    (ν false) (jets false).smooth (zeroAt false)
  obtain ⟨imagField,isupp,ig⟩ := ReachedNormal.position_placed atlas op inside cc (sub.trans buffer)
    (ν true) (jets true).smooth (zeroAt true)
  let output : QuarticModeField n M := ⟨realField.field,imagField.field,realField.smooth⟩
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun y : Y ↦ (site.scale:ℝ)⁻¹ • y) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  refine placed_normal_component site e «D».domain «D».samples «D».body op inside sample (sub.trans buffer) w m value
    a unit principal ν output imagField.smooth rs isupp (fun y hy ↦ ⟨rg y hy,ig y hy⟩) jets ?_
  intro y hy u v strain
  let t := tensor.symm (symmetricSquareProduct X u v)
  have rread := ReachedNormal.position_strain (P:=realField) atlas smooth site.slope_ne op inside tensor met
    «D».frame «D».strength (rhs false) B rowRead normal hy u v (jets false).smooth (rg y hy)
  have iread := ReachedNormal.position_strain (P:=imagField) atlas smooth site.slope_ne op inside tensor met
    «D».frame «D».strength (rhs true) B rowRead normal hy u v (jets true).smooth (ig y hy)
  change strain output.realField = rhs false y t-rhs false y (P y t) at rread
  change strain output.imagField = rhs true y t-rhs true y (P y t) at iread
  rw [rread,iread]
  exact folded_two_reads (a y) («D».forcing.1 y t) («D».forcing.2 y t)
    («D».forcing.1 y (P y t)) («D».forcing.2 y (P y t))

#print axioms CriticalEmbedding.Endpoint.place_folded_normal_mode
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
