import CriticalEmbedding.Feedback.RotatingQuadratures

/-! Pay for the folded source derivatives, including changes of the slow width. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

/-- Width conversion for one charged slot. The preselected loss is the
order of the outgoing velocity, which dominates both later source orders. -/
theorem registered_slot_across_bands {h δ e x y β η f seed : ℝ} {N grade i : ℕ}
    (hp : 0 < h) (small : h ≤ 1) (dp : 0 < δ) (bp : 0 ≤ β) (ep : 0 ≤ η)
    (old : x = e ∨ x = e+2*β) (next : y = e ∨ y = e+2*β)
    (incoming slot : ForcingSeedRate) (loss : slot.loss = (grade+2:ℕ)) (le : N ≤ grade+2)
    (paid : incoming.Pays h δ (β+η) i seed) (nn : 0 ≤ f) (bound : f ≤ seed*slot.value h δ 0 1) :
    (incoming.times slot).Pays h δ (β+η) (i+1)
      ((max 1 (Real.sqrt (h^y)/Real.sqrt (h^x)))^N*f) := by
  have ratio := forcingSeed_width_ratio hp small bp ep old next N
  have le' : (N:ℝ) ≤ (slot.loss:ℝ) := by rw [loss]; exact_mod_cast le
  have widen := ratio.trans (Real.rpow_le_rpow_of_exponent_ge hp small
    (mul_le_mul_of_nonneg_right (neg_le_neg le') (add_nonneg bp ep)))
  apply paid.mul_slot hp dp (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) nn)
  apply (mul_le_mul widen bound nn (Real.rpow_nonneg hp.le _)).trans_eq
  simp only [ForcingSeedRate.value,mul_zero,Real.rpow_zero,mul_one]
  ring

#print axioms registered_slot_across_bands


set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Row" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}
open Correction.IntegerCarriers
open scoped Classical
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 13000

open CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets


/-- The next velocity order, including both derivatives used for the
Gaussian stress, is available even in the shortened quadratic pass. -/
theorem registered_two_extra_orders (n r m : ℕ) (i k : Fin 3) (before : i < k) :
    let depth := nativeGridFeedbackDepth n r
    quarticFeedbackSourceOrder m depth k + 2 ≤
      quarticFeedbackBase m depth i + 3 + (depth - 520) := by
  intro depth
  have large : 521 ≤ depth := by
    by_contra h
    have bound : ((nativeGridFeedbackDepth n r + 1 : ℕ):ℝ) ≤ 521 := by
      change ((depth + 1 : ℕ):ℝ) ≤ 521
      exact_mod_cast (show depth + 1 ≤ 521 by omega)
    have tiny : physicalFeedbackMargin r ≤ (32/10000)*(1/32768:ℝ) :=
      mul_le_mul_of_nonneg_left (blockExponent_le r) (by norm_num)
    have cost := mul_le_mul bound tiny (physicalFeedbackMargin_pos r).le (by norm_num)
    linarith only [cost,(nativeGridFeedbackDepth_spec n r).1]
  have lower := quarticFeedback_earlier_order m depth i k before
  omega

/-- A source receipt at the registered square-root width gives both
components through g+2, even when the Gaussian width is larger. -/
theorem registered_harmonic_source_jets {Ω Z K : Set X} {w d : Pos}
    {g N : ℕ} {seed : ℝ} {T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)}
    (input : IntegerReturnInput Ω Z K (w:ℝ) N seed T) (nn : 0 ≤ seed)
    (order : g+2 ≤ N) (width : (d:ℝ)^2 ≤ 2*(w:ℝ)^2) :
    ForcingJet (g+2) d Ω Z T.1 ((2:ℝ)^(g+2)*seed) ∧
    ForcingJet (g+2) d Ω Z T.2 ((2:ℝ)^(g+2)*seed) := by
  obtain ⟨re,im,_,bound⟩ := input
  have jd : (d:ℝ) ≤ 2*(w:ℝ) := by nlinarith [w.property,d.property]
  have cmp : max 1 ((d:ℝ)/(w:ℝ)) ≤ 2 :=
    max_le (by norm_num) ((div_le_iff₀ w.property).mpr jd)
  have fee := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) cmp (g+2)) nn
  have left : ForcingJet N w Ω Z T.1 seed :=
    ⟨re,re.of_le (by simp),nn,fun k hk z hz ↦ (bound k hk z hz).1⟩
  have right : ForcingJet N w Ω Z T.2 seed :=
    ⟨im,im.of_le (by simp),nn,fun k hk z hz ↦ (bound k hk z hz).2⟩
  exact ⟨(left.change_width (v:=d) order Subset.rfl Subset.rfl).increase fee,
    (right.change_width (v:=d) order Subset.rfl Subset.rfl).increase fee⟩

theorem registeredPaidLower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {N : ℕ} {v : Pos} {Ω Z : Set X} {C : ℝ}
    (jet : ForcingJet (N+1) v Ω Z f C) : ForcingJet N v Ω Z f C :=
  ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
    fun i hi ↦ jet.budget.2.2 i (Nat.le_succ_of_le hi)⟩

private abbrev registeredHarmonicDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] registeredHarmonicDualSeminorm

private abbrev registeredHarmonicFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev registeredHarmonicFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] registeredHarmonicFormNorm registeredHarmonicFormSeminorm

private abbrev registeredHarmonicFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] registeredHarmonicFormSpace

private abbrev registeredHarmonicStressReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] registeredHarmonicStressReaderNorm

def registeredSlowStressPrice (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (N : ℕ) (cG G₀ : ℝ) : ℝ :=
  let R := (2:ℝ)^N*G₀*slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
  let coef := ‖integerFeedbackStressRead j‖*((2:ℝ)^N*R*G₀)
  let axis := EuclideanSpace.basisFun (Fin n) ℝ
  let dual := fun i ↦ InnerProductSpace.toDual ℝ X (axis i)
  let read := fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (axis i) : StrongDual ℝ X →L[ℝ] ℝ)
  let slot := fun i ↦ ‖(EuclideanSpace.proj i : X →L[ℝ] ℝ)‖
  ∑ i, ((2:ℝ)^N*slot i*(coef*‖axis i‖) + ∑ l, (2:ℝ)^N*(‖read l‖*slot i)*
    ‖mixedStressCovector j (dual l) (dual i)‖)

theorem PhysicalSourceRowGeometry.registered_slow_stress
    {q N : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X} {G : X → Y}
    {frame : X → E q →L[ℝ] Y} {strength : X → E q →L[ℝ] E q}
    {μ cG G₀ R₀ R_B F₀ E₀ Δ : ℝ} {Ω Z : Set X} {b w : Pos}
    (geo : PhysicalSourceRowGeometry j μ G frame strength Ω Z b Δ (N+1) cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen Ω) (sub : Z ⊆ Ω) (hc : 0 < cG) (hg : 0 ≤ G₀) (le : (w:ℝ) ≤ b)
    {C : X → X} {L : ℝ} (cut : ForcingJet (N+1) w Ω Z C L) :
    let H := registeredSlowStressPrice j N cG G₀
    0 ≤ H ∧ ForcingJet N w Ω Z (homogeneousStress j G C) (H * (L/(w:ℝ))) := by
  intro H
  let R := (2:ℝ)^N*G₀*slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
  let coef := ‖integerFeedbackStressRead j‖*((2:ℝ)^N*R*G₀)
  have hr : 0 ≤ R := mul_nonneg (mul_nonneg (by positivity) hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (by positivity) _)
  have nn : 0 ≤ coef := by unfold coef; positivity
  let axis := EuclideanSpace.basisFun (Fin n) ℝ
  have ax (i : Fin n) : ForcingJet N w Ω Z (homogeneousStress j G (fun _ ↦ axis i))
      (coef/(w:ℝ)*‖axis i‖) := by
    apply (geo.harmonic_connection op sub hc hg le (axis i)).increase
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_trans _ (div_le_div_of_nonneg_left nn w.property le)
    exact le_of_eq (by dsimp only [coef,R]; ring)
  constructor
  · dsimp only [H,registeredSlowStressPrice]
    apply Finset.sum_nonneg
    intro i _
    apply add_nonneg
    · exact mul_nonneg (by positivity) (mul_nonneg nn (norm_nonneg _))
    · exact Finset.sum_nonneg (fun _ _ ↦ by positivity)
  · apply (ForcingJet.harmonic_covector_stress j G op sub cut ax).increase
    apply le_of_eq
    dsimp only [H,registeredSlowStressPrice,coef,R,axis]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_mul,Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro l _
      ring


/-- One geometry receipt and a single set of material frequencies price
both normal residuals. The fast phase acts by a constant operator on
the paid samples, and its leading normal contribution is retained. -/
theorem FixedGaussianMaterial.registered_slow_residuals
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    (mat : FixedGaussianMaterial site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (l : κ) (h : ℤ) (hp : 0 < h) (φ : κ → X → ℝ) (wave : κ → ℝ) (pos : 0 < wave l)
    (registered : φ l = mat.extension.phase ∘ (mat.chart.symm : X → M))
    (g : ℕ) (v : Pos) {Ω : Set X} (op : IsOpen Ω) (inside : Ω ⊆ mat.chart.target)
    (sub : mat.body ⊆ Ω) (scale : (v:ℝ) = registeredHarmonicScale (wave l) h)
    {G : X → Y} {frame : X → E q →L[ℝ] Y} {strength : X → E q →L[ℝ] E q}
    {μ cG G₀ R₀ R_B F₀ E₀ Δ : ℝ} {b : Pos}
    (geo : PhysicalSourceRowGeometry j μ G frame strength Ω mat.body b Δ (g+2) cG G₀ R₀ R_B F₀ E₀)
    (hc : 0 < cG) (hg : 0 ≤ G₀) (le : (v:ℝ) ≤ b)
    {C D₁ : X → X} {T₁ T₂ : X → StrongDual ℝ S} {L T : ℝ}
    (c : ForcingJet (g+2) v Ω mat.body C L) (d₁ : ForcingJet (g+2) v Ω mat.body D₁ L)
    (t₁ : ForcingJet (g+1) v Ω mat.body T₁ T) (t₂ : ForcingJet (g+1) v Ω mat.body T₂ T) :
    let m := Finsupp.single l h
    let ξ := (wave l)⁻¹ • forcingWordFrequency m φ wave (wave l)
    let read := (contractionKernelCovectorOperator j.toLinearMap).comp
      (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
    let axis := ((ContinuousLinearMap.compL ℝ S X ℝ) mat.frequency).comp read
    let H := registeredSlowStressPrice j (g+1) cG G₀
    let J := H * (L/(v:ℝ)) + 2/(v:ℝ)^2 * (‖axis‖*L) + |(1/2:ℝ)| * T
    0 ≤ H ∧ ForcingJet (g+1) v Ω mat.body C L ∧ ForcingJet (g+1) v Ω mat.body D₁ L ∧
    ForcingJet (g+1) v Ω mat.body
      (fun z ↦ homogeneousStress j G C z - registeredPhaseStress j ξ D₁ z - (1/2:ℝ) • T₁ z) J ∧
    ForcingJet (g+1) v Ω mat.body
      (fun z ↦ homogeneousStress j G D₁ z + registeredPhaseStress j ξ C z - (1/2:ℝ) • T₂ z) J := by
  intro m ξ read axis H J
  have slowC := geo.registered_slow_stress op sub hc hg le c
  have slowD := geo.registered_slow_stress op sub hc hg le d₁
  have phase (f : X → X) (jet : ForcingJet (g+2) v Ω mat.body f L) :
      ForcingJet (g+1) v Ω mat.body (registeredPhaseStress j ξ f) (2/(v:ℝ)^2 * (‖axis‖*L)) := by
    rw [scale]
    exact mat.registered_phase_stress_price j l h hp φ wave pos registered (g+1) v op inside sub
      (registeredPaidLower jet)
  exact ⟨slowC.1,registeredPaidLower c,registeredPaidLower d₁,
    ForcingJet.sub op sub (ForcingJet.sub op sub slowC.2 (phase D₁ d₁))
      (ForcingJet.scale op sub (1/2:ℝ) t₁),
    ForcingJet.sub op sub (ForcingJet.add op sub slowD.2 (phase C c))
      (ForcingJet.scale op sub (1/2:ℝ) t₂)⟩

/-- The phase stress contributes one inverse Gaussian width and the
velocity two. The displayed coefficient is independent of that width. -/
def registeredGaussianUnit (g : ℕ) (A D₀ μ H axis p profile source : ℝ) : ℝ :=
  (1+(2:ℝ)^g*2*p) *
    (A*(|μ| * profile) + D₀*(H*profile + 2*(axis*profile) + |(1/2:ℝ)| * source))

theorem registered_harmonic_joint_bound
    (g : ℕ) {d seed L T A D₀ μ H axis p profile source : ℝ}
    (dp : 0 < d) (one : d ≤ 1) (ns : 0 ≤ seed)
    (ha : 0 ≤ A) (hd : 0 ≤ D₀) (hh : 0 ≤ H) (hx : 0 ≤ axis) (hp : 0 ≤ p)
    (hl : 0 ≤ L) (ht : 0 ≤ T) (cut : L ≤ d*profile*seed) (row : T ≤ source*seed) :
    let J := H*(L/d) + 2/d^2*(axis*L) + |(1/2:ℝ)| * T
    let cost := A*(|μ| * L) + D₀*J
    let fee := d⁻¹*cost + (2:ℝ)^g*(2/d^2)*p*cost
    (0 ≤ fee ∧ d^3*fee ≤ seed*registeredGaussianUnit g A D₀ μ H axis p profile source) ∧
    cost ≤ seed*registeredGaussianUnit g A D₀ μ H axis p profile source / d := by
  intro J cost fee
  have nj : 0 ≤ J := by unfold J; positivity
  have nc : 0 ≤ cost := by unfold cost; positivity

  have ldiv : L/d ≤ profile*seed :=
    (div_le_iff₀ dp).mpr (cut.trans_eq (by ring))
  have l : L ≤ profile*seed :=
    ((le_div_iff₀ dp).mpr (mul_le_of_le_one_right hl one)).trans ldiv
  have dL : d*L ≤ profile*seed := (mul_le_of_le_one_left hl one).trans l
  have mid : d*J ≤ (H*profile + 2*(axis*profile) + |(1/2:ℝ)| * source)*seed := by
    have c := ldiv
    have t := (mul_le_of_le_one_left ht one).trans row
    calc
      _ = H*L + 2*axis*(L/d) + |(1/2:ℝ)| * (d*T) := by
        dsimp only [J]; field_simp [dp.ne'] <;> ring
      _ ≤ H*(profile*seed) + 2*axis*(profile*seed) + |(1/2:ℝ)| * (source*seed) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left l hh)
          (mul_le_mul_of_nonneg_left c (by positivity))) (mul_le_mul_of_nonneg_left t (abs_nonneg _))
      _ = _ := by ring
  have cst : d*cost ≤
      (A*(|μ| * profile) + D₀*(H*profile + 2*(axis*profile) + |(1/2:ℝ)| * source))*seed := by
    calc
      _ = A*|μ| * (d*L) + D₀*(d*J) := by dsimp only [cost]; ring
      _ ≤ A*|μ| * (profile*seed) + D₀*((H*profile + 2*(axis*profile) + |(1/2:ℝ)| * source)*seed) :=
        add_le_add (mul_le_mul_of_nonneg_left dL (by positivity)) (mul_le_mul_of_nonneg_left mid hd)
      _ = _ := by ring
  refine ⟨⟨by unfold fee; positivity,?_⟩,?_⟩
  · calc
      _ = (d+(2:ℝ)^g*2*p)*(d*cost) := by dsimp only [fee]; field_simp [dp.ne'] <;> ring
      _ ≤ (1+(2:ℝ)^g*2*p)*
          ((A*(|μ| * profile) + D₀*(H*profile + 2*(axis*profile) + |(1/2:ℝ)| * source))*seed) :=
        mul_le_mul (add_le_add one le_rfl) cst (by positivity) (by positivity)
      _ = _ := by unfold registeredGaussianUnit; ring
  · apply (le_div_iff₀ dp).mpr
    rw [mul_comm cost d]
    exact cst.trans ((le_mul_of_one_le_left ((mul_nonneg dp.le nc).trans cst)
      (show 1 ≤ 1+(2:ℝ)^g*2*p by exact le_add_of_nonneg_right (by positivity))).trans_eq
        (by unfold registeredGaussianUnit; ring))

theorem registered_harmonic_unit_bound
    (g : ℕ) {d seed L T A D₀ μ H axis p profile source : ℝ}
    (dp : 0 < d) (one : d ≤ 1) (ns : 0 ≤ seed)
    (ha : 0 ≤ A) (hd : 0 ≤ D₀) (hh : 0 ≤ H) (hx : 0 ≤ axis) (hp : 0 ≤ p)
    (hl : 0 ≤ L) (ht : 0 ≤ T) (cut : L ≤ d*profile*seed) (row : T ≤ source*seed) :
    let J := H*(L/d) + 2/d^2*(axis*L) + |(1/2:ℝ)| * T
    let cost := A*(|μ| * L) + D₀*J
    let fee := d⁻¹*cost + (2:ℝ)^g*(2/d^2)*p*cost
    0 ≤ fee ∧ d^3*fee ≤ seed*registeredGaussianUnit g A D₀ μ H axis p profile source := by
  exact (registered_harmonic_joint_bound (μ:=μ) g dp one ns ha hd hh hx hp hl ht cut row).1


def registeredGaussianSlot (grade : ℕ) (fixed : ℝ≥0) : ForcingSeedRate :=
  ⟨8*2^(grade+2)*fixed,((grade+2:ℕ):ℝ≥0)⟩

/-- The two possible clocks and every harmonic through order four fit
one slot. In particular the factor d⁻³ uses the physical increment
δ^(-3/2), while the band change alone spends the loss exponent. -/
theorem registered_gaussian_across_bands {h δ e x y β η f seed d : ℝ} {g grade i : ℕ}
    (hp : 0 < h) (small : h ≤ 1) (dp : 0 < δ) (bp : 0 ≤ β) (ep : 0 ≤ η)
    (old : x = e ∨ x = e+2*β) (next : y = e ∨ y = e+2*β)
    (inside : δ ≤ h^x) (pos : 0 < d) (width : h^x ≤ 2*d^2)
    (incoming : ForcingSeedRate) (fixed : ℝ≥0) (le : g ≤ grade+2)
    (paid : incoming.Pays h δ (β+η) i seed) (nn : 0 ≤ f)
    (bound : d^3*f ≤ seed*(fixed:ℝ)) :
    (incoming.times (registeredGaussianSlot grade fixed)).Pays h δ (β+η) (i+1)
      ((max 1 (Real.sqrt (h^y)/d))^g*f) := by
  have root : Real.sqrt (h^x) ≤ 2*d := by
    nlinarith [Real.sq_sqrt (Real.rpow_nonneg hp.le x)]
  have delta := (Real.sqrt_le_sqrt inside).trans root
  have cube : (Real.sqrt δ)^3 ≤ 8*d^3 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) delta 3).trans_eq (by ring)
  have price : f ≤ 8*(seed*(fixed:ℝ))*((Real.sqrt δ)^3)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (Real.sqrt_pos.2 dp) 3)]
    exact (mul_le_mul_of_nonneg_left cube nn).trans
      (by nlinarith only [bound])
  have fixedprice : (2:ℝ)^g*f ≤ seed*(registeredGaussianSlot grade fixed).value h δ 0 1 := by
    apply (mul_le_mul (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) le)
      price nn (by positivity)).trans_eq
    simp only [registeredGaussianSlot,ForcingSeedRate.value,NNReal.coe_mul,NNReal.coe_ofNat,
      NNReal.coe_pow,mul_zero,Real.rpow_zero,mul_one,Nat.cast_one]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast dp.le,←Real.rpow_neg dp.le]
    norm_num <;> ring
  have original := registered_slot_across_bands (grade:=grade) (N:=g) hp small dp bp ep old next
    incoming (registeredGaussianSlot grade fixed) rfl le paid (mul_nonneg (by positivity) nn) fixedprice
  let a := max 1 (Real.sqrt (h^y)/Real.sqrt (h^x))
  have upper : max 1 (Real.sqrt (h^y)/d) ≤ a*2 := by
    apply max_le
    · have one : 1 ≤ a := le_max_left _ _
      linarith
    · apply (div_le_iff₀ pos).mpr
      have pp := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp x)
      have lt : Real.sqrt (h^y) ≤ a*Real.sqrt (h^x) := (div_le_iff₀ pp).mp (le_max_right _ _)
      exact lt.trans ((mul_le_mul_of_nonneg_left root (zero_le_one.trans
        (show 1 ≤ a from le_max_left _ _))).trans_eq (by ring))
  apply original.down (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) nn)
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) upper g) nn).trans_eq
    (by rw [mul_pow,mul_assoc])


/-- Return the same two operators at either later observation width.
The price is the exact fee of exists_registered_rotating_fields, with
the register clock chosen as the wavelength of the one occupied letter. -/
theorem registered_paid_harmonic_operators
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g grade i : ℕ} {h δ e x y β η seed : ℝ} {v : Pos}
    (hp : 0 < h) (small : h ≤ 1) (dp : 0 < δ) (bp : 0 ≤ β) (ep : 0 ≤ η)
    (old : x = e ∨ x = e+2*β) (next : y = e ∨ y = e+2*β)
    (inside : δ ≤ h^x) (one : (v:ℝ) ≤ 1)
    (l : κ) (harmonic : ℤ) (lo : 1 ≤ harmonic) (hi : harmonic ≤ 4) (wave : κ → ℝ)
    (clock : wave l = h^x) (scale : (v:ℝ) = registeredHarmonicScale (wave l) harmonic)
    (incoming : ForcingSeedRate) (fixed : ℝ≥0) (le : g ≤ grade+2)
    (paid : incoming.Pays h δ (β+η) i seed)
    {L T A D₀ μ H axis p profile source : ℝ}
    (ha : 0 ≤ A) (hd : 0 ≤ D₀) (hh : 0 ≤ H) (hx : 0 ≤ axis) (pp : 0 ≤ p)
    (hl : 0 ≤ L) (ht : 0 ≤ T) (cut : L ≤ (v:ℝ)*profile*seed) (row : T ≤ source*seed)
    (cap : registeredGaussianUnit g A D₀ μ H axis p profile source ≤ fixed)
    (Ω Z : Set X) (re im : X → V) :
    let m := Finsupp.single l harmonic
    let J := H*(L/(v:ℝ)) + 2/(v:ℝ)^2*(axis*L) + |(1/2:ℝ)| * T
    let cost := A*(|μ| * L) + D₀*J
    let fee := (v:ℝ)⁻¹*cost + (2:ℝ)^g*(∑ k ∈ m.support,
      |(m k:ℝ)*(wave l/wave k)| * p)*((wave l)⁻¹*cost)
    let w : Pos := ⟨Real.sqrt (h^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    ForcingJet g v Ω Z re fee → ForcingJet g v Ω Z im fee →
    ∃ f, (ForcingJet g w Ω Z re f ∧ ForcingJet g w Ω Z im f) ∧
      (incoming.times (registeredGaussianSlot grade fixed)).Pays h δ (β+η) (i+1) f := by
  intro m J cost fee w first second
  have wh : 0 < wave l := by rw [clock]; exact Real.rpow_pos_of_pos hp x
  have positive : 0 < harmonic := by omega
  have hr : (0:ℝ) < harmonic := by exact_mod_cast positive
  have upper : (harmonic:ℝ) ≤ 4 := by exact_mod_cast hi
  have sq : (v:ℝ)^2 = 2*wave l/(harmonic:ℝ) := by
    rw [scale]
    exact Real.sq_sqrt (by positivity)
  have width : h^x ≤ 2*(v:ℝ)^2 := by
    rw [← clock,sq,← mul_div_assoc]
    exact (le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_left upper wh.le).trans_eq (by ring))
  have equal : fee = (v:ℝ)⁻¹*cost + (2:ℝ)^g*(2/(v:ℝ)^2)*p*cost := by
    dsimp only [fee]
    rw [scale]
    exact registered_harmonic_clock_fee l harmonic positive wave wh g p cost
  have price : (v:ℝ)^3*fee ≤ seed*(fixed:ℝ) := by
    rw [equal]
    exact (registered_harmonic_unit_bound (μ:=μ) g v.property one paid.nonneg ha hd hh hx pp
      hl ht cut row).2.trans (mul_le_mul_of_nonneg_left cap paid.nonneg)
  exact ⟨_,⟨first.change_width (v:=w) le_rfl Subset.rfl Subset.rfl,
    second.change_width (v:=w) le_rfl Subset.rfl Subset.rfl⟩,
    registered_gaussian_across_bands hp small dp bp ep old next inside v.property width incoming
      fixed le paid first.budget.2.1 price⟩


open Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.NewBatch08

/-- The leading profiles pay one Gaussian width. The complementary
covectors pay two. The latter may therefore grow like seed/d without
increasing the row exponent. -/
theorem registered_slow_profile_bound (N : ℕ) (d : Pos) (β : Fin 2 → StrongDual ℝ X)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {K seed lead tail : ℝ} (mask : 0 ≤ K) (ns : 0 ≤ seed)
    (hl : 0 ≤ lead)
    (main : schwartzPacketPrice 0 N A + schwartzPacketPrice 0 N B ≤ lead*seed)
    (first : (d:ℝ)*schwartzPacketPrice 0 N a ≤ tail*seed)
    (second : (d:ℝ)*schwartzPacketPrice 0 N b ≤ tail*seed) :
    let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let t := (2:ℝ)^N
    let W := ‖(1:ℂ)‖
    let r := ‖Complex.reCLM‖+‖Complex.imCLM‖
    let leading := t*(r*(t*W*lead))*‖sharp (β 0)‖ +
      t*(r*(t*(t*W*‖Complex.I‖)*lead))*‖sharp (β 1)‖
    let correction := ‖sharp‖*(t*(‖Complex.reCLM‖*W)*tail+t*(‖Complex.imCLM‖*W)*tail)
    registeredSlotProfileFee N d β A B a b K W ≤ (d:ℝ)*(t*K*(leading+correction))*seed := by
  intro sharp t W r leading correction
  let p := schwartzPacketPrice 0 N A + schwartzPacketPrice 0 N B
  have pos := d.property
  have nt : 0 ≤ t := by unfold t; positivity
  have nw : 0 ≤ W := norm_nonneg _
  have bound (x u v : ℝ) (nx : 0 ≤ x) (xr : x ≤ r)
      (hu : (d:ℝ)*u ≤ tail*seed) (hv : (d:ℝ)*v ≤ tail*seed) :
      t*K*(|(d:ℝ)| * (t*(x*(t*W*p))*‖sharp (β 0)‖ +
        t*(x*(t*(t*W*‖Complex.I‖)*p))*‖sharp (β 1)‖) +
        |(d:ℝ)^2| * (‖sharp‖*(t*(‖Complex.reCLM‖*W)*u+t*(‖Complex.imCLM‖*W)*v))) ≤
      (d:ℝ)*(t*K*(leading+correction))*seed := by
    have prod : x*p ≤ r*(lead*seed) :=
      (mul_le_mul_of_nonneg_left main nx).trans (mul_le_mul_of_nonneg_right xr (mul_nonneg hl ns))
    let c := t*(t*W)*‖sharp (β 0)‖ + t*(t*(t*W*‖Complex.I‖))*‖sharp (β 1)‖
    let ca := ‖sharp‖*(t*(‖Complex.reCLM‖*W))
    let cb := ‖sharp‖*(t*(‖Complex.imCLM‖*W))
    have nc : 0 ≤ c := by unfold c; positivity
    have na : 0 ≤ ca := by unfold ca; positivity
    have nb : 0 ≤ cb := by unfold cb; positivity
    rw [abs_of_pos pos,abs_of_nonneg (sq_nonneg _)]
    calc
      _ = (d:ℝ)*(t*K)*(c*(x*p)+(ca*((d:ℝ)*u)+cb*((d:ℝ)*v))) := by
        dsimp only [c,ca,cb]; ring
      _ ≤ (d:ℝ)*(t*K)*(c*(r*(lead*seed))+(ca*(tail*seed)+cb*(tail*seed))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left prod nc)
          (add_le_add (mul_le_mul_of_nonneg_left hu na) (mul_le_mul_of_nonneg_left hv nb))) (by positivity)
      _ = _ := by dsimp only [c,ca,cb,leading,correction]; ring
  exact max_le (bound ‖Complex.reCLM‖ _ _ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) first second)
    (bound ‖Complex.imCLM‖ _ _ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)) second first)


/-- The price of the leading profiles uses precisely the finite union
of the input rectangles returned by the two-column solver. -/
theorem registered_harmonic_leading_table (J : ℕ)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
    (input : Fin 2 → SchwartzMap X ℂ) (A B : SchwartzMap X ℂ)
    {U V gap : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (pg : 0 < gap)
    (cost : ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*U*V*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) :
    let out := Finset.Iic (0,J)
    let req := out.biUnion fun i ↦ ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)*(∑ i ∈ out, fee i.1 i.2)*U*V
    schwartzPacketPrice 0 J A + schwartzPacketPrice 0 J B ≤ price*(1+gap⁻¹)*size := by
  classical
  intro out req size price
  let p := schwartzSeminormFamily ℂ X ℂ
  let bill := ∑ i ∈ out, fee i.1 i.2
  have hb : 0 ≤ bill := Finset.sum_nonneg fun i _ ↦ hfee i.1 i.2
  have hs : 0 ≤ size := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have each (i : ℕ × ℕ) (hi : i ∈ out) : p i A + p i B ≤ bill*U*V*(1+gap⁻¹)*size := by
    have one : fee i.1 i.2 ≤ bill := Finset.single_le_sum (fun j _ ↦ hfee j.1 j.2) hi
    have inc : (ids i.1 i.2).sup p ≤ req.sup p :=
      Finset.sup_mono (Finset.subset_biUnion_of_mem (fun i : ℕ × ℕ ↦ ids i.1 i.2) hi)
    exact (cost i.1 i.2).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right one hu) hv) (by positivity))
      (Finset.sum_le_sum fun j _ ↦ inc (input j))
      (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) (by positivity))
  have nn : 0 ≤ bill*U*V*(1+gap⁻¹)*size := by positivity
  have left := Seminorm.finset_sup_apply_le (p:=p) (s:=out) (x:=A) nn
    (fun i hi ↦ (le_add_of_nonneg_right (apply_nonneg (p i) B)).trans (each i hi))
  have right := Seminorm.finset_sup_apply_le (p:=p) (s:=out) (x:=B) nn
    (fun i hi ↦ (le_add_of_nonneg_left (apply_nonneg (p i) A)).trans (each i hi))
  have same (F : SchwartzMap X ℂ) : schwartzPacketPrice 0 J F = (out.sup p) F := by
    unfold schwartzPacketPrice
    rw [pow_zero,one_mul,Seminorm.finset_sup_apply,Seminorm.finset_sup_apply]
    rfl
  rw [same A,same B]
  exact (add_le_add left right).trans_eq (by dsimp only [price,bill]; ring)

/-- The secondary receipt reads the actual section estimate at the
same indices, without increasing the requested derivative order. -/
theorem registered_harmonic_section_table {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (a : SchwartzMap X (StrongDual ℝ X)) (err : SchwartzMap X V)
    {price : ℝ} (hp : 0 ≤ price)
    (bound : ∀ k l, SchwartzMap.seminorm ℝ k l a ≤
      |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l err) :
    schwartzPacketPrice 0 J a ≤ |(2:ℝ)|⁻¹ * price * schwartzPacketPrice 0 J err := by
  let table := Finset.Iic (0,J)
  let p := schwartzSeminormFamily ℝ X V
  unfold schwartzPacketPrice
  simp only [pow_zero,one_mul]
  change (table.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) a ≤ |(2:ℝ)|⁻¹ * price * (table.sup p) err
  have nn : 0 ≤ (table.sup p) err := apply_nonneg _ _
  apply Seminorm.finset_sup_apply_le (mul_nonneg (mul_nonneg (by positivity) hp) nn)
  intro i hi
  exact (bound i.1 i.2).trans (mul_le_mul_of_nonneg_left
    (show p i err ≤ (table.sup p) err from (Finset.le_sup (f:=p) hi) err) (by positivity))

#print axioms registered_harmonic_leading_table
#print axioms registered_harmonic_section_table
#print axioms registered_slow_profile_bound
#print axioms registered_paid_harmonic_operators
#print axioms FixedGaussianMaterial.registered_slow_residuals
#print axioms registeredPaidLower
#print axioms registered_harmonic_joint_bound

end CriticalEmbedding.Convergence
end
