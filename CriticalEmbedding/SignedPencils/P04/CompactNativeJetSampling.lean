import CriticalEmbedding.SignedPencils.P04.NativeFullJetSampling
import CriticalEmbedding.SignedPencils.P04.PhysicalShapeContinuation

/-! # Compact material marks and the native source at the corrected center

The selected native angular domains, two kernel frames, Hessian, sampling
measure and compact support can vary with the nominated center. The
material, shape and derivative tolerances are uniform on the marked set.
-/

noncomputable section
open Set Filter Topology Module MeasureTheory Measure Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff Matrix.Norms.Elementwise InnerProductSpace ENNReal

namespace CriticalEmbedding.SignedPencils.P04

abbrev NativeMarkSource (r d : ℕ) := RectPivotData (r-2) 2 2 × (Fin d → ℝ)

variable {V S N P K A M ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Shape" => S →L[ℝ] N
local notation "Jet" => V →L[ℝ] S →L[ℝ] N

private abbrev nativeRawPseudoMetric : PseudoMetricSpace (A × (Shape × Jet)) :=
  @Prod.pseudoMetricSpaceMax A (Shape × Jet) inferInstance
    (@Prod.pseudoMetricSpaceMax Shape Jet ContinuousLinearMap.toPseudoMetricSpace
      ContinuousLinearMap.toPseudoMetricSpace)

/-- Data read at the actual elected high point. The target row covectors
are the coordinates on its physical left kernel. -/
structure NativeCubicCenter (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (C : Shape) (D : Jet) (P K κ : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [Fintype κ] [DecidableEq κ] where
  chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V
  slice : K →L[ℝ] P
  stress : C.ker
  sign : ℝ
  onto : Function.Surjective C
  positive : 0 < sign * mixedStressPencil j C (chart (1,0)) (chart (1,0)) stress
  corank : finrank ℝ (mixedStressPencil j C (chart (1,0))).ker = r
  normal : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,0)))).comp
    ((mixedStressRieszPencil j C).comp (affineAngularSlice chart slice)))
  right : Fin 2 → (mixedStressRieszPencil j C (chart (1,0))).ker
  target : Basis κ ℝ (mixedStressRieszPencil j C (chart (1,0))).rangeᗮ
  readings :
    let u := chart (1,0)
    let row := fun k => (target.coord k).toContinuousLinearMap.comp (mixedStressRieszPencil j C u).rangeᗮ.orthogonalProjectionOnto
    let T := fun i => materialShapeTables j metric C D e u (right i) row
    let X := columnsOfRealImag (T 0).1 (T 1).1
    let F := columnsOfRealImag (T 0).2 (T 1).2
    9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧ ∃ a : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i a)

/-- Source law on a single fiber at its continued Gaussian center. -/
def NativeFiberSampling {Raw Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
    (μ : Measure Z) (R : Raw × Z → ℝ) (p : Raw) (b : Z) (G : Set (Raw × Z)) (support : Set Z)
    (a₀ C : ℝ) (n : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ a₀ →
    MapsTo (fun v : Z => (p,b + a • v)) support G ∧
    ∀ L : Set Z, MeasurableSet L → L ⊆ support → ∀ (w : Z → ℝ≥0∞) (D : NNReal),
      (w ≤ᵐ[μ.restrict L] fun _ => (D : ℝ≥0∞)) →
      let ν := (μ.restrict L).withDensity w
      let f := fun v : Z => R (p,b + a • v)
      AEMeasurable f ν ∧ ν.map f ≤ ((D : ℝ≥0∞) * ENNReal.ofReal (C/a)) • volume ∧
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
          ν {v | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ, |(j:ℝ) * f v - (i:ℝ)| < ε / (j:ℝ)^2} ≤
            (D : ℝ≥0∞) * ENNReal.ofReal (C/a) * ENNReal.ofReal (4*(2*(n:ℝ)+3)*ε)

/-- Coordinate and measure fields for a nominated native ordinary chart. -/
structure NativeMarkedCell (r : ℕ) (A P V S N ι : Type*) [NormedAddCommGroup A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] where
  d : ℕ
  inverse : P → NativeMarkSource r d
  angle : (A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))) × NativeMarkSource r d → P
  sectionPoint : (A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))) → NativeMarkSource r d
  guard : Set ((A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))) × NativeMarkSource r d)
  angleDomain : Set P
  right : (A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))) × NativeMarkSource r d → Fin 2 → StrongDual ℝ V
  left : (A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))) × NativeMarkSource r d → Fin 2 → S
  hessian : (A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))) × NativeMarkSource r d → Matrix ι ι ℂ
  surd : ℚ
  scale : ℝ
  constant : ℝ
  cutoff : ℕ

local notation "Raw" => A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))

/-- The actual two kernel frames, Hessian and angular map are smooth
on this cell's original joint material and angular guard. -/
def NativeMarkedCell.smoothOnGuard {r : ℕ} (c : NativeMarkedCell r A P V S N ι) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (fun w => c.right w i) c.guard) ∧
  (∀ i, ContDiffOn ℝ ∞ (fun w => c.left w i) c.guard) ∧
  ContDiffOn ℝ ∞ c.hessian c.guard ∧ ContDiffOn ℝ ∞ c.angle c.guard

/-- The measure estimate and the Gaussian correction evaluate the very
same continued point and same two physical frames in this cell. -/
def NativeMarkedCell.works {r : ℕ} (c : NativeMarkedCell r A P V S N ι)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ V)
    {C₀ : Shape} {D₀ : Jet} (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    (μ : Measure (NativeMarkSource r c.d)) (L : Set (NativeMarkSource r c.d)) (v : Raw) : Prop :=
  let w := (v,c.sectionPoint v)
  let ξ := fun t => s.chart (1,c.angle t)
  let rate := fun t : Raw × NativeMarkSource r c.d =>
    nativePhysicalRatio j metric e t.1.2.1 t.1.2.2 (ξ t) (c.right t) (c.left t) (c.hessian t)
  let T := nativePhysicalPair j metric e v.2.1 v.2.2 (ξ w) (c.right w) (c.left w)
  w ∈ c.guard ∧ ContDiffAt ℝ ∞ c.sectionPoint v ∧ c.inverse (c.angle w) = c.sectionPoint v ∧
    finrank ℝ (mixedStressPencil j v.2.1 (ξ w)).ker = 2 ∧ rankQKernelGraph C₀ v.2.1 s.stress ∈ v.2.1.ker ∧
    0 < s.sign * mixedStressCovector j (ξ w) (ξ w) (rankQKernelGraph C₀ v.2.1 s.stress) ∧
    rate w = quadraticSurd c.surd ∧ (∀ i, mixedStressPencil j v.2.1 (ξ w) (c.right w i) = 0) ∧
    (∀ i, c.left w i ∈ v.2.1.ker ∧ ∀ y, mixedStressCovector j (ξ w) y (c.left w i) = 0) ∧
    OpenedScalarCorrection e (ξ w) (c.hessian w) T.1 T.2 ∧
    ContDiffAt ℝ ∞ c.angle w ∧
    (∀ t ∈ c.guard, NativePhysicalSampleAt j metric e t.1.2.1 t.1.2.2 (ξ t) (c.right t) (c.left t) (c.hessian t) ∧ ContDiffAt ℝ ∞ rate t) ∧
    (∀ t ∈ c.guard, c.angle t ∈ c.angleDomain ∧ c.inverse (c.angle t) = t.2 ∧
      ∀ y ∈ c.angleDomain, (finrank ℝ (mixedStressPencil j t.1.2.1 (s.chart (1,y))).ker = 2 ∧ c.inverse y = t.2) ↔ c.angle t = y) ∧
    NativeFiberSampling μ rate v (c.sectionPoint v) c.guard L c.scale c.constant c.cutoff

section CompactSections

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

local notation "CellRaw" => A × (Shape × (W →L[ℝ] Shape))

/-- The sections determined by the actual row and chart angle have one norm bound
on a compact part of the purchased guard. -/
theorem NativeMarkedCell.exists_uniform_mixedStressRangeSection_bound {r : ℕ}
    (c : NativeMarkedCell r A P W S N ι) (j : S ≃ₗ[ℝ] SymmetricSquare W)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ W)
    {C₀ : Shape} {D₀ : W →L[ℝ] Shape} (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    {μ : Measure (NativeMarkSource r c.d)} {L : Set (NativeMarkSource r c.d)} {v : CellRaw}
    (works : c.works j metric e s μ L v) (smooth : c.smoothOnGuard)
    {B : Set (CellRaw × NativeMarkSource r c.d)} (compact : IsCompact B) (inside : B ⊆ c.guard)
    (onto : ∀ t ∈ B, Function.Surjective t.1.2.1) :
    ∃ price : ℝ, 0 < price ∧ ∀ t ∈ B,
      ContinuousLinearMap.opNorm (E := StrongDual ℝ (t.1.2.1).ker) (F := StrongDual ℝ W)
        (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j t.1.2.1 (s.chart (1,c.angle t))) ≤ price := by
  have row : Continuous (fun t : CellRaw × NativeMarkSource r c.d => t.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have angle : ContinuousOn c.angle B := smooth.2.2.2.continuousOn.mono inside
  have freq : ContinuousOn (fun t => s.chart (1,c.angle t)) B :=
    s.chart.continuous.comp_continuousOn (continuousOn_const.prodMk angle)
  apply CriticalEmbedding.SignedPencils.P04.exists_uniform_mixedStressRangeSection_bound (k := 2)
    compact j (fun t => t.1.2.1) (fun t => s.chart (1,c.angle t)) row.continuousOn freq onto
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,incidence,_⟩ := works
  intro t ht
  obtain ⟨domain, _, read⟩ := incidence t (inside ht)
  exact ((read (c.angle t) domain).mpr rfl).1

/-- On a compact part of the purchased guard, every actual angle has a section
of its own mixed pencil with the same norm bound. -/
theorem NativeMarkedCell.exists_uniform_mixedStressPencil_section {r : ℕ}
    (c : NativeMarkedCell r A P W S N ι) (j : S ≃ₗ[ℝ] SymmetricSquare W)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ W)
    {C₀ : Shape} {D₀ : W →L[ℝ] Shape} (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    {μ : Measure (NativeMarkSource r c.d)} {L : Set (NativeMarkSource r c.d)} {v : CellRaw}
    (works : c.works j metric e s μ L v) (smooth : c.smoothOnGuard)
    {B : Set (CellRaw × NativeMarkSource r c.d)} (compact : IsCompact B) (inside : B ⊆ c.guard)
    (onto : ∀ t ∈ B, Function.Surjective t.1.2.1) :
    ∃ price : ℝ, 0 < price ∧ ∃ T : (t : CellRaw × NativeMarkSource r c.d) →
        StrongDual ℝ (t.1.2.1).ker →L[ℝ] StrongDual ℝ W,
      ∀ t ∈ B, (∀ f ∈ (mixedStressPencil j t.1.2.1 (s.chart (1,c.angle t))).range,
        mixedStressPencil j t.1.2.1 (s.chart (1,c.angle t)) (T t f) = f) ∧
        ContinuousLinearMap.opNorm (E := StrongDual ℝ (t.1.2.1).ker) (F := StrongDual ℝ W)
          (σ₁₂ := RingHom.id ℝ) (T t) ≤ price := by
  obtain ⟨price, hp, bound⟩ := c.exists_uniform_mixedStressRangeSection_bound
    j metric e s works smooth compact inside onto
  exact ⟨price, hp, fun t => mixedStressRangeSection j t.1.2.1 (s.chart (1,c.angle t)),
    fun t ht => ⟨apply_mixedStressRangeSection j t.1.2.1 (s.chart (1,c.angle t)), bound t ht⟩⟩

/-- One price controls the fixed sections on the closed tube over compact material
parameters and compact source support, including the continued center at scale zero. -/
theorem NativeMarkedCell.exists_uniform_mixedStressRangeSection_bound_on_tube {r : ℕ}
    (c : NativeMarkedCell r A P W S N ι) (j : S ≃ₗ[ℝ] SymmetricSquare W)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ W)
    {C₀ : Shape} {D₀ : W →L[ℝ] Shape} (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    {μ : Measure (NativeMarkSource r c.d)} {L : Set (NativeMarkSource r c.d)} {H : Set CellRaw}
    (hH : IsCompact H) (hL : IsCompact L) (works : ∀ v ∈ H, c.works j metric e s μ L v)
    (smooth : c.smoothOnGuard) (onto : ∀ v ∈ H, Function.Surjective v.2.1)
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 c.scale) :
    ∃ price : ℝ, 0 < price ∧ ∀ v ∈ H, ∀ a ∈ Icc (0 : ℝ) ρ, ∀ t ∈ L,
      ContinuousLinearMap.opNorm (E := StrongDual ℝ (v.2.1).ker) (F := StrongDual ℝ W)
        (σ₁₂ := RingHom.id ℝ)
        (mixedStressRangeSection j v.2.1 (s.chart (1,c.angle (v,c.sectionPoint v + a • t)))) ≤ price := by
  by_cases nonempty : H.Nonempty
  · obtain ⟨v₀, hv₀⟩ := nonempty
    let D := H ×ˢ (Icc (0 : ℝ) ρ ×ˢ L)
    let tube (p : CellRaw × (ℝ × NativeMarkSource r c.d)) :=
      (p.1, c.sectionPoint p.1 + p.2.1 • p.2.2)
    have compact : IsCompact D := hH.prod (isCompact_Icc.prod hL)
    have center : ContinuousOn c.sectionPoint H :=
      fun v hv => (works v hv).2.1.continuousAt.continuousWithinAt
    have center' : ContinuousOn (fun p : CellRaw × (ℝ × NativeMarkSource r c.d) =>
        c.sectionPoint p.1) D :=
      center.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have cont : ContinuousOn tube D := continuous_fst.continuousOn.prodMk
      (center'.add (((continuous_fst.comp continuous_snd).smul
        (continuous_snd.comp continuous_snd)).continuousOn))
    have guard : MapsTo tube D c.guard := by
      rintro ⟨v,a,t⟩ ⟨hv,ha,ht⟩
      change (v,c.sectionPoint v + a • t) ∈ c.guard
      change a ∈ Icc (0 : ℝ) ρ at ha
      rcases eq_or_lt_of_le ha.1 with hzero | hpos
      · subst a
        simpa only [zero_smul, add_zero] using (works v hv).1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := works v hv
        exact (fiber a hpos (ha.2.trans hρ.2)).1 ht
    have inside : tube '' D ⊆ c.guard := by
      rintro _ ⟨p,hp,rfl⟩
      exact guard hp
    have row : ∀ p ∈ tube '' D, Function.Surjective p.1.2.1 := by
      rintro _ ⟨p,hp,rfl⟩
      exact onto p.1 hp.1
    obtain ⟨price,hp,bound⟩ := c.exists_uniform_mixedStressRangeSection_bound
      j metric e s (works v₀ hv₀) smooth (compact.image_of_continuousOn cont) inside row
    refine ⟨price,hp,?_⟩
    intro v hv a ha t ht
    exact bound (tube (v,a,t)) ⟨(v,a,t),⟨hv,ha,ht⟩,rfl⟩
  · exact ⟨1,zero_lt_one,fun v hv => (nonempty ⟨v,hv⟩).elim⟩

private theorem nonneg_smul_opNorm_le {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : D →L[ℝ] G) {p a : ℝ} (ha : 0 ≤ a)
    (bound : ContinuousLinearMap.opNorm (E := D) (F := G) (σ₁₂ := RingHom.id ℝ) T ≤ p) :
    ContinuousLinearMap.opNorm (E := D) (F := G) (σ₁₂ := RingHom.id ℝ) (a • T) ≤ a * p := by
  change ‖a • T‖ ≤ a * p
  rw [norm_smul, Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left bound ha

set_option maxHeartbeats 800000 in
private theorem dual_opNorm_le_of_smul_eq {K W : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T U : StrongDual ℝ K →L[ℝ] StrongDual ℝ W) {a price : ℝ}
    (scaled : U = a • T) (ha : 0 ≤ a)
    (bound : ContinuousLinearMap.opNorm (E := StrongDual ℝ K) (F := StrongDual ℝ W)
      (σ₁₂ := RingHom.id ℝ) T ≤ price) :
    ContinuousLinearMap.opNorm (E := StrongDual ℝ K) (F := StrongDual ℝ W)
      (σ₁₂ := RingHom.id ℝ) U ≤ a * price := by
  subst U
  with_unfolding_all
    exact nonneg_smul_opNorm_le (D := StrongDual ℝ K) (G := StrongDual ℝ W)
      (p := price) (a := a) T ha bound

/-- On the same closed tube, multiplying the physical frequency by a radial factor
of at least one divides the bound for its fixed section by that factor. -/
theorem NativeMarkedCell.exists_uniform_radial_mixedStressRangeSection_bound_on_tube {r : ℕ}
    (c : NativeMarkedCell r A P W S N ι) (j : S ≃ₗ[ℝ] SymmetricSquare W)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ W)
    {C₀ : Shape} {D₀ : W →L[ℝ] Shape} (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    {μ : Measure (NativeMarkSource r c.d)} {L : Set (NativeMarkSource r c.d)} {H : Set CellRaw}
    (hH : IsCompact H) (hL : IsCompact L) (works : ∀ v ∈ H, c.works j metric e s μ L v)
    (smooth : c.smoothOnGuard) (onto : ∀ v ∈ H, Function.Surjective v.2.1)
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 c.scale) :
    ∃ price : ℝ, 0 < price ∧ ∀ v ∈ H, ∀ scale ∈ Icc (0 : ℝ) ρ, ∀ t ∈ L,
      ∀ a : ℝ, 1 ≤ a →
        ContinuousLinearMap.opNorm (E := StrongDual ℝ (v.2.1).ker) (F := StrongDual ℝ W)
          (σ₁₂ := RingHom.id ℝ)
          (mixedStressRangeSection j v.2.1 (a • s.chart (1,c.angle (v,c.sectionPoint v + scale • t)))) ≤
            a⁻¹ * price := by
  obtain ⟨price, hp, bound⟩ := c.exists_uniform_mixedStressRangeSection_bound_on_tube
    j metric e s hH hL works smooth onto hρ
  refine ⟨price, hp, ?_⟩
  intro v hv scale hscale t ht a ha
  let ξ : StrongDual ℝ W := s.chart (1,c.angle (v,c.sectionPoint v + scale • t))
  have pos : 0 < a := zero_lt_one.trans_le ha
  exact dual_opNorm_le_of_smul_eq (K := (v.2.1).ker) (W := W) (a := a⁻¹) (price := price)
    (mixedStressRangeSection j v.2.1 ξ) (mixedStressRangeSection j v.2.1 (a • ξ))
    (mixedStressRangeSection_smul j v.2.1 ξ pos.ne') (inv_nonneg.mpr pos.le) (bound v hv scale hscale t ht)

/-- Shrink the material ball of the given cell around its surjective center. A single
price then controls its fixed sections at every original scale and radial frequency. -/
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem NativeMarkedCell.exists_closedBall_radial_mixedStressRangeSection_bound {r : ℕ}
    [FiniteDimensional ℝ A] (c : NativeMarkedCell r A P W S N ι) (j : S ≃ₗ[ℝ] SymmetricSquare W)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ W)
    {C₀ : Shape} {D₀ : W →L[ℝ] Shape} (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    (x : A) {μ : Measure (NativeMarkSource r c.d)} {L : Set (NativeMarkSource r c.d)}
    (hL : IsCompact L) {δ : ℝ} (hδ : 0 < δ)
    (works : ∀ v ∈ Metric.ball (x,(C₀,D₀)) δ, c.works j metric e s μ L v)
    (smooth : c.smoothOnGuard) (hscale : 0 < c.scale) :
    ∃ δ' price : ℝ, 0 < δ' ∧ δ' < δ ∧ 0 < price ∧
      ∀ v ∈ Metric.closedBall (x,(C₀,D₀)) δ', c.works j metric e s μ L v ∧
        Function.Surjective v.2.1 ∧ ∀ scale ∈ Icc (0 : ℝ) c.scale, ∀ t ∈ L, ∀ a : ℝ, 1 ≤ a →
          ContinuousLinearMap.opNorm (E := StrongDual ℝ (v.2.1).ker) (F := StrongDual ℝ W)
            (σ₁₂ := RingHom.id ℝ)
            (mixedStressRangeSection j v.2.1 (a • s.chart (1,c.angle (v,c.sectionPoint v + scale • t)))) ≤
              a⁻¹ * price := by
  letI : PseudoMetricSpace CellRaw := nativeRawPseudoMetric (A := A) (V := W) (S := S) (N := N)
  let o : CellRaw := (x,(C₀,D₀))
  have row : Continuous (fun v : CellRaw => v.2.1) := continuous_fst.comp continuous_snd
  have near : {v : CellRaw | Function.Surjective v.2.1} ∈ 𝓝 o :=
    (row.continuousAt (x := o)).eventually
      (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds s.onto)
  have ball : ∃ ε > 0, Metric.ball o ε ⊆ {v : CellRaw | Function.Surjective v.2.1} := by
    apply (Metric.mem_nhds_iff (x := o) (s := {v : CellRaw | Function.Surjective v.2.1})).mp
    with_unfolding_all exact near
  obtain ⟨ε, hε, rows⟩ := ball
  let δ' := min δ ε / 2
  have pos : 0 < δ' := half_pos (lt_min hδ hε)
  have small : δ' < min δ ε := half_lt_self (lt_min hδ hε)
  have hδ' : δ' < δ := small.trans_le (min_le_left _ _)
  have hε' : δ' < ε := small.trans_le (min_le_right _ _)
  have closedWorks : ∀ v ∈ Metric.closedBall o δ', c.works j metric e s μ L v :=
    fun v hv => works v (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).trans_lt hδ'))
  have onto : ∀ v ∈ Metric.closedBall o δ', Function.Surjective v.2.1 :=
    fun _ hv => rows (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).trans_lt hε'))
  have compact : IsCompact (Metric.closedBall o δ') := by
    letI : NormedAddCommGroup Shape := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedAddCommGroup (W →L[ℝ] Shape) := ContinuousLinearMap.toNormedAddCommGroup
    letI : ProperSpace Shape := FiniteDimensional.proper ℝ Shape
    letI : ProperSpace (W →L[ℝ] Shape) := FiniteDimensional.proper ℝ (W →L[ℝ] Shape)
    letI : ProperSpace (Shape × (W →L[ℝ] Shape)) := prod_properSpace
    letI : ProperSpace CellRaw := prod_properSpace
    exact isCompact_closedBall o δ'
  obtain ⟨price, hp, bound⟩ := c.exists_uniform_radial_mixedStressRangeSection_bound_on_tube
    j metric e s compact hL closedWorks smooth onto (ρ := c.scale) ⟨hscale.le, le_rfl⟩
  exact ⟨δ', price, pos, hδ', hp, fun v hv => ⟨closedWorks v hv, onto v hv, bound v hv⟩⟩

/-- The fixed section at each translated point of the closed tube solves both compatible
Schwartz residuals. One price bounds all seminorms before the point and harmonic are chosen. -/
theorem NativeMarkedCell.exists_uniform_mixedStress_schwartz_section_on_tube {r : ℕ}
    (c : NativeMarkedCell r A P W S N ι) (j : S ≃ₗ[ℝ] SymmetricSquare W)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ W)
    {C₀ : Shape} {D₀ : W →L[ℝ] Shape} (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    {μ : Measure (NativeMarkSource r c.d)} {L : Set (NativeMarkSource r c.d)} {H : Set CellRaw}
    (hH : IsCompact H) (hL : IsCompact L) (works : ∀ v ∈ H, c.works j metric e s μ L v)
    (smooth : c.smoothOnGuard) (onto : ∀ v ∈ H, Function.Surjective v.2.1)
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 c.scale) :
    ∃ price : ℝ, 0 < price ∧ ∀ v ∈ H, ∀ scale ∈ Icc (0 : ℝ) ρ, ∀ t ∈ L,
      let ξ := s.chart (1,c.angle (v,c.sectionPoint v + scale • t))
      let T := mixedStressRangeSection j v.2.1 ξ
      ∀ (m : ℝ), m ≠ 0 → ∀ er ei : SchwartzMap W (StrongDual ℝ (v.2.1).ker),
        (∀ y, er y ∈ (mixedStressPencil j v.2.1 ξ).range) →
        (∀ y, ei y ∈ (mixedStressPencil j v.2.1 ξ).range) →
        let post := SchwartzMap.postcompCLM (𝕜 := ℝ) (E := W) (F := StrongDual ℝ (v.2.1).ker)
          (G := StrongDual ℝ W) (by with_unfolding_all exact T)
        let a := m⁻¹ • post ei
        let b := (-m⁻¹) • post er
        (∀ y, (-m) • mixedStressPencil j v.2.1 ξ (b y) = er y ∧
          m • mixedStressPencil j v.2.1 ξ (a y) = ei y) ∧ ∀ k n : ℕ,
          SchwartzMap.seminorm ℝ k n a ≤ |m|⁻¹ * price * SchwartzMap.seminorm ℝ k n ei ∧
          SchwartzMap.seminorm ℝ k n b ≤ |m|⁻¹ * price * SchwartzMap.seminorm ℝ k n er := by
  obtain ⟨price, hp, bound⟩ := c.exists_uniform_mixedStressRangeSection_bound_on_tube
    j metric e s hH hL works smooth onto hρ
  refine ⟨price, hp, ?_⟩
  intro v hv scale hscale t ht ξ T m hm er ei her hei
  exact mixedStressPencil_schwartz_section_estimates j v.2.1 ξ T
    (apply_mixedStressRangeSection j v.2.1 ξ) (bound v hv scale hscale t ht) hm er ei her hei

/-- The same closed-tube price controls both Schwartz solutions at every radial
frequency, with reciprocal decay in the radius and the harmonic. -/
theorem NativeMarkedCell.exists_uniform_radial_mixedStress_schwartz_section_on_tube {r : ℕ}
    (c : NativeMarkedCell r A P W S N ι) (j : S ≃ₗ[ℝ] SymmetricSquare W)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ W)
    {C₀ : Shape} {D₀ : W →L[ℝ] Shape} (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    {μ : Measure (NativeMarkSource r c.d)} {L : Set (NativeMarkSource r c.d)} {H : Set CellRaw}
    (hH : IsCompact H) (hL : IsCompact L) (works : ∀ v ∈ H, c.works j metric e s μ L v)
    (smooth : c.smoothOnGuard) (onto : ∀ v ∈ H, Function.Surjective v.2.1)
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 c.scale) :
    ∃ price : ℝ, 0 < price ∧ ∀ v ∈ H, ∀ scale ∈ Icc (0 : ℝ) ρ, ∀ t ∈ L,
      ∀ radius : ℝ, 1 ≤ radius →
      let ξ := radius • s.chart (1,c.angle (v,c.sectionPoint v + scale • t))
      let T := mixedStressRangeSection j v.2.1 ξ
      ∀ (m : ℝ), m ≠ 0 → ∀ er ei : SchwartzMap W (StrongDual ℝ (v.2.1).ker),
        (∀ y, er y ∈ (mixedStressPencil j v.2.1 ξ).range) →
        (∀ y, ei y ∈ (mixedStressPencil j v.2.1 ξ).range) →
        let post := SchwartzMap.postcompCLM (𝕜 := ℝ) (E := W) (F := StrongDual ℝ (v.2.1).ker)
          (G := StrongDual ℝ W) (by with_unfolding_all exact T)
        let a := m⁻¹ • post ei
        let b := (-m⁻¹) • post er
        (∀ y, (-m) • mixedStressPencil j v.2.1 ξ (b y) = er y ∧
          m • mixedStressPencil j v.2.1 ξ (a y) = ei y) ∧ ∀ k n : ℕ,
          SchwartzMap.seminorm ℝ k n a ≤ |m|⁻¹ * (radius⁻¹ * price) * SchwartzMap.seminorm ℝ k n ei ∧
          SchwartzMap.seminorm ℝ k n b ≤ |m|⁻¹ * (radius⁻¹ * price) * SchwartzMap.seminorm ℝ k n er := by
  obtain ⟨price, hp, bound⟩ := c.exists_uniform_radial_mixedStressRangeSection_bound_on_tube
    j metric e s hH hL works smooth onto hρ
  refine ⟨price, hp, ?_⟩
  intro v hv scale hscale t ht radius hradius ξ T m hm er ei her hei
  exact mixedStressPencil_schwartz_section_estimates j v.2.1 ξ T
    (apply_mixedStressRangeSection j v.2.1 ξ) (bound v hv scale hscale t ht radius hradius) hm er ei her hei

end CompactSections

theorem exists_smooth_native_marked_cell {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (C₀ : Shape) (D₀ : Jet) (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (x : A) (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ d, (μ d).IsAddHaarMeasure)
    (L : ∀ d, Set (NativeMarkSource r d)) (hL : ∀ d, IsCompact (L d)) :
    ∃ c : NativeMarkedCell r A P V S N ι, 0 < c.scale ∧ 0 < c.constant ∧ IsOpen c.guard ∧ c.smoothOnGuard ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Metric.ball (x,(C₀,D₀)) δ, c.works j metric e s (μ c.d) (L c.d) v := by
  letI : PseudoMetricSpace Raw := nativeRawPseudoMetric (A := A) (V := V) (S := S) (N := N)
  obtain ⟨d,Φ,Ψ,z₀,U,W,E,ψ,q,_,_,hU,_,hW,_,_,_,_,hψ,_,hpts,h⟩ :=
    exists_smooth_native_full_jet_gaussian_sampling hr j metric hm e C₀ D₀ s.onto hdim s.chart s.slice s.stress s.sign
      s.positive s.corank s.normal (s.right 0) (s.right 1) s.target s.readings g x base hbase
  let o : Raw := (x,(C₀,D₀))
  obtain ⟨b,Q,H,z,G,ρ,hρ,hG,_,hsub,hz,hsample,hbSmooth,hQSmooth,hHSmooth,hH,hmarks⟩ := h (μ d) (haar d)
  obtain ⟨Op,Wb,a₀,C,n,ho,hp,hw,hb,ha,hC,hs⟩ := hH (L d) (hL d)
  let c : NativeMarkedCell r A P V S N ι := ⟨d,Ψ,ψ,z,G,E,b,Q,H,q,a₀,C,n⟩
  have marks (v : Raw) (hv : v ∈ Metric.ball o ρ) :=
    hmarks v.1 (le_of_lt ((lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hv)) :
      dist v.1 x < ρ)) v.2.1 (by
        have hh := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (Metric.mem_ball.mp hv)
        simpa only [dist_eq_norm] using hh.le) v.2.2 (by
        have near : dist v.2.2 D₀ < ρ :=
          lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (Metric.mem_ball.mp hv)
        with_unfolding_all
          calc
            ‖v.2.2-D₀‖ = dist v.2.2 D₀ :=
              (@dist_eq_norm (V →L[ℝ] S →L[ℝ] N) ContinuousLinearMap.toSeminormedAddCommGroup v.2.2 D₀).symm
            _ ≤ ρ := near.le)
  have hreg := (marks o (Metric.mem_ball_self hρ)).2.1
  have hnb : ∀ᶠ v : Raw in 𝓝 o, v ∈ Metric.ball o ρ ∧ v ∈ Op ∧ z v ∈ Wb := by
    have center : z o ∈ Wb := by rw [hz]; exact hb
    filter_upwards [Metric.ball_mem_nhds o hρ, ho.mem_nhds hp,
      hreg.continuousAt.eventually (hw.mem_nhds center)] with v hv hop hzv
    exact ⟨hv,hop,hzv⟩
  let good : Set Raw := {v | v ∈ Metric.ball o ρ ∧ v ∈ Op ∧ z v ∈ Wb}
  have ball : ∃ δ > 0, Metric.ball o δ ⊆ good := by
    apply (Metric.mem_nhds_iff (x := o) (s := good)).mp
    with_unfolding_all exact hnb
  obtain ⟨δ,hδ,hball⟩ := ball
  have hsmooth : c.smoothOnGuard := ⟨hbSmooth,hQSmooth,hHSmooth,hψ.mono hsub⟩
  refine ⟨c,ha,hC,hG,hsmooth,δ,hδ,?_⟩
  intro v hv
  obtain ⟨hρv,hop,hzv⟩ := hball hv
  obtain ⟨hGv,hsm,hinv,h₂,hker,hpos,hq,hb,hQ,hGauss⟩ := marks v hρv
  exact ⟨hGv,hsm,hinv,h₂,hker,hpos,hq,hb,hQ,hGauss,hψ.contDiffAt ((hU.prod hW).mem_nhds (hsub hGv)),hsample,fun t ht => hpts t.1 (hsub ht).1 t.2 (hsub ht).2,hs v hop (z v) hzv⟩

/-- The original cell statement is the projection of the same smooth
cell, with all source and measure fields unchanged. -/
theorem exists_native_marked_cell {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (C₀ : Shape) (D₀ : Jet) (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (x : A) (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ d, (μ d).IsAddHaarMeasure)
    (L : ∀ d, Set (NativeMarkSource r d)) (hL : ∀ d, IsCompact (L d)) :
    ∃ c : NativeMarkedCell r A P V S N ι, 0 < c.scale ∧ 0 < c.constant ∧ IsOpen c.guard ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Metric.ball (x,(C₀,D₀)) δ, c.works j metric e s (μ c.d) (L c.d) v := by
  obtain ⟨c,hscale,hconstant,hguard,_,δ,hδ,hworks⟩ :=
    exists_smooth_native_marked_cell hr j metric hm e hdim C₀ D₀ s g x base hbase μ haar L hL
  exact ⟨c,hscale,hconstant,hguard,δ,hδ,hworks⟩

theorem positive_floor_on_finset {T : Type*} (f : T → ℝ) (hf : ∀ t, 0 < f t) (s : Finset T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ s, δ ≤ f t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert t s _ ih =>
    obtain ⟨δ,hδ,hs⟩ := ih
    refine ⟨min δ (f t),lt_min hδ (hf t),?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs y hy)

/-- A finite open cover of the compact material marks and one positive
closed tolerance for the material coordinate and both operator norms.
Each nominated source retains its measure, support and Gaussian Hessian.
The same tolerance is also a lower bound on the scale cap of every Haar source. -/
theorem compact_smooth_native_full_jet_gaussian_sampling {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (B : Set A) (hB : IsCompact B) (C₀ : A → Shape) (D₀ : A → Jet)
    (hC : ContinuousOn C₀ B) (hD : ContinuousOn D₀ B)
    {P₁ K₁ : B → Type*} [∀ x, NormedAddCommGroup (P₁ x)] [∀ x, NormedSpace ℝ (P₁ x)] [∀ x, FiniteDimensional ℝ (P₁ x)]
    [∀ x, NormedAddCommGroup (K₁ x)] [∀ x, NormedSpace ℝ (K₁ x)] [∀ x, FiniteDimensional ℝ (K₁ x)]
    (s : ∀ x : B, NativeCubicCenter r j metric e (C₀ x) (D₀ x) (P₁ x) (K₁ x) κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : B → ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : B → ∀ d, Set (NativeMarkSource r d)) (hL : ∀ x d, IsCompact (L x d)) :
    ∃ centers : Finset B, ∃ c : (i : centers) → NativeMarkedCell r A (P₁ i.val) V S N ι,
    ∃ U : centers → Set B, ∃ ρ : ℝ, 0 < ρ ∧ (∀ z : B, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
      (c i).smoothOnGuard ∧ ∀ z ∈ U i, ∀ p : A, dist p (z:A) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ → ∀ D : Jet, ‖D-D₀ z‖ ≤ ρ →
        (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) (p,(C,D)) := by
  classical
  letI : PseudoMetricSpace Raw := nativeRawPseudoMetric (A := A) (V := V) (S := S) (N := N)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  choose c hc hconst hguard hsmooth δ hδ hwork using fun x : B =>
    exists_smooth_native_marked_cell hr j metric hm e hdim (C₀ x) (D₀ x) (s x) g x.val base hbase (μ x) (haar x) (L x) (hL x)
  let nom := fun x : B => ((x:A),(C₀ x,D₀ x))
  have hnom : Continuous nom := continuous_subtype_val.prodMk
    ((continuousOn_iff_continuous_restrict.mp hC).prodMk (continuousOn_iff_continuous_restrict.mp hD))
  let W := fun x : B => nom ⁻¹' Metric.ball (nom x) (δ x/2)
  have hopen (x : B) : IsOpen (W x) := Metric.isOpen_ball.preimage hnom
  have hx (x : B) : x ∈ W x := Metric.mem_ball_self (half_pos (hδ x))
  have hall : (univ : Set B) ⊆ ⋃ x : B, W x := fun x _ => mem_iUnion.mpr ⟨x,hx x⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover W hopen hall
  let f := fun x : B => min (δ x/2) (c x).scale
  obtain ⟨ρ,hρ,hfloor⟩ := positive_floor_on_finset f (fun x => lt_min (half_pos (hδ x)) (hc x)) t
  refine ⟨t,(fun i => c i.val),(fun i => W i.val),ρ,hρ,?_,?_⟩
  · intro z
    obtain ⟨x,h⟩ := mem_iUnion.mp (ht (mem_univ z))
    obtain ⟨hxt,hw⟩ := mem_iUnion.mp h
    exact ⟨⟨x,hxt⟩,hw⟩
  · intro i
    have hi := hfloor i.val i.property
    refine ⟨hopen _,hx _,hi.trans (min_le_right _ _),hconst _,hguard _,hsmooth _,?_⟩
    intro z hz p hp C hC' D hD'
    apply hwork i.val
    apply Metric.mem_ball.mpr
    have hdist : dist (p,(C,D)) (nom z) ≤ ρ := by
      change max (dist p (z:A)) (max (dist C (C₀ z)) (dist D (D₀ z))) ≤ ρ
      have jetDist : dist D (D₀ z) ≤ ρ := by
        with_unfolding_all
          calc
            dist D (D₀ z) = ‖D-D₀ z‖ :=
              @dist_eq_norm (V →L[ℝ] S →L[ℝ] N) ContinuousLinearMap.toSeminormedAddCommGroup D (D₀ z)
            _ ≤ ρ := hD'
      exact max_le hp (max_le (by simpa only [dist_eq_norm] using hC') jetDist)
    have hz' : dist (nom z) (nom i.val) < δ i.val / 2 := Metric.mem_ball.mp hz
    have hsmall : ρ ≤ δ i.val / 2 := hi.trans (min_le_left _ _)
    exact (dist_triangle (p,(C,D)) (nom z) (nom i.val)).trans_lt (by linarith)

section RadialCover

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {W Y : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace Y] [ChartedSpace W Y] [IsManifold 𝓘(ℝ,W) ∞ Y]

local notation "JetW" => W →L[ℝ] Shape

/-- Select the finite material cover after shrinking each original smooth cell to a
ball with surjective rows and a bound for its fixed sections. One price covers all
selected cells at their full sampling scales and at every radial frequency. -/
theorem compact_smooth_native_full_jet_gaussian_sampling_with_radial_section_bound [FiniteDimensional ℝ A]
    {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare W) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ W) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ W)
    (B : Set A) (hB : IsCompact B) (C₀ : A → Shape) (D₀ : A → JetW)
    (hC : ContinuousOn C₀ B) (hD : ContinuousOn D₀ B)
    {P₁ K₁ : B → Type*} [∀ x, NormedAddCommGroup (P₁ x)] [∀ x, NormedSpace ℝ (P₁ x)] [∀ x, FiniteDimensional ℝ (P₁ x)]
    [∀ x, NormedAddCommGroup (K₁ x)] [∀ x, NormedSpace ℝ (K₁ x)] [∀ x, FiniteDimensional ℝ (K₁ x)]
    (s : ∀ x : B, NativeCubicCenter r j metric e (C₀ x) (D₀ x) (P₁ x) (K₁ x) κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,W) ∞ W (TangentSpace 𝓘(ℝ,W) : Y → Type _))
    (base : A → Y) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,W) ∞ base)
    (μ : B → ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : B → ∀ d, Set (NativeMarkSource r d)) (hL : ∀ x d, IsCompact (L x d)) :
    ∃ centers : Finset B, ∃ c : (i : centers) → NativeMarkedCell r A (P₁ i.val) W S N ι,
    ∃ U : centers → Set B, ∃ ρ price : ℝ, 0 < ρ ∧ 0 < price ∧ (∀ z : B, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
      (c i).smoothOnGuard ∧ ∀ z ∈ U i, ∀ p : A, dist p (z:A) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ →
        ∀ D : JetW, ‖D-D₀ z‖ ≤ ρ →
        let v := (p,(C,D))
        (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) v ∧ Function.Surjective C ∧
          ∀ scale ∈ Icc (0 : ℝ) (c i).scale, ∀ t ∈ L i.val (c i).d, ∀ a : ℝ, 1 ≤ a →
            ContinuousLinearMap.opNorm (E := StrongDual ℝ C.ker) (F := StrongDual ℝ W) (σ₁₂ := RingHom.id ℝ)
              (mixedStressRangeSection j C (a • (s i.val).chart (1,(c i).angle (v,(c i).sectionPoint v + scale • t)))) ≤
                a⁻¹ * price := by
  classical
  letI : PseudoMetricSpace (A × (Shape × JetW)) :=
    nativeRawPseudoMetric (A := A) (V := W) (S := S) (N := N)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  choose cell hscale hconst hguard hsmooth δ hδ hworks using fun x : B =>
    exists_smooth_native_marked_cell hr j metric hm e hdim (C₀ x) (D₀ x) (s x) g x.val base hbase (μ x) (haar x) (L x) (hL x)
  choose rad fee hrad _shrink hfee closed using fun x : B =>
    (cell x).exists_closedBall_radial_mixedStressRangeSection_bound j metric e (s x) x.val
      (hL x (cell x).d) (hδ x) (hworks x) (hsmooth x) (hscale x)
  let nom := fun x : B => ((x:A),(C₀ x,D₀ x))
  have cont : Continuous nom := continuous_subtype_val.prodMk
    ((continuousOn_iff_continuous_restrict.mp hC).prodMk (continuousOn_iff_continuous_restrict.mp hD))
  let U := fun x : B => nom ⁻¹' Metric.ball (nom x) (rad x/2)
  have opened (x : B) : IsOpen (U x) := Metric.isOpen_ball.preimage cont
  have center (x : B) : x ∈ U x := Metric.mem_ball_self (half_pos (hrad x))
  have cover : (univ : Set B) ⊆ ⋃ x : B, U x := fun x _ => mem_iUnion.mpr ⟨x,center x⟩
  obtain ⟨centers, finiteCover⟩ := isCompact_univ.elim_finite_subcover U opened cover
  obtain ⟨ρ, hρ, floor⟩ := positive_floor_on_finset (fun x => min (rad x/2) (cell x).scale)
    (fun x => lt_min (half_pos (hrad x)) (hscale x)) centers
  let price : ℝ := max 1 (centers.sum fee)
  have fee_le (i : centers) : fee i.val ≤ price :=
    (show fee i.val ≤ centers.sum fee from Finset.single_le_sum (fun x _ => (hfee x).le) i.property).trans
      (le_max_right _ _)
  refine ⟨centers,(fun i => cell i.val),(fun i => U i.val),ρ,price,hρ,zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro z
    obtain ⟨x,hx⟩ := mem_iUnion.mp (finiteCover (mem_univ z))
    obtain ⟨hi,hz⟩ := mem_iUnion.mp hx
    exact ⟨⟨x,hi⟩,hz⟩
  · intro i
    have hi := floor i.val i.property
    refine ⟨opened _,center _,hi.trans (min_le_right _ _),hconst _,hguard _,hsmooth _,?_⟩
    intro z hz p hp C hC' D hD' v
    have distToMark : dist v (nom z) ≤ ρ := by
      change max (dist p (z:A)) (max (dist C (C₀ z)) (dist D (D₀ z))) ≤ ρ
      have jetDist : dist D (D₀ z) ≤ ρ := by
        with_unfolding_all
          calc
            dist D (D₀ z) = ‖D-D₀ z‖ :=
              @dist_eq_norm (W →L[ℝ] S →L[ℝ] N) ContinuousLinearMap.toSeminormedAddCommGroup D (D₀ z)
            _ ≤ ρ := hD'
      exact max_le hp (max_le (by simpa only [dist_eq_norm] using hC') jetDist)
    have distToCenter : dist (nom z) (nom i.val) < rad i.val/2 := Metric.mem_ball.mp hz
    have small : ρ ≤ rad i.val/2 := hi.trans (min_le_left _ _)
    have inside : v ∈ Metric.closedBall (nom i.val) (rad i.val) := Metric.mem_closedBall.mpr
      ((dist_triangle v (nom z) (nom i.val)).trans (by linarith only [distToMark,distToCenter,small]))
    obtain ⟨works,onto,bound⟩ := closed i.val v inside
    refine ⟨works,onto,?_⟩
    intro scale hscale' t ht a ha
    exact (bound scale hscale' t ht a ha).trans
      (mul_le_mul_of_nonneg_left (fee_le i) (inv_nonneg.mpr (zero_le_one.trans ha)))

end RadialCover

/-- Forgetting the smoothness field retains precisely the nominated
finite family and its common material and operator tolerances. -/
theorem compact_native_full_jet_gaussian_sampling {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (B : Set A) (hB : IsCompact B) (C₀ : A → Shape) (D₀ : A → Jet)
    (hC : ContinuousOn C₀ B) (hD : ContinuousOn D₀ B)
    {P₁ K₁ : B → Type*} [∀ x, NormedAddCommGroup (P₁ x)] [∀ x, NormedSpace ℝ (P₁ x)] [∀ x, FiniteDimensional ℝ (P₁ x)]
    [∀ x, NormedAddCommGroup (K₁ x)] [∀ x, NormedSpace ℝ (K₁ x)] [∀ x, FiniteDimensional ℝ (K₁ x)]
    (s : ∀ x : B, NativeCubicCenter r j metric e (C₀ x) (D₀ x) (P₁ x) (K₁ x) κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : B → ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : B → ∀ d, Set (NativeMarkSource r d)) (hL : ∀ x d, IsCompact (L x d)) :
    ∃ centers : Finset B, ∃ c : (i : centers) → NativeMarkedCell r A (P₁ i.val) V S N ι,
    ∃ U : centers → Set B, ∃ ρ : ℝ, 0 < ρ ∧ (∀ z : B, ∃ i, z ∈ U i) ∧
      ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
      ∀ z ∈ U i, ∀ p : A, dist p (z:A) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ → ∀ D : Jet, ‖D-D₀ z‖ ≤ ρ →
        (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) (p,(C,D)) := by
  obtain ⟨centers,c,U,ρ,hρ,hcover,hcell⟩ :=
    compact_smooth_native_full_jet_gaussian_sampling hr j metric hm e hdim B hB C₀ D₀ hC hD
      s g base hbase μ haar L hL
  refine ⟨centers,c,U,ρ,hρ,hcover,?_⟩
  intro i
  obtain ⟨hU,hi,hscale,hconstant,hguard,_,hworks⟩ := hcell i
  exact ⟨hU,hi,hscale,hconstant,hguard,hworks⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_native_marked_cell
#print axioms CriticalEmbedding.SignedPencils.P04.compact_native_full_jet_gaussian_sampling

#print axioms CriticalEmbedding.SignedPencils.P04.exists_smooth_native_marked_cell
#print axioms CriticalEmbedding.SignedPencils.P04.compact_smooth_native_full_jet_gaussian_sampling
#print axioms CriticalEmbedding.SignedPencils.P04.NativeMarkedCell.exists_uniform_mixedStressPencil_section
#print axioms CriticalEmbedding.SignedPencils.P04.NativeMarkedCell.exists_uniform_mixedStress_schwartz_section_on_tube
#print axioms CriticalEmbedding.SignedPencils.P04.NativeMarkedCell.exists_uniform_radial_mixedStressRangeSection_bound_on_tube
#print axioms CriticalEmbedding.SignedPencils.P04.NativeMarkedCell.exists_uniform_radial_mixedStress_schwartz_section_on_tube
#print axioms CriticalEmbedding.SignedPencils.P04.NativeMarkedCell.exists_closedBall_radial_mixedStressRangeSection_bound
#print axioms CriticalEmbedding.SignedPencils.P04.compact_smooth_native_full_jet_gaussian_sampling_with_radial_section_bound
