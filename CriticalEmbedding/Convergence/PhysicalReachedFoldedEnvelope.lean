import CriticalEmbedding.Convergence.PhysicalReachedPositiveLift
import CriticalEmbedding.Convergence.PhysicalFoldedCellSeeds

/-! Pay both quadratures of an actual folded word on its own material
domain. The fee is selected before the site, and the entire positive
bound is independent of the zeroth-order divided Hessian. -/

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


/-- The selected lower fields pay the actual folded word in its source chart,
before a determinant or an inverse on that word is considered. -/
theorem _root_.CriticalEmbedding.Convergence.MixedWordNativeSource.folded_input
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {L : MixedPhysicalSite Key «ι» n M}
    {«D» : MixedIntegerWord Key «ι» S F n q} {U V Z : MixedPhysicalWeight Key n M}
    {grade : Fin 3} {N : ℕ} {mask : X → ℝ}
    (native : MixedWordNativeSource tensor «D» L U V Z grade N mask)
    (op : IsOpen «D».domain) (inside : «D».domain ⊆ (L.chart «D».source).target)
    (sample : «D».samples ⊆ «D».domain) (small : L.amplitude^«D».exponent ≤ 1) :
    let W := «D».withFoldedSource tensor L U V Z grade mask
    IntegerReturnInput «D».domain «D».samples «D».outerBody (Real.sqrt (L.amplitude^«D».exponent)) N «D».seed W.forcing := by
  intro W
  let e := L.chart «D».source
  let ell : {a : ℝ // 0 < a} := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  let T := (e : M → X) ∘ (e.symm : X → M)
  obtain ⟨regular,maps,identityJet⟩ := sameChart_seed_transition e «D».domain inside
  have image : T '' «D».samples = «D».samples := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [show T y = y from (identityJet y (sample hy)).1]
      exact hy
    · intro hx
      exact ⟨x,hx,(identityJet x (sample hx)).1⟩
  have tr (x : X) (hx : x ∈ «D».samples) (k : ℕ) (h₁ : 1 ≤ k) (_ : k ≤ N+1) :
      ‖iteratedFDeriv ℝ k T x‖ ≤ (1:ℝ)^k := by
    exact (identityJet x (sample hx)).2 k h₁
  obtain ⟨cut,off,first,second,third,seed⟩ := native.bounds
  let ku := U.carriers (L.phase «D».source) (L.wavelength «D».source)
  let kv := V.carriers (L.phase «D».source) (L.wavelength «D».source)
  let kz := Z.carriers (L.phase «D».source) (L.wavelength «D».source)
  have one : (ell:ℝ) ≤ 1 := by simpa only [ell,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have raw := quarticFoldedSourceRows_input tensor ku kv kz e e «D».label grade mask N ell one
    «D».domain «D».domain «D».samples «D».outerBody op op sample native.first native.second native.third 1 native.cutoffPrice
    zero_le_one cut off regular maps tr
  have rows := raw (by
      change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) native.first
      rw [image]; exact first)
    (fun h ↦ by
      change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) native.second
      rw [image]; exact second h)
    (fun h ↦ by
      change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) native.third
      rw [image]; exact third h)
  exact ⟨rows.1,rows.2.1,rows.2.2.1,fun k hk x hx ↦
    ⟨(rows.2.2.2 k hk x hx).1.trans seed,(rows.2.2.2 k hk x hx).2.trans seed⟩⟩

#print axioms CriticalEmbedding.Convergence.MixedWordNativeSource.folded_input

/-- Evaluating the original row metric through a Riesz reconstruction only
changes the covector by its moving kernel component. This identity holds at
each physical point for any covector of the selected material. -/
private theorem material_normal_position_eq
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (μ : ℝ) (G : X → Y)
    (frame : X → CriticalEmbedding.E q →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q) (x : X)
    (surj : Function.Surjective (physicalMaterialShapeRow tensor μ G frame strength x))
    (σ : StrongDual ℝ S) :
    let B := physicalMaterialShapeRow tensor μ G frame strength x
    let P := metricKernelProjection met B
    frame x (strength x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
      ((-1/2 : ℝ) • metricRowCoefficient met B σ))) =
      normalSynthesisMap tensor μ G frame strength x ((-1/2 : ℝ) • (σ-σ.comp P)) := by
  intro B P
  let h := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let R := metricRowRightInverse h B
  have own (w : CriticalEmbedding.E q) : B (R w) = w := metricRowRightInverse_rightInverse h
    (fun t ht ↦ real_inner_self_pos.mpr ht) B surj w
  have same : (-1/2 : ℝ) • metricRowCoefficient met B σ =
      ((-1/2 : ℝ) • (σ-σ.comp P)).comp R := by
    apply ContinuousLinearMap.ext
    intro w
    change (-1/2:ℝ)*σ (metricRowRightInverse met B w) =
      (-1/2:ℝ)*(σ (R w)-σ (R w-metricRowRightInverse met B (B (R w))))
    rw [own,map_sub]
    ring
  rw [same]
  rfl

private theorem foldedApplyJet {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {J : ℕ} {d : {r : ℝ // 0 < r}} {O Z : Set X}
    (ho : IsOpen O) (hz : Z ⊆ O) {F : X → V →L[ℝ] W} {g : X → V} {C D₀ : ℝ}
    (hF : ForcingJet J d O Z F C) (hg : ForcingJet J d O Z g D₀) :
    ForcingJet J d O Z (fun x ↦ F x (g x)) ((2:ℝ)^J*C*D₀) :=
  ForcingJet.bilinear ho hz (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
    ContinuousLinearMap.norm_id_le hF hg

private theorem foldedComposeJet
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {b : {r : ℝ // 0 < r}} {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    {f : X → (V →L[ℝ] W)} {g : X → (U →L[ℝ] V)} {c d : ℝ}
    (hf : ForcingJet N b Ω Z f c) (hg : ForcingJet N b Ω Z g d) :
    ForcingJet N b Ω Z (fun x => (f x).comp (g x)) ((2 : ℝ)^N * c * d) :=
  ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ U V W)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) hf hg

theorem normal_position_jet_from_synthesis
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → CriticalEmbedding.E q →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q) (σ : X → StrongDual ℝ S)
    {O Z : Set X} (op : IsOpen O) (inside : Z ⊆ O) {b : {r : ℝ // 0 < r}} {N : ℕ}
    {projectionCost liftCost fee : ℝ} :
    let B := physicalMaterialShapeRow tensor μ G frame strength
    (∀ x ∈ O, Function.Surjective (B x)) →
    ForcingJet N b O Z (fun x ↦ metricKernelProjection met (B x)) projectionCost →
    ForcingJet N b O Z (normalSynthesisMap tensor μ G frame strength) liftCost →
    ForcingJet N b O Z σ fee →
    ForcingJet N b O Z (fun x ↦ frame x (strength x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
      ((-1/2:ℝ) • metricRowCoefficient met (B x) (σ x)))))
      ((2:ℝ)^N*liftCost*(1/2*(fee+(2:ℝ)^N*fee*projectionCost))) := by
  intro B onto proj synth cov
  have restricted := foldedComposeJet (U:=S) (V:=S) (W:=ℝ) op inside cov proj
  have corrected := ForcingJet.scale op inside (-1/2:ℝ) (ForcingJet.sub op inside cov restricted)
  rw [show |(-1/2:ℝ)|=1/2 by norm_num] at corrected
  have read := foldedApplyJet (V:=StrongDual ℝ S) (W:=Y) op inside synth corrected
  exact ForcingJet.congr op inside read (fun x hx ↦ material_normal_position_eq tensor met μ G frame strength x (onto x hx) (σ x))

theorem _root_.CriticalEmbedding.Endpoint.exists_physical_projection_positive_jet_price
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (Mrow R_B : ℝ) (N : ℕ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (b : {s : ℝ // 0 < s}) (Ω Z : Set X) (row : X → S →L[ℝ] CriticalEmbedding.E q),
      IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, Function.Surjective (row x)) →
      ContDiffOn ℝ ∞ row Ω →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (b:ℝ)^k*‖iteratedFDeriv ℝ k row x‖ ≤ Mrow) →
      (∀ x ∈ Z, ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row x)‖ ≤ R_B) →
      ForcingJet N b Ω Z (fun x ↦ metricKernelProjection met (row x)) fee := by
  obtain ⟨fee,nn,pay⟩ := exists_metricKernelProjection_field_jet_price
    (n := n) (W := CriticalEmbedding.E q) met positive R_B Mrow N
  refine ⟨fee,nn,?_⟩
  intro b Ω Z row op inside onto regRow inner inverse
  apply pay b Ω Z row op inside onto regRow inner
  intro x hx
  let h := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  refine ⟨metricRowRightInverse h (row x),?_,inverse x hx⟩
  apply ContinuousLinearMap.ext
  exact metricRowRightInverse_rightInverse h (fun v hv ↦ real_inner_self_pos.mpr hv)
    (row x) (onto x (inside hx))

#print axioms CriticalEmbedding.Endpoint.exists_physical_projection_positive_jet_price

section FoldedAssembly

private abbrev foldedMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev foldedMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev foldedMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] foldedMapNorm foldedMapSeminorm foldedMapSpace

private abbrev foldedMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev foldedMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := foldedMapNorm A B
  infer_instance

attribute [local instance 2300] foldedMapOpNorm foldedMapTopology

private abbrev foldedDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] foldedDualSeminorm

private abbrev foldedFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev foldedFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] foldedFormNorm foldedFormSeminorm

private abbrev foldedFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] foldedFormSpace

/-- Positive-order row control and the actual bounded right inverse buy
the unmodulated normal envelopes. The constant is independent of the
zeroth-order curvature bill, including at the first material entry. -/
theorem _root_.CriticalEmbedding.Endpoint.exists_folded_normal_envelope_price_of_positive_rows
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) (N : ℕ)
    (R₀ R_B F₀ E₀ : ℝ) (hR : 0 ≤ R₀) (hinv : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
      (site : MixedPhysicalSite Key «ι» n M) («D» : MixedIntegerWord Key «ι» S F n q)
      (U V Z : MixedPhysicalWeight Key n M) (grade : Fin 3) (mask : X → ℝ),
      let W := «D».withFoldedSource tensor site U V Z grade mask
      let e := site.chart «D».source
      let G := site.G ∘ (e.symm : X → M)
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let B := physicalMaterialShapeRow tensor site.slope G «D».frame «D».strength
      let source := fun im : Bool ↦ if im then W.forcing.2 else W.forcing.1
      let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
          ((-1/2:ℝ) • metricRowCoefficient met (B y) (source im y))))
      MixedWordNativeSource tensor «D» site U V Z grade N mask →
      IsOpen «D».domain → «D».domain ⊆ e.target → «D».samples ⊆ «D».domain → site.amplitude^«D».exponent ≤ 1 →
      ∀ (cG G₀ : ℝ), PhysicalSourceRowGeometry tensor site.slope G «D».frame «D».strength «D».domain «D».samples b b N
        cG G₀ R₀ R_B F₀ E₀ →
      ∀ im, ForcingJet N b «D».domain «D».samples (ν im) (fee*max 0 «D».seed) := by
  let Mrow := ‖Coefficients.ReachedShape.assembleShapeRows q tensor‖*R₀
  obtain ⟨liftFee,liftNonneg,buyLift⟩ :=
    ReachedNormal.exists_positive_source_lift (q:=q) tensor N R₀ R_B F₀ E₀ hR hinv hF hE
  obtain ⟨projectionFee,hProj,buyProjection⟩ := Endpoint.exists_physical_projection_positive_jet_price
    (n:=n) (q:=q) met positive Mrow R_B N
  let price := (2:ℝ)^N*liftFee*(1/2*(1+(2:ℝ)^N*projectionFee))
  have priceNonneg : 0 ≤ price := by dsimp only [price]; positivity
  refine ⟨price,priceNonneg,?_⟩
  intro F «ι» _ _ _ site «D» U V Z grade mask W e G b B source ν native op inside sample small cG G₀ geo im
  have narrow : (b:ℝ) ≤ 1 := by simpa only [b,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have lift := buyLift b narrow site.slope cG G₀ G «D».frame «D».strength «D».domain «D».samples op sample geo
  have projection := buyProjection b «D».domain «D».samples B op sample geo.onto geo.rowSmooth
    (fun k h hk x hx ↦ (ReachedNormal.material_positive tensor geo op sample k h hk x hx).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR narrow)
        (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows q tensor)))) geo.inverse
  have input := native.folded_input op inside sample small
  change IntegerReturnInput «D».domain «D».samples «D».outerBody b N «D».seed W.forcing at input
  have cov : ForcingJet N b «D».domain «D».samples (source im) (max 0 «D».seed) := by
    cases im
    · exact ⟨input.1,input.1.of_le (by simp),le_max_left _ _,
        fun k hk x hx ↦ ((input.2.2.2 k hk x hx).1).trans (le_max_right _ _)⟩
    · exact ⟨input.2.1,input.2.1.of_le (by simp),le_max_left _ _,
        fun k hk x hx ↦ ((input.2.2.2 k hk x hx).2).trans (le_max_right _ _)⟩
  have result := normal_position_jet_from_synthesis tensor met site.slope G «D».frame «D».strength
    (source im) op sample geo.onto projection lift cov
  exact result.increase (le_of_eq (by dsimp only [price]; ring))

#print axioms CriticalEmbedding.Endpoint.exists_folded_normal_envelope_price_of_positive_rows

end FoldedAssembly

/-- Original entry, including its redundant curvature allowance. -/
theorem _root_.CriticalEmbedding.Endpoint.exists_folded_normal_envelope_price
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) (N : ℕ)
    (H₀ R₀ R_B F₀ E₀ : ℝ) (hH : 0 ≤ H₀) (hR : 0 ≤ R₀) (hinv : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ {F «ι» : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype «ι»]
      (site : MixedPhysicalSite Key «ι» n M) («D» : MixedIntegerWord Key «ι» S F n q)
      (U V Z : MixedPhysicalWeight Key n M) (grade : Fin 3) (mask : X → ℝ),
      let W := «D».withFoldedSource tensor site U V Z grade mask
      let e := site.chart «D».source
      let G := site.G ∘ (e.symm : X → M)
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let B := physicalMaterialShapeRow tensor site.slope G «D».frame «D».strength
      let source := fun im : Bool ↦ if im then W.forcing.2 else W.forcing.1
      let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
          ((-1/2:ℝ) • metricRowCoefficient met (B y) (source im y))))
      MixedWordNativeSource tensor «D» site U V Z grade N mask →
      IsOpen «D».domain → «D».domain ⊆ e.target → «D».samples ⊆ «D».domain → site.amplitude^«D».exponent ≤ 1 →
      ∀ (cG G₀ : ℝ), PhysicalSourceRowGeometry tensor site.slope G «D».frame «D».strength «D».domain «D».samples b b N
        cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ «D».samples, ‖site.slope⁻¹ • nativeSecondFormArray G x‖ ≤ H₀) →
      ∀ im, ForcingJet N b «D».domain «D».samples (ν im) (fee*max 0 «D».seed) := by
  obtain ⟨fee,nn,buy⟩ := Endpoint.exists_folded_normal_envelope_price_of_positive_rows
    (n:=n) (q:=q) (M:=M) tensor met positive N R₀ R_B F₀ E₀ hR hinv hF hE
  refine ⟨fee,nn,?_⟩
  intro F «ι» _ _ _ site «D» U V Z grade mask W e G b B source ν native op inside sample small cG G₀ geo _
  exact buy site «D» U V Z grade mask native op inside sample small cG G₀ geo

#print axioms CriticalEmbedding.Endpoint.exists_folded_normal_envelope_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
