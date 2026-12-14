import CriticalEmbedding.Feedback.PhysicalHaarRight
import CriticalEmbedding.Feedback.PhysicalJointMark
import CriticalEmbedding.Endpoint.FixedMomentSampling

/-! The same projected angle pays the original spectral exclusion
and the two actual Hermite columns. The unit is an argument so that
the quadrature, signed history and spectrum cannot require a new
choice of extension. -/

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function MeasureTheory Module Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 SignedPencils.P04 Convergence Convergence.Smoothing
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096
private abbrev haarMarkedMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev haarMarkedMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev haarMarkedMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] haarMarkedMapNorm haarMarkedMapSeminorm haarMarkedMapSpace

private abbrev haarMarkedMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev haarMarkedMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := haarMarkedMapNorm A B
  infer_instance

attribute [local instance 2300] haarMarkedMapOpNorm haarMarkedMapTopology

private abbrev haarMarkedDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] haarMarkedDualSeminorm

private abbrev haarMarkedFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev haarMarkedFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] haarMarkedFormNorm haarMarkedFormSeminorm

private abbrev haarMarkedFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] haarMarkedFormSpace

open scoped NativeRadialOperators

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
  [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}

local notation "Model" => CriticalEmbedding.E n


open Installation _root_.CriticalEmbedding.Endpoint.SpatialGaussianFamily

private abbrev haarShapeNorm (n : ℕ) : NormedAddCommGroup (BroadShape n) := by
  let Y := CriticalEmbedding.E (criticalDim n)
  let H := ChartForm (CriticalEmbedding.E n)
  letI : NormedAddCommGroup H := haarMarkedFormNorm (CriticalEmbedding.E n)
  letI : NormedAddCommGroup (Y × Y) := @Prod.normedAddCommGroup Y Y _ _
  letI : NormedAddCommGroup (H × Y × Y) := @Prod.normedAddCommGroup H (Y × Y) _ _
  letI : NormedAddCommGroup (H × H × Y × Y) := @Prod.normedAddCommGroup H (H × Y × Y) _ _
  exact @Prod.normedAddCommGroup (StrongDual ℝ (CriticalEmbedding.E n)) (H × H × Y × Y) _ _

private abbrev haarShapeSemi (n : ℕ) : SeminormedAddCommGroup (BroadShape n) :=
  (haarShapeNorm n).toSeminormedAddCommGroup

attribute [local instance 2500] haarShapeNorm haarShapeSemi
local notation "Pos" => {s : ℝ // 0 < s}

/-- The Gaussian bound of the original submitted mark does not need
the later angular derivative bill. -/
theorem registered_single_bound {s : ℕ} (m : PolynomialMark (Fin s) n (criticalDim n))
    (one : s = 1) {value : ℝ} (paid : ∀ l, ‖broadEntries l m‖ ≤ value) :
    ‖broadEntries 0 (singleHistoryMark m one)‖ ≤ value := by
  subst s
  exact paid 0

#print axioms registered_single_bound

private theorem marked_quadratic_forms (s : ℕ) (d : Pos) (v : BroadShape n) (one : s = 1) :
    (singleHistoryMark (broadMark s d v) one).damping = v.2.1 ∧
    (singleHistoryMark (broadMark s d v) one).chirp = v.2.2.1 := by
  subst s
  exact ⟨rfl,rfl⟩

private theorem irrational_of_reserve {x ε : ℝ} (pos : 0 < ε)
    (good : SpectralSeparated x ε) : Irrational x := by
  rintro ⟨q,rfl⟩
  have hd : 0 < q.den := Nat.pos_of_ne_zero q.den_ne_zero
  have hd' : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have exactValue : (q.den:ℝ)*(q:ℝ) = (q.num:ℝ) := by
    rw [Rat.cast_def]
    field_simp
  have fail := good q.den hd q.num
  rw [exactValue,sub_self,abs_zero] at fail
  exact (not_lt_of_ge fail) (div_pos pos (sq_pos_of_ne_zero hd'))

variable {H : Type*} {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : H → ∀ k, Set (NativeMarkSource 96 k)} {y : CriticalEmbedding.E n}
  {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
  (P : MaterialHaarRoom μ body N y)
  {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
  {i : «ι»} {k : ℕ} {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)}
  (D₀ : NormalMeanChart Vg k F (site.chart i) σ)

/-- At a retained node the native physical table is exactly that of
the measured singleton. The positive spectral reserve therefore opens
the correction of that very table. -/
theorem MaterialHaarRoom.physical_spectral_marks {right : ℝ} (paid : P.registeredRight right) :
    let Θ := (j : Fin P.count) → NativeMarkSource 96 (P.arity j)
    let K : Set Θ := Set.univ.pi (fun j => body (P.sheet j) (P.arity j))
    let read : ∀ j, Θ →L[ℝ] NativeMarkSource 96 (P.arity j) := fun j => ContinuousLinearMap.proj j
    ∀ {A : (z : D₀.domain) → PhysicalMeanCover D₀ z.1 z.2 K}
      (G : SpatialGaussianFamily (site:=site) (i:=i) A (Fin P.count)) (j : Fin P.count)
      (unit : G.Coefficients j unitIntensity),
    let field := P.original j
    let shape := field.angular.physicalShape field.offset
    unit.buffer = (Prod.snd : ℝ × Model → Model) ⁻¹' D₀.domain →
    unit.compactCenters ⊆ P.window →
    (∀ x ∈ D₀.domain, ∀ θ : K, ∀ d : Pos, unit.raw (θ.val,((d:ℝ),x)) =
      broadMark (G.menu j).size d (shape x (P.samplingRadius • read j θ.val))) →
    ∀ (m : ℕ) (angular rate : ℝ),
    (∀ z ∈ unit.compactCenters, ∀ θ : K, ∀ t ∈ Icc 0 P.samplingRadius,
      ∀ b ≤ m, ‖iteratedFDeriv ℝ b (shape z) (t • read j θ.val)‖ ≤ angular) →
    (∀ z ∈ unit.compactCenters, ∀ θ : K, ∀ t ∈ Icc 0 P.samplingRadius, ∀ u : Model,
      rate*‖u‖^2 ≤ (shape z (t • read j θ.val)).2.1 u u) →
    ∀ (single : (G.menu j).size = 1) (d : Pos) (z : Model), z ∈ D₀.domain →
      ∀ (θ : K) (ε : ℝ), 0 < ε →
      SpectralSeparated (field.ratioAtShift z (P.samplingRadius • θ.val j)) ε →
    let p := (z,field.offset z + P.samplingRadius • θ.val j)
    let β := field.angular.right p
    let left := field.angular.left p
    let H₀ := field.angular.hessian p
    let mark := singleHistoryMark ((G.menu j).mark θ ((d:ℝ),z)) single
    let pair := nativePhysicalPair N.stress (N.metric z) P.basis (N.row z)
      (fderiv ℝ N.row z) mark.frequency β left
    let ratio := nativePhysicalRatio N.stress (N.metric z) P.basis (N.row z)
      (fderiv ℝ N.row z) mark.frequency β left H₀
    mark.frequency = field.frequency p ∧ mark.frequency ≠ 0 ∧
    mark.damping = markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM ∧
    mark.chirp = markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM ∧
    (∀ u, rate*‖u‖^2 ≤ mark.damping u u) ∧ ‖broadEntries 0 mark‖ ≤ angular ∧ ‖β‖ ≤ right ∧
    mark.realCoeff 0 = N.groundVector z mark.frequency (β 0) ∧
    mark.imagCoeff 0 = N.groundVector z mark.frequency (β 1) ∧
    NativePhysicalSampleAt N.stress (N.metric z) P.basis (N.row z) (fderiv ℝ N.row z)
      mark.frequency β left H₀ ∧
    ratio = field.ratioAtShift z (P.samplingRadius • θ.val j) ∧
    SpectralSeparated ratio ε ∧ OpenedScalarCorrection P.basis mark.frequency H₀ pair.1 pair.2 := by
  intro Θ K read A G j unit field shape tube sub broad m angular rate angle damping single d z hz
    θ ε pos good p β left H₀ mark pair ratio
  let t : body (P.sheet j) (P.arity j) := ⟨θ.val j,θ.property j (mem_univ j)⟩
  have live := unit.contains hz
  obtain ⟨nz,bound⟩ := paid z (sub live) j t
  have edge : P.samplingRadius ∈ Icc 0 P.samplingRadius := ⟨P.radius_pos.le,le_rfl⟩
  obtain ⟨freq,low,small,upper,realEq,imagEq,sample,same⟩ :=
    joint_mark_data unit tube single d z hz θ field.angular field.offset (read j)
      P.samplingRadius rate angular right (broad z hz θ d) (field.inside z (sub live) t)
      (angle z live θ _ edge 0 (Nat.zero_le m)) (damping z live θ _ edge) bound
  have forms : mark.damping = markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM ∧
      mark.chirp = markHessianForm H₀ (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM := by
    have hit : ((d:ℝ),z) ∈ unit.buffer := by
      rw [tube]
      exact hz
    dsimp only [mark]
    rw [← unit.marks _ hit θ,broad z hz θ d]
    exact marked_quadratic_forms _ d (shape z (P.samplingRadius • read j θ.val)) single
  have equal : ratio = field.ratioAtShift z (P.samplingRadius • θ.val j) := same
  have separated : SpectralSeparated ratio ε := equal.symm ▸ good
  have irr : Irrational ratio := irrational_of_reserve pos separated
  exact ⟨freq,fun h => nz (freq.symm.trans h),forms.1,forms.2,low,small,upper,realEq,imagEq,sample,equal,
    separated,sample.2.2.2.2.2.2.2 irr⟩

#print axioms MaterialHaarRoom.physical_spectral_marks
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
