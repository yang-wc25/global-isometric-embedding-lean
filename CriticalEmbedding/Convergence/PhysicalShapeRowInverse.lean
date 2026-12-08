import CriticalEmbedding.Convergence.PhysicalTerminalShapeRows
import CriticalEmbedding.Convergence.PhysicalIntegerFeedback
import CriticalEmbedding.Correction.IntegerCarriers
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The row of a material stress is determined by its readings on products.
It takes values in the held Euclidean coordinates. Surjectivity uses
orthogonality only in these output coordinates. Right-inverse prices are
computed with the fixed Riesz metric in the stress coordinates used to
measure that inverse. -/
noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
open Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open Installation.DonorGramJets (nativeScale)
open NewBatch09 Smoothing Correction.Phase1 CriticalEmbedding.Phase1 Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev inverseDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] inverseDualSeminorm

private abbrev inverseFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev inverseFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] inverseFormNorm inverseFormSeminorm

private abbrev inverseFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] inverseFormSpace


variable {n p q : ℕ}
local notation "X" => E n
local notation "Y" => E p
local notation "Q" => E q

def physicalShapeColumns (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) :
    Fin q → X → Y := fun i y ↦ frame y (strength y (EuclideanSpace.single i 1))

/-- This is the physical product identity shared by the integer solver and
the normal mean field with frame `frame.comp strength`. -/
def PhysicalRowReading {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y) (frame : X → Q →L[ℝ] Y)
    (strength : X → Q →L[ℝ] Q) (B : X → S →L[ℝ] Q) (x : X) : Prop :=
  ∀ a b : X, B x (j.symm (symmetricSquareProduct X a b)) =
    μ⁻¹ • ((frame x).comp (strength x)).adjoint (nativeSecondFormArray G x a b)

/-- A terminal source supplies the full comparison on its open solving
domain. It may subsequently be restricted to any set of samples. -/
structure PhysicalShapeRowSource (μ α : ℝ) (G : X → Y) (frame : X → Q →L[ℝ] Y)
    (strength : X → Q →L[ℝ] Q) (O : Set X) : Prop where
  positive : 0 < α
  regular : ∀ x ∈ O, ContDiffAt ℝ ∞ G x
  floor : ∀ x ∈ O, ∀ z : Q, α*‖z‖ ≤ ‖normalRowSynthesis μ G (physicalShapeColumns frame strength) x z‖

section Material
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Assemble the actual continuous stress row from the given bilinear
shape readings. The ordinary material norm suffices. -/
def physicalMaterialShapeRow (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (x : X) : S →L[ℝ] Q :=
  (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
    (fun i ↦ integerFeedbackStressRead j (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i) x)))

theorem physicalMaterialShapeRow_read (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) {x : X} (regular : ContDiffAt ℝ ∞ G x) :
    PhysicalRowReading j μ G frame strength (physicalMaterialShapeRow j μ G frame strength) x := by
  intro a b
  ext i
  let U := physicalShapeColumns frame strength i
  let R := normalizedNormalShapeRow μ G U x
  have swap : R b a = R a b := by
    have symm : fderiv ℝ (fderiv ℝ G) x b a = fderiv ℝ (fderiv ℝ G) x a b :=
      (regular.isSymmSndFDerivAt (by simp)).eq b a
    change μ⁻¹ * inner ℝ (U x) ((firstJetNormal (fderiv ℝ G x)).starProjection
      (fderiv ℝ (fderiv ℝ G) x b a)) = μ⁻¹ * inner ℝ (U x)
      ((firstJetNormal (fderiv ℝ G x)).starProjection (fderiv ℝ (fderiv ℝ G) x a b))
    rw [symm]
  change integerFeedbackStressRead j R (j.symm (symmetricSquareProduct X a b)) =
    μ⁻¹ * (((frame x).comp (strength x)).adjoint (nativeSecondFormArray G x a b)) i
  rw [integerFeedbackStressRead_product,swap,ContinuousLinearMap.adjoint_comp]
  have read : R a b = ((strength x).adjoint ((frame x).adjoint (nativeSecondFormArray G x a b))) i / μ :=
    normalizedNormalShapeRow_frame_apply μ G frame strength i x a b
  rw [read, ContinuousLinearMap.comp_apply]
  ring

private theorem smooth_shape_stress_read {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (F : Z → ChartForm V) {O : Set Z} (reg : ContDiffOn ℝ ∞ F O) (t : S) :
    ContDiffOn ℝ ∞ (fun z ↦ integerFeedbackStressRead j (F z) t) O := by
  let L := (ContinuousLinearMap.apply ℝ ℝ t).comp (integerFeedbackStressRead j)
  exact L.contDiff.comp_contDiffOn reg

theorem physicalMaterialShapeRow_smooth (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) {O : Set X}
    (rows : ∀ i, ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i)) O) :
    ContDiffOn ℝ ∞ (physicalMaterialShapeRow j μ G frame strength) O := by
  apply contDiffOn_clm_apply.mpr
  intro t
  apply (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  exact smooth_shape_stress_read j _ (rows i) t

/-- The original row used by a packet agrees with the assembled row on each
point where its product identity holds. No complement or new frame is chosen. -/
theorem PhysicalRowReading.eq_material {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {B : X → S →L[ℝ] Q} {x : X}
    (reading : PhysicalRowReading j μ G frame strength B x) (smooth : ContDiffAt ℝ ∞ G x) :
    B x = physicalMaterialShapeRow j μ G frame strength x := by
  let original := (B x).toLinearMap.comp j.symm.toLinearMap
  let actual := (physicalMaterialShapeRow j μ G frame strength x).toLinearMap.comp j.symm.toLinearMap
  have same : original.comp (symmetricSquareQuotient X) = actual.comp (symmetricSquareQuotient X) := by
    apply TensorProduct.ext'
    intro a b
    exact (reading a b).trans ((physicalMaterialShapeRow_read j μ G frame strength smooth) a b).symm
  have quotient : original = actual := by
    apply LinearMap.ext
    intro t
    induction t using Submodule.Quotient.induction_on with
    | _ t => exact DFunLike.congr_fun same t
  apply ContinuousLinearMap.ext
  intro t
  have value := DFunLike.congr_fun quotient (j t)
  change B x (j.symm (j t)) = physicalMaterialShapeRow j μ G frame strength x (j.symm (j t)) at value
  simpa only [j.symm_apply_apply] using value

private theorem physicalShape_synthesis_pair {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {B : X → S →L[ℝ] Q} {x : X}
    (reading : PhysicalRowReading j μ G frame strength B x) (z : Q) (a b : X) :
    normalRowSynthesis μ G (physicalShapeColumns frame strength) x z a b =
      inner ℝ z (B x (j.symm (symmetricSquareProduct X a b))) := by
  have coords (i : Fin q) : (B x (j.symm (symmetricSquareProduct X a b))) i =
      normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i) x a b := by
    have col : normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i) x a b =
        ((strength x).adjoint ((frame x).adjoint (nativeSecondFormArray G x a b))) i / μ :=
      normalizedNormalShapeRow_frame_apply μ G frame strength i x a b
    rw [reading a b,col,ContinuousLinearMap.adjoint_comp]
    change μ⁻¹ * ((strength x).adjoint ((frame x).adjoint (nativeSecondFormArray G x a b))) i = _
    rw [div_eq_mul_inv,mul_comm]
  rw [normalRowSynthesis_apply,PiLp.inner_apply]
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Real.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t : ℝ ↦ z i*t) (coords i).symm

private theorem eq_zero_of_norm_floor {A₀ B₀ : Type*}
    [NormedAddCommGroup A₀] [NormedAddCommGroup B₀] {z : A₀} {T : B₀} {a : ℝ}
    (positive : 0 < a) (lower : a * ‖z‖ ≤ ‖T‖) (zero : T = 0) : z = 0 := by
  rw [zero,norm_zero] at lower
  by_contra nonzero
  exact (not_lt_of_ge lower) (mul_pos positive (norm_pos_iff.mpr nonzero))

/-- The synthesis floor makes the whole range of the very same B surjective.
The orthogonal complement used here lives in the Euclidean coordinate output. -/
theorem PhysicalShapeRowSource.onto {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ α : ℝ} {G : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {B : X → S →L[ℝ] Q} {O : Set X}
    (source : PhysicalShapeRowSource μ α G frame strength O) {x : X} (hx : x ∈ O)
    (reading : PhysicalRowReading j μ G frame strength B x) : Function.Surjective (B x) := by
  let L := (B x).toLinearMap.range
  have zero : Lᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    change z = 0
    have vanish : normalRowSynthesis μ G (physicalShapeColumns frame strength) x z = 0 := by
      ext a b
      rw [physicalShape_synthesis_pair reading]
      exact (L.mem_orthogonal' z).1 hz _ ⟨_,rfl⟩
    exact eq_zero_of_norm_floor source.positive (source.floor x hx z) vanish
  exact LinearMap.range_eq_top.mp (Submodule.orthogonal_eq_bot_iff.mp zero)

theorem PhysicalShapeRowSource.material_onto {μ α : ℝ} {G : X → Y} {frame : X → Q →L[ℝ] Y}
    {strength : X → Q →L[ℝ] Q} {O : Set X} (source : PhysicalShapeRowSource μ α G frame strength O)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (x : X) (hx : x ∈ O) :
    Function.Surjective (physicalMaterialShapeRow j μ G frame strength x) :=
  source.onto hx (physicalMaterialShapeRow_read j μ G frame strength (source.regular x hx))

end Material

section Riesz
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- A source-independent constant fixed by the one stress identification.
Its existence and its numerical transfer are the TB10 shape-row theorem. -/
def physicalShapeRieszPrice (j : H ≃ₗ[ℝ] SymmetricSquare X) : ℝ :=
  (mixed_carrier_shape_row_conorm_transfer j).choose

theorem physicalShapeRieszPrice_pos (j : H ≃ₗ[ℝ] SymmetricSquare X) : 0 < physicalShapeRieszPrice j :=
  (mixed_carrier_shape_row_conorm_transfer j).choose_spec.1

theorem PhysicalShapeRowSource.riesz_inverse {j : H ≃ₗ[ℝ] SymmetricSquare X} {μ α : ℝ} {G : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {B : X → H →L[ℝ] Q} {O : Set X}
    (source : PhysicalShapeRowSource μ α G frame strength O) {x : X} (hx : x ∈ O)
    (reading : PhysicalRowReading j μ G frame strength B x) :
    let R := metricRowRightInverse (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv (B x)
    Function.Surjective (B x) ∧ Function.RightInverse R (B x) ∧
      ‖R‖ ≤ physicalShapeRieszPrice j/α := by
  intro R
  have onto := source.onto hx reading
  have right : Function.RightInverse R (B x) :=
    metricRowRightInverse_rightInverse _ (fun v hv ↦ real_inner_self_pos.mpr hv) _ onto
  have hK := physicalShapeRieszPrice_pos j
  have transfer := (mixed_carrier_shape_row_conorm_transfer j).choose_spec.2 p q μ G frame strength B x reading
  have dual (v : Q) : (α/physicalShapeRieszPrice j)*‖v‖ ≤ ‖(B x).adjoint v‖ := by
    calc
      _ = (α*‖v‖)/physicalShapeRieszPrice j := by ring
      _ ≤ _ := (div_le_iff₀ hK).2 (((source.floor x hx v).trans (transfer v)).trans_eq (mul_comm _ _))
  have price := mixed_carrier_riesz_row_inverse_norm_le (B x) onto (div_pos source.positive hK) dual
  exact ⟨onto,right,by simpa only [R,inv_div] using price⟩

end Riesz

section NormedCoordinates
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Choose coordinates once for this normed material space. The original
stress norm is retained on S when a priced Riesz section is pulled back. -/
def materialRieszCoordinates (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] :
    S ≃L[ℝ] E (Module.finrank ℝ S) :=
  ((Module.finBasis ℝ S).equivFun.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ S)) ℝ).symm.toLinearEquiv
    ).toContinuousLinearEquiv

/-- The pulled-back section is a right inverse for the original normed
operator. Its cost includes the return from Hilbert coordinates. -/
theorem PhysicalShapeRowSource.normed_section {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ α : ℝ} {G : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {B : X → S →L[ℝ] Q} {O : Set X}
    (source : PhysicalShapeRowSource μ α G frame strength O) {x : X} (hx : x ∈ O)
    (reading : PhysicalRowReading j μ G frame strength B x) :
    let e := materialRieszCoordinates S
    let jH := e.symm.toLinearEquiv.trans j
    let BH := (B x).comp e.symm.toContinuousLinearMap
    let R := metricRowRightInverse (InnerProductSpace.toDual ℝ (E (Module.finrank ℝ S))).toContinuousLinearEquiv BH
    Function.RightInverse (e.symm.toContinuousLinearMap.comp R) (B x) ∧
      ‖e.symm.toContinuousLinearMap.comp R‖ ≤ ‖e.symm.toContinuousLinearMap‖*(physicalShapeRieszPrice jH/α) := by
  intro e jH BH R
  let field := fun y ↦ (B y).comp e.symm.toContinuousLinearMap
  have readH : PhysicalRowReading jH μ G frame strength field x := by
    intro a b
    change B x (e.symm (e (j.symm (symmetricSquareProduct X a b)))) = _
    rw [e.symm_apply_apply]
    exact reading a b
  obtain ⟨_,right,bound⟩ := source.riesz_inverse hx readH
  change Function.RightInverse R BH at right
  change ‖R‖ ≤ physicalShapeRieszPrice jH/α at bound
  exact ⟨fun y ↦ right y,(e.symm.toContinuousLinearMap.opNorm_comp_le R).trans
    (mul_le_mul_of_nonneg_left bound (norm_nonneg _))⟩

end NormedCoordinates

section Terminal
variable {Reg Label Donor Copy M «ι» : Type*} [Fintype Label] [Fintype Donor] [Fintype Copy] [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] {d : ℕ}
local notation "Amb" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
local notation "Win" => Window Reg Label Donor Copy n d (criticalDim n)
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ
local notation "Model" => E n →L[ℝ] E n →L[ℝ] E q

/-- The comparison transports the old frame as an operator and leaves its
prescribed held strength on the input side. -/
theorem comparisonNormalColumns_eq_frame (e : OpenPartialHomeomorph M X) (center : X)
    (s : {u : ℝ // 0 < u}) {μ : ℝ} (hμ : μ ≠ 0) (F Fbar : M → Amb)
    (frame : X → Q →L[ℝ] Amb) (strength : X → Q →L[ℝ] Q) :
    let old := nativePosition (F ∘ (e.symm : X → M)) center s
    let new := nativePosition (Fbar ∘ (e.symm : X → M)) center s
    comparisonNormalColumns e center s μ F Fbar (physicalShapeColumns frame strength) =
      physicalShapeColumns (carrierTransportedFrame old new frame) strength := by
  intro old new
  let u := μ⁻¹ • (new-old)
  have installed : old+μ • u = new := by
    funext z
    change old z+μ • (μ⁻¹ • (new z-old z)) = new z
    rw [smul_smul,mul_inv_cancel₀ hμ,one_smul]
    abel
  funext i x
  change actualPolarOperator (firstJetNormal (fderiv ℝ (old+μ • u) x)).starProjection
    (firstJetNormal (fderiv ℝ old x)).starProjection (frame x (strength x (EuclideanSpace.single i 1))) =
    actualPolarOperator (firstJetNormal (fderiv ℝ new x)).starProjection
      (firstJetNormal (fderiv ℝ old x)).starProjection (frame x (strength x (EuclideanSpace.single i 1)))
  rw [installed]

/-- The true normalized global comparison can be supplied to the solver on the
entire solving chart. A compact family of models with spanning product values
pays its positive floor before the terminal graph and smoothing are chosen. -/
theorem exists_terminal_material_row_source (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (R : ℝ) (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun ab : X×X ↦ T ab.1 ab.2)) = ⊤) :
    ∃ α ρ : ℝ, 0 < α ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (w : Win) (f : OldFrame n (criticalDim n) q)
      (J : ℕ), 1 ≤ J → IsOpen w.domain → w.observations ⊆ w.domain → (w.scale : ℝ) ≤ 1 →
      0 < w.μ → w.μ ≤ 1 → ∀ K₀ K_C : ℝ, K₀/w.C^2+K_C*(w.eOld+w.t+w.μ) ≤ α/2 →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/w.C^2+K_C*(w.eOld+w.t+w.μ)) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) R →
      (∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) →
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ O : Set X, IsOpen O →
      O ⊆ w.observations → O ⊆ A.observationSet c w.scale i → ∀ oldChart : X → Amb,
      EqOn w.old (nativePosition oldChart w.center w.scale) O →
      ∀ (Fstar W : M → Amb) (hF : ContMDiff IM IY ∞ Fstar) (hW : ContMDiff IM IY ∞ W),
      (∀ y ∈ O, Fstar ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
        NativeShapePhysicalization.physicalUpdate oldChart (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
      (∀ x v, |originalResidual g Fstar x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
      ‖A.lowPosition c w.scale W hW‖ ≤ ρ →
      (∀ y ∈ O, let old := nativePosition (Fstar ∘ ((A.chart i).symm : X → M)) (c i) w.scale
        ‖iteratedFDeriv ℝ 2 old y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 old y‖ ≤ R) →
      ∀ (m : ℕ) (b : ℝ), 0 < b → 2*b ≤ A.radius → ∀ «D» : SymmetricTensorSection (I := IM) (M := M),
      let pair := smoothedCorrectionPair m ((w.scale : ℝ)*b) A.part A.chart A.cutoff W «D»
      let Fbar := installedPosition Fstar pair.1 ((w.scale : ℝ)*w.μ)
      let localG := nativeReferenceMap A c w.scale Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c w.scale Fstar i) localG (terminalCarrierFrame w f)
      let strength := terminalHeldStrength f w.C
      (∀ x, Function.Injective (mfderiv IM IY Fbar x)) ∧
      (∀ x (t : Q), frame x (strength x t) ∈ firstJetNormal (fderiv ℝ localG x)) ∧
      PhysicalShapeRowSource w.μ (α/4) localG frame strength O := by
  obtain ⟨α,ha,model⟩ := exists_shape_model_family_floor models compact span
  obtain ⟨ρ,hρ,hρ1,make⟩ := exists_terminal_smoothed_shape_floor (q := q) (d := d)
    (Reg := Reg) (Label := Label) (Donor := Donor) (Copy := Copy) A g R α ha
  refine ⟨α,ρ,ha,hρ,hρ1,?_⟩
  intro w f J order openDom observed scale hμ μ1 K₀ K_C paid residual reader absorbs member i c center
    O hopen inside buffered oldChart old Fstar W hF hW installed half low jets m b hb radius «D» pair Fbar localG frame strength
  let native := fun (H : M → Amb) ↦ nativePosition (H ∘ ((A.chart i).symm : X → M)) (c i) w.scale
  let columns := comparisonNormalColumns (A.chart i) (c i) w.scale w.μ Fstar Fbar (terminalCarrierColumn w f)
  have oldFloor := make w f J order openDom observed scale hμ μ1 K₀ K_C paid residual reader absorbs
    (fun y hy ↦ model _ (member y hy)) i c center O hopen inside buffered oldChart old Fstar W hF hW installed
    half low jets m b hb radius «D»
  have transported : columns = physicalShapeColumns
      (carrierTransportedFrame (native Fstar) (native Fbar) (terminalCarrierFrame w f)) strength :=
    comparisonNormalColumns_eq_frame (A.chart i) (c i) w.scale hμ.ne' Fstar Fbar (terminalCarrierFrame w f) strength
  have rows := carrier_native_rows_eq_global A c w.scale Fstar Fbar i w.μ (terminalCarrierFrame w f) strength
  have smooth : ContMDiff IM IY ∞ Fbar := physicalComparison_contMDiff A w.scale w.μ m b Fstar W hF hW «D»
  refine ⟨oldFloor.1,?_,⟨by linarith only [ha],fun x hx ↦ nativeReferenceMap_smooth A c w.scale Fbar
    smooth i x (buffered hx),?_⟩⟩
  · intro x t
    change actualPolarOperator (firstJetNormal (fderiv ℝ localG x)).starProjection
      (firstJetNormal (fderiv ℝ (nativeReferenceMap A c w.scale Fstar i) x)).starProjection
      (terminalCarrierFrame w f x (strength x t)) ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  · intro x hx v
    have original : α/4*‖v‖ ≤ ‖normalRowSynthesis w.μ (native Fbar) columns x v‖ := (oldFloor.2 x hx).1 v
    rw [transported] at original
    apply original.trans_eq
    apply congrArg norm
    simp only [normalRowSynthesis_apply]
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (fun H : Form ↦ v l • H) (congrFun (rows.2 l) x)

end Terminal
end CriticalEmbedding.Convergence
