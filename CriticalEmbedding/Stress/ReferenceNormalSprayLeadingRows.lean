import CriticalEmbedding.Foundations.Phase1.StressGeometry
import CriticalEmbedding.NewBatch05.TorusSmoothness
import GlobalEmbedding.Paper.SupportedRankLegalVariation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The physical leading named rows and the masked residual square rows on the
true stress bundle, at a common slow material point and an independent torus
mark. The three master modes come from the two original integer characters. -/

noncomputable section

open Bundle Manifold Set Filter GlobalEmbedding.Paper
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff TensorProduct Topology BigOperators

namespace CriticalEmbedding.Stress

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
  NewBatch05.realAngleChartedSpace

private local instance leadingRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance leadingSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "TMdl" p:arg => (Fin p → EuclideanSpace ℝ (Fin 1))

private local instance leadingTorusChart (p : ℕ) :
    ChartedSpace (TMdl p) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin 1))
    (fun _ : Fin p ↦ Real.Angle)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "S" => SymmetricSquare E
local notation "V" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "MS" W:arg => (fun y : M ↦ V y →L[ℝ] (Bundle.Trivial M W) y)

private local instance leadingFiberNormed (y : M) : NormedAddCommGroup (V y) :=
  inferInstanceAs (NormedAddCommGroup S)

private local instance leadingFiberSpace (y : M) : NormedSpace ℝ (V y) :=
  inferInstanceAs (NormedSpace ℝ S)

private local instance leadingFiberFinite (y : M) : FiniteDimensional ℝ (V y) :=
  inferInstanceAs (FiniteDimensional ℝ S)

private def squareRow (g : M → ℝ) (y : M) : V y →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((supportedRankCovectorSquare (mfderiv I 𝓘(ℝ) g y).toLinearMap).comp
      (stressFiberEquiv I M y).toLinearMap)

private theorem squareRow_coord (g : M → ℝ) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (y₀ : M) (Q : S) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ squareRow (I := I) g y
      ((trivializationAt S V y₀).symmL ℝ y Q)) y₀ := by
  let e := trivializationAt S V y₀
  let t := trivializationAt E (TangentSpace I) y₀
  let d : M → E →L[ℝ] ℝ :=
    inTangentCoordinates I 𝓘(ℝ) id g (fun y ↦ mfderiv I 𝓘(ℝ) g y) y₀
  have hd : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ d y₀ :=
    (hg y₀).mfderiv_const (m := ∞) (by simp)
  have hp (u v : E) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ squareRow (I := I) g y
      (e.symmL ℝ y (symmetricSquareProduct E u v))) y₀ := by
    have hh := (hd.clm_apply (contMDiffAt_const (c := u))).mul
      (hd.clm_apply (contMDiffAt_const (c := v)))
    apply hh.congr_of_eventuallyEq
    filter_upwards [t.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) y₀)] with y hy
    change supportedRankCovectorSquare (mfderiv I 𝓘(ℝ) g y).toLinearMap
      (stressFiberEquiv I M y (e.symmL ℝ y (symmetricSquareProduct E u v))) = _
    dsimp only [e]
    rw [stressBundleCore_trivializationAt_symmL_product y₀ y hy, LinearEquiv.apply_symm_apply]
    let ξ : TangentSpace I y →ₗ[ℝ] ℝ :=
      (tangentSpaceCastModel 𝓘(ℝ) (g y)).toLinearMap.comp (mfderiv I 𝓘(ℝ) g y).toLinearMap
    refine (supportedRankCovectorSquare_product ξ (t.symmL ℝ y u) (t.symmL ℝ y v)).trans ?_
    simp [d, inTangentCoordinates, ContinuousLinearMap.inCoordinates, t, ξ,
      TangentBundle.continuousLinearMapAt_model_space]
    rfl
  induction Q using Submodule.Quotient.induction_on with
  | _ a =>
    induction a using TensorProduct.inductionOn with
    | tmul u v => exact hp u v
    | add a b ha hb =>
      change ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ squareRow (I := I) g y
        (e.symmL ℝ y (symmetricSquareQuotient E (a + b)))) y₀
      apply (ha.add hb).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun y ↦ by
        simp only [e, symmetricSquareQuotient, Submodule.mkQ_apply, Pi.add_apply, map_add]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Chartwise smoothness of the complete held leading table and of every masked
row on the true stress fiber. Their values use the material differentials of
the supplied potentials and of integer readings of the same slow register.
The cosine coefficients use the independent radian torus mark. -/
theorem referenceNormalSpray_exists_smooth_leading_held_masked_rows
    (p q k m o : ℕ) (O : Set X) («π» : X → M) (hπ : ContMDiffOn 𝓘(ℝ, X) I ∞ «π» O)
    (θ : X → Fin p → Real.Angle) (hθ : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, TMdl p) ∞ θ O)
    (Ψ : M → Fin p → ℝ) (hΨ : ContMDiff I 𝓘(ℝ, Fin p → ℝ) ∞ Ψ)
    (φ : Fin q → M → ℝ) (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i))
    (b₁ b₂ : Fin 2 → Fin k → Fin p → ℤ) (b₀ : Fin o → Fin p → ℤ)
    (recv : Fin q → Fin 2) (D z : Fin q → X → ℝ) (mask : Fin o → X → ℝ)
    (hD : ∀ i, ContDiffOn ℝ ∞ (D i) O) (hz : ∀ i, ContDiffOn ℝ ∞ (z i) O)
    (hm : ∀ j, ContDiffOn ℝ ∞ (mask j) O) (δ : ℝ)
    (C₀ : Matrix (Fin k) (Fin m) ℝ) (code : Fin q → Fin m → ℝ) :
    let slow := fun (b : Fin p → ℤ) (y : M) ↦ dotProduct (fun j ↦ (b j : ℝ)) (Ψ y)
    let sq := fun (y : M) (g : M → ℝ) (Q : V y) ↦
      supportedRankCovectorSquare (mfderiv I 𝓘(ℝ) g y).toLinearMap (stressFiberEquiv I M y Q)
    let mode := fun (x : X) (b : Fin p → ℤ) (Q : V («π» x)) ↦
      (integerRowCharacter b (θ x)).cos * sq («π» x) (slow b) Q
    ∃ B : (x : X) → V («π» x) →L[ℝ] (Fin q → ℝ),
      ∃ ρ : (x : X) → Fin o → V («π» x) →L[ℝ] ℝ,
        ContMDiffOn 𝓘(ℝ, X) (I.prod 𝓘(ℝ, S →L[ℝ] (Fin q → ℝ))) ∞
          (fun x ↦ TotalSpace.mk' (S →L[ℝ] (Fin q → ℝ)) (E := MS (Fin q → ℝ)) («π» x) (B x)) O ∧
        (∀ j, ContMDiffOn 𝓘(ℝ, X) (I.prod 𝓘(ℝ, S →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (S →L[ℝ] ℝ) (E := MS ℝ) («π» x) (ρ x j)) O) ∧
        (∀ x (Q : V («π» x)) i, B x Q i = D i x * sq («π» x) (φ i) Q -
          (δ * z i x) * ∑ l, C₀.mulVec (code i) l *
            (mode x (b₁ (recv i) l) Q + mode x (b₂ (recv i) l) Q +
             mode x (b₁ (recv i) l + b₂ (recv i) l) Q)) ∧
        ∀ x (Q : V («π» x)) j, ρ x j Q = mask j x * sq («π» x) (slow (b₀ j)) Q := by
  classical
  intro slow sq mode
  let osc (x : X) (b : Fin p → ℤ) : V («π» x) →L[ℝ] ℝ :=
    (integerRowCharacter b (θ x)).cos • squareRow (I := I) (slow b) («π» x)
  let B (x : X) : V («π» x) →L[ℝ] (Fin q → ℝ) := ContinuousLinearMap.pi fun i ↦
    D i x • squareRow (I := I) (φ i) («π» x) - (δ * z i x) •
      ∑ l, C₀.mulVec (code i) l •
        (osc x (b₁ (recv i) l) + osc x (b₂ (recv i) l) + osc x (b₁ (recv i) l + b₂ (recv i) l))
  let ρ (x : X) (j : Fin o) : V («π» x) →L[ℝ] ℝ :=
    mask j x • squareRow (I := I) (slow (b₀ j)) («π» x)
  have hB (x : X) (Q : V («π» x)) (i : Fin q) : B x Q i = D i x * sq («π» x) (φ i) Q -
      (δ * z i x) * ∑ l, C₀.mulVec (code i) l *
        (mode x (b₁ (recv i) l) Q + mode x (b₂ (recv i) l) Q +
         mode x (b₁ (recv i) l + b₂ (recv i) l) Q) := by
    simp only [B, osc, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      smul_eq_mul, mode, sq, squareRow] <;> rfl
  have hρ (x : X) (Q : V («π» x)) (j : Fin o) :
      ρ x j Q = mask j x * sq («π» x) (slow (b₀ j)) Q := rfl
  have hslow (b : Fin p → ℤ) : ContMDiff I 𝓘(ℝ) ∞ (slow b) := by
    change ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ∑ j, (b j : ℝ) * Ψ y j)
    apply contMDiff_finsetSum
    intro j _
    exact contMDiff_const.mul (((ContinuousLinearMap.proj j :
      (Fin p → ℝ) →L[ℝ] ℝ).contDiff.contMDiff).comp hΨ)
  have hcos (b : Fin p → ℤ) : ContDiffOn ℝ ∞ (fun x ↦ (integerRowCharacter b (θ x)).cos) O :=
    ((NewBatch05.contMDiff_integerRowCharacter_and_torusPolynomial (Fin p) ∞).1 b).2.1
      |>.comp_contMDiffOn hθ |>.contDiffOn
  let frame (x₀ x : X) := (trivializationAt S V («π» x₀)).symmL ℝ («π» x)
  have hs (x₀ : X) (hx : x₀ ∈ O) (Q : S) (g : M → ℝ) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
      ContDiffWithinAt ℝ ∞ (fun x ↦ sq («π» x) g (frame x₀ x Q)) O x₀ := by
    apply contMDiffWithinAt_iff_contDiffWithinAt.mp
    exact (squareRow_coord g hg («π» x₀) Q).comp_contMDiffWithinAt x₀ (hπ x₀ hx)
  have ho (x₀ : X) (hx : x₀ ∈ O) (Q : S) (b : Fin p → ℤ) :
      ContDiffWithinAt ℝ ∞ (fun x ↦ mode x b (frame x₀ x Q)) O x₀ :=
    (hcos b x₀ hx).mul (hs x₀ hx Q (slow b) (hslow b))
  refine ⟨B, ρ, ?_, ?_, hB, hρ⟩
  · intro x₀ hx
    refine (contMDiffWithinAt_hom_bundle _).mpr ⟨hπ x₀ hx, ?_⟩
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      contMDiffWithinAt_iff_contDiffWithinAt, contDiffWithinAt_clm_apply, contDiffWithinAt_pi,
      ContinuousLinearMap.comp_apply]
    intro Q i
    simp_rw [hB]
    exact ((hD i x₀ hx).mul (hs x₀ hx Q (φ i) (hφ i))).sub
      ((contDiffWithinAt_const.mul (hz i x₀ hx)).mul (ContDiffWithinAt.sum fun l _ ↦
        contDiffWithinAt_const.mul (((ho x₀ hx Q _).add (ho x₀ hx Q _)).add (ho x₀ hx Q _))))
  · intro j x₀ hx
    refine (contMDiffWithinAt_hom_bundle _).mpr ⟨hπ x₀ hx, ?_⟩
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      contMDiffWithinAt_iff_contDiffWithinAt, contDiffWithinAt_clm_apply,
      ContinuousLinearMap.comp_apply]
    intro Q
    exact (hm j x₀ hx).mul (hs x₀ hx Q (slow (b₀ j)) (hslow (b₀ j)))


section CorneredSource

variable {EX HX Y : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  [TopologicalSpace Y] [ChartedSpace HX Y]

/-- The same leading and masked rows are smooth Hom-bundle fields over a source with
corners. This applies on the entire physical mark space, including the pulse endpoints. -/
theorem referenceNormalSpray_exists_contMDiff_leading_held_masked_rows
    (p q k m o : ℕ) (O : Set Y) («π» : Y → M) (hπ : ContMDiffOn IX I ∞ «π» O)
    (θ : Y → Fin p → Real.Angle) (hθ : ContMDiffOn IX 𝓘(ℝ, TMdl p) ∞ θ O)
    (Ψ : M → Fin p → ℝ) (hΨ : ContMDiff I 𝓘(ℝ, Fin p → ℝ) ∞ Ψ)
    (φ : Fin q → M → ℝ) (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i))
    (b₁ b₂ : Fin 2 → Fin k → Fin p → ℤ) (b₀ : Fin o → Fin p → ℤ)
    (recv : Fin q → Fin 2) (D z : Fin q → Y → ℝ) (mask : Fin o → Y → ℝ)
    (hD : ∀ i, ContMDiffOn IX 𝓘(ℝ) ∞ (D i) O) (hz : ∀ i, ContMDiffOn IX 𝓘(ℝ) ∞ (z i) O)
    (hm : ∀ j, ContMDiffOn IX 𝓘(ℝ) ∞ (mask j) O) (δ : ℝ)
    (C₀ : Matrix (Fin k) (Fin m) ℝ) (code : Fin q → Fin m → ℝ) :
    let slow := fun (b : Fin p → ℤ) (y : M) ↦ dotProduct (fun j ↦ (b j : ℝ)) (Ψ y)
    let sq := fun (y : M) (g : M → ℝ) (Q : V y) ↦
      supportedRankCovectorSquare (mfderiv I 𝓘(ℝ) g y).toLinearMap (stressFiberEquiv I M y Q)
    let mode := fun (x : Y) (b : Fin p → ℤ) (Q : V («π» x)) ↦
      (integerRowCharacter b (θ x)).cos * sq («π» x) (slow b) Q
    ∃ B : (x : Y) → V («π» x) →L[ℝ] (Fin q → ℝ),
      ∃ ρ : (x : Y) → Fin o → V («π» x) →L[ℝ] ℝ,
        ContMDiffOn IX (I.prod 𝓘(ℝ, S →L[ℝ] (Fin q → ℝ))) ∞
          (fun x ↦ TotalSpace.mk' (S →L[ℝ] (Fin q → ℝ)) (E := MS (Fin q → ℝ)) («π» x) (B x)) O ∧
        (∀ j, ContMDiffOn IX (I.prod 𝓘(ℝ, S →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (S →L[ℝ] ℝ) (E := MS ℝ) («π» x) (ρ x j)) O) ∧
        (∀ x (Q : V («π» x)) i, B x Q i = D i x * sq («π» x) (φ i) Q -
          (δ * z i x) * ∑ l, C₀.mulVec (code i) l *
            (mode x (b₁ (recv i) l) Q + mode x (b₂ (recv i) l) Q +
             mode x (b₁ (recv i) l + b₂ (recv i) l) Q)) ∧
        ∀ x (Q : V («π» x)) j, ρ x j Q = mask j x * sq («π» x) (slow (b₀ j)) Q := by
  classical
  intro slow sq mode
  let osc (x : Y) (b : Fin p → ℤ) : V («π» x) →L[ℝ] ℝ :=
    (integerRowCharacter b (θ x)).cos • squareRow (I := I) (slow b) («π» x)
  let B (x : Y) : V («π» x) →L[ℝ] (Fin q → ℝ) := ContinuousLinearMap.pi fun i ↦
    D i x • squareRow (I := I) (φ i) («π» x) - (δ * z i x) •
      ∑ l, C₀.mulVec (code i) l •
        (osc x (b₁ (recv i) l) + osc x (b₂ (recv i) l) + osc x (b₁ (recv i) l + b₂ (recv i) l))
  let ρ (x : Y) (j : Fin o) : V («π» x) →L[ℝ] ℝ :=
    mask j x • squareRow (I := I) (slow (b₀ j)) («π» x)
  have hB (x : Y) (Q : V («π» x)) (i : Fin q) : B x Q i = D i x * sq («π» x) (φ i) Q -
      (δ * z i x) * ∑ l, C₀.mulVec (code i) l *
        (mode x (b₁ (recv i) l) Q + mode x (b₂ (recv i) l) Q +
         mode x (b₁ (recv i) l + b₂ (recv i) l) Q) := by
    simp only [B, osc, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      smul_eq_mul, mode, sq, squareRow] <;> rfl
  have hρ (x : Y) (Q : V («π» x)) (j : Fin o) :
      ρ x j Q = mask j x * sq («π» x) (slow (b₀ j)) Q := rfl
  have hslow (b : Fin p → ℤ) : ContMDiff I 𝓘(ℝ) ∞ (slow b) := by
    change ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ∑ j, (b j : ℝ) * Ψ y j)
    apply contMDiff_finsetSum
    intro j _
    exact contMDiff_const.mul (((ContinuousLinearMap.proj j :
      (Fin p → ℝ) →L[ℝ] ℝ).contDiff.contMDiff).comp hΨ)
  have hcos (b : Fin p → ℤ) : ContMDiffOn IX 𝓘(ℝ) ∞ (fun x ↦ (integerRowCharacter b (θ x)).cos) O :=
    ((NewBatch05.contMDiff_integerRowCharacter_and_torusPolynomial (Fin p) ∞).1 b).2.1
      |>.comp_contMDiffOn hθ
  let frame (x₀ x : Y) := (trivializationAt S V («π» x₀)).symmL ℝ («π» x)
  have hs (x₀ : Y) (hx : x₀ ∈ O) (Q : S) (g : M → ℝ) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
      ContMDiffWithinAt IX 𝓘(ℝ) ∞ (fun x ↦ sq («π» x) g (frame x₀ x Q)) O x₀ := by
    exact (squareRow_coord g hg («π» x₀) Q).comp_contMDiffWithinAt x₀ (hπ x₀ hx)
  have ho (x₀ : Y) (hx : x₀ ∈ O) (Q : S) (b : Fin p → ℤ) :
      ContMDiffWithinAt IX 𝓘(ℝ) ∞ (fun x ↦ mode x b (frame x₀ x Q)) O x₀ :=
    (hcos b x₀ hx).mul (hs x₀ hx Q (slow b) (hslow b))
  have hop {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (G : Y → S →L[ℝ] W) (x : Y) :
      ContMDiffWithinAt IX 𝓘(ℝ, S →L[ℝ] W) ∞ G O x ↔
        ∀ Q : S, ContMDiffWithinAt IX 𝓘(ℝ, W) ∞ (fun y ↦ G y Q) O x := by
    simp only [contMDiffWithinAt_iff_source (x := x), contMDiffWithinAt_iff_contDiffWithinAt,
      contDiffWithinAt_clm_apply, Function.comp_def]
  refine ⟨B, ρ, ?_, ?_, hB, hρ⟩
  · intro x₀ hx
    refine (contMDiffWithinAt_hom_bundle _).mpr ⟨hπ x₀ hx, ?_⟩
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      hop, contMDiffWithinAt_pi_module_iff, ContinuousLinearMap.comp_apply]
    intro Q i
    simp_rw [hB]
    exact ((hD i x₀ hx).mul (hs x₀ hx Q (φ i) (hφ i))).sub
      ((contMDiffWithinAt_const.mul (hz i x₀ hx)).mul (contMDiffWithinAt_finsetSum fun l _ ↦
        contMDiffWithinAt_const.mul (((ho x₀ hx Q _).add (ho x₀ hx Q _)).add (ho x₀ hx Q _))))
  · intro j x₀ hx
    refine (contMDiffWithinAt_hom_bundle _).mpr ⟨hπ x₀ hx, ?_⟩
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      hop, ContinuousLinearMap.comp_apply]
    intro Q
    exact (hm j x₀ hx).mul (hs x₀ hx Q (slow (b₀ j)) (hslow (b₀ j)))

end CorneredSource

end CriticalEmbedding.Stress
