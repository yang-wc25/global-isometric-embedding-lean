import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import CriticalEmbedding.NewBatch09.Normal.StrengthenedFrameShape
import CriticalEmbedding.NewBatch09.Normal.BilinearEntryNorms
import CriticalEmbedding.Installation.NativeShapeTransform
import CriticalEmbedding.Foundations.Phase1.TensorInterfaces
import CriticalEmbedding.NewBatch09.Normal.InImageNormalStrain
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Manifold GlobalEmbedding.Paper
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09

open Installation NewBatch09

variable {n p q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]

theorem native_row_image_iff_physical_stress_annihilation
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (x : M) (hx : x ∈ e.source) (c : E n) (s : {r : ℝ // 0 < r}) (y : E n)
    (hy : c + (s : ℝ) • y = e x) (μ : ℝ) (hμ : μ ≠ 0)
    (U : Fin q → E n → E p) (W : E n →L[ℝ] E n →L[ℝ] ℝ)
    (hW : W.toLinearMap₁₂.IsSymm) :
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    let L := mvfderiv 𝓘(ℝ, E n) (fun z : M => (s : ℝ)⁻¹ • (e z - c)) x
    bilinearEntries n W ∈ (normalRowEntryMap μ f U y).range ↔
      ∀ Q : SymmetricSquare (TangentSpace 𝓘(ℝ, E n) x),
        (∀ i : Fin q, inner ℝ (U i y) (trueSecondForm F hF x Q : E p) = 0) →
          symmetricBilinearDescend W.toLinearMap₁₂ hW.eq
            (symmetricSquareLinearMap L.toLinearMap Q) = 0
    := by
  classical
  intro f L
  let V := TangentSpace 𝓘(ℝ, E n) x
  let B : SymmetricSquare V →ₗ[ℝ] (Fin q → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (U i y)).toLinearMap.comp
      ((normalSpace (I := 𝓘(ℝ, E n)) F x).subtype.comp (trueSecondForm F hF x))
  let reading : SymmetricSquare V →ₗ[ℝ] ℝ :=
    (symmetricBilinearDescend W.toLinearMap₁₂ hW.eq).comp
      (symmetricSquareLinearMap L.toLinearMap)
  let d := (s : ℝ) * μ
  have hd : d ≠ 0 := mul_ne_zero s.property.ne' hμ
  have hchart : e.MDifferentiable 𝓘(ℝ, E n) 𝓘(ℝ, E n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hchartDeriv : Function.Bijective (mvfderiv 𝓘(ℝ, E n) (e : M → E n) x) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)).bijective.comp
      (hchart.mfderiv_bijective hx)
  have hL : Function.Bijective L := by
    dsimp only [L]
    rw [mvfderiv_native_chart_coordinates e he x hx c s]
    change Function.Bijective (fun v : V =>
      (s : ℝ)⁻¹ • mvfderiv 𝓘(ℝ, E n) (e : M → E n) x v)
    constructor
    · intro v w hvw
      apply hchartDeriv.injective
      simpa only [smul_smul, mul_inv_cancel₀ s.property.ne', one_smul] using
        congrArg (fun z : E n => (s : ℝ) • z) hvw
    · intro z
      obtain ⟨v, hv⟩ := hchartDeriv.surjective ((s : ℝ) • z)
      refine ⟨v, ?_⟩
      change (s : ℝ)⁻¹ • (mvfderiv 𝓘(ℝ, E n) (e : M → E n) x) v = z
      rw [hv, smul_smul, inv_mul_cancel₀ s.property.ne', one_smul]
  have hread (v w : V) :
      reading (symmetricSquareProduct V v w) = W (L v) (L w) := by
    change symmetricBilinearDescend W.toLinearMap₁₂ hW.eq
      (symmetricSquareLinearMap L.toLinearMap (symmetricSquareProduct V v w)) = _
    rw [Phase1.symmetricSquareLinearMap_product, symmetricBilinearDescend_product] <;> rfl
  have hrow (i : Fin q) (v w : V) :
      B (symmetricSquareProduct V v w) i =
        d * normalizedNormalShapeRow μ f (U i) y (L v) (L w) := by
    have hII := nativeProjectedHessian_rescaled_tangents F hF e he x hx c s y hy v w
    change (s : ℝ) • nativeProjectedHessian f y (L v) (L w) =
      (trueSecondForm F hF x (symmetricSquareProduct V v w) : E p) at hII
    change inner ℝ (U i y) (trueSecondForm F hF x (symmetricSquareProduct V v w) : E p) =
      ((s : ℝ) * μ) * (μ⁻¹ * inner ℝ (U i y) (nativeProjectedHessian f y (L v) (L w)))
    rw [← hII, real_inner_smul_right, mul_assoc (s : ℝ) μ, ← mul_assoc μ μ⁻¹,
      mul_inv_cancel₀ hμ, one_mul]
  let dualCoords := LinearEquiv.piRing ℝ ℝ (Fin q) ℝ
  let coeff (z : Fin q → ℝ) : E q :=
    (EuclideanSpace.equiv (Fin q) ℝ).symm (fun i => d * z i)
  have hcoeff (z : Fin q → ℝ) (i : Fin q) : coeff z i = d * z i := rfl
  have hsynthesis (z : Fin q → ℝ) (v w : V) :
      dualCoords.symm z (B (symmetricSquareProduct V v w)) =
        normalRowSynthesis μ f U y (coeff z) (L v) (L w) := by
    change (LinearEquiv.piRing ℝ ℝ (Fin q) ℝ).symm z _ = _
    rw [LinearEquiv.piRing_symm_apply, normalRowSynthesis_apply]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hrow, hcoeff]
    ring
  constructor
  · rintro ⟨a, ha⟩
    have hWrow : normalRowSynthesis μ f U y a = W :=
      bilinearEntries_injective n ha
    let z : Fin q → ℝ := fun i => d⁻¹ * a i
    have hza : coeff z = a := by
      ext i
      change d * (d⁻¹ * a i) = a i
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    have hequal : reading = (dualCoords.symm z).comp B := by
      apply (symmetricSquareRelations V).linearMap_qext
      apply TensorProduct.ext'
      intro v w
      change reading (symmetricSquareProduct V v w) =
        dualCoords.symm z (B (symmetricSquareProduct V v w))
      rw [hread, hsynthesis, hza, hWrow]
    intro Q hQ
    have hBQ : B Q = 0 := funext hQ
    change reading Q = 0
    rw [hequal, LinearMap.comp_apply, hBQ, map_zero]
  · intro hzero
    have hann : reading ∈ B.ker.dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator (W := B.ker) reading).mpr
      intro Q hQ
      have hBQ : B Q = 0 := hQ
      exact hzero Q (fun i => congrFun hBQ i)
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hann
    obtain ⟨ψ, hψ⟩ := hann
    let z := dualCoords ψ
    have hdual : dualCoords.symm z = ψ := dualCoords.symm_apply_apply ψ
    refine ⟨coeff z, ?_⟩
    change bilinearEntries n (normalRowSynthesis μ f U y (coeff z)) = bilinearEntries n W
    apply congrArg (bilinearEntries n)
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    obtain ⟨v, rfl⟩ := hL.surjective a
    obtain ⟨w, rfl⟩ := hL.surjective b
    calc
      normalRowSynthesis μ f U y (coeff z) (L v) (L w) =
          dualCoords.symm z (B (symmetricSquareProduct V v w)) := (hsynthesis z v w).symm
      _ = ψ (B (symmetricSquareProduct V v w)) := by rw [hdual]
      _ = reading (symmetricSquareProduct V v w) :=
        DFunLike.congr_fun hψ (symmetricSquareProduct V v w)
      _ = W (L v) (L w) := hread v w

open Set
open scoped BigOperators

theorem inImage_normal_strain_eqOn_of_physical_stress_annihilation
    (F : M → E p) (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E p) ∞ F)
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : μ ≠ 0)
    (U : Fin q → E n → E p) (W : E n → E n →L[ℝ] E n →L[ℝ] ℝ)
    (O : Set (E n)) (hO : IsOpen O)
    (hchart : MapsTo (fun y : E n => c + (s : ℝ) • y) O e.target)
    (hW : ContDiffOn ℝ 1 W O) (hsym : ∀ y ∈ O, (W y).toLinearMap₁₂.IsSymm)
    (hU : ∀ i, DifferentiableOn ℝ (U i) O) :
    let f := nativePosition (F ∘ (e.symm : E n → M)) c s
    (∀ i, ∀ y ∈ O, U i y ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ) →
    (∀ i, ContDiffOn ℝ 1 (normalizedNormalShapeRow μ f (U i)) O) →
    (∀ y ∈ O, Function.Injective (normalRowEntryMap μ f U y)) →
    (∀ y, ∀ hy : y ∈ O,
      let x := e.symm (c + (s : ℝ) • y)
      let L := mvfderiv 𝓘(ℝ, E n) (fun z : M => (s : ℝ)⁻¹ • (e z - c)) x
      ∀ Q : SymmetricSquare (TangentSpace 𝓘(ℝ, E n) x),
        (∀ i : Fin q, inner ℝ (U i y) (trueSecondForm F hF x Q : E p) = 0) →
          symmetricBilinearDescend (W y).toLinearMap₁₂ (hsym y hy).eq
            (symmetricSquareLinearMap L.toLinearMap Q) = 0) →
    EqOn (fun y => μ⁻¹ • normalMixedTensor f
      (fun z => ∑ i, (inImageNormalCoefficient μ f U W z) i • U i z) y)
      (fun y => -W y) O := by
  intro f hn hrow hinj hstress
  have hf : ContDiffOn ℝ 2 f O := by
    intro y hy
    have hcoord : ContDiffAt ℝ 2 (F ∘ (e.symm : E n → M)) (c + (s : ℝ) • y) :=
      (((hF _).comp _ (contMDiffAt_symm_of_mem_maximalAtlas he (hchart hy))).contDiffAt).of_le
        (by norm_num)
    have haff : ContDiffAt ℝ 2 (fun z : E n => c + (s : ℝ) • z) y :=
      contDiffAt_const.add (contDiffAt_id.const_smul (s : ℝ))
    change ContDiffWithinAt ℝ 2 (fun z : E n => (s : ℝ)⁻¹ •
      ((F ∘ (e.symm : E n → M)) (c + (s : ℝ) • z) - (F ∘ (e.symm : E n → M)) c)) O y
    exact (((hcoord.comp y haff).sub contDiffAt_const).const_smul ((s : ℝ)⁻¹)).contDiffWithinAt
  apply inImage_normal_strain_eqOn μ f U W hO hf hU hn hrow hW hinj
  intro y hy
  let x := e.symm (c + (s : ℝ) • y)
  have hx : x ∈ e.source := e.map_target (hchart hy)
  have hxy : c + (s : ℝ) • y = e x := (e.right_inv (hchart hy)).symm
  exact (native_row_image_iff_physical_stress_annihilation F hF e he x hx c s y hxy
    μ hμ U (W y) (hsym y hy)).2 (hstress y hy)

open CriticalEmbedding.Phase1

private def actualStressMatrixReading {n : ℕ} {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) :
    S →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  (EuclideanSpace.equiv (Fin n × Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun ab : Fin n × Fin n =>
      Phase1.mixedStressCovector j (EuclideanSpace.proj ab.1) (EuclideanSpace.proj ab.2))

private theorem actualShapeMap_eq_adjoint_entry_map {n q N : ℕ} {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (μ : ℝ) (F : E n → E N)
    (frame : E n → E q →L[ℝ] E N) (strength : E n → E q →L[ℝ] E q)
    (B : E n → S →L[ℝ] E q) (y : E n)
    (hshape : ∀ v z : E n,
      B y (j.symm (symmetricSquareProduct (E n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ F) y v z))) :
    B y = (normalRowEntryMap μ F
      (fun (i : Fin q) (x : E n) => frame x (strength x (EuclideanSpace.single i (1 : ℝ))))
      y).adjoint.comp (actualStressMatrixReading j) := by
  classical
  let U := fun (i : Fin q) (x : E n) => frame x (strength x (EuclideanSpace.single i (1 : ℝ)))
  let row := fun i : Fin q => normalizedNormalShapeRow μ F (U i) y
  let A := normalRowEntryMap μ F U y
  let e := fun a : Fin n => (EuclideanSpace.single a (1 : ℝ) : E n)
  let t := fun a b : Fin n => j.symm (symmetricSquareProduct (E n) (e a) (e b))
  have hread (i : Fin q) (v w : E n) :
      (B y (j.symm (symmetricSquareProduct (E n) v w))) i = row i v w := by
    change _ = normalizedNormalShapeRow μ F
      (fun x => frame x (strength x (EuclideanSpace.single i (1 : ℝ)))) y v w
    rw [hshape v w, normalizedNormalShapeRow_frame_apply, ContinuousLinearMap.adjoint_comp]
    change μ⁻¹ * ((strength y).adjoint ((frame y).adjoint (nativeSecondFormArray F y v w))) i =
      ((strength y).adjoint ((frame y).adjoint (nativeSecondFormArray F y v w))) i / μ
    rw [div_eq_mul_inv, mul_comm]
  have hsym (i : Fin q) (v w : E n) : row i v w = row i w v := by
    calc
      _ = (B y (j.symm (symmetricSquareProduct (E n) v w))) i := (hread i v w).symm
      _ = (B y (j.symm (symmetricSquareProduct (E n) w v))) i := by
        rw [symmetricSquareProduct_comm (E n) v w]
      _ = _ := hread i w v
  have hJ (a b : Fin n) : actualStressMatrixReading j (t a b) =
      (1 / 2 : ℝ) • (EuclideanSpace.single (a,b) (1 : ℝ) +
        EuclideanSpace.single (b,a) (1 : ℝ)) := by
    apply (EuclideanSpace.equiv (Fin n × Fin n) ℝ).injective
    funext ab
    rcases ab with ⟨c,d⟩
    change Phase1.mixedStressCovector j (EuclideanSpace.proj c) (EuclideanSpace.proj d)
      (j.symm (symmetricSquareProduct (E n) (e a) (e b))) = _
    rw [Phase1.mixedStressCovector_apply, LinearEquiv.apply_symm_apply,
      contractionKernelCovectorEval_apply, contractionKernelQuotientMap_product]
    change (1/2 : ℝ) * (e a d * e b c + e b d * e a c) = (1/2 : ℝ) *
      ((EuclideanSpace.single (a,b) (1 : ℝ) : EuclideanSpace ℝ (Fin n × Fin n)) (c,d) +
        (EuclideanSpace.single (b,a) (1 : ℝ) : EuclideanSpace ℝ (Fin n × Fin n)) (c,d))
    simp only [e, EuclideanSpace.single, PiLp.single_apply, Prod.mk.injEq]
    have mulIndicator (p q : Prop) [Decidable p] [Decidable q] :
        (if p then (1 : ℝ) else 0) * (if q then (1 : ℝ) else 0) =
          (if p ∧ q then (1 : ℝ) else 0) := by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    rw [mulIndicator (d = a) (c = b), mulIndicator (d = b) (c = a)]
    simp only [and_comm] <;> ring
  have hA (i : Fin q) :
      A (EuclideanSpace.single i (1 : ℝ)) = bilinearEntries n (row i) := by
    change normalRowEntryMap μ F U y _ = _
    rw [normalRowEntryMap_apply]
    apply congrArg (bilinearEntries n)
    change (∑ k : Fin q, (EuclideanSpace.single i (1 : ℝ) : E q) k • row k) = row i
    calc
      _ = (EuclideanSpace.single i (1 : ℝ) : E q) i • row i := by
        apply Finset.sum_eq_single i
        · intro k _ hki
          simp only [EuclideanSpace.single, PiLp.single_eq_of_ne 2 hki]
          apply ContinuousLinearMap.ext
          intro v
          apply ContinuousLinearMap.ext
          intro w
          change (0 : ℝ) * (row k v w) = 0
          exact zero_mul _
        · simp
      _ = _ := by simp only [EuclideanSpace.single, PiLp.single_eq_same, one_smul]
  have hpair (a b : Fin n) :
      B y (t a b) = A.adjoint (actualStressMatrixReading j (t a b)) := by
    apply (EuclideanSpace.equiv (Fin q) ℝ).injective
    funext i
    change (B y (t a b)) i = (A.adjoint (actualStressMatrixReading j (t a b))) i
    calc
      _ = row i (e a) (e b) := hread i (e a) (e b)
      _ = (1/2 : ℝ) * (row i (e a) (e b) + row i (e b) (e a)) := by
        rw [hsym i (e b) (e a)]
        ring
      _ = inner ℝ (actualStressMatrixReading j (t a b))
          (A (EuclideanSpace.single i (1 : ℝ))) := by
        rw [hJ a b, hA i, real_inner_smul_left, inner_add_left]
        simp only [EuclideanSpace.inner_single_left, map_one, one_mul, bilinearEntries_apply, e]
      _ = inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (A.adjoint (actualStressMatrixReading j (t a b))) :=
        (real_inner_comm _ _).trans (A.adjoint_inner_right _ _).symm
      _ = _ := by simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  have hall : (B y).toLinearMap.comp j.symm.toLinearMap =
      (A.adjoint.comp (actualStressMatrixReading j)).toLinearMap.comp j.symm.toLinearMap := by
    apply (symmetricSquareRelations (E n)).linearMap_qext
    apply TensorProduct.ext
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
    intro a
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
    intro b
    change B y (j.symm (symmetricSquareProduct (E n) (EuclideanSpace.basisFun (Fin n) ℝ a)
      (EuclideanSpace.basisFun (Fin n) ℝ b))) =
      A.adjoint (actualStressMatrixReading j (j.symm (symmetricSquareProduct (E n)
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b))))
    simp only [EuclideanSpace.basisFun_apply]
    exact hpair a b
  apply ContinuousLinearMap.ext
  intro v
  have h := DFunLike.congr_fun hall (j v)
  change B y (j.symm (j v)) = A.adjoint (actualStressMatrixReading j (j.symm (j v))) at h
  simpa only [j.symm_apply_apply, ContinuousLinearMap.comp_apply, A, U] using h

private def FixedRowRep {D Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {q : ℕ}
    (K : ℝ) (Ω : Set D) (B : D → Z) (row : Fin q → D → Y) : Prop :=
  ∃ T : Fin q → Y →L[ℝ] Z,
    (∀ (i : Fin q) (W : Y), ‖T i W‖ ≤ K * ‖W‖) ∧
    Set.EqOn B (fun x => ∑ i, T i (row i x)) Ω

private theorem finite_linear_rows_jet_bound
    {X₀ Y₀ Z₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    {q r : ℕ} {b K : ℝ} {Ω : Set X₀} (hΩ : IsOpen Ω) (hb : 0 ≤ b)
    (B : X₀ → Z₀) (row : Fin q → X₀ → Y₀) (R : Fin q → ℝ)
    (hK : 0 ≤ K) (hrep : FixedRowRep K Ω B row)
    (hrow : ∀ i, ContDiffOn ℝ r (row i) Ω)
    (hR : ∀ i, ∀ y ∈ Ω, b^(r-1) * ‖iteratedFDeriv ℝ r (row i) y‖ ≤ R i) :
    ContDiffOn ℝ r B Ω ∧ ∀ y ∈ Ω, b^(r-1) * ‖iteratedFDeriv ℝ r B y‖ ≤ K * ∑ i, R i := by
  classical
  unfold FixedRowRep at hrep
  obtain ⟨T, hpoint, hsum⟩ := hrep
  have hT (i : Fin q) : ‖T i‖ ≤ K :=
    ContinuousLinearMap.opNorm_le_bound (T i) hK (hpoint i)
  let g (i : Fin q) (x : X₀) := T i (row i x)
  have hg (i : Fin q) : ContDiffOn ℝ r (g i) Ω :=
    (T i).contDiff.comp_contDiffOn (hrow i)
  have hsumreg : ContDiffOn ℝ r (fun x => ∑ i, g i x) Ω := by
    apply ContDiffOn.sum
    intro i _
    exact hg i
  refine ⟨hsumreg.congr hsum, ?_⟩
  intro y hy
  have heq : iteratedFDeriv ℝ r B y = iteratedFDeriv ℝ r (fun x => ∑ i, g i x) y :=
    ((hsum.eventuallyEq_of_mem (hΩ.mem_nhds hy)).iteratedFDeriv ℝ r).eq_of_nhds
  have htriangle : ‖iteratedFDeriv ℝ r (fun x => ∑ i, g i x) y‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ r (g i) y‖ := by
    have hs := NewBatch08.weighted_finset_sum_jet_le Finset.univ hΩ.uniqueDiffOn hy g
      (fun i _ => hg i y hy) (δ := 1) zero_le_one
      (fun i => ‖iteratedFDerivWithin ℝ r (g i) Ω y‖)
      (fun i _ => by simp only [one_pow, one_mul, le_refl])
    simpa only [one_pow, one_mul, iteratedFDerivWithin_of_isOpen _ hΩ hy] using hs
  have hweight : 0 ≤ b^(r-1) := pow_nonneg hb _
  have hi (i : Fin q) : b^(r-1) * ‖iteratedFDeriv ℝ r (g i) y‖ ≤ K * R i := by
    have hd := (T i).norm_iteratedFDeriv_comp_left
      ((hrow i).contDiffAt (hΩ.mem_nhds hy)) (n := r) le_rfl
    have hRi : 0 ≤ R i := (mul_nonneg hweight (norm_nonneg _)).trans (hR i y hy)
    calc
      _ ≤ b^(r-1) * (‖T i‖ * ‖iteratedFDeriv ℝ r (row i) y‖) :=
        mul_le_mul_of_nonneg_left hd hweight
      _ = ‖T i‖ * (b^(r-1) * ‖iteratedFDeriv ℝ r (row i) y‖) := by ring
      _ ≤ ‖T i‖ * R i := mul_le_mul_of_nonneg_left (hR i y hy) (norm_nonneg _)
      _ ≤ K * R i := mul_le_mul_of_nonneg_right (hT i) hRi
  rw [heq]
  calc
    _ ≤ b^(r-1) * ∑ i, ‖iteratedFDeriv ℝ r (g i) y‖ :=
      mul_le_mul_of_nonneg_left htriangle hweight
    _ = ∑ i, b^(r-1) * ‖iteratedFDeriv ℝ r (g i) y‖ := Finset.mul_sum ..
    _ ≤ ∑ i, K * R i := Finset.sum_le_sum fun i _ => hi i
    _ = K * ∑ i, R i := (Finset.mul_sum ..).symm

section FixedShapeOperators

set_option backward.isDefEq.respectTransparency false

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

private abbrev shapeReadEntries (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)
private abbrev shapeReadForm (d : ℕ) := E d →L[ℝ] E d →L[ℝ] ℝ

private local instance readDualSemi (d : ℕ) : SeminormedAddCommGroup (E d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E d) (F := ℝ)
private local instance readFormSemi (d : ℕ) : SeminormedAddCommGroup (shapeReadForm d) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E d) (F := E d →L[ℝ] ℝ)
private local instance readColumnsSemi (d k : ℕ) :
    SeminormedAddCommGroup (E k →L[ℝ] shapeReadEntries d) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E k) (F := shapeReadEntries d)
private local instance readInsertSemi (d k : ℕ) :
    SeminormedAddCommGroup (shapeReadForm d →L[ℝ] E k →L[ℝ] shapeReadEntries d) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := shapeReadForm d) (F := E k →L[ℝ] shapeReadEntries d)
private local instance readFinalSemi (d k : ℕ) :
    SeminormedAddCommGroup (shapeReadForm d →L[ℝ] S →L[ℝ] E k) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := shapeReadForm d) (F := S →L[ℝ] E k)
private local instance readPostSemi (d k : ℕ) :
    SeminormedAddCommGroup ((E k →L[ℝ] shapeReadEntries d) →L[ℝ] S →L[ℝ] E k) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E k →L[ℝ] shapeReadEntries d) (F := S →L[ℝ] E k)

private theorem exists_shape_adjoint_reader (q : ℕ) (Jj : S →L[ℝ] shapeReadEntries n) :
    ∃ P : (E q →L[ℝ] shapeReadEntries n) →L[ℝ] (S →L[ℝ] E q),
      (∀ A, P A = A.adjoint.comp Jj) ∧ ‖P‖ ≤ ‖Jj‖ := by
  let adj : (E q →L[ℝ] shapeReadEntries n) →L[ℝ] (shapeReadEntries n →L[ℝ] E q) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E q)
      (F := shapeReadEntries n)).toLinearIsometry.toContinuousLinearMap
  let P := (ContinuousLinearMap.precomp (E q) Jj).comp adj
  refine ⟨P, fun _ => rfl, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro A
  change ‖A.adjoint.comp Jj‖ ≤ ‖Jj‖ * ‖A‖
  calc
    _ ≤ ‖A.adjoint‖ * ‖Jj‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map, mul_comm]

private theorem exists_shape_entry_insertion (n q : ℕ) :
    ∃ L : Fin q → shapeReadForm n →L[ℝ] (E q →L[ℝ] shapeReadEntries n),
      (∀ i W v, L i W v = (v i) • bilinearEntries n W) ∧
      ∀ i, ‖L i‖ ≤ Real.sqrt (n : ℝ) := by
  let coord : Fin q → E q →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin q => ℝ)
  let ins (i : Fin q) := ContinuousLinearMap.smulRightL ℝ (E q) (shapeReadEntries n) (coord i)
  let L (i : Fin q) := (ins i).comp (bilinearEntries n)
  refine ⟨L, fun _ _ _ => rfl, ?_⟩
  intro i
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro W
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg W))
  intro v
  change ‖(v i) • (bilinearEntries n W)‖ ≤ (Real.sqrt (n : ℝ) * ‖W‖) * ‖v‖
  rw [norm_smul]
  exact (mul_le_mul (PiLp.norm_apply_le v i) (NewBatch09.norm_bilinearEntries_le n W)
    (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)

private theorem exists_priced_shape_row_operators (q : ℕ) (Jj : S →L[ℝ] shapeReadEntries n) :
    ∃ T : Fin q → shapeReadForm n →L[ℝ] (S →L[ℝ] E q),
      (∀ (i : Fin q) (W : shapeReadForm n),
        ‖T i W‖ ≤ (1 + ‖Jj‖ * Real.sqrt (n : ℝ)) * ‖W‖) ∧
      ∀ (A : E q →L[ℝ] shapeReadEntries n) (W : Fin q → shapeReadForm n),
        (∀ v : E q, A v = ∑ i, (v i) • bilinearEntries n (W i)) →
        A.adjoint.comp Jj = ∑ i, T i (W i) := by
  classical
  obtain ⟨P, hPeval, _⟩ := exists_shape_adjoint_reader (n := n) q Jj
  obtain ⟨L, hLeval, _⟩ := exists_shape_entry_insertion n q
  refine ⟨fun i => P.comp (L i), ?_, ?_⟩
  · intro i W
    have hLW : ‖L i W‖ ≤ Real.sqrt (n : ℝ) * ‖W‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg W))
      intro v
      rw [hLeval i W v, norm_smul]
      exact (mul_le_mul (PiLp.norm_apply_le v i) (NewBatch09.norm_bilinearEntries_le n W)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    change ‖P (L i W)‖ ≤ _
    rw [hPeval (L i W)]
    calc
      _ ≤ ‖(L i W).adjoint‖ * ‖Jj‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖L i W‖ * ‖Jj‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ (Real.sqrt (n : ℝ) * ‖W‖) * ‖Jj‖ :=
        mul_le_mul_of_nonneg_right hLW (norm_nonneg _)
      _ = (‖Jj‖ * Real.sqrt (n : ℝ)) * ‖W‖ := by ring
      _ ≤ (1 + ‖Jj‖ * Real.sqrt (n : ℝ)) * ‖W‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg W)
  · intro A W hA
    have hcols : A = ∑ i, L i (W i) := by
      apply ContinuousLinearMap.ext
      intro v
      rw [hA v, _root_.sum_apply]
      exact Finset.sum_congr rfl (fun i _ => (hLeval i (W i) v).symm)
    calc
      A.adjoint.comp Jj = P A := (hPeval A).symm
      _ = P (∑ i, L i (W i)) := congrArg P hcols
      _ = ∑ i, (P.comp (L i)) (W i) := by
        simp only [map_sum, ContinuousLinearMap.comp_apply]

private theorem exists_actual_shape_row_geometry {n q N : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (μ : ℝ) (Ω : Set (E n)) (F : E n → E N)
    (frame : E n → E q →L[ℝ] E N) (strength : E n → E q →L[ℝ] E q)
    (B : E n → S →L[ℝ] E q)
    (hshape : ∀ y ∈ Ω, ∀ v z : E n,
      B y (j.symm (symmetricSquareProduct (E n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ F) y v z))) :
    let U := fun (i : Fin q) (x : E n) =>
      frame x (strength x (EuclideanSpace.single i (1 : ℝ)))
    FixedRowRep (D := E n) (Y := shapeReadForm n) (Z := S →L[ℝ] E q) (q := q)
      (1 + ‖actualStressMatrixReading j‖ * Real.sqrt (n : ℝ))
      Ω B (fun i => normalizedNormalShapeRow μ F (U i)) := by
  classical
  intro U
  unfold FixedRowRep
  let row (i : Fin q) := normalizedNormalShapeRow μ F (U i)
  obtain ⟨T, hT, hrepr⟩ := exists_priced_shape_row_operators (n := n) q (actualStressMatrixReading j)
  refine ⟨T, hT, ?_⟩
  intro y hy
  calc
    B y = (normalRowEntryMap μ F U y).adjoint.comp (actualStressMatrixReading j) :=
      actualShapeMap_eq_adjoint_entry_map j μ F frame strength B y (hshape y hy)
    _ = ∑ i, T i (row i y) := by
      apply hrepr (normalRowEntryMap μ F U y) (fun i => row i y)
      intro v
      rw [normalRowEntryMap_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (bilinearEntries n).map_smul (v i) (row i y)

end FixedShapeOperators

set_option diagnostics true in
set_option maxHeartbeats 1000000 in
theorem exists_actual_shape_map_jet_bound_of_normalized_row_bounds
    {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q N r : ℕ) (b μ : ℝ), 1 ≤ r → 0 ≤ b →
      ∀ (Ω : Set (E n)), IsOpen Ω → ∀ (F : E n → E N)
        (frame : E n → E q →L[ℝ] E N) (strength : E n → E q →L[ℝ] E q)
        (B : E n → S →L[ℝ] E q),
      (∀ y ∈ Ω, ∀ v z : E n,
        B y (j.symm (symmetricSquareProduct (E n) v z)) =
          μ⁻¹ • ((frame y).comp (strength y)).adjoint
            ((LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ.starProjection
              (fderiv ℝ (fderiv ℝ F) y v z))) →
      let U := fun (i : Fin q) (y : E n) =>
        frame y (strength y (EuclideanSpace.single i (1 : ℝ)))
      ∀ R : Fin q → ℝ,
        (∀ i, ContDiffOn ℝ r (normalizedNormalShapeRow μ F (U i)) Ω) →
        (∀ i, ∀ y ∈ Ω, b^(r-1) * ‖iteratedFDeriv ℝ r
          (normalizedNormalShapeRow μ F (U i)) y‖ ≤ R i) →
        ContDiffOn ℝ r B Ω ∧ ∀ y ∈ Ω,
          b^(r-1) * ‖iteratedFDeriv ℝ r B y‖ ≤ K * ∑ i, R i := by
  classical
  let Jj := actualStressMatrixReading j
  let K := 1 + ‖Jj‖ * Real.sqrt (n : ℝ)
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (norm_nonneg Jj) (Real.sqrt_nonneg _))
  refine ⟨K, hK, ?_⟩
  intro q N r b μ _hr hb Ω hΩ F frame strength B hshape U R hrow hR
  let row (i : Fin q) := normalizedNormalShapeRow μ F (U i)
  exact finite_linear_rows_jet_bound
    (X₀ := E n) (Y₀ := shapeReadForm n) (Z₀ := S →L[ℝ] E q)
    (q := q) (r := r) (b := b) (K := K)
    hΩ hb B row R hK.le
    (exists_actual_shape_row_geometry j μ Ω F frame strength B hshape) hrow hR

end CriticalEmbedding.ThirdBatch09
