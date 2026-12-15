import CriticalEmbedding.Convergence.PhysicalPrimaryTransportBridge
import CriticalEmbedding.Coefficients.NativeComparisonPrices

/-! Normal transport on a reached segment.  Recover the full second form
from the actual held frame, rather than dividing the ambient Hessian.
The only scale in the derivative prices is the paid carrier width. -/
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
private abbrev reachedMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev reachedMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev reachedMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] reachedMapNorm reachedMapSeminorm reachedMapSpace

private abbrev reachedMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev reachedMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := reachedMapNorm A B
  infer_instance

attribute [local instance 2300] reachedMapOpNorm reachedMapTopology

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {k : ℕ}
local notation "Nm" => E k

private abbrev reachedHessGroup (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E (criticalDim n)) :=
  reachedMapNorm (E n) (E n →L[ℝ] E (criticalDim n))

private abbrev reachedHessSpace (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E (criticalDim n)) :=
  reachedMapSpace (E n) (E n →L[ℝ] E (criticalDim n))

attribute [local instance 2500] reachedHessGroup reachedHessSpace

private theorem fixedPrice {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : U →L[ℝ] V) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {m : ℕ} {d : Pos} {O Z : Set X}, IsOpen O → Z ⊆ O →
      ∀ {f : X → U} {p : ℝ}, ForcingJet m d O Z f p → ForcingJet m d O Z (fun x => T (f x)) (c*p) := by
  refine ⟨‖T‖, norm_nonneg T, ?_⟩
  intro m d O Z op inside f p h
  exact ForcingJet.linear op inside T h

private theorem applyJet {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {J : ℕ} {d : Pos} {O Z : Set X}
    (ho : IsOpen O) (hz : Z ⊆ O) {F : X → V →L[ℝ] W} {g : X → V} {C D₀ : ℝ}
    (hF : ForcingJet J d O Z F C) (hg : ForcingJet J d O Z g D₀) :
    ForcingJet J d O Z (fun x ↦ F x (g x)) ((2:ℝ)^J*C*D₀) :=
  ForcingJet.bilinear ho hz (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
    ContinuousLinearMap.norm_id_le hF hg

private theorem composeJet
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {b : Pos} {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    {f : X → (V →L[ℝ] W)} {g : X → (U →L[ℝ] V)} {c d : ℝ}
    (hf : ForcingJet N b Ω Z f c) (hg : ForcingJet N b Ω Z g d) :
    ForcingJet N b Ω Z (fun x => (f x).comp (g x)) ((2 : ℝ)^N * c * d) :=
  ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ U V W)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) hf hg

/-- Projection derivative from the full normalized second-form jet at
the actual carrier scale.  The constant precedes both μ and b. -/
theorem exists_projection_derivative (n N : ℕ) (a L P : ℝ)
    (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ («G» : E n → E (criticalDim n)) (μ : ℝ) (b : Pos)
      (Ω Z : Set (E n)), IsOpen Ω → Z ⊆ Ω →
      ContDiffOn ℝ ∞ «G» Ω → (∀ x ∈ Ω, Injective (fderiv ℝ «G» x)) →
      (∀ x ∈ Z, ∀ v, a^2*‖v‖^2 ≤ ‖fderiv ℝ «G» x v‖^2) →
      (∀ d ≤ N, ∀ x ∈ Z, (b : ℝ)^d*‖iteratedFDeriv ℝ (d+1) «G» x‖ ≤ L) →
      ForcingJet N b Ω Z (fun x ↦ μ⁻¹ • nativeSecondFormArray «G» x) P →
      let proj := fun x ↦ (LinearMap.range (fderiv ℝ «G» x).toLinearMap)ᗮ.starProjection
      ForcingJet N b Ω Z (μ⁻¹ • fderiv ℝ proj) C := by
  let c := a^2
  let K := slowInverseMajorant c⁻¹ ((2:ℝ)^N*L^2) N
  let dual := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E (criticalDim n)) (F := E (criticalDim n))).toContinuousLinearEquiv.toContinuousLinearMap
  let symmOp := (ContinuousLinearMap.compL ℝ (E n) _ _) dual
  let read := (ContinuousLinearMap.compL ℝ (E (criticalDim n)) (E n) (E (criticalDim n))).flip
  obtain ⟨r,hr,payRead⟩ := fixedPrice (n := n)
    (U := E (criticalDim n) →L[ℝ] E n)
    (V := (E n →L[ℝ] E (criticalDim n)) →L[ℝ] E (criticalDim n) →L[ℝ] E (criticalDim n)) read
  obtain ⟨r',hr',paySymm⟩ := fixedPrice (n := n)
    (U := E n →L[ℝ] E (criticalDim n) →L[ℝ] E (criticalDim n))
    (V := E n →L[ℝ] E (criticalDim n) →L[ℝ] E (criticalDim n)) symmOp
  let C₁ := (2:ℝ)^N*(r*((2:ℝ)^N*K*L))*(max 0 P)
  have hc : 0 < c := sq_pos_of_pos ha
  have hK : 0 ≤ K := slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (by positivity) N
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
    (mul_nonneg hr (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hK) hL)))
    (le_max_left _ _)
  refine ⟨C₁+r'*C₁,add_nonneg hC₁ (mul_nonneg hr' hC₁),?_⟩
  intro «G» μ b Ω Z op inside reg imm floor pos room proj
  let A := fderiv ℝ «G»
  let I₀ := fun x ↦ ((A x).adjoint.comp (A x)).inverse
  let left := fun x ↦ (I₀ x).comp (A x).adjoint
  let II := fun x ↦ μ⁻¹ • nativeSecondFormArray «G» x
  let adj := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E n) (F := E (criticalDim n))).toContinuousLinearEquiv.toContinuousLinearMap
  have sa : ContDiffOn ℝ ∞ A Ω := reg.fderiv_of_isOpen op (m := ∞) (by simp)
  have sAdj : ContDiffOn ℝ ∞ (fun x ↦ (A x).adjoint) Ω := adj.contDiff.comp_contDiffOn sa
  have prices (d : ℕ) (hd : d ≤ N) (x : E n) (hx : x ∈ Z) : (b : ℝ)^d*‖iteratedFDeriv ℝ d A x‖ ≤ L := by
    change (b : ℝ)^d*‖iteratedFDeriv ℝ d (fderiv ℝ «G») x‖ ≤ L
    rw [norm_iteratedFDeriv_fderiv]
    exact pos d hd x hx
  obtain ⟨smoothInv,invPrices⟩ := actual_gram_inverse_slow_jets_on_samples A Ω Z op inside sa imm
    N b c L b.property hc hL floor prices
  have invJet : ForcingJet N b Ω Z I₀ K := ⟨smoothInv,smoothInv.of_le (by simp),hK,invPrices⟩
  have adjJet : ForcingJet N b Ω Z (fun x ↦ (A x).adjoint) L :=
    ⟨sAdj,sAdj.of_le (by simp),hL,actual_adjoint_slow_jets A N b L Z prices⟩
  have leftJet : ForcingJet N b Ω Z left ((2:ℝ)^N*K*L) :=
    composeJet (n := n) op inside invJet adjJet
  have iiJet : ForcingJet N b Ω Z II (max 0 P) := room.increase (le_max_right _ _)
  let S₁ := fun x ↦ (read (left x)).comp (II x)
  have first : ForcingJet N b Ω Z S₁ C₁ :=
    composeJet (n := n) op inside (payRead op inside leftJet) iiJet
  have result := ForcingJet.sub op inside (ForcingJet.neg op inside first) (paySymm op inside first)
  apply ForcingJet.congr op inside result
  intro x hx
  apply ContinuousLinearMap.ext
  intro u
  let C₀ := ((proj x).comp (fderiv ℝ (fderiv ℝ «G») x u)).comp (left x)
  have deriv : fderiv ℝ proj x u = -C₀-dual C₀ := native_normal_projection_derivative_eq «G» op reg imm x hx u
  have scale : S₁ x u = μ⁻¹ • C₀ := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  change μ⁻¹ • fderiv ℝ proj x u = -(S₁ x u)-dual (S₁ x u)
  rw [deriv,smul_sub,smul_neg,← dual.map_smul,← scale]

private abbrev reachedDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] reachedDualSeminorm

private abbrev reachedFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev reachedFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] reachedFormNorm reachedFormSeminorm

private abbrev reachedFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] reachedFormSpace

/-- The physical stress product, in the original finite-dimensional
coordinates.  In particular there is no choice of a new normal frame. -/
private def pairLift (j : S ≃ₗ[ℝ] SymmetricSquare X) : X →L[ℝ] X →L[ℝ] S :=
  let q := j.symm.toLinearMap.comp (symmetricSquareQuotient X)
  let t := TensorProduct.mk ℝ X X
  let L : X →ₗ[ℝ] (X →L[ℝ] S) :=
    { toFun := fun u ↦ (q.comp (t u)).toContinuousLinearMap
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        change q (t (u+v) w) = q (t u w) + q (t v w)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro c u
        apply ContinuousLinearMap.ext
        intro w
        change q (t (c • u) w) = c • q (t u w)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  L.toContinuousLinearMap

private def readPair (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    (S →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X →L[ℝ] Y) :=
  let L : (S →L[ℝ] Y) →ₗ[ℝ] (X →L[ℝ] X →L[ℝ] Y) :=
    { toFun := fun A ↦ (ContinuousLinearMap.compL ℝ X S Y A).comp (pairLift j)
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        rfl
      map_smul' := by
        intro c A
        apply ContinuousLinearMap.ext
        intro u
        apply ContinuousLinearMap.ext
        intro v
        rfl }
  L.toContinuousLinearMap

section Fields

/-- Full rank of the paid material row implies injectivity of the very
same strengthened frame on the open domain, not only at samples. -/
private theorem held_injective
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    {N : ℕ} {b : Pos} {«G» : X → Y} {frame : X → (E k) →L[ℝ] Y}
    {strength : X → (E k) →L[ℝ] (E k)} {O Z : Set X}
    (geo : PhysicalSourceRowGeometry j μ «G» frame strength O Z b b N cG G₀ R₀ R_B F₀ E₀)
    (y : X) (hy : y ∈ O) : Injective ((frame y).comp (strength y)) := by
  let K := (frame y).comp (strength y)
  let B := physicalMaterialShapeRow j μ «G» frame strength y
  intro u w₀ eq
  let v : E k := u - w₀
  have hv : K v = 0 := by
    change K u = K w₀ at eq
    exact (map_sub K u w₀).trans (sub_eq_zero.mpr eq)
  let l : E k →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (E k) v
  let r := (l.comp B).toLinearMap.comp j.symm.toLinearMap
  have zero : r.comp (symmetricSquareQuotient X) = 0 := by
    apply TensorProduct.ext'
    intro a b'
    change inner ℝ v (B (j.symm (symmetricSquareProduct X a b'))) = 0
    have read : B (j.symm (symmetricSquareProduct X a b')) =
        μ⁻¹ • K.adjoint (nativeSecondFormArray «G» y a b') := geo.reading y hy a b'
    rw [read,real_inner_smul_right,K.adjoint_inner_right,hv,inner_zero_left,mul_zero]
  have kill (p : SymmetricSquare X) : r p = 0 := by
    induction p using Submodule.Quotient.induction_on with
    | _ p => exact DFunLike.congr_fun zero p
  obtain ⟨w,hw⟩ := geo.onto y hy v
  change B w = v at hw
  have z := kill (j w)
  change inner ℝ v (B (j.symm (j w))) = 0 at z
  rw [j.symm_apply_apply,hw] at z
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp z)

/-- At full codimension K (K* K)⁻¹ B recovers the entire divided normal
second form.  This identity uses the actual measured row on the open
domain and does not follow from frame agreement at one sample. -/
private theorem same_frame_recovery
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    {N : ℕ} {b : Pos} {«G» : X → Y} {frame : X → (E k) →L[ℝ] Y}
    {strength : X → (E k) →L[ℝ] (E k)} {O Z : Set X}
    (geo : PhysicalSourceRowGeometry j μ «G» frame strength O Z b b N cG G₀ R₀ R_B F₀ E₀)
    (dim : finrank ℝ Y ≤ finrank ℝ X + finrank ℝ Nm)
    (y : X) (hy : y ∈ O) :
    let K := (frame y).comp (strength y)
    let B := physicalMaterialShapeRow j μ «G» frame strength y
    μ⁻¹ • nativeSecondFormArray «G» y = readPair j ((freeGramRightInverse K).comp B) := by
  intro K B
  have inj : Injective K := held_injective geo y hy
  have full : K.range = firstJetNormal (fderiv ℝ «G» y) := by
    have turn := (fderiv ℝ «G» y).range.finrank_add_finrank_orthogonal
    have tangent := LinearMap.finrank_range_of_inj
      (f := (fderiv ℝ «G» y).toLinearMap) (geo.immersion y hy)
    change finrank ℝ (LinearMap.range (fderiv ℝ «G» y).toLinearMap) + finrank ℝ (firstJetNormal (fderiv ℝ «G» y)) = finrank ℝ Y at turn
    rw [tangent] at turn
    exact Submodule.eq_of_le_of_finrank_le
      (by rintro _ ⟨v,rfl⟩; exact geo.normal y hy v)
      ((Nat.le_of_add_le_add_left (turn.le.trans dim)).trans
        (LinearMap.finrank_range_of_inj (f := K.toLinearMap) inj).symm.le)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  let w := μ⁻¹ • nativeSecondFormArray «G» y u v
  have hw : w ∈ K.range := by
    rw [full]
    exact (firstJetNormal (fderiv ℝ «G» y)).smul_mem μ⁻¹
      (Submodule.starProjection_apply_mem _ (fderiv ℝ (fderiv ℝ «G») y u v))
  have read : B (j.symm (symmetricSquareProduct X u v)) = K.adjoint w := by
    change _ = K.adjoint (μ⁻¹ • nativeSecondFormArray «G» y u v)
    rw [map_smul]
    exact geo.reading y hy u v
  change w = freeGramRightInverse K (B (j.symm (symmetricSquareProduct X u v)))
  rw [read]
  obtain ⟨t,ht⟩ := hw
  change K t = w at ht
  rw [← ht]
  let M := K.adjoint.comp K
  have hM : M.IsInvertible := (frame_gram_positive_invertible K inj).2.2
  change K t = K (M.inverse (M t))
  exact congrArg K (hM.bijective.1 (hM.self_apply_inverse (M t)).symm)

end Fields

/-- Price the full normalized curvature from the existing scaled row
jets, their zeroth-order price, and a conorm of the held frame. -/
theorem exists_full_normal_jet (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (N : ℕ) (δ B₀ R₀ F₀ E₀ : ℝ) (hδ : 0 < δ) (hB : 0 ≤ B₀)
    (hR : 0 ≤ R₀) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (b : Pos), (b:ℝ) ≤ 1 → ∀ (μ cG G₀ R_B : ℝ) («G» : X → Y)
      (frame : X → Nm →L[ℝ] Y) (strength : X → Nm →L[ℝ] Nm) (O Z : Set X),
      IsOpen O → Z ⊆ O → finrank ℝ Y ≤ finrank ℝ X + finrank ℝ Nm →
      PhysicalSourceRowGeometry j μ «G» frame strength O Z b b N cG G₀ R₀ R_B F₀ E₀ →
      (∀ y ∈ Z, ‖physicalMaterialShapeRow j μ «G» frame strength y‖ ≤ B₀) →
      (∀ y ∈ Z, ∀ v, δ*‖v‖ ≤ ‖frame y (strength y v)‖) →
      ForcingJet N b O Z (fun y ↦ μ⁻¹ • nativeSecondFormArray «G» y) P := by
  let L := (2:ℝ)^N*F₀*E₀
  let U := (2:ℝ)^N*L*slowInverseMajorant (δ^2)⁻¹ ((2:ℝ)^N*L^2) N
  let rate := B₀ + ‖Coefficients.ReachedShape.assembleShapeRows k j‖ * R₀
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg (by positivity) hF) hE
  have hd := sq_pos_of_pos hδ
  have hu : 0 ≤ U := mul_nonneg (mul_nonneg (by positivity) hL)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hd.le) (by positivity) N)
  have hD : 0 ≤ rate := add_nonneg hB
    (mul_nonneg (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows k j)) hR)
  obtain ⟨r,hr,read⟩ := fixedPrice (n := n) (U := S →L[ℝ] Y) (V := X →L[ℝ] X →L[ℝ] Y)
    (readPair j)
  refine ⟨r*((2:ℝ)^N*U*rate),
    mul_nonneg hr (mul_nonneg (mul_nonneg (by positivity) hu) hD),?_⟩
  intro b hb μ cG G₀ R_B «G» frame strength O Z op inside dim geo base floor
  let K := fun y ↦ (frame y).comp (strength y)
  have inj : ∀ y ∈ O, Injective (K y) := held_injective geo
  obtain ⟨smooth,paid⟩ := geo.strengthenedFrame_jets op inside hF hE
  have gain (y : X) (hy : y ∈ Z) (v : Nm) : δ^2*‖v‖^2 ≤ ‖K y v‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hδ.le (norm_nonneg v)) (floor y hy v) 2
  obtain ⟨reg,prices⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    K O Z op inside smooth inj N b (δ^2) L b.property hd hL gain paid.2.2
  have inverse : ForcingJet N b O Z (fun y ↦ freeGramRightInverse (K y)) U :=
    ⟨reg,reg.of_le (by simp),hu,prices⟩
  have row := primary_material_row_jet j geo op inside hb hR hB base
  have paidPair := read op inside (composeJet op inside inverse row)
  exact ForcingJet.congr op inside paidPair (same_frame_recovery geo dim)

section Terminal
open GlobalEmbedding.NormalPolar Coefficients.FlagStarRows.SmallPaths
variable {Reg Label Donor Copy : Type*} [Fintype Label] [Fintype Donor] [Fintype Copy] {d₀ : ℕ}
local notation "Win" => Window Reg Label Donor Copy n d₀ (criticalDim n)

/-- The installed image proves the dimension inequality, without an
extra codimension premise or a lower estimate for the old derivative. -/
private theorem old_image_dim (w : Win) (f : OldFrame n (criticalDim n) k) (z : X)
    (image : LinearMap.range (f.frame z).toLinearMap = firstJetNormal (fderiv ℝ w.old z)) :
    finrank ℝ Y ≤ finrank ℝ X + finrank ℝ Nm := by
  have turn := (fderiv ℝ w.old z).range.finrank_add_finrank_orthogonal
  change finrank ℝ (LinearMap.range (fderiv ℝ w.old z).toLinearMap) +
    finrank ℝ (firstJetNormal (fderiv ℝ w.old z)) = finrank ℝ Y at turn
  rw [← image] at turn
  have old := (fderiv ℝ w.old z).toLinearMap.finrank_range_add_finrank_ker
  have normal := (f.frame z).toLinearMap.finrank_range_add_finrank_ker
  exact turn.ge.trans (Nat.add_le_add
    ((Nat.le_add_right _ _).trans old.le)
    ((Nat.le_add_right _ _).trans normal.le))

/-- The paid initial normals refer to the centered native graph, whereas
the physical row uses the uncentered reference map.  Their tangent maps
are equal as functions, not just at one observation. -/
theorem centered_derivative {«ι» M : Type*} [Fintype «ι»]
    [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : Pos) (F : M → Y) (i : «ι») :
    fderiv ℝ (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) =
      fderiv ℝ (nativeReferenceMap A c s F i) := by
  let a := (s:ℝ)⁻¹ • F ((A.chart i).symm (c i))
  have centered : nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s =
      fun y ↦ nativeReferenceMap A c s F i y - a := by
    funext y
    exact smul_sub ((s:ℝ)⁻¹) _ _
  rw [centered]
  funext y
  exact fderiv_sub_const a

/-- This is the samplewise, order-zero input of the folded normal
envelope and charged double normal mode.  All samples are allowed,
including an empty set.  The price is chosen before even the width,
window or order of the supplied source geometry. -/
theorem exists_reached_normal_value_price {M : Type*}
    [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M] [T2Space M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (D₁ C₀ R₀ F₀ E₀ : ℝ)
    (hD : 1 ≤ D₁) (hrow : 0 ≤ C₀) (hR : 0 ≤ R₀) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (w : Win), w.C = D₁ →
      ∀ {«ι» : Type*} [Fintype «ι»] (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
        (i : «ι») (F : M → Y) (f : OldFrame n (criticalDim n) k) (b : Pos), (b:ℝ) ≤ 1 →
      ∀ (O Z : Set X) (N : ℕ) (cG G₀ R_B : ℝ),
      let f₀ := nativeReferenceMap site.atlas site.center site.scale F i
      let centered := nativePosition (F ∘ ((site.atlas.chart i).symm : X → M)) (site.center i) site.scale
      let «G» := site.G ∘ ((site.chart i).symm : X → M)
      let frame := carrierTransportedFrame f₀ «G» (terminalCarrierFrame w f)
      let strength := terminalHeldStrength f w.C
      IsOpen O → Z ⊆ O →
      PhysicalSourceRowGeometry j site.slope «G» frame strength O Z b b N cG G₀ R₀ R_B F₀ E₀ →
      (∀ i : Fin k, ∀ y ∈ Z,
        ‖normalizedNormalShapeRow site.slope «G» (physicalShapeColumns frame strength i) y‖ ≤ C₀) →
      (∀ y ∈ Z, LinearMap.range (f.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y) ∧
        (∀ i : Fin k, f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1) ∧
        fderiv ℝ centered y = fderiv ℝ (w.old+w.Z) y) →
      ∀ x ∈ Z, ‖site.slope⁻¹ • nativeSecondFormArray «G» x‖ ≤ P := by
  let A := Coefficients.ReachedShape.assembleShapeRows k j
  have hδ : 0 < D₁⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hD)
  obtain ⟨P,hP,curvature⟩ :=
    exists_full_normal_jet (k := k) j 0 D₁⁻¹ (‖A‖*C₀) R₀ F₀ E₀
      hδ (mul_nonneg (norm_nonneg A) hrow) hR hF hE
  refine ⟨P,hP,?_⟩
  intro w hCeq «ι» _ site i F f b hb O Z N cG G₀ R_B f₀ centered «G» frame strength op inside geo rowZero old x hx
  have hw : 1 ≤ w.C := by rw [hCeq]; exact hD
  have dim := old_image_dim w f x (old x hx).1
  have bRow (y : X) (hy : y ∈ Z) :
      ‖physicalMaterialShapeRow j site.slope «G» frame strength y‖ ≤ ‖A‖*C₀ := by
    rw [Coefficients.ReachedShape.assembled_material_shape]
    apply (A.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
    exact (pi_norm_le_iff_of_nonneg hrow).mpr (fun i ↦ rowZero i y hy)
  have gain (y : X) (hy : y ∈ Z) (v : Nm) : D₁⁻¹*‖v‖ ≤ ‖frame y (strength y v)‖ := by
    obtain ⟨image,cut,middle⟩ := old y hy
    have mid : fderiv ℝ f₀ y = fderiv ℝ (w.old+w.Z) y := by
      have derivatives : fderiv ℝ centered = fderiv ℝ f₀ :=
        centered_derivative site.atlas site.center site.scale F i
      exact (congrFun derivatives y).symm.trans middle
    have inj := held_injective geo y (inside hy)
    obtain ⟨_,two⟩ := terminal_frame_from_funded_normals w f f₀ «G» y hw image cut mid inj
    rw [← hCeq]
    exact (two v).1
  have paid := curvature b hb site.slope cG G₀ R_B «G» frame strength O Z op inside dim
    (geo.lower (Nat.zero_le N)) bRow gain
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using paid.budget.2.2 0 le_rfl x hx

/-- The two polar transports act on the original funded normal columns.
The lower floor on the entire segment follows from the old image, the
ordinary cutoff and the centered derivative on that segment; no short
segment, divided ambient Hessian or separately paid floor is needed. -/
theorem exists_reached_normalSynthesis_lowered_taylor_jets
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (Q : ℕ) (a D₁ G₀ C₀ R₀ R_B F₀ E₀ : ℝ)
    (ha : 0 < a) (hG : 0 ≤ G₀) (hrow : 0 ≤ C₀)
    (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hD : 1 ≤ D₁) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (w : Win), w.C = D₁ → 0 < w.μ →
      ∀ (f : OldFrame n (criticalDim n) k) (f₀ «G» : X → Y) (τ : X → StrongDual ℝ S)
      (b d : Pos), (d:ℝ) ≤ b → (b:ℝ) ≤ 1 → ∀ (z V : X) (O : Set X) (fee : ℝ),
      let μ := w.μ
      let frame := carrierTransportedFrame f₀ «G» (terminalCarrierFrame w f)
      let strength := terminalHeldStrength f w.C
      let x := z+(d:ℝ) • V
      let seg := segment ℝ z x
      let ν := fun y ↦ normalSynthesisMap j μ «G» frame strength y (τ y)
      let err := fun y ↦ ν y-frechetTaylor ν Q z (y-z)
      let W := (2:ℝ)^(Q+1)*B*fee
      let D₀ := μ*(C*max (b:ℝ) ‖x-z‖)
      let R := ((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1)
      let fixed := ((2:ℝ)^(Q+1)*D₀*W)*R
      IsOpen O → seg ⊆ O →
      PhysicalSourceRowGeometry j μ «G» frame strength O seg b b (Q+1) (a^2) G₀ R₀ R_B F₀ E₀ →
      (∀ i : Fin k, ∀ y ∈ O,
        ‖normalizedNormalShapeRow μ «G» (physicalShapeColumns frame strength i) y‖ ≤ C₀) →
      (∀ y ∈ seg, LinearMap.range (f.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y) ∧
        (∀ i : Fin k, f.kind i = .ordinary → 0 ≤ f.cutoff i y ∧ f.cutoff i y ≤ 1) ∧
        fderiv ℝ f₀ y = fderiv ℝ (w.old+w.Z) y) →
      ForcingJet (Q+1) b O seg τ fee →
      ForcingJet Q d O {x} err (W*R) ∧
        ForcingJet Q d O {x} (fun y ↦ (fderiv ℝ «G» x).adjoint (err y)) (G₀*fixed) ∧
        ForcingJet Q d O {x} (primaryLowered «G» err) ((2:ℝ)^Q*G₀*(fixed+(2:ℝ)^Q*D₀*(W*R))) := by
  let B₀ := ‖Coefficients.ReachedShape.assembleShapeRows k j‖*C₀
  have hB : 0 ≤ B₀ := mul_nonneg (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows k j)) hrow
  have hδ : 0 < D₁⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hD)
  obtain ⟨B,hB',synthesize⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet (k := k) j (Q+1) B₀ R₀ R_B F₀ E₀ hB hR hright hF hE
  obtain ⟨P,_,curvature⟩ :=
    exists_full_normal_jet (k := k) j Q D₁⁻¹ B₀ R₀ F₀ E₀ hδ hB hR hF hE
  obtain ⟨C,hC,project⟩ := exists_projection_derivative n Q a G₀ P ha hG
  refine ⟨C,B,hC,hB',?_⟩
  intro w hCeq hμ f f₀ «G» τ b d db hb z V O fee μ frame strength x seg ν err W D₀ R fixed
    op inside geo rowZero old covector
  have bRow (y : X) (hy : y ∈ seg) : ‖physicalMaterialShapeRow j μ «G» frame strength y‖ ≤ B₀ := by
    let A := Coefficients.ReachedShape.assembleShapeRows k j
    rw [Coefficients.ReachedShape.assembled_material_shape]
    apply (A.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
    exact (pi_norm_le_iff_of_nonneg hrow).mpr (fun i ↦ rowZero i y (inside hy))
  have hw : 1 ≤ w.C := by rw [hCeq]; exact hD
  have dim := old_image_dim w f z (old z (left_mem_segment ℝ z x)).1
  have gain (y : X) (hy : y ∈ seg) (v : Nm) : D₁⁻¹*‖v‖ ≤ ‖frame y (strength y v)‖ := by
    obtain ⟨image,cut,middle⟩ := old y hy
    have inj := held_injective geo y (inside hy)
    obtain ⟨_,two⟩ := terminal_frame_from_funded_normals w f f₀ «G» y hw image cut middle inj
    rw [← hCeq]
    exact (two v).1
  have paid := curvature b hb μ (a^2) G₀ R_B «G» frame strength O seg op inside dim
    (geo.lower (by omega)) bRow gain
  have synthesis : ForcingJet (Q+1) b O seg (normalSynthesisMap j μ «G» frame strength) B :=
    synthesize b hb μ (a^2) G₀ «G» frame strength O seg op inside geo bRow
  have value : ForcingJet (Q+1) b O seg ν W := applyJet op inside synthesis covector
  have slope := project «G» μ b O seg op inside geo.smooth geo.immersion geo.gram
    (fun r hr ↦ geo.position r (by omega)) paid
  have sg := geo.smooth.fderiv_of_isOpen op (m := ∞) (by simp)
  have tangent : ForcingJet Q b O seg (fderiv ℝ «G») G₀ := by
    refine ⟨sg,sg.of_le (by simp),hG,?_⟩
    intro r hr y hy
    rw [norm_iteratedFDeriv_fderiv]
    exact geo.position r (by omega) y hy
  have hn : ∀ y ∈ O, ν y ∈ (LinearMap.range (fderiv ℝ «G» y).toLinearMap)ᗮ :=
    fun y hy => geo.normal y hy _
  exact funded_normal_coefficient_lowered_taylor_jets «G» ν μ hμ Q b d db z V op geo.smooth geo.immersion
    hn C W G₀ inside slope value tangent

end Terminal

#print axioms exists_projection_derivative
#print axioms exists_full_normal_jet
#print axioms exists_reached_normal_value_price
#print axioms exists_reached_normalSynthesis_lowered_taylor_jets

end ReachedNormal
end CriticalEmbedding.Convergence
end
