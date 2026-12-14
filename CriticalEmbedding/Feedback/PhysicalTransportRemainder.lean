import CriticalEmbedding.Feedback.PhysicalTransportProjection
import CriticalEmbedding.Feedback.PurchasedTransportRemainder

/-!
# A uniform transport price before the physical mark and its phase

Insert the charged source row and the actual projected kernel vector
in the signed remainder. The finite price is chosen from the source
geometry, the bound on both frozen angles and the frequency bound.
Neither a particular mark nor a line segment enters that choice.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation CriticalEmbedding.Phase1
private abbrev heldTransportMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev heldTransportMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev heldTransportMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] heldTransportMapNorm heldTransportMapSeminorm heldTransportMapSpace

private abbrev heldTransportMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev heldTransportMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := heldTransportMapNorm A B
  infer_instance

attribute [local instance 2300] heldTransportMapOpNorm heldTransportMapTopology


variable {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Column" => CriticalEmbedding.E q
local notation "Pos" => {t : ℝ // 0 < t}

open Endpoint CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]

open Endpoint.PrimaryGaussianTransport

local notation "Axis" => (fun i : Fin n ↦ EuclideanSpace.single i (1:ℝ))

open Installation.NativeAccelerationJets Correction.Phase1
private theorem offset_kernel_test (Q : S) :
    ‖(ContinuousLinearMap.apply ℝ S Q : (S →L[ℝ] S) →L[ℝ] S)‖ ≤ ‖Q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro P
  exact (P.le_opNorm Q).trans_eq (mul_comm _ _)

private theorem offset_sign_unit (sign : ℝ) (unit : |sign| ≤ 1) :
    ‖Complex.I*(sign:ℂ)‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact unit

/-- The value of the held test vector and the two fixed angular vectors
are the only mark-dependent factors needed for the common linear price. -/
private theorem signed_transport_linear_bound (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (angular kernel : ℝ) (β : Fin 2 → StrongDual ℝ Model)
    (angles : ∀ a, ‖β a‖ ≤ angular) (Q : S) (vector : ‖Q‖ ≤ kernel)
    (sign : ℝ) (unit : |sign| ≤ 1) (η : StrongDual ℝ Model) :
    let W := ‖Complex.ofRealCLM‖*((‖contractionKernelCovectorOperator j.toLinearMap‖*angular)*kernel)
    ‖transportStressRead j η β Q sign‖ ≤ (W+W)*‖η‖ := by
  intro W
  let contract := contractionKernelCovectorOperator j.toLinearMap
  let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S Q
  let read := fun a : Fin 2 ↦ Complex.ofRealCLM.comp ((mixedStressCovector j η (β a)).comp ev)
  have one (a : Fin 2) : ‖read a‖ ≤ W*‖η‖ := by
    have covector : ‖mixedStressCovector j η (β a)‖ ≤ ‖η‖*(‖contract‖*angular) :=
      (ContinuousLinearMap.opNorm_comp_le η (contract (β a))).trans
        (mul_le_mul_of_nonneg_left ((contract.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (angles a) contract.opNorm_nonneg)) η.opNorm_nonneg)
    have measured : ‖(mixedStressCovector j η (β a)).comp ev‖ ≤
        (‖η‖*(‖contract‖*angular))*kernel :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul covector ((offset_kernel_test Q).trans vector)
          ev.opNorm_nonneg ((mixedStressCovector j η (β a)).opNorm_nonneg.trans covector))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left measured (norm_nonneg _)).trans_eq ?_)
    change ‖Complex.ofRealCLM‖*((‖η‖*(‖contract‖*angular))*kernel) =
      (‖Complex.ofRealCLM‖*((‖contract‖*angular)*kernel))*‖η‖
    ring
  have second : ‖(Complex.I*(sign:ℂ)) • (read 1)‖ ≤ W*‖η‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (offset_sign_unit sign unit)).trans (one 1)
  rw [add_mul]
  exact (norm_add_le (read 0) _).trans (add_le_add (one 0) second)

/-- The common charge for the two signed modes, including the moving
connection, can be chosen before the actual frequency and right
covectors. No division by the row material scale occurs in this price. -/
theorem exists_signed_transport_cost (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (J : ℕ) (cost fee : ℝ) (hc : 0 ≤ cost) (hf : 0 ≤ fee)
    (angular frequency kernel : ℝ) (ha : 0 ≤ angular) (hq : 0 ≤ kernel) :
    ∃ cap : ℝ, 0 ≤ cap ∧
    ∀ (ξ : StrongDual ℝ Model), ‖ξ‖ ≤ frequency →
    ∀ (β : Fin 2 → StrongDual ℝ Model), (∀ a, ‖β a‖ ≤ angular) →
    ∀ Q : S, ‖Q‖ ≤ kernel → ∀ sign : ℝ, |sign| ≤ 1 →
      signedTransportCost j J cost fee ξ β Q sign ≤ cap := by
  let W := ‖Complex.ofRealCLM‖*((‖contractionKernelCovectorOperator j.toLinearMap‖*angular)*kernel)
  let axisPrice := fun i : Fin n ↦ ‖(EuclideanSpace.proj i : StrongDual ℝ Model)‖
  let projected := ((W+W)*frequency + ∑ i : Fin n, (W+W)*axisPrice i)*fee
  let entry := (2:ℝ)^J*(cost*angular)*(kernel*fee)
  let scalar := ‖Complex.ofRealCLM‖*entry
  have hw : 0 ≤ W := mul_nonneg Complex.ofRealCLM.opNorm_nonneg
    (mul_nonneg (mul_nonneg (contractionKernelCovectorOperator j.toLinearMap).opNorm_nonneg ha) hq)
  have hn : 0 ≤ entry := mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hc ha))
    (mul_nonneg hq hf)
  have hs : 0 ≤ scalar := mul_nonneg (norm_nonneg _) hn
  refine ⟨max projected (scalar+scalar),(add_nonneg hs hs).trans (le_max_right _ _),?_⟩
  intro ξ frequencyPaid β angles Q vector sign unit
  have linear := signed_transport_linear_bound j angular kernel β angles Q vector sign unit
  apply max_le_max
  · refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hf
    · exact (linear ξ).trans (mul_le_mul_of_nonneg_left frequencyPaid (add_nonneg hw hw))
    · exact Finset.sum_le_sum fun i _ ↦ linear (EuclideanSpace.proj i)
  · let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S Q
    let dual := (InnerProductSpace.toDual ℝ Model).symm
    let amount := fun a : Fin 2 ↦ (2:ℝ)^J*(cost*‖dual (β a)‖)*(‖ev‖*fee)
    have measured (a : Fin 2) : amount a ≤ entry := by
      have norm : ‖dual (β a)‖ ≤ angular := (dual.norm_map (β a)).trans_le (angles a)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left norm hc) (by positivity))
        (mul_le_mul_of_nonneg_right ((offset_kernel_test Q).trans vector) hf)
        (mul_nonneg (norm_nonneg _) hf) (mul_nonneg (by positivity) (mul_nonneg hc ha))
    have imag : ‖(Complex.I*(sign:ℂ)) • Complex.ofRealCLM‖ ≤ ‖Complex.ofRealCLM‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (offset_sign_unit sign unit)
    exact add_le_add (mul_le_mul_of_nonneg_left (measured 0) (norm_nonneg _))
      ((mul_le_mul_of_nonneg_left (measured 1) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right imag hn))

/-- A single numerical price before the projection, the moving row,
both angular covectors and the observer. All the derivatives below
are on the genuine signed operator at the offset point. -/
theorem exists_physical_transport_remainder (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (J : ℕ) (high : 1 ≤ J) (R₀ R_B cG G₀ : ℝ) (hc : 0 < cG) (hg : 0 ≤ G₀)
    (angular frequency kernel : ℝ) (ha : 0 ≤ angular) (hq : 0 ≤ kernel) :
    ∃ cap : ℝ, 0 ≤ cap ∧
    ∀ (b t : Pos), (t:ℝ) ≤ b → (t:ℝ) ≤ 1 →
    ∀ (Ω Z : Set Model), IsOpen Ω → Z ⊆ Ω →
    ∀ (μ F₀ E₀ : ℝ) (G : Model → Target)
      (frame : Model → Column →L[ℝ] Target) (strength : Model → Column →L[ℝ] Column),
    PhysicalSourceRowGeometry j μ G frame strength Ω Z b b (J+1) cG G₀ R₀ R_B F₀ E₀ →
    let row := physicalMaterialShapeRow j μ G frame strength
    let P := fun x ↦ metricKernelProjection met (row x)
    ∀ (ξ : StrongDual ℝ Model), ‖ξ‖ ≤ frequency →
    ∀ (β : Fin 2 → StrongDual ℝ Model), (∀ a, ‖β a‖ ≤ angular) →
    ∀ Q : S, ‖Q‖ ≤ kernel → ∀ sign : ℝ, |sign| ≤ 1 →
    ∀ (m : ℝ) (f : SchwartzMap Model ℂ) (z v : Model) (d : Pos), (d:ℝ) ≤ t →
    segment ℝ z (z+(d:ℝ) • v) ⊆ Z →
    let read := fun η ↦ transportStressRead j η β Q sign
    let A := read ξ ∘ P
    let dir := fun i : Fin n ↦ read (EuclideanSpace.proj i) ∘ P
    let stress := fun (a : Fin 2) x ↦
      homogeneousStress j G (fun _ ↦ (InnerProductSpace.toDual ℝ Model).symm (β a)) x (P x Q)
    let Γ := fun x ↦ (stress 0 x:ℂ) + Complex.I*(sign:ℂ)*(stress 1 x:ℂ)
    ∀ k ≤ J, ∀ l ≤ J,
    (1+‖v‖)^k*‖iteratedFDeriv ℝ l (fun w ↦
      let x := z+(d:ℝ) • w
      let symbol := ((d:ℝ)⁻¹)^2 • (A x - A z - (d:ℝ) • fderiv ℝ A z w)
      let field := fun i ↦ (d:ℝ)⁻¹ • (dir i x - dir i z)
      ((d:ℝ):ℂ)*(Complex.I*(m:ℂ)*symbol*f w +
        (∑ i, field i*fderiv ℝ (f : Model → ℂ) w (Axis i)) + Γ x*f w)) v‖ ≤
      ((d:ℝ)/t)*((n+2:ℕ):ℝ)*(1+|m|)*(2:ℝ)^l*cap*
        (2^(J+2)*((Finset.Iic (J+2,J+1)).sup (schwartzSeminormFamily ℂ Model ℂ)) f) := by
  obtain ⟨cost,cn,fee,fnn,actual⟩ := exists_physical_transport_projection (q:=q)
    j met positive J R₀ R_B cG G₀ hc hg
  obtain ⟨cap,nn,charge⟩ := exists_signed_transport_cost j J cost fee cn fnn
    angular frequency kernel ha hq
  refine ⟨cap,nn,?_⟩
  intro b t within unit Ω Z op inside μ F₀ E₀ G frame strength geo row P
    ξ freq β angles Q vector sign hs m f z v d fit segmentPaid read A dir stress Γ k hk l hl
  obtain ⟨paid,slope,connection⟩ := actual b t within unit Ω Z op inside μ F₀ E₀ G frame strength geo
  have raw := transport_remainder_from_paid_projection j G J high t unit cost fee fnn
    Ω Z op inside P paid slope connection ξ β Q sign m f z v d fit segmentPaid k hk l hl
  have profile := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(J+2,J+1))
    (Nat.zero_le _) (Nat.zero_le _) f v
  have nonneg : 0 ≤ 2^(J+2)*((Finset.Iic (J+2,J+1)).sup
      (schwartzSeminormFamily ℂ Model ℂ)) f := by
    refine le_trans ?_ profile
    exact mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)
  have scale := div_nonneg d.property.le t.property.le
  exact raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (charge ξ freq β angles Q vector sign hs) (by positivity)) nonneg)

#print axioms exists_signed_transport_cost
#print axioms exists_physical_transport_remainder
end CriticalEmbedding.Convergence
end
