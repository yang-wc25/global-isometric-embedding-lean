import CriticalEmbedding.Feedback.FreshCenterBox

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n m : ℕ}
local notation "X₀" => CriticalEmbedding.E n
local notation "Pos₀" => {v : ℝ // 0 < v}

section Native
open Module (Basis)
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.NewBatch06
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.SignedPencils.P04
variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "N₀" => CriticalEmbedding.E k
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "P₀" => (ℝ × Z) × X₀

local notation "J₀" => P₀ × X₀
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ


set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

-- Use the same normed structures as PhysicalPrimaryTransportBridge.
private abbrev freshCenterNormMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev freshCenterNormMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev freshCenterNormMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] freshCenterNormMapNorm freshCenterNormMapSeminorm freshCenterNormMapSpace

private abbrev freshCenterNormMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev freshCenterNormMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := freshCenterNormMapNorm A B
  infer_instance

attribute [local instance 2300] freshCenterNormMapOpNorm freshCenterNormMapTopology

private abbrev freshCenterNormDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] freshCenterNormDualSeminorm

private abbrev freshCenterNormFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] StrongDual ℝ V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev freshCenterNormFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] freshCenterNormFormNorm freshCenterNormFormSeminorm

private abbrev freshCenterNormFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] StrongDual ℝ V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] freshCenterNormFormSpace

/-- Read the normal, tangential and connection data at the very same
observer. The homogeneous constant stress is evaluated on the moving
normal stress, not on a parallel replacement. -/
def freshQuadraticRow (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (a : A₀) (i : I₀) (x : X₀) : ℝ :=
  homogeneousStress j G (fun _ => e₀ i) x (nativeAmbientRows basis j μ G frame strength x a) +
    tangentialReceiver μ G x a i

private def freshAmbientCost {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (T : A →L[ℝ] B) := ‖T‖

private theorem freshAmbientCost_nn {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (T : A →L[ℝ] B) : 0 ≤ freshAmbientCost T :=
  norm_nonneg T

private def freshAmbientReader (basis : Basis τ ℝ S) (a : A₀) :
    (StrongDual ℝ S →L[ℝ] Y₀) →L[ℝ] S :=
  let L : (StrongDual ℝ S →L[ℝ] Y₀) →ₗ[ℝ] S :=
    { toFun := fun T => ambientStressRow basis T a
      map_add' := fun T U => by
        simp only [ambientStressRow,ContinuousLinearMap.add_apply,PiLp.add_apply,add_smul,
          Finset.sum_add_distrib]
      map_smul' := fun c T => by
        simp only [RingHom.id_apply,ambientStressRow,ContinuousLinearMap.smul_apply,
          PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul] }
  L.toContinuousLinearMap

/-- A preselected price works simultaneously at *all* sample points of any
installation meeting the native source geometry, value and feedback-Hessian
tickets. These are real physical inputs, before any angular draw or choice
of normalized history. -/
theorem fresh_center_material (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (m : ℕ) (cG G₀ H₀ B₀ R₀ R_B F₀ E₀ : ℝ)
    (cg : 0 < cG) (gg : 0 ≤ G₀) (hh : 0 ≤ H₀) (bb : 0 ≤ B₀)
    (hr : 0 ≤ R₀) (hi : 0 ≤ R_B) (hf : 0 ≤ F₀) (he : 0 ≤ E₀) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (w : Pos₀), (w:ℝ) ≤ 1 →
    ∀ (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (G : X₀ → Y₀)
       (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
       (O Z₀ : Set X₀), IsOpen O → Z₀ ⊆ O →
       PhysicalSourceRowGeometry j μ G frame strength O Z₀ w w m cG G₀ R₀ R_B F₀ E₀ →
       (∀ x ∈ Z₀, ‖physicalMaterialShapeRow j μ G frame strength x‖ ≤ B₀) →
       ForcingJet m w O Z₀ (ShapeResponse.rawHessian G) H₀ →
       ∀ a : A₀, ForcingJet m w O Z₀ (fun x =>
         nativeAmbientRows basis j μ G frame strength x a) A ∧
       ∀ i : I₀, ForcingJet m w O Z₀
         ((w:ℝ)^2 • freshQuadraticRow basis j μ G frame strength a i) B := by
  obtain ⟨U,hu,normal⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet
    (k:=k) j m B₀ R₀ R_B F₀ E₀ bb hr hi hf he
  obtain ⟨R,C,hR,hC,tangent⟩ := PhysicalSourceRowGeometry.tangent_and_constant_stress_jets_of_raw
    (k:=k) j m cG G₀ H₀ cg gg hh
  let M := ∑ a:A₀, freshAmbientCost (freshAmbientReader (n:=n) basis a)
  have hm : 0 ≤ M := Finset.sum_nonneg (fun a _ => freshAmbientCost_nn (freshAmbientReader (n:=n) basis a))
  let A := M*U
  have ha := mul_nonneg hm hu
  refine ⟨A, (2:ℝ)^m*C*A + R, ha, add_nonneg (mul_nonneg (by positivity) ha) hR,?_⟩
  intro w small μ pos one G frame strength O Z₀ op inside geo vz raw a
  have buy := normal w small μ cG G₀ G frame strength O Z₀ op inside geo vz
  have fee : freshAmbientCost (freshAmbientReader (n:=n) basis a) ≤ M := Finset.single_le_sum
    (f:=fun a:A₀ => freshAmbientCost (freshAmbientReader (n:=n) basis a)) (fun i _ => freshAmbientCost_nn (freshAmbientReader (n:=n) basis i)) (Finset.mem_univ a)
  have row : ForcingJet m w O Z₀ (fun x => nativeAmbientRows basis j μ G frame strength x a) A :=
    (ForcingJet.linear op inside (freshAmbientReader (n:=n) basis a) buy).increase
      (mul_le_mul_of_nonneg_right fee hu)
  obtain ⟨right,stress⟩ := tangent w μ pos one G frame strength O Z₀ op inside R₀ R_B F₀ E₀ geo raw
  refine ⟨row,?_⟩
  intro i
  have ei : ‖e₀ i‖ = 1 := (e₀).orthonormal.1 i
  let L : (X₀ →L[ℝ] Y₀) →L[ℝ] ℝ := (PiLp.proj 2 (fun _:A₀ => ℝ) a).comp
    (ContinuousLinearMap.apply ℝ Y₀ (μ • e₀ i))
  have l : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro T
    rw [one_mul]
    refine (PiLp.norm_apply_le (T (μ • e₀ i)) a).trans ((T.le_opNorm _).trans ?_)
    rw [norm_smul,ei,mul_one,Real.norm_eq_abs,abs_of_pos pos]
    exact mul_le_of_le_one_right (norm_nonneg _) one
  have tang : ForcingJet m w O Z₀ (fun x => tangentialReceiver μ G x a i) R :=
    (ForcingJet.linear op inside L right).increase (mul_le_of_le_one_left hR l)
  have hired := stress (e₀ i)
  rw [ei,mul_one] at hired
  have Q := ForcingJet.add op inside (ForcingJet.bilinear op inside
    (ContinuousLinearMap.id ℝ (StrongDual ℝ S)) ContinuousLinearMap.norm_id_le hired row) tang
  apply (ForcingJet.scale op inside ((w:ℝ)^2) Q).increase
  rw [abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left Q.budget.2.1 (pow_le_one₀ w.property.le small)

open scoped NNReal
open Manifold IsManifold Installation.FirstJetClass Installation.PolarGap
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget GlobalEmbedding.Continuation
open Installation.DonorGramJets (nativeScale)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] {I : Type*} [Fintype I]

/-- Exact pre-order on the original source chart. This consumes only the
original normal component of the paid second form (not its raw ambient
Hessian divided by μ). The raw connection ticket comes from first feedback. -/
theorem fresh_center_funded (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (m : ℕ) (a L P R_B F₀ E₀ : ℝ) (R₀ : ℝ≥0) (order : 1 ≤ m)
    (ha : 0 < a) (hl : 0 ≤ L) (hp : 0 ≤ P)
    (hi : 0 ≤ R_B) (hf : 0 ≤ F₀) (he : 0 ≤ E₀) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (atlas : BufferedScalarAtlas I n M) (c : I → X₀) (s : Pos₀) (F : M → Y₀),
      ContMDiff 𝓘(ℝ,X₀) 𝓘(ℝ,Y₀) ∞ F → ∀ (i : I) (h₀ ε h u : ℝ) (N : ℕ), m ≤ N →
      FeedbackReferenceTables atlas c s F h₀ ε N → 0 < h → h ≤ h₀ → 0 < u → u ≤ 1 →
      ∀ (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ (frame : X₀ → N₀ →L[ℝ] Y₀)
      (strength : X₀ → N₀ →L[ℝ] N₀) (w v : Pos₀), (w:ℝ) ≤ 1 → (w:ℝ) ≤ u*h^ε → (w:ℝ) ≤ (v:ℝ) →
      ∀ (O Z₀ W : Set X₀) (J : ℕ), let G := nativeReferenceMap atlas c s F i
      IsOpen O → Z₀ ⊆ O → Z₀ ⊆ W → Z₀ ⊆ atlas.observationSet c s i →
      PhysicalSourceRowGeometry j μ G frame strength O Z₀ v v m (a^2) L R₀ R_B F₀ E₀ →
      JetBudget J nativeScale W W (fun y ↦ μ⁻¹ • nativeSecondFormArray G y) P →
      ∀ l : A₀, ForcingJet m w O Z₀ (fun x => nativeAmbientRows basis j μ G frame strength x l) A ∧
      ∀ r : I₀, ForcingJet m w O Z₀
        ((w:ℝ)^2 • freshQuadraticRow basis j μ G frame strength l r) B := by
  let B₀ := ‖Coefficients.ReachedShape.assembleShapeRows k j‖*(F₀*E₀*P)
  have bb : 0 ≤ B₀ :=
    mul_nonneg (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows k j)) (mul_nonneg (mul_nonneg hf he) hp)
  obtain ⟨A,B,an,bn,pay⟩ := fresh_center_material (k:=k) basis j m (a^2) L (1/2) B₀
    (2*(R₀:ℝ)) R_B F₀ E₀ (sq_pos_of_pos ha) hl (by norm_num) bb (by positivity) hi hf he
  refine ⟨A,B,an,bn,?_⟩
  intro atlas c s F smooth i h₀ ε h u N enough table hh entry hu unit μ pos small frame strength
    w v w1 narrow sub O Z₀ W J G op inside live observed large full
  have geo : PhysicalSourceRowGeometry j μ G frame strength O Z₀ w w m (a^2) L
      (2*(R₀:ℝ)) R_B F₀ E₀ := by
    have draw := (large.at_selected_width (Δ:=2*(w:ℝ)) (budget:=R₀) order
      v.property w.property.le sub (by linarith [w.property]) le_rfl).2
    rwa [show 2*(w:ℝ)/2=(w:ℝ) by ring] at draw
  have ordinary := FeedbackReferenceTables.rawHessian_jet
    (A:=atlas) (c:=c) (s:=s) (F:=F) (h₀:=h₀) (ε:=ε) (N:=m)
    (fun h' u' hp he up ue i' y hy l hl ↦ table h' u' hp he up ue i' y hy l (hl.trans enough))
    smooth i h u hh entry hu unit w w1 narrow O Z₀ op observed geo.smooth
  have row (y : X₀) (hy : y ∈ Z₀) :
      ‖physicalMaterialShapeRow j μ G frame strength y‖ ≤ B₀ := by
    have norm : ‖μ⁻¹ • nativeSecondFormArray G y‖ ≤ P := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using full.2.2 0 (Nat.zero_le _) y (live hy)
    exact PhysicalSourceRowGeometry.material_row_norm_of_full_normal j geo hf he hp y hy norm
  exact pay w w1 μ pos small G frame strength O Z₀ op inside geo row ordinary

end Native
#print axioms fresh_center_material
#print axioms fresh_center_funded
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
