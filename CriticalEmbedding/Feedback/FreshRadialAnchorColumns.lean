import CriticalEmbedding.Feedback.FreshRadialCommonSection

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ
open Metric

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
variable {σ : ℝ} (N : NormalMeanChart S k F e σ) {o : CriticalEmbedding.E n}
variable (c : KernelAtlasChart N.row (N.row o).ker o)
variable (basis : Module.Basis κ ℝ (N.row o).ker)
open OrdinaryRecursionMaterial
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Carrier" => (κ → Fin n → ℂ)
local notation "Args" => ((κ → S) × StrongDual ℝ X)
open scoped Matrix.Norms.Elementwise MatrixOrder
local notation "Idx" => Fin n
local notation "HN" => Matrix (Fin n) (Fin n) ℂ
local notation "Wide" => (Fin n → Matrix κ (Fin n) ℂ)
local notation "Cases" => ((κ → S) × StrongDual ℝ X × (X →L[ℝ] S →L[ℝ] S) ×
  (X →L[ℝ] X) × (Fin n → Fin n → ℝ))
local notation "e₀" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "dual₀" => InnerProductSpace.toDual ℝ X

/-- Exact measured principal and directional arrays. The moving point
is frozen while taking the single carrier derivative. -/
def freshRadial_columns (j : S ≃ₗ[ℝ] SymmetricSquare X) (r : Cases) : Wide × Wide :=
  (fun i a m => freshRadial_entry j r.2.1 m
      (r.2.2.1 (r.2.2.2.1 (e₀ i)) (r.1 a)),
   fun i a m => ∑ l, (r.2.2.2.2 i l:ℂ) * freshRadial_entry j (dual₀ (e₀ l)) m (r.1 a))

theorem freshRadial_columns_smooth (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    (∀ i a m, ContDiff ℝ ∞ (fun r : Cases => (freshRadial_columns j r).1 i a m)) ∧
    (∀ i a m, ContDiff ℝ ∞ (fun r : Cases => (freshRadial_columns j r).2 i a m)) := by
  constructor
  · intro i a m
    let H := contractionKernelCovectorOperator j.toLinearMap (dual₀ (e₀ m))
    change ContDiff ℝ ∞ (fun r : Cases => (mixedStressCovector j r.2.1 (dual₀ (e₀ m))
      (r.2.2.1 (r.2.2.2.1 (e₀ i)) (r.1 a)):ℂ))
    simp only [mixedStressCovector_apply]
    exact Complex.ofRealCLM.contDiff.comp
      ((show ContDiff ℝ ∞ (fun r : Cases => r.2.1) by fun_prop).clm_apply
        (H.contDiff.comp (by fun_prop)))
  · intro i a m
    change ContDiff ℝ ∞ (fun r : Cases => ∑ l : Fin n, (r.2.2.2.2 i l:ℂ) *
      freshRadial_entry j (dual₀ (e₀ l)) m (r.1 a))
    apply ContDiff.sum (s:=Finset.univ) (f:=fun (l:Fin n) (r:Cases) =>
      (r.2.2.2.2 i l:ℂ) * freshRadial_entry j (dual₀ (e₀ l)) m (r.1 a))
    intro l _
    exact (Complex.ofRealCLM.contDiff.comp (by fun_prop :
      ContDiff ℝ ∞ (fun r : Cases => r.2.2.2.2 i l))).mul
      ((freshRadial_entry j (dual₀ (e₀ l)) m).contDiff.comp (by fun_prop))

theorem freshRadial_columns_physical
    (T : OrdinaryRecursionMaterial N c Z) (sub : c.domain ⊆ N.domain)
    (p : Z) (hp : p ∈ T.domain) :
    let z := T.center p
    let W := T.coframe p hp
    let B := nativeRoot (T.hessian p)
    let actual := (T.arrays basis p).inCoframe W B
    let r : Cases := (fun a => c.inclusion z (basis a),T.frequency p,
      fderiv ℝ (graphMaterialProjection N) z,W.symm.toContinuousLinearMap,fun i l => B i l)
    spatialEntries actual.carrier (W z) = (freshRadial_columns N.stress r).1 ∧
      (fun i => actual.direction i (W z)) = (freshRadial_columns N.stress r).2 := by
  intro z W B actual r
  have center : z ∈ c.domain := T.center_inside hp
  have sm : ContDiffAt ℝ ∞ (graphMaterialProjection N) z :=
    (nativeKernelProjector_smooth N).contDiffAt (N.openDomain.mem_nhds (sub center))
  have fixed (a : κ) : nativeGraphRows N c basis z z a = c.inclusion z (basis a) := by
    have ker : N.row z (c.inclusion z (basis a)) = 0 := by
      rw [c.inclusion_eq z center]
      exact (c.fiberEquiv z center (basis a)).property
    change c.inclusion z (basis a) - metricRowRightInverse (N.metric z) (N.row z)
      (N.row z (c.inclusion z (basis a))) = _
    rw [ker,map_zero,sub_zero]
  constructor
  · funext i
    ext a m : 2
    let h := freshRadial_entry N.stress (T.frequency p) m
    let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S (c.inclusion z (basis a))
    let P := graphMaterialProjection N
    have reg : DifferentiableAt ℝ P (W.symm (W z)) := by
      rw [W.symm_apply_apply]
      exact sm.differentiableAt (by simp)
    have eq := (h.hasFDerivAt.comp (W z) (ev.hasFDerivAt.comp (W z)
      (reg.hasFDerivAt.comp (W z) W.symm.toContinuousLinearMap.hasFDerivAt))).fderiv
    change fderiv ℝ (h ∘ ev ∘ P ∘ W.symm) (W z) (e₀ i) = _
    rw [eq]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      Function.comp_apply,W.symm_apply_apply] <;> rfl
  · funext i
    ext a m : 2
    change (∑ l, (B i l:ℂ)*freshRadial_entry N.stress (dual₀ (e₀ l)) m
      (nativeGraphRows N c basis z (W.symm (W z)) a)) = _
    simp only [W.symm_apply_apply,fixed] <;> rfl

theorem freshRadial_left_price (T : OrdinaryRecursionMaterial N c Z)
    (p : Z) (price : ℝ)
    (coord : ‖c.coordinates‖ ≤ 1)
    (index : ∀ a, ‖(basis.coord a).toContinuousLinearMap‖ ≤ 2)
    (left : ∀ l, ‖T.leftMark p l‖ ≤ price) :
    ∀ l a, ‖(T.left basis p) l a‖ ≤ 2*price := by
  intro l a
  have h := (c.coordinates.le_opNorm (T.leftMark p l)).trans
    (mul_le_mul coord (left l) (norm_nonneg _) zero_le_one)
  rw [one_mul] at h
  change ‖((basis.coord a (c.coordinates (T.leftMark p l)) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact ((basis.coord a).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul (index a) h (norm_nonneg _) (by norm_num))

#print axioms freshRadial_columns_physical
#print axioms freshRadial_left_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
