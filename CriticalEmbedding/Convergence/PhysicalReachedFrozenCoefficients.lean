import CriticalEmbedding.Convergence.PhysicalReachedRecoveredRight
import CriticalEmbedding.Convergence.PhysicalReachedFrozenPrice
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Convergence.ReachedNormal
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable {n h : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Out" => CriticalEmbedding.E h
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- Full measured columns for fixed tests in the same moving kernel. -/
def measuredColumns
    {S W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (stress:S≃ₗ[ℝ]SymmetricSquare Model) (metric:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis (Fin n) ℝ Model) (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ Model) (b:Fin 2→StrongDual ℝ Model) :
    (Fin n→C.ker→L[ℝ]ℂ)×(Fin n→C.ker→L[ℝ]ℂ) :=
  let x:=fun (u:Fin 2) (i:Fin n)↦
    ((basis.coord i).toContinuousLinearMap.comp (contractionKernelCovectorOperator stress.toLinearMap (b u))).comp C.ker.subtypeL
  let f:=fun (u:Fin 2) (i:Fin n)↦
    ((metricRowCoefficient metric C (mixedStressCovector stress ξ (b u))).comp (dC (basis i))).comp C.ker.subtypeL
  let combine:=fun (a b:StrongDual ℝ C.ker)↦Complex.ofRealCLM.comp a+Complex.I • Complex.ofRealCLM.comp b
  (fun i↦combine (x 0 i) (x 1 i),fun i↦combine (f 0 i) (f 1 i))

private theorem attached_price {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f:V→L[ℝ]ℂ) : ‖(columnAttach f).restrictScalars ℝ‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖z • f‖ ≤ ‖f‖*‖z‖
  rw [norm_smul,mul_comm]

private theorem restricted_price {L:Submodule ℝ S} (U:S→L[ℝ]ℂ)
    (f:L→L[ℝ]ℂ) (same:∀ q:L, f q=U q) : ‖f‖≤‖U‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro q
  rw [same]
  exact U.le_opNorm _

private theorem bounded_contraction {V:Type*} {U:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (F : V →L[ℝ] V →L[ℝ] U) (r:ℝ) (hr:0≤r) :
    ∃ price:ℝ, 0≤price ∧ ∀ x y:V, ‖x‖≤r → ‖y‖≤r → ‖F x y‖≤price := by
  refine ⟨‖F‖*r*r,mul_nonneg (mul_nonneg F.opNorm_nonneg hr) hr,?_⟩
  intro x y hx hy
  exact ((F x).le_opNorm y).trans (mul_le_mul
    ((F.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx F.opNorm_nonneg))
    hy (norm_nonneg _) (mul_nonneg F.opNorm_nonneg hr))

/-- Ambient coefficient prices do not use a varying choice of orthonormal
basis in the actual kernel. The section's true complement need not be fixed. -/
theorem uniform_frozen_coefficients
    (j:S≃ₗ[ℝ]SymmetricSquare Model) (basis:Basis (Fin n) ℝ Model)
    (R:ℝ) :
    ∃ K:ℝ,0≤K ∧ ∀ {W:Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      [FiniteDimensional ℝ W] (met:S≃L[ℝ]StrongDual ℝ S)
      (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W) (ξ:StrongDual ℝ Model) (β:Fin 2→StrongDual ℝ Model),
      ‖ξ‖≤R → ‖β‖≤R → ‖dC‖≤R → ‖metricRowRightInverse met C‖≤R →
      let cols:=measuredColumns j met basis C dC ξ β
      let neg:=fun v:Fin n→C.ker→L[ℝ]ℂ ↦ fun i ↦ Complex.conjCLE.toContinuousLinearMap.comp (v i)
      frozenCoefficient 2 cols.1 cols.2 + frozenCoefficient 2 (neg cols.1) (neg cols.2) ≤ K := by
  let r := max 0 R
  have hr : 0≤r := le_max_left _ _
  let mux := contractionKernelCovectorOperator j.toLinearMap
  obtain ⟨price,hprice,charged⟩ := bounded_contraction
    (V:=StrongDual ℝ Model) (U:=StrongDual ℝ S) (ambientMixedAngularPencil j) r hr
  let fees := fun x : ℝ ↦ ‖Complex.ofRealCLM‖*x + ‖Complex.I‖*(‖Complex.ofRealCLM‖*x)
  let xlen := fun i:Fin n ↦ fees (‖(basis.coord i).toContinuousLinearMap‖*(‖mux‖*r))
  let flen := fun i:Fin n ↦ fees (((price)*r)*(r*‖basis i‖))
  let cost := (∑ i,xlen i) + ‖Complex.I*((2:ℝ):ℂ)‖ * ∑ i,flen i
  refine ⟨max 0 (cost+cost),le_max_left _ _,?_⟩
  intro W _ _ _ met C dC ξ β hξ hβ hd hc cols neg
  have rξ : ‖ξ‖≤r := hξ.trans (le_max_right _ _)
  have rβ (i:Fin 2) : ‖β i‖≤r := (norm_le_pi_norm β i).trans (hβ.trans (le_max_right _ _))
  have rd : ‖dC‖≤r := hd.trans (le_max_right _ _)
  have rc : ‖metricRowRightInverse met C‖≤r := hc.trans (le_max_right _ _)
  let x:=fun (u:Fin 2) (i:Fin n) ↦ (basis.coord i).toContinuousLinearMap.comp (mux (β u))
  let f:=fun (u:Fin 2) (i:Fin n) ↦
    (metricRowCoefficient met C (mixedStressCovector j ξ (β u))).comp (dC (basis i))
  let combine:=fun (a b:StrongDual ℝ S)↦Complex.ofRealCLM.comp a+Complex.I • Complex.ofRealCLM.comp b
  have funded {L:ℝ} (v:Fin 2→StrongDual ℝ S)
      (bounds:∀u,‖v u‖≤L) : ‖combine (v 0) (v 1)‖≤fees L := by
    have part (u:Fin 2) : ‖Complex.ofRealCLM.comp (v u)‖ ≤ ‖Complex.ofRealCLM‖*L :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (bounds u) (norm_nonneg _))
    refine (norm_add_le _ _).trans (add_le_add (part 0) ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (part 1) (norm_nonneg _)
  have tx (i:Fin n) : ‖cols.1 i‖≤xlen i := by
    refine (restricted_price (combine (x 0 i) (x 1 i)) _ (fun _ ↦ rfl)).trans
      (funded (fun u ↦ x u i) ?_)
    intro u
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      ((mux.le_opNorm _).trans (mul_le_mul_of_nonneg_left (rβ u) (norm_nonneg _))) (norm_nonneg _))
  have tf (i:Fin n) : ‖cols.2 i‖≤flen i := by
    refine (restricted_price (combine (f 0 i) (f 1 i)) _ (fun _ ↦ rfl)).trans
      (funded (fun u ↦ f u i) ?_)
    intro u
    have read : ‖mixedStressCovector j ξ (β u)‖≤price :=
      charged ξ (β u) rξ (rβ u)
    have paid : ‖metricRowCoefficient met C (mixedStressCovector j ξ (β u))‖≤(price)*r :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul read rc (norm_nonneg _) (by positivity))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul paid
      ((dC.le_opNorm _).trans (mul_le_mul_of_nonneg_right rd (norm_nonneg _))) (norm_nonneg _) (by positivity))
  have flip (v:Fin n→C.ker→L[ℝ]ℂ) (i:Fin n) : ‖neg v i‖≤‖v i‖ := by
    refine ContinuousLinearMap.opNorm_le_bound (neg v i) (norm_nonneg (v i)) ?_
    intro q
    change ‖conj (v i q)‖ ≤ _
    rw [Complex.norm_conj]
    exact (v i).le_opNorm q
  have term (v u:Fin n→C.ker→L[ℝ]ℂ) (hv:∀i,‖v i‖≤xlen i) (hu:∀i,‖u i‖≤flen i) :
      frozenCoefficient 2 v u ≤ cost :=
    add_le_add (Finset.sum_le_sum fun i _ ↦ (attached_price _).trans (hv i))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        (attached_price _).trans (hu i)) (norm_nonneg _))
  exact (add_le_add (term _ _ tx tf) (term _ _ (fun i ↦ (flip _ i).trans (tx i))
    (fun i ↦ (flip _ i).trans (tf i)))).trans (le_max_right _ _)

#print axioms uniform_frozen_coefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
