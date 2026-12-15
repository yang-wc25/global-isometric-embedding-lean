import CriticalEmbedding.Feedback.FreshRadialAnchorRoom
import CriticalEmbedding.Feedback.FreshRadialBoardOpen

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


local notation "Block" => ((Fin n → Fin n → ℂ) × (Fin n → Fin 2 → ℂ))
local notation "Fees" => (Fin n → κ → ℂ)
local notation "Lens" => (Fin 2 → κ → ℂ)
local notation "Space₀" => (Block × Cases × Fees × Lens × (Fin n → ℂ))

namespace FreshRoom
open FreshTable
local notation "Axis" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
local notation "Pair" => Matrix (Fin n) (Fin 2) ℂ

def rawColumns (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] Qn) (C₁ : X →L[ℝ] S →L[ℝ] Qn)
    (ξ : StrongDual ℝ X) (r : Fin 2 → StrongDual ℝ X) (l : Fin 2 → S)
    (H : HN) : Pair :=
  realMatrixC (nativeRoot H) * (nativePhysicalPair j met Axis C C₁ ξ r l).1

theorem rawColumns_read (T : OrdinaryRecursionMaterial N c Z) (sub : c.domain ⊆ N.domain)
    (p : Z) (hp : p∈T.domain) :
    let z := T.center p
    T.projected basis p = rawColumns N.stress (N.metric z) (N.row z)
      (fderiv ℝ N.row z) (T.frequency p) (T.rightMark p) (T.leftMark p) (T.hessian p) :=
  (nativeGraph_projected_pair N c basis sub (T.center p) (T.center_inside hp)
    (T.frequency p) (T.rightMark p) (T.leftMark p) (T.hessian p) (T.sample p hp)).1

theorem rawColumns_paid (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] Qn) (C₁ : X →L[ℝ] S →L[ℝ] Qn)
    (ξ : StrongDual ℝ X) (r : Fin 2 → StrongDual ℝ X) (l : Fin 2 → S)
    (H : HN) (sample : NativePhysicalSampleAt j met Axis C C₁ ξ r l H)
    (s : ℕ) {δ : ℝ} (dp : 0<δ)
    (reserve : ∀ i≤3*s+n,∀ t≤3*s+n,
      δ ≤ |((i:ℝ)+1)*nativePhysicalRatio j met Axis C C₁ ξ r l H - ((t:ℝ)+1)|) :
    PoleSafe s (rawColumns j met C C₁ ξ r l H) := by
  let U := rawColumns j met C C₁ ξ r l H
  let R := (nativePhysicalPair j met Axis C C₁ ξ r l).1
  have hs := sample.2.2.1
  have hp := sample.2.2.2.2.1
  have pos : (twoColumnGram U).PosDef := by
    change (twoColumnGram (realMatrixC (nativeRoot H)*R)).PosDef
    rw [nativeRoot_gram H hs hp,sqrtWeightedColumns_gram_eq_phaseRowGram H _ _ hs sample.2.2.2.1 hp.posSemidef]
    exact sample.2.2.2.2.2.2.1
  have same : nativePhysicalRatio j met Axis C C₁ ξ r l H =
      spectralRatio (gramCross U) (gramDet U) := (nativeRoot_spectrum H hs hp R).2.2.symm
  have neg := (signed_gram_eigenvalues U pos).2.1
  refine ⟨pos,?_⟩
  intro i hi t ht
  have dn := abs_pos.mp (dp.trans_le (reserve i hi t ht))
  rw [same] at dn
  unfold spectralRatio at dn
  rw [abs_of_neg neg] at dn
  intro eq
  apply dn
  field_simp [neg.ne] <;> linarith

/-- Push forward a single compact raw table, without making a fresh
selection of the projected pair or a fresh nonresonance threshold. -/
theorem marked (s : ℕ) (K : Set Z) (ck : IsCompact K)
    (H : Z → HN) (U : Z → Pair)
    (hh : ∀ i l, ContDiffOn ℝ ∞ (fun p=>H p i l) K)
    (hs : ∀ p∈K,(H p).transpose=H p)
    (hp : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef)
    (hu : ∀ i l, ContinuousOn (fun p=>U p i l) K)
    (safe : ∀ p∈K,PoleSafe s (U p)) :
    ∃ mat : Set Block, IsCompact mat ∧
      (∀ p∈K, (fun i l => whitenedHessian (H p) i l, fun i t => U p i t)∈mat) ∧
      ∀ q∈mat,PoleSafe s (Matrix.of q.2) := by
  let read : Z → Block := fun p => (fun i l => whitenedHessian (H p) i l, fun i t => U p i t)
  have reg : ContinuousOn read K :=
    (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun l =>
      (whitenedHessian_material_entries H K hh hs hp i l).continuousOn).prodMk
      (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun l => hu i l)
  refine ⟨read '' K, ck.image_of_continuousOn reg,fun p h => mem_image_of_mem read h,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact safe p hp

end FreshRoom
#print axioms FreshRoom.marked
#print axioms FreshRoom.rawColumns_read
#print axioms FreshRoom.rawColumns_paid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
