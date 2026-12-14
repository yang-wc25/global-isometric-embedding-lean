import CriticalEmbedding.Feedback.HistoryNativeReading
import CriticalEmbedding.Feedback.HistoryNormalJets

/-! # A single price for the native triangular history

Use the coefficient extensions of the original table. The complementary
derivative order is exactly the unused portion of its degree. -/

noncomputable section
open Set Filter MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

def triangularHistoryPrice (degree : ℕ) (B : ℕ → ℝ) (c K L : ℝ) : ℝ :=
  K*((∑ ℓ ∈ Finset.range (degree+1), B ℓ)*L)*Real.exp (1+1/(2*c))

theorem triangularHistoryPrice_nonneg {degree : ℕ} {B : ℕ → ℝ} {c K L : ℝ}
    (hb : ∀ ℓ ≤ degree, 0 ≤ B ℓ) (hk : 0 ≤ K) (hl : 0 ≤ L) :
    0 ≤ triangularHistoryPrice degree B c K L := by
  exact mul_nonneg (mul_nonneg hk (mul_nonneg (Finset.sum_nonneg
    (fun q h => hb q (Nat.le_of_lt_succ (Finset.mem_range.mp h)))) hl)) (Real.exp_pos _).le

#print axioms triangularHistoryPrice
#print axioms triangularHistoryPrice_nonneg

variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ)
local notation "history" => constructedMeanGrade A (fun z => «D».readGlobalMeanTensor T z.1) C (G.table pol).operator

/-- A single finite sequence of prior prices is valid simultaneously
for the zero slot and all later signed coefficients. In particular
the leading term requires no derivative beyond the purchased order. -/
theorem native_history_bound (degree N : ℕ) (v : Pos)
    (data : ∀ (p : Fin (degree+1)) (a : I), G.Coefficients a (history (degree-p.val)).2)
    {B : ℕ → ℝ} {c K L : ℝ} (hb : ∀ ℓ ≤ degree, 0 ≤ B ℓ) (hc : 0 < c)
    (ht : ∀ a, ‖(G.transport a).toContinuousLinearMap‖ ≤ K) (hl : G.law₀.real univ ≤ L)
    (raw : ∀ (p : Fin (degree+1)) (a : I) (θ : Kθ), ∀ z ∈ «D».domain, ∀ y, ∀ b ≤ N+p.val,
      ((v:ℝ)^(degree-p.val)*(v:ℝ)^b)*
        ‖iteratedFDeriv ℝ b (data p a).historyTensor ((θ.val,(0,z)),y)‖ ≤
          B (degree-p.val)*Real.exp (-c*‖y‖^2)) :
    ∀ j ≤ degree, G.NativeHistoryBound pol T C j N v
      (triangularHistoryPrice degree B c K L) (c/2) := by
  intro j hj q a l z hz y b bnd
  let p : Fin (degree+1) := ⟨degree-(j-q.val),by omega⟩
  have same : degree-p.val = j-q.val := by dsimp only [p]; omega
  have mass : degree-p.val+l.val+(q.val-l.val) = j := by omega
  have high : N+(q.val-l.val)+l.val ≤ N+p.val := by dsimp only [p]; omega
  let total := ∑ ℓ ∈ Finset.range (degree+1), B ℓ
  have upper : B (degree-p.val) ≤ total :=
    Finset.single_le_sum (f:=B)
      (fun i hi => hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (Finset.mem_range.mpr (by omega))
  have paid := G.native_history_price pol a _ (data p a) v (degree-p.val) l.val (q.val-l.val) N
    (hb _ (Nat.sub_le ..)) hc (ht a) hl
    (fun θ x hx u k hk => raw p a θ x hx u k (hk.trans high)) z hz y b bnd
  rw [mass] at paid
  have selected : ((v:ℝ)^j*(v:ℝ)^b) *
      ‖iteratedFDeriv ℝ b (G.nativeReading pol a (history (degree-p.val)).2 l.val (q.val-l.val) y) z‖ ≤
        triangularHistoryPrice degree B c K L * Real.exp (-(c/2)*‖y‖^2) := by
    apply paid.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right upper
        (measureReal_nonneg.trans hl)) ((G.transport a).toContinuousLinearMap.opNorm_nonneg.trans (ht a)))
      (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [same] at selected
  exact selected

#print axioms native_history_bound

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
