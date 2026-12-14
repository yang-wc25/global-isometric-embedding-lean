import CriticalEmbedding.Feedback.WindowedContinuum
import CriticalEmbedding.Endpoint.MaterialTargetJets

/-! Positivity of the actual finite powers of the recursively selected
intensities. A reserve in the first coefficient pays the full signed
tail. Outside the inner mask only the positive kernel term remains. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace




variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}


theorem signed_tail_price {p : ℕ} (w d : Pos) (narrow : (d:ℝ) ≤ w)
    (u : Fin p → ℝ) (fee : Fin p → ℝ)
    (charge : ∀ i : Fin p, |(w:ℝ)^(i.val+1)*u i| ≤ fee i) :
    |∑ i, (d:ℝ)^(i.val+1)*u i| ≤ (d:ℝ)/(w:ℝ) * ∑ i, fee i := by
  have np := div_nonneg d.property.le w.property.le
  have one := (div_le_one w.property).mpr narrow
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  have split : (d:ℝ)^(i.val+1)*u i =
      ((d:ℝ)/(w:ℝ))^(i.val+1)*((w:ℝ)^(i.val+1)*u i) := by
    rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ w.property.ne']
  rw [split,abs_mul,abs_of_nonneg (pow_nonneg np _)]
  have pw : ((d:ℝ)/(w:ℝ))^(i.val+1) ≤ d/w := by
    simpa only [pow_one] using pow_le_pow_of_le_one np one (Nat.succ_pos i.val)
  exact mul_le_mul pw (charge i) (abs_nonneg _) np

#print axioms signed_tail_price

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator

def historyIntensity (d : ℝ) : MeanIntensityField A :=
  fun z b l => ∑ j : Fin (degree+1), d^j.val * (history j.val).2 z b l

def signedPart (j : ℕ) (z : «D».domain) (b : Fin (A z).count) (l : Fin ((A z).menu b).count) :=
  (A z).mask b ^ 2 * ((A z).menu b).gramCoefficient
    (((A z).menu b).coordinates («D».projectMean z.1 z.2 ((history j).1 z))) l

theorem intensity_formula (d : ℝ) (z : «D».domain) (b : Fin (A z).count)
    (l : Fin ((A z).menu b).count) :
    G.historyIntensity pol T C degree d z b l =
      C * ((A z).guard b)^2 * ((A z).menu b).positiveWeight l + G.signedPart pol T C 0 z b l +
      ∑ j : Fin degree, d^(j.val+1) * G.signedPart pol T C (j.val+1) z b l := by
  unfold historyIntensity
  rw [Fin.sum_univ_succ]
  have identity (j : ℕ) :
      (history j).2 z b l =
        (if j = 0 then C * ((A z).guard b)^2 else 0) * ((A z).menu b).positiveWeight l +
          G.signedPart pol T C j z b l := by
    rw [constructedMeanGrade_intensity]
    rfl
  simp only [Fin.val_zero,Fin.val_succ,Nat.succ_ne_zero,identity,if_true,if_false,pow_zero,
    one_mul,zero_mul,zero_add]

#print axioms intensity_formula


theorem history_positive (w d : Pos) (narrow : (d:ℝ) ≤ w) {floor head : ℝ}
    (cn : 0 ≤ C) (initial : head + 1 ≤ C*floor)
    (fee : Fin degree → ℝ) (small : (d:ℝ)/(w:ℝ) * (∑ i, fee i) ≤ 1/2)
    (z : «D».domain) (b : Fin (A z).count) (l : Fin ((A z).menu b).count)
    (plateau : (A z).mask b ≠ 0 → (A z).guard b = 1)
    (lower : floor ≤ ((A z).menu b).positiveWeight l)
    (base : |G.signedPart pol T C 0 z b l| ≤ head)
    (tail : ∀ j : Fin degree, |(w:ℝ)^(j.val+1)*G.signedPart pol T C (j.val+1) z b l| ≤ fee j) :
    0 ≤ G.historyIntensity pol T C degree d z b l ∧
    ((A z).guard b = 1 → 1/2 ≤ G.historyIntensity pol T C degree d z b l) := by
  have sum := (signed_tail_price w d narrow _ fee tail).trans small
  have core (unit : (A z).guard b = 1) :
      1/2 ≤ G.historyIntensity pol T C degree d z b l := by
    rw [G.intensity_formula,unit,one_pow,mul_one]
    have bp := initial.trans (mul_le_mul_of_nonneg_left lower cn)
    linarith only [(abs_le.mp sum).1,(abs_le.mp base).1,bp]
  refine ⟨?_,core⟩
  by_cases inCore : (A z).guard b = 1
  · exact le_trans (by norm_num) (core inCore)
  have off := not_not.mp (mt plateau inCore)
  rw [G.intensity_formula]
  simp only [signedPart,off,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,
    Finset.sum_const_zero,add_zero]
  exact mul_nonneg (mul_nonneg cn (sq_nonneg _)) (((A z).menu b).positiveWeight_pos l).le

#print axioms history_positive

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
