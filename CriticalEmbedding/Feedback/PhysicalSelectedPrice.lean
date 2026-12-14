import CriticalEmbedding.Feedback.HistoryIntensity
import CriticalEmbedding.Endpoint.NativeSelectedMeanCoefficients

/-! A single response bound prices both the signed part of the
actual polynomial and the derivatives of its sampling density.
The initial debit uses the original chart tensor and holds at every
reserve amplitude, before the higher grades are formed. -/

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

namespace SpatialGaussianFamily

private theorem response_eval_jet {n m : ℕ} {v : {r : ℝ // 0 < r}}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {reader : CriticalEmbedding.E n → Y →L[ℝ] ℝ} {H : CriticalEmbedding.E n → Y}
    {A B : ℝ} {O : Set (CriticalEmbedding.E n)} (op : IsOpen O)
    (ha : ForcingJet m v O O reader A) (hb : ForcingJet m v O O H B) :
    ForcingJet m v O O (fun x => reader x (H x)) ((2:ℝ)^m*A*B) :=
  ForcingJet.bilinear (V := Y →L[ℝ] ℝ) (P := Y) (Q := ℝ) op Subset.rfl
    (ContinuousLinearMap.id ℝ (Y →L[ℝ] ℝ))
    (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Y →L[ℝ] ℝ)) ha hb

variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I}
  {pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a)}
  {T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)} {degree : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ S

namespace SelectedLabelGeometry
variable {a : I} (geo : G.SelectedLabelGeometry a)

/-- On the full open room the selected smooth extension has precisely
the original affine formula. Thus its derivatives do not pay the
off-room cutoff. -/
theorem price_selected_jet {m : ℕ} {v : Pos} {R U B : ℝ}
    (q : ℕ) (C : ℝ) (H : X → Cov)
    (offsetFee : ForcingJet m v «D».domain «D».domain geo.offset R)
    (readerFee : ForcingJet m v «D».domain «D».domain geo.response U)
    (forcing : ForcingJet m v «D».domain «D».domain ((v:ℝ)^q • H) B) :
    ForcingJet m v «D».domain «D».domain ((v:ℝ)^q • geo.extendedSelected q C H)
      (|C| * R + (2:ℝ)^m*U*B) := by
  let b := if q = 0 then C else 0
  have base := ForcingJet.scale «D».openDomain Subset.rfl b offsetFee
  have linear := response_eval_jet (Y := Cov) «D».openDomain readerFee forcing
  have bound : |b| ≤ |C| := by
    unfold b
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  refine ForcingJet.congr «D».openDomain Subset.rfl
    (ForcingJet.add «D».openDomain Subset.rfl
      (base.increase (mul_le_mul_of_nonneg_right bound offsetFee.budget.2.1)) linear) ?_
  intro x hx
  change (v:ℝ)^q * geo.extendedSelected q C H x =
    b * geo.offset x + geo.response x ((v:ℝ)^q • H x)
  rw [geo.extendedSelected_same q C H ⟨x,hx⟩,geo.selected_same,map_smul,smul_eq_mul]
  by_cases h : q = 0
  · simp only [h,b,ite_true,pow_zero,one_mul]
  · simp only [b,if_neg h,zero_mul,zero_add]

#print axioms price_selected_jet
end SelectedLabelGeometry

section Reading
variable (G pol T)
local notation "hist" => (fun R : ℝ => constructedMeanGrade A
  (fun z ↦ «D».readGlobalMeanTensor T z.1) R (G.table pol).operator)

/-- A pointwise read of the same native response, without a derivative
Leibniz factor in the smallness condition. -/
theorem signed_part_response (C : ℝ) (q : ℕ) {m : ℕ} {v : Pos} {U B : ℝ}
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (reader : ∀ a, ForcingJet m v «D».domain «D».domain (geo a).response U)
    (value : ∀ z : «D».domain, ‖(v:ℝ)^q • (hist C q).1 z‖ ≤ B)
    (z : «D».domain) (b : Fin (A z).count) (l : Fin ((A z).menu b).count) :
    |(v:ℝ)^q * G.signedPart pol T C q z b l| ≤ U*B := by
  obtain ⟨a,ha⟩ := (G.labels z).surjective ⟨b,l⟩
  have norm : ‖(geo a).response z.val‖ ≤ U := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      (reader a).budget.2.2 0 (Nat.zero_le _) z.val z.property
  have named : (geo a).response z.val ((hist C q).1 z) =
      G.signedPart pol T C q z (G.labels z a).1 (G.labels z a).2 := by
    unfold SelectedLabelGeometry.response signedPart
    rw [nativeMeanResponse_apply,(geo a).sameMask z,(geo a).coefficient_same z] <;> rfl
  rw [ha] at named
  have bill := ((geo a).response z.val).le_opNorm ((v:ℝ)^q • (hist C q).1 z)
  have paid := bill.trans (mul_le_mul norm (value z) (norm_nonneg _) (reader a).budget.2.1)
  rw [map_smul,smul_eq_mul,Real.norm_eq_abs,named] at paid
  exact paid

#print axioms signed_part_response

private abbrev selectorFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev selectorFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] selectorFormNorm selectorFormSeminorm

private abbrev selectorFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] selectorFormSpace

private abbrev selectorStressReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] selectorStressReaderNorm

theorem signed_head_response {m : ℕ} {v : Pos} {U B : ℝ}
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (reader : ∀ a, ForcingJet m v «D».domain «D».domain (geo a).response U)
    (target : ForcingJet m v «D».domain «D».domain
      (chartTensorField (site.chart i) T.val) B) :
    ∀ C : ℝ, ∀ (z : «D».domain) b l, |G.signedPart pol T C 0 z b l| ≤
      U*(‖integerFeedbackStressRead «D».stress‖*B) := by
  intro C z b l
  have column := «D».zeroGrade_forcingJet_of_chartTensor T m v B target.smooth
    ⟨target.budget.2.1,target.budget.2.2⟩
  have value (x : «D».domain) :
      ‖(v:ℝ)^0 • (hist C 0).1 x‖ ≤ ‖integerFeedbackStressRead «D».stress‖*B := by
    rw [(constructedMeanGrade_initial A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator).1]
    simpa only [pow_zero,one_smul,one_mul,norm_iteratedFDeriv_zero,
      NormalMeanChart.gradeTarget,ite_true] using
      column.budget.2.2 0 (Nat.zero_le _) x.val x.property
  simpa only [pow_zero,one_mul] using
    G.signed_part_response pol T C 0 geo reader value z b l

#print axioms signed_head_response

theorem signed_tail_response (C : ℝ) {m : ℕ} {v : Pos} {U : ℝ}
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (reader : ∀ a, ForcingJet m v «D».domain «D».domain (geo a).response U)
    (H : Fin (degree+1) → X → Cov)
    (same : ∀ j (z : «D».domain), H j z.val = (hist C j.val).1 z)
    (fee : Fin (degree+1) → ℝ)
    (forcing : ∀ j, ForcingJet m v «D».domain «D».domain ((v:ℝ)^j.val • H j) (fee j)) :
    ∀ (z : «D».domain) b l, ∀ j : Fin degree,
      |(v:ℝ)^(j.val+1) * G.signedPart pol T C (j.val+1) z b l| ≤ U * fee j.succ := by
  intro z b l j
  refine G.signed_part_response pol T C (j.val+1) geo reader ?_ z b l
  intro x
  rw [← show H j.succ x.val = (hist C (j.val+1)).1 x from same j.succ x]
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Pi.smul_apply,Fin.val_succ] using
    (forcing j.succ).budget.2.2 0 (Nat.zero_le _) x.val x.property

#print axioms signed_tail_response
end Reading
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
