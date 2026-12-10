import CriticalEmbedding.Coefficients.NativeFundedLowShapeColumns
import CriticalEmbedding.Installation.FiniteStageMetricBudget

/-! An early smoothing radius for columns of size two, followed by the
reader and ratio tolerances of a finite family of physical rooms. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
  CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
  Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  Endpoint Installation Installation.PolarGap Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.FiniteStageMetricBudget Installation.FiniteInstallationFamily CriticalEmbedding.Reference CriticalEmbedding.ThirdBatch07.TerminalMixedGram
  Installation.TerminalMetricBudget.InstalledPacket
open scoped ContDiff BigOperators Topology InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

section Smooth

variable {n q : ℕ} {S M «ι» : Type*} [Fintype «ι»] [TopologicalSpace M]
  [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Shape" => S →L[ℝ] Eu q
local notation "Table" => (Shape) × (X →L[ℝ] (Shape))

/-- A numerical smoothing tolerance at the absolute bound two. It controls
all graphs, vector corrections, scales and normal columns with these
bounds, before any one of these objects is selected. -/
def OriginalTwoColumnSmoothing (g : CriticalEmbedding.Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (radius cap : ℝ) : Prop :=
  ∀ (c : «ι»→X) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ μ : ℝ,0<μ → μ≤1 → ∀ (F W : M→Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      ‖atlas.lowPosition c s W hW‖≤cap → ∀ (m : ℕ) (b : ℝ), 0<b → 2*b≤atlas.radius →
    ∀ «D» : SymmetricTensorSection (I:=IM) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) atlas.part atlas.chart atlas.cutoff W «D»
    let current := installedPosition F pair.1 ((s:ℝ)*μ)
    ∀ (i : «ι») (O : Set X), IsOpen O → O⊆atlas.observationSet c s i →
    let chart := atlas.chart i
    let f := nativePosition (F ∘ (chart.symm : X→M)) (c i) s
    let fbar := nativePosition (current ∘ (chart.symm : X→M)) (c i) s
    (∀ y∈O, ‖iteratedFDeriv ℝ 2 f y‖≤2 ∧ ‖iteratedFDeriv ℝ 3 f y‖≤2) →
    ∀ (frame : X→Eu q→L[ℝ] Y) (strength : X→Eu q→L[ℝ] Eu q),
    let ν := physicalShapeColumns frame strength
    (∀ k y,y∈O → DifferentiableAt ℝ (ν k) y ∧ ν k y∈firstJetNormal (fderiv ℝ f y) ∧
      ‖ν k y‖≤2 ∧ ‖fderiv ℝ (ν k) y‖≤2) →
    let actual := physicalMaterialShapeRow j μ f frame strength
    let smoothed := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
    ∀ y∈O, DifferentiableAt ℝ actual y → ∀ target : Table,
      dist (physicalShapeJetAt actual y) target ≤ 3*radius/4 →
      dist (physicalShapeJetAt smoothed y) target < radius

theorem exists_original_two_column_smoothing (g : CriticalEmbedding.Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (radius : ℝ) (hr : 0<radius) :
    ∃ cap>(0:ℝ),cap≤1 ∧ OriginalTwoColumnSmoothing (q:=q) g atlas j radius cap :=
  exists_funded_smoothed_jet_room (q:=q) g atlas j 2 radius hr

end Smooth

section Columns

variable {n d p q : ℕ} {Reg Lab Donor Copy : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]

local notation "X" => Eu n
local notation "Y" => Eu p
local notation "Q" => Eu q
local notation "Win" => Window Reg Lab Donor Copy n d p
/-- The retained receipt from the terminal-reader price, in its original
physical window. The old column is the actual gained material column. -/
def TwoColumnRoom (hist : ShapePrices) (η D_C : ℝ) : Prop :=
  ∀ {J : ℕ}, 1≤J → ∀ {K Ω : Set X}
      {init : MainPacket.Event Lab d→ℝ} {w : Win} {frame : OldFrame n p q},
    ShapeInputs J K Ω init hist w frame → w.μ≤η → w.μ*D_C≤1 →
    (∀ i y,y∈w.observations → DifferentiableAt ℝ (gainedOldColumn frame w.C i) y ∧
      ‖fderiv ℝ (gainedOldColumn frame w.C i) y‖≤1) →
    ∀ (F : X→Y) (offset : Y), EqOn F (fun y => (w.old+w.Z) y-offset) w.domain →
    ∀ i y,y∈w.observations →
      let ν := physicalShapeColumns (terminalCarrierFrame w frame) (terminalHeldStrength frame w.C) i
      DifferentiableAt ℝ ν y ∧ ν y∈firstJetNormal (fderiv ℝ F y) ∧
        ‖ν y‖≤2 ∧ ‖fderiv ℝ ν y‖≤2

variable {I : Type*} [Fintype I]

private theorem column_scale_floor {I : Type*} (s : Finset I) (goal : I→ℝ)
    (positive : ∀ i∈s,0<goal i) :
    ∃ b>(0:ℝ),b≤1 ∧ ∀ i∈s,b≤goal i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | @insert i s fresh ih =>
    obtain ⟨b,pos,one,below⟩ := ih (fun j hj => positive j (Finset.mem_insert_of_mem hj))
    refine ⟨min b (goal i),lt_min pos (positive i (Finset.mem_insert_self _ _)),
      (min_le_left _ _).trans one,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (below j old)

/-- The reader bound and the full H7 allowance are paid after the
individual held histories. Both width caps are selected before the
terminal ratio, slope and old error. -/
theorem finite_two_column_schedule (hist : I→ShapePrices) (axes η₇ δ₇ : ℝ)
    (hx : 0≤axes) (hη : 0<η₇) (hδ : 0<δ₇) :
    ∃ reader threshold : I→ℝ,(∀ i,0<reader i) ∧ (∀ i,0<threshold i) ∧
    (∀ i,TwoColumnRoom (n:=n) (d:=d) (p:=p) (q:=q) (Reg:=Reg) (Lab:=Lab)
      (Donor:=Donor) (Copy:=Copy) (hist i) (threshold i) (reader i)) ∧
    ∃ ratioCap>(0:ℝ),∃ slopeCap>(0:ℝ),ratioCap≤1 ∧ slopeCap≤1 ∧
      ∀ {m : ℕ} (τ A entry old : ℝ) (t : Fin (m+1)→ℝ),
      τ∈Ioc (0:ℝ) ratioCap → A∈Ioc (0:ℝ) slopeCap → (∀ i,t i∈Ioc (0:ℝ) 1) →
      entry≤1 → old≤τ^2*(entry/4)/((m:ℝ)+2) →
      τ*(2*(1+(2:ℝ))*axes)≤1 ∧
      ∀ i,let μ := A*totalRatio τ t
          μ≤η₇ ∧ old+τ+μ≤δ₇ ∧ μ≤threshold i ∧ μ*reader i≤1 := by
  classical
  choose η positive D_C price fit using fun i => exists_funded_low_shape_columns
    (n:=n) (d:=d) (p:=p) (q:=q) (Reg:=Reg) (Lab:=Lab) (Donor:=Donor) (Copy:=Copy) (hist i)
  let amp (i : I) := min η₇ (min (η i) ((D_C i)⁻¹))
  have hAmp (i : I) : 0<amp i := lt_min hη (lt_min (positive i) (inv_pos.mpr (price i)))
  obtain ⟨a₀,ha,ua,budget⟩ := column_scale_floor Finset.univ amp (fun i _ => hAmp i)
  let t₀ := min 1 (δ₇ / 4)
  have ht : 0 < t₀ := lt_min zero_lt_one (div_pos hδ (by norm_num))
  have ut : t₀ ≤ 1 := min_le_left _ _
  let scale := 2*(1+(2:ℝ))*axes
  have nn : 0≤scale := mul_nonneg (by norm_num) hx
  have hp : 0<1+scale := by linarith
  refine ⟨D_C,η,price,positive,fit,min t₀ ((1+scale)⁻¹),lt_min ht (inv_pos.mpr hp),a₀,ha,
    (min_le_left _ _).trans ut,ua,?_⟩
  intro m τ A entry old t hτ hA parts entryOne limit
  have floor := hτ.2.trans (min_le_right _ _)
  have rate : τ*(1+scale)≤1 := by
    have h := (le_div_iff₀ hp).mp (show τ≤1/(1+scale) by simpa only [one_div] using floor)
    exact h
  refine ⟨(mul_le_mul_of_nonneg_left (show scale≤1+scale by linarith) hτ.1.le).trans rate,?_⟩
  intro i
  have htau : τ ≤ t₀ := hτ.2.trans (min_le_left _ _)
  have unit : τ ≤ 1 := htau.trans ut
  have shrink : totalRatio τ t ≤ τ :=
    mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _ => (parts j).1.le) (fun j _ => (parts j).2))
  have ampSmall : A*totalRatio τ t ≤ amp i :=
    (mul_le_of_le_one_right hA.1.le (shrink.trans unit)).trans
      (hA.2.trans (budget i (Finset.mem_univ _)))
  have pulseBound : A*totalRatio τ t ≤ τ :=
    (mul_le_mul_of_nonneg_left shrink hA.1.le).trans (mul_le_of_le_one_left hτ.1.le (hA.2.trans ua))
  have den : 1 ≤ (m:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have square : τ^2 ≤ τ := by nlinarith [mul_nonneg hτ.1.le (sub_nonneg.mpr unit)]
  have smallOld : old ≤ τ :=
    limit.trans ((div_le_iff₀ (zero_lt_one.trans_le den)).mpr
      (((mul_le_of_le_one_right (sq_nonneg _) (show entry/4 ≤ 1 by linarith)).trans square).trans
        (le_mul_of_one_le_right hτ.1.le den)))
  have total : old+τ+A*totalRatio τ t ≤ δ₇ := by
    have small : τ ≤ δ₇/4 := htau.trans (min_le_right _ _)
    linarith only [smallOld,pulseBound,small,hδ]
  have inner : A*totalRatio τ t ≤ min (η i) ((D_C i)⁻¹) := ampSmall.trans (min_le_right _ _)
  refine ⟨ampSmall.trans (min_le_left _ _),total,inner.trans (min_le_left _ _),?_⟩
  apply (le_div_iff₀ (price i)).mp
  simpa only [one_div] using inner.trans (min_le_right _ _)

end Columns

#print axioms exists_original_two_column_smoothing
#print axioms finite_two_column_schedule
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
