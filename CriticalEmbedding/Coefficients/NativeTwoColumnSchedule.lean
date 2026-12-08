import CriticalEmbedding.Coefficients.NativeFundedLowShapeColumns
import CriticalEmbedding.Coefficients.NativePolarTerminalBudgets

/-! An early smoothing radius for columns of size two, followed by the
reader and ratio tolerances of a finite family of physical rooms. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
  CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
  Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  Endpoint Installation Installation.PolarGap Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.FiniteInstallationFamily CriticalEmbedding.Reference CriticalEmbedding.ThirdBatch07.TerminalMixedGram
  Installation.TerminalMetricBudget.InstalledPacket
open scoped ContDiff BigOperators Topology InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

section Smooth

variable {n q : ℕ} {S M ι : Type*} [Fintype ι] [TopologicalSpace M]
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
    (atlas : BufferedScalarAtlas ι n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (radius cap : ℝ) : Prop :=
  ∀ (c : ι→X) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
    ∀ μ : ℝ,0<μ → μ≤1 → ∀ (F W : M→Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      ‖atlas.lowPosition c s W hW‖≤cap → ∀ (m : ℕ) (b : ℝ), 0<b → 2*b≤atlas.radius →
    ∀ D : SymmetricTensorSection (I:=IM) (M:=M),
    let pair := smoothedCorrectionPair m ((s:ℝ)*b) atlas.part atlas.chart atlas.cutoff W D
    let current := installedPosition F pair.1 ((s:ℝ)*μ)
    ∀ (i : ι) (O : Set X), IsOpen O → O⊆atlas.observationSet c s i →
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
    (atlas : BufferedScalarAtlas ι n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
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
  obtain ⟨t₀,ht,a₀,ha,ut,ua,spend⟩ := finite_polar_terminal_caps
    (Finset.univ : Finset I) amp (fun _ => δ₇) (fun i _ => hAmp i) (fun _ _ => hδ)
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
  have bound := spend τ A entry old t ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩ hA parts
    entryOne limit i (Finset.mem_univ i)
  have ampSmall : A*totalRatio τ t≤amp i := bound.1
  have inner := ampSmall.trans (min_le_right _ _)
  refine ⟨ampSmall.trans (min_le_left _ _),bound.2,inner.trans (min_le_left _ _),?_⟩
  apply (le_div_iff₀ (price i)).mp
  simpa only [one_div] using inner.trans (min_le_right _ _)

end Columns

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
