import CriticalEmbedding.Convergence.PhysicalSprayWitness
import CriticalEmbedding.Installation.TerminalMetricBudget

/-!
# Paying the finite installation metric allowances at their original scale

The terminal estimator first fixes a quadratic price from the material phases.
A common held strength can be chosen for a finite family of these prices. Its
remaining price is selected after the held strength and a class of earlier
histories. A single positive cutoff then suffices for the old discrepancy, the
width ratio and the physical stage slope over that family.

The requested divided-jet allowance only involves fixed ratios of slopes when
the stage and reference slopes carry the same amplitude. A material observation
of the installed map can therefore use this allowance even when the amplitude,
the centers and the windows are chosen after both prices. Identifying the stage
uses the actual two consecutive maps and the actual debit in both chart slots.
-/

noncomputable section
open Set Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Convergence
open Installation Smoothing Correction.Phase1 Installation.TerminalMetricBudget
open Installation.NativeAccelerationJets Installation.NativeCircleJets
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open CriticalEmbedding.NewBatch09
open Installation.DonorGramJets (nativeScale)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private abbrev terminalEntryDualSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ)

attribute [local instance 2300] terminalEntryDualSeminorm

private abbrev terminalEntryFormSeminorm (n : ℕ) : SeminormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ)

attribute [local instance 2300] terminalEntryFormSeminorm

universe uTerminalM

variable {n d : ℕ} {M : Type uTerminalM} {«ι» L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M

/-- The share in the stage's own squared slope units. It is defined before
the common amplitude and the final geometric scale. -/
def installationRatioShare (rFinal rStage : ℝ) (m : ℕ) (η : ℝ) : ℝ :=
  (rFinal / rStage)^2 * (η / ((m : ℝ)+1))

theorem installationRatioShare_pos {rFinal rStage η : ℝ} (hf : 0 < rFinal)
    (hs : 0 < rStage) (hη : 0 < η) (m : ℕ) : 0 < installationRatioShare rFinal rStage m η := by
  unfold installationRatioShare
  positivity

theorem initialStageTolerance_commonAmplitude (slope : ℕ → ℝ) (m i : ℕ)
    {a rFinal rStage η : ℝ} (ha : a ≠ 0) (hs : slope i = a*rStage) :
    initialStageTolerance (a*rFinal) slope m η i = installationRatioShare rFinal rStage m η := by
  unfold initialStageTolerance installationRatioShare
  rw [hs]
  have cancel : a*rFinal/(a*rStage) = rFinal/rStage := by
    by_cases h : rStage = 0
    · simp [h]
    · field_simp [ha,h] <;> ring
  rw [cancel]

/-- Recover the physical, undivided allowance at this very stage. -/
theorem installationRatioShare_physical {a rFinal rStage η : ℝ} (hr : rStage ≠ 0) (m : ℕ) :
    (a*rStage)^2 * installationRatioShare rFinal rStage m η = (a*rFinal)^2 * (η / ((m : ℝ)+1)) := by
  unfold installationRatioShare
  field_simp [hr,show (m : ℝ)+1 ≠ 0 by positivity] <;> ring

/-- With an empty family, the strength and cutoff are still positive. -/
theorem exists_common_terminal_strength [Fintype L] (K τ : L → ℝ)
    (hK : ∀ i, 0 ≤ K i) (hτ : ∀ i, 0 < τ i) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, K i / C ^ 2 ≤ τ i/2 := by
  classical
  let p := fun i ↦ 2*K i/τ i
  have hp : ∀ i, 0 ≤ p i := fun i ↦ div_nonneg (mul_nonneg (by norm_num) (hK i)) (hτ i).le
  let C := 1 + ∑ i, p i
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ hp i))
  have hpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C,hC,?_⟩
  intro i
  have hi : p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ i)
  have hC2 : C ≤ C ^ 2 := by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hC)]
  have sumC : (∑ j, p j) ≤ C := by dsimp [C]; linarith
  have bound : 2*K i / τ i ≤ C ^ 2 := hi.trans (sumC.trans hC2)
  have prod := (div_le_iff₀ (hτ i)).mp bound
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  linarith [show C ^ 2 * τ i = τ i * C ^ 2 by ring]

/-- After pricing each actual history class, one smallness scale pays its
three elementary errors at every leaf and every receiving chart. -/
theorem exists_common_terminal_cutoff [Fintype L] (K τ : L → ℝ)
    (hK : ∀ i, 0 < K i) (hτ : ∀ i, 0 < τ i) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i (e t μ : ℝ), e ≤ δ → t ≤ δ → μ ≤ δ →
      K i*(e+t+μ) ≤ τ i/2 := by
  classical
  let p := fun i ↦ 6*K i/τ i
  have hp : ∀ i, 0 ≤ p i := fun i ↦ div_nonneg (mul_nonneg (by norm_num) (hK i).le) (hτ i).le
  let B := 1 + ∑ i, p i
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ hp i))
  have hpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨1/B,one_div_pos.mpr hpos,(div_le_iff₀ hpos).mpr (by simpa using hB),?_⟩
  intro i e t μ he ht hμ
  have hi : p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ i)
  have hprice : 6*K i/τ i ≤ B := hi.trans (by dsimp [B]; linarith)
  have paid := (div_le_iff₀ (hτ i)).mp hprice
  calc
    K i*(e+t+μ) ≤ K i*(1/B+1/B+1/B) := mul_le_mul_of_nonneg_left (by linarith) (hK i).le
    _ = 3*K i/B := by ring
    _ ≤ τ i/2 := (div_le_iff₀ hpos).mpr (by linarith [show B*τ i = τ i*B by ring])

/-- A cap on the common amplitude can be chosen once all stage ratios are
known. This bound uses no comparison of an earlier discrepancy with a later
window. -/
theorem exists_common_installation_amplitude [Fintype L] (r : L → ℝ) (hr : ∀ i, 0 ≤ r i)
    {δ : ℝ} (hδ : 0 < δ) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ a₀ → ∀ i, a*r i ≤ δ := by
  classical
  let B := 1 + ∑ i, r i
  have hB : 0 < B := by dsimp [B]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hr i)]
  refine ⟨δ/B,div_pos hδ hB,?_⟩
  intro a ha hcap i
  have hi : r i ≤ ∑ j, r j := Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i)
  have ri : r i ≤ B := hi.trans (by dsimp [B]; linarith)
  exact (mul_le_mul_of_nonneg_left ri ha).trans ((le_div_iff₀ hB).mp hcap)

section Reading
variable {Reg Label Donor Copy : Type*} [Fintype Label] [Fintype Donor] [Fintype Copy]

/-- Chart data that identifies a geometric window with the real installation.
The new centering constant drops out of its derivative. -/
structure TerminalStageReading (w : Window Reg Label Donor Copy n d (criticalDim n))
    (debit : X → X → X → ℝ) (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ)
    (i : ℕ) (e : OpenPartialHomeomorph M X) : Prop where
  strength : slope i = w.μ
  smoothOld : ContMDiff IM IY ∞ (F i)
  smoothNew : ContMDiff IM IY ∞ (F (i+1))
  maximal : e ∈ IsManifold.maximalAtlas IM ∞ M
  inside : MapsTo w.point w.domain e.target
  old : EqOn (nativePosition (F i ∘ (e.symm : X → M)) w.center w.scale) w.old w.domain
  newPosition : ∃ offset : Y, EqOn (nativePosition (F (i+1) ∘ (e.symm : X → M)) w.center w.scale)
    (fun y ↦ (w.old+w.Z) y - offset) w.domain
  purchased : ∀ y ∈ w.domain, ∀ p q : X,
    H i (e.symm (w.point y)) (inverseChartTangent e (w.point y) p) (inverseChartTangent e (w.point y) q) =
      debit (w.point y) p q

theorem TerminalStageReading.tensor {w : Window Reg Label Donor Copy n d (criticalDim n)}
    {debit : X → X → X → ℝ} {F : ℕ → M → Y} {H : ℕ → Debit} {slope : ℕ → ℝ}
    {i : ℕ} {e : OpenPartialHomeomorph M X}
    (realized : TerminalStageReading w debit F H slope i e) (reads : Window.ReadsDebit.{_,_,_,_,uTerminalM} w debit) :
    EqOn (nativeInstallationStage F H slope i e w.center w.scale) w.residual w.domain := by
  obtain ⟨off,hoff⟩ := realized.newPosition
  have same := reads M F H slope i realized.strength realized.smoothOld realized.smoothNew e
    realized.maximal realized.inside realized.old off hoff realized.purchased
  intro y hy
  ext p q
  exact (same p q hy).symm

/-- Coordinates of a receiving observation in the estimator's material chart. -/
def terminalObservation (center : X) (scale : {r : ℝ // 0 < r}) (c : X)
    (s : {r : ℝ // 0 < r}) (y : X) : X :=
  (scale : ℝ)⁻¹ • (c-center) + ((s : ℝ)/(scale : ℝ)) • y

theorem nativeInstallationStage_recenter (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ)
    (i : ℕ) (e : OpenPartialHomeomorph M X) (center c : X) (scale s : {r : ℝ // 0 < r}) :
    nativeInstallationStage F H slope i e c s =
      (nativeInstallationStage F H slope i e center scale) ∘ terminalObservation center scale c s := by
  funext y
  unfold nativeInstallationStage
  simp only [Function.comp_apply, terminalObservation, smul_add, smul_smul,
    mul_inv_cancel₀ scale.property.ne',one_smul,
    show (scale : ℝ)*((s : ℝ)/(scale : ℝ)) = (s : ℝ) by field_simp [scale.property.ne'] <;> ring]
  congr 1
  abel

/-- All jets of the same installed stage, including order zero. As the
receiving radius contracts, the exact factor is (s/scale)^k. -/
theorem TerminalStageReading.jet {w : Window Reg Label Donor Copy n d (criticalDim n)}
    {debit : X → X → X → ℝ} {F : ℕ → M → Y} {H : ℕ → Debit} {slope : ℕ → ℝ}
    {i J : ℕ} {e : OpenPartialHomeomorph M X} {B : ℝ}
    (realized : TerminalStageReading w debit F H slope i e) (reads : Window.ReadsDebit.{_,_,_,_,uTerminalM} w debit)
    (hO : IsOpen w.domain) (hS : w.observations ⊆ w.domain)
    (row : JetBudget J nativeScale w.domain w.observations w.residual B)
    (c : X) (s : {r : ℝ // 0 < r}) (y : X) (seen : terminalObservation w.center w.scale c s y ∈ w.observations)
    (k : ℕ) (hk : k ≤ J) :
    ‖iteratedFDeriv ℝ k (nativeInstallationStage F H slope i e c s) y‖ ≤
      ((s : ℝ)/(w.scale : ℝ))^k * B := by
  let z := terminalObservation w.center w.scale c s y
  let r := (s : ℝ)/(w.scale : ℝ)
  have hr : 0 < r := div_pos s.property w.scale.property
  have germ := (realized.tensor reads).eventuallyEq_of_mem (hO.mem_nhds (hS seen))
  have atZ : ‖iteratedFDeriv ℝ k (nativeInstallationStage F H slope i e w.center w.scale) z‖ ≤ B := by
    rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
    simpa only [nativeScale,one_pow,one_mul] using row.2.2 k hk z seen
  have pull := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    (nativeInstallationStage F H slope i e w.center w.scale)
    ((w.scale : ℝ)⁻¹ • (c-w.center)) (inv_ne_zero hr.ne') k y
  simp only [inv_inv] at pull
  rw [nativeInstallationStage_recenter F H slope i e w.center c w.scale s]
  change ‖iteratedFDeriv ℝ k (fun p ↦ nativeInstallationStage F H slope i e w.center w.scale
    ((w.scale : ℝ)⁻¹ • (c-w.center)+r • p)) y‖ ≤ r^k*B
  letI : IsBoundedSMul ℝ (X →L[ℝ] ℝ) :=
    .of_norm_smul_le (fun c f ↦ ContinuousLinearMap.opNorm_smul_le c f)
  letI : IsBoundedSMul ℝ (ChartForm X) :=
    .of_norm_smul_le (fun c (f : X →L[ℝ] X →L[ℝ] ℝ) ↦
      ContinuousLinearMap.opNorm_smul_le c f)
  rw [pull]
  have bound := ContinuousMultilinearMap.opNorm_smul_le (r ^ k)
    (iteratedFDeriv ℝ k (nativeInstallationStage F H slope i e w.center w.scale) z)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le k)] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left atZ (pow_nonneg hr.le k))

/-- The general masked terminal estimator also yields prices in this order.
Its reading uses the actual squared stage slope multiplying its material
mean. The four-part instance below further identifies that mean with the
specified original debit. -/
theorem exists_masked_terminal_entry_prices (J : ℕ) (φ : Label → X → ℝ)
    (ψ : MainPacket.Event Label d → X → ℝ) (initial : MainPacket.Event Label d → ℝ)
    (K Ω : Set X) (hK : IsCompact K) (hΩ : IsOpen Ω) (inside : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) Ω) (hψ : ∀ o, ContDiffOn ℝ ∞ (ψ o) Ω)
    (hV : ∀ o, 0 ≤ initial o) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ C ≥ (1 : ℝ), ∀ h : HistoryPrices, ∃ KC : ℝ, 0 < KC ∧
      ∀ w : Window Reg Label Donor Copy n d (criticalDim n), w.C = C →
        w.main.phase = φ → w.main.eventPhase = ψ → w.Valid J K Ω initial → h.Covers w →
        JetBudget J nativeScale w.domain w.observations w.residual (K₀/C ^ 2 + KC*(w.eOld+w.t+w.μ)) ∧
          w.ReadsStage := by
  classical
  obtain ⟨Λ,hΛ,Hτ,hτ,Hpos,hpos,price,hprice,estimate⟩ := exists_terminal_metric_budget
    (Reg := Reg) (κ := Donor) (G := Copy) J φ ψ initial K Ω hK hΩ inside hφ hψ hV
  let cap := ∑ o : MainPacket.Event Label d, ∑ _g : Copy, (5 : ℝ)*price o
  let lead := (2 : ℝ)^(3*J)*cap^2
  have hlead : 0 ≤ lead := by dsimp [lead]; positivity
  refine ⟨1+lead,by linarith,?_⟩
  intro C hC h
  let unitPrice := h.constant J d Λ Hτ Hpos cap C
  refine ⟨max 1 unitPrice,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro w fixed phase events valid covered
  obtain ⟨_,_,_,_,byHistory,read⟩ := estimate w phase events valid
  have prev := byHistory h covered
  change JetBudget J nativeScale w.domain w.observations w.residual
    (lead/w.C ^ 2 + h.constant J d Λ Hτ Hpos cap w.C*(w.eOld+w.t+w.μ)) at prev
  rw [fixed] at prev
  refine ⟨JetBudget.le prev (add_le_add ?_ ?_),read⟩
  · exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg C)
  · exact mul_le_mul_of_nonneg_right (le_max_right 1 unitPrice)
      (add_nonneg (add_nonneg valid.oldError_nonneg valid.t_nonneg) valid.μ_pos.le)

end Reading

section FourPart
open TerminalMetricBudget.InstalledPacket
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : CriticalEmbedding.E n → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- Material phase data used before choosing any held strength. -/
structure FourPartEntryMaterial (T : TerminalFourierData Reg Res Mode X W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site X) where
  compact : Set X
  openSet : Set X
  initial : MainPacket.Event (Label data) (criticalDim n) → ℝ
  separated : T.RowSeparation data
  isCompact : IsCompact compact
  isOpen : IsOpen openSet
  included : compact ⊆ openSet
  phases : ∀ j, ContDiffOn ℝ ∞ (materialPhase T data j) openSet
  eventPhases : ∀ o, ContDiffOn ℝ ∞ (materialEventPhase T data o) openSet
  ceiling : ∀ o, 0 ≤ initial o

/-- Geometric realization of the physical terminal packet. All quantities in
the older history are compared to the same held history class. -/
structure FourPartEntryWindow {T : TerminalFourierData Reg Res Mode X W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site X} (S : FourPartEntryMaterial T data)
    (J : ℕ) (C : ℝ) (history : HistoryPrices)
    (w : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n)) (a : ℝ) where
  cosine : Res → (x : X) → Fin 2 → W x
  sine : Res → (x : X) → Fin 2 → W x
  frame : (x : X) → W x →ₗᵢ[ℝ] Y
  axis : Ax → X → Y
  size : Ax → X → ℝ
  receivingPhase : Ax → X → ℝ
  energy : T.PreservesEnergy cosine sine
  actual : w.main = packet {T with cosAccel := cosine, sinAccel := sine} data frame axis
  receivingSize : w.receiverSize = receivingScale data axis size
  receivingFirsts : w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (receivingPhase i))
  strength : w.C = C
  amplitude : w.μ = a*data.terminalRatio
  orthonormal : ∀ x ∈ w.point '' w.domain, Orthonormal ℝ (fun i : ↥data.axes ↦ axis i x)
  perpendicular : ∀ x ∈ w.point '' w.domain, ∀ i : ↥data.axes, ∀ u : W x, inner ℝ (frame x u) (axis i x) = 0
  valid : w.Valid J S.compact S.openSet S.initial
  covered : history.Covers w

/-- Extract the estimator at its original quantifier order. Its tensor and
its reading of the installed debit use the same window and supplied energy
preserving acceleration pair. -/
theorem FourPartEntryMaterial.prices {T : TerminalFourierData Reg Res Mode X W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site X} (S : FourPartEntryMaterial T data) (J : ℕ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ C ≥ (1 : ℝ), ∀ history : HistoryPrices, ∃ K_C : ℝ, 0 < K_C ∧
      ∀ (w : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n)) (a : ℝ),
      FourPartEntryWindow S J C history w a →
      JetBudget J nativeScale w.domain w.observations w.residual (K₀/C ^ 2 + K_C*(w.eOld+w.t+w.μ)) ∧
      w.ReadsDebit (terminalDebit T data a) := by
  obtain ⟨K₀,hK,price⟩ := exists_four_part_terminal_metric_budget (κ := Donor) (G := Copy)
    J T data S.separated S.initial S.compact S.openSet S.isCompact S.isOpen S.included
    S.phases S.eventPhases S.ceiling
  refine ⟨K₀,hK,?_⟩
  intro C hC history
  obtain ⟨KC,hKC,estimate⟩ := price C hC history
  refine ⟨KC,hKC,?_⟩
  intro w a geo
  have out := estimate w a geo.cosine geo.sine geo.frame geo.axis geo.size geo.receivingPhase
    geo.energy geo.actual geo.receivingSize geo.receivingFirsts geo.strength geo.amplitude
    geo.orthonormal geo.perpendicular geo.valid geo.covered
  exact ⟨out.1,out.2.2.2.2⟩

/-- A finite family of true terminal leaves, indexed for example by a stage
and receiving chart. Fix their phase data and slope ratios before C. Choose
the history ceilings after C, and the common amplitude and all terminal
windows after the resulting cutoff. The conclusion is an actual physical
jet row at the receiving chart and radius. -/
theorem exists_fourPart_terminal_entry_plan [Fintype L]
    (T : L → TerminalFourierData Reg Res Mode X W)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (data l)) (J m : ℕ) {rFinal η : ℝ}
    (hf : 0 < rFinal) (hr : ∀ l, 0 < (data l).terminalRatio) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ history : L → HistoryPrices, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ l : L,
      ∀ w : Window Reg (Label (data l)) Donor Copy n (criticalDim n) (criticalDim n),
      ∀ geo : FourPartEntryWindow (S l) J C (history l) w a, w.eOld ≤ δ → w.t ≤ δ →
      ∀ (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ) (e : OpenPartialHomeomorph M X),
      TerminalStageReading w (terminalDebit (T l) (data l) a) F H slope i e →
      ∀ (c : X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ w.scale → ∀ y : X,
      terminalObservation w.center w.scale c s y ∈ w.observations → ∀ k ≤ J,
      ‖iteratedFDeriv ℝ k (nativeInstallationStage F H slope i e c s) y‖ ≤
        initialStageTolerance (a*rFinal) slope m η i := by
  classical
  let τ := fun l ↦ installationRatioShare rFinal (data l).terminalRatio m η
  have hτ : ∀ l, 0 < τ l := fun l ↦ installationRatioShare_pos hf (hr l) hη m
  choose K₀ hK price using fun l ↦ (S l).prices (Donor := Donor) (Copy := Copy) J
  obtain ⟨C,hC,held⟩ := exists_common_terminal_strength K₀ τ (fun l ↦ (hK l).le) hτ
  refine ⟨C,hC,?_⟩
  intro history
  choose KC hKC read using fun l ↦ price l C hC (history l)
  obtain ⟨δ,hδ,hδ1,small⟩ := exists_common_terminal_cutoff KC τ hKC hτ
  obtain ⟨a₀,ha₀,slopeCap⟩ := exists_common_installation_amplitude
    (fun l ↦ (data l).terminalRatio) (fun l ↦ (hr l).le) hδ
  refine ⟨δ,hδ,hδ1,a₀,ha₀,?_⟩
  intro a ha hcap l w geo he ht F H slope i e actual c s hs y hy k hk
  have hμ : w.μ ≤ δ := by rw [geo.amplitude]; exact slopeCap a ha.le hcap l
  have rest := small l w.eOld w.t w.μ he ht hμ
  have cost : K₀ l/C ^ 2 + KC l*(w.eOld+w.t+w.μ) ≤ τ l := by linarith [held l]
  obtain ⟨row,reads⟩ := read l w a geo
  have priced := actual.jet reads geo.valid.openDomain geo.valid.observed (JetBudget.le row cost) c s y hy k hk
  have ratio : (s : ℝ)/(w.scale : ℝ) ≤ 1 := (div_le_iff₀ w.scale.property).mpr (by simpa using hs)
  have weight : ((s : ℝ)/(w.scale : ℝ))^k ≤ 1 := pow_le_one₀ (div_nonneg s.property.le w.scale.property.le) ratio
  rw [initialStageTolerance_commonAmplitude slope m i ha.ne' (actual.strength.trans geo.amplitude)]
  exact priced.trans ((mul_le_mul_of_nonneg_right weight (hτ l).le).trans_eq (one_mul _))

end FourPart

/-- Physical symmetric first-derivative pairing, in the same slots as the
native metric. Half of its diagonal pairing is the Gram of the increment. -/
def nativeStagePairing (F Z : M → Y) (e : OpenPartialHomeomorph M X)
    (c : X) (s : {r : ℝ // 0 < r}) : X → ChartForm X := fun y ↦
  chartTensorField e (metricCrossTerm (I := IM) F Z) (c + (s : ℝ) • y)

/-- Polarize the actual prior step using its own full increment Z. This
retains the signed old-position cross term independently of the discrepancy
between the self Gram and its purchased debit. -/
theorem nativeInstallationStage_pairing (g : Reference.Draft.Metric n M)
    (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ) (Z : M → Y)
    (step : F (i+1) = F i + Z) (hF : ContMDiff IM IY ∞ (F i)) (hZ : ContMDiff IM IY ∞ Z)
    (e : OpenPartialHomeomorph M X) (c : X) (s : {r : ℝ // 0 < r}) :
    nativeInstallationStage F «D» slope i e c s =
      ((slope i)^2)⁻¹ • (nativeStagePairing (F i) Z e c s +
        ((1/2 : ℝ) • nativeStagePairing Z Z e c s - nativeInstallationDebit («D» i) e c s)) := by
  rw [nativeInstallationStage_eq g F «D» slope i e c s]
  congr 1
  have gram : nativeInstallationMetric g (F i) e c s - nativeInstallationMetric g (F (i+1)) e c s =
      nativeStagePairing (F i) Z e c s + (1/2 : ℝ) • nativeStagePairing Z Z e c s := by
    funext y
    ext p q
    let z := c + (s : ℝ) • y
    have split := congrFun (historyCoefficient_eq g (μ := 1) one_ne_zero (F i) Z hF hZ e p q) z
    simp only [historyCoefficient,one_pow,inv_one,one_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at split
    change chartBilinCoefficient e (originalResidual g (F i)) p q z -
      chartBilinCoefficient e (originalResidual g (F (i+1))) p q z =
      chartBilinCoefficient e (metricCrossTerm (I := IM) (F i) Z) p q z +
        (1/2 : ℝ)*chartBilinCoefficient e (metricCrossTerm (I := IM) Z Z) p q z
    rw [step]
    linarith
  rw [gram]
  abel

section Entrance
open TerminalMetricBudget.InstalledPacket
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : CriticalEmbedding.E n → Type*} [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
variable [Fintype «ι»] [Fintype L]

/-- One chart observation is covered by an actual small window of the family.
The family member, its center and its scale may all change with the point. -/
def FourPartObservationCovered
    (T : L → TerminalFourierData Reg Res Mode X W)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (data l)) (J : ℕ) (C : ℝ) (history : L → HistoryPrices)
    (δ a : ℝ) (F : ℕ → M → Y) (H : ℕ → Debit) (slope : ℕ → ℝ) (i : ℕ)
    (e : OpenPartialHomeomorph M X) (c : X) (s : {r : ℝ // 0 < r}) (y : X) : Prop :=
  ∃ (l : L) (w : Window Reg (Label (data l)) Donor Copy n (criticalDim n) (criticalDim n)),
    Nonempty (FourPartEntryWindow (S l) J C (history l) w a) ∧ w.eOld ≤ δ ∧ w.t ≤ δ ∧
    TerminalStageReading w (terminalDebit (T l) (data l) a) F H slope i e ∧
    (s : ℝ) ≤ w.scale ∧ terminalObservation w.center w.scale c s y ∈ w.observations

/-- A selectable class of actual histories can meet the cutoff determined
by its own ceiling. The property P records any other conclusions of the
physical construction on precisely the maps and the scale that are selected.
A ceiling fitted only after picking the final history does not supply
the selection hypothesis here. -/
theorem exists_paid_terminal_observations (A : BufferedScalarAtlas «ι» n M)
    (T : L → TerminalFourierData Reg Res Mode X W)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (data l))
    (J m : ℕ) {rFinal η : ℝ} (hf : 0 < rFinal) (hr : ∀ l, 0 < (data l).terminalRatio) (hη : 0 < η)
    (P : ℝ → («ι» → X) → {r : ℝ // 0 < r} → (ℕ → M → Y) → (ℕ → Debit) → (ℕ → ℝ) → Prop)
    (select : ∀ C ≥ (1 : ℝ), ∃ h : L → HistoryPrices, ∀ δ : ℝ, 0 < δ → ∀ cap : ℝ, 0 < cap →
      ∃ a : ℝ, 0 < a ∧ a ≤ cap ∧ ∃ (c : «ι» → X) (s : {r : ℝ // 0 < r})
      (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ), P a c s F «D» slope ∧
        ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
          FourPartObservationCovered (Donor := Donor) (Copy := Copy) T data S J C h δ a
            F «D» slope i (A.chart j) (c j) s z) :
    ∃ a : ℝ, 0 < a ∧ ∃ (c : «ι» → X) (s : {r : ℝ // 0 < r})
      (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ), P a c s F «D» slope ∧
      ∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k ≤ J,
        ‖iteratedFDeriv ℝ k (nativeInstallationStage F «D» slope i (A.chart j) (c j) s) z‖ ≤
          initialStageTolerance (a*rFinal) slope m η i := by
  obtain ⟨C,hC,prices⟩ := exists_fourPart_terminal_entry_plan (M := M) (Donor := Donor) (Copy := Copy)
    T data S J m hf hr hη
  obtain ⟨h,build⟩ := select C hC
  obtain ⟨δ,hδ,_,cap,hcap,priced⟩ := prices h
  obtain ⟨a,ha,hac,c,s,F,«D»,slope,physical,cover⟩ := build δ hδ cap hcap
  refine ⟨a,ha,c,s,F,«D»,slope,physical,?_⟩
  intro i hi j z hz k hk
  obtain ⟨l,w,⟨geo⟩,he,ht,actual,scale,seen⟩ := cover i hi j z hz
  exact priced a ha hac l w geo he ht F «D» slope i (A.chart j) actual (c j) s scale z seen k hk

/-- The actual first entrance and the reserve on the reference derivative. -/
def TerminalInstallationEntrance (A : BufferedScalarAtlas «ι» n M) (blocks : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ j, 0 < analytic j) (g : Reference.Draft.Metric n M)
    (Fstar : M → Y) (μ : ℝ) (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) : Prop :=
  let h₀ := physicalInitialAmplitude A blocks analytic ρ hρ
  let hp := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
  let hsmall : h₀ < 1 := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).2.1.trans_lt (by norm_num)
  BlockEntrance (PhysicalIterationStandard A c s hs blocks g Fstar ((s : ℝ)*μ))
    PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0
    (physicalUniformThreshold A blocks analytic ρ hρ) ρ 0 (PhysicalIterationState.first h₀ hp hsmall) ∧
  ∀ h width : ℝ, 0 < h → h ≤ h₀ → 0 < width → width ≤ 1 →
    ∀ j k, 2 ≤ k → k ≤ (blocks 1).grade → ∀ z ∈ A.observationSet c s j,
    (width*h^(blocks 0).ε)^(k-1) * ‖iteratedFDeriv ℝ k (fderiv ℝ (nativeReferenceMap A c s Fstar j)) z‖ ≤ 1/2

/-- Add the two error prices before restoring the squared-slope units. -/
private theorem terminal_pair_jet_price {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (cross self debit : X → V) (k : ℕ) (z : X) (slope fee : ℝ)
    (hc : ContDiffAt ℝ k cross z) (hs : ContDiffAt ℝ k self z) (hb : ContDiffAt ℝ k debit z)
    (crossPrice : ‖iteratedFDeriv ℝ k cross z‖ ≤ fee)
    (debitPrice : ‖iteratedFDeriv ℝ k ((1/2 : ℝ) • self - debit) z‖ ≤ fee) :
    ‖iteratedFDeriv ℝ k ((slope^2)⁻¹ • (cross + ((1/2 : ℝ) • self - debit))) z‖ ≤
      (slope^2)⁻¹ * (fee+fee) := by
  have halfSelf : ContDiffAt ℝ k ((1/2 : ℝ) • self) z := hs.const_smul (1/2 : ℝ)
  have difference : ContDiffAt ℝ k ((1/2 : ℝ) • self - debit) z := halfSelf.sub hb
  have full : ContDiffAt ℝ k (cross + ((1/2 : ℝ) • self - debit)) z := hc.add difference
  rw [iteratedFDeriv_const_smul_apply (a := (slope^2)⁻¹) full,
    iteratedFDeriv_add_apply hc difference]
  have bound := ContinuousMultilinearMap.opNorm_smul_le (slope^2)⁻¹
    (iteratedFDeriv ℝ k cross z + iteratedFDeriv ℝ k ((1/2 : ℝ) • self - debit) z)
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg slope))] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add crossPrice debitPrice))
    (inv_nonneg.mpr (sq_nonneg slope)))

/-- Convert the old-map cross estimate and the self-Gram debit estimate
at this chart point into its stage allowance, at the original scale. -/
private theorem terminal_prior_stage_price (g : Reference.Draft.Metric n M)
    (F : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ) (m i k : ℕ) (Z : M → Y)
    (step : F (i+1) = F i + Z) (smoothF : ContMDiff IM IY ∞ (F i)) (smoothZ : ContMDiff IM IY ∞ Z)
    (smoothD : CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) (pos : 0 < slope i)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) (z : X) (inside : c + (s : ℝ) • z ∈ e.target)
    (μ h₀ : ℝ)
    (crossPrice : ‖iteratedFDeriv ℝ k (nativeStagePairing (F i) Z e c s) z‖ ≤
        μ^2 * ((h₀/4)/((m : ℝ)+1)))
    (debitPrice : ‖iteratedFDeriv ℝ k
        ((1/2 : ℝ) • nativeStagePairing Z Z e c s - nativeInstallationDebit («D» i) e c s) z‖ ≤
        μ^2 * ((h₀/4)/((m : ℝ)+1))) :
    ‖iteratedFDeriv ℝ k (nativeInstallationStage F «D» slope i e c s) z‖ ≤
      initialStageTolerance μ slope m (h₀/2) i := by
  let cross := nativeStagePairing (F i) Z e c s
  let self := nativeStagePairing Z Z e c s
  let debit := nativeInstallationDebit («D» i) e c s
  have affine : ContDiffAt ℝ ∞ (fun y : X ↦ c + (s : ℝ) • y) z :=
    (contDiff_const.add (contDiff_id.const_smul (s : ℝ))).contDiffAt
  have regular (U V : M → Y) (hu : ContMDiff IM IY ∞ U) (hv : ContMDiff IM IY ∞ V) :
      ContDiffAt ℝ k (nativeStagePairing U V e c s) z :=
    (((chartTensorField_metricCrossTerm_contDiffOn e he U V hu hv).contDiffAt
      (e.open_target.mem_nhds inside)).comp z affine).of_le (by simp)
  have hb : ContDiffAt ℝ k debit z :=
    (((maximalTensorCoordinates_contDiffOn he smoothD.2).contDiffAt
      (e.open_target.mem_nhds inside)).comp z affine).of_le (by simp)
  rw [nativeInstallationStage_pairing g F «D» slope i Z step smoothF smoothZ e c s]
  apply (terminal_pair_jet_price cross self debit k z (slope i) _
    (regular (F i) Z smoothF smoothZ) (regular Z Z smoothZ smoothZ) hb crossPrice debitPrice).trans_eq
  unfold initialStageTolerance
  field_simp [pos.ne',show (m : ℝ)+1 ≠ 0 by positivity] <;> ring

/-- Jointly choose the terminal strengths and cutoffs before the installation.
Every observation represented by terminal packets uses the physical estimator.
A preceding elementary operation may instead supply the separate estimates
for its old-increment cross term and for its self Gram minus its purchased
debit. These estimates apply to ordinary and pulse operations as well. -/
theorem exists_physicalTerminalEntry (A : BufferedScalarAtlas «ι» n M) (blocks : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ j, 0 < analytic j)
    (T : L → TerminalFourierData Reg Res Mode X W)
    (data : L → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (S : ∀ l, FourPartEntryMaterial (T l) (data l)) (m : ℕ) {rFinal : ℝ} (hf : 0 < rFinal)
    (hr : ∀ l, 0 < (data l).terminalRatio) :
    let h₀ := physicalInitialAmplitude A blocks analytic ρ hρ
    ∃ C : ℝ, 1 ≤ C ∧ ∀ histories : L → HistoryPrices, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∀ (hn : 7 ≤ n) (g g' : Reference.Draft.Metric n M) (b : M → E (2*n+1)) (δgraph : ℝ)
      (f fRef u : M → E (2*n-1)) (H : Debit) (Cgraph aGraph ηgraph : ℝ),
      PhysicalSpraySource hn g g' b δgraph f fRef u H Cgraph aGraph ηgraph →
      (blocks 0).grade ≤ (blocks 1).grade+1 →
      ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1),
      RealizedSprayNativeClass A g' H fRef u (initialCriticalGraph hn δgraph u b)
        (a*rFinal) h₀ ((blocks 1).grade+1) s →
      ∀ (F P : ℕ → M → Y) («D» : ℕ → Debit) (slope : ℕ → ℝ),
      F 0 = initialCriticalGraph hn δgraph u b →
      (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      (∀ x v w, (∑ i ∈ Finset.range m, «D» i x v w) = H x v w) →
      (∀ i < m, 0 < slope i) → (∀ i < m, ContMDiff IM IY ∞ (P i)) →
      (∀ i < m, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor («D» i)) →
      (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j,
        FourPartObservationCovered (Donor := Donor) (Copy := Copy) T data S (blocks 0).grade C histories δ a
          F «D» slope i (A.chart j) (c j) s z ∨
        let Z := ((s : ℝ)*slope i) • P i
        ∀ k ≤ (blocks 0).grade,
          ‖iteratedFDeriv ℝ k (nativeStagePairing (F i) Z (A.chart j) (c j) s) z‖ ≤
              (a*rFinal)^2 * ((h₀/4)/((m:ℝ)+1)) ∧
          ‖iteratedFDeriv ℝ k ((1/2 : ℝ) • nativeStagePairing Z Z (A.chart j) (c j) s -
            nativeInstallationDebit («D» i) (A.chart j) (c j) s) z‖ ≤
              (a*rFinal)^2 * ((h₀/4)/((m:ℝ)+1))) →
      (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 2 ≤ k → k ≤ (blocks 1).grade →
        (h₀^(blocks 0).ε)^(k-1) * ‖iteratedFDeriv ℝ (k+1)
          (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤ referenceJetStageQuarter m (slope i)) →
      TerminalInstallationEntrance A blocks analytic ρ hρ ha g (F m) (a*rFinal) c s hs := by
  intro h₀
  have hp : 0 < h₀ := (physicalInitialAmplitude_spec A blocks analytic ρ hρ ha).1
  obtain ⟨C,hC,plan⟩ := exists_fourPart_terminal_entry_plan (M := M) (Donor := Donor) (Copy := Copy)
    T data S (blocks 0).grade m hf hr (show 0 < h₀/2 by positivity)
  refine ⟨C,hC,?_⟩
  intro histories
  obtain ⟨δ,hδ,hδ1,a₀,ha₀,price⟩ := plan histories
  refine ⟨δ,hδ,hδ1,min a₀ (1/rFinal),lt_min ha₀ (one_div_pos.mpr hf),?_⟩
  intro a apos acap hn g g' b δgraph f fRef u H Cgraph aGraph ηgraph source grade c s hs native
    F P «D» slope start step split slopes smooth smoothDebit covered position
  have ham : a*rFinal ≤ 1 := (le_div_iff₀ hf).mp (acap.trans (min_le_right _ _))
  have smoothF (i : ℕ) (hi : i ≤ m) : ContMDiff IM IY ∞ (F i) := by
    induction i with
    | zero => rw [start]; exact source.raw.graphSmooth
    | succ i ih =>
      have him : i < m := by omega
      rw [step i him]
      exact (ih him.le).add ((show ContDiff ℝ ∞ (fun v : Y ↦ ((s : ℝ)*slope i) • v) from
        contDiff_id.const_smul _).contMDiff.comp (smooth i him))
  refine PhysicalSpraySource.install_at_scale hn A blocks g g' analytic ρ hρ ha b δgraph f fRef u H Cgraph aGraph ηgraph
    source (a*rFinal) (mul_pos apos hf) ham grade c s hs native F P «D» slope m start step split slopes smooth
    smoothDebit ?_ position
  intro i hi j z hz k hk
  rcases covered i hi j z hz with window | earlier
  · obtain ⟨l,w,⟨geo⟩,he,ht,actual,size,seen⟩ := window
    exact price a apos (acap.trans (min_le_left _ _)) l w geo he ht F «D» slope i (A.chart j) actual
      (c j) s size z seen k hk
  · let Z := ((s : ℝ)*slope i) • P i
    have hZ : ContMDiff IM IY ∞ Z :=
      (show ContDiff ℝ ∞ (fun v : Y ↦ ((s : ℝ)*slope i) • v) from
        contDiff_id.const_smul _).contMDiff.comp (smooth i hi)
    have inside := nativeOuterCutoff_support_in_chart (A.supportCutoff j) (c j) s hz
    obtain ⟨cross,debit⟩ := earlier k hk
    exact terminal_prior_stage_price g F «D» slope m i k Z (step i hi) (smoothF i hi.le) hZ
      (smoothDebit i hi) (slopes i hi) (A.chart j) (A.smoothChart j) (c j) s z inside
      (a*rFinal) h₀ cross debit

#print axioms initialStageTolerance_commonAmplitude
#print axioms TerminalStageReading.jet
#print axioms exists_masked_terminal_entry_prices
#print axioms FourPartEntryMaterial.prices
#print axioms exists_fourPart_terminal_entry_plan
#print axioms exists_paid_terminal_observations
#print axioms exists_physicalTerminalEntry

end Entrance
end CriticalEmbedding.Convergence
end

