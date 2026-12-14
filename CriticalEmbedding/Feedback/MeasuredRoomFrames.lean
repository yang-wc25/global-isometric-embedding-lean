import CriticalEmbedding.Feedback.MeasuredTerminalRows

/-!
# Terminal material on the elected room

The actual basis and cutoff prices pay the terminal frame and its held
strength. The residual is charged against the model floor on the same
window. Its open domain allows differentiation of the installed germ;
the sampled set alone is used for every numerical estimate.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped NNReal ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation Installation.PolarGap Correction.Phase1 Correction.IntegerCarriers NewBatch09
open CriticalEmbedding.Phase1 Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n q : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E q
local notation "Form" => Model →L[ℝ] Model →L[ℝ] ℝ
set_option backward.isDefEq.respectTransparency false
private abbrev measuredFramesMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev measuredFramesMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev measuredFramesMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)
private abbrev measuredFramesMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
attribute [local instance 2300] measuredFramesMapNorm measuredFramesMapSeminorm measuredFramesMapSpace measuredFramesMapOpNorm
@[reducible] private local instance measuredFramesDualNorm : NormedAddCommGroup (Model →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance measuredFramesDualSpace : NormedSpace ℝ (Model →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance measuredFramesFormNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance measuredFramesFormSpace : NormedSpace ℝ Form := inferInstance
@[reducible] private local instance measuredFramesSynthNorm : NormedAddCommGroup (Q →L[ℝ] Form) := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance measuredFramesSynthSpace : NormedSpace ℝ (Q →L[ℝ] Form) := inferInstance

open Installation.FirstJetClass Installation.NativeAccelerationJets

open Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open Installation.DonorGramJets (nativeScale)
open GlobalEmbedding.NormalPolar

variable {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy] {d : ℕ}
local notation "Win" => Window Reg Id Donor Copy n d (criticalDim n)
local notation "Tensor" => Model →L[ℝ] Model →L[ℝ] Q

/-- Centering the installed map subtracts a constant. On the open room its
first two derivatives and hence its shape synthesis are unchanged. -/
private theorem measured_shifted_terminal_identity (w : Win) (f : OldFrame n (criticalDim n) q)
    (old : Model → Y) (offset : Y) {O : Set Model} (opened : IsOpen O)
    (installed : EqOn old (fun y ↦ (w.old+w.Z) y-offset) O) :
    (∀ y ∈ O, fderiv ℝ old y = fderiv ℝ (w.old+w.Z) y) ∧
    (∀ i : Fin q, EqOn (normalizedNormalShapeRow w.μ old (terminalCarrierColumn w f i))
      (normalizedNormalShapeRow w.μ (w.old+w.Z) (terminalCarrierColumn w f i)) O) ∧
    ∀ y ∈ O, normalRowSynthesis w.μ old (terminalCarrierColumn w f) y =
      normalRowSynthesis w.μ (w.old+w.Z) (terminalCarrierColumn w f) y := by
  have df : EqOn (fderiv ℝ old) (fderiv ℝ (w.old+w.Z)) O := by
    intro y hy
    have germ : old =ᶠ[𝓝 y] (fun z ↦ (w.old+w.Z) z-offset) :=
      installed.eventuallyEq_of_mem (opened.mem_nhds hy)
    exact germ.fderiv_eq.trans (fderiv_sub_const offset)
  have hess (y : Model) (hy : y ∈ O) : fderiv ℝ (fderiv ℝ old) y =
      fderiv ℝ (fderiv ℝ (w.old+w.Z)) y :=
    (df.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq
  have eq (i : Fin q) : EqOn (normalizedNormalShapeRow w.μ old (terminalCarrierColumn w f i))
      (normalizedNormalShapeRow w.μ (w.old+w.Z) (terminalCarrierColumn w f i)) O := by
    intro y hy
    simp only [normalizedNormalShapeRow,nativeSecondFormArray,df hy,hess y hy]
  refine ⟨fun _ hy ↦ df hy,eq,?_⟩
  intro y hy
  apply ContinuousLinearMap.ext
  intro v
  simp only [normalRowSynthesis_apply,fun i ↦ eq i hy]

/-- Transfer the residual identity, including its derivatives, to the
installed chart without requiring an open sampled set. -/
theorem measured_room_material (w : Win) (f : OldFrame n (criticalDim n) q) (J : ℕ)
    (hJ : 1 ≤ J) {K U : Set Model} {initial : MainPacket.Event Id d → ℝ}
    {hist : ShapePrices} (history : ShapeInputs J K U initial hist w f)
    (F₀ E₀ V Sm α K₀ KC : ℝ) (ops : TerminalFrameStrengthBudget w f J F₀ E₀ V)
    (small : K₀/w.C^2+KC*(w.eOld+w.t+w.μ) ≤ α/2)
    (residual : JetBudget J nativeScale w.domain w.observations (shapeResidual w f)
      (K₀/w.C^2+KC*(w.eOld+w.t+w.μ)))
    (model : JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Sm)
    (floor : ∀ y ∈ w.observations, ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel w f y)‖)
    (O Z : Set Model) (opened : IsOpen O) (domain : O ⊆ w.domain)
    (sample : Z ⊆ O) (observed : Z ⊆ w.observations)
    (chart : Model → Y) (offset : Y)
    (installed : EqOn (nativePosition chart w.center w.scale) (fun y ↦ (w.old+w.Z) y-offset) O) :
    let old := nativePosition chart w.center w.scale
    let frame := terminalCarrierFrame w f
    let strength := terminalHeldStrength f w.C
    MeasuredFrameSamples w.μ old frame strength O Z (max 1 V) (α/2) ∧
    MeasuredFrameJets 1 w.μ old frame strength Z J F₀ E₀ V (α/2+Sm) := by
  intro old frame strength
  have hμ := history.valid.μ_pos
  have active := history.valid.observed
  have openDomain := history.valid.openDomain
  have bridge := measured_shifted_terminal_identity w f (nativePosition chart w.center w.scale)
    offset opened installed
  have columns := terminal_carrier_column_budget w f J hμ openDomain active ops.reader
  have lower := terminal_shape_floor_of_model w f J hμ K₀ KC α residual ops.absorbs active floor
  have rows := terminal_old_row_jets w f J hμ openDomain active K₀ KC Sm residual model ops.absorbs
  have value {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {price : ℝ}
      {field : Model → P} (bound : JetBudget J nativeScale w.domain w.observations field price)
      (k : ℕ) (hk : k ≤ J) (x : Model) (hx : x ∈ Z) :
      ‖iteratedFDeriv ℝ k field x‖ ≤ price := by
    simpa only [nativeScale,one_pow,one_mul] using bound.2.2 k hk x (observed hx)
  refine ⟨⟨ops.frameReg.mono domain,ops.strengthReg.mono domain,?_,?_,?_⟩,?_,?_⟩
  · intro x hx v
    change frame x v ∈ firstJetNormal (fderiv ℝ (nativePosition chart w.center w.scale) x)
    rw [bridge.1 x hx]
    change actualPolarOperator (firstJetNormal (fderiv ℝ (w.old+w.Z) x)).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  · intro i x hx
    change ‖terminalCarrierColumn w f i x‖ ≤ max 1 V ∧ ‖fderiv ℝ (terminalCarrierColumn w f i) x‖ ≤ max 1 V
    have zero := (value (columns i) 0 (Nat.zero_le _) x hx).trans (le_max_right (1:ℝ) V)
    have one := (value (columns i) 1 hJ x hx).trans (le_max_right (1:ℝ) V)
    simpa only [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one] using And.intro zero one
  · intro x hx v
    change (α/2)*‖v‖ ≤ ‖normalRowSynthesis w.μ (nativePosition chart w.center w.scale)
      (terminalCarrierColumn w f) x v‖
    rw [bridge.2.2 x (sample hx)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [small]) (norm_nonneg v)).trans
      (lower x (observed hx) v)
  · intro k hk x hx
    rw [one_pow,one_mul,one_mul]
    exact ⟨value ops.frameTable k hk x hx,value ops.strengthTable k hk x hx⟩
  · intro i k hk x hx
    rw [one_pow,one_mul,one_mul]
    refine ⟨value (columns i) k hk x hx,?_⟩
    have same := (((bridge.2.1 i).eventuallyEq_of_mem
      (opened.mem_nhds (sample hx))).iteratedFDeriv ℝ k).eq_of_nhds
    change ‖iteratedFDeriv ℝ k (normalizedNormalShapeRow w.μ
      (nativePosition chart w.center w.scale) (terminalCarrierColumn w f i)) x‖ ≤ _
    rw [same]
    exact (value (rows i) k hk x hx).trans (add_le_add small le_rfl)

/-- Choose the model floor before the held window. The basis, cutoff
and model prices precede the reference and every observation. The
measured residual spends at most half the floor. -/
theorem exists_measured_room_frame_prices (models : Set Tensor) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun ab : Model×Model ↦ T ab.1 ab.2)) = ⊤) :
    ∃ α : ℝ, 0 < α ∧ ∀ (J : ℕ), 1 ≤ J → ∀ (hist : ShapePrices)
    (basisCost cutoffCost : Fin q → ℝ≥0) (Sm : ℝ),
    ∃ η F₀ E₀ V : ℝ, 0 < η ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ V ∧
    ∀ (K U : Set Model) (initial : MainPacket.Event Id d → ℝ)
      (w : Win) (f : OldFrame n (criticalDim n) q) (_history : ShapeInputs J K U initial hist w f),
    w.μ ≤ η → TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
    ∀ K₀ KC : ℝ, let fee := K₀/w.C^2+KC*(w.eOld+w.t+w.μ)
    fee ≤ α/2 → JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
    JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Sm →
    (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
    ∀ (O Z : Set Model), IsOpen O → O ⊆ w.domain → Z ⊆ O → Z ⊆ w.observations →
    ∀ (chart : Model → Y) (offset : Y),
    EqOn (nativePosition chart w.center w.scale) (fun y ↦ (w.old+w.Z) y-offset) O →
    let old := nativePosition chart w.center w.scale
    let frame := terminalCarrierFrame w f
    let strength := terminalHeldStrength f w.C
    MeasuredFrameSamples w.μ old frame strength O Z (max 1 V) (α/2) ∧
    MeasuredFrameJets 1 w.μ old frame strength Z J F₀ E₀ V (α/2+Sm) := by
  obtain ⟨α,hα,floor⟩ := exists_shape_model_family_floor models compact span
  refine ⟨α,hα,?_⟩
  intro J hJ hist basisCost cutoffCost Sm
  obtain ⟨η,F₀,E₀,V,hη,hF,hE,hV,buy⟩ :=
    exists_terminal_frame_strength_budget (Reg:=Reg) (Id:=Id) (Donor:=Donor) (Copy:=Copy)
      (n:=n) (k:=criticalDim n) (d:=d) J hist basisCost cutoffCost
  refine ⟨η,F₀,E₀,V,hη,hF,hE,hV,?_⟩
  intro K U initial w f history small material K₀ KC fee affordable residual model fits O Z
    opened domain sample observed chart offset installed
  exact measured_room_material w f J hJ history F₀ E₀ V Sm α K₀ KC
    (buy K U initial w f history small material) affordable residual model
    (fun x hx ↦ floor _ (fits x hx)) O Z opened domain sample observed chart offset installed

#print axioms measured_room_material
#print axioms exists_measured_room_frame_prices
end CriticalEmbedding.Convergence
end
