import CriticalEmbedding.Feedback.ReachedOwnerGeometry

/-! Use the elapsed installation scale without spending a third
physical width. The factor from the double clock fits in the same
early room entry. -/

noncomputable section
noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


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


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)


variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]


theorem installed_draw_width {r : ℕ} (par : PhysicalFeedbackParameters n r) :
    ∃ limit : Pos,
    ∀ (p : PhysicalIterationState (n:=n) (M:=M)) (ε : ℝ),
    p.incomingExponent ≤ blockExponent r*((64/129)*(1+1/4096)) →
    ε = blockExponent r/2048 →
    p.amplitude ≤ (limit:ℝ) →
    let h := p.amplitude
    let t := 33*h^(blockExponent r/2-blockExponent r/640)
    ∀ w : Pos, (w:ℝ) ≤ Real.sqrt (h^blockExponent r) →
      (registeredPrimaryWidth w:ℝ) ≤ 2*t ∧
      (registeredPrimaryWidth w:ℝ) ≤ p.width*h^ε := by
  obtain ⟨limit,room⟩ := draw_room_entry par 1
  refine ⟨limit,?_⟩
  intro p ε inc scale small h t w width
  have hp : 0 < h := p.positive
  let e := blockExponent r
  obtain ⟨unit,vp,_,_,gs,widths⟩ := room h hp small
  have one := Real.rpow_le_one hp.le unit par.beta_pos.le
  have bound : (w:ℝ) ≤ (w:ℝ)*(1/h^par.β) :=
    le_mul_of_one_le_right w.property.le ((one_le_div (Real.rpow_pos_of_pos hp _)).mpr one)
  have wu : (w:ℝ) ≤ t/128 :=
    (div_le_one vp).mp (((widths w width).2.2 _ bound).1.trans gs)
  have twice : (registeredPrimaryWidth w:ℝ) ≤ 2*(w:ℝ) := by
    nlinarith only [registeredPrimaryWidth_sq w,w.property,sq_nonneg (w:ℝ)]
  refine ⟨by linarith only [wu,twice,w.property],?_⟩
  have slack : p.incomingExponent + ε ≤ e/2-e/640 := by
    rw [scale]
    unfold e
    linarith only [inc,blockExponent_pos r]
  calc
    _ ≤ h^(e/2-e/640) := by
      change (w:ℝ) ≤ 33*h^(e/2-e/640)/128 at wu
      linarith only [twice,wu,w.property]
    _ ≤ h^(p.incomingExponent + ε) := Real.rpow_le_rpow_of_exponent_ge hp unit slack
    _ = _ := Real.rpow_add hp _ _

#print axioms installed_draw_width

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
