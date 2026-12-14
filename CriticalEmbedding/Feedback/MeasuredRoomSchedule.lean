import CriticalEmbedding.Feedback.MeasuredFrameLevels
import CriticalEmbedding.Endpoint.ReferencePriceEndpoint

/-!
# A common material budget for all the installed rooms

Take a finite intersection before passing the tail to the first-step
consumer. The terminal rooms, their compact samples and the two early
budget entries do not change. The resulting rows use the amplitude
and the width of the actual state in the selected finite exit system.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff BigOperators Topology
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
private abbrev jointRoomMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev jointRoomMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev jointRoomMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)
private abbrev jointRoomMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
attribute [local instance 2300] jointRoomMapNorm jointRoomMapSeminorm jointRoomMapSpace jointRoomMapOpNorm
@[reducible] private local instance jointRoomDualNorm : NormedAddCommGroup (Model →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance jointRoomDualSpace : NormedSpace ℝ (Model →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance jointRoomFormNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance jointRoomFormSpace : NormedSpace ℝ Form := inferInstance
@[reducible] private local instance jointRoomSynthNorm : NormedAddCommGroup (Q →L[ℝ] Form) := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance jointRoomSynthSpace : NormedSpace ℝ (Q →L[ℝ] Form) := inferInstance

open Installation.FirstJetClass Installation.NativeAccelerationJets


open CriticalEmbedding.Endpoint
variable {M idx T : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

private theorem common_room_tail (I : Finset T) (entry : ℕ → ℝ) (live : ∀ r, 0 < entry r)
    (early : ℕ → Prop) (limits : T → ℕ → ℝ) (pos : ∀ x r, 0 < limits x r)
    (same : ∀ x r, early r → limits x r = entry r) :
    ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ entry r) ∧
      (∀ r, early r → tail r = entry r) ∧ ∀ x ∈ I, ∀ r, tail r ≤ limits x r := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨entry,fun r ↦ ⟨live r,le_rfl⟩,fun _ _ ↦ rfl,fun x hx ↦ (Finset.notMem_empty x hx).elim⟩
  | @insert x I _ ih =>
    obtain ⟨prev,bound,fixed,read⟩ := ih
    refine ⟨fun r ↦ min (limits x r) (prev r),fun r ↦
      ⟨lt_min (pos x r) (bound r).1,(min_le_right _ _).trans (bound r).2⟩,?_,?_⟩
    · intro r hr
      rw [same x r hr,fixed r hr,min_self]
    · intro y hy r
      rcases Finset.mem_insert.mp hy with rfl | mem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (read y mem r)

/-- All four priced fields are available on all selected rooms of a
single run, simultaneously, for every smaller subsequent grid. -/
theorem exists_joint_room_schedule (A : BufferedScalarAtlas idx n M)
    (B : PhysicalTransferBlocks A) (orders : ℕ → ℕ) (I : Finset T)
    (J : ℕ) (first : 1 ≤ J) (booked : ∀ r, r ≤ 1 → orders r ≤ J)
    (μ R α F₀ E₀ V Rold : ℝ) (O Z : T → Set Model)
    (f : T → Model → Y) (frame : T → Model → Q →L[ℝ] Y) (strength : T → Model → Q →L[ℝ] Q)
    (opened : ∀ x, IsOpen (O x)) (compact : ∀ x, IsCompact (Z x))
    (sample : ∀ x, Z x ⊆ O x) (regular : ∀ x, ContDiffOn ℝ ∞ (f x) (O x))
    (base : ∀ x, MeasuredFrameSamples μ (f x) (frame x) (strength x) (O x) (Z x) R α)
    (jets : ∀ x, MeasuredFrameJets 1 μ (f x) (frame x) (strength x) (Z x) J F₀ E₀ V Rold)
    (entry : ℕ → ℝ) (live : ∀ r, 0 < entry r) :
    ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ entry r) ∧
      (∀ r, orders r ≤ J → tail r = entry r) ∧ (∀ r, r ≤ 1 → tail r = entry r) ∧
      ∀ (grid : ℕ → ℝ), (∀ r, grid r ≤ tail r) →
      ∀ (guard : ℝ) (hg : 0 < guard) (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M)),
      p.amplitude ≤ finiteExitCap A B grid guard hg r →
      ∀ x ∈ I, MeasuredFrameJets (p.width*p.amplitude^(B.block r).ε) μ
        (f x) (frame x) (strength x) (Z x) (orders r)
        (max 1 F₀) (max 1 E₀) (max 1 V) (max 1 Rold) := by
  choose limits price fixed _preserve read using fun x : T ↦
    (base x).exists_material_grid (opened x) (compact x) (sample x) (regular x)
      first (jets x) B.block orders booked entry live
  obtain ⟨tail,positive,same,bounded⟩ := common_room_tail I entry live
    (fun r ↦ orders r ≤ J) limits (fun x r ↦ (price x r).1) fixed
  refine ⟨tail,positive,same,fun r hr ↦ same r (booked r hr),?_⟩
  intro grid smaller guard hg r p entered x hx
  have cap : p.amplitude ≤ grid r :=
    (entered.trans (finiteExitCap_le_uniform A B grid guard hg r)).trans (min_le_left _ _)
  exact read x r p.amplitude p.width p.positive p.small.le
    (cap.trans ((smaller r).trans (bounded x hx r))) p.width_pos p.width_le_one

#print axioms exists_joint_room_schedule
end CriticalEmbedding.Convergence
end
