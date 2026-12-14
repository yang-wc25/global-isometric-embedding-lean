import CriticalEmbedding.Feedback.SlowPair

/-! Restore both derivatives on the actual chart of the label, and
price them from the two slow representatives. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 26000

section EnvelopeComparison
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}


def ownerTable (W : QuarticWeight n M) (d : Pos) (c : X) (ξ : StrongDual ℝ X) :
    WeightCarrierTable W :=
  WeightCarrierTable.integer W (fun _ => Finsupp.single () (2:ℤ))
    (fun _ : Unit => fun y => ξ (y-c)) (fun _ => (d:ℝ)^2)

def SlowSlot (J : ℕ) (d : Pos) (c : X) (ξ : StrongDual ℝ X)
    (e : OpenPartialHomeomorph M X) (O : Set X)
    (W : QuarticWeight n M) (j : Fin W.count) (K : ℝ) : Prop :=
  SlowPair J d c ξ O (W.realField j ∘ (e.symm : X → M))
    (W.imagField j ∘ (e.symm : X → M)) K

theorem slot_clock {J : ℕ} (d : Pos) (small : (d:ℝ) ≤ 1)
    (c : X) (ξ : StrongDual ℝ X) {K freq : ℝ} (hf : ‖ξ‖ ≤ freq) (nn : 0 ≤ K)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    {O : Set X} (op : IsOpen O) (inside : O ⊆ e.target)
    {W : QuarticWeight n M} (j : Fin W.count)
    (old : SlowSlot J d c ξ e O W j K) :
    RegisteredClockJet J d O (fun x => fullIntegerVelocityOperators (ownerTable W d c ξ) e x (some j))
      ((1+(2:ℝ)^J*(2*freq))*K) := by
  obtain ⟨A,B,a,b,rep⟩ := old
  exact registered_fine_slow_table (ownerTable W d c ξ) e he j c d ξ hf nn small op inside
    A B a b (fun _ _ => rfl) rep

#print axioms slot_clock


theorem slot_payments {J : ℕ} (d : Pos)
    (c : X) (ξ : StrongDual ℝ X) {K E₀ freq : ℝ} (hf : ‖ξ‖ ≤ freq)
    (nn : 0 ≤ K) (ne : 0 ≤ E₀)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    {O : Set X} (op : IsOpen O) (inside : O ⊆ e.target)
    {W U : QuarticWeight n M} (j : Fin W.count) (l : Fin U.count)
    (sw : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j)) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField l))
    (old : SlowSlot J d c ξ e O W j K) (newer : SlowSlot J d c ξ e O U l K)
    (x : X) (hx : x ∈ O)
    (gap : ‖U.realField l (e.symm x)-W.realField j (e.symm x)‖ ≤ (d:ℝ)^2*E₀ ∧
      ‖U.imagField l (e.symm x)-W.imagField j (e.symm x)‖ ≤ (d:ℝ)^2*E₀) :
    registeredPackSize (bandVelocity W j e x) ≤ 4*((d:ℝ)*K)+2*freq*(2*K) ∧
    registeredPackSize (bandVelocity U l e x - bandVelocity W j e x) ≤ 4*((d:ℝ)*K)+2*freq*E₀ := by
  have smooth (F : M → Y) (s : ContMDiff IM 𝓘(ℝ,Y) ∞ F) :
      ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) e.target :=
    fun y hy => ((s _).comp y (contMDiffAt_symm_of_mem_maximalAtlas he hy)).contDiffAt.contDiffWithinAt
  have y := inside hx
  have a := smooth _ (W.realSmooth j)
  have b := smooth _ sw
  have u := smooth _ (U.realSmooth l)
  have v := smooth _ su
  rw [registered_velocity_at_slot W e he j a b x y, registered_velocity_at_slot U e he l u v x y]
  unfold SlowSlot at old newer
  have cap := old.velocity hf op hx nn
  have diff := newer.velocity_change old hf op hx ne gap
  have derivative {f : X → Y} (reg : ContDiffOn ℝ ∞ f e.target) : DifferentiableAt ℝ f x :=
    (reg.contDiffAt (e.open_target.mem_nhds y)).differentiableAt (by simp)
  dsimp only at diff
  rw [fderiv_sub (derivative u) (derivative a),fderiv_sub (derivative v) (derivative b)] at diff
  exact ⟨max_le cap.1 cap.2,max_le diff.1 diff.2⟩

#print axioms slot_payments

end EnvelopeComparison

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
