import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint

/-!
# The first missing component family on a fixed installation

Minimize the block first, then the number of recorded operations.
The second minimization matters even on block zero. Its strict earlier
states are detected by comparing their actual incoming amplitudes.
All earlier conclusions use the original record and prices.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers

/-- At the earliest deficient block, choose a deficient incoming state
with the fewest steps. A return with larger amplitude has strictly fewer
steps, without requiring that the physical operation be deterministic. -/
theorem LocalCorrectionSystem.Reached.first_gap
    {S Z : Type*} [PseudoMetricSpace Z] {localSys : LocalCorrectionSystem S Z}
    {record : ℕ → S → S → Prop} {start : S}
    (pos : 0 < localSys.amplitude start) (small : localSys.amplitude start < 1)
    (power : ∀ r p q, localSys.raw r p q → localSys.amplitude q = localSys.amplitude p ^ (65 / 32 : ℝ))
    (eligible supplied : ℕ → S → Prop)
    (gap : ∃ r p, localSys.Reached record start r p ∧ eligible r p ∧ ¬ supplied r p) :
    ∃ r p, localSys.Reached record start r p ∧ eligible r p ∧ ¬ supplied r p ∧
      ∀ i q, (i < r ∨ i = r ∧ localSys.amplitude p < localSys.amplitude q) →
        localSys.Reached record start i q → eligible i q → supplied i q := by
  classical
  let r := Nat.find gap
  let atStep := fun (k : ℕ) ↦ ∃ p, localSys.Reached record start r p ∧ eligible r p ∧
    ¬ supplied r p ∧ localSys.amplitude p = localSys.amplitude start ^ ((65 / 32 : ℝ) ^ k)
  have occurs : ∃ k, atStep k := by
    obtain ⟨p,reached,ready,missing⟩ := Nat.find_spec gap
    obtain ⟨k,_,eq⟩ := LocalCorrectionSystem.Reached.amplitude_power pos.le power reached
    exact ⟨k,p,reached,ready,missing,eq⟩
  obtain ⟨p,reached,ready,missing,eq⟩ := Nat.find_spec occurs
  refine ⟨r,p,reached,ready,missing,?_⟩
  intro i q before past ok
  by_contra bad
  rcases before with lower | ⟨same,larger⟩
  · exact Nat.find_min gap lower ⟨q,past,ok,bad⟩
  subst i
  obtain ⟨k,_,qeq⟩ := LocalCorrectionSystem.Reached.amplitude_power pos.le power past
  have bound : Nat.find occurs ≤ k := Nat.find_min' occurs ⟨q,past,ok,bad,qeq⟩
  rw [eq,qeq] at larger
  exact larger.not_ge (Real.rpow_le_rpow_of_exponent_ge pos small.le
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 65/32) bound))

universe u v
variable {n : ℕ} {M : Type u} {«ι» : Type v} {κ : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype «ι»] [DecidableEq κ] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Scale" => {s : ℝ // 0 < s}
local notation "State" => PhysicalIterationState (n := n) (M := M)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Every earlier eligible state on this installation has actual component
weights, including returns to the same block. The source, reference and
Hessian tests do not have to be supplied a second time. -/
def EarlierFeedbackComponents (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (depth : ℕ → ℕ) (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (c : «ι» → X) (s : Scale) (hs : (s:ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic : ℕ → ℝ) (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
    (ρ : ℝ) (hρ : 0 < ρ) (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (r : ℕ) (p : State) : Prop :=
  let β := fun i ↦ (sampling i).β
  let σ := (s:ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let sys := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
  ∀ i (q : State), (i < r ∨ i = r ∧ p.amplitude < q.amplitude) →
    sys.Reached record (PhysicalIterationState.first h hp hsmall) i q →
    sys.standard i q → q.amplitude ≤ cap i → ‖q.low A c s‖ < ρ →
    ∃ windows : FeedbackMaterialWindows A κ,
      Nonempty (FeedbackComponentWeights
        (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ i (sampling i) q windows)
        (B.block (i+1)).grade (K i) (fee i))

/-- A failure of the installed continuation furnishes a first failure of
the component families themselves. Minimize over just the incoming tests.
The installed reader and reference tables can be read at the selected state. -/
theorem first_missing_feedback_components
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {depth : ℕ → ℕ}
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} {smooth : ContMDiff IM IY ∞ Fstar}
    {μ : ℝ} {hμ : 0 < μ} {hμ₁ : μ ≤ 1} {c : «ι» → X} {s : Scale} {hs : (s:ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {analytic : ℕ → ℝ} {sampling : (i : ℕ) → PhysicalFeedbackParameters n i}
    {ρ : ℝ} {hρ : 0 < ρ} {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {L α rowPrice : ℝ}
    (failure : ¬ ReachedFeedbackComponents (κ:=κ) A B depth g Fstar smooth μ hμ hμ₁ c s hs K fee
      analytic sampling ρ hρ h hp hsmall L α rowPrice) :
    let β := fun i ↦ (sampling i).β
    let σ := (s:ℝ)*μ
    let cap := finiteExitCap A B analytic ρ hρ
    let sys := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
    let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
    ∃ r p, sys.Reached record (PhysicalIterationState.first h hp hsmall) r p ∧
      sys.standard r p ∧ p.amplitude ≤ h ∧ p.amplitude ≤ cap r ∧ ‖p.low A c s‖ < ρ ∧
      (¬ ∃ windows : FeedbackMaterialWindows A κ,
        Nonempty (FeedbackComponentWeights
          (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows)
          (B.block (r+1)).grade (K r) (fee r))) ∧
      EarlierFeedbackComponents (κ:=κ) A B depth g Fstar smooth μ hμ hμ₁ c s hs K fee analytic sampling
        ρ hρ h hp hsmall r p := by
  classical
  intro β σ cap sys record
  let start : State := PhysicalIterationState.first h hp hsmall
  let eligible := fun (r : ℕ) (p : State) ↦ sys.standard r p ∧ p.amplitude ≤ cap r ∧ ‖p.low A c s‖ < ρ
  let supplied := fun (r : ℕ) (p : State) ↦ ∃ windows : FeedbackMaterialWindows A κ,
    Nonempty (FeedbackComponentWeights
      (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows)
      (B.block (r+1)).grade (K r) (fee r))
  have gap : ∃ r p, sys.Reached record start r p ∧ eligible r p ∧ ¬ supplied r p := by
    by_contra every
    apply failure
    unfold ReachedFeedbackComponents
    intro β' σ' cap' sys' record' r p reached std entry low _ _ _ _
    by_contra missing
    exact every ⟨r,p,reached,⟨std,entry,low⟩,missing⟩
  have power (r : ℕ) (p q : State) (raw : sys.raw r p q) :
      sys.amplitude q = sys.amplitude p ^ (65 / 32 : ℝ) :=
    (show PhysicalFiniteStep A c s hs B.block g Fstar σ β cap ρ r p q from raw).amplitude
  obtain ⟨r,p,reached,⟨std,entry,low⟩,missing,earlier⟩ :=
    LocalCorrectionSystem.Reached.first_gap (localSys:=sys) (record:=record) (start:=start)
      hp hsmall power eligible supplied gap
  have bound : p.amplitude ≤ h := reached_weight_amplitude_le_initial (A:=A) (B:=B)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=ρ) (hρ:=hρ)
    (h:=h) (hp:=hp) (hsmall:=hsmall) (analytic:=analytic) (β:=β)
    (record:=record) (r:=r) (p:=p) reached
  refine ⟨r,p,reached,std,bound,entry,low,missing,?_⟩
  unfold EarlierFeedbackComponents
  intro β' σ' cap' sys' record' i q before past standard small good
  exact earlier i q before past ⟨standard,small,good⟩

#print axioms LocalCorrectionSystem.Reached.first_gap
#print axioms EarlierFeedbackComponents
#print axioms first_missing_feedback_components

end CriticalEmbedding.Endpoint
end
