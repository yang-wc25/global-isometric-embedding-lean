import CriticalEmbedding.Feedback.FundedAggregateMean
import CriticalEmbedding.Feedback.FundedOwnerPositions
import CriticalEmbedding.Feedback.FundedBandValue

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedFourthValue
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedFourthValueFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedFourthValueFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- Chosen from the inverse receipt and the posted mean coefficient,
before the comparison state, its width, masks or positions are known. -/
def fundedFourthValueLimit (B R : ℝ) (cost : NativeGridSeedCosts) : {t : ℝ // 0 < t} :=
  let K := (1/2 : ℝ) * B * R * ((cost.mean 0).coefficient:ℝ)^2
  ⟨fixedSourceThreshold (max 0 K) (1/80) 1,
    (fixedSourceThreshold_spec (le_max_left 0 K) (by norm_num : (0:ℝ) < 1/80) zero_lt_one).1⟩

theorem FundedAllMeansPaid.fourth_unit {n r m k : ℕ} {cost : NativeGridSeedCosts}
    (paid : FundedAllMeansPaid (n:=n) r m k cost) (hk : 1 ≤ k) :
    1 ≤ (cost.meanMovement 2:ℝ) := by
  have amount : ((k:ℝ≥0):ℝ) ≤ (cost.meanMovement 2:ℝ) := (paid.2.1 2).1
  rw [NNReal.coe_natCast] at amount
  exact (show (1:ℝ) ≤ (k:ℝ) by exact_mod_cast hk).trans amount

/-- Twice the seed loss costs at most 1/80. The fourth budget has
1/40 in amplitude and three additional half powers of inverse width. -/
theorem funded_fourth_value_price {h δ τ B R : ℝ} (cost : NativeGridSeedCosts)
    (hp : 0 < h) (h1 : h ≤ 1) (dp : 0 < δ) (d1 : δ ≤ 1)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (unit : 1 ≤ (cost.meanMovement 2:ℝ))
    (loss : ((cost.mean 0).loss:ℝ)*τ ≤ 1/160)
    (cap : h ≤ (fundedFourthValueLimit B R cost:ℝ)) :
    (1/2 : ℝ) * B * R * ((cost.mean 0).value h δ τ 1)^2 ≤
      (cost.meanMovement 2:ℝ)*h^(-(1/40:ℝ))*δ^(-9/2:ℝ) := by
  let A := cost.mean 0
  let K := (1/2 : ℝ) * B * R * (A.coefficient:ℝ)^2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have gain : K*h^(1/80:ℝ) ≤ 1 := by
    have quote := fixedSourceThreshold_spec (le_max_left 0 K)
      (by norm_num : (0:ℝ) < 1/80) zero_lt_one
    simpa only [one_mul,pow_one,mul_comm] using
      quote.2.2 h 1 hp cap zero_lt_one le_rfl 1 le_rfl K hK (le_max_right _ _)
  have height : (h^(-(A.loss:ℝ)*τ))^2 ≤ h^(1/80:ℝ)*h^(-(1/40:ℝ)) := by
    rw [pow_two,← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_ge hp h1
    change (A.loss:ℝ)*τ ≤ 1/160 at loss
    linarith only [loss]
  have width : (δ^(-3/2:ℝ))^2 ≤ δ^(-9/2:ℝ) := by
    rw [pow_two,← Real.rpow_add dp]
    exact Real.rpow_le_rpow_of_exponent_ge dp d1 (by norm_num)
  calc
    _ = K * (h^(-(A.loss:ℝ)*τ))^2 * (δ^(-3/2:ℝ))^2 := by
      simp only [K,A,ForcingSeedRate.value,Nat.cast_one,mul_one]
      ring
    _ ≤ K * (h^(1/80:ℝ)*h^(-(1/40:ℝ))) * δ^(-9/2:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left height hK) width (sq_nonneg _) (by positivity)
    _ = K*h^(1/80:ℝ)*h^(-(1/40:ℝ))*δ^(-9/2:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (gain.trans unit) (Real.rpow_nonneg hp.le _)) (Real.rpow_nonneg dp.le _)

variable {idx J F M Room : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key idx n M
variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (site : Site) (r m : ℕ)
  (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
  (chart : Room → idx) (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
  (means returned : Room → QuarticMeanField n M) {B : ℝ}
local notation "params" => pricedGridParameters (κ:=Key) (q:=q) j dual basis site.atlas
  (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m
  (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i)) cost

/-- A fourth position failure already violates the original quadratic
velocity test at constant index zero on an actual owner observation. -/
theorem funded_fourth_value_excess
    (contact : FundedInverseContact site part (fun l ↦ site.chart (chart l)) N j B cost means returned)
    (covered : ∀ l, (N l).support ⊆ site.obs (chart l))
    (frame : ∀ l, ∀ y ∈ (N l).domain, ‖(N l).frame y‖ ≤ 1)
    (unit : 1 ≤ (cost.meanMovement 2:ℝ))
    (cap : site.amplitude ≤ (fundedFourthValueLimit B ‖integerFeedbackStressRead j‖ cost:ℝ)) :
    let name := (Fintype.equivFin Room).symm
    let summands := fun i ↦ means (name i)
    let P := finiteNormalMean Finset.univ summands
    let Q := finiteNormalMean Finset.univ returned
    let L₂ := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
    let V := (cost.mean 0).value site.amplitude site.δ ((params).β+(params).η) 1
    ∀ (a : idx) (z : X), z ∈ site.obs a →
      let x := (site.chart a).symm z
      L₂ < ‖Q.field x‖ →
      ∃ l ∈ part.fintsupport x, 0 < part l x ∧
        let e := site.chart (chart l)
        let p := e x
        p ∈ (N l).support ∧ p ∈ site.obs (chart l) ∧
        V < ‖fderiv ℝ (P.field ∘ (e.symm : X → M)) p‖ ∧
        V < ∑ i, ‖iteratedFDeriv ℝ (0+1) ((summands i).field ∘ (e.symm : X → M)) p‖ := by
  intro name summands P Q L₂ V a z hz x high
  obtain ⟨l,live,pos,_,supp,inside,bad⟩ := contact.fourth a z hz high
  let e := site.chart (chart l)
  let p := e x
  let v := ‖fderiv ℝ (P.field ∘ (e.symm : X → M)) p‖
  let R := ‖integerFeedbackStressRead j‖
  have hB : 0 ≤ B := (norm_nonneg _).trans (contact.inverse l p inside)
  have hR : 0 ≤ R := norm_nonneg _
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have d1 : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have loss := funded_mean_loss (q:=q) j dual basis site r m inverse cost
  have buy : (1/2 : ℝ) * B * R * V^2 ≤ L₂ :=
    funded_fourth_value_price cost site.positive site.small dp d1 hB hR unit loss cap
  have strict : V < v := by
    apply lt_of_not_ge
    intro small
    apply (not_le_of_gt bad)
    calc
      _ ≤ (1/2 : ℝ) * 1 * B * (R * v^2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (frame l p inside)
            (by norm_num : (0:ℝ) ≤ 1/2)) hB) (mul_nonneg hR (sq_nonneg v))
      _ = (1/2 : ℝ) * B * R * v^2 := by ring
      _ ≤ (1/2 : ℝ) * B * R * V^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) small 2) (by positivity)
      _ ≤ L₂ := buy
  have hp := covered l supp
  let terms := fun i ↦ ‖iteratedFDeriv ℝ (0+1) ((summands i).field ∘ (e.symm : X → M)) p‖
  have bound := finiteNormalMean_observed_jet site summands (chart l) p hp 0 1 1 zero_le_one le_rfl
    terms (fun i ↦ by simpa only [pow_zero,one_mul] using (le_refl (terms i)))
  rw [pow_zero,one_mul,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at bound
  exact ⟨l,live,pos,supp,hp,strict,strict.trans_le bound⟩

#print axioms funded_fourth_value_price
#print axioms funded_fourth_value_excess

/-- The fourth movement alternative is entirely differential once
one has paid the first return velocities. -/
def FundedFourthDifferential : Prop :=
    let cnt := Fintype.card Room
    let name : Fin cnt ≃ Room := (Fintype.equivFin Room).symm
    let summands := fun i : Fin cnt ↦ means (name i)
    let P := finiteNormalMean Finset.univ summands
    let Q := finiteNormalMean Finset.univ returned
    let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
    let L₂ := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
    let V := (cost.mean 0).value site.amplitude site.δ ((params).β+(params).η) 1
    let K := fundedRoomResidual site part (fun l ↦ site.chart (chart l)) N (fundedNegativeGram P)
    (¬ ∃ a z, z ∈ site.obs a ∧ ∃ k : Fin cnt → ℕ,
      (∀ i, k i ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2) ∧
      V < ∑ i, Real.sqrt (site.amplitude^(blockExponent r))^(k i) *
        ‖iteratedFDeriv ℝ (k i+1) ((summands i).field ∘ ((site.chart a).symm : X → M)) z‖) →
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d+2,
      L₂ < ((d+3:ℕ):ℝ) * (site.δ^k * ‖iteratedFDeriv ℝ (k+1)
        (Q.field ∘ ((site.chart a).symm : X → M)) z‖)) ∨
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d, ∃ u v : X,
      ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖) <
        site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖)

/-- When the original per-field test has no violation, a failed fourth
return has only the velocity and kernel-jet alternatives. -/
theorem funded_fourth_without_value
    (contact : FundedInverseContact site part (fun l ↦ site.chart (chart l)) N j B cost means returned)
    (covered : ∀ l, (N l).support ⊆ site.obs (chart l))
    (frame : ∀ l, ∀ y ∈ (N l).domain, ‖(N l).frame y‖ ≤ 1)
    (unit : 1 ≤ (cost.meanMovement 2:ℝ))
    (cap : site.amplitude ≤ (fundedFourthValueLimit B ‖integerFeedbackStressRead j‖ cost:ℝ)) :
    let cnt := Fintype.card Room
    let name : Fin cnt ≃ Room := (Fintype.equivFin Room).symm
    let summands := fun i : Fin cnt ↦ means (name i)
    let P := finiteNormalMean Finset.univ summands
    let Q := finiteNormalMean Finset.univ returned
    let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
    let L₂ := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
    let V := (cost.mean 0).value site.amplitude site.δ ((params).β+(params).η) 1
    let K := fundedRoomResidual site part (fun l ↦ site.chart (chart l)) N (fundedNegativeGram P)
    (¬ ∃ a z, z ∈ site.obs a ∧ ∃ k : Fin cnt → ℕ,
      (∀ i, k i ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2) ∧
      V < ∑ i, Real.sqrt (site.amplitude^(blockExponent r))^(k i) *
        ‖iteratedFDeriv ℝ (k i+1) ((summands i).field ∘ ((site.chart a).symm : X → M)) z‖) →
    FundedFourthRoomExcess site part (fun l ↦ site.chart (chart l)) N P r m cost returned →
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d+2,
      L₂ < ((d+3:ℕ):ℝ) * (site.δ^k * ‖iteratedFDeriv ℝ (k+1)
        (Q.field ∘ ((site.chart a).symm : X → M)) z‖)) ∨
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d, ∃ u v : X,
      ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖) <
        site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖) := by
  intro cnt name summands P Q d L₂ V K noVelocity excess
  rcases excess with move | strain
  · obtain ⟨a,z,hz,price⟩ := move
    rcases price with high | velocity
    · obtain ⟨l,_,_,_,hit,_,expensive⟩ := funded_fourth_value_excess j dual basis site r m
        inverse cost chart part N means returned contact covered frame unit cap a z hz high
      exfalso
      apply noVelocity
      refine ⟨chart l,_,hit,fun _ ↦ 0,fun _ ↦ Nat.zero_le _,?_⟩
      simpa only [pow_zero,one_mul] using expensive
    exact Or.inl ⟨a,z,hz,velocity⟩
  exact Or.inr strain

#print axioms funded_fourth_without_value
def FundedFourthTotal : Prop :=
    let cnt := Fintype.card Room
    let name : Fin cnt ≃ Room := (Fintype.equivFin Room).symm
    let summands := fun i : Fin cnt ↦ means (name i)
    let P := finiteNormalMean Finset.univ summands
    let Q := finiteNormalMean Finset.univ returned
    let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
    let L₂ := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
    let V := (cost.mean 0).value site.amplitude site.δ ((params).β+(params).η) 1
    let K := fundedRoomResidual site part (fun l ↦ site.chart (chart l)) N (fundedNegativeGram P)
    (¬ FundedTotalVelocity site P r m ((params).β+(params).η) cost) →
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d+2,
      L₂ < ((d+3:ℕ):ℝ) * (site.δ^k * ‖iteratedFDeriv ℝ (k+1)
        (Q.field ∘ ((site.chart a).symm : X → M)) z‖)) ∨
    (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ d, ∃ u v : X,
      ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖) <
        site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖)

theorem funded_fourth_after_total
    (contact : FundedInverseContact site part (fun l ↦ site.chart (chart l)) N j B cost means returned)
    (covered : ∀ l, (N l).support ⊆ site.obs (chart l))
    (frame : ∀ l, ∀ y ∈ (N l).domain, ‖(N l).frame y‖ ≤ 1)
    (unit : 1 ≤ (cost.meanMovement 2:ℝ))
    (cap : site.amplitude ≤ (fundedFourthValueLimit B ‖integerFeedbackStressRead j‖ cost:ℝ))
    (bad :
      let name := (Fintype.equivFin Room).symm
      let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
      FundedFourthRoomExcess site part (fun l ↦ site.chart (chart l)) N P r m cost returned) :
    FundedFourthTotal j dual basis site r m inverse cost chart part N means returned := by
  unfold FundedFourthTotal
  intro cnt name summands P Q d L₂ V K noVelocity
  rcases bad with ⟨a,z,hz,price⟩ | strain
  · rcases price with high | velocity
    · obtain ⟨l,_,_,_,hit,strict,_⟩ := funded_fourth_value_excess j dual basis site r m
        inverse cost chart part N means returned contact covered frame unit cap a z hz high
      exfalso
      apply noVelocity
      refine ⟨chart l,_,hit,0,Nat.zero_le _,?_⟩
      rw [pow_zero,one_mul,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero]
      exact strict
    exact Or.inl ⟨a,z,hz,velocity⟩
  exact Or.inr strain

#print axioms funded_fourth_after_total
end FundedFourthValue
end CriticalEmbedding.Convergence
end
