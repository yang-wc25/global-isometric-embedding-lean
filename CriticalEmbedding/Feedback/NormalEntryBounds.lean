import CriticalEmbedding.Feedback.MeanStressExt
import CriticalEmbedding.Feedback.MeasuredMaterialGeometry
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets

/-! Read both bounds on the actual normal row entry map using the
metric right inverse on the same room. The lower bound controls the
complete real vector, including an empty normal fibre. -/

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

def materialEntryEncode {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare Model) :
    StrongDual ℝ S →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  (bilinearEntries n).comp (normalMeanStressReader j)

def materialEntryDecode {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare Model) :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] StrongDual ℝ S :=
  (materialEntryEncode j).toLinearMap.leftInverse.toContinuousLinearMap

theorem materialEntryDecode_left {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare Model) (a : StrongDual ℝ S) :
    materialEntryDecode j (materialEntryEncode j a) = a := by
  let A := materialEntryEncode j
  have inj : Function.Injective A := by
    intro u v h
    have h' : normalMeanStressReader j u = normalMeanStressReader j v :=
      bilinearEntries_injective n h
    apply mean_stress_read_ext j
    intro x y
    exact congrArg (fun f : ChartForm Model => f x y) h'
  exact LinearMap.leftInverse_apply_of_inj
    (f:=A.toLinearMap) (LinearMap.ker_eq_bot.mpr inj) a

theorem normal_entry_recovers_dual {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {h:ℕ}
    («D»:NormalMeanChart S h F e σ) (z:Model) (hz:z∈«D».domain) (b:CriticalEmbedding.E h) :
    let Fc := F ∘ (e.symm:Model→M)
    let cols := fun j : Fin h => fun x : Model => «D».frame x (EuclideanSpace.single j 1)
    materialEntryDecode «D».stress (normalRowEntryMap σ Fc cols z b) =
      (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b).comp («D».row z) := by
  intro Fc cols
  let H := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b).comp («D».row z)
  have form : normalRowSynthesis σ Fc cols z b = normalMeanStressReader «D».stress H := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact RealizedNormalMean.synthesis_pair «D» z hz b u v
  change materialEntryDecode «D».stress (bilinearEntries n (normalRowSynthesis σ Fc cols z b)) = H
  rw [form]
  exact materialEntryDecode_left «D».stress H

theorem actual_normal_entry_lower {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {h:ℕ}
    («D»:NormalMeanChart S h F e σ) (z:Model) (hz:z∈«D».domain) (K:ℝ)
    (right : Function.RightInverse (metricRowRightInverse («D».metric z) («D».row z)) («D».row z))
    (normRI : ‖metricRowRightInverse («D».metric z) («D».row z)‖≤K) (b:CriticalEmbedding.E h) :
    let Fc := F ∘ (e.symm:Model→M)
    let cols := fun j : Fin h => fun x : Model => «D».frame x (EuclideanSpace.single j 1)
    (1+‖materialEntryDecode «D».stress‖*K)⁻¹*‖b‖ ≤ ‖normalRowEntryMap σ Fc cols z b‖ := by
  intro Fc cols
  let E := normalRowEntryMap σ Fc cols z
  let L₀ := materialEntryDecode «D».stress
  let I₀ := metricRowRightInverse («D».metric z) («D».row z)
  let b₀ := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b
  have pos : 0<1+‖L₀‖*K := by
    have hK := (norm_nonneg I₀).trans normRI
    positivity
  have rc : (L₀ (E b)).comp I₀ = b₀ := by
    rw [show L₀ (E b) = b₀.comp («D».row z) from normal_entry_recovers_dual «D» z hz b]
    apply ContinuousLinearMap.ext
    intro u
    change b₀ («D».row z (I₀ u))=b₀ u
    rw [right u]
  have h : ‖b‖ ≤ (‖L₀‖*K)*‖E b‖ := calc
    ‖b‖ = ‖(L₀ (E b)).comp I₀‖ := by
      rw [rc]
      exact ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).norm_map b).symm
    _ ≤ ‖L₀ (E b)‖*‖I₀‖ := (L₀ (E b)).opNorm_comp_le I₀
    _ ≤ (‖L₀‖*‖E b‖)*K :=
      mul_le_mul (L₀.le_opNorm _) normRI (norm_nonneg I₀) (mul_nonneg (norm_nonneg L₀) (norm_nonneg (E b)))
    _ = _ := by ring
  rw [←div_eq_inv_mul,div_le_iff₀ pos]
  exact h.trans (by nlinarith only [norm_nonneg (E b)])

theorem actual_normal_nb09_fields {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {h:ℕ}
    («D»:NormalMeanChart S h F e σ) (J ν:ℕ) (v:{s:ℝ // 0<s}) (rFee frameFee K:ℝ) (hK:0≤K)
    (raw:WeightedJetBound (J+1) v «D».domain «D».row rFee)
    (frame:WeightedJetBound (J+1) v «D».domain «D».frame frameFee)
    (inverse:∀ z∈«D».domain,FullMetricRowJetPrice («D».metric z) ν K («D».row z)) :
    let Fc := F ∘ (e.symm:Model→M)
    let cols := fun i : Fin h => fun z:Model => «D».frame z (EuclideanSpace.single i 1)
    let price := fun i : Fin h => ‖physicalNormalColumnRead «D».stress i‖*rFee
    let upper := ‖bilinearEntries n‖*∑ i,price i
    let lower := (1+‖materialEntryDecode «D».stress‖*K)⁻¹
    0<lower ∧ (∀ i,ContDiffOn ℝ ∞ (normalizedNormalShapeRow σ Fc (cols i)) «D».domain) ∧
    (∀ z∈«D».domain,normalRowEntryMap σ Fc cols z ∈ FirstJetClass.firstJets upper lower) ∧
    (∀ i,WeightedJetBound (J+1) v «D».domain (normalizedNormalShapeRow σ Fc (cols i)) (price i)) ∧
    JetBudget (J+1) v «D».domain «D».domain «D».frame frameFee := by
  intro Fc cols price upper lower
  have geom (i : Fin h) : ForcingJet (J+1) v «D».domain «D».domain
      (normalizedNormalShapeRow σ Fc (cols i)) (price i) :=
    measured_column_jet_on «D» «D».openDomain Subset.rfl Subset.rfl v (J+1) raw i
  have all := normalRowEntryMap_weightedJetBound σ Fc cols «D».openDomain (J+1) v price
    (fun i => (geom i).budget.1) (fun i => (geom i).budget.2)
  refine ⟨by dsimp only [lower]; positivity,fun i => (geom i).smooth,?_,
    fun i => (geom i).budget.2,«D».frameSmooth.of_le (by simp),frame⟩
  intro z hz
  refine ⟨?_,fun b => actual_normal_entry_lower «D» z hz K
    (inverse z hz).2.1 (inverse z hz).2.2.1 b⟩
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using all.2 0 (Nat.zero_le _) z hz


#print axioms materialEntryDecode_left
#print axioms normal_entry_recovers_dual
#print axioms actual_normal_entry_lower
#print axioms actual_normal_nb09_fields

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
