import CriticalEmbedding.Feedback.Neon2MainBandSetupCore
import CriticalEmbedding.Feedback.Neon2MainCbkAggregate
import CriticalEmbedding.Feedback.Neon2MainSubBallQuadratureAggregate
import CriticalEmbedding.Feedback.Neon2MainStageOrders
import CriticalEmbedding.Feedback.Neon2MainBandRoomPack
import CriticalEmbedding.Feedback.Neon2MainBandBridge
import CriticalEmbedding.Feedback.Neon2MainBandCaps

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal ComplexOrder Pointwise

namespace CriticalEmbedding.Feedback.Neon2MainBandSetup

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
open CriticalEmbedding.Feedback.Neon2MainForwardWave
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2MainRoomSubBallData
open CriticalEmbedding.Feedback.Neon2MainRoomTransportPack
open CriticalEmbedding.Feedback.Neon2MainSingleBandSolver
open CriticalEmbedding.Feedback.Neon2MainBandExecution
open CriticalEmbedding.Feedback.Neon2MainBandBridge
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open CriticalEmbedding.Feedback.Neon2MainStageOrders

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev bsDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

private abbrev bsFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev bsFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev bsFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev bsReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

private abbrev bsMeanReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (StrongDual ℝ S →L[ℝ] ChartForm V) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := StrongDual ℝ S) (F := ChartForm V)

attribute [local instance 2200] bsDualSeminorm bsFormNorm bsFormSeminorm
  bsFormSpace bsReaderNorm bsMeanReaderNorm

attribute [local irreducible] Fintype.equivFin primaryCutoffBody physicalLatticeSite
  nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Incidence.codeDimension
  CriticalEmbedding.Incidence.groupCount
  CriticalEmbedding.Incidence.siteColorBound
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Pure Stage-A Compact Cutoff `χ` & Scaled Room Bump `η_room` -/
/-! ## Section 3: Generic Pre-State Single-Band Transport Pack & Post-State Executor -/

abbrev bsW (isBand1 : Bool) (h : ℝ) (hpos : 0 < h) (e : ℝ) : Pos :=
  if isBand1
  then ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hpos e)⟩
  else ⟨33 * h ^ (e / 2 - e / 640) / 128, by have := Real.rpow_pos_of_pos hpos (e / 2 - e / 640); positivity⟩

abbrev bsD (isBand1 : Bool) (h : ℝ) (hpos : 0 < h) (e β : ℝ) : Pos :=
  if isBand1
  then ⟨Real.sqrt (h ^ (e + 2 * β)), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hpos _)⟩
  else ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hpos e)⟩

abbrev bsStep (isBand1 : Bool) (h : ℝ) (hpos : 0 < h) (e β : ℝ) : Pos :=
  ⟨(bsD isBand1 h hpos e β : ℝ) * h ^ β,
    mul_pos (bsD isBand1 h hpos e β).property (Real.rpow_pos_of_pos hpos β)⟩

abbrev bsWbig (h : ℝ) (hpos : 0 < h) (e : ℝ) : Pos :=
  ⟨2 * ((1 + 32 : ℝ) * h ^ (e / 2 - e / 512)),
    by have := Real.rpow_pos_of_pos hpos (e / 2 - e / 512); positivity⟩

private abbrev bsLay {n : ℕ} {M L : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {Hh : L → Type*}
    {law : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)}
    {rad : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n) (law (own xm)) (body (own xm)) rad xm)
    (E₀ : ReachedGaussianPartition (law := law) (body := body) R)
    (step : Pos) (slots : ℕ) :=
  Σ _q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))), Fin 1 × Fin slots

private abbrev bsRoomOf {n : ℕ} {M L : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {Hh : L → Type*}
    {law : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)}
    {rad : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n) (law (own xm)) (body (own xm)) rad xm)
    (E₀ : ReachedGaussianPartition (law := law) (body := body) R)
    (step : Pos) (slots : ℕ)
    (u : Fin (Fintype.card (bsLay R E₀ step slots))) : ↥E₀.labels :=
  ((Fintype.equivFin (bsLay R E₀ step slots)).symm.toFun u).1.1

private abbrev bsPickOf {n : ℕ} {M L : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {Hh : L → Type*}
    {law : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)}
    {rad : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n) (law (own xm)) (body (own xm)) rad xm)
    (E₀ : ReachedGaussianPartition (law := law) (body := body) R)
    (step : Pos) (slots : ℕ)
    (u : Fin (Fintype.card (bsLay R E₀ step slots))) :
    E₀.chargedGridIndex R (bsRoomOf R E₀ step slots u) step :=
  (Fintype.equivFin (E₀.chargedGridIndex R (bsRoomOf R E₀ step slots u) step)).symm.toFun
    ((Fintype.equivFin (bsLay R E₀ step slots)).symm.toFun u).1.2

private abbrev bsSlotOf {n : ℕ} {M L : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    {site : MixedPhysicalSite Reg L n M} {own : M → L}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {Hh : L → Type*}
    {law : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)}
    {rad : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n) (law (own xm)) (body (own xm)) rad xm)
    (E₀ : ReachedGaussianPartition (law := law) (body := body) R)
    (step : Pos) (slots : ℕ)
    (u : Fin (Fintype.card (bsLay R E₀ step slots))) : Fin slots :=
  ((Fintype.equivFin (bsLay R E₀ step slots)).symm.toFun u).2.2

private abbrev bsNatLaw {n : ℕ} {M L : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw_i : inv.Inputs → M → ℝ} {z_i : NativeInteger n pos Nmin} {m_i : MasterChoices n}
    {ρ_i sf_i : OldLine n → M → ℝ} {θ_i : Fin 2 → M → ℝ}
    {d_i ds_i : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε_i δ_i : ℝ}
    {C_i : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code_i : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f_i : M → ReferenceAmbient n} {weight_i : Fin 4 → M → ℝ}
    {weak_i : Fin 4 → M → ReferenceAmbient n} (fields_i : ReferencePulseFields (f := f_i) weight_i weak_i)
    (g_i : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (B_i : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
    (parameter_i : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
    (atlas : BufferedScalarAtlas L n M) (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (basis₀ : Module.Basis (Fin n) ℝ (E n)) (chart : L → M) (idx : L) :=
  nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
    (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
    (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))

private abbrev bsNatBody {n : ℕ} {M L : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw_i : inv.Inputs → M → ℝ} {z_i : NativeInteger n pos Nmin} {m_i : MasterChoices n}
    {ρ_i sf_i : OldLine n → M → ℝ} {θ_i : Fin 2 → M → ℝ}
    {d_i ds_i : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε_i δ_i : ℝ}
    {C_i : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code_i : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f_i : M → ReferenceAmbient n} {weight_i : Fin 4 → M → ℝ}
    {weak_i : Fin 4 → M → ReferenceAmbient n} (fields_i : ReferencePulseFields (f := f_i) weight_i weak_i)
    (g_i : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (B_i : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
    (parameter_i : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
    (atlas : BufferedScalarAtlas L n M) (j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (basis₀ : Module.Basis (Fin n) ℝ (E n)) (chart : L → M) (idx : L) :=
  nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
    (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
    (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k)

private abbrev bsT (stage : ℕ) (h : ℝ) : ℝ :=
  (1 + 32 : ℝ) * h ^ (blockExponent stage / 2 - blockExponent stage / 640)

private abbrev bsLossCov (n stage dv : ℕ) (c_exp : Pos) : ℝ≥0 :=
  ((n : ℝ≥0) * 2) * ⟨(twoBandStageAPar n stage dv c_exp).β, (twoBandStageAPar n stage dv c_exp).beta_pos.le⟩

private theorem bs_le_left {a b c : ℝ} (h : a = b) (hle : b ≤ c) : a ≤ c := h ▸ hle
private theorem bs_le_both {a a' b b' : ℝ} (ha : a = a') (hb : b = b') (hle : a' ≤ b') : a ≤ b := ha ▸ hb ▸ hle
private theorem bs_sub2_of_eq {P : ℝ → ℝ → Prop} {a a' b b' : ℝ} (ha : a = a') (hb : b = b') (h : P a' b') : P a b :=
  ha ▸ hb ▸ h

private theorem bs_forcingJet_of_le {n N M : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ell : Pos} {U Z : Set (E n)} {f : E n → V} {C : ℝ}
    (hle : N ≤ M) (h : ForcingJet M ell U Z f C) : ForcingJet N ell U Z f C :=
  ⟨h.smooth, h.smooth.of_le (by simp), h.budget.2.1, fun k hk => h.budget.2.2 k (hk.trans hle)⟩

private theorem bandSetup_overlap_of_atlas {n : ℕ} {M L : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    {atlas : BufferedScalarAtlas L n M} {geometry : MixedPriceGeometry atlas}
    {site : MixedPhysicalSite Reg L n M} {J : ℕ} {C_ov : ℝ}
    (hatlas : site.atlas = atlas) (hwin : site.window = geometry.window)
    (hScaleSmall : (site.scale : ℝ) ≤ 1)
    (hOvAll :
      ∀ j ≤ J, ∀ (center : L → E n) (scale : Pos), (scale : ℝ) ≤ 1 →
      ∀ (s b : L) (T : TensorSection (I := 𝓘(ℝ, E n)) (M := M)),
        let es := nativeChart (atlas.chart s) (center s) scale
        let eb := nativeChart (atlas.chart b) (center b) scale
        let obsB := tsupport (nativeOuterCutoff (atlas.cutoff b) (center b) scale)
        ContDiffOn ℝ ∞ (chartTensorField es T) es.target →
        closure {x : M | T x ≠ 0} ⊆ geometry.window s →
        ∀ (δ : Pos), (δ : ℝ) ≤ 1 → ∀ (L_jet : ℝ),
          WeightedJetBound j δ es.target (chartTensorField es T) L_jet →
          WeightedJetBound j δ obsB (chartTensorField eb T) (C_ov * L_jet)) :
    ∀ j ≤ J, ∀ (s b : L) (T : TensorSection (I := 𝓘(ℝ, E n)) (M := M)),
      ContDiffOn ℝ ∞ (chartTensorField (site.chart s) T) (site.chart s).target →
      closure {x : M | T x ≠ 0} ⊆ site.window s →
      ∀ (δ : Pos), (δ : ℝ) ≤ 1 → ∀ (L' : ℝ),
        WeightedJetBound j δ (site.chart s).target (chartTensorField (site.chart s) T) L' →
        WeightedJetBound j δ (site.obs b) (chartTensorField (site.chart b) T) (C_ov * L') := by
  intro j hj s b T hSm hSupp δ hδ1 L' hL
  have hOv := hOvAll j hj site.center site.scale hScaleSmall s b T
  have hEqChart (o : L) : site.chart o = nativeChart (atlas.chart o) (site.center o) site.scale := by
    change nativeChart (site.atlas.chart o) _ _ = _; rw [hatlas]
  have hObsEq : site.obs b = tsupport (nativeOuterCutoff (atlas.cutoff b) (site.center b) site.scale) := by
    change tsupport (nativeOuterCutoff (site.atlas.cutoff b) _ _) = _; rw [hatlas]
  rw [hObsEq, hEqChart b]
  rw [hEqChart s] at hSm hL
  rw [hwin] at hSupp
  exact hOv hSm hSupp δ hδ1 L' hL

private theorem bs_match_transport
    {I : Type*} {grid : I → Type*} {slots : ℕ}
    {P : ∀ (r : I), grid r → Fin slots → Prop}
    {r₁ r₂ : I} {p₁ : grid r₁} {p₂ : grid r₂} {s₁ s₂ : Fin slots}
    (hr : r₁ = r₂) (hp : HEq p₁ p₂) (hs : s₁ = s₂)
    (h : P r₁ p₁ s₁) : P r₂ p₂ s₂ := by
  subst hr; subst hp; subst hs; exact h

section SingleBandPack

universe uM uL

/-- **Generic Pre-State Single-Band Transport Pack & Post-State Executor (`exists_singleBand_transport_pack`)**:
Invoked identically for Band 0 (`isBand1 = false`) and Band 1 (`isBand1 = true`) at any stage
`stage ≥ 0`! Aggregates EVERY pure Stage-A/B/C transport price and returns:
- pure pre-state `(C_mean_coeff, B_mean_hi, attCoeff, bandCap)` (`0 < bandCap < 1`), AND
- the post-state executor chaining `band_room_pack_of_uniform_prices` +
  `run_band_transport_with_elected_rules` (with `C_att = 1`!) for ANY reached partition `E₀`! -/
theorem exists_singleBand_transport_pack
    (isBand1 : Bool) {n q : ℕ} {M : Type uM} {L : Type uL}
    {J_grid : Type*} {S_grid F_sp : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L] [Fintype J_grid] [DecidableEq J_grid]
    [NormedAddCommGroup S_grid] [InnerProductSpace ℝ S_grid] [FiniteDimensional ℝ S_grid]
    [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]
    -- Fixed installation (`cbk`, `bank`, `atlas`, `geometry`)
    {pos : 0 < n} (hDimS : Module.finrank ℝ (StressCoordinateModel n) = (criticalDim n - n) + n)
    {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw_i : inv.Inputs → M → ℝ} {z_i : NativeInteger n pos Nmin} {m_i : MasterChoices n}
    {ρ_i sf_i : OldLine n → M → ℝ} {θ_i : Fin 2 → M → ℝ}
    {d_i ds_i : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε_i δ_i : ℝ}
    {C_i : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code_i : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f_i : M → ReferenceAmbient n} {weight_i : Fin 4 → M → ℝ}
    {weak_i : Fin 4 → M → ReferenceAmbient n} {fields_i : ReferencePulseFields (f := f_i) weight_i weak_i}
    {g_i : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B_i : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray_i : NativePhysicalSprayAt inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i (f := f_i)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B_i}
    {parameter_i : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} (geometry : MixedPriceGeometry atlas)
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g_i)
      (spray := spray_i) (fields := fields_i) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    (j_grid : S_grid ≃ₗ[ℝ] SymmetricSquare (E n))
    (β_grid : Module.Basis J_grid ℝ (StrongDual ℝ (E n))) (basis_grid : Module.Basis J_grid ℝ F_sp)
    -- Stage parameters & band orders
    (stage dv sheetsCap arityCap slots D_max : ℕ) (hslots : 0 < slots) (c_exp : Pos)
    (K J_obs J_neu N_Y m_prim S_ord Q_ord P_quad N_quad N_cut N_geo : ℕ)
    (hK : 1 ≤ K) (hObsLeNeu : J_obs ≤ J_neu)
    (hObsOrd : quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 2 ≤ J_obs)
    (hNY : N_Y ≤ J_obs)
    (hQuadLeNeu : max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1) ≤ J_neu + 1)
    (hQord : max (J_obs + 1) (m_prim + 3) ≤ Q_ord)
    (hNgeo :
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      max (max (max (S_ord + 2 + Q_data) (Q_ord + Q_data)) (S_ord + m_prim)) (J_neu + K + 2) ≤ N_geo)
    (hNquad : (2 : ℝ) < (N_quad : ℝ) * (twoBandStageAPar n stage dv c_exp).β)
    (hKneu : (2 : ℝ) < (K : ℝ) * ((twoBandStageAPar n stage dv c_exp).β / 2))
    (hPquad : P_quad = twoBandStageASubBallDegree n stage dv D_max c_exp)
    (hSexp :
      let par := twoBandStageAPar n stage dv c_exp
      let e := blockExponent stage
      if isBand1 then (2 : ℝ) < (S_ord : ℝ) * (par.β / 2)
      else (2 : ℝ) < (S_ord : ℝ) * (e / 640 - par.β / 2))
    (hCutExp :
      let par := twoBandStageAPar n stage dv c_exp
      let e := blockExponent stage
      if isBand1 then N_cut = 2 * S_ord
      else (S_ord : ℝ) * (e / 640) < (N_cut : ℝ) * (par.β / 2))
    (hQexp :
      let par := twoBandStageAPar n stage dv c_exp
      let e := blockExponent stage
      if isBand1 then (3 : ℝ) < ((Q_ord + 1 : ℕ) : ℝ) * par.β - ((S_ord + n : ℕ) : ℝ) * (par.β / 2)
      else (3 : ℝ) < ((Q_ord + 1 : ℕ) : ℝ) * (e / 640) - ((S_ord + n : ℕ) : ℝ) * (par.β / 2))
    -- Pure Stage-A/B/C geometric & sub-ball constants
    (cG G₀ H₀ B_row I_row B_demand M₀_raw γ_cone slowFee₂ c_sub_min c_gap_min M_H_mat c_U : ℝ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀)
    (hBrow0 : 0 ≤ B_row) (hIrow0 : 0 ≤ I_row) (hBdem0 : 0 ≤ B_demand)
    (hM0 : 0 ≤ M₀_raw) (hγ : 0 < γ_cone) (hSlow2 : 0 ≤ slowFee₂)
    (hcSub : 0 < c_sub_min) (hcSubHalf : c_sub_min ≤ 1 / 2) (hcGap : 0 < c_gap_min)
    (hMHmat : 0 < M_H_mat) (hcU : 0 < c_U)
    (hCbkRat : ∀ (o : L) (room : cbk.rooms o true) (k : (cbk.template o true room).centers),
      let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
          (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i spray_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q))
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
        z_anc ∈ (cbk.template o true room).window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2),
          ∀ t ∈ nativeSamplingUnitBall ((cbk.template o true room).cell k).d,
          ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', ((cbk.template o true room).cell k).sectionPoint w' + scale • t)
            ∀ r' c' : Fin n, ‖(α • ((cbk.template o true room).cell k).hessian pt) r' c'‖ ≤ M_H_mat) ∧
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
        z_anc ∈ (cbk.template o true room).window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          (∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
            w'.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ I_row) →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2),
          ∀ t ∈ nativeSamplingUnitBall ((cbk.template o true room).cell k).d,
          ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', ((cbk.template o true room).cell k).sectionPoint w' + scale • t)
            let ξ := ((cbk.template o true room).source k.val).chart
              (1, ((cbk.template o true room).cell k).angle pt)
            let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              w'.2.1 w'.2.2 ξ (((cbk.template o true room).cell k).right pt) (((cbk.template o true room).cell k).left pt)
            let G := α • phaseRowGram pair.1 pair.2
            ∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ G *ᵥ (fun l => v l)).re)) :
    ∃ (C_mean_coeff : ℝ) (B_mean_hi : ℝ≥0) (attCoeff : ℕ → ℕ → ℝ) (bandCap : Pos),
      0 ≤ C_mean_coeff ∧ (bandCap : ℝ) < 1 ∧ (∀ N_att P_mom : ℕ, 1 ≤ attCoeff N_att P_mom) ∧
      ∀ (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
        (hatlas : site.atlas = atlas) (hwin : site.window = geometry.window)
        (hScaleSmall : (site.scale : ℝ) ≤ 1)
        (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
        (hExp : site.exponent = blockExponent stage + 2 * (twoBandStageAPar n stage dv c_exp).β)
        (hAmpLe : site.amplitude ≤ (bandCap : ℝ))
        (phase : Reg → M → ℝ) (wave : Reg → ℝ)
        (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
        (hCostMov : (3 : ℝ) ≤ (rawCost.meanMovement 0 : ℝ))
        (hCostErr : (3 : ℝ) ≤ (rawCost.meanError 0 : ℝ))
        (hCostMean : C_mean_coeff ≤ ((rawCost.mean 0).coefficient : ℝ))
        (T_dem : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
        (V_aux Z_aux : MixedPhysicalWeight Reg n M)
        {own : M → L}
        (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
          (registeredStressCoordinateMetric n)
          (bsNatLaw (inv := inv) (raw_i := raw_i) (z_i := z_i) (m_i := m_i) (ρ_i := ρ_i) (sf_i := sf_i)
            (θ_i := θ_i) (d_i := d_i) (ds_i := ds_i) (ε_i := ε_i) (δ_i := δ_i) (C_i := C_i) (code_i := code_i)
            fields_i g_i B_i parameter_i atlas j₀ basis₀ chart (own xm))
          (bsNatBody (inv := inv) (raw_i := raw_i) (z_i := z_i) (m_i := m_i) (ρ_i := ρ_i) (sf_i := sf_i)
            (θ_i := θ_i) (d_i := d_i) (ds_i := ds_i) (ε_i := ε_i) (δ_i := δ_i) (C_i := C_i) (code_i := code_i)
            fields_i g_i B_i parameter_i atlas j₀ basis₀ chart (own xm))
          ((r / 2) * site.amplitude ^ ((twoBandStageAPar n stage dv c_exp).β / 2)) xm)
        (E₀ : ReachedGaussianPartition
          (law := bsNatLaw (inv := inv) (raw_i := raw_i) (z_i := z_i) (m_i := m_i) (ρ_i := ρ_i) (sf_i := sf_i)
            (θ_i := θ_i) (d_i := d_i) (ds_i := ds_i) (ε_i := ε_i) (δ_i := δ_i) (C_i := C_i) (code_i := code_i)
            fields_i g_i B_i parameter_i atlas j₀ basis₀ chart)
          (body := bsNatBody (inv := inv) (raw_i := raw_i) (z_i := z_i) (m_i := m_i) (ρ_i := ρ_i) (sf_i := sf_i)
            (θ_i := θ_i) (d_i := d_i) (ds_i := ds_i) (ε_i := ε_i) (δ_i := δ_i) (C_i := C_i) (code_i := code_i)
            fields_i g_i B_i parameter_i atlas j₀ basis₀ chart) R)
        (trace : ∀ i : ↥E₀.labels, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R i.val) true)
        (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
        (hShape : ∀ i : ↥E₀.labels, (R i.val).packet.arity = fun j => arity i j + 1)
        (hCntPos : ∀ i : ↥E₀.labels, 0 < (R i.val).packet.count)
        (hCntLe : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheetsCap)
        (hArityLe : ∀ i j, arity i j ≤ arityCap)
        (hDimLe : ∀ i : ↥E₀.labels, Module.finrank ℝ (radialMomentAmbient (arity i)) ≤ D_max),
        E₀.PhysicalBumps R (bsW isBand1 site.amplitude site.positive (blockExponent stage)) →
        (∀ x, E₀.width x ≤ 16 * (bsW isBand1 site.amplitude site.positive (blockExponent stage)).val) →
        (∀ i : ↥E₀.labels, 4 * (bsW isBand1 site.amplitude site.positive (blockExponent stage)).val ≤ E₀.width i.val) →
        (∀ p : M, ∃ i : ↥E₀.labels, p ∈ (site.chart (own i.val)).source ∧
          dist (site.chart (own i.val) p) (R i.val).center < 2 * (bsW isBand1 site.amplitude site.positive (blockExponent stage)).val) →
        (∀ i : ↥E₀.labels, (R i.val).packet.window = ball (R i.val).center (bsT stage site.amplitude)) →
        (∀ i : ↥E₀.labels, (R i.val).packet.window ⊆ site.obs (own i.val)) →
        (∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o) →
        (∀ i : ↥E₀.labels, PurchasedNormalRowBounds (R i.val).normal (registeredStressCoordinateMetric n) N_geo
          (R i.val).packet.window (bsT stage site.amplitude) B_row I_row) →
        (∀ i : ↥E₀.labels,
          WeightedJetBound N_geo (bsWbig site.amplitude site.positive (blockExponent stage)) (closedBall (R i.val).center (bsWbig site.amplitude site.positive (blockExponent stage)).val) (R i.val).normal.row B_row ∧
          WeightedJetBound N_geo (bsWbig site.amplitude site.positive (blockExponent stage)) (closedBall (R i.val).center (bsWbig site.amplitude site.positive (blockExponent stage)).val) (fderiv ℝ (R i.val).normal.row) B_row ∧
          WeightedJetBound N_geo (bsWbig site.amplitude site.positive (blockExponent stage)) (closedBall (R i.val).center (bsWbig site.amplitude site.positive (blockExponent stage)).val) (R i.val).normal.frame 2) →
        (∀ o : L, ∀ z ∈ site.obs o, ∀ v : E n,
          cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : E n → M)) z v‖ ^ 2) →
        (∀ o : L, ∀ m ≤ N_geo, ∀ z ∈ site.obs o,
          (bsW isBand1 site.amplitude site.positive (blockExponent stage)).val ^ m * ‖iteratedFDeriv ℝ (m + 1) (site.G ∘ ((site.chart o).symm : E n → M)) z‖ ≤ G₀) →
        (∀ i : ↥E₀.labels,
          ForcingJet N_geo (bsW isBand1 site.amplitude site.positive (blockExponent stage)) (ball (R i.val).center (8 * (bsW isBand1 site.amplitude site.positive (blockExponent stage)).val))
            (ball (R i.val).center (8 * (bsW isBand1 site.amplitude site.positive (blockExponent stage)).val))
            (ShapeResponse.rawHessian (site.G ∘ ((site.chart (own i.val)).symm : E n → M))) H₀) →
        (∀ b : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart b) T_dem.val) (site.chart b).target) →
        (∀ b : L, WeightedJetBound (J_neu + K) (bsW isBand1 site.amplitude site.positive (blockExponent stage)) (site.obs b)
          (chartTensorField (site.chart b) T_dem.val) B_demand) →
        ∀ (m₂ : ↥E₀.labels → ℕ) (slots₂ : ∀ i : ↥E₀.labels, Fin (m₂ i) ≃ Fin (R i.val).packet.count),
        (∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).packet.window, ‖(R i.val).packet.templateRaw (slots₂ i) z‖ ≤ M₀_raw) →
        (∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).packet.window, ∀ a : Fin (m₂ i), ∀ u : E n, ‖u‖ = 1 →
          ∃ qIdx, γ_cone / 2 ≤ inner ℝ (((R i.val).packet.templateRaw (slots₂ i) z a).2.1
            (((R i.val).packet.templateRaw (slots₂ i) z a).1 qIdx)) u) →
        (∀ i : ↥E₀.labels, WeightedJetBound (J_neu + K + 1) (bsW isBand1 site.amplitude site.positive (blockExponent stage)) (R i.val).packet.window
          ((R i.val).packet.templateRaw (slots₂ i)) slowFee₂) →
        ∀ (t₀ : ∀ i : ↥E₀.labels, radialMomentAmbient (arity i)),
        ∀ (ht₀ : ∀ i : ↥E₀.labels, t₀ i ∈ (1 / 2 : ℝ) • radialMomentBody (arity i)),
        (∀ (i : ↥E₀.labels) (j_r : Fin (R i.val).packet.count),
          ∀ z ∈ ball (R i.val).center (8 * (bsW isBand1 site.amplitude site.positive (blockExponent stage)).val), ∀ (u) (hu : u ∈ radialMomentBody (arity i)),
          let θ_u : bsNatBody (inv := inv) (raw_i := raw_i) (z_i := z_i) (m_i := m_i) (ρ_i := ρ_i) (sf_i := sf_i)
              (θ_i := θ_i) (d_i := d_i) (ds_i := ds_i) (ε_i := ε_i) (δ_i := δ_i) (C_i := C_i) (code_i := code_i)
              fields_i g_i B_i parameter_i atlas j₀ basis₀ chart (own i.val) ((R i.val).packet.sheet j_r) ((R i.val).packet.arity j_r) :=
            ⟨castMarkSource (congrFun (hShape i) j_r).symm ((t₀ i + c_sub_min • u) j_r),
              castMarkSource_mem_nativeRadialBodies' (congrFun (hShape i) j_r).symm
                ((convex_half_subBall_mapsTo (radialMomentBody_and_haar_spec (arity i)).2.1
                  (interior_subset (radialMomentBody_and_haar_spec (arity i)).2.2.1) (ht₀ i) hcSub hcSubHalf).1
                  hu j_r (mem_univ j_r))⟩
          let field := (R i.val).packet.original j_r
          let p_r := (z, field.offset z + ((r / 2) * site.amplitude ^ ((twoBandStageAPar n stage dv c_exp).β / 2)) • θ_u.val)
          let pair_r := nativePhysicalPair (R i.val).normal.stress ((R i.val).normal.metric z) (R i.val).packet.basis
            ((R i.val).normal.row z) (fderiv ℝ (R i.val).normal.row z)
            (field.frequency p_r) (field.angular.right p_r) (field.angular.left p_r)
          let U_r := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p_r)) pair_r.1
          ∀ u₁ ≤ 3 * S_ord + n, ∀ v₁ ≤ 3 * S_ord + n,
            c_gap_min * ((r / 2) * site.amplitude ^ ((twoBandStageAPar n stage dv c_exp).β / 2)) ≤
              |((u₁ : ℝ) + 1) * spectralPlus (gramCross U_r) (gramDet U_r) +
                ((v₁ : ℝ) + 1) * spectralMinus (gramCross U_r) (gramDet U_r)|) →
        ∀ (node_all : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β)), Fin slots → Set.Elem (radialMomentBody (arity v.1)))
          (pack_all : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β)),
            RadialFixedMomentPacket (arity v.1) P_quad slots)
          (_hNodePull : ∀ v l, (node_all v l).val = t₀ v.1 + ((c_sub_min / 2) * site.amplitude ^ ((twoBandStageAPar n stage dv c_exp).β / (4 * ((D_max : ℝ) + 1)))) • ((pack_all v).rule.node l).val)
          (pack_def : ∀ i : ↥E₀.labels, RadialFixedMomentPacket (arity i) P_quad slots)
          (tag : ℕ → Reg) (_hTagInj : Injective tag)
          (src : Fin (Fintype.card (bsLay R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots)) → FixedGaussianMaterial site)
          (keyOwner : Reg → L) (keyCenter : Reg → E n) (keyScale : Reg → Pos),
          (∀ u : Fin (Fintype.card (bsLay R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots)),
            (src u).source = own (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).val ∧
            (src u).center = physicalLatticeSite (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β).val
              (bsPickOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).2.val ∧
            (src u).frequency =
              ((R (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).val).packet.original
                (bsPickOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).1).frequency
                (physicalLatticeSite (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β).val
                  (bsPickOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).2.val,
                ((R (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).val).packet.original
                  (bsPickOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).1).offset
                  (physicalLatticeSite (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β).val
                    (bsPickOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).2.val) +
                (R (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).val).packet.samplingRadius •
                  ((R (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).val).packet.key
                    (bsPickOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).1
                    ((radialMomentCommonRead
                      (R (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).val).packet.sheet
                      (R (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).val).packet.arity
                      (arity (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u))
                      (hShape (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u))).toFun
                      (node_all ⟨bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u,
                        bsPickOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u⟩
                        (bsSlotOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u)))).val) ∧
            keyOwner (tag u.val) = own (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).val ∧
            keyCenter (tag u.val) = physicalLatticeSite (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β).val
              (bsPickOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots u).2.val ∧
            keyScale (tag u.val) = bsD isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β ∧
            wave (tag u.val) = (bsD isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β).val ^ 2 ∧
            phase (tag u.val) = rimAffineOfMat rim (src u)) →
          ∀ (τ : ℝ),
          ∃ (W : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
            (md : MaterialGridMeanData (q := q) j_grid β_grid basis_grid ({ site with demand := T_dem }) phase wave stage m_prim
              rawRates rawCost W V_aux Z_aux 0)
            (emb : Fin W.weight.count → Fin (Fintype.card (bsLay R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots))),
            Injective emb ∧
            W.weight.mean = 0 ∧
            (∀ u, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (W.weight.imagField u)) ∧
            (∀ u, W.label u = Finsupp.single (tag (emb u).val) 1 ∧
              cover.primary u = tag (emb u).val ∧
              cover.source u = own (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots (emb u)).val ∧
              cover.body u ⊆ (site.chart (cover.source u)).target ∧
              (site.chart (cover.source u)).symm '' cover.body u ⊆ site.window (cover.source u) ∧
              cover.body u ⊆ closedBall (R (bsRoomOf R E₀ (bsStep isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) slots (emb u)).val).center (4 * (bsW isBand1 site.amplitude site.positive (blockExponent stage)).val) ∩
                closedBall (src (emb u)).center (Real.sqrt (n : ℝ) * ((bsD isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β).val * (2 / site.amplitude ^ (twoBandStageAPar n stage dv c_exp).β)))) ∧
            cover.countRate = transportOccCountCoeff (n := n) M L sheetsCap slots ∧ cover.loss = bsLossCov n stage dv c_exp ∧
            KeyCenteredSupport site keyOwner keyCenter (2 * Real.sqrt (n : ℝ) * (bsD isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β).val * site.amplitude ^ (-(twoBandStageAPar n stage dv c_exp).β)) W ∧
            (∀ b z, z ∈ site.obs b →
              Nonempty (QuarticWeightPrices 0 (0 : TensorSection (I := 𝓘(ℝ, E n)) (M := M)) W.weight site.reference
                (site.chart b) z m_prim (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) ∧
            (∀ b z, z ∈ site.obs b →
              Nonempty (Stage0MarginPrices W.weight site.reference (site.chart b) z m_prim
                site.σ site.amplitude site.δ 1 1 (1 / 80 : ℝ))) ∧
            (∀ b z, site.amplitude * md.value b z ≤ (1 : ℝ) * (site.amplitude ^ ((1 : ℝ) - (0 : ℝ)) * (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ))) ∧
            (∀ b z, z ∈ site.obs b → ∃ mf : ℝ, (⟨B_mean_hi, 0⟩ : ForcingSeedRate).Pays site.amplitude site.δ τ 1 mf ∧
              ∀ k ≤ N_Y, (bsW isBand1 site.amplitude site.positive (blockExponent stage)).val ^ k *
                ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ md.summands).field ∘
                  (((site.withMaterialPhases phase wave).chart b).symm : E n → M)) z‖ ≤ mf) ∧
            (∀ (N_att P_mom : ℕ), N_att + 1 ≤ Q_ord → ∀ (rate_target : ForcingSeedRate),
              attCoeff N_att P_mom ≤ (rate_target.coefficient : ℝ) →
              (bsLossCov n stage dv c_exp : ℝ) ≤ (rate_target.loss : ℝ) * τ →
              ∀ (key : Reg) (b : L) (z : E n), z ∈ site.obs b →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) W b N_att P_mom
                  (bsD isBand1 site.amplitude site.positive (blockExponent stage) (twoBandStageAPar n stage dv c_exp).β) rate_target τ 0
                  keyOwner keyCenter keyScale key 1 z) := by
  let par := twoBandStageAPar n stage dv c_exp
  let e := blockExponent stage
  let β := par.β
  let countRate : ℝ≥0 := transportOccCountCoeff (n := n) M L sheetsCap slots
  let loss_cov : ℝ≥0 := bsLossCov n stage dv c_exp
  have hn1 : 1 ≤ n := pos
  -- 1. Pure Stage-A cutoffs, partition/guard & uniform overlap prices
  let χ : E n → ℝ := fun y => stageCutoffBump n y
  have hχSpec := stageCutoffBump_spec n
  have compactχ : HasCompactSupport χ := hχSpec.1
  have smoothχ : ContDiff ℝ ∞ χ := hχSpec.2.1
  have plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1 := hχSpec.2.2.1
  have hχSupp : tsupport χ ⊆ closedBall (0 : E n) 2 := hχSpec.2.2.2
  apply Exists.elim (exists_roomEtaBump_price n (J_neu + K + 2)); intro B_η hBη_
  have hBη0 := hBη_.1
  have hEtaAll := hBη_.2
  apply Exists.elim (smallMaterialBump_partition_and_guard_prices atlas geometry (J_neu + K + 2))
  intro B_p hBp_; apply Exists.elim hBp_; intro B_g hBg_
  have hBp0 := hBg_.1
  have hBg0 := hBg_.2.1
  apply Exists.elim (uniform_window_tensorSection_overlap_all atlas geometry (J_neu + K)); intro C_ov hCov_
  have hCov1 := hCov_.1
  have hOvAll := hCov_.2
  -- 2. Finite `cbk` cokernel, box & ground-stress oscillation/jet bounds
  apply Exists.elim (cbk_halfRadius_cokernel_and_box_bounds hDimS cbk hsmoothShape hsmoothJet)
  intro c_pd hCbk1; apply Exists.elim hCbk1; intro M_ξ hCbk2; apply Exists.elim hCbk2; intro _ hCbk3; apply Exists.elim hCbk3; intro M_ll hCbk4
  have hc_pd := hCbk4.1
  have hMξPos := hCbk4.2.1
  have hMllPos := hCbk4.2.2.2.1
  have hCbkBox := hCbk4.2.2.2.2.1
  have hCbkIntrFn := hCbk4.2.2.2.2.2
  apply Exists.elim (hCbkIntrFn I_row hIrow0); intro c_intr hIntr_
  have hcIntr := hIntr_.1
  have hCbkCokAll := hIntr_.2
  apply Exists.elim (cbk_halfRadius_groundStress_lip_and_jets cbk hsmoothShape hsmoothJet I_row B_row hIrow0 hBrow0 (J_neu + K + 1))
  intro C_osc hCol1; apply Exists.elim hCol1; intro B_raw_col hCol2
  have hCosc0 := hCol2.1
  have hBraw0 := hCol2.2.1
  have hCbkColAll := hCol2.2.2
  -- 3. Room kernel-projector, graph, dual-frame, synthesis & segment prices
  let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
  let Q_data := max (J_neu + K + 2) Q_quad
  let N_j := max (S_ord + 2 + Q_data) (S_ord + m_prim)
  have hQdataLeNj : Q_data ≤ N_j := (Nat.le_add_left Q_data (S_ord + 2)).trans (le_max_left _ _)
  have hNj1 : 1 ≤ N_j := ((Nat.le_add_left 1 (J_neu + K + 1)).trans (le_max_left _ _)).trans hQdataLeNj
  have hJneuK2LeGeo : J_neu + K + 2 ≤ N_geo := (le_max_right _ _).trans hNgeo
  have hJneuK1LeGeo : J_neu + K + 1 ≤ N_geo := (Nat.le_succ _).trans hJneuK2LeGeo
  have hJneu1LeGeo : J_neu + 1 ≤ N_geo := (Nat.add_le_add_right (Nat.le_add_right J_neu K) 1).trans hJneuK1LeGeo
  have hNjLeGeo : N_j ≤ N_geo := max_le
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hNgeo)
    (((le_max_right _ _).trans (le_max_left _ _)).trans hNgeo)
  have hQdataLeGeo : Q_data ≤ N_geo := hQdataLeNj.trans hNjLeGeo
  apply Exists.elim (exists_room_kernelPart_graph_and_dual_jets (n := n) (k := criticalDim n - n) (M := M)
      (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n)
      N_j I_row B_row (1 + I_row * B_row) hIrow0 hBrow0 (by positivity))
  intro M_P hKD1; apply Exists.elim hKD1; intro M_dP hKD2; apply Exists.elim hKD2; intro M_incl hKD3; apply Exists.elim hKD3; intro P₁_dual hKD4
  have hMP0 := hKD4.1
  have hMdP0 := hKD4.2.1
  have hMincl0 := hKD4.2.2.1
  have hP10 := hKD4.2.2.2.1
  let R₀_syn : ℝ := (∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row
  apply Exists.elim (normalSynthesisMap_jet_of_normalMeanChart (n := n) (k := criticalDim n - n) (M := M) («ι» := L)
      j₀ N_geo B_row R₀_syn (1 + I_row) 2 1 hBrow0 (by dsimp only [R₀_syn]; positivity) (by linarith only [hIrow0]) (by norm_num) zero_le_one)
  intro E_syn hSyn_
  have hEsyn0 := hSyn_.1
  have hSynAll := hSyn_.2
  apply Exists.elim (exists_room_stressArrays_segment_bound (n := n) (k := criticalDim n - n) (M := M) (κ := Fin n)
      j₀ S_ord m_prim ((n : ℝ) * M_H_mat) c_pd M_ξ M_P M_dP M_incl cG G₀ H₀
      (by positivity) hc_pd hMξPos.le hMP0 hMdP0 hMincl0 hcG hG₀ hH₀)
  intro C₀_seg hSeg_
  have hC0seg0 := hSeg_.1
  -- 4. Two-pass uniform quadrature, angular norm, mass, slow-jet & continuum-transport prices
  let D₀ := 3 * S_ord
  let cap := n * (D₀ + 1)
  let Uidx := Fin (S_ord + 1) × Fin 3
  let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
  apply Exists.elim (exists_uniform_subBall_quadrature_and_angNorm_prices (n := n) (J := Slot) (M := M) («ι» := L)
      χ compactχ smoothχ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord)
      1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) 1 hc_pd (7 / 2 : ℝ) (by norm_num) (c_pd / 2) (half_pos hc_pd)
      P_quad N_quad J_obs sheetsCap arityCap)
  intro M_ang hQ1; apply Exists.elim hQ1; intro m_mass hQ2; apply Exists.elim hQ2; intro M_mass hQ3; apply Exists.elim hQ3; intro _ hQ4; apply Exists.elim hQ4; intro _ hQ5
  have hMang1 := hQ5.1
  have hmMassPos := hQ5.2.1
  have hMmass1 := hQ5.2.2.1
  have hMassAll := hQ5.2.2.2.2.2.1
  have hAngQuadDummy := hQ5.2.2.2.2.2.2
  let C_ratio : ℝ := max 1 (M_ang / c_gap_min)
  have hCrat1 : 1 ≤ C_ratio := le_max_left 1 _
  apply Exists.elim (cbk_halfRadius_pullback_slow_jets cbk hsmoothShape hsmoothJet Q_data D_max B_row C_ratio hBrow0 (zero_le_one.trans hCrat1))
  intro L_hx hSl1; apply Exists.elim hSl1; intro L_slow hSl2
  have hLhx1 := hSl2.1
  have hLslow0 := hSl2.2.1
  have hCbkSlowAll := hSl2.2.2
  apply Exists.elim (exists_uniform_angDim_transport_prices (n := n) (k := criticalDim n - n) (M := M) («ι» := L)
      (Module.finBasis ℝ (StressCoordinateModel n)) j₀
      S_ord Q_ord Q_quad (J_neu + K + 1) 1 m_prim N_cut (max (J_obs + 1) (m_prim + 3)) D_max
      χ compactχ smoothχ plateauχ 2 (by norm_num) hχSupp
      ((n : ℝ) * M_H_mat) c_pd M_ξ L_hx L_slow M_P M_dP M_incl C_ratio cG G₀ H₀ E_syn C₀_seg P₁_dual
      c_intr c_U B_η B_g
      (by positivity) hc_pd hMξPos.le hLhx1 hLslow0 hMP0 hMdP0 hMincl0 (zero_le_one.trans hCrat1)
      hcG hG₀ hH₀ hEsyn0 hC0seg0 hP10 hcIntr hcU hBη0 hBg0)
  intro C_hist hU1; apply Exists.elim hU1; intro M_c_box hU2; apply Exists.elim hU2; intro L_q hU3; apply Exists.elim hU3; intro M_room_1 hU4
  apply Exists.elim hU4; intro E_str hU5; apply Exists.elim hU5; intro R_pad hU6; apply Exists.elim hU6; intro C_env hU7
  apply Exists.elim hU7; intro C_tr hU8; apply Exists.elim hU8; intro P_prof_B hU9; apply Exists.elim hU9; intro C_att_B hU10
  have hChist1 := hU10.1
  have hMr10 := hU10.2.2.2.1
  have hRpadPos := hU10.2.2.2.2.1
  have hCenv0 := hU10.2.2.2.2.2.1
  have hCtr0 := hU10.2.2.2.2.2.2.1
  have hPprofPos := hU10.2.2.2.2.2.2.2.1
  have hCattPos := hU10.2.2.2.2.2.2.2.2.1
  have hUnifHist := hU10.2.2.2.2.2.2.2.2.2.1
  have hUnifHom := hU10.2.2.2.2.2.2.2.2.2.2.1
  have hUnifProj := hU10.2.2.2.2.2.2.2.2.2.2.2.1
  have hUnifTr := hU10.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUnifProf := hU10.2.2.2.2.2.2.2.2.2.2.2.2.2
  apply Exists.elim (exists_uniform_subBall_quadrature_and_angNorm_prices (n := n) (J := Slot) (M := M) («ι» := L)
      χ compactχ smoothχ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord)
      1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc_pd (7 / 2 : ℝ) (by norm_num) (c_pd / 2) (half_pos hc_pd)
      P_quad N_quad J_obs sheetsCap arityCap)
  intro _ hQ21; apply Exists.elim hQ21; intro _ hQ22; apply Exists.elim hQ22; intro _ hQ23; apply Exists.elim hQ23; intro A_quad hQ24; apply Exists.elim hQ24; intro E_quad hQ25
  have hAq0 := hQ25.2.2.2.1
  have hEq0 := hQ25.2.2.2.2.1
  have hQuadAll := hQ25.2.2.2.2.2.2
  -- 5. Uniform room sub-ball mean prices, `B_σ_cap`, `C_sqrt`, `B_pos`, and pre-state output fees
  apply Exists.elim (exists_uniform_room_subBall_mean_prices (V := StrongDual ℝ (StressCoordinateModel n))
      n n sheetsCap (max (M₀_raw / m_mass + 1) M₀_raw) (γ_cone / (4 * M_mass)) (div_pos hγ (by positivity)))
  intro reserve_m hRM_
  have hResPos := hRM_.1
  have hRoomMeanFn := hRM_.2
  apply Exists.elim (hRoomMeanFn (J_neu + K + 1) (max 1 (max B_raw_col slowFee₂)) (le_max_left 1 _))
  intro C_wt hM1; apply Exists.elim hM1; intro C_gram hM2; apply Exists.elim hM2; intro C_off hM3; apply Exists.elim hM3; intro C_resp hM4
  have hCwt0 := hM4.1
  have hCgram0 := hM4.2.1
  have hCoff0 := hM4.2.2.1
  have hCresp0 := hM4.2.2.2.1
  have hRoomMeanSpec := hM4.2.2.2.2
  let C_scale : ℝ := reserve_m * (1 + ‖integerFeedbackStressRead j₀‖ * B_demand)
  have hCscale0 : 0 ≤ C_scale := by dsimp only [C_scale]; positivity
  let J_max := J_neu + K + 1
  let C_S : ℝ := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
  let B_base : ℝ := C_scale * C_wt
  let B_σ_cap : ℝ := B_base + 2 * C_S * (B_demand + B_base)
  have hBσCap0 : 0 ≤ B_σ_cap := by dsimp only [B_σ_cap, B_base, C_S]; positivity
  let M_room : ℝ := B_σ_cap * M_room_1
  have hMroom0 : 0 ≤ M_room := mul_nonneg hBσCap0 hMr10
  apply Exists.elim (exists_sqrt_on_floor_price n (J_neu + 1) B_σ_cap hBσCap0); intro C_sqrt hSq_
  have hCsqrt0 := hSq_.1
  have hSqrtAll := hSq_.2
  let B_force_base : ℝ := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)
  let B_force_step : ℝ := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * ‖integerFeedbackStressRead j₀‖)
  let B_force_max_cap : ℝ := max B_force_base (B_force_step * (B_demand + B_base))
  let α_src : ℝ := ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹
  let R_row_sum : ℝ := ∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖ * B_row
  let B_pos : ℝ := normalMeanGeometryPrice n J_neu α_src R_row_sum 2 * B_force_max_cap
  have hRrow0 : 0 ≤ R_row_sum := Finset.sum_nonneg fun l _ =>
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg (physicalNormalColumnRead j₀ l)) hBrow0
  have hBforceCap0 : 0 ≤ B_force_max_cap :=
    le_max_of_le_left (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (normalMeanStressReader j₀)) (by positivity))
  have hBpos0 : 0 ≤ B_pos :=
    mul_nonneg (normalMeanGeometryPrice_nonneg hRrow0 (by norm_num)) hBforceCap0
  let chartMean := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside J_neu) J_neu
  let B_tot_mean : ℝ := (((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((chartMean : ℝ) * B_pos)
  have hBtot0 : 0 ≤ B_tot_mean := by dsimp only [B_tot_mean]; positivity
  let B_mean_hi : ℝ≥0 := ⟨B_tot_mean, hBtot0⟩
  let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
  let C_att_tot (N_att P_mom : ℕ) : ℝ := C_att_B N_att P_mom + C_env (N_att + 1) P_mom
  let chartAtt (N_att : ℕ) := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside N_att) N_att
  let attCoeff (N_att P_mom : ℕ) : ℝ :=
    max 1 (max (countRate : ℝ) 1 * ((chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ))))
  let T_pk := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside (m_prim + 2)
  let P_tr_val : ℝ := packetTransitionPrice T_pk (m_prim + 2) *
    spatialPrimaryNativePrice (m_prim + 2) M_ξ (P_prof_B + C_env (m_prim + 3) 0)
  let Q_str_val : ℝ := (gaussianProjectionFactor atlas geometry.window geometry.closed geometry.inside m_prim : ℝ) * (E_str : ℝ)
  -- 6. Single pre-state amplitude ceiling `bandCap < 1` via `exists_singleBand_transport_caps`
  have hCenvObs0 : 0 ≤ C_env (J_obs + 1) 0 := hCenv0 (J_obs + 1) ((le_max_left _ _).trans hQord) 0
  have hCapsRaw :=
    exists_singleBand_transport_caps isBand1 n stage dv D_max hn1 c_exp
      sheetsCap (physicalMaterialOverlap (n := n) M L) K J_obs J_neu S_ord Q_ord P_quad N_quad N_cut
      hK hNquad hKneu hPquad hSexp hCutExp hQexp
      r c_sub_min c_gap_min C_ratio M_ang M_mass M₀_raw γ_cone C_osc
      B_row I_row M_P M_ll c_intr B_p B_g C_gram C_wt C_tr C_ov C_scale B_demand
      C_hist R_pad P_prof_B (C_env (J_obs + 1) 0) M_ξ A_quad E_quad M_room C_sqrt
      P_tr_val Q_str_val B_tot_mean (countRate : ℝ)
      hr hcSub hcSubHalf hcGap hCrat1 hMmass1 hγ hcIntr
      hBp0 hBg0 hCgram0 hCwt0 hCtr0 (zero_le_one.trans hCov1) hCscale0 hBdem0 hChist1
      hRpadPos hPprofPos hCenvObs0 hMξPos.le hAq0 hEq0 hMroom0 hCsqrt0
      hBrow0 hIrow0 hMP0 hMllPos.le hCosc0 hM0 hBtot0
      ‖integerFeedbackStressRead j₀‖ (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead j₀)) m_prim
  have hεPos := hCapsRaw.1
  have hε1 := hCapsRaw.2.1
  have hε2 := hCapsRaw.2.2.1
  apply Exists.elim hCapsRaw.2.2.2; intro bandCap hCap_
  have hCapLt1 := hCap_.1
  have hCapsAll := hCap_.2
  refine ⟨B_tot_mean, B_mean_hi, attCoeff, bandCap, hBtot0, hCapLt1, fun _ _ => le_max_left 1 _, ?_⟩
  -- 7. Post-state execution for ANY reached partition `E₀`
  intro site rim hatlas hwin hScaleSmall hm hm1 hExp hAmpLe phase wave rawRates rawCost
    hCostMov hCostErr hCostMean T_dem V_aux Z_aux own R E₀ trace arity hShape hCntPos hCntLe hArityLe hDimLe
    hBumps hWidthLe hWidthGe hCover2 hWinEq hWinObs hObsWin
    hPaidRow hBigJets hGram hPosG hRawHess hDemandSm hDemandJet m₂ slots₂ hRawNorm hRawMargin hRawJet
    t₀ ht₀ hSubBallRes node_all pack_all hNodePull pack_def tag hTagInj src keyOwner keyCenter keyScale
    hSrcMatch τ
  let h := site.amplitude
  let t : ℝ := bsT stage h
  let t_big : ℝ := (1 + 32 : ℝ) * h ^ (e / 2 - e / 512)
  let ρ_sub : ℝ := (c_sub_min / 2) * h ^ (β / (4 * ((D_max : ℝ) + 1)))
  let gap : ℝ := c_gap_min * ((r / 2) * h ^ (β / 2))
  let w : Pos := bsW isBand1 h site.positive e
  let d : Pos := bsD isBand1 h site.positive e β
  let r_step : Pos := bsStep isBand1 h site.positive e β
  let w_big : Pos := bsWbig h site.positive e
  let live := site.withMaterialPhases phase wave
  let meanRate₀_hi : ForcingSeedRate := ⟨B_mean_hi, 0⟩
  have hCAll := hCapsAll h site.positive hAmpLe
  have hCA := hCAll.1
  have hw1' := hCA.1
  have hdw' := hCA.2.1
  have hstepd' := hCA.2.2.1
  have hd1' := hCA.2.2.2.1
  have hwwbig' := hCA.2.2.2.2.1
  have hwbig1' := hCA.2.2.2.2.2.1
  have hw2t' := hCA.2.2.2.2.2.2.1
  have hδd2' := hCA.2.2.2.2.2.2.2.1
  have hδw' := hCA.2.2.2.2.2.2.2.2.1
  have hδd' := hCA.2.2.2.2.2.2.2.2.2.1
  have hSqrtδw' := hCA.2.2.2.2.2.2.2.2.2.2.1
  have hδ1' := hCA.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoarseW' := hCA.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwInvδ' := hCA.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgap1' := hCA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8wt' := hCA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8wwbig' := hCA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCB := hCAll.2.1
  have hOsc1' := hCB.1
  have hOscCone' := hCB.2.1
  have hRatioGap' := hCB.2.2.1
  have hPair' := hCB.2.2.2.1
  have hCok' := hCB.2.2.2.2.1
  have hPcl' := hCB.2.2.2.2.2.1
  have hCutReach' := hCB.2.2.2.2.2.2.1
  have hCutAnn' := hCB.2.2.2.2.2.2.2.1
  have hPad' := hCB.2.2.2.2.2.2.2.2.1
  have hPadBig' := hCB.2.2.2.2.2.2.2.2.2.1
  have hTailEnv1' := hCB.2.2.2.2.2.2.2.2.2.2.1
  have hRatio' := hCB.2.2.2.2.2.2.2.2.2.2.2
  have hCC := hCAll.2.2
  have hCRθ1' := hCC.1
  have hContr' := hCC.2.1
  have hPosCap' := hCC.2.2.1
  have hPaidPos0 := hCC.2.2.2.1
  have hMean1Val0 := hCC.2.2.2.2.1
  have hPaidErr0 := hCC.2.2.2.2.2.1
  have hVelAbs0 := hCC.2.2.2.2.2.2.1
  have hErrAbs0 := hCC.2.2.2.2.2.2.2
  have hSiteδ : site.δ = h ^ (e + 2 * β) := by
    change site.amplitude ^ site.exponent = _; rw [hExp]
  have hLiveδ : live.δ = h ^ (e + 2 * β) := hSiteδ
  have hwVal : (w : ℝ) = if isBand1 then Real.sqrt (h ^ e) else 33 * h ^ (e / 2 - e / 640) / 128 := by
    cases isBand1 <;> rfl
  have hdVal : (d : ℝ) = if isBand1 then Real.sqrt (h ^ (e + 2 * β)) else Real.sqrt (h ^ e) := by
    cases isBand1 <;> rfl
  have hw1 : (w : ℝ) ≤ 1 := bs_le_left hwVal hw1'
  have hdw : (d : ℝ) ≤ (w : ℝ) := bs_le_both hdVal hwVal hdw'
  have hstepd : (r_step : ℝ) ≤ (d : ℝ) := bs_le_both (congrArg (· * h ^ β) hdVal) hdVal hstepd'
  have hd1 : (d : ℝ) ≤ 1 := bs_le_left hdVal hd1'
  have hwwbig : (w : ℝ) ≤ (w_big : ℝ) := bs_le_left hwVal hwwbig'
  have hw2t : (w : ℝ) ≤ 2 * t := bs_le_left hwVal hw2t'
  have hδd2 : site.δ ≤ (d : ℝ) ^ 2 := bs_le_both hSiteδ (congrArg (· ^ 2) hdVal) hδd2'
  have hδw : live.δ ≤ (w : ℝ) := bs_le_both hLiveδ hwVal hδw'
  have hδd : live.δ ≤ (d : ℝ) := bs_le_both hLiveδ hdVal hδd'
  have hSqrtδw : Real.sqrt site.δ ≤ (w : ℝ) := bs_le_both (congrArg Real.sqrt hSiteδ) hwVal hSqrtδw'
  have hδ1 : site.δ ≤ 1 := bs_le_left hSiteδ hδ1'
  have hCoarseW : Real.sqrt (h ^ e) ≤ (w : ℝ) := bs_le_both rfl hwVal hCoarseW'
  have hwInvδ : (w : ℝ)⁻¹ ≤ live.δ ^ (-3 / 2 : ℝ) := bs_le_both (congrArg Inv.inv hwVal) (congrArg (· ^ (-3 / 2 : ℝ)) hLiveδ) hwInvδ'
  have h8wt : 8 * (w : ℝ) ≤ t := bs_le_left (congrArg (8 * ·) hwVal) h8wt'
  have h8wwbig : 8 * (w : ℝ) ≤ (w_big : ℝ) := bs_le_left (congrArg (8 * ·) hwVal) h8wwbig'
  have hRatioGap : (w : ℝ) / (w_big : ℝ) ≤ C_ratio * gap := bs_le_left (congrArg (· / (w_big : ℝ)) hwVal) hRatioGap'
  have hPair : ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) ≤ 1 :=
    bs_sub2_of_eq (P := fun ww dd => (dd / ww) * (1 + gap⁻¹) ≤ 1) hwVal hdVal hPair'
  have hCok : (B_row / (w_big : ℝ)) * (8 * (w : ℝ)) * I_row ≤ min (1 / 8 : ℝ) (Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1)))) :=
    bs_le_left (congrArg (fun ww => (B_row / (w_big : ℝ)) * (8 * ww) * I_row) hwVal) hCok'
  have hPcl : (M_P / (w_big : ℝ)) * (16 * (w : ℝ)) * (2 * M_P + 1) ≤ 1 / 2 :=
    bs_le_left (congrArg (fun ww => (M_P / (w_big : ℝ)) * (16 * ww) * (2 * M_P + 1)) hwVal) hPcl'
  have hCutReach : (2 : ℝ) * ((d : ℝ) / h ^ (β / 2)) ≤ 2 * Real.sqrt (n : ℝ) * (d : ℝ) * h ^ (-β) :=
    bs_sub2_of_eq (P := fun _ dd => (2 : ℝ) * (dd / h ^ (β / 2)) ≤ 2 * Real.sqrt (n : ℝ) * dd * h ^ (-β)) hwVal hdVal hCutReach'
  have hCutAnn : (h ^ (β / 2)) ^ N_cut ≤ ((d : ℝ) / (w : ℝ)) ^ S_ord :=
    bs_sub2_of_eq (P := fun ww dd => (h ^ (β / 2)) ^ N_cut ≤ (dd / ww) ^ S_ord) hwVal hdVal hCutAnn'
  have hPad : (2 : ℝ) * ((d : ℝ) / h ^ (β / 2)) ≤ (1 / 2 : ℝ) * (w : ℝ) :=
    bs_sub2_of_eq (P := fun ww dd => (2 : ℝ) * (dd / h ^ (β / 2)) ≤ (1 / 2 : ℝ) * ww) hwVal hdVal hPad'
  have hPadBig : ((d : ℝ) / h ^ (β / 2)) * R_pad ≤ (9 / 2 : ℝ) * (w : ℝ) :=
    bs_sub2_of_eq (P := fun ww dd => (dd / h ^ (β / 2)) * R_pad ≤ (9 / 2 : ℝ) * ww) hwVal hdVal hPadBig'
  have hTailEnv1 : (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1) ≤ 1 :=
    bs_sub2_of_eq (P := fun ww dd => (C_hist * (1 + gap⁻¹) ^ S_ord) * (dd / ww) ^ (Q_ord + 1) ≤ 1) hwVal hdVal hTailEnv1'
  have hRatio : (d : ℝ) ^ 2 * ((d : ℝ) / ((w : ℝ) / (1 + gap⁻¹))) ^ S_ord ≤ h ^ (2 : ℝ) :=
    bs_sub2_of_eq (P := fun ww dd => dd ^ 2 * (dd / (ww / (1 + gap⁻¹))) ^ S_ord ≤ h ^ (2 : ℝ)) hwVal hdVal hRatio'
  have hContr :
      ((physicalMaterialOverlap (n := n) M L : ℝ) * C_ov *
        ((sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr)) * C_S *
      ((d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))) ≤ 1 / 2 :=
    bs_sub2_of_eq (P := fun ww dd =>
      ((physicalMaterialOverlap (n := n) M L : ℝ) * C_ov *
        ((sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr)) * C_S *
      (dd / ww + (dd / ww) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))) ≤ 1 / 2) hwVal hdVal hContr'
  have hPosCap :
      ((physicalMaterialOverlap (n := n) M L : ℝ) * C_ov *
        ((sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr)) * C_S *
      ((d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))) *
      (B_base + 2 * C_S * (B_demand +
        ((physicalMaterialOverlap (n := n) M L : ℝ) * C_ov *
          ((sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr)) *
        ((d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))) * B_base)) ≤ 1 / 2 :=
    bs_sub2_of_eq (P := fun ww dd =>
      ((physicalMaterialOverlap (n := n) M L : ℝ) * C_ov *
        ((sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr)) * C_S *
      (dd / ww + (dd / ww) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))) *
      (B_base + 2 * C_S * (B_demand +
        ((physicalMaterialOverlap (n := n) M L : ℝ) * C_ov *
          ((sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr)) *
        (dd / ww + (dd / ww) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))) * B_base)) ≤ 1 / 2) hwVal hdVal hPosCap'
  have hρSubPos : 0 < ρ_sub := mul_pos (half_pos hcSub) (Real.rpow_pos_of_pos site.positive _)
  have hρSubLe : ρ_sub ≤ c_sub_min / 2 :=
    mul_le_of_le_one_right (half_pos hcSub).le
      (Real.rpow_le_one site.positive.le (hAmpLe.trans hCapLt1.le)
        (div_nonneg par.beta_pos.le (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg D_max) zero_le_one))))
  have hGapPos : 0 < gap := mul_pos hcGap (mul_pos (half_pos hr) (Real.rpow_pos_of_pos site.positive _))
  have hPriceEqs := site_atlas_window_prices_eq hatlas hwin
  -- Instantiate `partSq`, `guard`, and `η_room`
  apply Exists.elim (hBg_.2.2 hatlas hwin hScaleSmall R E₀ w hBumps hCover2)
  intro partSq hP1; apply Exists.elim hP1; intro guard hPartSpec
  have hEtaSpec (i : ↥E₀.labels) := hEtaAll (R i.val).center w
  have hBall8Win (i : ↥E₀.labels) : ball (R i.val).center (8 * (w : ℝ)) ⊆ (R i.val).packet.window :=
    (ball_subset_ball h8wt).trans (hWinEq i).symm.subset
  have hBall72_8 (i : ↥E₀.labels) : ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)) ⊆ ball (R i.val).center (8 * (w : ℝ)) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num) w.property.le)
  have hBall8Big (i : ↥E₀.labels) : ball (R i.val).center (8 * (w : ℝ)) ⊆ closedBall (R i.val).center (w_big : ℝ) :=
    (ball_subset_ball h8wwbig).trans ball_subset_closedBall
  have hRowBig (i : ↥E₀.labels) : WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.row B_row :=
    weightedJetBound_mono_order_set le_rfl (hBall8Big i) (hBigJets i).1
  have hDerBig (i : ↥E₀.labels) : WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (fderiv ℝ (R i.val).normal.row) B_row :=
    weightedJetBound_mono_order_set le_rfl (hBall8Big i) (hBigJets i).2.1
  have hFrBig (i : ↥E₀.labels) : WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.frame 2 :=
    weightedJetBound_mono_order_set le_rfl (hBall8Big i) (hBigJets i).2.2
  -- Cokernel closeness & projector closeness from `norm_sub_le_of_weightedJet1`
  have hCloseCok (i : ↥E₀.labels) (z : E n) (hz : z ∈ ball (R i.val).center (8 * (w : ℝ))) :
      ‖(R i.val).normal.row z - (R i.val).normal.row (R i.val).center‖ *
        ‖metricRowRightInverse ((R i.val).normal.metric (R i.val).center) ((R i.val).normal.row (R i.val).center)‖ ≤
          min (1 / 8 : ℝ) (Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1)))) :=
    room_cokernel_closeness_of_row_jet site (own i.val) (R i.val).normal
      (R i.val).center (R i.val).packet.window w w_big N_geo (hNj1.trans hNjLeGeo)
      t B_row I_row (min (1 / 8 : ℝ) (Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1)))))
      hBrow0 (hBall8Win i) (R i.val).packet.inDomain
      (fun y => congrFun (R i.val).metric_eq y) (hPaidRow i) (hRowBig i) hCok z hz
  have hGeoJets (i : ↥E₀.labels) :=
    room_geoJets_of_normalMeanChart site hm hm1 (own i.val) j₀
      (R i.val).normal (R i.val).tensor_eq
      (fun y => congrFun (R i.val).metric_eq y)
      (R i.val).center (R i.val).packet.window w d w_big
      hw1 hwwbig hwbig1'
      J_neu S_ord m_prim Q_data N_j N_geo
      hNj1 hNjLeGeo hQdataLeNj (le_max_right _ _) hJneu1LeGeo
      t B_row I_row cG G₀ H₀ E_syn M_P M_dP M_incl P₁_dual C₀_seg M_H_mat c_pd M_ξ
      (min (1 / 8 : ℝ) (Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1)))))
      hw2t hBrow0 hIrow0 hcG hG₀ hEsyn0 hMP0 hε1
      (hBall8Win i) (R i.val).packet.inDomain (hPaidRow i) (hRowBig i) (hDerBig i)
      (fun z' hz' => hGram (own i.val) z' (hWinObs i (hBall8Win i hz')))
      (fun m' hm' z' hz' => hPosG (own i.val) m' hm' z' (hWinObs i (hBall8Win i hz')))
      (hRawHess i) (hCloseCok i) hPcl
      (fun D₁ O opO x₀ hx₀ hOsub hMetO w_b hwb1 hRowJet hRowDerivJet hInvBd hRowClose =>
        let hK := hKD4.2.2.2.2 D₁ O opO x₀ hx₀ hOsub hMetO w_b hwb1 hRowJet hRowDerivJet hInvBd hRowClose
        ⟨hK.1, hK.2.1, hK.2.2.1, fun z₀ hz₀ basisZ hCoordBd hPclose =>
          hK.2.2.2 (κ := Fin n) z₀ hz₀ basisZ hCoordBd hPclose⟩)
      (fun D₁ hDj Ω Z opΩ hZ hΩdom hGeo hRow =>
        hSynAll site (own i.val) w hw1 cG G₀ D₁ hDj Ω Z opΩ hZ hΩdom hGeo hRow)
      (fun hμ hμ1 D₁ hDj met O opO hOsub hMetO b d' hb1 R₀ R_B F₀ E₁ hGeo hHess hP hDP =>
        hSeg_.2 hμ hμ1 D₁ hDj met O opO hOsub hMetO b d' hb1 R₀ R_B F₀ E₁ hGeo hHess hP hDP)
  -- 8. Run `band_room_pack_of_uniform_prices`
  have hScaleGap : ((r / 2) * h ^ (β / 2)) * M_ang ≤ C_ratio * gap :=
    bandSetup_scale_gap_le (mul_nonneg (half_pos hr).le (Real.rpow_nonneg site.positive.le _)) hcGap (le_max_right 1 _)
  have hRoomPack := band_room_pack_of_uniform_prices cbk hr bank hsmoothShape hsmoothJet
    site hm hm1 R E₀ trace arity hShape D_max hDimLe
    w d r_step w_big (β / 2) (half_pos par.beta_pos).le
    hw1 hdw hwwbig
    K J_obs J_neu m_prim S_ord Q_ord P_quad N_quad 1 N_cut hQuadLeNeu
    χ compactχ smoothχ plateauχ 2 (by norm_num) hχSupp
    guard (fun i z => roomEtaBump n ((w : ℝ)⁻¹ • (z - (R i.val).center))) B_g B_η hBg0 hBη0
    (fun i => ⟨hPartSpec.2.2.2.2.2.2.1 i, hPartSpec.2.2.2.2.2.2.2.1 i, hPartSpec.2.2.2.2.2.2.2.2.1 i,
      hPartSpec.2.2.2.2.2.2.2.2.2.2.1 i⟩)
    (fun i => hEtaSpec i) hBall8Win hWinObs hObsWin
    t B_row I_row cG G₀ H₀ hw2t hBrow0 hIrow0 hcG hG₀ hH₀
    N_geo hNgeo hPaidRow hRowBig hDerBig hFrBig hGram hPosG hRawHess
    M₀_raw γ_cone slowFee₂ hM0 hγ hSlow2 m₂ slots₂ hRawNorm hRawMargin hRawJet
    t₀ ht₀ c_sub_min ρ_sub gap hcSub hcSubHalf
    hρSubPos hρSubLe hGapPos hgap1' hSubBallRes
    M_ang m_mass M_mass M_H_mat c_pd M_ξ M_ll L_hx L_slow c_intr c_U C_osc B_raw_col
    C_ratio E_syn M_P M_dP M_incl P₁_dual C₀_seg C_hist M_c_box L_q M_room_1 C_tr R_pad B_σ_cap
    E_str C_env hmMassPos hMmass1 hMHmat hc_pd hMllPos.le hcIntr hCosc0 hBraw0 hEsyn0
    hMP0 hMincl0 hChist1 hCtr0 hBσCap0
    hOsc1' hOscCone' hRatioGap hScaleGap hPair hPad
    (min (1 / 8 : ℝ) (Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1))))) hεPos.le hε1 hε2 hCloseCok
    hGeoJets
    (fun o D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow' => hSynAll site o w hw1 cG G₀ D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow')
    (fun o room k => ⟨fun z_anc hz w' hw' sc hsc t' ht' α hα =>
        let hB := hCbkBox o true room k z_anc hz w' hw' sc hsc t' ht' α hα
        ⟨hB.1, hB.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2⟩,
      hCbkCokAll o true room k⟩)
    hCbkRat
    (fun i room k z_anc hz stem hTube L_s α₀ L_α hLs hLα hSh hαM =>
      hCbkSlowAll (Module.finrank ℝ (radialMomentAmbient (arity i))) (hDimLe i) (own i.val) true room k
        z_anc hz stem (ball (R i.val).center (8 * (w : ℝ))) isOpen_ball w w_big
        hwwbig gap hGapPos hgap1' hRatioGap
        (R i.val).normal.row ((R i.val).normal.rowSmooth.mono ((hBall8Win i).trans (R i.val).packet.inDomain))
        (weightedJetBound_mono_order_set hQdataLeGeo Subset.rfl (hRowBig i))
        (weightedJetBound_mono_order_set hQdataLeGeo Subset.rfl (hDerBig i))
        hTube (brpC0 r_step (R i.val).center)
        (rtpOmegaU (arity i) (t₀ i) c_sub_min w (ball (R i.val).center (8 * (w : ℝ))) (brpC0 r_step (R i.val).center))
        ((isOpen_ball.preimage
            (show Continuous (fun q : E n × EuclideanSpace ℝ (Fin (Module.finrank ℝ (radialMomentAmbient (arity i)))) =>
                brpC0 r_step (R i.val).center + (w : ℝ) • q.1) from
              continuous_const.add (continuous_fst.const_smul (w : ℝ)))).inter
          ((room_subBall_ang_open_nbhd (arity i) (ht₀ i) hcSub hcSubHalf hρSubPos hρSubLe).1.preimage continuous_snd))
        (fun _ hq => hq.1) 0 L_s α₀ L_α hLs hLα hSh hαM)
    (fun i room k => ⟨(hCbkColAll (own i.val) true room k).1, fun z_anc hz stem hTube =>
      (hCbkColAll (own i.val) true room k).2 z_anc hz stem (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) isOpen_ball w_big
        (R i.val).normal.row (R i.val).normal.frame
        ((R i.val).normal.rowSmooth.mono ((hBall72_8 i).trans ((hBall8Win i).trans (R i.val).packet.inDomain)))
        ((R i.val).normal.frameSmooth.mono ((hBall72_8 i).trans ((hBall8Win i).trans (R i.val).packet.inDomain)))
        (weightedJetBound_mono_order_set hJneuK1LeGeo (hBall72_8 i) (hRowBig i))
        (weightedJetBound_mono_order_set hJneuK1LeGeo (hBall72_8 i) (hDerBig i))
        (weightedJetBound_mono_order_set hJneuK1LeGeo (hBall72_8 i) (hFrBig i))
        hTube (fun x hx => ⟨metricRowRightInverse (registeredStressCoordinateMetric n) ((R i.val).normal.row x),
          ContinuousLinearMap.ext fun v => ((hPaidRow i).1 x (hBall8Win i (hBall72_8 i hx))).2.1 v,
          ((hPaidRow i).1 x (hBall8Win i (hBall72_8 i hx))).2.2.1⟩)⟩)
    (fun i j =>
      sheetLaw_mass_bounds_of_shape
        (Hh := fun idx : L => ↥(nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i (originalCutoffBody atlas chart idx)))
        (R i.val) (arity i) (hShape i) (hArityLe i) hMassAll j)
    (fun i => (hAngQuadDummy (R i.val).packet.count (hCntLe i) (arity i) (hArityLe i)).1)
    hUnifHist hUnifHom hUnifProj hUnifTr
  -- 9. Run `run_band_transport_with_elected_rules`
  have hCRθ1 :
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))
      C_R * θ_eff ≤ 1 :=
    bs_sub2_of_eq (P := fun ww dd =>
      ((physicalMaterialOverlap (n := n) M L : ℝ) * C_ov *
        ((sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr)) *
      (dd / ww + (dd / ww) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))) ≤ 1) hwVal hdVal hCRθ1'
  have hBforceStep0 : 0 ≤ B_force_step :=
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg (normalMeanStressReader j₀))
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hBp0) hCresp0)
        (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead j₀)))
  have hBposLe :
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))
      let B₀ := B_demand + C_R * θ_eff * B_base
      let B_force_max := max B_force_base (B_force_step * B₀)
      2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * 2 * 1) *
        halfCoefficientJetBudget (J_neu + 1) α_src (‖bilinearEntries n‖ * R_row_sum) (‖bilinearEntries n‖ * B_force_max) ≤ B_pos := by
    intro C_room C_R θ_eff B₀ B_force_max
    exact bandSetup_mean_pos_budget_le n J_neu α_src R_row_sum B_demand C_R θ_eff
      C_scale C_wt B_force_base B_force_step hRrow0 hCRθ1 hCscale0 hCwt0 hBforceStep0
  have hPaidPos' :
      h * (((quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) *
        ((((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((normalMeanChartPrice site J_neu : ℝ) * B_pos)) * (w : ℝ)⁻¹) ≤
        (rawCost.meanMovement 0 : ℝ) * (h ^ ((1 : ℝ) - 1 / 40) * live.δ ^ (-3 / 2 : ℝ)) := by
    have h1 : h * (((quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * (w : ℝ)⁻¹) ≤
        (3 : ℝ) * (h ^ ((1 : ℝ) - 1 / 40) * (h ^ (e + 2 * β)) ^ (-3 / 2 : ℝ)) :=
      bs_le_left (congrArg (fun ww => h * (((quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * ww⁻¹)) hwVal) hPaidPos0
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hCostMov
      (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)))
    exact bs_le_both
      (congrArg (fun p : ℝ≥0 => h * (((quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) *
        ((((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((p : ℝ) * B_pos)) * (w : ℝ)⁻¹)) (hPriceEqs.1 J_neu))
      (congrArg (fun dd => (rawCost.meanMovement 0 : ℝ) * (h ^ ((1 : ℝ) - 1 / 40) * dd ^ (-3 / 2 : ℝ))) hLiveδ)
      h2
  have hPaidErr1' :
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))
      let B₀ := B_demand + C_R * θ_eff * B_base
      let q_n := C_R * C_S * θ_eff
      let E_diff_h : ℝ := C_env (J_obs + 1) 0 * (C_hist * (1 + gap⁻¹) ^ S_ord) * ((d : ℝ) / (w : ℝ)) ^ (Q_ord + 1)
      let err_diff : ℝ := (sheetsCap : ℝ) * (2 * (2 : ℝ) + 3) ^ n * ((h ^ (β / 2))⁻¹) ^ n * M_mag ^ 2 *
        ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_obs * (1 + M_ξ) ^ 2 * (2 * P_prof_B + E_diff_h) * E_diff_h))
      let err_quad : ℝ := (sheetsCap : ℝ) * (A_quad * M_room * ρ_sub ^ (P_quad + 1) + E_quad * M_room * ((r_step : ℝ) / (d : ℝ)) ^ N_quad)
      h * ((physicalMaterialOverlap (n := n) M L : ℝ) * (C_ov * (err_quad + err_diff)) + q_n ^ K * B₀) ≤
        (3 : ℝ) * h ^ (2 + 1 / 8 : ℝ) :=
    bs_sub2_of_eq (P := fun ww dd =>
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := dd / ww + (dd / ww) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))
      let B₀ := B_demand + C_R * θ_eff * B_base
      let q_n := C_R * C_S * θ_eff
      let E_diff_h : ℝ := C_env (J_obs + 1) 0 * (C_hist * (1 + gap⁻¹) ^ S_ord) * (dd / ww) ^ (Q_ord + 1)
      let err_diff : ℝ := (sheetsCap : ℝ) * (2 * (2 : ℝ) + 3) ^ n * ((h ^ (β / 2))⁻¹) ^ n * M_mag ^ 2 *
        ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_obs * (1 + M_ξ) ^ 2 * (2 * P_prof_B + E_diff_h) * E_diff_h))
      let err_quad : ℝ := (sheetsCap : ℝ) * (A_quad * M_room * ρ_sub ^ (P_quad + 1) + E_quad * M_room * ((dd * h ^ β) / dd) ^ N_quad)
      h * ((physicalMaterialOverlap (n := n) M L : ℝ) * (C_ov * (err_quad + err_diff)) + q_n ^ K * B₀) ≤
        (3 : ℝ) * h ^ (2 + 1 / 8 : ℝ)) hwVal hdVal hPaidErr0
  have hPaidErr' := hPaidErr1'.trans (mul_le_mul_of_nonneg_right hCostErr (Real.rpow_nonneg site.positive.le _))
  have hRun1 :=
    run_band_transport_with_elected_rules (q := q)
      (Hh := fun idx : L => ↥(nominalUnitChartCore (f := f_i) basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i (originalCutoffBody atlas chart idx)))
      j₀ j_grid β_grid basis_grid site rim phase wave
      stage m_prim par rawRates rawCost T_dem V_aux Z_aux R E₀ arity hShape sheetsCap slots hslots hCntPos hCntLe
      w d r_step w_big (β / 2) (half_pos par.beta_pos).le rfl
      hw1 hdw hstepd hd1 hwwbig hδd2 hδw hδd hSqrtδw hδ1 hCoarseW hwInvδ
      hBumps hWidthLe hWidthGe K J_obs J_neu N_Y m_prim S_ord Q_ord P_quad N_quad 1 N_cut
      hK hObsLeNeu hObsOrd hNY hQuadLeNeu hQord
      χ compactχ smoothχ 2 (by norm_num) hχSupp hCutReach
      partSq guard B_p B_g hBp0 hBg0
      ⟨hPartSpec.1, hPartSpec.2.1, hPartSpec.2.2.1, hPartSpec.2.2.2.1, hPartSpec.2.2.2.2.1,
        fun i => weightedJetBound_mono_order_set (Nat.le_succ _) Subset.rfl (hPartSpec.2.2.2.2.2.1 i),
        hPartSpec.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.2.1,
        hPartSpec.2.2.2.2.2.2.2.2.2.1,
        fun i => weightedJetBound_mono_order_set (Nat.le_succ _) Subset.rfl (hPartSpec.2.2.2.2.2.2.2.2.2.2.1 i),
        hPartSpec.2.2.2.2.2.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      hBall8Win hWinObs hObsWin t B_row I_row cG G₀ E_syn hw2t
      hBrow0 hIrow0 hcG hG₀ hEsyn0 N_geo hJneu1LeGeo
      hPaidRow hGram hPosG
      (fun o D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow' => hSynAll site o w hw1 cG G₀ D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow')
      t₀ ρ_sub gap hρSubPos hGapPos
      m_mass M_mass M₀_raw γ_cone slowFee₂ B_raw_col A_quad E_quad M_H_mat c_pd M_ξ
      C_hist M_c_box M_room C_tr R_pad P_prof_B B_σ_cap E_str C_env C_att_B
      C_wt C_gram C_off C_resp C_scale B_demand C_ov C_sqrt
      hAq0 hEq0 hc_pd hMξPos.le hChist1 hMroom0 hCtr0 hPprofPos hCenv0 hCattPos
      hCwt0 hCgram0 hCoff0 hCresp0 hCscale0 hBdem0 (zero_le_one.trans hCov1) hCsqrt0
      hCutAnn hPad hPadBig hTailEnv1
      (bandSetup_sigma_cap_step J_max B_demand
        ((physicalMaterialOverlap (n := n) M L : ℝ) * C_ov *
          ((sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) * C_tr))
        ((d : ℝ) / (w : ℝ) + (d : ℝ) / (w : ℝ) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2)))
        C_scale C_wt B_p C_gram ‖integerFeedbackStressRead j₀‖
        hCRθ1 hCscale0 hCwt0 hBp0 hCgram0 (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead j₀)))
      hRoomPack
  have hRun2 := hRun1
      (fun i σ_tot amp hσSm hσPos hAmpSq hAmpZ q_ang hqSm hqWW hFjet L_at R_m R_def fit win =>
        let hQ := (hQuadAll (R i.val).packet.count (hCntLe i) (arity i) (hArityLe i)).2
          site (own i.val) ((radialMomentCoordEquiv (arity i)).symm (t₀ i)) ρ_sub hρSubPos.le
          (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) isOpen_ball (R i.val).center w d r_step
          ⟨h ^ (β / 2), Real.rpow_pos_of_pos site.positive _⟩
          hstepd hdw
          (guard i) (hPartSpec.2.2.2.2.2.2.1 i) (hPartSpec.2.2.2.2.2.2.2.1 i) (hPartSpec.2.2.2.2.2.2.2.2.1 i)
          σ_tot amp hσSm hσPos hAmpSq hAmpZ q_ang hqSm hqWW M_room hMroom0 hFjet L_at R_m R_def fit win
        ⟨hQ.2.1, hQ.2.2.2⟩)
      (fun s m hm' center ρ_cut hρ1 tgt win =>
        let hP := hUnifProf site s m hm' center d ρ_cut hρ1 tgt win
        ⟨bs_forcingJet_of_le (Nat.le_succ _) hP.1, bs_forcingJet_of_le (Nat.le_succ _) hP.2.1, hP.2.2⟩)
      (fun count hPos' hLe' O opO raw hRaw hNorm hMarg' hSlow =>
        let hM := hRoomMeanSpec count hPos' hLe' O opO w w le_rfl raw hRaw hNorm hMarg'
          (fun j' hj1 hjN x hx => (hSlow j' hj1 hjN x hx).trans (le_max_right 1 _))
        ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1,
          fun m_sq hm0 hm1 x hx j H hH => hM.2.2.2.2.2 (‖integerFeedbackStressRead j₀‖ * B_demand) C_scale m_sq
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead j₀)) hBdem0) le_rfl hm0 hm1 x hx j H hH⟩)
      hDemandSm hDemandJet
  have hRun3a := hRun2
      (bandSetup_overlap_of_atlas hatlas hwin hScaleSmall hOvAll)
      hContr hPosCap
      (fun i σ hSm hJet hFl => hSqrtAll (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) isOpen_ball w σ hSm hJet hFl)
  have hRun3b := hRun3a node_all pack_all hNodePull pack_def tag hTagInj
  have hRun3c := hRun3b src keyOwner keyCenter keyScale
  have hRun3d := hRun3c (by
    intro index roomOf pickOf slotOf u
    let r₁ := bsRoomOf R E₀ r_step slots u
    let p₁ := bsPickOf R E₀ r_step slots u
    let s₁ := bsSlotOf R E₀ r_step slots u
    have hr : r₁ = roomOf u := rfl
    have hp : HEq p₁ (pickOf u) := HEq.rfl
    have hs : s₁ = slotOf u := rfl
    have hP1 :
        (src u).source = own r₁.val ∧
        (src u).center = physicalLatticeSite (r_step : ℝ) p₁.2.val ∧
        (src u).frequency =
          ((R r₁.val).packet.original p₁.1).frequency
            (physicalLatticeSite (r_step : ℝ) p₁.2.val,
             ((R r₁.val).packet.original p₁.1).offset (physicalLatticeSite (r_step : ℝ) p₁.2.val) +
               (R r₁.val).packet.samplingRadius •
                 ((R r₁.val).packet.key p₁.1
                   (radialMomentCommonRead (R r₁.val).packet.sheet (R r₁.val).packet.arity
                     (arity r₁) (hShape r₁) (node_all ⟨r₁, p₁⟩ s₁))).val) ∧
        keyOwner (tag u.val) = own r₁.val ∧
        keyCenter (tag u.val) = physicalLatticeSite (r_step : ℝ) p₁.2.val ∧
        keyScale (tag u.val) = d ∧
        wave (tag u.val) = (d : ℝ) ^ 2 ∧
        phase (tag u.val) = rimAffineOfMat rim (src u) := by
      have hu := hSrcMatch u
      exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2⟩
    exact bs_match_transport (r₁ := r₁) (r₂ := roomOf u) (p₁ := p₁) (p₂ := pickOf u) (s₁ := s₁) (s₂ := slotOf u)
      (P := fun r p s =>
        (src u).source = own r.val ∧
        (src u).center = physicalLatticeSite (r_step : ℝ) p.2.val ∧
        (src u).frequency =
          ((R r.val).packet.original p.1).frequency
            (physicalLatticeSite (r_step : ℝ) p.2.val,
             ((R r.val).packet.original p.1).offset (physicalLatticeSite (r_step : ℝ) p.2.val) +
               (R r.val).packet.samplingRadius •
                 ((R r.val).packet.key p.1
                   (radialMomentCommonRead (R r.val).packet.sheet (R r.val).packet.arity
                     (arity r) (hShape r) (node_all ⟨r, p⟩ s))).val) ∧
        keyOwner (tag u.val) = own r.val ∧
        keyCenter (tag u.val) = physicalLatticeSite (r_step : ℝ) p.2.val ∧
        keyScale (tag u.val) = d ∧
        wave (tag u.val) = (d : ℝ) ^ 2 ∧
        phase (tag u.val) = rimAffineOfMat rim (src u))
      hr hp hs hP1)
  have hRun3 := hRun3d hRatio
  apply Exists.elim (hRun3
      B_pos hBpos0 hBposLe B_mean_hi τ hPaidPos' hPaidErr'
      (bs_le_left (congrArg (fun p : ℝ≥0 => (((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((p : ℝ) * B_pos)) (hPriceEqs.1 J_neu)) hCostMean)
      (le_of_eq ((congrArg (fun p : ℝ≥0 => (((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * (p : ℝ) * B_pos) (hPriceEqs.1 J_neu)).trans (mul_assoc _ _ _)))
      (bs_le_left (congrArg (fun p => ((countRate : ℝ) * M_mag * (packetTransitionPrice p (m_prim + 2) *
          spatialPrimaryNativePrice (m_prim + 2) M_ξ (P_prof_B + C_env (m_prim + 3) 0))) * h ^ (1 / 100 : ℝ)) (hPriceEqs.2.2.1 (m_prim + 2))) hVelAbs0)
      (bs_le_left (congrArg (fun p : ℝ => ((countRate : ℝ) * M_mag * (p * (E_str : ℝ))) * h ^ (1 / 4 : ℝ)) (hPriceEqs.2.2.2 m_prim)) hErrAbs0))
  intro W hR1; apply Exists.elim hR1; intro cover hR2; apply Exists.elim hR2; intro md hR3; apply Exists.elim hR3; intro emb hRunSp
  refine ⟨W, cover, md, emb,
    hRunSp.1, hRunSp.2.1, hRunSp.2.2.1, hRunSp.2.2.2.1, hRunSp.2.2.2.2.1, hRunSp.2.2.2.2.2.1,
    hRunSp.2.2.2.2.2.2.1, hRunSp.2.2.2.2.2.2.2.1, hRunSp.2.2.2.2.2.2.2.2.1, ?_,
    hRunSp.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro b z
    have hM1 := hRunSp.2.2.2.2.2.2.2.2.2.1 b z
    have h1 : h * (((quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) *
        ((((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((normalMeanChartPrice site J_neu : ℝ) * B_pos)) * (w : ℝ)⁻¹) ≤
        (1 : ℝ) * (h ^ ((1 : ℝ) - (0 : ℝ)) * live.δ ^ (-3 / 2 : ℝ)) :=
      bs_le_both
        ((congrArg (fun p : ℝ≥0 => h * (((quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) *
          ((((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((p : ℝ) * B_pos)) * (w : ℝ)⁻¹)) (hPriceEqs.1 J_neu)).trans
          (congrArg (fun ww => h * (((quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * ww⁻¹)) hwVal))
        (congrArg (fun dd => (1 : ℝ) * (h ^ ((1 : ℝ) - (0 : ℝ)) * dd ^ (-3 / 2 : ℝ))) hLiveδ)
        hMean1Val0
    exact (congrArg (h * ·) hM1).le.trans h1
  · intro N_att P_mom hNatt rate_target hCoeff hLoss key b z hz
    have hChEq : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N_att) N_att =
        chartAtt N_att := congrArg (fun T => returnedVelocityChartPrice T N_att) (hPriceEqs.2.1 N_att)
    have hCenvN : 0 ≤ C_env (N_att + 1) P_mom := hCenv0 (N_att + 1) hNatt P_mom
    have hUnitNN : 0 ≤ (chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ)) :=
      mul_nonneg (NNReal.coe_nonneg _)
        (mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hBg0) hCsqrt0)
            (add_nonneg (hCattPos N_att P_mom).le hCenvN))
          (add_nonneg zero_le_one (mul_nonneg (pow_nonneg (by norm_num) _) hMξPos.le)))
    have hBounds := bandSetup_att_coeff_bounds N_att (countRate : ℝ) (chartAtt N_att : ℝ)
      M_mag (C_att_tot N_att P_mom) M_ξ (rate_target.coefficient : ℝ) hUnitNN hCoeff
    exact hRunSp.2.2.2.2.2.2.2.2.2.2.2 N_att P_mom hNatt rate_target 1
      (bs_le_left (congrArg (fun p : ℝ≥0 => (countRate : ℝ) * ((p : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ)))) hChEq) hBounds.1)
      hLoss
      (bs_le_left (congrArg (fun p : ℝ≥0 => (p : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ))) hChEq) hBounds.2)
      key b z hz

end SingleBandPack


end CriticalEmbedding.Feedback.Neon2MainBandSetup
