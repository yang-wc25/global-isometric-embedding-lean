import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredWindowData

/-! Column motion on the observation ball and the final template window. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

private theorem clm_norm_sub_le_of_dist_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : _root_.Dist.dist x y ≤ a) :
    ‖x - y‖ ≤ a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.symm ▸ hxy

private theorem clm_dist_le_of_norm_sub_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : ‖x - y‖ ≤ a) :
    _root_.Dist.dist x y ≤ a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd ▸ hxy

private theorem clm_norm_sub_lt_of_mem_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : x ∈ Metric.ball y a) :
    ‖x - y‖ < a := by
  have hlt : _root_.Dist.dist x y < a := Metric.mem_ball.mp hxy
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.symm ▸ hlt

private theorem clm_mem_ball_of_norm_sub_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : ‖x - y‖ < a) :
    x ∈ Metric.ball y a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact Metric.mem_ball.mpr (hd.symm ▸ hxy)

private theorem clm_mem_ball_zero_of_norm_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E →L[ℝ] F} {a : ℝ} (hx : ‖x‖ < a) :
    x ∈ Metric.ball (0 : E →L[ℝ] F) a := by
  have hd : _root_.Dist.dist x 0 = ‖x‖ := dist_zero_right x
  exact Metric.mem_ball.mpr (hd.symm ▸ hx)

private theorem clm_norm_lt_of_mem_ball_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E →L[ℝ] F} {a : ℝ} (hx : x ∈ Metric.ball (0 : E →L[ℝ] F) a) :
    ‖x‖ < a := by
  have hlt : _root_.Dist.dist x 0 < a := Metric.mem_ball.mp hx
  have hd : _root_.Dist.dist x 0 = ‖x‖ := dist_zero_right x
  exact hd.symm ▸ hlt

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price η u)

variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
variable (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) j).F
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse + 1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
variable (J : ℕ) (charge fund cap τ : ℝ)

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f x) :=
  FiniteDimensional.complete ℝ _

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
variable {names}
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
variable (blocks : PhysicalTransferBlocks atlas)

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Nrm" => normalSpace (I := IM) f
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "αt" => (A * rt)
local notation "bCount" => «D».beforePulse
local notation "ψ" => originalPaidCopyWeight core copies
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Local" => Window (Register n)
  (physicalTerminalLabels (Hdebit ε ratios rp rt strength)) (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "State" => PhysicalIterationState (n := n) (M := M)
local notation "pull" i:arg => ((atlas.chart i).symm : Model → M)
local notation "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a / 8)
local notation "actualFrame" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇ place.smooth hh place.immersive place.door rooms names seeds width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors a (pull i) (w).point
local notation "Fout" =>
  terminalInstalledMap
    (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
      (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x)))
    (Hdebit ε ratios rp rt strength)
    (fun x => fundedTerminalWeakReader ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x)))
    (fun i x => fundedTerminalNamedAxis ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x)) i)
    (nativeFundedMaterials (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw rawSmooth ε ψ
      (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (fun x => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
        (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
          width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x))
      (fun i : Fin (bCount + 1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
      (fundedHistoryStrength «D» χ strength (fun x =>
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x).val)))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) (bCount + 1))
    terminalWidth αt strength
local notation "funded" i:arg y:arg start:arg => jetWithNativeTangentLift
  (receiptCarriedWindow
    (terminalFourierChartData
      (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (pull i))
    (terminalDebitChartData (Hdebit ε ratios rp rt strength) (pull i))
    (fun y₀ => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors ((pull i) y₀)))
    id id
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) k) j ∘ (pull i))
    (fun j => fundedHistoryStrength «D» χ strength (fun x =>
      (incomingPulseMark innerData
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s)
        (realize (n := n) innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1)
        (realize_carries innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1)
          doors bCount)
        pulseWidth x).val) j ∘ (pull i))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) (bCount + 1) ∘ (pull i))
    (withRegisteredNativeInvoice (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw ε ψ
      (pull i) (alignNativeWindow ({start with t := τ, eOld := cap} : Local) y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))) (fun _ => fund) (fun _ => pulseWidth)))


section OriginalFrozenTarget

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  (tensor : Fibre≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))



section OriginalReferenceSampling

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal

local notation "ObsOut" => CriticalEmbedding.E qFrame

local notation "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*(Recipe.pulsePhase innerData) x
local notation "terminalMark" c:arg e:arg x:arg => ((extChartAt IM c) x,angleMark e x,nominalPulseRepresentative (realPhase x))
local notation "actualAngularKernel" e:arg x:arg =>
  materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q)
    (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,
      incomingPulseMark innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s)
        (realize (n:=n) innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
        (realize_carries innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1) doors bCount) pulseWidth x)




section MeasuredNormalMean

open _root_.CriticalEmbedding.Endpoint


section FundedMeanColumns

open _root_.CriticalEmbedding.Endpoint GaussianPrimary GlobalEmbedding.Offline GlobalEmbedding.Upgrade Correction.Phase1
open scoped NNReal ENNReal

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  (j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (met : Vg ≃L[ℝ] StrongDual ℝ Vg) (eb : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (chart : «ι»→M) (i : «ι»)
variable (law : (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (support : (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}
  (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))




section FirstAnchoredMenu

variable {j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  {y:CriticalEmbedding.E n} {x:M} (hx:x∈(extChartAt 𝓘(ℝ, CriticalEmbedding.E n) (chart i)).source)
  (stamp:HeldChartMark (CriticalEmbedding.E n) (n/20)) (kernel:Set (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x))
  (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f u)

local notation "unitOn" v₁:arg => stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm v₁)
  ((originalChartTensorEquiv j₀ hx).symm v₁)=1
local notation "validLabel" l₁:arg v₁:arg => anchors.Hit l₁ N y x hx stamp kernel frames v₁
local notation "earlyLabel" => anchors.Label i true
local notation "fixedMark" l₁:arg => (anchors.frozen l₁).haarMark (registry:=book) (N:=N)
local notation "fixedSheet" l₁:arg => (anchors.frozen l₁).haarSheet (registry:=book)
local notation "fixedArity" l₁:arg => (anchors.frozen l₁).haarArity (registry:=book)


/- Pay motion of each true column on a closed observation ball using
its first spatial derivative at the purchased width. -/
/-- Compare the actual fixed Haar columns and their kernel coordinates at two points of the first room. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.vector_oscillation
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (pos:∀ v:Vg,v≠0→0<met v v) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k))
    (upper M₀ K price η δread:ℝ) (hM:0≤M₀) (hK:0≤K) (hp:0≤price) (hη:0≤η)
    (value:book.WholeHaarPrice δ₁ upper 0 M₀ angularScale) (one:book.WholeHaarPrice δ₁ upper 1 price angularScale)
    (onto:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δ₁→Surjective C)
    (read:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δread→Surjective C ∧ FullMeanReaderJetPrice met 1 K C)
    (z:Model) (hz:z∈P.window) (stress:N.stress=j₀) (my:N.metric y=met) (mz:N.metric z=met)
    (withinY:_root_.Dist.dist (N.row y,fderiv ℝ N.row y) nominal≤δ₁/2)
    (withinZ:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁/2)
    (readY:‖N.row y-nominal.1‖<δread) (readZ:‖N.row z-nominal.1‖<δread)
    (fy:‖N.frame y‖≤upper) (fz:‖N.frame z‖≤upper)
    (drow:‖N.row z-N.row y‖≤η) (djet:‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η)
    (dframe:‖N.frame z-N.frame y‖≤η) (j:Fin P.count) :
    ‖P.vector z j-P.vector y j‖≤(‖met.symm.toContinuousLinearMap‖*K)*(price+M₀)*η := by
  let l:anchors.Label i true:=(menu.index j).val
  let A:=anchors.family i true l.1
  let T:=book.template i true l.1
  obtain ⟨p,hw,eq⟩:=registered j
  let live:=anchors.matched l p hw
  let fixed:=anchors.frozen l
  let stem:=(fixed.mark,fixed.action)
  have eqn:live.nominalJetPair book=nominal:=eq
  have stemClose:_root_.Dist.dist stem (live.mark,live.action)≤δ₁:=
    (A.stem_near l.2 p hw).le.trans (by linarith only [δpos])
  have inside (u:Model) («near»:_root_.Dist.dist (N.row u,fderiv ℝ N.row u) nominal≤δ₁/2) :
      ‖N.row u-(live.nominalJetPair book).1‖≤δ₁/2 ∧
        ‖fderiv ℝ N.row u-(live.nominalJetPair book).2‖≤δ₁/2 := by
    rw [eqn]
    exact ⟨clm_norm_sub_le_of_dist_le ((le_max_left (_root_.Dist.dist (N.row u) nominal.1)
      (_root_.Dist.dist (fderiv ℝ N.row u) nominal.2)).trans «near»),
      clm_norm_sub_le_of_dist_le ((le_max_right (_root_.Dist.dist (N.row u) nominal.1)
        (_root_.Dist.dist (fderiv ℝ N.row u) nominal.2)).trans «near»)⟩
  have cy:=inside y withinY
  have cz:=inside z withinZ
  have buyer:=T.anchored_column_oscillation pos haar compact δpos δsmall A l.2 p hw angularScale
    (lt_of_lt_of_eq P.radius_pos menu.radius) menu.scale_le N y z hη hp cy.1 cz.1 cy.2 cz.2 fy fz drow djet dframe
    (fun C nearC=>onto C (by rw [←eqn]; exact nearC))
  have diff:‖live.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N stem z)-
      live.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N stem y)‖≤price*η:=by
    apply buyer
    intro C hC D₁ hD b hb
    have nearCD:_root_.Dist.dist (C,D₁) (live.nominalJetPair book)≤δ₁ :=
      max_le (clm_dist_le_of_norm_sub_le hC) (clm_dist_le_of_norm_sub_le hD)
    exact (one i true live stem stemClose C D₁ nearCD b hb).2 1 le_rfl
  let col (u:Model):=N.primaryColumn u (P.sheetLaw j) (P.mark j u)
  have identify (u:Model) (hu:u∈P.window) (hm:N.metric u=met) :
      col u=live.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N stem u):=by
    rw [show col u=(P.menu u hu).column j from (P.menu_column u hu j).symm]
    exact menu.joint_column_at_scale anchors hx stamp kernel frames j u hu stress hm
  have centerNear:_root_.Dist.dist (N.row y,fderiv ℝ N.row y) (live.nominalJetPair book)≤δ₁:=by
    rw [eqn]
    exact withinY.trans (half_le_self δpos.le)
  have basePrice:‖col y‖≤M₀:=by
    rw [identify y P.atCenter my]
    exact (value i true live stem stemClose (N.row y) (fderiv ℝ N.row y) centerNear (N.frame y) fy).1
  have moveCol:‖col z-col y‖≤price*η:=by rw [identify z hz mz,identify y P.atCenter my];exact diff
  let O:=Metric.ball nominal.1 δread
  have valid (C:Vg→L[ℝ]ObsOut) (hC:C∈O) := read C (clm_norm_sub_lt_of_mem_ball hC)
  exact normalizedMeanGraphColumn_oscillation N y z P.graph P.coordinates menu.center_projection
    menu.coordinates_norm met pos my mz O Metric.isOpen_ball (convex_ball _ _) (fun C hC=>(valid C hC).1)
    (clm_mem_ball_of_norm_sub_lt readY)
    (clm_mem_ball_of_norm_sub_lt readZ) hK hη hp hM
    (fun C hC=>(valid C hC).2) drow col basePrice moveCol

/-- The original coordinate margin persists on any specified subset of the first room
where its three measured fields have the prepaid oscillation. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.contains_of_column_motion
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper M₀ K₀ γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) γ)
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (pos:∀ v:Vg,v≠0→0<met v v) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    (Z:Set Model) (yZ:y∈Z) (inside:Z⊆P.window)
    (K₁ price η δread:ℝ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price) (hη:0≤η)
    (value:book.WholeHaarPrice δ₁ upper 0 M₀ angularScale) (one:book.WholeHaarPrice δ₁ upper 1 price angularScale)
    (onto:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δ₁→Surjective C)
    (reader:∀ C:Vg→L[ℝ]ObsOut,‖C-nominal.1‖<δread→Surjective C ∧ FullMeanReaderJetPrice met 1 K₁ C)
    (price₀:∀ z∈Z,‖metricKernelProjection met (N.row z)‖≤K₀)
    («near»:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤δ₁/2)
    (rowIn:∀ z∈Z,‖N.row z-nominal.1‖<δread) (frame:∀ z∈Z,‖N.frame z‖<upper)
    (motion:∀ z∈Z,‖N.row z-N.row y‖≤η ∧ ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖≤η ∧ ‖N.frame z-N.frame y‖≤η)
    (fits:(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*η<γ) : Z⊆W.domain := by
  have fullNear z (hz:z∈Z):_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁:=
    («near» z hz).trans_lt (half_lt_self δpos)
  apply W.contains anchors hx stamp kernel frames Z inside fullNear frame
  · intro z hz
    have raw:=menu.raw_bound_at anchors hx stamp kernel frames nominal registered upper M₀ K₀
      value z (inside hz) stress (metric (P.inDomain (inside hz))) (fullNear z hz).le (frame z hz).le (price₀ z hz)
    exact raw.trans_lt (lt_add_of_pos_right _ zero_lt_one)
  · intro z hz j
    obtain ⟨drow,djet,dframe⟩:=motion z hz
    exact (menu.vector_oscillation anchors hx stamp kernel frames nominal registered pos haar compact
      upper M₀ K₁ price η δread hM hK hp hη value one onto reader z (inside hz) stress
      (metric (P.inDomain P.atCenter)) (metric (P.inDomain (inside hz))) («near» y yZ) («near» z hz)
      (rowIn y yZ) (rowIn z hz) (frame y yZ).le (frame z hz).le drow djet dframe j).trans_lt fits

theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.closedBall_of_spatial_price
    {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper M₀ K γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K) 1)+1) γ)
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (paid:book.WholeHaarPrice δ₁ upper 0 M₀)
    (stress:N.stress=j₀) (metric:EqOn N.metric (fun _=>met) N.domain)
    (s:ℝ) (hs:0≤s) (inside:Metric.closedBall y s⊆P.window)
    («near»:∀ z∈Metric.closedBall y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (frame:∀ z∈Metric.closedBall y s,‖N.frame z‖<upper)
    (inverse:∀ z∈Metric.closedBall y s,‖metricKernelProjection met (N.row z)‖≤K)
    (w:{t:ℝ // 0<t}) (fee:ℝ)
    (cost:∀ j:Fin P.count,WeightedJetBound 1 w (Metric.closedBall y s) (fun z=>P.vector z j) fee)
    (room:s*fee<γ*(w:ℝ)) : Metric.closedBall y s⊆W.domain := by
  refine W.contains anchors hx stamp kernel frames _ inside «near» frame ?_ ?_
  · intro z hz
    have h:=menu.raw_bound_at anchors hx stamp kernel frames nominal registered upper M₀ K
      paid z (inside hz) stress (metric (P.inDomain (inside hz))) («near» z hz).le (frame z hz).le (inverse z hz)
    exact h.trans_lt (lt_add_of_pos_right _ zero_lt_one)
  · intro z hz j
    let f:=fun z=>P.vector z j
    have derivative (p:Model) (hp:p∈Metric.closedBall y s) : ‖fderiv ℝ f p‖≤fee/(w:ℝ) := by
      apply (le_div_iff₀ w.property).mpr
      simpa only [mul_comm, pow_one, norm_iteratedFDeriv_one] using (cost j).2 1 le_rfl p hp
    have diff (p:Model) (hp:p∈Metric.closedBall y s) : DifferentiableAt ℝ f p :=
      ((P.vector_smooth j).contDiffAt (P.openWindow.mem_nhds (inside hp))).differentiableAt (by simp)
    have estimate := (convex_closedBall y s).norm_image_sub_le_of_norm_fderiv_le diff derivative
      (Metric.mem_closedBall_self hs) hz
    have displacement:‖z-y‖≤s := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz
    calc
      ‖P.vector z j-P.vector y j‖≤(fee/(w:ℝ))*‖z-y‖:=estimate
      _≤(fee/(w:ℝ))*s:=mul_le_mul_of_nonneg_left displacement (div_nonneg (cost j).1 w.property.le)
      _=(s*fee)/(w:ℝ):=by ring
      _<γ:=(div_lt_iff₀ w.property).mpr room

/-- Test a prescribed observation radius against the paid spatial row,
its derivative, the frame, and the variation of the fixed Haar menu. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.closedBall_of_row_frame
    {P:MaterialHaarRoom (laws i) (bodies i) N y} {menu:anchors.HaarMenu hx stamp kernel frames P}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper M₀ K γ:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper
      (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K) 1)+1) γ)
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ u:Vg,u≠0→0<met u u) (haar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (stress:N.stress=j₀)
    (metric:EqOn N.metric (fun _=>met) N.domain)
    (s:ℝ) (hs:0≤s) (inside:Metric.closedBall y s⊆P.window)
    («near»:∀ z∈Metric.closedBall y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (frame:∀ z∈Metric.closedBall y s,‖N.frame z‖<upper)
    (w:{t:ℝ // 0<t}) (R R₁ S price:ℝ) (hK:0≤K) (hp:0≤price)
    (value:book.WholeHaarPrice δ₁ upper 0 M₀) (derivative:book.WholeHaarPrice δ₁ upper 1 price)
    (rowPaid:WeightedJetBound 1 w (Metric.closedBall y s) N.row R)
    (firstPaid:WeightedJetBound 1 w (Metric.closedBall y s) (fderiv ℝ N.row) R₁)
    (framePaid:WeightedJetBound 1 w (Metric.closedBall y s) N.frame S)
    (inverse:∀ z∈Metric.closedBall y s,FullMeanReaderJetPrice met 1 K (N.row z)) :
    let H:=max (max anchors.stemBudget (max R R₁)) S
    let vectorFee:=2*(‖met.symm.toContinuousLinearMap‖*(K*(1+2*R)))*(price*(1+2*H))
    s*vectorFee<γ*(w:ℝ) → Metric.closedBall y s⊆W.domain := by
  intro H vectorFee fits
  obtain ⟨_,columns⟩ := menu.spatial_prices_of_jet anchors hx stamp kernel frames
    nominal registered positive haar compact stress metric inside w 1 R R₁ S K price upper
    hK hp derivative «near» (fun z hz=>(frame z hz).le) rowPaid firstPaid framePaid inverse
  refine W.closedBall_of_spatial_price anchors hx stamp kernel frames registered value
    stress metric s hs inside «near» frame (fun z hz=>(inverse z hz).1) w vectorFee ?_ fits
  intro j
  simpa [vectorFee,H,Nat.factorial,add_assoc,one_add_one_eq_two] using (columns j).2

theorem OriginalTerminalTemplates.Anchors.HaarMenu.template_window
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)) (upper A B γ:ℝ)
    («near»:_root_.Dist.dist (N.row y,fderiv ℝ N.row y) nominal<δ₁)
    (frame:‖N.frame y‖<upper) (hγ:0<γ)
    (floor:∀ u:CriticalEmbedding.E n,‖u‖=1→∃ j,γ≤ inner ℝ (P.vector y j) u)
    (columns:∀ j,‖(P.menu y P.atCenter).column j‖≤A)
    (reader:‖nativeMeanGraphRead N P.graph P.coordinates y‖≤B) :
    Nonempty (menu.TemplateWindow anchors hx stamp kernel frames nominal upper (max A (max B 1)+1) (γ/2)) := by
  classical
  let slots:=menu.slots anchors hx stamp kernel frames
  let Mraw:=max A (max B 1)+1
  let shape:=fun z=>(N.row z,fderiv ℝ N.row z)
  let W₀:=P.window ∩ shape ⁻¹' Metric.ball nominal δ₁
  let W₁:=W₀∩N.frame ⁻¹' Metric.ball 0 upper
  let W₂:=W₁∩(P.templateRaw slots) ⁻¹' Metric.ball 0 Mraw
  let W:=W₂ ∩ (fun z=>P.vector z-P.vector y) ⁻¹' Metric.ball (0:Fin P.count→CriticalEmbedding.E n) (γ/2)
  have shapeC:ContinuousOn shape P.window := ((N.rowSmooth.prodMk
    (N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp))).mono P.inDomain).continuousOn
  have op₀:IsOpen W₀:=shapeC.isOpen_inter_preimage P.openWindow Metric.isOpen_ball
  have sub₀:W₀⊆P.window:=inter_subset_left
  have op₁:IsOpen W₁:=(N.frameSmooth.mono (sub₀.trans P.inDomain)).continuousOn.isOpen_inter_preimage op₀ Metric.isOpen_ball
  have sub₁:W₁⊆P.window:=inter_subset_left.trans sub₀
  have reg:=P.templateRaw_smooth slots
  have op₂:IsOpen W₂:=(reg.mono sub₁).continuousOn.isOpen_inter_preimage op₁ Metric.isOpen_ball
  have sub₂:W₂⊆P.window:=inter_subset_left.trans sub₁
  have vec:ContDiffOn ℝ ∞ P.vector W₂:=(contDiffOn_pi.mpr P.vector_smooth).mono sub₂
  have op:IsOpen W:=(vec.sub contDiffOn_const).continuousOn.isOpen_inter_preimage op₂ Metric.isOpen_ball
  have sub:W⊆P.window:=inter_subset_left.trans sub₂
  have accept (z:Model) (hz:z∈P.window) (jump:_root_.Dist.dist (shape z) nominal<δ₁)
      (fc:‖N.frame z‖<upper) (raw:‖P.templateRaw slots z‖<Mraw)
      (small:∀ j,‖P.vector z j-P.vector y j‖<γ/2) : z∈W := by
    have delta:‖P.vector z-P.vector y‖<γ/2:=(pi_norm_lt_iff (half_pos hγ)).mpr small
    exact ⟨⟨⟨⟨hz,jump⟩,clm_mem_ball_zero_of_norm_lt fc⟩,
      Metric.mem_ball_zero_iff.mpr raw⟩,
      Metric.mem_ball_zero_iff.mpr delta⟩
  have cy:y∈W:=accept y P.atCenter «near» frame
    ((P.templateRaw_bound slots y P.atCenter A B columns reader).trans_lt (by dsimp [Mraw]; linarith))
    (fun _=>by simpa only [sub_self,norm_zero] using half_pos hγ)
  have margin (z:Model) (hz:z∈W) (u:CriticalEmbedding.E n) (unit:‖u‖=1) :
      ∃ j,γ/2≤ inner ℝ (P.vector z j) u := by
    obtain ⟨j,h⟩:=floor u unit
    have dv:‖P.vector z-P.vector y‖<γ/2:=Metric.mem_ball_zero_iff.mp hz.2
    have diff:‖P.vector z j-P.vector y j‖≤γ/2:=(norm_le_pi_norm (P.vector z-P.vector y) j).trans dv.le
    have h₁:=real_inner_le_norm (P.vector y j-P.vector z j) u
    rw [inner_sub_left,unit,mul_one,norm_sub_rev] at h₁
    exact ⟨j,by linarith⟩
  refine ⟨{
    domain:=W,opened:=op,center:=cy,subset:=sub,row_near:=fun _ hz=>hz.1.1.1.2,
    frame_bound:=?_,regular:=reg.mono sub,cost:=?_,margin:=?_,«hull»:=?_,accept:=accept}⟩
  · intro z hz
    have h:‖N.frame z‖<upper:=clm_norm_lt_of_mem_ball_zero hz.1.1.2
    exact h.le
  · intro z hz
    have h:‖P.templateRaw slots z‖<Mraw:=Metric.mem_ball_zero_iff.mp hz.1.2
    exact h.le
  · intro z hz a u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    refine ⟨slots.symm j,?_⟩
    rw [(P.templateRaw_columns slots z (sub hz) a (slots.symm j)).2.1,slots.apply_symm_apply]
    exact hj
  · letI : Nonempty (Fin P.count) := ⟨⟨0,P.positiveCount⟩⟩
    intro z hz
    apply closedBall_subset_convexHull_of_finite_support
    intro u hu
    obtain ⟨j,hj⟩:=margin z hz u hu
    exact ⟨j,by rw [real_inner_comm u (P.vector z j)];exact hj⟩

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
