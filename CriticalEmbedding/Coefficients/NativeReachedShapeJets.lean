import CriticalEmbedding.Coefficients.NativeFundedWindowPosition
import CriticalEmbedding.Installation.NativePhysicalCircleShape
import CriticalEmbedding.NewBatch09.Normal.ShapeRowSynthesis

/-! # Second fundamental form and its derivatives on the reached native chart

The funded window identifies the centered installed position up to a constant.
Consequently its actual tangent plane, normal projector and projected Hessian
agree on the whole open window. Differentiating this identity includes the
change of the normal projector itself. -/

noncomputable section

open Set Filter
open scoped Topology ContDiff BigOperators InnerProductSpace

namespace CriticalEmbedding.Coefficients.ReachedShape

open Installation.NativeCircleStage

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- Centering a target translates the position by a constant. On an open
native chart all first and second derivatives, including their full linear
operators, remain equal. -/
theorem translated_first_second (F W : D → V) (offset : V) (O : Set D)
    (opened : IsOpen O) (same : EqOn F (fun y => W y-offset) O) :
    EqOn (fderiv ℝ F) (fderiv ℝ W) O ∧
      EqOn (fderiv ℝ (fderiv ℝ F)) (fderiv ℝ (fderiv ℝ W)) O := by
  have first : EqOn (fderiv ℝ F) (fderiv ℝ W) O := by
    intro y hy
    have germ := same.eventuallyEq_of_mem (opened.mem_nhds hy)
    exact germ.fderiv_eq.trans (fderiv_sub_const offset)
  exact ⟨first,fun y hy => (first.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq⟩

/-- The projection here uses the range of the differential of the map
at the evaluation point. Thus the derivative of this tensor includes the
variation of the tangent and normal spaces. -/
theorem translated_projected_jet (F W : D → V) (offset : V) (O : Set D)
    (opened : IsOpen O) (same : EqOn F (fun y => W y-offset) O) :
    (∀ y∈O, (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ.starProjection =
      (LinearMap.range (fderiv ℝ W y).toLinearMap)ᗮ.starProjection) ∧
    ∀ (v w : D), EqOn (fun y => oldProjected F y v w) (fun y => oldProjected W y v w) O ∧
      ∀ (j : ℕ) (y : D), y∈O →
        iteratedFDeriv ℝ j (fun x => oldProjected F x v w) y =
        iteratedFDeriv ℝ j (fun x => oldProjected W x v w) y := by
  obtain ⟨first,second⟩ := translated_first_second F W offset O opened same
  constructor
  · intro y hy
    rw [first hy]
  · intro v w
    have row : EqOn (fun y => oldProjected F y v w) (fun y => oldProjected W y v w) O := by
      intro y hy
      simp only [oldProjected,first hy,second hy]
    exact ⟨row,fun j y hy => ((row.eventuallyEq_of_mem (opened.mem_nhds hy)).iteratedFDeriv ℝ j).eq_of_nhds⟩

open Installation NewBatch09

/-- These are the complete tensor and the row map used by the reached
material mean chart. Both tensor slots are kept before the spatial
derivative is taken. The normal columns can vary over the chart. -/
theorem translated_normal_rows (F W : D → V) (offset : V) (O : Set D)
    (opened : IsOpen O) (same : EqOn F (fun y => W y-offset) O) (μ : ℝ) :
    EqOn (nativeSecondFormArray F) (nativeSecondFormArray W) O ∧
    EqOn (fderiv ℝ (nativeSecondFormArray F)) (fderiv ℝ (nativeSecondFormArray W)) O ∧
    ∀ (k : ℕ) (ν : Fin k → D → V),
      (∀ i, EqOn (normalizedNormalShapeRow μ F (ν i)) (normalizedNormalShapeRow μ W (ν i)) O) ∧
      EqOn (normalRowEntryMap μ F ν) (normalRowEntryMap μ W ν) O ∧
      EqOn (fderiv ℝ (normalRowEntryMap μ F ν)) (fderiv ℝ (normalRowEntryMap μ W ν)) O := by
  have proj := (translated_projected_jet F W offset O opened same).2
  have shape : EqOn (nativeSecondFormArray F) (nativeSecondFormArray W) O := by
    intro x hx
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    exact (proj v w).1 hx
  refine ⟨shape, fun y hy => (shape.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq,?_⟩
  intro k ν
  have rows (i : Fin k) : EqOn (normalizedNormalShapeRow μ F (ν i))
      (normalizedNormalShapeRow μ W (ν i)) O := by
    intro x hx
    simp only [normalizedNormalShapeRow,shape hx]
  have entries : EqOn (normalRowEntryMap μ F ν) (normalRowEntryMap μ W ν) O := by
    intro x hx
    apply ContinuousLinearMap.ext
    intro v
    simp only [normalRowEntryMap_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg (fun r => v i • r) (rows i hx)
  exact ⟨rows,entries,fun y hy => (entries.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq⟩

/-- Two actual shape germs remain equal after division, under any common
moving normal coordinate map, and on any common family of stress probes.
The coordinate derivative is taken after all of these operations. -/
theorem translated_matrix_jet {k m : ℕ} (F W : D → V) (offset : V) (O : Set D)
    (opened : IsOpen O) (same : EqOn F (fun y => W y-offset) O)
    (μ : ℝ) (b : Fin n → D) (read : D → V →L[ℝ] EuclideanSpace ℝ (Fin m))
    (stress : D → Fin k → Fin n → Fin n → ℝ) :
    let table := fun (G : D → V) (x : D) (s : Fin k) =>
      ∑ i,∑ h, (μ⁻¹*stress x s i h) • read x (oldProjected G x (b i) (b h))
    EqOn (table F) (table W) O ∧
      EqOn (fderiv ℝ (table F)) (fderiv ℝ (table W)) O := by
  intro table
  have rows := (translated_projected_jet F W offset O opened same).2
  have eq : EqOn (table F) (table W) O := by
    intro x hx
    funext s
    dsimp only [table]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ =>
      congrArg (fun v => (μ⁻¹*stress x s i h) • read x v) ((rows (b i) (b h)).1 hx)
  exact ⟨eq, fun y hy => (eq.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq⟩

end CriticalEmbedding.Coefficients.ReachedShape

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
variable (D : NativeInventory IM M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ε : ℝ) {f : M → ReferenceAmbient n}
local notation "Nrm" => normalSpace (I := IM) f

open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n (D.beforePulse+1)


open Installation.TerminalMetricBudget.InstalledPacket Convergence.Smoothing

local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Axis" => Fin (D.beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
local notation "HType" => SlowDebit.FourPartData (Fin D.beforePulse) (OldLabel n) Axis (PublicMode n) Site M
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {D raw z m ε}
variable (H : HType)
  (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M (fun x => Nrm x))
  (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (L : ∀ x : M,WithLp 2 (CriticalEmbedding.E (D.beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)
  (phase strength : Axis → M → ℝ) (pieces : Group → Fin 2 → M → ℝ) (F : M → Target)
  (e : OpenPartialHomeomorph M Model)
local notation "pay" => nativeFundedMaterials (N := criticalDim n) D H z m raw rawSmooth ε pieces T L phase strength
local notation "inv" => (e.symm : Model → M)
local notation "ChartPlan" => nativeInvoicePlan (N := criticalDim n) D z m raw inv ε pieces (terminalDebitChartData H inv)
local notation "Local" => Window (Register n) (physicalTerminalLabels H) (Fin D.beforePulse) (Fin 2)
  n (criticalDim n) (criticalDim n)
variable (baseWindow : Local) (payScale : (ChartPlan).Entry → ℝ) (payWidth : (ChartPlan).Entry → Scale)
local notation "start" => withRegisteredNativeInvoice (N := criticalDim n) D H z m raw ε pieces inv baseWindow payScale payWidth
local notation "working" => withNativeTangentLift (carriedTerminalWindow (terminalFourierChartData T inv)
  (terminalDebitChartData H inv) (fun y => L ((inv) y)) id id (fun i => phase i ∘ inv)
  (fun i => strength i ∘ inv) (F ∘ inv) start)
local notation "Qlast" => (fun x : M => terminalWeakReader (L x))
local notation "Alast" => (fun i x => terminalNamedAxis (L x) i)
local notation "endMap" s μ C => terminalInstalledMap T H Qlast Alast pay F s μ C

open Installation.NativeCircleStage NewBatch09

/-- Reached terminal shape on the original material map, including every
native derivative of the actual projected Hessian and the full differentiated
matrix of its divided readings in moving normal coordinates. -/
theorem funded_terminal_shape_jet
    (he : e∈IsManifold.maximalAtlas IM ∞ M) (U : Set Model) (opened : IsOpen U) (target : U⊆e.target)
    (hF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) F x))
    (slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ T.slow)
    (ph : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (phase i))
    (s : Scale) (μ C₀ : ℝ) (sr : baseWindow.scale=s) (mu : baseWindow.μ=μ) (co : baseWindow.C=C₀)
    (op : IsOpen baseWindow.domain) (domain : MapsTo baseWindow.point baseWindow.domain U) :
    let w := working
    let reached := nativePosition ((endMap s μ C₀) ∘ inv) w.center w.scale
    let installed := w.old+w.Z
    (∀ y∈w.domain, (LinearMap.range (fderiv ℝ reached y).toLinearMap)ᗮ.starProjection =
      (LinearMap.range (fderiv ℝ installed y).toLinearMap)ᗮ.starProjection) ∧
    (∀ v v',EqOn (fun y => oldProjected reached y v v') (fun y => oldProjected installed y v v') w.domain ∧
      ∀ (j : ℕ) (y : Model),y∈w.domain →
        iteratedFDeriv ℝ j (fun x => oldProjected reached x v v') y =
        iteratedFDeriv ℝ j (fun x => oldProjected installed x v v') y) ∧
    EqOn (nativeSecondFormArray reached) (nativeSecondFormArray installed) w.domain ∧
    EqOn (fderiv ℝ (nativeSecondFormArray reached)) (fderiv ℝ (nativeSecondFormArray installed)) w.domain ∧
    (∀ (k : ℕ) (ν : Fin k → Model → Target),
      (∀ i, EqOn (normalizedNormalShapeRow μ reached (ν i)) (normalizedNormalShapeRow μ installed (ν i)) w.domain) ∧
      EqOn (normalRowEntryMap μ reached ν) (normalRowEntryMap μ installed ν) w.domain ∧
      EqOn (fderiv ℝ (normalRowEntryMap μ reached ν)) (fderiv ℝ (normalRowEntryMap μ installed ν)) w.domain) ∧
    ∀ (k m' : ℕ) (b' : Fin n → Model) (read : Model → Target →L[ℝ] CriticalEmbedding.E m')
      (stress : Model → Fin k → Fin n → Fin n → ℝ),
      let table := fun (P : Model → Target) (x : Model) (a : Fin k) =>
        ∑ i,∑ j,(μ⁻¹*stress x a i j) • read x (oldProjected P x (b' i) (b' j))
      EqOn (table reached) (table installed) w.domain ∧
        EqOn (fderiv ℝ (table reached)) (fderiv ℝ (table installed)) w.domain := by
  intro w reached installed
  have posRead := funded_window_position (D := D) (raw := raw) (z := z) (m := m) (ε := ε)
    H T rawSmooth L phase strength pieces F e baseWindow payScale payWidth he U opened target
    hF inj slow ph s μ C₀ sr mu co op domain
  let shift := (w.scale:ℝ)⁻¹ • ((endMap s μ C₀)-F) ((inv) w.center)
  have same : EqOn reached (fun y => installed y-shift) w.domain := posRead.2.2
  have geo := ReachedShape.translated_projected_jet reached installed shift w.domain op same
  obtain ⟨shape,jet,entries⟩ := ReachedShape.translated_normal_rows reached installed shift w.domain op same μ
  refine ⟨geo.1,geo.2,shape,jet,entries,?_⟩
  intro k m' b' read stress
  exact ReachedShape.translated_matrix_jet reached installed shift w.domain op same μ b' read stress

#print axioms funded_terminal_shape_jet
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
