import CriticalEmbedding.Coefficients.NativeGaussianSpeedContraction
import CriticalEmbedding.Coefficients.NativeGaussianCenterDerivative
import CriticalEmbedding.Coefficients.NativeGaussianNormalRows
import CriticalEmbedding.Coefficients.NativeGaussianImageReadings
import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas

/-! Smooth structured Gaussian observations for the continued physical groups on the whole election region. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

theorem pairStructuredReading_prod {I : Type*} [Fintype I]
    (X F : Fin 2 → Matrix I (Fin 96) ℝ) :
    pairStructuredReading (X,F)=cubicStructuredReading (fun ν σ => (X ν).transpose * F σ) := by
  unfold pairStructuredReading
  symm
  apply cubicStructuredReading_physical
  have E : (fun ν σ => (X ν).transpose*F σ)=
      ![![(X 0).transpose*F 0,(X 0).transpose*F 1],![(X 1).transpose*F 0,(X 1).transpose*F 1]] := by
    funext ν σ
    fin_cases ν <;> fin_cases σ <;> rfl
  rw [E,contractionReadings_physical]

-- Assemble the four real matrices only after proving smoothness of their entries.
private def gaussianProductTables :
    (Fin 2 → Fin 2 → Fin 96 → Fin 96 → ℝ) →L[ℝ] RawPhysicalCubic :=
  LinearMap.toContinuousLinearMap {
    toFun := fun t ν σ => Matrix.of (t ν σ)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

local notation "Nrm" => normalSpace (I := IM) f

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Gamma" => Fin (n/(17*96))
local notation:max "Zmark" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

variable {q : Parameter} {a : ChartSpace} {ha : (q,a)∈P.rawSource}
  {imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)} {onto : Surjective (AtCompression q a ha imm)}
  {τ : (AtCompression q a ha imm).ker} {sign : ℝ} {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
  {F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label)
    (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (MarkAt q a)))) pivot
    (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n}
  (prog : P.RawSignedProgram b q a ha imm F)
  {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
  (coords : (x : ChartSpace) → Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))

local notation "Z" => Zmark (AtCompression q a ha imm)
local notation:max "Pair" w:arg hx:arg j:arg => P.movingGaussianMatrices b q a ha imm names basis coords (w).1.1 (w).1.2 hx
  (prog.u j w) (prog.right j w) (prog.left j w)

set_option quotPrecheck true

set_option maxHeartbeats 2400000 in
/-- Every raw real entry is a smooth scalar on the entire signed-group
chart. Its value is independent of the appointed tangent and normal bases. -/
theorem MaterialKernelPatch.RawSignedProgram.product_smooth
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (j : Gamma) (ν σ : Fin 2) (i l : Fin 96) :
    ContDiffOn ℝ ∞ (fun w : Z => if hx : w.1∈P.rawSource then
      (((Pair w hx j).1 ν).transpose * (Pair w hx j).2 σ) i l else 0) prog.region := by
  let joint (w : Z) := P.gaussianJointPacket b w.1
  let A (k : Fin 96) (w : Z) := P.gaussianLeftPrimitive b q a ha imm w.1 (prog.left j w k)
  let speed (w : Z) := P.gaussianSpeedPacket b w.1 (A i w) (A l w) (prog.right j w ν)
  let L (w : Z) := ((materialPencilRead b).flip (prog.u j w)).flip (prog.right j w σ)
  let read (w : Z) := if hx : w.1∈P.rawSource then
    (((Pair w hx j).1 ν).transpose*(Pair w hx j).2 σ) i l else 0
  have physical (w : Z) (hw : w∈prog.region) :
      ∃ hx : w.1∈P.rawSource,Surjective (AtCompression w.1.1 w.1.2 hx imm) ∧
        prog.right j w σ∈rightAt (Forms b P (MarkAt w.1.1 w.1.2)) (AtCompression w.1.1 w.1.2 hx imm) (prog.u j w) := by
    obtain ⟨hx,_,_,_,_,onto',hr,_⟩ := prog.physical w hw
    exact ⟨hx,onto',hr j σ⟩
  have smoothF := P.gaussianJointPacket_smooth b spray hf hflag hsite hinner hsol
  intro y hy
  have regionAt := prog.opened.mem_nhds hy
  obtain ⟨hx,e0,_⟩ := physical y hy
  have sj : ContDiffAt ℝ ∞ joint y := (smoothF.contDiffAt (P.raw_submersion.1.mem_nhds hx)).comp y contDiffAt_fst
  have sA (k : Fin 96) : ContDiffAt ℝ ∞ (A k) y :=
    P.gaussianLeftPrimitive_smoothAt b q a ha imm Prod.fst (fun t => prog.left j t k) y hx
      contDiffAt_fst (((prog.smooth j).2.2 k).contDiffAt regionAt)
  have su := (prog.smooth j).1.contDiffAt regionAt
  have sr (t : Fin 2) := ((prog.smooth j).2.1 t).contDiffAt regionAt
  have sL : ContDiffAt ℝ ∞ L y := by
    apply smoothAt_of_basis_evaluation
    intro Q
    exact ((materialPencilRead b Q).contDiff.contDiffAt.comp y su).clm_apply (sr σ)
  have sv : ContDiffAt ℝ ∞ speed y :=
    P.gaussianSpeedPacket_smoothAt b spray hf hflag hsite hinner Prod.fst (A i) (A l)
      (fun t => prog.right j t ν) y hx contDiffAt_fst (sA i) (sA l) (sr ν)
  refine (smooth_image_polar_reading joint L speed read y sj sL sv ?_ ?_ ?_).contDiffWithinAt
  · filter_upwards [regionAt] with w hw
    obtain ⟨hp,ep,_⟩ := physical w hw
    have rank (t : Z) (ht : t.1∈P.rawSource) (ot : Surjective (AtCompression t.1.1 t.1.2 ht imm)) :
        finrank ℝ (joint t).range = «D».beforePulse+1 + finrank ℝ (CriticalEmbedding.E r) :=
      (P.gaussianJointPacket_rank b width spray t.1 ht imm ot (gonto _)).trans
        (congrArg (fun m : ℕ => «D».beforePulse+1 + m) (basis t.1.2).toLinearEquiv.finrank_eq.symm)
    exact le_of_eq ((rank w hp ep).trans (rank y hx e0).symm)
  · filter_upwards [regionAt] with w hw
    obtain ⟨hp,ep,_⟩ := physical w hw
    exact (P.gaussianJointPacket_image b width spray w.1 hp imm ep (gonto _) (speed w)).mpr
      (P.gaussianSpeedPacket_normal b w.1 (A i w) (A l w) (prog.right j w ν))
  · filter_upwards [regionAt] with w hw
    intro Q eq
    obtain ⟨hp,ep,hr⟩ := physical w hw
    let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hp
    let co := originalStressCoordinates b (P.material_source w.1.2 hs)
    let v := μ w.1.2
    let frame := (chart_tangent_equiv (P.material_source w.1.2 hs)).choose
    let ξ := (prog.right j w ν).comp frame.toContinuousLinearMap
    let e := P.gaussianNormalRead w.1.1 w.1.2 hp names (basis w.1.2) (prog.u j w) (prog.right j w σ)
    let Y (k : Fin 96) := P.gaussianLeftTensor b q a ha imm w.1.1 w.1.2 hp (prog.left j w k)
    let position (R : Old v.1.1) := gaussianPolarTangent v.1.1 R ξ
    let velocity (R : Old v.1.1) := physicalFastCovector «D» raw z sf d ds δ C code v.1.1 R v.2
      (gaussianValueColumn (f := f) ord radius B v w.1.1) names (basis w.1.2) e
    have realize (k : Fin 96) : co.symm (A k w) = Y k :=
      (congrArg co.symm (P.gaussianLeftPrimitive_original b q a ha imm w.1 hp (prog.left j w k))).trans
        (co.symm_apply_apply (Y k))
    have trueRead : velocity (co.symm (A l w)) (position (co.symm (A i w))) = L w Q :=
      P.gaussianSpeedPacket_lift_reads b width spray hf w.1 hp imm ep (gonto (sprayMark ord v))
        names (basis w.1.2) (prog.u j w) (prog.right j w σ) (prog.right j w ν) hr (A i w) (A l w) Q eq
    rw [realize l,realize i] at trueRead
    simp only [read,dif_pos hp]
    exact (position_covector_matrix (coords w.1.2) (fun k => position (Y k))
      (fun k => velocity (Y k)) i l).trans trueRead

theorem MaterialKernelPatch.RawSignedProgram.structured_smooth
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k)) :
    ContDiffOn ℝ ∞ (P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left) prog.region := by
  apply contDiffOn_pi.mpr
  intro j
  let table (w : Z) (ν σ : Fin 2) (i l : Fin 96) : ℝ := if hx : w.1∈P.rawSource then
    (((Pair w hx j).1 ν).transpose*(Pair w hx j).2 σ) i l else 0
  have st : ContDiffOn ℝ ∞ table prog.region :=
    contDiffOn_pi.mpr fun ν => contDiffOn_pi.mpr fun σ => contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun l =>
      prog.product_smooth b P names basis coords width spray hf hflag hsite hinner hsol gonto j ν σ i l
  have assembled := gaussianProductTables.contDiff.comp_contDiffOn st
  apply (cubicStructuredReading.contDiff.comp_contDiffOn assembled).congr
  intro w hw
  obtain ⟨hx,_⟩ := prog.physical w hw
  change P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left w j =
    cubicStructuredReading (gaussianProductTables (table w))
  rw [MaterialKernelPatch.continuedGaussianTarget,dif_pos hx]
  refine (pairStructuredReading_prod (Pair w hx j).1 (Pair w hx j).2).trans ?_
  apply congrArg cubicStructuredReading
  funext ν σ
  apply Matrix.ext
  intro i l
  change _ = table w ν σ i l
  simp only [table,dif_pos hx]

end MaterialPatchProofs

#print axioms pairStructuredReading_prod
#print axioms MaterialKernelPatch.RawSignedProgram.product_smooth
#print axioms MaterialKernelPatch.RawSignedProgram.structured_smooth

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
