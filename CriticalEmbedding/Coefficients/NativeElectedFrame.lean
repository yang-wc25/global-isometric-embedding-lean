import CriticalEmbedding.Coefficients.OriginalFourierPacketColumns
import CriticalEmbedding.Coefficients.NativeFundedSeedStarts
import Mathlib.Analysis.InnerProductSpace.Adjoint
import CriticalEmbedding.Coefficients.OriginalInstalledFrameRows
import CriticalEmbedding.Coefficients.OriginalPacketRankStrata
import CriticalEmbedding.Coefficients.NativeElectedPacketRows
import CriticalEmbedding.Coefficients.NativeElectedTerminalReceipt

/-! The post-pulse normal splitting gives the full old-frame operator on
the same rotated terminal packet that was selected on the four-direction
window. Both the ordinary and horizontal slots use the elected inner
donor selector and the physical incoming pulse of the same history. -/

/- The frame is read for a given gap and chart. The column calculation
uses only the carried graph, the installed frame and the solved rows.
The separate election of payment windows remains in OriginalCompleteNormalPacket. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
open Set Function Filter Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
open Installation.PolarGap Installation.NativeAccelerationJets Installation.NativeCircleJets
open ThirdBatch07.TerminalMixedGram CriticalEmbedding.NewBatch09 CriticalEmbedding.Reference
open Installation.NativeCircleStage Installation.NativeCircleAcceleration Installation.NativeRadialTensorJets
open Convergence Convergence.Smoothing Installation.DonorGramJets
open scoped ContDiff InnerProductSpace BigOperators Classical Topology

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Width" => FiniteInstallationFamily.Scale

local instance {p : ℕ} (S : Submodule ℝ (Eu p)) : CompleteSpace S :=
  FiniteDimensional.complete ℝ S

section Splitting

variable {n d m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

/-- The graph polar gives both parts of the initial normal in one map.
The target is the normal of the actual graph, before the first corrugation. -/
def terminalGraphSeed (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (x : M) :
    WithLp 2 (Eu (m+1) × normalSpace (I:=IM) P x) →ₗᵢ[ℝ]
      normalSpace (I:=IM) (Reference.referenceGraph u b δ) x :=
  let L := graphSplitReader (actualGraphSlope u b δ hi x) (horizontalPolarReader P u door x)
  let into := L.toLinearMap.codRestrict (normalSpace (I:=IM) (Reference.referenceGraph u b δ) x)
    (fun z => by
      rw [actualGraphNormal_eq u b δ hu hb hi x]
      exact graphSplitReader_mem _ _ z)
  into.isometryOfInner (fun z t => L.inner_map_map z t)

/-- This reader uses the last state of the very recursion for which the
adjacent normal projection doors were bought. -/
def realizedTerminalSplit (data : Recipe M m k) (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x ≠ 0 → weak i x ∈ normalSpace (I:=IM) P x)
    (weight : ∀ i x, |data.weight i x|≤1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → Width) (μ : Fin m → ℝ) (rp : Width) (up : ℝ)
    (doors : let cols := actualGraphColumns data P u b δ hi door weak hw
      let st := realize (n:=n) data cols (Reference.referenceGraph u b δ) r μ rp up
      ∀ j ≤ m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F) (x : M) :
    WithLp 2 (Eu (m+1) × normalSpace (I:=IM) P x) →ₗᵢ[ℝ] Eu (d+(m+1)) :=
  let cols := actualGraphColumns data P u b δ hi door weak hw
  let valid := actualGraphColumns_valid data P u b δ hu hb hi door weak hw weight unit
  let carry := realize_carries data cols (Reference.referenceGraph u b δ) r μ rp up valid doors (m+1)
  (carry.normalIsometry x).comp (terminalGraphSeed P u b δ hu hb hi door x)

/-- Evaluation on a vertical vector and a horizontal normal uses one
post-pulse operator on the sum of the two true graph vectors. -/
private theorem realizedTerminalSplit_apply (data : Recipe M m k) (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x ≠ 0 → weak i x ∈ normalSpace (I:=IM) P x)
    (weight : ∀ i x, |data.weight i x|≤1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → Width) (μ : Fin m → ℝ) (rp : Width) (up : ℝ)
    (doors : let cols := actualGraphColumns data P u b δ hi door weak hw
      let st := realize (n:=n) data cols (Reference.referenceGraph u b δ) r μ rp up
      ∀ j ≤ m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F)
    (x : M) (a : Eu (m+1)) (v : normalSpace (I:=IM) P x) :
    let cols := actualGraphColumns data P u b δ hi door weak hw
    let st := realize (n:=n) data cols (Reference.referenceGraph u b δ) r μ rp up
    realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors x
      (WithLp.toLp 2 (a,v)) =
      (st (m+1)).G x (graphVerticalReader (actualGraphSlope u b δ hi x) a +
        graphHorizontalReader (m+1) (horizontalPolarReader P u door x) v) := rfl

end Splitting

section Readers

variable {q N : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def terminalWeakInclusion : W →ₗᵢ[ℝ] WithLp 2 (Eu q × W) :=
  let L := ((WithLp.linearEquiv 2 ℝ (Eu q × W)).symm.toLinearMap).comp (LinearMap.inr ℝ (Eu q) W)
  L.isometryOfInner (by
    intro v w
    change inner ℝ (WithLp.toLp 2 ((0:Eu q),v)) (WithLp.toLp 2 ((0:Eu q),w)) = _
    rw [WithLp.prod_inner_apply]
    simp)

def terminalWeakReader (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) : W →ₗᵢ[ℝ] Eu N :=
  L.comp terminalWeakInclusion

def terminalNamedAxis (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (i : Fin q) : Eu N :=
  L (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin q) ℝ) i,(0:W)))

private theorem terminalWeak_named (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (v : W) (i : Fin q) :
    inner ℝ (terminalWeakReader L v) (terminalNamedAxis L i) = 0 := by
  change inner ℝ (L (WithLp.toLp 2 ((0:Eu q),v)))
    (L (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin q) ℝ) i,(0:W)))) = 0
  rw [L.inner_map_map,WithLp.prod_inner_apply]
  simp

private theorem terminalNamedAxis_inner (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (i j : Fin q) :
    inner ℝ (terminalNamedAxis L i) (terminalNamedAxis L j) = if i=j then 1 else 0 := by
  rw [terminalNamedAxis,terminalNamedAxis,L.inner_map_map,WithLp.prod_inner_apply]
  simpa using orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin q) ℝ).orthonormal i j

private theorem terminalNamedAxis_norm (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (i : Fin q) :
    ‖terminalNamedAxis L i‖ = 1 := by
  have h := terminalNamedAxis_inner L i i
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at h
  nlinarith [norm_nonneg (terminalNamedAxis L i)]

end Readers

def terminalOptionSlot {m : ℕ} : Option (Fin m) → Fin (m+1)
  | none => Fin.last m
  | some a => a.castSucc

section Packet

variable {n N m : ℕ} {Reg Res Ord Ax Mode Site Donor Copy : Type*} [Fintype Reg]
  {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, CompleteSpace (W x)]
local notation "Src" => Eu n
local notation "Dst" => Eu N

/-- Fix the physical primitive labels and the transported reference fiber.
The weak operator is the projection QQ*, and a master uses the projection
onto its particular carried axis. Both operators act on the full target. -/
def carriedMainPacket (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst) (receive : Ax → Fin (m+1)) :
    MainPacket Reg (Label data) n N N :=
  packet T data (fun x => terminalWeakReader (L x)) (fun i x => terminalNamedAxis (L x) (receive i))

private theorem carriedMainPacket_phase (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst) (receive : Ax → Fin (m+1)) (i : Label data) :
    (carriedMainPacket T data L receive).phase i = materialPhase T data i := by
  funext x
  cases i <;> rfl

private theorem weakFix {x : Src} (Q : W x →ₗᵢ[ℝ] Dst) (v : W x) :
    Q (Q.toContinuousLinearMap.adjoint (Q v)) = Q v := by
  have h := congrArg (fun f : W x →L[ℝ] W x => f v) Q.adjoint_comp_self
  exact congrArg Q h

private theorem namedFix (U : Dst) (h : ‖U‖ = 1) :
    inner ℝ U U • U = U := by
  rw [real_inner_self_eq_norm_sq,h]
  norm_num

/-- Projecting the cosine and sine acceleration slots cannot change them.
This holds even when the scalar switch vanishes and for the unused
second harmonic of each master. -/
private theorem carriedMainPacket_accel_fixed (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst) (receive : Ax → Fin (m+1))
    (i : Label data) (x : Src) (h : Fin 2) :
    let p := carriedMainPacket T data L receive
    p.transport i x ((p.accel i x).1 h) = (p.accel i x).1 h ∧
      p.transport i x ((p.accel i x).2 h) = (p.accel i x).2 h := by
  intro p
  cases i with
  | inl j =>
    exact ⟨weakFix (terminalWeakReader (L x)) _,weakFix (terminalWeakReader (L x)) _⟩
  | inr a =>
    let U := terminalNamedAxis (L x) (receive a.1)
    let proj := (innerSL ℝ U).smulRight U
    let A := data.masterAmplitude * data.code a.1 a.2.2.1
    change proj (if h=0 then -A • U else 0) = _ ∧ proj 0=0
    refine ⟨?_,map_zero _⟩
    change proj (if h=0 then -A • U else 0) = (if h=0 then -A • U else 0)
    have fix : proj U=U := namedFix U (terminalNamedAxis_norm _ _)
    split_ifs <;> simp only [map_smul,map_zero,fix]

/-- The leading tensor in the H7 terminal shape uses the physical changed
Fourier slots at the native point. Each summand retains its own frequency,
mask and two evaluations of the actual material first derivative. -/
private theorem carriedMainPacket_shape (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst) (receive : Ax → Fin (m+1))
    (c : Src) (s : Width) (y v z : Src) :
    let p := carriedMainPacket T data L receive
    let x := c+(s:ℝ) • y
    packetAcceleration p c s y v z = ∑ a : Label data × Fin 2,
      let ξ := fderiv ℝ (materialPhase T data a.1) x
      let θ := (TerminalFourierData.harmonicOrder a.2 : ℝ) * nativePhase (materialPhase T data a.1) c s y
      ξ v • (ξ z • (p.mask a.1 x • primitiveCircle θ ((p.accel a.1 x).1 a.2) ((p.accel a.1 x).2 a.2))) := by
  classical
  intro p x
  simp only [packetAcceleration,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  let ξ := fderiv ℝ (p.phase a.1) x
  let θ := (TerminalFourierData.harmonicOrder a.2 : ℝ) * nativePhase (p.phase a.1) c s y
  change ξ v • (ξ z • (p.mask a.1 x • primitiveCircle θ
    (p.transport a.1 x ((p.accel a.1 x).1 a.2)) (p.transport a.1 x ((p.accel a.1 x).2 a.2)))) = _
  obtain ⟨hc,hs⟩ := carriedMainPacket_accel_fixed T data L receive a.1 x a.2
  rw [hc,hs]
  simp only [ξ,θ,p,carriedMainPacket_phase]

/-- Group the two true harmonics of every residual label and all three
site-specific master occurrences. This identifies precisely the argument
of the registered projection theorem with the native terminal shape. -/
private theorem carriedMainPacket_installedAcceleration (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst) (receive : Ax → Fin (m+1))
    (c : Src) (s : Width) (y v z : Src) :
    packetAcceleration (carriedMainPacket T data L receive) c s y v z =
      installedAcceleration T data (fun x => terminalWeakReader (L x))
        (fun a x => terminalNamedAxis (L x) (receive a)) c s y v z := by
  classical
  let x := c+(s:ℝ) • y
  let p := carriedMainPacket T data L receive
  let term (a : Label data × Fin 2) :=
    let φ := materialPhase T data a.1
    let ξ := fderiv ℝ φ x
    let θ := (TerminalFourierData.harmonicOrder a.2 : ℝ)*nativePhase φ c s y
    ξ v • (ξ z • (p.mask a.1 x • primitiveCircle θ ((p.accel a.1 x).1 a.2) ((p.accel a.1 x).2 a.2)))
  have shape : packetAcceleration p c s y v z = ∑ a, term a :=
    carriedMainPacket_shape T data L receive c s y v z
  have first (a : Label data) : materialPhase T data a = T.read (baseRow T data a) := by
    funext u
    change T.read (baseRow T data a) u / 1 = _
    rw [div_one]
  have ang (φ : Src → ℝ) : nativePhase φ c s y = φ x / (s:ℝ) := by
    change (s:ℝ)⁻¹ * φ x = _
    rw [div_eq_mul_inv,mul_comm]
  rw [shape,Fintype.sum_prod_type,Fintype.sum_sum_type]
  unfold installedAcceleration
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [trigWave,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro h _
    let Q := terminalWeakReader (L x)
    let φ := T.read (T.residualRow j)
    let ξ := fderiv ℝ φ x
    let θ := (TerminalFourierData.harmonicOrder h : ℝ)*(φ x/(s:ℝ))
    dsimp only [term]
    rw [first,ang]
    change ξ v • (ξ z • (data.residualMask j x • primitiveCircle θ
        (Q (T.cosAccel j x h)) (Q (T.sinAccel j x h)))) =
      (ξ v*ξ z*data.residualMask j x) • Q (Real.cos θ • T.cosAccel j x h + Real.sin θ • T.sinAccel j x h)
    simp only [primitiveCircle,map_add,map_smul,smul_smul,mul_assoc]
  · apply Finset.sum_congr rfl
    intro a _
    let φ := T.read (T.masterRow (a.2.2.1,a.2.2.2))
    let ξ := fderiv ℝ φ x
    let A := data.masterAmplitude*data.code a.1 a.2.2.1
    let U := terminalNamedAxis (L x) (receive a.1)
    let χ := data.cutoff a.2.1 x
    have one (h : Fin 2) : term (.inr a,h) =
        ξ v • (ξ z • (χ • primitiveCircle ((TerminalFourierData.harmonicOrder h : ℝ)*(φ x/(s:ℝ)))
          (if h=0 then -A • U else 0) 0)) := by
      dsimp only [term]
      rw [first,ang] <;> rfl
    rw [Fin.sum_univ_two,one,one]
    norm_num [TerminalFourierData.harmonicOrder,primitiveCircle,smul_smul,mul_assoc,ξ,φ,A,U,χ,x]

end Packet

end CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns

namespace CriticalEmbedding.Coefficients.NativeStress.ElectedRows
open PacketColumns

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance originalCompleteNormalPacketCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x

open Endpoint
open Installation.PolarGap Installation.NativeAccelerationJets GlobalEmbedding.NormalPolar Reference
include seed in
/-- The outer selector enters the solved phase in the original held
reading. Subtracting its own diagonal leaves the same master for any
selector. This permits paying its gain with the independent inner
selector without changing any solved phase. -/
private theorem master_difference_selectors {lo hi : ℝ} (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (s : FiniteInstallationFamily.Scale) (x : M) (pulse : M → Icc lo hi) (a : NormalCoefficientParameters n)
    (i : Fin («D».beforePulse+1)) (Q : Old x) :
    let mark : PaidMark n M lo hi := (x,angles₀ s x,pulse x)
    let diff (cut : RetainedSite n («D».beforePulse+1) → M → ℝ) :=
      let L := nativeOriginalHeldOperator «D» raw z m ρ θ d cut δ C code ε mark
      let Φ := fun u => solvedScalarFamily layout₀ cut base₀ ε u i
      L Q i - pulseDiagonal (Fin.last «D».beforePulse) (pulse x).val i *
        originalSquare (I := IM) x (mvfderiv IM Φ x) Q
    diff ds = diff σ := by
  intro mark diff
  have h₁ := original_held_packet_columns «D» raw z seed ds pulse a m ρ θ d δ C code ε s x (pulse x) i Q
  have h₂ := original_held_packet_columns «D» raw z seed σ pulse a m ρ θ d δ C code ε s x (pulse x) i Q
  dsimp only [diff]
  rw [h₁,h₂]
  simp only [add_sub_cancel_left]

include seed in
private theorem inner_gain_master {lo hi : ℝ} (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (marked : ∀ site, tsupport (d site) ⊆ interior {x | σ site x=1}) (strength : ℝ)
    (s : FiniteInstallationFamily.Scale) (x : M) (pulse : M → Icc lo hi) (a : NormalCoefficientParameters n)
    (i : Fin («D».beforePulse+1)) (Q : Old x) :
    let mark : PaidMark n M lo hi := (x,angles₀ s x,pulse x)
    let L := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let Φ := fun u => solvedScalarFamily layout₀ ds base₀ ε u i
    let h := L Q i - pulseDiagonal (Fin.last «D».beforePulse) (pulse x).val i *
      originalSquare (I := IM) x (mvfderiv IM Φ x) Q
    paidSlotGain «D» σ strength i x * h = h := by
  intro mark L Φ h
  have paid := paidSlotGain_master «D» raw z seed m ρ θ d σ ε δ C code strength
    (fun site y hy => by
      have paidAt : y ∈ {x : M | σ site x = 1} := interior_subset (marked site hy)
      exact physicalDonorWeight_on_mark σ target₀ strength site y paidAt)
    s x pulse a i Q
  have swap := master_difference_selectors «D» raw z seed m ρ θ d ds ε δ C code σ s x pulse a i Q
  change paidSlotGain «D» σ strength i x * h = h
  change h = _ at swap
  rw [swap]
  exact paid

section Complete

local notation "Rows" => Fin («D».beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (hw : ∀ i x, weight i x ≠ 0 → weak i x ∈ normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (hw₁ : ∀ i x, |weight i x| ≤ 1)
  (hunit : ∀ i x, weight i x ≠ 0 → inner ℝ (weak i x) (weak i x) = 1)

local notation "data₁" => strengthRecipe
  (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
  (fun i => donorFraction σ target₀ (Fin.castSucc i)) strength
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak hw
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak hw hw₁ hunit
variable (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
  let columns := actualGraphColumns recipe f u height h₀ hi door weak hw
  let history := realize (n := n) recipe columns (Reference.referenceGraph u height h₀) radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)
local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak hw hw₁ hunit radii slopes rp up gap
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ (Fin.castSucc i)

/-- The output label of a registered ordinary or pulse axis, in a
full output ordering which also enumerates the horizontal complement. -/
def completePaidLabel {q m : ℕ} {R : Type*} (names : Fin q ≃ Fin m ⊕ (Unit ⊕ R)) :
    Option (Fin m) → Fin q
  | some i => names.symm (.inl i)
  | none => recipePulseIndex names

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n))
    (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (same : let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    let columns := actualGraphColumns recipe f u height h₀ hi door weak hw
    recipeInitialColumns names (Reference.referenceGraph u height h₀) S columns.weak = columns)
  (horizontal : ∀ x (j : Fin ((2*n-1)-n)),
    let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
      graphSplitReader (actualGraphSlope u height h₀ hi x) (horizontalPolarReader f u door x)
        (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),
          basis x (EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ j))))

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*FiniteInstallationFamily.Recipe.pulsePhase data₁ x)
local notation "fullFrame" inv:max point:max => recipeTerminalFrame names data₁ fraction inv point
  (fun y => carried (inv (point y))) pulseVector

include same horizontal in
/-- Every column in the transported full seed equals the corresponding
column of the graph's orthogonal terminal splitting. Horizontal
columns follow exactly the same sequence of projection doors. -/
private theorem completeSeed_carried_columns (x : M) :
    (∀ h : Option (Fin «D».beforePulse), carried x ((EuclideanSpace.basisFun (Fin q) ℝ) (completePaidLabel names h)) =
      terminalNamedAxis (splitAt x) (terminalOptionSlot h)) ∧
    ∀ j : Rest, carried x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j)))) =
      terminalWeakReader (splitAt x) (basis x ((EuclideanSpace.basisFun Rest ℝ) j)) := by
  constructor
  · intro h
    rw [terminalNamedAxis,realizedTerminalSplit_apply,map_zero,add_zero,graphVerticalReader_basis]
    cases h with
    | none =>
      have h := recipeCarriedAxes_pulse names graph₀ S (graphCols).weak endState endCarry x
      rw [same] at h
      exact h
    | some j =>
      have h := recipeCarriedAxes_measured names graph₀ S (graphCols).weak endState endCarry j x
      rw [same] at h
      exact h
  · intro j
    change _ = (splitAt x) (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),
      basis x (EuclideanSpace.basisFun Rest ℝ j)))
    rw [realizedTerminalSplit_apply,map_zero,zero_add]
    have h := horizontal x j
    rw [graphSplitReader_parts,map_zero,zero_add] at h
    exact congrArg ((endState).G x) h

private theorem fullFrame_paid_coefficients (inv : Model → M) (point : Model → Model) (y : Model)
    (hs : 1 ≤ strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1) (h : Option (Fin «D».beforePulse)) :
    let F := fullFrame inv point
    let i := completePaidLabel names h
    let j := terminalOptionSlot h
    let x := inv (point y)
    F.phase i = (fun u => solvedScalarFamily layout₀ ds base₀ ε u j) ∘ inv ∧
      F.gain strength i y = paidSlotGain «D» σ strength j x ∧
      F.gain strength i y*F.modelWeight strength i y = pulseDiagonal (Fin.last «D».beforePulse) (pulse₁ x).val j := by
  intro F i j x
  cases h with
  | none =>
    have form := recipeTerminalFrame_pulse names data₁ fraction strength inv point
      (fun y => carried (inv (point y))) pulseVector y
    have gain : F.gain strength i y=1 := by
      change F.gain strength (recipePulseIndex names) y = 1
      simp [F,OldFrame.gain,recipeTerminalFrame,recipeKind,recipePulseIndex]
    refine ⟨form.2.1,?_,?_⟩
    · change F.gain strength i y = paidSlotGain «D» σ strength (Fin.last «D».beforePulse) x
      rw [paidSlotGain,if_pos rfl]
      exact gain
    · change F.gain strength (recipePulseIndex names) y*F.modelWeight strength (recipePulseIndex names) y = _
      change F.gain strength (recipePulseIndex names) y = 1 at gain
      rw [gain,form.2.2]
      change 1 * (1 * ‖pulseVector x‖) = pulseDiagonal (Fin.last «D».beforePulse) (pulse₁ x).val (Fin.last «D».beforePulse)
      simp only [one_mul,pulseDiagonal,if_pos rfl]
      <;> rfl
  | some a =>
    have form := recipeTerminalFrame_ordinary names
      (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) fraction strength inv point
      (fun y => carried (inv (point y))) pulseVector a y
    have fresh : a.castSucc ≠ Fin.last «D».beforePulse := Fin.castSucc_ne_last a
    have gain : F.gain strength i y = physicalLeftMultiplier σ target₀ strength a.castSucc x := by
      change (fullFrame inv point).gain strength (names.symm (.inl a)) y = _
      simp [OldFrame.gain,recipeTerminalFrame,recipeKind,physicalLeftMultiplier,x]
    refine ⟨form.2.1,?_,?_⟩
    · simpa only [j,terminalOptionSlot,paidSlotGain,if_neg fresh] using gain
    · have nz := (physicalLeftMultiplier_pos σ rangeσ target₀ (by linarith : 0<strength) a.castSucc x).ne'
      change F.gain strength (names.symm (.inl a)) y*F.modelWeight strength (names.symm (.inl a)) y = _
      change F.gain strength (names.symm (.inl a)) y = physicalLeftMultiplier σ target₀ strength a.castSucc x at gain
      rw [gain,form.2.2]
      change physicalLeftMultiplier σ target₀ strength a.castSucc x * (physicalLeftMultiplier σ target₀ strength a.castSucc x)⁻¹ =
        pulseDiagonal (Fin.last «D».beforePulse) (pulse₁ x).val a.castSucc
      rw [mul_inv_cancel₀ nz,pulseDiagonal,if_neg fresh]

private theorem fullFrame_horizontal_coefficients (inv : Model → M) (point : Model → Model) (y : Model) (j : Rest) :
    let F := fullFrame inv point
    let i := names.symm (.inr (.inr j))
    F.gain strength i y = 1 ∧ F.modelWeight strength i y = 0 := by
  intro F i
  have row := recipeTerminalFrame_spare names data₁ fraction strength inv point
    (fun y => carried (inv (point y))) pulseVector j y
  exact ⟨by simp [OldFrame.gain,F,i,recipeTerminalFrame,recipeKind],row.2⟩

private theorem split_weak_read {k N : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : WithLp 2 (CriticalEmbedding.E k × W) →ₗᵢ[ℝ] CriticalEmbedding.E N)
    (A : CriticalEmbedding.E N) (w v : W) (diag g : Fin k → ℝ)
    (h : A + ∑ i, diag i • terminalNamedAxis L i =
      terminalWeakReader L w + ∑ i, g i • terminalNamedAxis L i) :
    inner ℝ (terminalWeakReader L v) A = inner ℝ v w := by
  classical
  have vanish (s : Fin k → ℝ) :
      inner ℝ (terminalWeakReader L v) (∑ i, s i • terminalNamedAxis L i) = 0 := by
    simp only [inner_sum,real_inner_smul_right,terminalWeak_named,mul_zero,Finset.sum_const_zero]
  have z := congrArg (inner ℝ (terminalWeakReader L v)) h
  simpa only [inner_add_right,vanish,add_zero,(terminalWeakReader L).inner_map_map] using z

include seed same horizontal in
/-- The exact old-frame model and reader on a decomposition in the
actual post-pulse splitting. This identity applies to every choice
of the terminal Fourier columns in the same normal fibre. -/
private theorem completeFrame_reader_of_decomposition (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1)
    (marked : ∀ j, tsupport (d j) ⊆ interior {x | σ j x=1})
    (c : M) (center : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target)
    (acc : Target) (residual : Nrm ((extChartAt IM c).symm (center+(s:ℝ) • y))) :
    let inv := (extChartAt IM c).symm
    let point := fun b : Model => center+(s:ℝ) • b
    let r := point y
    let x := inv r
    let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe (I := IM) x (tangent v) (tangent w)
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
    let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark
    let solved (i : Rows) (b : M) := solvedScalarFamily layout₀ ds base₀ ε b i
    let diag (i : Rows) := pulseDiagonal (Fin.last «D».beforePulse) (pulse₁ x).val i *
      originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q
    let L := splitAt x
    let F := fullFrame inv point
    let measured := F.model strength point y v w + F.reader strength y acc
    acc + ∑ i,diag i • terminalNamedAxis L i =
      terminalWeakReader L residual + ∑ i,Γ i (tangent v) (tangent w) • terminalNamedAxis L i →
    (∀ h : Option (Fin «D».beforePulse),measured (completePaidLabel names h)=
      Γ (terminalOptionSlot h) (tangent v) (tangent w)) ∧
      ∀ j : Rest,measured (names.symm (.inr (.inr j)))=
        inner ℝ (basis x ((EuclideanSpace.basisFun Rest ℝ) j)) residual := by
  classical
  intro inv point r x hx tangent Q mark Γ solved diag L F measured decomp
  let place := terminalWeakReader L
  let axis (i : Rows) := terminalNamedAxis L i
  let g (i : Rows) := Γ i (tangent v) (tangent w)
  have axes := completeSeed_carried_columns («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ)
    (ds := ds) (ε := ε) (σ := σ) (strength := strength) (weight := weight)
    (u := u) (height := height) (h₀ := h₀) (hu := hu) (hh := hh) (hi := hi) (door := door)
    (weak := weak) (hw := hw) (hw₁ := hw₁) (hunit := hunit) (radii := radii) (slopes := slopes)
    (rp := rp) (up := up) (gap := gap) (names := names) (S := S) (basis := basis) same horizontal x
  have fixed (j : Rows) : paidSlotGain «D» σ strength j x * (g j-diag j) = g j-diag j := by
    have swap := native_original_products «D» raw hf z m ρ θ d ds δ C code ε mark (tangent v) (tangent w) j
    change _ * (Γ j (tangent v) (tangent w) - diag j) = Γ j (tangent v) (tangent w) - diag j
    rw [← swap]
    exact inner_gain_master «D» raw z seed m ρ θ d ds ε δ C code σ marked strength s x pulse₁ 0 j Q
  constructor
  · intro h
    let i := completePaidLabel names h
    let j := terminalOptionSlot h
    have coeff := fullFrame_paid_coefficients («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ)
      (ds := ds) (ε := ε) (σ := σ) (strength := strength) (weight := weight) (u := u) (height := height)
      (h₀ := h₀) (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak) (hw := hw)
      (hw₁ := hw₁) (hunit := hunit) (radii := radii) (slopes := slopes) (rp := rp) (up := up)
      (gap := gap) (names := names) (S := S) inv point y hs rangeσ h
    have smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (solved j) :=
      (ContinuousLinearMap.proj j : (Rows → ℝ) →L[ℝ] ℝ).contMDiff.comp hsolved
    have deriv (b : Model) : fderiv ℝ (F.phase i) r b = mvfderiv IM (solved j) x (tangent b) := by
      rw [coeff.1]
      exact paid_phase_read c r hy (solved j) smooth b
    have model : (F.model strength point y v w) i = diag j := by
      rw [oldFrame_model_coordinate,coeff.2.2]
      change _ * (fderiv ℝ (F.phase i) r v * fderiv ℝ (F.phase i) r w) = diag j
      rw [deriv,deriv]
      exact (congrArg (_ * ·) (originalSquare_product x (mvfderiv IM (solved j) x) (tangent v) (tangent w))).symm
    have read : (F.reader strength y acc) i = paidSlotGain «D» σ strength j x * inner ℝ (axis j) acc := by
      rw [oldFrame_reader_coordinate,coeff.2.1]
      exact congrArg (fun v : Target => paidSlotGain «D» σ strength j x * inner ℝ v acc) (axes.1 h)
    change (F.model strength point y v w) i + (F.reader strength y acc) i = g j
    rw [model,read]
    exact read_packet_slot (fun j => axis j) acc (place residual) diag g
      (fun j => paidSlotGain «D» σ strength j x) (terminalNamedAxis_inner L)
      (fun j => (real_inner_comm _ _).trans (terminalWeak_named L residual j)) decomp fixed j
  · intro j
    let i := names.symm (.inr (.inr j))
    let ξ := basis x ((EuclideanSpace.basisFun Rest ℝ) j)
    have coeff := fullFrame_horizontal_coefficients («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ)
      (θ := θ) (ds := ds) (ε := ε) (σ := σ) (strength := strength) (weight := weight) (u := u)
      (height := height) (h₀ := h₀) (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak)
      (hw := hw) (hw₁ := hw₁) (hunit := hunit) (radii := radii) (slopes := slopes) (rp := rp)
      (up := up) (gap := gap) (names := names) (S := S) inv point y j
    change (F.model strength point y v w) i+(F.reader strength y acc) i = inner ℝ ξ residual
    rw [oldFrame_model_coordinate,coeff.2,mul_zero,zero_mul,zero_add,oldFrame_reader_coordinate,coeff.1,one_mul]
    change inner ℝ (carried x ((EuclideanSpace.basisFun (Fin q) ℝ) i)) acc = inner ℝ ξ residual
    rw [axes.2 j]
    exact split_weak_read L acc residual ξ diag g decomp

/-- Assemble the original paid operator and all weak tests into the
chosen full ordering. This is a linear map on original stresses. -/
def completePacketOperator {q m r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (Γ : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) : V →ₗ[ℝ] (Fin q → ℝ) :=
  LinearMap.pi fun j => match names j with
    | .inl i => (LinearMap.proj i.castSucc).comp Γ
    | .inr (.inl _) => (LinearMap.proj (Fin.last m)).comp Γ
    | .inr (.inr i) => (innerSL ℝ (b ((EuclideanSpace.basisFun (Fin r) ℝ) i))).toLinearMap.comp R

private theorem completePacketOperator_ker {q m r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (Γ : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) :
    (completePacketOperator names b Γ R).ker = Γ.ker ⊓ R.ker := by
  exact packetStratumRows_ker names b Γ R

end Complete
end CriticalEmbedding.Coefficients.NativeStress.ElectedRows

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress NativeStress.ElectedRows

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance nativeElectedFrameCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x

open Endpoint SignedPencils.P04 CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
section Complete

local notation "Rows" => Fin («D».beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "bound₄" => (fun i x => And.right ((And.left (And.right fields)) i x))
local notation "unit₄" => And.left (And.right (And.right (And.right (And.right fields))))

local notation "data₁" => strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
  let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
  let history := realize (n := n) recipe columns (Reference.referenceGraph u height h₀) radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)
local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ (Fin.castSucc i)

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (same : let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
    recipeInitialColumns names (Reference.referenceGraph u height h₀) S columns.weak = columns)
  (horizontal : ∀ x (j : Fin ((2*n-1)-n)), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
    let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    graphSplitReader (actualGraphSlope u height h₀ hi x) (horizontalPolarReader f u door x)
        (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),
          basis x (EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ j))))

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*FiniteInstallationFamily.Recipe.pulsePhase data₁ x)
local notation "fullFrame" inv:max point:max => recipeTerminalFrame names data₁ fraction inv point
  (fun y => carried (inv (point y))) pulseVector

local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "time₁" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (pulse₁ x))
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i (Prod.fst v))
variable (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun i (v : M×ℝ) => Radii i (Prod.fst v)) baseField)
  (rotation : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "electedField" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray rotation time₁
local notation "chartFourier" chartPoint:max => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray rotation time₁ chartPoint
local notation "debit" => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength

include hu hh gap in
/-- The inner pulse of this full old-frame history pays the already
chosen material tensor's pulse term, at every material point. -/
theorem electedFrame_pulseEnergy (x : M) :
    (debit).pulseEnergy x=PulseCompanion.energy (2*Real.pi) (fun t => pulseK data₁ graphCols prior (x,t)) := by
  let carry := realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse
  exact ((pulseEnergy_from_initial data₁ graphCols graph₀ prior graphValid carry x (2*Real.pi)).trans
    (actualGraph_pulse_energy data₁ f u height h₀ hi door weak mem₄ x (2*Real.pi))).symm

set_option maxRecDepth 8192 in
include same horizontal in
/-- The named and horizontal rows of the actual old-frame model and
terminal packet are evaluated at the pulse delivered by this same
inner-donor realization. -/
theorem electedFrame_model_reader (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1)
    (marked : ∀ j, tsupport (d j) ⊆ interior {x | σ j x=1})
    (c : M) (center : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let point := fun b : Model => center+(s:ℝ) • b
    let r := point y
    let x := inv r
    let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe (I := IM) x (tangent v) (tangent w)
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
    let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark
    let P : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (electedField l x).toLinearMap
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x P mark.2.1
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun b : Model => splitAt (inv b)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let measured := F.model strength point y v w + F.reader strength y (packetAcceleration packet center s y v w)
    (∀ h : Option (Fin «D».beforePulse), measured (completePaidLabel names h) =
      Γ (terminalOptionSlot h) (tangent v) (tangent w)) ∧
      ∀ j : Rest, measured (names.symm (.inr (.inr j))) =
        inner ℝ (basis x ((EuclideanSpace.basisFun Rest ℝ) j)) (R Q) := by
  classical
  intro inv point r x hx tangent Q mark Γ P R T H L packet F measured
  let place (b : Model) := terminalWeakReader (L b)
  let axis (i : Rows) (b : Model) := terminalNamedAxis (L b) i
  let acc := packetAcceleration packet center s y v w
  let solved (i : Rows) (b : M) := solvedScalarFamily layout₀ ds base₀ ε b i
  let diag (i : Rows) := pulseDiagonal (Fin.last «D».beforePulse) (pulse₁ x).val i *
    originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q
  let g (i : Rows) := Γ i (tangent v) (tangent w)
  have decomp : acc + ∑ i, diag i • axis i r = place r (R Q) + ∑ i, g i • axis i r := by
    have read := electedAcceleration_gamma «D» raw z m ρ sf θ d ds ε δ C code seed
      ord₄ materialRad baseField spray rotation time₁ ord pulseRatio terminalRatio strength
      (fun _ => 1) (materialReferencePulseEnergy «D» raw z m ρ θ ds ε weight weak fields strength)
      hf c center s y v w hy (pulse₁ x) place axis
    change packetAcceleration (carriedMainPacket T H L id) center s y v w + _ = _
    rw [carriedMainPacket_installedAcceleration]
    exact read
  exact completeFrame_reader_of_decomposition («D» := «D») (raw := raw) (z := z) (seed := seed)
    (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (σ := σ) (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀)
    (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak) (hw := mem₄)
    (hw₁ := bound₄) (hunit := unit₄) (radii := radii) (slopes := slopes) (rp := rp) (up := up)
    (gap := gap) (names := names) (S := S) (basis := basis) (same := same) (horizontal := horizontal)
    hf hsolved hs rangeσ marked c center s y v w hy acc (R Q) decomp

set_option maxRecDepth 8192 in
include same horizontal in
/-- Contract the actual old-frame model and actual packet acceleration
on an arbitrary original stress. The complete row operator has kernel
equal to the intersection of the held kernel and the residual kernel. -/
theorem electedFrame_original_stress (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ j, Set.range (σ j) ⊆ Icc 0 1)
    (marked : ∀ j, tsupport (d j) ⊆ interior {x | σ j x=1})
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model)
    (s : FiniteInstallationFamily.Scale) (y : Model) (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let r := point y
    let x := inv r
    let hx : x ∈ (extChartAt IM c).source := (extChartAt IM c).map_target hy
    let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,angles₀ s x,pulse₁ x)
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let P : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (electedField l x).toLinearMap
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x P mark.2.1
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let full := installedFrameContraction b hx (fun v w =>
      F.model strength point y v w + F.reader strength y (packetAcceleration packet center s y v w))
    full = completePacketOperator names (basis x) G R ∧ full.ker = G.ker ⊓ R.ker := by
  intro inv point r x hx mark G P R T H L packet F full
  suffices h : full = completePacketOperator names (basis x) G R by
    exact ⟨h,by rw [h,completePacketOperator_ker]⟩
  apply installedFrameContraction_eq
  intro j k i
  have entry := electedFrame_model_reader («D» := «D») (raw := raw) (z := z) (seed := seed) (m := m)
    (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
    (σ := σ) (strength := strength) (weight := weight) (u := u) (height := height) (h₀ := h₀)
    (hu := hu) (hh := hh) (hi := hi) (door := door) (weak := weak) (fields := fields) (radii := radii) (slopes := slopes) (rp := rp) (up := up) (gap := gap)
    (names := names) (S := S) (basis := basis) (same := same) (horizontal := horizontal)
    (Radii := Radii) (baseField := baseField) (spray := spray) (rotation := rotation)
    (ord := ord) (pulseRatio := pulseRatio) (terminalRatio := terminalRatio)
    hf hsolved hs rangeσ marked c center s y (b j) (b k) hy
  have paid (i : Rows) := native_original_products «D» raw hf z m ρ θ d ds δ C code ε mark
    (materialChartBasis b hx j) (materialChartBasis b hx k) i
  obtain ⟨h,rfl⟩ := names.symm.surjective i
  rcases h with h | (⟨⟩ | h)
  · simp only [completePacketOperator,LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,
      LinearMap.proj_apply]
    exact (entry.1 (some h)).trans (paid h.castSucc).symm
  · simp only [completePacketOperator,LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,
      LinearMap.proj_apply]
    exact (entry.1 none).trans (paid (Fin.last «D».beforePulse)).symm
  · simp only [completePacketOperator,LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe,innerSL_apply_apply]
    exact entry.2 h

end Complete

#print axioms electedFrame_pulseEnergy
#print axioms electedFrame_model_reader
#print axioms electedFrame_original_stress

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
