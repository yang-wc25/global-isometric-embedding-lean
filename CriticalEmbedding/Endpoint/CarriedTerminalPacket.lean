import CriticalEmbedding.Endpoint.CompleteFramePrices
import CriticalEmbedding.Stress.ReferenceNormalSprayFourierEnergy
import CriticalEmbedding.SignedPencils.P04.RegisteredInstalledAcceleration

/-!
# The terminal packet on the transported graph splitting

The residual Fourier coefficients live in the horizontal reference normal.
Each master primitive occupies a named vertical axis of the same initial
graph. Both follow the polar maps and the pulse rotation in the actual
finite family. A donor may have the same name as a master receiver.
Their closed supports on that axis are separated by the two switch bands.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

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
  { toLinearMap := into
    norm_map' := fun z => L.norm_map z }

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
theorem realizedTerminalSplit_apply (data : Recipe M m k) (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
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

theorem terminalWeak_named (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (v : W) (i : Fin q) :
    inner ℝ (terminalWeakReader L v) (terminalNamedAxis L i) = 0 := by
  change inner ℝ (L (WithLp.toLp 2 ((0:Eu q),v)))
    (L (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin q) ℝ) i,(0:W)))) = 0
  rw [L.inner_map_map,WithLp.prod_inner_apply]
  simp

theorem terminalNamedAxis_inner (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (i j : Fin q) :
    inner ℝ (terminalNamedAxis L i) (terminalNamedAxis L j) = if i=j then 1 else 0 := by
  rw [terminalNamedAxis,terminalNamedAxis,L.inner_map_map,WithLp.prod_inner_apply]
  simpa using orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin q) ℝ).orthonormal i j

theorem terminalNamedAxis_norm (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (i : Fin q) :
    ‖terminalNamedAxis L i‖ = 1 := by
  have h := terminalNamedAxis_inner L i i
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at h
  nlinarith [norm_nonneg (terminalNamedAxis L i)]

theorem terminalNamedAxes_orthonormal {Ax : Type*} (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N)
    (axis : Ax → Fin q) (h : Injective axis) :
    Orthonormal ℝ (fun i => terminalNamedAxis L (axis i)) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  simp only [terminalNamedAxis_inner,h.eq_iff]

end Readers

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

theorem carriedMainPacket_phase (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst) (receive : Ax → Fin (m+1)) (i : Label data) :
    (carriedMainPacket T data L receive).phase i = materialPhase T data i := by
  funext x
  cases i <;> rfl

theorem carriedMainPacket_first (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst) (receive : Ax → Fin (m+1))
    (i : Label data) (x : Src) :
    fderiv ℝ ((carriedMainPacket T data L receive).phase i) x =
      fderiv ℝ (materialPhase T data i) x := by rw [carriedMainPacket_phase]

private theorem weakFix {x : Src} (Q : W x →ₗᵢ[ℝ] Dst) (v : W x) :
    Q (Q.toContinuousLinearMap.adjoint (Q v)) = Q v := by
  have h := congrArg (fun f : W x →L[ℝ] W x => f v) Q.adjoint_comp_self
  exact congrArg Q h

private theorem namedFix (U : Dst) (h : ‖U‖ = 1) :
    inner ℝ U U • U = U := by
  rw [real_inner_self_eq_norm_sq,h]
  norm_num

/-- Each position in displacement coordinates, with the common slow
material point in both the character and its actual transported column. -/
theorem carriedMainPacket_position (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst) (receive : Ax → Fin (m+1))
    (c : Src) (s : Width) (y : Src) :
    let x := c + (s:ℝ) • y
    (carriedMainPacket T data L receive).position c s y =
      (∑ j : ↥data.residual, data.residualMask j x • terminalWeakReader (L x)
        (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder (T.cosAccel j x) (T.sinAccel j x)
          (T.read (T.residualRow j) x / s))) +
      ∑ a : MasterEntry data, data.cutoff a.2.1 x •
        (Real.cos (T.read (T.masterRow (a.2.2.1,a.2.2.2)) x / s) •
          ((data.masterAmplitude * data.code a.1 a.2.2.1) • terminalNamedAxis (L x) (receive a.1))) := by
  classical
  intro x
  let p := carriedMainPacket T data L receive
  let Q := terminalWeakReader (L x)
  have angle (i : Label data) : nativePhase (p.phase i) c s y = T.read (baseRow T data i) x / (s:ℝ) := by
    rw [show p.phase i = _ from carriedMainPacket_phase T data L receive i]
    change (s:ℝ)⁻¹ * (T.read (baseRow T data i) x / 1) = _ / (s:ℝ)
    rw [div_one,div_eq_mul_inv,mul_comm]
  rw [MainPacket.position,Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [show nativePhase _ c s y = _ from angle (.inl j)]
    let θ := T.read (T.residualRow j) x / (s:ℝ)
    change data.residualMask j x • Q (Q.toContinuousLinearMap.adjoint
      (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
        (fun h => Q (T.cosAccel j x h)) (fun h => Q (T.sinAccel j x h)) θ)) = _
    have mapprim : harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
        (fun h => Q (T.cosAccel j x h)) (fun h => Q (T.sinAccel j x h)) θ =
        Q (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder (T.cosAccel j x) (T.sinAccel j x) θ) := by
      simp only [harmonicPrimitive,trigWave,map_sum,map_add,map_smul]
    rw [mapprim,weakFix]
  · apply Finset.sum_congr rfl
    intro a _
    rw [show nativePhase _ c s y = _ from angle (.inr a)]
    let U := terminalNamedAxis (L x) (receive a.1)
    let A := data.masterAmplitude * data.code a.1 a.2.2.1
    let θ := T.read (T.masterRow (a.2.2.1,a.2.2.2)) x / (s:ℝ)
    let proj := (innerSL ℝ U).smulRight U
    change data.cutoff a.2.1 x • proj (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (fun h : Fin 2 => if h=0 then -A • U else 0) (fun _ => 0) θ) = _
    have prim : harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
        (fun h : Fin 2 => if h=0 then -A • U else 0) (fun _ => 0) θ = Real.cos θ • (A • U) := by
      norm_num [harmonicPrimitive,trigWave,Fin.sum_univ_two,TerminalFourierData.harmonicOrder,smul_smul]
    have fix : proj U=U := namedFix U (terminalNamedAxis_norm _ _)
    rw [prim,map_smul,map_smul,fix]

/-- Projecting the cosine and sine acceleration slots cannot change them.
This holds even when the scalar switch vanishes and for the unused
second harmonic of each master. -/
theorem carriedMainPacket_accel_fixed (T : TerminalFourierData Reg Res Mode Src W)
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
theorem carriedMainPacket_shape (T : TerminalFourierData Reg Res Mode Src W)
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
theorem carriedMainPacket_installedAcceleration (T : TerminalFourierData Reg Res Mode Src W)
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

section CopySupports

variable {n m : ℕ} {Ev Donor Copy : Type*} [Fintype Ev] [Fintype Donor] [Fintype Copy]
local notation "Src" => Eu n

/-- Each of the three or five true names on a copy is tested, including
coincident names in different occurrences. -/
def terminalCopyRegion (plan : CopyPlan Ev Donor Copy n) (pay : Donor → Fin m)
    (sw : Fin (m+1) → Src → ℝ) (o : Ev) (g : Copy) : Set Src :=
  {x | ∀ h : Fin (plan.scheme o g).count, (2:ℝ)/3 < sw (pay ((plan.scheme o g).name h)).castSucc x}

theorem terminalCopyRegion_open (plan : CopyPlan Ev Donor Copy n) (pay : Donor → Fin m)
    (sw : Fin (m+1) → Src → ℝ) (cont : ∀ i, Continuous (sw i)) (o : Ev) (g : Copy) :
    IsOpen (terminalCopyRegion plan pay sw o g) := by
  have region : terminalCopyRegion plan pay sw o g =
      ⋂ h : Fin (plan.scheme o g).count, {x | (2:ℝ)/3 < sw (pay ((plan.scheme o g).name h)).castSucc x} := by
    ext x
    simp [terminalCopyRegion]
  rw [region]
  exact isOpen_iInter_of_finite (fun h => isOpen_lt continuous_const (cont _))

/-- The identical partition works for all later receiver sizes, signed
Fourier coefficients and carrier phases on a purchased event support.
The open-cover hypothesis is exactly the good-copy election on that
support. The primal and shifted covectors of the copy are retained. -/
theorem exists_terminal_copy_partitions (plan : CopyPlan Ev Donor Copy n)
    (pay : Donor → Fin m) (sw : Fin (m+1) → Src → ℝ)
    (S : Ev → Set Src) (closed : ∀ o, IsClosed (S o)) (U : Ev → Copy → Set Src)
    (opened : ∀ o g, IsOpen (U o g)) (good : ∀ o, S o ⊆ ⋃ g, U o g)
    (full : ∀ o g x, x ∈ U o g → ∀ h : Fin (plan.scheme o g).count,
      sw (pay ((plan.scheme o g).name h)).castSucc x = 1) :
    ∃ chi : Ev → Copy → Src → ℝ,
      (∀ o g, ContMDiff 𝓘(ℝ,Src) 𝓘(ℝ,ℝ) ∞ (chi o g)) ∧
      (∀ o x, x ∈ S o → ∑ g, chi o g x = 1) ∧
      (∀ o g, tsupport (chi o g) ⊆ U o g) ∧
      (∀ o g, tsupport (chi o g) ⊆ terminalCopyRegion plan pay sw o g) ∧
      ∀ o (f : Src → ℝ), support f ⊆ S o → ∀ x, ∑ g, chi o g x * f x = f x := by
  classical
  have each (o : Ev) : ∃ chi : SmoothPartitionOfUnity Copy 𝓘(ℝ,Src) Src (S o),
      chi.IsSubordinate (U o) :=
    SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Src) (closed o) (U o) (opened o) (good o)
  choose chi hchi using each
  refine ⟨fun o g x => chi o g x,fun o g => (chi o g).contMDiff,?_,hchi,?_,?_⟩
  · intro o x hx
    simpa only [finsum_eq_sum_of_fintype] using (chi o).sum_eq_one hx
  · intro o g x hx h
    rw [full o g x (hchi o g hx) h]
    norm_num
  · intro o f hf x
    exact Incidence.partition_decomposes_supported_coefficient (chi o) f hf x

/-- A finite signed charge can have closed support only on the closed
support of a copy paying that same name, including at the boundary.
The material switch itself need only be evaluated there. -/
theorem terminalPaid_copy_at (plan : CopyPlan Ev Donor Copy n) (pt : Src → Src) (pc : Continuous pt)
    (amplitude carrier : Ev → Src → ℝ) (j : Donor) (y : Src)
    (paid : y ∈ tsupport (plan.donor amplitude carrier pt j)) :
    ∃ e : plan.Entry, plan.payName e=j ∧ pt y ∈ tsupport (plan.partition e.1 e.2.1) := by
  classical
  let Used := {e : plan.Entry // plan.payName e=j}
  let S (e : Used) := pt ⁻¹' tsupport (plan.partition e.1.1 e.1.2.1)
  have closed : IsClosed (⋃ e : Used, S e) :=
    isClosed_iUnion_of_finite (fun e => (isClosed_tsupport _).preimage pc)
  have cover : tsupport (plan.donor amplitude carrier pt j) ⊆ ⋃ e : Used, S e := by
    apply closure_minimal _ closed
    intro z active
    by_contra outside
    apply active
    change (∑ e : plan.Entry, if plan.payName e = j then
      plan.slowCharge amplitude e (pt z) * carrier e.1 z else 0) = 0
    apply Finset.sum_eq_zero
    intro e _
    by_cases name : plan.payName e=j
    · rw [if_pos name]
      have cut : plan.partition e.1 e.2.1 (pt z)=0 := by
        by_contra nz
        apply outside
        exact Set.mem_iUnion.mpr ⟨(⟨e,name⟩ : Used),subset_tsupport _ nz⟩
      simp [CopyPlan.slowCharge,cut]
    · rw [if_neg name]
  obtain ⟨e,he⟩ := Set.mem_iUnion.mp (cover paid)
  exact ⟨e.1,e.2,he⟩

theorem terminalPaid_switch_band (plan : CopyPlan Ev Donor Copy n) (pay : Donor → Fin m)
    (sw : Fin (m+1) → Src → ℝ) (pt : Src → Src) (ptcont : Continuous pt)
    (active : ∀ o g, tsupport (plan.partition o g) ⊆ terminalCopyRegion plan pay sw o g)
    (amplitude carrier : Ev → Src → ℝ) (j : Donor) :
    tsupport (plan.donor amplitude carrier pt j) ⊆ {y | (2:ℝ)/3 < sw (pay j).castSucc (pt y)} := by
  intro y hy
  obtain ⟨e,name,he⟩ := terminalPaid_copy_at plan pt ptcont amplitude carrier j y hy
  have bound := active e.1 e.2.1 he e.2.2
  change (2:ℝ)/3 < sw (pay (plan.payName e)).castSucc (pt y) at bound
  change (2:ℝ)/3 < sw (pay j).castSucc (pt y)
  simpa only [name] using bound

private theorem native_mask_support {f : Src → ℝ} {pt : Src → Src} (pc : Continuous pt) :
    tsupport (f ∘ pt) ⊆ pt ⁻¹' tsupport f :=
  closure_minimal (fun _ hx => subset_tsupport f hx) ((isClosed_tsupport f).preimage pc)

/-- Only ordinary slots have a strength switch. The pulse uses its own
radial strength and never becomes a strength-C payer. -/
def terminalSlotSwitch {X : Type*} (chi : Fin m → X → ℝ) (i : Fin (m+1)) : X → ℝ :=
  Fin.lastCases (fun _ => 0) chi i

theorem terminalSlotSwitch_ordinary {X : Type*} (chi : Fin m → X → ℝ) (i : Fin m) :
    terminalSlotSwitch chi i.castSucc = chi i := by simp [terminalSlotSwitch]

theorem terminalSlotSwitch_pulse {X : Type*} (chi : Fin m → X → ℝ) :
    terminalSlotSwitch chi (Fin.last m) = (fun _ => 0) := by simp [terminalSlotSwitch]

end CopySupports

section ActiveWindow

variable {n N m : ℕ} {Reg Res Ord Ax Mode Site Donor Copy : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, CompleteSpace (W x)]
local notation "Src" => Eu n
local notation "Dst" => Eu N

/-- Site eligibility is the open strength-one side of the switch for
every axis on which that very site is used. -/
def terminalSiteRegion (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (receive : Ax → Fin (m+1)) (sw : Fin (m+1) → Src → ℝ) (s : Site) : Set Src :=
  {x | ∀ a : ↥data.axes, s ∈ data.sites a.1 → sw (receive a.1) x < (1:ℝ)/3}

theorem terminalSiteRegion_open (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (receive : Ax → Fin (m+1)) (sw : Fin (m+1) → Src → ℝ) (cont : ∀ i, Continuous (sw i)) (s : Site) :
    IsOpen (terminalSiteRegion data receive sw s) := by
  classical
  let used := {a : ↥data.axes // s ∈ data.sites a.1}
  have region : terminalSiteRegion data receive sw s =
      ⋂ a : used, {x | sw (receive a.1.1) x < (1:ℝ)/3} := by
    ext x
    simp only [terminalSiteRegion,Set.mem_setOf_eq,Set.mem_iInter]
    exact ⟨fun h a => h _ a.2,fun h a ha => h ⟨a,ha⟩⟩
  rw [region]
  exact isOpen_iInter_of_finite (fun a => isOpen_lt (cont _) continuous_const)

/-- The target, event phases, copy schemes, and all sites of the early
table are fixed when this window is formed. The two geometric readers,
firsts and old immersion are evaluated with the same material chart.
A payer is an actual earlier ordinary slot. -/
def carriedTerminalWindow (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m)
    (phase : Fin (m+1) → Src → ℝ) (strength : Fin (m+1) → Src → ℝ)
    (physical : Src → Dst) (w : Window Reg (Label data) Donor Copy n N N) :
    Window Reg (Label data) Donor Copy n N N :=
  {w with
    main := carriedMainPacket T data L receive
    old := nativePosition physical w.center w.scale
    receiverSize := receivingScale data (fun a x => terminalNamedAxis (L x) (receive a))
      (fun a => strength (receive a))
    receiverFirst := receivingFirst data (fun a => fderiv ℝ (phase (receive a)))
    donorPhase := fun j => phase (pay j).castSucc
    donorStrength := fun j y => strength (pay j).castSucc (w.point y)
    donorColumn := fun j y => terminalNamedAxis (L (w.point y)) (pay j).castSucc}

/-- Proof of the whole `perpendicular` field. The two supports are
closed supports in native variables. This also covers boundary points
of the signed sum, where every charged scalar may be zero. -/
theorem carriedTerminalWindow_perpendicular (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m) (phase strength : Fin (m+1) → Src → ℝ)
    (physical : Src → Dst) (w : Window Reg (Label data) Donor Copy n N N)
    (sw : Fin (m+1) → Src → ℝ)
    (sites : ∀ x ∈ w.point '' w.domain, ∀ a : MasterEntry data, x ∈ tsupport (data.cutoff a.2.1) →
      x ∈ terminalSiteRegion data receive sw a.2.1)
    (copies : ∀ x ∈ w.point '' w.domain, ∀ o g, x ∈ tsupport (w.plan.partition o g) →
      x ∈ terminalCopyRegion w.plan pay sw o g) :
    let v := carriedTerminalWindow T data L receive pay phase strength physical w
    ∀ y ∈ v.domain, ∀ i j, y ∈ tsupport (v.main.mask i ∘ v.point) → y ∈ tsupport (v.b j) →
      ∀ z, inner ℝ (v.main.transport i (v.point y) z) (v.donorColumn j y) = 0 := by
  intro v y hy i j mask paid z
  have pc : Continuous w.point := by
    change Continuous (fun z : Src => w.center + (w.scale : ℝ) • z)
    fun_prop
  cases i with
  | inl a =>
    exact terminalWeak_named (L (w.point y))
      ((terminalWeakReader (L (w.point y))).toContinuousLinearMap.adjoint z) (pay j).castSucc
  | inr a =>
    have native : w.point y ∈ tsupport (data.cutoff a.2.1) := native_mask_support pc mask
    have small : sw (receive a.1) (w.point y) < (1:ℝ)/3 :=
      sites _ ⟨y,hy,rfl⟩ a native a.1 a.2.1.2
    obtain ⟨e,name,he⟩ := terminalPaid_copy_at w.plan w.point pc
      (v.main.amplitude v.receiverSize) (fun evt => v.main.carrier evt w.center w.scale) j y paid
    have big := copies _ ⟨y,hy,rfl⟩ e.1 e.2.1 he e.2.2
    change (2:ℝ)/3 < sw (pay (w.plan.payName e)).castSucc (w.point y) at big
    rw [name] at big
    have diff : receive a.1 ≠ (pay j).castSucc := by
      intro same
      rw [same] at small
      linarith
    change inner ℝ ((inner ℝ (terminalNamedAxis (L (w.point y)) (receive a.1)) z) •
      terminalNamedAxis (L (w.point y)) (receive a.1)) (terminalNamedAxis (L (w.point y)) (pay j).castSucc) = 0
    rw [real_inner_smul_left,terminalNamedAxis_inner,if_neg diff,mul_zero]

/-- The installed `Z` is the physical main primitive, the grouped strong
normal on its true donor axes, and the tangent primitive of the original
plan, with the actual powers of the slope and strength. -/
theorem carriedTerminalWindow_displacement (T : TerminalFourierData Reg Res Mode Src W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Dst)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m) (phase strength : Fin (m+1) → Src → ℝ)
    (physical : Src → Dst) (w : Window Reg (Label data) Donor Copy n N N) (y : Src) :
    let v := carriedTerminalWindow T data L receive pay phase strength physical w
    v.Z y = w.μ • (carriedMainPacket T data L receive).position w.center w.scale y +
      (w.μ/(2*w.C)) • packetPosition Finset.univ (v.b) (fun j z => terminalNamedAxis (L (w.point z)) (pay j).castSucc) y +
      w.μ^2 • v.tangent.position w.center w.scale y := rfl

end ActiveWindow

section PhysicalFamily

variable {n d m k : ℕ} {M Res Reg Ord Ax Mode Site Donor Copy : Type*}
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Src" => Eu n
local notation "Dst" => Eu (d+(m+1))

/-- One named slot for each earlier ordinary and the actual earlier pulse.
The receiver of a pulse has its true nonconstant radial size. -/
def terminalHistoryPhase (data : Recipe M m k) (inv : Src → M) (a : Fin (m+1)) : Src → ℝ :=
  Fin.lastCases (data.pulsePhase ∘ inv) (fun i => data.phase i ∘ inv) a

def terminalHistoryStrength (data : Recipe M m k) (cols : InitialColumns M (d+(m+1)) m k)
    (pre : State M (d+(m+1))) (rp : Width) (inv : Src → M) (a : Fin (m+1)) : Src → ℝ :=
  Fin.lastCases (fun x => data.pulseAmplitude (inv x) *
    ‖pulseK data cols pre (inv x,(rp:ℝ)⁻¹ * data.pulsePhase (inv x))‖)
    (fun i => data.amplitude i ∘ inv) a

/-- Specialization to TB07's reference graph and its own ordinary
prefix, pulse, and carried weak space. The payer columns of the resulting
window are now literally the old measured axes read by that last state.
The two closure bands discharge the physical `perpendicular` condition. -/
theorem realizedGraphTerminalWindow (data : Recipe M m k)
    (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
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
    (inv : Src → M)
    (T : TerminalFourierData Reg Res Mode Src (fun x => normalSpace (I:=IM) P (inv x)))
    (four : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m)
    (w : Window Reg (Label four) Donor Copy n (d+(m+1)) (d+(m+1)))
    (sw : Fin (m+1) → Src → ℝ)
    (sites : ∀ x ∈ w.point '' w.domain, ∀ a : MasterEntry four, x ∈ tsupport (four.cutoff a.2.1) →
      x ∈ terminalSiteRegion four receive sw a.2.1)
    (copies : ∀ x ∈ w.point '' w.domain, ∀ o g, x ∈ tsupport (w.plan.partition o g) →
      x ∈ terminalCopyRegion w.plan pay sw o g) :
    let cols := actualGraphColumns data P u b δ hi door weak hw
    let st := realize (n:=n) data cols (Reference.referenceGraph u b δ) r μ rp up
    let post := st (m+1)
    let L := fun (x : Src) => realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors (inv x)
    let v := carriedTerminalWindow T four L receive pay (terminalHistoryPhase data inv)
      (terminalHistoryStrength data cols (st m) rp inv) (post.F ∘ inv) w
    v.old = nativePosition (post.F ∘ inv) w.center w.scale ∧
    (∀ j, v.donorPhase j = data.phase (pay j) ∘ inv) ∧
    (∀ j y, v.donorStrength j y = data.amplitude (pay j) (inv (w.point y))) ∧
    (∀ j y, v.donorColumn j y = post.read (cols.measured (pay j)) (inv (w.point y))) ∧
    (∀ x, terminalNamedAxis (L x) (Fin.last m) = post.read cols.spare (inv x)) ∧
    (∀ x (z : normalSpace (I:=IM) P (inv x)), terminalWeakReader (L x) z =
      post.G (inv x) (graphHorizontalReader (m+1) (horizontalPolarReader P u door (inv x)) z)) ∧
    (∀ y ∈ v.domain, ∀ i j, y ∈ tsupport (v.main.mask i ∘ v.point) → y ∈ tsupport (v.b j) →
      ∀ z, inner ℝ (v.main.transport i (v.point y) z) (v.donorColumn j y) = 0) := by
  intro cols st post L v
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · intro j
    change terminalHistoryPhase data inv (pay j).castSucc = _
    simp only [terminalHistoryPhase,Fin.lastCases_castSucc]
  · intro j y
    change terminalHistoryStrength data cols (st m) rp inv (pay j).castSucc (w.point y) = _
    simp only [terminalHistoryStrength,Fin.lastCases_castSucc,Function.comp_apply]
  · intro j y
    change realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors
      (inv (w.point y)) (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) (pay j).castSucc,0)) = _
    rw [realizedTerminalSplit_apply,map_zero,add_zero,graphVerticalReader_basis] <;> rfl
  · intro x
    change realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors
      (inv x) (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) (Fin.last m),0)) = _
    rw [realizedTerminalSplit_apply,map_zero,add_zero,graphVerticalReader_basis] <;> rfl
  · intro x z
    change realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors
      (inv x) (WithLp.toLp 2 ((0:Eu (m+1)),z)) = _
    rw [realizedTerminalSplit_apply,map_zero,zero_add]
  · exact carriedTerminalWindow_perpendicular T four L receive pay _ _ _ w sw sites copies

end PhysicalFamily

section Spray

open Stress

variable {M Pulse Res Reg Mode Ax Site Ord : Type*} {n q d N : ℕ}
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [Fintype Reg]
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Src" => Eu n

/-- The reference-normal sphere spray, the previously paid residual
energy and the physical terminal Fourier packet share the same changed
coefficients. The post-pulse weak reader can move every column only
after it has been evaluated in its original reference normal. -/
theorem carriedTerminalSpray_energy_and_reading (P : M → Eu d) (inv : Src → M) (pulse : Src → Pulse)
    (T : TerminalFourierData Reg Res Mode Src (fun x => normalSpace (I:=IM) P (inv x)))
    (four : SlowDebit.FourPartData Ord Res Ax Mode Site Src) (receive : Ax → Fin (q+1))
    (L : ∀ x, WithLp 2 (Eu (q+1) × normalSpace (I:=IM) P (inv x)) →ₗᵢ[ℝ] Eu N)
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → Eu 4 →L[ℝ] Eu d)
    (normal : ∀ y i u, A i y u ∈ normalSpace (I:=IM) P y.1)
    (radius : ∀ i x, 0 < R i (inv x,pulse x))
    (seed : ∀ i x, (∑ k : Fin 4, ‖A i (inv x,pulse x) (EuclideanSpace.single k 1)‖^2) = R i (inv x,pulse x)^2)
    (paid : ∀ i x, (1/2:ℝ) * (∑ h : Fin 2, (‖T.cosAccel i x h‖^2 + ‖T.sinAccel i x h‖^2) /
      (TerminalFourierData.harmonicOrder h : ℝ)^2) = R i (inv x,pulse x)^2) :
    let Ω := referenceNormalSprayGlobalFamily (I:=IM) P (Prod.fst : M × Pulse → M) R χ A
    ∃ hΩ : ∀ ρ y i z, Ω ρ y i z ∈ normalSpace (I:=IM) P y.1,
      ∀ ρ : Res → Eu 4 →L[ℝ] Eu d,
      let B := fun i (x : Src) => (Ω ρ (inv x,pulse x) i).codRestrict (normalSpace (I:=IM) P (inv x))
        (hΩ ρ (inv x,pulse x) i)
      let C := fun i x (h : Fin 2) => (Real.sqrt 2 * (TerminalFourierData.harmonicOrder h : ℝ)) •
        B i x (EuclideanSpace.single (![0,2] h) 1)
      let S := fun i x (h : Fin 2) => (Real.sqrt 2 * (TerminalFourierData.harmonicOrder h : ℝ)) •
        B i x (EuclideanSpace.single (![1,3] h) 1)
      let Tact := {T with cosAccel := C, sinAccel := S}
      let p := carriedMainPacket Tact four L receive
      T.PreservesEnergy C S ∧
      (∀ j : ↥four.residual, ∀ x h, (p.accel (.inl j) x).1 h = terminalWeakReader (L x) (C j x h) ∧
        (p.accel (.inl j) x).2 h = terminalWeakReader (L x) (S j x h)) ∧
      ∀ j x t, decodedFourHarmonicAcceleration ((terminalWeakReader (L x)).toContinuousLinearMap.comp (B j x)) t =
        terminalWeakReader (L x) (B j x (fourHarmonicAccelerationColumn (t : Real.Angle))) := by
  intro Ω
  obtain ⟨hΩ,decode⟩ := referenceNormalSprayGlobalFamily_decoded_acceleration_transport
    (I:=IM) P inv pulse R χ A normal (fun x => terminalWeakReader (L x))
  refine ⟨hΩ,?_⟩
  intro ρ B C S Tact p
  refine ⟨referenceNormalSprayGlobalFamily_terminalSlice_preservesEnergy
    (I:=IM) P inv pulse T R χ A radius seed paid hΩ ρ,fun _ _ _ => ⟨rfl,rfl⟩,?_⟩
  intro j x t
  exact (decode ρ x j t).2

end Spray

section MaterialSupports

variable {n m N : ℕ} {M Reg Res Ord Ax Mode Site Donor Copy : Type*}
  [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Src" => Eu n

/-- Choose actual smooth support functions on the original material.
All original buffer conditions can be included in U and V. The chosen
cutoff still preserves every finite empty core intersection. -/
theorem exists_carriedTerminal_buffers [IsManifold IM ∞ M] [T2Space M] [CompactSpace M] [Fintype Site]
    {Ev : Type*} (target : Site → Fin (m+1))
    (plan : CopyPlan Ev Donor Copy n) (pay : Donor → Fin m) (sw : Fin (m+1) → M → ℝ)
    (K U : Site → Set M) (Kc : ∀ s, IsCompact (K s)) (Uo : ∀ s, IsOpen (U s)) (KU : ∀ s, K s ⊆ U s)
    (off : ∀ s x, x∈U s → sw (target s) x=0)
    (S : Ev → Set M) (Sc : ∀ o, IsClosed (S o)) (V : Ev → Copy → Set M)
    (Vo : ∀ o g, IsOpen (V o g)) (SV : ∀ o, S o ⊆ ⋃ g, V o g)
    («on» : ∀ o g x, x ∈ V o g → ∀ h : Fin (plan.scheme o g).count,
      sw (pay ((plan.scheme o g).name h)).castSucc x=1) :
    ∃ (cut : Site → M → ℝ) (part : Ev → Copy → M → ℝ),
      (∀ s, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (cut s) ∧ (∀ x, cut s x∈Set.Icc (0:ℝ) 1) ∧
        (∀ x∈K s, cut s x=1) ∧ tsupport (cut s) ⊆ U s ∧ (K s=∅ → cut s=0)) ∧
      (∀ f : Finset Site, (⋂ s ∈ f, tsupport (cut s))=∅ ↔ (⋂ s ∈ f, K s)=∅) ∧
      (∀ s x, x ∈ tsupport (cut s) → sw (target s) x=0) ∧
      (∀ o g, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (part o g) ∧ tsupport (part o g) ⊆ V o g) ∧
      (∀ o x, x∈S o → ∑ g, part o g x=1) ∧
      ∀ o g x, x ∈ tsupport (part o g) → ∀ h : Fin (plan.scheme o g).count,
        sw (pay ((plan.scheme o g).name h)).castSucc x=1 := by
  classical
  obtain ⟨cut,hcut,pattern⟩ := Incidence.exists_smooth_site_cutoffs (I:=IM) K U Kc Uo KU
  have choosePart (o : Ev) : ∃ p : SmoothPartitionOfUnity Copy IM M (S o), p.IsSubordinate (V o) :=
    SmoothPartitionOfUnity.exists_isSubordinate IM (Sc o) (V o) (Vo o) (SV o)
  choose part hpart using choosePart
  refine ⟨cut,fun o g x => part o g x,hcut,pattern,?_,?_,?_,?_⟩
  · exact fun s x hx => off s x ((hcut s).2.2.2.1 hx)
  · exact fun o g => ⟨(part o g).contMDiff,hpart o g⟩
  · intro o x hx
    simpa only [finsum_eq_sum_of_fintype] using (part o).sum_eq_one hx
  · exact fun o g x hx h => «on» o g x (hpart o g hx) h

private theorem material_mask_support_at {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → ℝ) (g : X → Y) {x : X} (cont : ContinuousAt g x)
    (supported : x ∈ tsupport (f ∘ g)) : g x ∈ tsupport f := by
  by_contra outside
  have vanishing : f =ᶠ[𝓝 (g x)] (fun _ => (0:ℝ)) := notMem_tsupport_iff_eventuallyEq.mp outside
  exact (notMem_tsupport_iff_eventuallyEq.mpr (vanishing.comp_tendsto cont)) supported

/-- Install the previously elected cutoffs and copy partitions by direct
chart composition. The inverse chart only needs continuity at the actual
material points of the window. Every signed scalar is recomputed from
that partition by the old plan and the same Fourier packet. -/
theorem carriedTerminalWindow_material_perpendicular
    {W : Src → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [∀ x, CompleteSpace (W x)] (T : TerminalFourierData Reg Res Mode Src W)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site Src)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m) (target : Site → Fin (m+1))
    (named : ∀ a : ↥base.axes, ∀ s ∈ base.sites a.1, target s=receive a.1)
    (phase strength : Fin (m+1) → Src → ℝ) (physical : Src → Eu N)
    (w : Window Reg (Label base) Donor Copy n N N) (inv : Src → M)
    (charted : ∀ x ∈ w.point '' w.domain, ContinuousAt inv x)
    (sw : Fin (m+1) → M → ℝ) (cut : Site → M → ℝ)
    (part : MainPacket.Event (Label base) N → Copy → M → ℝ)
    (off : ∀ s x, x ∈ tsupport (cut s) → sw (target s) x=0)
    («on» : ∀ o g x, x ∈ tsupport (part o g) → ∀ h : Fin (w.plan.scheme o g).count,
      sw (pay ((w.plan.scheme o g).name h)).castSucc x=1) :
    let four := {base with cutoff := fun s => cut s ∘ inv}
    let plan := {w.plan with partition := fun o g => part o g ∘ inv}
    let v := carriedTerminalWindow T four L receive pay phase strength physical {w with plan := plan}
    ∀ y ∈ v.domain, ∀ i j, y ∈ tsupport (v.main.mask i ∘ v.point) → y ∈ tsupport (v.b j) →
      ∀ z, inner ℝ (v.main.transport i (v.point y) z) (v.donorColumn j y)=0 := by
  intro four plan v
  apply carriedTerminalWindow_perpendicular T four L receive pay phase strength physical
    {w with plan := plan} (fun i => sw i ∘ inv)
  · intro x hx a hcut b hb
    have material := material_mask_support_at (cut a.2.1) inv (charted x hx) hcut
    have zero := off a.2.1 _ material
    change sw (receive b.1) (inv x) < (1:ℝ)/3
    rw [← named b _ hb,zero]
    norm_num
  · intro x hx o g hp h
    have material := material_mask_support_at (part o g) inv (charted x hx) hp
    change (2:ℝ)/3 < sw (pay ((w.plan.scheme o g).name h)).castSucc (inv x)
    rw [«on» o g _ material h]
    norm_num

end MaterialSupports

section Registered

open SignedPencils.P04

variable {n m d k p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

def terminalOptionSlot : Option (Fin m) → Fin (m+1)
  | none => Fin.last m
  | some a => a.castSucc

/-- Construct A's entire residual input fiber from the original horizontal
normal. All vertical named axes, including the pulse spare, are tested
before the span is taken. No local frame for the weak summand is needed. -/
def graphRegisteredResidual (data : Recipe M m k) (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x ≠ 0 → weak i x ∈ normalSpace (I:=IM) P x) (x : M) :
    normalSpace (I:=IM) P x →ₗᵢ[ℝ] initialRegisteredResidual (n:=n) (Reference.referenceGraph u b δ)
      (actualGraphColumns data P u b δ hi door weak hw) x := by
  let T := actualGraphSlope u b δ hi x
  let J := horizontalPolarReader P u door x
  let L := graphSplitReader T J
  let Q := terminalWeakReader L
  let cols := actualGraphColumns data P u b δ hi door weak hw
  let S := initialRegisteredResidual (n:=n) (Reference.referenceGraph u b δ) cols x
  have vert (i : Option (Fin m)) :
      terminalNamedAxis L (terminalOptionSlot i) = initialRegisteredAxis cols i x := by
    change graphSplitReader T J (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) (terminalOptionSlot i),0)) = _
    rw [graphSplitReader_parts,map_zero,add_zero,graphVerticalReader_basis]
    cases i <;> rfl
  have mem (z : normalSpace (I:=IM) P x) : Q z ∈ S := by
    constructor
    · rw [actualGraphNormal_eq u b δ hu hb hi x]
      exact graphSplitReader_mem T J (WithLp.toLp 2 ((0:Eu (m+1)),z))
    · let test := (innerSL ℝ (Q z)).toLinearMap
      have vanishes : Submodule.span ℝ (Set.range (fun i => initialRegisteredAxis cols i x)) ≤ LinearMap.ker test := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change inner ℝ (Q z) (initialRegisteredAxis cols i x) = 0
        rw [← vert i]
        exact terminalWeak_named L z _
      apply (Submodule.mem_orthogonal _ _).mpr
      intro v hv
      have hz : inner ℝ (Q z) v = 0 := vanishes hv
      exact (real_inner_comm _ _).trans hz
  exact (Q.toLinearMap.codRestrict S mem).isometryOfInner (fun v z => Q.inner_map_map v z)

theorem graphRegisteredResidual_apply (data : Recipe M m k)
    (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x ≠ 0 → weak i x ∈ normalSpace (I:=IM) P x) (x : M)
    (z : normalSpace (I:=IM) P x) :
    (graphRegisteredResidual data P u b δ hu hb hi door weak hw x z).val =
      graphHorizontalReader (m+1) (horizontalPolarReader P u door x) z := by
  change graphSplitReader (actualGraphSlope u b δ hi x) (horizontalPolarReader P u door x)
    (WithLp.toLp 2 ((0:Eu (m+1)),z)) = _
  rw [graphSplitReader_parts,map_zero,zero_add]

/-- The `includeWeak` for the registered installed-acceleration projection
theorem gives the very weak map used by the actual four-part packet. -/
theorem realizedTerminalSplit_registeredWeak (data : Recipe M m k)
    (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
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
    let F := Reference.referenceGraph u b δ
    let cols := actualGraphColumns data P u b δ hi door weak hw
    let st := realize (n:=n) data cols F r μ rp up
    let valid := actualGraphColumns_valid data P u b δ hu hb hi door weak hw weight unit
    let carry := realize_carries data cols F r μ rp up valid doors (m+1)
    let L := realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors x
    terminalWeakReader L = (registeredWeakPlacement F cols (st (m+1)) carry x).comp
      (graphRegisteredResidual data P u b δ hu hb hi door weak hw x) ∧
    ∀ i : Option (Fin m), terminalNamedAxis L (terminalOptionSlot i) = (st (m+1)).read (initialRegisteredAxis cols i) x := by
  intro F cols st valid carry L
  constructor
  · ext z : 1
    change realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors x
      (WithLp.toLp 2 ((0:Eu (m+1)),z)) =
      (st (m+1)).G x (graphRegisteredResidual data P u b δ hu hb hi door weak hw x z).val
    rw [realizedTerminalSplit_apply,map_zero,zero_add,graphRegisteredResidual_apply]
  · intro i
    change realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors x
      (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin (m+1)) ℝ (terminalOptionSlot i)),0)) = _
    rw [realizedTerminalSplit_apply,map_zero,add_zero,graphVerticalReader_basis]
    cases i <;> rfl

/-- The pointwise radial coefficient, at its actual incoming pulse
angle. This is the unsquared norm, before any averaging or multiplication
by the pulse amplitude. The ordinary history can vary freely. -/
theorem pulseK_carried_norm (data : Recipe M m k) (cols : InitialColumns M p m k)
    (F : M → Eu p) (valid : cols.Valid (n:=n) data F) (st : State M p)
    (held : Carries (n:=n) F st) (x : M) (θ : ℝ) :
    ‖pulseK data cols st (x,θ)‖ = ‖pulseK data cols (start F) (x,θ)‖ := by
  let S := normalSpace (I:=IM) F x
  have hp : cols.spare x ∈ S := valid.spare_mem x
  have mem : pulseK data cols (start F) (x,θ) ∈ S := by
    change PulseWindowAcceleration.acceleration (cols.spare x) (fun i => data.weight i x) (fun i => cols.weak i x) θ ∈ S
    rw [← PulseRotationBudget.modelAcceleration_actual]
    apply S.add_mem hp
    apply Submodule.sum_mem
    intro j _
    apply S.add_mem (S.smul_mem _ hp)
    apply S.smul_mem
    by_cases hj : data.weight j x=0
    · simp [hj]
    · exact S.smul_mem _ (valid.weak_mem j x hj)
  rw [pulseK_from_initial data cols F st]
  exact (held.normalIsometry x).norm_map ⟨_,mem⟩

/-- Two actual earlier histories have the same pulse reading when their
initial pulse data and their angular reading agree. Different radii may
also be used, provided they read the same initial profile angle. -/
theorem pulseK_strength_history_eq (base : Recipe M m k) (cols : InitialColumns M p m k)
    (F : M → Eu p) (chi eta : Fin m → M → ℝ) (C «D» : ℝ)
    (left right : State M p) (hl : Carries (n:=n) F left) (hr : Carries (n:=n) F right)
    (vl : cols.Valid (n:=n) (strengthRecipe base chi C) F) (vr : cols.Valid (n:=n) (strengthRecipe base eta «D») F)
    (x : M) (a b : ℝ) (angle : a=b) :
    base.pulseAmplitude x * ‖pulseK (strengthRecipe base chi C) cols left (x,a)‖ =
      base.pulseAmplitude x * ‖pulseK (strengthRecipe base eta «D») cols right (x,b)‖ := by
  rw [pulseK_carried_norm _ cols F vl left hl,pulseK_carried_norm _ cols F vr right hr,angle] <;> rfl

/-- The complete gain-weighted reader on a vector transported by the
same normal isometry. The target has q coordinates even when some
of the measured or complementary components vanish. -/
theorem carriedRecipeReader {q : ℕ} {Rst : Type*} (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rst)) (data : Recipe M m k)
    (chi : Fin m → M → ℝ) (F : M → Eu p) (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
    (st : State M p) (hold : Carries (n:=n) F st) (inv : Eu n → M) (point : Eu n → Eu n)
    (accel : M → Eu p) (C : ℝ) (y : Eu n) (z : normalSpace (I:=IM) F (inv (point y))) :
    let x := inv (point y)
    let f := recipeTerminalFrame names data chi inv point (fun v => recipeCarriedAxes F seed st hold (inv (point v))) accel
    f.reader C y (st.G x z.val) = ∑ i : Fin q,
      inner ℝ ((seed x ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val) z.val •
        (f.gain C i y • (EuclideanSpace.basisFun (Fin q) ℝ) i) := by
  classical
  intro x f
  simp only [OldFrame.reader,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let a := seed x ((EuclideanSpace.basisFun (Fin q) ℝ) i)
  let b := f.gain C i y • (EuclideanSpace.basisFun (Fin q) ℝ) i
  change inner ℝ (st.G x a.val) (st.G x z.val) • b = inner ℝ a.val z.val • b
  rw [hold.inner_eq x a.val z.val a.property z.property]

/-- Projection of the computed terminal tensor on the actual master/old
rows and every weak test. The real graph supplies both inputs to the
registered acceleration theorem. -/
theorem realizedGraphTerminal_projections
    {Reg Res Mode Ord Ax Site : Type*} [Fintype Reg] (data : Recipe M m k)
    (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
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
    (inv : Eu n → M) (T : TerminalFourierData Reg Res Mode (Eu n) (fun x => normalSpace (I:=IM) P (inv x)))
    (four : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (recv : Ax → Option (Fin m))
    (c : Eu n) (s : Width) (y v w : Eu n) :
    let x := c+(s:ℝ) • y
    let F := Reference.referenceGraph u b δ
    let cols := actualGraphColumns data P u b δ hi door weak hw
    let st := realize (n:=n) data cols F r μ rp up (m+1)
    let L := fun (z : Eu n) => realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors (inv z)
    let A := packetAcceleration (carriedMainPacket T four L (terminalOptionSlot ∘ recv)) c s y v w
    (∀ i, inner ℝ (terminalNamedAxis (L x) (terminalOptionSlot i)) A =
      ∑ a : MasterEntry four, if i = recv a.1 then
        let φ := T.read (T.masterRow (a.2.2.1,a.2.2.2))
        fderiv ℝ φ x v * fderiv ℝ φ x w * four.cutoff a.2.1 x * Real.cos (φ x / (s:ℝ)) *
          (-(four.masterAmplitude*four.code a.1 a.2.2.1)) else 0) ∧
    ∀ z : initialRegisteredResidual (n:=n) F cols (inv x), inner ℝ (st.G (inv x) z.val) A =
      ∑ j : ↥four.residual,
        let φ := T.read (T.residualRow j)
        let wave := trigWave Finset.univ TerminalFourierData.harmonicOrder (T.cosAccel j x) (T.sinAccel j x)
          (fun h => (h:ℝ)*(φ x/(s:ℝ)))
        (fderiv ℝ φ x v * fderiv ℝ φ x w * four.residualMask j x) *
          inner ℝ z.val (graphHorizontalReader (m+1) (horizontalPolarReader P u door (inv x)) wave) := by
  intro x F cols st L A
  let valid := actualGraphColumns_valid data P u b δ hu hb hi door weak hw weight unit
  let carry := realize_carries data cols F r μ rp up valid doors (m+1)
  let incl := fun (t : Eu n) => graphRegisteredResidual data P u b δ hu hb hi door weak hw (inv t)
  let Q := fun (t : Eu n) => (registeredWeakPlacement F cols st carry (inv t)).comp (incl t)
  let axis := fun (a : Ax) (t : Eu n) => st.read (initialRegisteredAxis cols (recv a)) (inv t)
  have split (t : Eu n) := realizedTerminalSplit_registeredWeak data P u b δ hu hb hi door weak hw
    weight unit r μ rp up doors (inv t)
  have weakEq : (fun t => terminalWeakReader (L t))=Q := funext (fun t => (split t).1)
  have axisEq : (fun (a : Ax) (t : Eu n) => terminalNamedAxis (L t) ((terminalOptionSlot ∘ recv) a))=axis :=
    funext (fun a => funext (fun t => (split t).2 (recv a)))
  have exactA : A = installedAcceleration T four Q axis c s y v w := by
    change packetAcceleration _ _ _ _ _ _ = _
    rw [carriedMainPacket_installedAcceleration,weakEq,axisEq]
  have read := registered_installed_acceleration_projections F cols data valid st carry inv incl recv T four c s y v w
  constructor
  · intro i
    rw [exactA,(split x).2 i]
    exact read.1 i
  · intro z
    rw [exactA]
    refine (read.2 z).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    let φ := T.read (T.residualRow j)
    let wave := trigWave Finset.univ TerminalFourierData.harmonicOrder (T.cosAccel j x) (T.sinAccel j x)
      (fun h => (h:ℝ)*(φ x/(s:ℝ)))
    exact congrArg (fun t : Eu (d+(m+1)) =>
      (fderiv ℝ φ x v * fderiv ℝ φ x w * four.residualMask j x) * inner ℝ z.val t)
      (graphRegisteredResidual_apply data P u b δ hu hb hi door weak hw (inv x) wave)

end Registered

end CriticalEmbedding.Endpoint
