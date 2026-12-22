import CriticalEmbedding.Coefficients.NativeOrdinarySchurNormal
import CriticalEmbedding.Coefficients.NativeOrdinarySchurTransport
import CriticalEmbedding.Coefficients.NativeFixedValueDirectionEval
import CriticalEmbedding.Coefficients.NativeSignedMarkNeighborhood
import CriticalEmbedding.Coefficients.NativeMaterialSignedNeighborhood

/-!
# Ordinary angular coordinates under motion of a material mark

The same fixed-value direction field gives the two actual kernels.
We apply the rectangular Schur comparison on the allowed variation
plane and then read the sign through the selected compression pencil.
The angular correction fixes the full central slice.
-/

noncomputable section
set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option profiler true
set_option profiler.threshold 50
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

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

private theorem nhds_zero_of_norm_ball_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Submodule ℝ (E →L[ℝ] F)) (P : ↥K → Prop)
    (h : ∃ r : ℝ, 0 < r ∧ ∀ a : ↥K, ‖(a : E →L[ℝ] F)‖ < r → P a) :
    ∀ᶠ a in 𝓝 (0 : ↥K), P a := by
  obtain ⟨r, hr, hP⟩ := h
  refine Metric.mem_nhds_iff.mpr ⟨r, hr, fun a ha => hP a ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right] at ha
  exact ha

private theorem nhds_triple_of_norm_ball_clm {A E F C : Type*}
    [PseudoMetricSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PseudoMetricSpace C]
    (K : Submodule ℝ (E →L[ℝ] F)) (a₀ : A) (c₀ : C) (P : (A × ↥K) × C → Prop)
    (h : ∃ r : ℝ, 0 < r ∧ ∀ t : (A × ↥K) × C,
      dist t.1.1 a₀ < r → ‖(t.1.2 : E →L[ℝ] F)‖ < r → dist t.2 c₀ < r → P t) :
    ∀ᶠ t in 𝓝 ((a₀, (0 : ↥K)), c₀), P t := by
  obtain ⟨r, hr, hP⟩ := h
  refine Metric.mem_nhds_iff.mpr ⟨r, hr, fun t ht => ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
    Subtype.dist_eq, Submodule.coe_zero, dist_zero_right] at ht
  exact hP t ht.1.1 ht.1.2 ht.2

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
attribute [local instance] ordinarySpectrumOldNorm ordinarySpectrumOldSpace ordinarySpectrumOldFinite
  ordinarySpectrumStressNorm ordinarySpectrumStressSpace ordinarySpectrumStressFinite
  ordinarySpectrumSprayTorusChart ordinaryFormAddGroup

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option warn.classDefReducibility false in
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "OrdinaryPatch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.cotangentReindex
  materialRawDecode
  intrinsicTerminalSchur materialAmbientKernel

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))

local notation "ChartParam" => (Parameter × ChartSpace)
local notation:max "MarkCompression" c:arg hc:arg im:arg => AtCompression (c).1 (c).2 hc im
local notation:max "MarkTensor" c:arg hc:arg im:arg => P.nativeStressAtMark b (c).1 (c).2 hc im
local notation:max "MarkCotangent" c:arg hc:arg =>
  P.cotangentReindex (MarkAt (c).1 (c).2) (P.within_support (materialRawDecode (n := n) (c).1,(c).2) hc)
local notation:max "CmpForms" c:arg => Forms b P (MarkAt (c).1 (c).2)

/-- One local angular correction compares the actual right kernels.
It is anchored on the entire angular slice. The strict sign holds for
all original stresses with nearby coordinates in their own new kernels. -/
def MaterialKernelPatch.originalMovingOrdinaryAt
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (piv : CubicWitnessPivot Cov ℝ) (ξ : Cov) (σ : (MarkCompression c hc imm).ker) (sign : ℝ) : Prop :=
  let K := piv.read.ker
  let E₀ := CubicKernelCoordinates (MarkCompression c hc imm).ker
  let σ₀ := cubicKernelCoordinatesEquiv _ σ
  ∃ θ : ChartParam × K → K,(fun a => θ (c,a)) =ᶠ[𝓝 0] id ∧
    ∀ᶠ y : ((ChartParam × K) × E₀) in 𝓝 ((c,(0:K)),σ₀),
      ∃ h : y.1.1∈P.rawSource,
        let v := ξ+(θ y.1:Cov)
        let ref := ξ+(y.1.2:Cov)
        let mark := sprayMark ord (μ y.1.1.2)
        let Q := P.varyingStressEquiv b c.1 c.2 hc y.1.1.1 y.1.1.2 h imm
          ((cubicKernelCoordinatesEquiv _).symm y.2)
        ContDiffAt ℝ ∞ θ y.1 ∧ (fderiv ℝ (fun x => θ (y.1.1,x)) y.1.2).IsInvertible ∧
          piv.read v=1 ∧
          finrank ℝ (rightAt (CmpForms y.1.1) (MarkCompression y.1.1 h imm) v)=
            finrank ℝ (rightAt (CmpForms c) (MarkCompression c hc imm) ref) ∧
          0<sign*originalSquare (I := IM) mark.1 ((MarkCotangent y.1.1 h) v) ((MarkTensor y.1.1 h imm) Q).val

/-- Use the actual material zero-order pencil and its actual angular
normal. The full angular coordinates, the raw sphere parameter and the
material point all vary on the resulting neighborhood. -/
theorem MaterialKernelPatch.original_moving_ordinary_at_of_schur
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (piv : CubicWitnessPivot Cov ℝ) (ξ : Cov) (σ : (MarkCompression c hc imm).ker) (sign : ℝ)
    (gauge : piv.read ξ=1) (R : Submodule ℝ Cov) (inside : R≤piv.read.ker)
    (onto : Surjective (intrinsicTerminalSchur (CmpForms c) R (MarkCompression c hc imm) ξ))
    (positive : 0<sign*originalSquare (I := IM) (sprayMark ord (μ c.2)).1
      ((MarkCotangent c hc) ξ) ((MarkTensor c hc imm) σ).val) :
    P.originalMovingOrdinaryAt b c hc imm piv ξ σ sign := by
  let K := piv.read.ker
  let C₀ := MarkCompression c hc imm
  let S₀ := CubicKernelCoordinates C₀.ker
  let σ₀ : S₀ := cubicKernelCoordinatesEquiv C₀.ker σ
  let β := normedFinBasis Cov
  let γ := normedKerFinBasis (CmpForms c) C₀
  obtain ⟨F, hF_sm, hF_read, _⟩ :=
    P.fixed_value_direction_eval_scalar b width spray c.1 c.2 hc imm hf hflag hsite
      (fun i => β i) (fun r => γ r)
  have signRead (p : ChartParam) (hp : p ∈ P.rawSource) (v : Cov) (Q : (MarkCompression p hp imm).ker) :
      0 < sign * Q.val.val v v ↔
        0 < sign * originalSquare (I := IM) (sprayMark ord (μ p.2)).1 ((MarkCotangent p hp) v)
          ((MarkTensor p hp imm) Q).val := by
    let actual := MarkTensor p hp imm
    have h1 : 0 < sign * (actual.symm (actual Q)).val.val v v ↔
        0 < sign * originalSquare (I := IM) (sprayMark ord (μ p.2)).1 ((MarkCotangent p hp) v)
          ((MarkTensor p hp imm) Q).val :=
      (P.compression_pencil_reads b p.1 (MarkAt p.1 p.2) hp imm).choose_spec.2.2
        (actual Q) v sign
    have h2 : (0 < sign * Q.val.val v v) =
        (0 < sign * (actual.symm (actual Q)).val.val v v) :=
      congrArg (fun t => 0 < sign * t.val.val v v) (actual.symm_apply_apply Q).symm
    exact (iff_of_eq h2).trans h1
  have hpos : 0 < sign * σ.val.val ξ ξ := (signRead c hc ξ σ).mpr positive
  obtain ⟨angle, ⟨r₁, hr₁, hfix⟩, ⟨r₂, hr₂, hvary⟩⟩ :=
    moving_schur_chart_of_scalar (Z := ChartParam) (X := Cov) (E := Fin (n - 1) → ℝ)
      P.rawSource P.raw_submersion.1 c hc
      (fun w => CmpForms w) (fun w hw => MarkCompression w hw imm)
      β γ
      (fun w hw Q => P.varyingStressEquiv b c.1 c.2 hc w.1 w.2 hw imm Q)
      (P.varyingStressEquiv_self b c.1 c.2 hc imm)
      (fun w hw => P.varyingStressEquiv_surjective b c.1 c.2 hc w.1 w.2 hw imm)
      (fun w hw u v Q => P.varyingStressEquiv_eval_repr b c.1 c.2 hc w.1 w.2 hw imm γ u v Q)
      F hF_sm (fun w hw i j r => hF_read w.1 w.2 hw i j r)
      ξ K R inside onto σ sign hpos
  refine ⟨angle, ?_, ?_⟩
  · exact nhds_zero_of_norm_ball_clm K (fun a => angle (c, a) = a) ⟨r₁, hr₁, hfix⟩
  · refine nhds_triple_of_norm_ball_clm K c σ₀ _ ⟨r₂, hr₂, fun t h1 h2 h3 => ?_⟩
    obtain ⟨hp, hcd, hinv, hdim, hpos'⟩ := hvary t h1 h2 h3
    refine ⟨hp, hcd, hinv, ?_, hdim, (signRead t.1.1 hp _ _).mp hpos'⟩
    exact (piv.read.map_add ξ (angle t.1 : Cov)).trans
      ((congrArg (fun x => piv.read ξ + x) (angle t.1).property).trans
        ((add_zero (piv.read ξ)).trans gauge))

/-- The original interface for callers with a square pencil. -/
theorem MaterialKernelPatch.original_moving_ordinary_at
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (piv : CubicWitnessPivot Cov ℝ) (ξ : Cov) (σ : (MarkCompression c hc imm).ker) (sign : ℝ)
    (gauge : piv.read ξ=1) (R : Submodule ℝ Cov) (inside : R≤piv.read.ker)
    (square : finrank ℝ (MarkCompression c hc imm).ker=finrank ℝ Cov)
    (onto : Surjective (intrinsicTerminalSchur (CmpForms c) R (MarkCompression c hc imm) ξ))
    (positive : 0<sign*originalSquare (I := IM) (sprayMark ord (μ c.2)).1
      ((MarkCotangent c hc) ξ) ((MarkTensor c hc imm) σ).val) :
    P.originalMovingOrdinaryAt b c hc imm piv ξ σ sign := by
  exact P.original_moving_ordinary_at_of_schur b width spray c hc imm hf hflag hsite
    piv ξ σ sign gauge R inside onto positive

end MaterialPatchProofs

#print axioms MaterialKernelPatch.originalMovingOrdinaryAt
#print axioms MaterialKernelPatch.original_moving_ordinary_at_of_schur
#print axioms MaterialKernelPatch.original_moving_ordinary_at

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
