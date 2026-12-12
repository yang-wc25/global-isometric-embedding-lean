import CriticalEmbedding.Coefficients.OriginalProjectiveMarks
import CriticalEmbedding.Coefficients.CompactProjectiveRoots
import CriticalEmbedding.Incidence.GoodCopyPartition
import Mathlib.Analysis.InnerProductSpace.Calculus
import CriticalEmbedding.Coefficients.NativeOptionalKernelCharts
import CriticalEmbedding.Stress.ReferenceNormalSprayLeadingRows
import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import Mathlib.Geometry.Manifold.Instances.Icc
import CriticalEmbedding.Coefficients.OriginalFourierPacketColumns
import CriticalEmbedding.Coefficients.InstalledFourierSeparation
import CriticalEmbedding.Coefficients.PhysicalDonorStrength
import CriticalEmbedding.Coefficients.NativeIncomingPulseSpeed

/-! The original two harmonic pairs are evaluated at the actual incoming
pulse by the same elected global reference spray. The half-space
manifold chart is used on the normalized time interval. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "Label" => Fin (4*n)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
namespace SliceCoordinates

/- The slice is an evaluation of the raw spray, before the later existential
selection. These expressions unfold to its original held compression,
two test directions, normal column and material Fourier table. -/
section Normalization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Ordered Hilbert four-column coordinates of an ambient continuous operator. -/
abbrev columnCoordinates : (FourEnergy →L[ℝ] V) →L[ℝ] EnergyColumnSpace V :=
  (energyColumnEquiv.toLinearMap.comp LinearMap.toContinuousLinearMap.symm.toLinearMap).toContinuousLinearMap
end Normalization

local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
abbrev heldCompression (a : Arr) (k : Marks) : (Hold k).ker →L[ℝ] Nrm k.1 :=
  (originalFourierResidual «D» raw z sf ds k.1 (fun i => ((Nrm k.1).orthogonalProjectionOnto.comp
    (energyColumnOperator (a i))).toLinearMap) k.2.1).toContinuousLinearMap.comp (Hold k).ker.subtypeL

abbrev sprayLabel (n : ℕ) : Fin (4*n) ≃ OldLine n :=
  (finCongr (show 4*n=2*n+2*n from Nat.add_mul 2 2 n)).trans finSumFinEquiv.symm

abbrev sprayPulse (lo hi : ℝ) (ord : lo≤hi) (t : Pulse) : Icc lo hi :=
  ⟨lo+(hi-lo)*(t:ℝ),by
    have a := mul_nonneg (sub_nonneg.mpr ord) t.property.1
    have b := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr ord)
    constructor <;> linarith⟩

local notation "UnitMark" => UnitSlow × (Fin (n/20) → Real.Angle)

abbrev sprayMark (ord : lo≤hi) (v : UnitMark) : Marks := (v.1.1,v.2,sprayPulse lo hi ord v.1.2)
end SliceCoordinates
open SliceCoordinates

local notation "ℓ" => sprayLabel n
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

variable (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
namespace SliceCoordinates

local notation "UnitMark" => UnitSlow × (Fin (n/20) → Real.Angle)
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "wk" => heldCompression «D» raw z m ρ sf θ d ds ε δ C code (f:=f)

abbrev sprayTwoReads (v : UnitMark) (i : Label) : Fin 2 → FourEnergy :=
  ![integerEnergyValue z.oldRows v.2 (ℓ i),
    accelerationEnergyCoordinates (fourHarmonicVelocity (markedIntegerAngle (z.oldRows (ℓ i)) v.2))]

/-- The whole raw ball, expressed with the elected old labels and
the original weak operator on the original held kernel. -/
abbrev NativePhysicalSprayAt (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) : Prop :=
    let Ω := Ωat B radius ord
    ∃ hnΩ : ∀ q y i t,Ω q y i t∈Nrm y.1,
      let «G» := fun (v : UnitMark) (q : Raw) i j =>
        (Ω q v.1 i).codRestrict (Nrm v.1.1) (hnΩ q v.1 i) (sprayTwoReads z v i j)
      ContMDiff (𝓘(ℝ,Raw).prod UnitModel) 𝓘(ℝ,Raw) ∞ (fun t : Raw×UnitSlow => Ω t.1 t.2) ∧
      (∀ y i,Ω 0 y i= (Coeffs B ord) i y) ∧
      (∀ q y i,seedColumnEnergy (Ω q y i)= (Rads radius ord) i y ^ 2) ∧
      ∃ a : ℝ,0<a ∧ ∀ q∈Metric.ball (0:Raw) a,∀ v : UnitMark,
        (∀ i,3≤Module.finrank ℝ ((Ω q v.1 i).codRestrict (Nrm v.1.1) (hnΩ q v.1 i)).toLinearMap.range) ∧
        Surjective (wk (fun i => columnCoordinates (Ω q v.1 ((sprayLabel n).symm i))) (sprayMark ord v)) ∧
        HasFDerivAt («G» v) (fderiv ℝ («G» v) q) q ∧ Surjective (fderiv ℝ («G» v) q)

/-- Only these identities of the physical columns are needed for the
installation histories.  The held rank and derivative conditions of
`NativePhysicalSprayAt` remain part of the separate election. -/
abbrev HistorySprayAt
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    {Nmin : Fin 2 → ℕ} (_raw : «D».Inputs → M → ℝ) (_z : NativeInteger n pos Nmin)
    (_m : MasterChoices n) (_ρ _sf : OldLine n → M → ℝ) (_θ : Fin 2 → M → ℝ)
    (_d _ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (_ε _δ : ℝ)
    (_C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (_code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) : Prop :=
  let Ω := Ωat B radius ord
  ∃ _hnΩ : ∀ q y i t,Ω q y i t ∈ Nrm y.1,
    ContMDiff (𝓘(ℝ,Raw).prod UnitModel) 𝓘(ℝ,Raw) ∞ (fun t : Raw×UnitSlow => Ω t.1 t.2) ∧
    (∀ y i,Ω 0 y i=(Coeffs B ord) i y) ∧
    (∀ q y i,seedColumnEnergy (Ω q y i)=(Rads radius ord) i y ^ 2)

theorem historySpray_of_physical
    (h : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B) :
    HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B :=
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2.1⟩

end SliceCoordinates

section EnergyHistory
variable (spray : HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)

namespace SliceCoordinates

abbrev electedSliceColumnOfEnergy (q : Raw) (pulse : M → Pulse) (i : OldLine n) (x : M) :
    FourEnergy →L[ℝ] Nrm x :=
  let Ω := Ωat B radius ord
  (Ω q (x,pulse x) ((sprayLabel n).symm i)).codRestrict (Nrm x) (spray.choose q (x,pulse x) ((sprayLabel n).symm i))

local notation "cols" => electedSliceColumnOfEnergy «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray

abbrev electedFourierTableOfEnergy (q : Raw) (pulse : M → Pulse) :
    TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M (fun x => Nrm x) :=
  {nativeFourierTable «D» raw z seed (id : M → M) with
   cosAccel := fun i x => pairCos (cols q pulse i x)
   sinAccel := fun i x => pairSin (cols q pulse i x)}

end SliceCoordinates

local notation "IUnit" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "Col" => electedSliceColumnOfEnergy «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray

/-- Evaluate the smooth global sphere spray at one fixed parameter and
an arbitrary smooth marked time. The vectors are the actual elected
columns, after forgetting the normal-subtype wrapper at each point. -/
theorem elected_slice_evaluation_smoothOfEnergy (q : Raw) (τ : M → Pulse)
    (hτ : ContMDiff IM (𝓡∂ 1) ∞ τ) (i : OldLine n) (v : FourEnergy) :
    ContMDiff IM 𝓘(ℝ,Amb) ∞ (fun x => ((Col q τ i x v : Nrm x) : Amb)) := by
  let Ω := Ωat B radius ord
  have joint : ContMDiff (𝓘(ℝ,Raw).prod IUnit) 𝓘(ℝ,Raw) ∞
      (fun t : Raw × UnitSlow => Ω t.1 t.2) := spray.choose_spec.1
  have arg : ContMDiff IM (𝓘(ℝ,Raw).prod IUnit) ∞ (fun x : M => (q,(x,τ x))) :=
    contMDiff_const.prodMk (contMDiff_id.prodMk hτ)
  have field := contMDiff_pi_module_iff.mp (joint.comp arg) ((sprayLabel n).symm i)
  exact field.clm_apply (show ContMDiff IM 𝓘(ℝ,FourEnergy) ∞ (fun _ : M => v) from contMDiff_const)

local notation "Table" => electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray
open Installation.FiniteInstallationFamily

/-- Smoothness of all four true unmasked Fourier vectors as ambient
sections, with the same amplitude normalization as the physical table. -/
theorem elected_slice_harmonics_smoothOfEnergy (q : Raw) (τ : M → Pulse)
    (hτ : ContMDiff IM (𝓡∂ 1) ∞ τ) (i : OldLine n) (a : Fin 2) :
    ContMDiff IM 𝓘(ℝ,Amb) ∞ (fun x => (((Table q τ).cosAccel i x a : Nrm x) : Amb)) ∧
    ContMDiff IM 𝓘(ℝ,Amb) ∞ (fun x => (((Table q τ).sinAccel i x a : Nrm x) : Amb)) := by
  have atVec := elected_slice_evaluation_smoothOfEnergy «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray q τ hτ i
  have hscale : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun _ : M =>
      Real.sqrt 2 * (TerminalFourierData.harmonicOrder a : ℝ)) := contMDiff_const
  exact ⟨hscale.smul (atVec (EuclideanSpace.single (![0,2] a) 1)),
    hscale.smul (atVec (EuclideanSpace.single (![1,3] a) 1))⟩
end EnergyHistory

variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)

namespace SliceCoordinates

abbrev electedSliceColumn (q : Raw) (pulse : M → Pulse) (i : OldLine n) (x : M) :
    FourEnergy →L[ℝ] Nrm x :=
  let Ω := Ωat B radius ord
  (Ω q (x,pulse x) ((sprayLabel n).symm i)).codRestrict (Nrm x) (spray.choose q (x,pulse x) ((sprayLabel n).symm i))

local notation "cols" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray

abbrev electedFourierTable (q : Raw) (pulse : M → Pulse) :
    TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M (fun x => Nrm x) :=
  {nativeFourierTable «D» raw z seed (id : M → M) with
   cosAccel := fun i x => pairCos (cols q pulse i x)
   sinAccel := fun i x => pairSin (cols q pulse i x)}

variable (ordinaryRatio : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio strength : ℝ)
  (pulseAmp pulseEnergy : M → ℝ)

local notation "baseDebit" => nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ordinaryRatio pulseRatio
  terminalRatio (fun i => physicalDonorWeight ds upperSiteLabel strength (Fin.castSucc i)) pulseAmp pulseEnergy

/-- Every ordinary row carries its reciprocal interpolated strength.
The debit of label i is the prescribed energy of its four actual
columns at the same pulse where the terminal modes are evaluated. -/
abbrev electedSlowDebit (pulse : M → Pulse) :
    SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1)) (PublicMode n)
      (RetainedSite n («D».beforePulse+1)) M :=
  {baseDebit with residualEnergy := fun i x => radius i (Time ord (x,pulse x))^2}

end SliceCoordinates

local notation "IUnit" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "Col" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray

/-- Evaluate the smooth global sphere spray at one fixed parameter and
an arbitrary smooth marked time. The vectors are the actual elected
columns, after forgetting the normal-subtype wrapper at each point. -/
theorem elected_slice_evaluation_smooth (q : Raw) (τ : M → Pulse)
    (hτ : ContMDiff IM (𝓡∂ 1) ∞ τ) (i : OldLine n) (v : FourEnergy) :
    ContMDiff IM 𝓘(ℝ,Amb) ∞ (fun x => ((Col q τ i x v : Nrm x) : Amb)) := by
  let Ω := Ωat B radius ord
  have joint : ContMDiff (𝓘(ℝ,Raw).prod IUnit) 𝓘(ℝ,Raw) ∞
      (fun t : Raw × UnitSlow => Ω t.1 t.2) := spray.choose_spec.1
  have arg : ContMDiff IM (𝓘(ℝ,Raw).prod IUnit) ∞ (fun x : M => (q,(x,τ x))) :=
    contMDiff_const.prodMk (contMDiff_id.prodMk hτ)
  have field := contMDiff_pi_module_iff.mp (joint.comp arg) ((sprayLabel n).symm i)
  exact field.clm_apply (show ContMDiff IM 𝓘(ℝ,FourEnergy) ∞ (fun _ : M => v) from contMDiff_const)

local notation "Table" => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray
open Installation.FiniteInstallationFamily

/-- Smoothness of all four true unmasked Fourier vectors as ambient
sections, with the same amplitude normalization as the physical table. -/
theorem elected_slice_harmonics_smooth (q : Raw) (τ : M → Pulse)
    (hτ : ContMDiff IM (𝓡∂ 1) ∞ τ) (i : OldLine n) (a : Fin 2) :
    ContMDiff IM 𝓘(ℝ,Amb) ∞ (fun x => (((Table q τ).cosAccel i x a : Nrm x) : Amb)) ∧
    ContMDiff IM 𝓘(ℝ,Amb) ∞ (fun x => (((Table q τ).sinAccel i x a : Nrm x) : Amb)) := by
  have atVec := elected_slice_evaluation_smooth «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray q τ hτ i
  have hscale : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun _ : M =>
      Real.sqrt 2 * (TerminalFourierData.harmonicOrder a : ℝ)) := contMDiff_const
  exact ⟨hscale.smul (atVec (EuclideanSpace.single (![0,2] a) 1)),
    hscale.smul (atVec (EuclideanSpace.single (![1,3] a) 1))⟩

/-- The normalized slab coordinate of the physical incoming acceleration.
The formula uses the same two strict bounds for all histories. -/
abbrev SliceCoordinates.physicalPulseCoordinate {u v : ℝ} (width : u<v) (p : Icc u v) : Pulse :=
  ⟨(p.val-u)/(v-u),div_nonneg (sub_nonneg.mpr p.property.1) (sub_nonneg.mpr width.le),
    (div_le_one (sub_pos.mpr width)).mpr (sub_le_sub_right p.property.2 _)⟩

/-- The true slow pulse used by the table defines a smooth map into
the manifold with boundary on the unit interval. -/
theorem normalized_incoming_smooth {N a k : ℕ} (data : Recipe M a k) (cols : InitialColumns M N a k)
    (F : M → CriticalEmbedding.E N) (st : State M N)
    (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st) (rp : Installation.FiniteInstallationFamily.Scale)
    (hw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight j))
    (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) :
    ContMDiff IM (𝓡∂ 1) ∞ (fun x => physicalPulseCoordinate (materialPulseInterval k).2.1
      (incomingPulseMark data cols F st valid carry rp x)) := by
  let p := incomingPulseMark data cols F st valid carry rp
  let τ : M → Pulse := fun x => physicalPulseCoordinate (materialPulseInterval k).2.1 (p x)
  have coeff : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => (τ x).val) := by
    have hp := incomingPulseMark_smooth data cols F st valid carry hw hφ rp
    change ContMDiff IM 𝓘(ℝ,ℝ) ∞
      (fun x => ((p x).val-materialPulseLower k)/(materialPulseUpper k-materialPulseLower k))
    simp only [div_eq_mul_inv]
    exact (hp.sub contMDiff_const).mul contMDiff_const
  exact contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨continuous_induced_rng.mpr coeff.continuous,coeff⟩

#print axioms SliceCoordinates.historySpray_of_physical
#print axioms elected_slice_harmonics_smoothOfEnergy
#print axioms elected_slice_harmonics_smooth
#print axioms normalized_incoming_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
