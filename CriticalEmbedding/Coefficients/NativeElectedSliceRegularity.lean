import CriticalEmbedding.Coefficients.NativeElectedFourierDebit
import CriticalEmbedding.Coefficients.NativeIncomingPulseSpeed
import Mathlib.Geometry.Manifold.Instances.Icc

/-! The original two harmonic pairs are evaluated at the actual incoming
pulse by the same elected global reference spray. The half-space
manifold chart is used on the normalized time interval. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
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
local notation "Angles" => Torus (n/20)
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
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

variable (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)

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
  exact ⟨contMDiff_const.smul (atVec (EuclideanSpace.single (![0,2] a) 1)),
    contMDiff_const.smul (atVec (EuclideanSpace.single (![1,3] a) 1))⟩

/-- The normalized slab coordinate of the physical incoming acceleration.
The formula uses the same two strict bounds for all histories. -/
def physicalPulseCoordinate {u v : ℝ} (width : u<v) (p : Icc u v) : Pulse :=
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

#print axioms elected_slice_harmonics_smooth
#print axioms normalized_incoming_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
