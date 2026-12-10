import CriticalEmbedding.Coefficients.NativeSprayPhysicalRows
import CriticalEmbedding.Coefficients.OriginalFourierPacketColumns
import CriticalEmbedding.Coefficients.InstalledFourierSeparation
import CriticalEmbedding.Coefficients.PhysicalDonorStrength

/-! The elected normal coefficients and their rotations give the actual
two acceleration pairs at every real pulse slice. The original slow
debit assigns each residual label its own squared radius on this slice.
The decoded row, its terminal wave and its averaged value all use the
same material point and integer characters. -/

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

/-- The normal-space coordinate of the column actually used by the
installed angular compression at the nominated material and pulse. -/
def electedSliceColumn (q : Raw) (pulse : M → Pulse) (i : OldLine n) (x : M) :
    FourEnergy →L[ℝ] Nrm x :=
  let Ω := Ωat B radius ord
  (Ω q (x,pulse x) ((sprayLabel n).symm i)).codRestrict (Nrm x) (spray.choose q (x,pulse x) ((sprayLabel n).symm i))

local notation "cols" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray

theorem electedSliceColumn_value (q : Raw) (pulse : M → Pulse) (i : OldLine n) (x : M) (t : FourEnergy) :
    ((cols q pulse i x t : Nrm x) : Amb)=Ωat B radius ord q (x,pulse x) ((sprayLabel n).symm i) t := rfl

theorem electedSliceColumn_energy (q : Raw) (pulse : M → Pulse) (i : OldLine n) (x : M) :
    (1/2 : ℝ)*∑ k : Fin 2,(‖pairCos (cols q pulse i x) k‖^2+‖pairSin (cols q pulse i x) k‖^2)/
      (TerminalFourierData.harmonicOrder k : ℝ)^2=radius i (Time ord (x,pulse x))^2 := by
  rw [true_pair_energy]
  change seedColumnEnergy (Ωat B radius ord q (x,pulse x) ((sprayLabel n).symm i))=_
  have h := spray.choose_spec.2.2.1 q (x,pulse x) ((sprayLabel n).symm i)
  simpa only [Equiv.apply_symm_apply] using h

def electedFourierTable (q : Raw) (pulse : M → Pulse) :
    TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M (fun x => Nrm x) :=
  {nativeFourierTable «D» raw z seed (id : M → M) with
   cosAccel := fun i x => pairCos (cols q pulse i x)
   sinAccel := fun i x => pairSin (cols q pulse i x)}

local notation "table" => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray

/-- The first two modes evaluate at the original integer character
of the torus on this material point, with the selected rotated columns. -/
theorem electedFourierTable_wave (q : Raw) (pulse : M → Pulse) (x : M) (s : ℝ) (i : OldLine n) :
    let T := table q pulse
    trigWave Finset.univ TerminalFourierData.harmonicOrder (T.cosAccel i x) (T.sinAccel i x)
      (fun k => (k : ℝ)*(T.read (T.residualRow i) x/s))=
      terminalFourierVector z (fun l => (cols q pulse l x).toLinearMap)
        (physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x) i := by
  intro T
  change trigWave _ _ (pairCos (cols q pulse i x)) (pairSin (cols q pulse i x))
    (fun k => (k : ℝ)*((nativeFourierTable «D» raw z seed id).read (z.oldRows i) x/s))=_
  rw [packetWave_eq_energyColumn,terminalFourierVector,oldAngle_on_material (fundedTorusAxis n) z raw i s x]
  exact congrArg (fun r : ℝ => cols q pulse i x
    (accelerationEnergyCoordinates (fourHarmonicColumn (r/s : ℝ))))
      (nativeFourierTable_old_phase «D» raw z seed id i x)

variable (ordinaryRatio : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio strength : ℝ)
  (pulseAmp pulseEnergy : M → ℝ)

local notation "baseDebit" => nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ordinaryRatio pulseRatio
  terminalRatio (fun i => physicalDonorWeight ds upperSiteLabel strength (Fin.castSucc i)) pulseAmp pulseEnergy

/-- Every ordinary row carries its reciprocal interpolated strength.
The debit of label i is the prescribed energy of its four actual
columns at the same pulse where the terminal modes are evaluated. -/
def electedSlowDebit (pulse : M → Pulse) :
    SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1)) (PublicMode n)
      (RetainedSite n («D».beforePulse+1)) M :=
  {baseDebit with residualEnergy := fun i x => radius i (Time ord (x,pulse x))^2}

local notation "debit" => electedSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord radius
  ordinaryRatio pulseRatio terminalRatio strength pulseAmp pulseEnergy

theorem electedSlowDebit_closed (q : Raw) (pulse : M → Pulse) :
    (table q pulse).install (debit pulse)=debit pulse := by
  let T := table q pulse
  let H := debit pulse
  have u : (fun i => T.read (T.primaryU i))=H.primaryU :=
    funext fun i => funext fun x => nativeFourierTable_public_phase «D» raw z seed id i 0 x
  have v : (fun i => T.read (T.primaryV i))=H.primaryV :=
    funext fun i => funext fun x => nativeFourierTable_public_phase «D» raw z seed id i 1 x
  have phase : (fun i => T.read (T.residualRow i))=H.residualPhase :=
    funext fun i => funext fun x => nativeFourierTable_old_phase «D» raw z seed id i x
  have pay : (fun i x => (1/2:ℝ)*∑ k : Fin 2,(‖T.cosAccel i x k‖^2+‖T.sinAccel i x k‖^2)/
      (TerminalFourierData.harmonicOrder k:ℝ)^2)=H.residualEnergy :=
    funext fun i => funext fun x => electedSliceColumn_energy «D» raw z m ρ sf θ d ds ε δ C code
      ord radius B spray q pulse i x
  change T.install H=H
  rw [TerminalFourierData.install,u,v,phase,pay]

theorem electedFourierTable_mean (hn : 100≤n) (separated : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (q : Raw) (pulse : M → Pulse) :
    let T := table q pulse
    let H := debit pulse
    T.RowSeparation H ∧ T.install H=H ∧
      ∀ «λ₀» x (u v : TangentSpace IM x),H.family «λ₀» x u v=T.meanValue H «λ₀» x u v := by
  intro T H
  have sep : T.RowSeparation H := elected_integer_row_separation hn z separated T H
    upperSiteLabel d (fundedReceiver «D».name) C (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
  have installed : T.install H=H := electedSlowDebit_closed «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray
    ordinaryRatio pulseRatio terminalRatio strength pulseAmp pulseEnergy q pulse
  refine ⟨sep,installed,?_⟩
  intro «λ₀» x u v
  rw [← T.family_apply_eq_meanValue H sep,installed]

/-- The whole material family uses one four-part debit for all admissible
rotations, since each original individual energy is invariant. -/
def ElectedFourierMeanAt : Prop :=
  ∀ (q : Raw) (pulse : M → Pulse) (ordRatio : Fin «D».beforePulse → ℝ) (pRatio tRatio strength : ℝ)
    (pAmp pEnergy : M → ℝ),
    let T := table q pulse
    let H := electedSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord radius ordRatio pRatio tRatio strength pAmp pEnergy pulse
    T.RowSeparation H ∧ T.install H=H ∧
      ∀ «λ₀» x (u v : TangentSpace IM x),H.family «λ₀» x u v=T.meanValue H «λ₀» x u v

#print axioms electedSliceColumn_energy
#print axioms electedFourierTable_mean

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
