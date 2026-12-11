import CriticalEmbedding.Coefficients.NativeRotatedResidualDerivative
import CriticalEmbedding.Coefficients.NativePulseRatioPrice
import CriticalEmbedding.Coefficients.NativeTransportedTranspose

/-! The whole original packet with both independent angular variables
on their real coverings. Terminal and incoming radii are substituted
only after the free material family has been priced. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Continuation Incidence Incidence.OldRows Incidence.FundedInventory
  Incidence.FundedGraph Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.PhysicalRegister Incidence.FundedBaseline DenseFundedCharacters DenseRewrittenFunding Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.FiniteInstallationFamily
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
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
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
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => SliceCoordinates.sprayLabel n

local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4
local notation "width" => (And.left (And.right (materialPulseInterval 4)))
local notation "axis" => fundedTorusAxis n
local notation "Φ" => masterSlowMap axis raw

local notation "Free" => (M×ℝ)
local notation "IFree" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Host" => HeldChartMark Model (n/20)
local notation "Y" => StressCoordinateModel n
local notation "Paid" => EuclideanSpace ℝ (Fin («D».beforePulse+1))

variable (w : Fin 4 → M → ℝ) (hw : ∀ i x,|w i x|≤1)

/-- The pulse coordinate on the doubled material and angular source. -/
def freePacketTime (p : Free) : Pulse :=
  physicalPulseCoordinate width (weightPulseMark (fun i => w i p.1) (fun i => hw i p.1) p.2)

theorem freePacketTime_smooth (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (w i)) :
    ContMDiff IFree (𝓡∂ 1) ∞ (freePacketTime w hw) := by
  let weights (p : Free) (i : Fin 4) := w i p.1
  have sm : ContMDiff IFree 𝓘(ℝ,(Fin 4 → ℝ)×ℝ) ∞ (fun p : Free => (weights p,p.2)) :=
    (contMDiff_pi_module_iff.mpr fun i => (smooth i).comp contMDiff_fst).prodMk_space contMDiff_snd
  have sq := (pulseWeightSquare_smooth 4).comp_contMDiff sm
  have root : ContMDiff IFree 𝓘(ℝ,ℝ) ∞ (fun p : Free => Real.sqrt (pulseWeightSquare (weights p,p.2))) := by
    intro p
    have pos := (materialPulseInterval 4).1.trans (weight_speed_between (weights p) (fun i => hw i p.1) p.2).1
    have nz : pulseWeightSquare (weights p,p.2)≠0 := by
      intro h; rw [h,Real.sqrt_zero] at pos; exact pos.false
    exact (Real.contDiffAt_sqrt nz).comp_contMDiffAt
      (f := fun y : Free => pulseWeightSquare (weights y,y.2)) (x := p) (sq p)
  have realTime : ContMDiff IFree 𝓘(ℝ,ℝ) ∞ (fun p => (freePacketTime w hw p).val) :=
    by
      change ContMDiff IFree 𝓘(ℝ,ℝ) ∞
        (fun y : Free => (Real.sqrt (pulseWeightSquare (weights y,y.2))-lo₄)/(hi₄-lo₄))
      simp only [div_eq_mul_inv]
      exact (root.sub contMDiff_const).mul contMDiff_const
  exact contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨continuous_induced_rng.mpr realTime.continuous,realTime⟩

theorem freePacketTime_periodic (x : M) :
    Periodic (fun t => freePacketTime w hw (x,t)) (2*Real.pi) := by
  intro t
  apply Subtype.ext
  change (Real.sqrt (pulseWeightSquare (fun i => w i x,t+2*Real.pi))-lo₄)/_ = _
  have h : pulseWeightSquare (fun i => w i x,t+2*Real.pi) =
      pulseWeightSquare (fun i => w i x,t) := pulseWeightSquare_periodic (fun i => w i x) t
  rw [h] <;> rfl

variable (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

local notation "decode" => frameRawDecode (n := n) q
local notation "Col" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray decode
local notation "τ" => freePacketTime w hw

def freePacketColumn (p : Free) (l : OldLine n) : FourEnergy →L[ℝ] Amb :=
  (Nrm p.1).subtypeL.comp (Col (fun x => τ (x,p.2)) l p.1)

local notation "col" => freePacketColumn «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q

theorem freePacketColumn_smooth (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (w i)) (l : OldLine n) :
    ContMDiff IFree 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ (fun p => col p l) := by
  have source : ContMDiff IFree (𝓘(ℝ,Raw).prod (ModelWithCorners.prod IM (𝓡∂ 1))) ∞
      (fun p : Free => (decode,(p.1,τ p))) :=
    contMDiff_const.prodMk (contMDiff_fst.prodMk (freePacketTime_smooth w hw smooth))
  have all := spray.choose_spec.1.comp source
  exact contMDiff_pi_module_iff.mp all ((ℓ).symm l)

variable (c : M)
local notation "chart" => extChartAt IM c
local notation "H" => nativeIntegerHeldChart (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε
local notation "Rows" => (Fin («D».beforePulse+1) → ℝ)
local notation "Val" => ((Y →L[ℝ] Paid)×(Y →L[ℝ] Amb))
local notation "sol" => nativeWindowSolution «D» raw z m ρ θ ds ε

/-- Both components are read at the actual free weighted pulse, with
all chosen reference harmonics and the same integer labels. -/
def freeMaterialPacket (y : Host) : Val :=
  let x := (extChartAt IM c).symm y.1
  let t := y.2.2
  let p := weightPulseMark (fun i => w i x) (fun i => hw i x) t
  (H (y.1,y.2.1,p.val),
   ∑ l : OldLine n,(chartOptionalRow «D» raw z sf ds b c l y).smulRight
     (col (x,t) l (integerEnergyValue z.oldRows (fun i => (y.2.1 i : Real.Angle)) l)))

local notation "packet" => freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c

theorem freeMaterialPacket_smooth (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (w i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) : ContDiffOn ℝ ∞ packet ((extChartAt IM c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ)×ℝ))) := by
  have incl : MapsTo (Prod.fst : Host → Model) ((extChartAt IM c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ)×ℝ))) (extChartAt IM c).target := fun _ h => h.1
  have mat : ContMDiffOn 𝓘(ℝ,Host) IM ∞ (fun y : Host => (extChartAt IM c).symm y.1) ((extChartAt IM c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ)×ℝ))) :=
    (contMDiffOn_extChartAt_symm c).comp contDiff_fst.contMDiff.contMDiffOn incl
  have arg : ContMDiffOn 𝓘(ℝ,Host) IFree ∞ (fun y : Host => ((extChartAt IM c).symm y.1,y.2.2)) ((extChartAt IM c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ)×ℝ))) :=
    mat.prodMk ((contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn)
  let weights (y : Host) (i : Fin 4) := w i ((extChartAt IM c).symm y.1)
  have weightsSm : ContDiffOn ℝ ∞ weights ((extChartAt IM c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ)×ℝ))) :=
    ((contMDiff_pi_module_iff.mpr smooth).comp_contMDiffOn mat).contDiffOn
  have pArgs : ContDiffOn ℝ ∞ (fun y : Host => (weights y,y.2.2)) ((extChartAt IM c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ)×ℝ))) :=
    weightsSm.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn
  have root : ContDiffOn ℝ ∞ (fun y : Host => Real.sqrt (pulseWeightSquare (weights y,y.2.2))) ((extChartAt IM c).target ×ˢ (univ : Set ((Fin (n/20) → ℝ)×ℝ))) := by
    intro y hy
    have pos := (materialPulseInterval 4).1.trans (weight_speed_between (weights y) (fun i => hw i _) y.2.2).1
    have ne : pulseWeightSquare (weights y,y.2.2)≠0 := by intro h; rw [h,Real.sqrt_zero] at pos; exact pos.false
    exact (Real.contDiffAt_sqrt ne).comp_contDiffWithinAt y
      ((pulseWeightSquare_smooth 4).comp_contDiffOn pArgs y hy)
  apply ContDiffOn.prodMk
  · exact (nativeIntegerHeldChart_smooth (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε hf hd hs).comp
      (contDiff_fst.contDiffOn.prodMk (((contDiff_fst.comp contDiff_snd).contDiffOn).prodMk root))
      (fun y hy => ⟨hy.1,mem_univ _⟩)
  · apply ContDiffOn.sum (s := Finset.univ)
    intro l _
    have column := ((freePacketColumn_smooth «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q smooth l).comp_contMDiffOn arg).contDiffOn
    have mask := ((installedOptionalMask_smooth «D» sf ds hflag hsite l).comp_contMDiffOn mat).contDiffOn
    have read := (heldChartSquare_smooth (I:=IM) b c _ (installedOptionalScalar_smooth «D» raw z hf l)).comp
      contDiff_fst.contDiffOn incl
    have phase := (integerEnergyValue_lift_smooth z.oldRows l).comp
      (contDiff_fst.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Host → _)))
    exact ((ContinuousLinearMap.smulRightL ℝ Y Amb).contDiff.comp_contDiffOn (mask.smul read)).clm_apply
      (column.clm_apply phase.contDiffOn)

theorem freeMaterialPacket_periodic (u : Model) (a : Fin (n/20) → ℝ) :
    Periodic (fun t => packet (u,a,t)) (2*Real.pi) := by
  intro t
  have times : (fun x : M => τ (x,t+2*Real.pi))=fun x => τ (x,t) := funext fun x => freePacketTime_periodic w hw x t
  apply Prod.ext
  · change H (u,a,Real.sqrt (pulseWeightSquare (fun i => w i ((extChartAt IM c).symm u),t+2*Real.pi)))=_
    have h : pulseWeightSquare (fun i => w i ((extChartAt IM c).symm u),t+2*Real.pi) =
        pulseWeightSquare (fun i => w i ((extChartAt IM c).symm u),t) :=
      pulseWeightSquare_periodic (fun i => w i ((extChartAt IM c).symm u)) t
    rw [h] <;> rfl
  · change (∑ l : OldLine n,(chartOptionalRow «D» raw z sf ds b c l (u,a,t+2*Real.pi)).smulRight
        (((Nrm ((extChartAt IM c).symm u)).subtypeL.comp (Col (fun x => τ (x,t+2*Real.pi)) l ((extChartAt IM c).symm u)))
          (integerEnergyValue z.oldRows (fun i => (a i:Real.Angle)) l)))=_
    rw [times] <;> rfl

/-- Evaluation on the earlier phase exactly reproduces both components
of the previous physical packet for every carrying graph. -/
theorem freeMaterialPacket_on_history {N : ℕ} (data : Recipe M «D».beforePulse 4)
    (cols : InitialColumns M N «D».beforePulse 4) (F : M → CriticalEmbedding.E N) (st : State M N)
    (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st) (rp : Installation.FiniteInstallationFamily.Scale)
    (wEq : data.weight=w) (u : Model) (a : Fin (n/20) → ℝ) :
    let x := (extChartAt IM c).symm u
    let phase (y : M) := (rp:ℝ)⁻¹*data.pulsePhase y
    let p := incomingPulseMark data cols F st valid carry rp
    let t := fun y => physicalPulseCoordinate width (p y)
    packet (u,a,phase x) =
      (H (u,a,(p x).val),rotatedChartResidual «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray decode t b c (u,a,0)) := by
  intro x phase p t
  have eq : p x = weightPulseMark (fun i => w i x) (fun i => hw i x) (phase x) := by
    apply Subtype.ext
    change (p x).val = Real.sqrt (pulseWeightSquare (fun i => w i x,phase x))
    have bound : ∀ i y, |data.weight i y| ≤ 1 := by rw [wEq]; exact hw
    rw [←wEq]
    exact congrArg Subtype.val (congrFun (incomingPulseMark_eq_weights data cols F st valid carry rp bound) x)
  apply Prod.ext
  · exact congrArg (fun y : Icc lo₄ hi₄ => H (u,a,y.val)) eq.symm
  · simp only [freeMaterialPacket, rotatedChartResidual]
    apply Finset.sum_congr rfl
    intro l _
    have column : col (x,phase x) l = rotatedColumnAlong «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B
        spray decode t l x := by
      let mat (u : Pulse) := SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B
        spray decode (fun _ => u) l x
      exact congrArg (fun u => (Nrm x).subtypeL.comp (mat u)) (congrArg (physicalPulseCoordinate width) eq.symm)
    exact congrArg (fun e : FourEnergy →L[ℝ] Amb =>
      (chartOptionalRow «D» raw z sf ds b c l (u,a,phase x)).smulRight
        (e (integerEnergyValue z.oldRows (fun i => (a i : Real.Angle)) l))) column

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
