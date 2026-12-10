import CriticalEmbedding.Coefficients.NativeElectedInnerDebit
import CriticalEmbedding.Coefficients.NativeRespondingMetricJets
import CriticalEmbedding.Coefficients.PhysicalDonorStrength

/-! For the elected Fourier table, the same H2 horizontal placement works
at every incoming pulse reading. Its physical metric, original normal
split and compact-chart bounds remain attached to that placement after
the ordinary widths and the actual pulse speed have been specified. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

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
open Installation.FiniteInstallationFamily

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev historyRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (historyRawDecode (n := n) q) pulse


private abbrev fixedResponsePrices : Prop :=
  ∀ (ratios : Fin «D».beforePulse → ℝ) (p t cost : ℝ),0<cost →
    let H := Hdebit ε ratios p t cost
    H.Smooth (n := n) ∧ ∃ K A₀ price : ℝ,0<K ∧ 0<A₀ ∧ 0<price ∧
      (∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (H.family (n := n) A) ∧
        ∀ x v,|H.family A x v v|≤K*A^2*g.inner x v v) ∧
      ∀ A∈Ioo 0 A₀,∀ η : ℝ,0<η →
        metricJetResponse g₀ g h₇ height s dist cb db lim f (H.family (n := n)) A η price

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

/-- The bilinear map whose native derivatives are controlled by the
jet purchase has exactly the original metric, the realized graph Gram
and the complete Fourier mean in the two inverse-chart slots. -/
theorem mean_original_coordinate_read (read : (∀ τ : M → Time,
        (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
          ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=(H₁).family a x v w)) (τ : M → Time)
    (e : OpenPartialHomeomorph M Model) (z v w : Model) :
    let x := e.symm z
    let L := inverseChartDifferential e z
    initialSlowDefectCoordinates g ((H₁).family A) physical e z v w =
      g.inner x (L v) (L w)-(Th τ).meanValue H₁ A x (L v) (L w)-
        inducedMetric (I := IM) physical x (L v) (L w) := by
  intro x L
  rw [(read τ).2.2 A x (L v) (L w)] <;> rfl

private abbrev metricHistoryRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => metricHistoryRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

/-- Each allowed later history of these concrete columns has the
physical incoming speed and pulse energy. The original metric error is
evaluated with that speed, even if it varies across the manifold. -/
def PlacedHistoryReadings : Prop :=
  ∀ (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (slope : Fin «D».beforePulse → ℝ)
    (pulseWidth : Installation.FiniteInstallationFamily.Scale) (pulseSlope : ℝ),
    let st := realize (n := n) innerData columns initial width slope pulseWidth pulseSlope
    ∀ doors : ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (st j).F (st (j+1)).F,
    let prior := st «D».beforePulse
    let carry := realize_carries innerData columns initial width slope pulseWidth pulseSlope valid doors «D».beforePulse
    let speed := incomingPulseMark innerData columns initial prior valid carry pulseWidth
    let τ := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x)
    let T := Th τ
    T.RowSeparation H₁ ∧ T.install H₁=H₁ ∧
      (∀ x,sprayPulse lowerₚ upperₚ orderₚ (τ x)=speed x ∧
        (speed x).val∈Ioo lowerₚ upperₚ ∧
        (H₁).pulseEnergy x=PulseCompanion.energy (2*Real.pi) (fun t => pulseK innerData columns prior (x,t))) ∧
      (∀ x (v : TangentSpace IM x),v≠0 →
        let e := (g.inner x v v-inducedMetric (I := IM) initial x v v-T.meanValue H₁ A x v v)/μ^2
        0<e ∧ e<η*g₀.inner x v v/μ^2) ∧
      ∀ (e : OpenPartialHomeomorph M Model) (z v w : Model),
        let x := e.symm z
        let L := inverseChartDifferential e z
        initialSlowDefectCoordinates g ((H₁).family A) physical e z v w =
          g.inner x (L v) (L w)-T.meanValue H₁ A x (L v) (L w)-inducedMetric (I := IM) initial x (L v) (L w)

theorem placed_inner_history_reads (hμ : 0<μ) (read : (∀ τ : M → Time,
        (Th τ).RowSeparation H₁ ∧ (Th τ).install H₁=H₁ ∧
          ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ a x v w=(H₁).family a x v w)) :
    PlacedHistoryReadings (hh := hh) (B := B) (spray := spray) (q := q) (seed := seed) (μ := μ) place := by
  intro width slope pulseWidth pulseSlope st doors prior carry speed τ T
  have table := read τ
  refine ⟨table.1,table.2.1,?_,?_,?_⟩
  · intro x
    refine ⟨sprayPulse_physicalPulseCoordinate _ _,(incomingPulseMark_interior innerData columns initial
      prior valid carry pulseWidth x).1,?_⟩
    rw [electedInnerDebit_pulse]
    exact ((pulseEnergy_from_initial innerData columns initial prior valid carry x (2*Real.pi)).trans
      (actualGraph_pulse_energy innerData f u physicalHeight s place.immersive place.door weak member₄ x (2*Real.pi))).symm
  · intro x v hv
    dsimp only
    rw [inventory_graph_tensor «D» h₇ u height s place.smooth hh x v v,table.2.2 A x v v]
    have h := place.error x v hv
    exact ⟨div_pos h.1 (sq_pos_of_pos hμ),(div_lt_div_iff_of_pos_right (sq_pos_of_pos hμ)).2 h.2⟩
  · intro e z v w
    dsimp only
    rw [inventory_graph_tensor «D» h₇ u height s place.smooth hh]
    exact mean_original_coordinate_read (g := g) (h₇ := h₇) (height := height) (s := s) (u := u) (seed := seed) (spray := spray) (q := q) read τ e z v w

section FixedPartitions
open Incidence.ActualCopies
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)

def originalPaidCopyWeight (g : Group) (c : Fin 2) (x : M) : ℝ :=
  ((ClosedCopyPrograms.partitions (I := IM) «D».name core d ds copies).choose g c) x

/-- The two factors used in the invoice are the fixed protected partition
of the original selected core. Their product with each active scalar
sums to that scalar on the whole manifold. -/
theorem originalPaidCopyWeight_reads (g : Group) (k : M → ℝ) (hk : ContMDiff IM 𝓘(ℝ,ℝ) ∞ k)
    (hs : support k⊆typeSites (fun j => tsupport (ds j)) upperSiteLabel (fundedReceiver «D».name) g.1) :
    (∀ c,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => originalPaidCopyWeight core copies g c x • k x) ∧
      tsupport (fun x => originalPaidCopyWeight core copies g c x • k x)⊆
        goodCopy (fun j => tsupport (ds j)) upperSiteLabel «D».name g c) ∧
    ∀ x,∑ c,originalPaidCopyWeight core copies g c x • k x=k x := by
  let h := ClosedCopyPrograms.partitions (I := IM) «D».name core d ds copies
  have piece := (h.choose_spec g).2 k hk hs
  exact ⟨piece.1,piece.2.1⟩


#print axioms originalPaidCopyWeight_reads
end FixedPartitions

section TruePrefixPayment
local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "rows" => historyDebit (n := n) innerData columns initial width α pulseWidth αp
local notation "slope" => historySlope α αp
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "table" => Th time
local notation "zeroValue" x:arg v:arg w:arg => (formalTrigMean (TerminalFourierData.residualGram table H₁ A x v w) +
  ∑ i ∈ SlowDebit.FourPartData.axes H₁,formalTrigMean (TerminalFourierData.masterGram table H₁ A i x v w))
local notation "moves" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ State.F (st j))
local notation "errs" => ActualMetricHistory.stageError moves rows slope

private theorem ordinary_paid (x : M) (v w : TangentSpace IM x) (i : Fin «D».beforePulse) :
    rows i.val x v w=A^2*(ratios i ^ 2 * ((H₁).ordinaryWeight i x)^2 *
      (mvfderiv IM ((H₁).ordinaryPhase i) x v * mvfderiv IM ((H₁).ordinaryPhase i) x w)) := by
  rw [(history_ordinary (n := n) innerData columns initial width α pulseWidth αp i).2.2]
  change ((A*ratios i)^2 * ((H₁).ordinaryWeight i x)^2) *
    (mvfderiv IM ((H₁).ordinaryPhase i) x v * mvfderiv IM ((H₁).ordinaryPhase i) x w) = _
  ring

include hh doors in
private theorem pulse_paid (x : M) (v w : TangentSpace IM x) :
    rows bCount x v w=A^2 * (rp^2 * ((H₁).pulseAmplitude x)^2 * (H₁).pulseEnergy x *
      (mvfderiv IM (H₁).pulsePhase x v * mvfderiv IM (H₁).pulsePhase x w)) := by
  rw [(history_pulse (n := n) innerData columns initial width α pulseWidth αp).2.2]
  have he : PulseCompanion.energy (2*Real.pi)
      (fun t => pulseK innerData columns prior (x,t)) = (H₁).pulseEnergy x := by
    rw [electedInnerDebit_pulse]
    exact (pulseEnergy_from_initial innerData columns initial prior valid carry x (2*Real.pi)).trans
      (actualGraph_pulse_energy innerData f u physicalHeight s place.immersive place.door weak member₄ x (2*Real.pi))
  change ((A*rp)^2 * (((H₁).pulseAmplitude x)^2 *
    PulseCompanion.energy (2*Real.pi) (fun t => pulseK innerData columns prior (x,t)))) *
    (mvfderiv IM (H₁).pulsePhase x v * mvfderiv IM (H₁).pulsePhase x w) = _
  rw [he]
  ring

/-- At any scalar rotation, with exactly the installed speed and slopes,
subtracting the complete true history from H5 leaves the residual zero
character and the master zero character on every axis. -/
theorem original_elected_terminal_means (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (x : M) (v w : TangentSpace IM x) :
    (H₁).family A x v w-(∑ j∈Finset.range (bCount+1),rows j x v w)=zeroValue x v w := by
  let coeff (i : Fin bCount) := ratios i ^ 2 * ((H₁).ordinaryWeight i x)^2 *
    (mvfderiv IM ((H₁).ordinaryPhase i) x v * mvfderiv IM ((H₁).ordinaryPhase i) x w)
  have prefixValue : (∑ j∈Finset.range bCount,rows j x v w)=A^2*∑ i,coeff i := by
    rw [←Fin.sum_univ_eq_sum_range (fun j => rows j x v w) bCount,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => ordinary_paid (place := place) width pulseWidth x v w i)
  have endValue := pulse_paid (hh := hh) (place := place) width pulseWidth doors x v w
  have mean := (electedInnerDebit_mean «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength orderₚ B spray (historyRawDecode (n := n) q) time hn hz).2.2 A x v w
  rw [←mean,Finset.sum_range_succ,prefixValue,endValue]
  have full : (H₁).ordinary=Finset.univ := rfl
  simp only [TerminalFourierData.meanValue,full,coeff]
  change A^2*((∑ i : Fin bCount,ratios i ^ 2 * ((H₁).ordinaryWeight i x)^2 *
    (mvfderiv IM ((H₁).ordinaryPhase i) x v * mvfderiv IM ((H₁).ordinaryPhase i) x w)) +
    rp^2 * ((H₁).pulseAmplitude x)^2 * (H₁).pulseEnergy x *
    (mvfderiv IM (H₁).pulsePhase x v * mvfderiv IM (H₁).pulsePhase x w)) + _ + _ - _ = _
  ring

private theorem moves_zero : moves 0=physical := by
  funext x
  change inventoryGraphCoordinates «D» h₇ ((st 0).F x)=_
  rw [realize_zero]
  exact inventoryGraphCoordinates_graph «D» h₇ u height s x

/-- This exact identity is on the original manifold, for each pair of
tangent vectors. The terminal sum uses the two zero characters of this
same rotation, and each earlier Gram error uses its own positive slope. -/
theorem original_elected_prefix_balance (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (hA : 0<A) (hord : ∀ i,0<ratios i) (hp : 0<rp) (ht : 0<rt)
    (x : M) (v w : TangentSpace IM x) :
    (originalResidual g (moves (bCount+1)) x v w-zeroValue x v w)/αt^2 =
      (g₀.inner x v w-inducedMetric (I := IM) u x v w-(H₁).family A x v w)/αt^2 -
        ∑ i∈Finset.range (bCount+1),(slope i/αt)^2*errs i x v w := by
  have hs (i : ℕ) (hi : i<bCount+1) : 0<slope i := by
    by_cases h : i<bCount
    · simpa only [historySlope,dif_pos h] using mul_pos hA (hord ⟨i,h⟩)
    · have e : i=bCount := by omega
      subst i
      simpa [historySlope] using mul_pos hA hp
  have balance := ActualMetricHistory.normalized_original_residual g moves rows slope (bCount+1) αt
    (mul_pos hA ht) hs x v w
  have remaining := original_elected_terminal_means (hh := hh) (place := place)
    (seed := seed) (spray := spray) (q := q) width pulseWidth doors hn hz x v w
  have initialValue : originalResidual g (moves 0) x v w=g₀.inner x v w-inducedMetric (I := IM) u x v w := by
    rw [moves_zero (place := place) width pulseWidth]
    exact place.tensor x v w
  rw [initialValue] at balance
  calc
    _ = originalResidual g (moves (bCount+1)) x v w/αt^2-(zeroValue x v w)/αt^2 := sub_div _ _ _
    _ = _ := by rw [balance,←remaining]; ring

/-- The last step uses the exact Gram increment of its terminal map.
The same identity then applies to the map built with the funded copies. -/
theorem original_terminal_balance_for_map (terminalMap : M → CriticalEmbedding.E (criticalDim n))
    (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (hA : 0<A) (hord : ∀ i,0<ratios i) (hp : 0<rp) (ht : 0<rt)
    (x : M) (v w : TangentSpace IM x) :
    let err := (inducedMetric (I := IM) terminalMap x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w-
      zeroValue x v w)/αt^2
    originalResidual g terminalMap x v w/αt^2 =
      (g₀.inner x v w-inducedMetric (I := IM) u x v w-(H₁).family A x v w)/αt^2 -
        (∑ i∈Finset.range (bCount+1),(slope i/αt)^2*errs i x v w)-err := by
  intro err
  have h := original_elected_prefix_balance (hh := hh) (place := place) (seed := seed)
    (spray := spray) (q := q) width pulseWidth doors hn hz hA hord hp ht x v w
  rw [←h]
  change (g.inner x v w-inducedMetric (I := IM) terminalMap x v w)/αt^2 =
    ((g.inner x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w)-_) / αt^2 -
      (inducedMetric (I := IM) terminalMap x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w-_) / αt^2
  ring

#print axioms original_terminal_balance_for_map
#print axioms original_elected_terminal_means
#print axioms original_elected_prefix_balance
end TruePrefixPayment

variable {«ι» : Type*} [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (CriticalEmbedding.E n))
  (maximal : ∀ i,chart i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M)
  (K : «ι» → Set (CriticalEmbedding.E n))
  (compact : ∀ i,IsCompact (K i)) (within : ∀ i,K i⊆(chart i).target)

/-- A rotation is frozen first. The amplitude price has no dependency on
the final horizontal map, absolute widths or desired terminal accuracy.
All scalar and native-jet claims concern the same responding placement. -/
def FixedRotationGraphProgram : Prop :=
  ∀ (ratios : Fin «D».beforePulse → ℝ) (rp rt strength : ℝ),0<strength →
    let H := Hdebit ε ratios rp rt strength
    ∃ L A₀ price : ℝ,0<L ∧ 0<A₀ ∧ 0<price ∧
      (∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (H.family (n := n) A) ∧
        ∀ (τ : M → Time) x v,|(Th τ).meanValue H A x v v|≤L*A^2*g.inner x v v) ∧
      ∀ A∈Ioo 0 A₀,∀ μ tol : ℝ,0<μ → 0<tol →
        ∃ η> (0:ℝ),∃ u : M → Amb,
        ∃ place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (H.family A) A price η u,
          OriginalMetricJets g (H.family A) u chart K μ tol
            (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) ∧
          PlacedHistoryReadings (hh := hh) (B := B) (spray := spray) (q := q) (seed := seed) (μ := μ)
            (ratios := ratios) (rp := rp) (rt := rt) (strength := strength) place

include maximal compact within in
theorem buy_fixed_rotation
    (prices : fixedResponsePrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    (allReads : ∀ (o : Fin «D».beforePulse → ℝ) (p t c : ℝ) (τ : M → Time),
      let H := Hdebit ε o p t c
      let T := Th τ
      T.RowSeparation H ∧ T.install H=H ∧ ∀ a x (v w : TangentSpace IM x),T.meanValue H a x v w=H.family a x v w) :
    FixedRotationGraphProgram (hh := hh) (seed := seed) (spray := spray) (q := q) (chart := chart) (K := K)
      (g := g) (g₀ := g₀) (h₇ := h₇) (s := s) (dist := dist) (cb := cb) (db := db)
      (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields) := by
  intro ratios rp rt strength amount H
  obtain ⟨_,L,a,C₁,hL,ha,hC,price,response⟩ := prices ratios rp rt strength amount
  have read := allReads ratios rp rt strength
  refine ⟨L,a,C₁,hL,ha,hC,?_,?_⟩
  · intro A
    refine ⟨(price A).1,?_⟩
    intro τ x v
    rw [(read τ).2.2]
    exact (price A).2 x v
  · intro A hA μ tol hμ htol
    obtain ⟨η,hη,u,placed,jets⟩ := responding_graph_at_jet_accuracy (g₀ := g₀) (g := g)
      (h₇ := h₇) (height := height) (s := s) (dist := dist) (cb := cb) (db := db) (lim := lim)
      (P := f) (A := A) (price := C₁) (chart := chart) (maximal := maximal) (K := K) (compact := compact)
      (within := within) (μ := μ) (tol := tol) (price A).1 (response A hA) hμ htol
    refine ⟨η,hη,u,placed,jets,?_⟩
    exact placed_inner_history_reads (hh := hh) (place := placed) (seed := seed) (spray := spray)
      (q := q) (μ := μ) hμ read

#print axioms mean_original_coordinate_read
#print axioms PlacedHistoryReadings
#print axioms placed_inner_history_reads
#print axioms FixedRotationGraphProgram
#print axioms buy_fixed_rotation
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
