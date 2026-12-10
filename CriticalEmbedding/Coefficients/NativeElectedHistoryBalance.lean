import CriticalEmbedding.Coefficients.NativeElectedRespondingGraph
import CriticalEmbedding.Coefficients.NativeElectedMetricHistory
import CriticalEmbedding.Coefficients.NativeInvoiceGluing

/-! The true preterminal sequence pays the ordinary and pulse part of H5.
Its remaining debit is exactly the sum of the two formal terminal means
at the incoming pulse. Substituting into the original-metric balance
gives the full normalized error for the funded terminal map. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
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
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n := n) q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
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
  seed orderₚ radius₁ B spray (materialRawDecode (n := n) q) pulse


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

section ElectedRotationHistory
variable {«ι» : Type*} [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (CriticalEmbedding.E n))
  (maximal : ∀ i,chart i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M)
  (K : «ι» → Set (CriticalEmbedding.E n))
  (compact : ∀ i,IsCompact (K i)) (within : ∀ i,K i⊆(chart i).target)

include maximal compact within in
/-- This is the elected endpoint and all-mark homology comparison of
the material fiber. The same rotation satisfies any prescribed conull
extra test and then serves every allowed subsequent graph history. -/
theorem elected_metric_history (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rotations : RotatedOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm)
    (prices : GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (f := f) (lo := lowerₚ) (hi := upperₚ) «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ q : Parameter,extra q) → ∀ U : Set Parameter, IsOpen U → 0∈U →
          ∃ q∈U,extra q ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B q y i)=1) ∧
            FixedRotationGraphProgram (hh := hh) (seed := seed) (spray := spray) (q := q) (chart := chart) (K := K)
              (g := g) (g₀ := g₀) (h₇ := h₇) (s := s) (dist := dist) (cb := cb) (db := db)
              (lim := lim) (χ := χ) (weight := weight) (weak := weak) (fields := fields) := by
  obtain ⟨E,V,B,hV,slab,smooth,norm,compare,spray,pick⟩ := rotations
  refine ⟨E,V,B,hV,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae U hU zero
  obtain ⟨q,hq,extraQ,rotation,unit,read⟩ := pick extra ae U hU zero
  exact ⟨q,hq,extraQ,rotation,unit,buy_fixed_rotation (hh := hh) (seed := seed) (spray := spray) (q := q)
    (chart := chart) (maximal := maximal) (K := K) (compact := compact) (within := within) prices read⟩

#print axioms elected_metric_history
end ElectedRotationHistory

local notation "innerData" =>
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))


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
    (fun _ _ => 1) ratios rp rt strength orderₚ B spray (materialRawDecode (n := n) q) time hn hz).2.2 A x v w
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

local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.TerminalMetricBudget.Scale)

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

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => paidHistoryStrength «D» χ strength (fun x => Subtype.val (speed x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength
local notation "last" => terminalInstalledMap table H₁ (fun x => terminalWeakReader (lastLift x))
  (fun i x => terminalNamedAxis (lastLift x) i) invoice (moves (bCount+1)) terminalWidth αt strength

/-- The physical terminal update contains the actual carried main
columns, the installed funded copies and the tangent primitive on the
same preterminal map. Its error uses the terminal slope square. -/
theorem original_funded_terminal_balance (hn : 100≤n)
    (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (hA : 0<A) (hord : ∀ i,0<ratios i) (hp : 0<rp) (ht : 0<rt)
    (x : M) (v w : TangentSpace IM x) :
    let err := (inducedMetric (I := IM) last x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w-
      zeroValue x v w)/αt^2
    originalResidual g last x v w/αt^2 =
      (g₀.inner x v w-inducedMetric (I := IM) u x v w-(H₁).family A x v w)/αt^2 -
        (∑ i∈Finset.range (bCount+1),(slope i/αt)^2*errs i x v w)-err := by
  intro err
  have h := original_elected_prefix_balance (hh := hh) (place := place) (seed := seed)
    (spray := spray) (q := q) width pulseWidth doors hn hz hA hord hp ht x v w
  rw [←h]
  change (g.inner x v w-inducedMetric (I := IM) last x v w)/αt^2 =
    ((g.inner x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w)-_) / αt^2 -
      (inducedMetric (I := IM) last x v w-inducedMetric (I := IM) (moves (bCount+1)) x v w-_) / αt^2
  ring

#print axioms original_elected_terminal_means
#print axioms original_elected_prefix_balance
#print axioms original_funded_terminal_balance
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
