import CriticalEmbedding.Feedback.SpatialSamplingPurchase
import CriticalEmbedding.Coefficients.NativeInstalledAnalyticTail
import CriticalEmbedding.Coefficients.NativeRegisteredMetricStart

/-! Prepay an extra fourteen transport passes per radial depth without
changing the angle moments or any transfer-block comparison tariff. The
first packet has already been supplied, so only positive stages are used.
The room gate precedes the installation; no threshold obtained afterwards
is allowed to shrink either of the two head slots. -/

noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology NNReal Bundle Manifold
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing
  Installation Correction.Phase1 GlobalEmbedding.Offline SpatialGridPriceBook
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) connectionOrderFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {iAtlas : Type*} [Fintype iAtlas]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "X" => CriticalEmbedding.E n
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "Rad" => {r : ℝ // 0 < r}

/-- The original sampling grade is unchanged. Only the order of the
additional comparison array and its source observations is increased. -/
def connectionPriceOrder (n r : ℕ) : ℕ :=
  let depth := nativeGridFeedbackDepth n r
  quarticFeedbackOrder (samplingGrade r + 14 * (depth - 520 + 1)) depth

/-- Prices of requested high-order observers are declared before
any slots are chosen. They never feed back into the physical grade. -/
def jointConnectionOrder (n : ℕ) (observer : ℕ → ℕ) (r : ℕ) : ℕ :=
  max (connectionPriceOrder n r) (observer r + 514)

/-- A single choice for both the Hermite strain and four-envelope
observation. The parameter k₂ is fixed by the L² inequality in E n. -/
def jointEnvelopeOrder (n k₂ r J : ℕ) : ℕ :=
  let g := samplingGrade r
  max J (40*n + 2*k₂ + 24*g + 85) + 14 * (nativeGridFeedbackDepth n r - 520 + 1)

def installedObserverOrder (n k₂ r : ℕ) : ℕ :=
  jointEnvelopeOrder n k₂ r (samplingGrade r)

theorem jointEnvelopeOrder_paid (n k₂ r : ℕ) (J : ℕ → ℕ) :
    max (J r) (40*n + 2*k₂ + 24*samplingGrade r + 85) +
      14 * (nativeGridFeedbackDepth n r - 520 + 1) + 514 ≤
        jointConnectionOrder n (fun i => jointEnvelopeOrder n k₂ i (J i)) r :=
  le_max_right _ _

theorem installedObserverOrder_grade (n k₂ r g : ℕ)
    (grade : g = Convergence.Checks.outputGrade (blockExponent (r+1))) :
    g + 14 * (nativeGridFeedbackDepth n r - 520 + 1) + 514 ≤
      jointConnectionOrder n (installedObserverOrder n k₂) r ∧
    40*n + 2*k₂ + 24*g + 85 + 514 ≤ jointConnectionOrder n (installedObserverOrder n k₂) r := by
  rw [grade]
  dsimp only [jointConnectionOrder,installedObserverOrder,jointEnvelopeOrder,samplingGrade]
  omega

/-- The tail is renewed once, on the same installed map and before the
choice of a failed state. Both the low and enlarged arrays are produced. -/
def RegisteredConnectionReadingsFor (orderAt : ℕ → ℕ) (A : BufferedScalarAtlas iAtlas n M)
    (g : Draft.Metric n M) (B : PhysicalTransferBlocks A)
    (room : ℝ) (pos : 0 < room) (L α gate : ℝ)
    (F : M → Target) (e : Rad) (μ : ℝ) : Prop :=
  (∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r)) →
  ∀ (c : iAtlas → X) (small : (e:ℝ) ≤ 1) (initial : ℕ → ℝ), (∀ r, 0 < initial r) →
    ∃ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ initial r) ∧
      tail 0 = initial 0 ∧ tail 1 = initial 1 ∧
      (∀ r, finiteExitCap A B tail room pos r ≤ finiteExitCap A B initial room pos r) ∧
      ∀ r : ℕ, 0 < r →
      CorrectionSourceObservation A (B.block r)
        (max (orderAt r) (B.block (r+1)).grade) →
      ∀ p : State,
        PhysicalIterationStandard A c e small B.block g F ((e:ℝ)*μ) r p →
        ‖p.low A c e‖ ≤ room → p.amplitude ≤ gate →
        p.amplitude ≤ finiteExitCap A B tail room pos r →
        PhysicalCorrectionOrderAt A c e B.block g F μ L α room r (orderAt r) p

abbrev RegisteredConnectionReadings (A : BufferedScalarAtlas iAtlas n M)
    (g : Draft.Metric n M) (B : PhysicalTransferBlocks A)
    (room : ℝ) (pos : 0 < room) (L α gate : ℝ)
    (F : M → Target) (e : Rad) (μ : ℝ) : Prop :=
  RegisteredConnectionReadingsFor (connectionPriceOrder n) A g B room pos L α gate F e μ

theorem prepaid_registered_connection_order_for (orderAt : ℕ → ℕ)
    (covers : ∀ r, connectionPriceOrder n r ≤ orderAt r) (A : BufferedScalarAtlas iAtlas n M)
    (unit : ∀ i w, |A.cutoff i w| ≤ 1) (g : Draft.Metric n M) :
    ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
    ∀ (B : PhysicalTransferBlocks A) (room : ℝ) (pos : 0 < room), room ≤ radius →
    ∃ gate > (0 : ℝ), ∀ (F : M → Target) (e : Rad) (μ : ℝ),
      0 < μ → μ ≤ 1 → ContMDiff IM 𝓘(ℝ,Target) ∞ F →
      CurrentPhysicalEllipticity g F →
      (∀ (c : iAtlas → X) i, ∀ y ∈ A.observationSet c e i, ∀ j : ℕ,
        1 ≤ j → j ≤ orderAt 1 →
        ‖iteratedFDeriv ℝ (j+1)
          (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) e) y‖ ≤ 1/2) →
      RegisteredConnectionReadingsFor orderAt A g B room pos L α gate F e μ := by
  obtain ⟨L,α,radius,hL,hα,hr,hsmall,lowJets⟩ :=
    exists_prepaid_physicalComparison_low_jets g A (1/2)
  obtain ⟨_,ellipticCap,_,hElliptic,_,elliptic⟩ := exists_standard_physical_ellipticity A g
  refine ⟨L,α,radius,hL,hα,hr,hsmall,?_⟩
  intro B room pos allowed
  obtain ⟨_,gate,_,positive,_,perturb⟩ :=
    exists_physicalComparisonFirstArray_perturbation_cap A (B.block 1).grade
      (orderAt 1) (B.block 1).ε_pos pos.le
  refine ⟨min gate ellipticCap,lt_min positive hElliptic,?_⟩
  intro F e μ hμ hμ₁ smooth relative first grades c small initial paid
  have source : NativeReferenceSecondThird A c e (1/2) F := by
    have two : 2 ≤ orderAt 1 := by
      refine le_trans ?_ (covers 1)
      dsimp only [connectionPriceOrder,quarticFeedbackOrder]
      omega
    intro i z hz
    exact ⟨first c i z hz 1 le_rfl (Nat.le_trans (by decide) two),first c i z hz 2 (by decide) two⟩
  choose later laterPos _laterBelow laterRows using fun r : ℕ =>
    exists_physicalComparisonFirstArray_cap A c e small F smooth
      (B.block r).grade (orderAt r) (B.block r).ε_pos pos.le
  let tail := fun r : ℕ => if r ≤ 1 then initial r else min (initial r) (later r)
  have below (r : ℕ) : tail r ≤ initial r := by
    dsimp only [tail]
    split
    · exact le_rfl
    · exact min_le_left _ _
  have htail (r : ℕ) : 0 < tail r := by
    dsimp only [tail]
    split
    · exact paid r
    · exact lt_min (paid r) (laterPos r)
  refine ⟨tail,fun r => ⟨htail r,below r⟩,by simp [tail],by simp [tail],
    finiteExitCap_mono A B tail initial room pos below,?_⟩
  intro r positiveStage obs p st lowPaid entered atSlot
  have monotone : (B.block r).grade ≤ (B.block (r+1)).grade := by
    rw [grades r, grades (r+1)]
    exact physicalOutputGrade_mono r
  have beyond : (B.block (r+1)).grade ≤ orderAt r := by
    refine le_trans ?_ (covers r)
    rw [grades (r+1)]
    dsimp only [connectionPriceOrder,quarticFeedbackOrder,samplingGrade]
    omega
  have enough := monotone.trans beyond
  let σ := (e:ℝ)*μ
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have spec := finiteExitCap_spec A B c e small tail htail room pos r
  let width := p.width*p.amplitude^(B.block r).ε
  have array (i : iAtlas) (y : X) (hy : y ∈ A.observationSet c e i) :
      ∀ j : ℕ, 2 ≤ j → j ≤ orderAt r →
        width^(j-1)*‖iteratedFDeriv ℝ j
          (physicalComparisonFirstArray A c e (B.block r).grade width μ F p.position demand i) y‖ ≤ 1 := by
    intro j hj hJ
    by_cases smallStage : r ≤ 1
    · obtain rfl : r = 1 := le_antisymm smallStage positiveStage
      obtain ⟨_,w₁,_,test⟩ := perturb p.amplitude p.width p.positive (entered.trans (min_le_left _ _)) p.width_pos p.width_le_one
      have ref : ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c e F i)) y‖ ≤ 1/2 := by
        rw [norm_iteratedFDeriv_fderiv,
          nativeReferenceMap_eq_centered_jet A c e F smooth i y hy (j+1) (by omega)]
        exact first c i y hy j (by omega) hJ
      have factor : (p.width*p.amplitude^(B.block 1).ε)^(j-1) ≤ 1 :=
        pow_le_one₀ (mul_nonneg p.width_pos.le (Real.rpow_nonneg p.positive.le _)) w₁
      exact (test c e small μ hμ.le hμ₁ p.position p.smooth lowPaid).2
        F smooth demand i j hj hJ y hy ((mul_le_of_le_one_left (norm_nonneg _) factor).trans ref)
    · have slot := atSlot.trans spec.2.1
      have here : tail r ≤ later r := by
        dsimp only [tail]
        rw [if_neg smallStage]
        exact min_le_right _ _
      exact laterRows r p.amplitude p.width p.positive (slot.trans here)
        p.width_pos p.width_le_one μ hμ.le hμ₁ p.position p.smooth lowPaid demand j hj hJ i y hy
  have row (N : ℕ) (hN : (B.block r).grade ≤ N)
      (under : N ≤ max (orderAt r) (B.block (r+1)).grade)
      (i : iAtlas) (y : X) (hy : y ∈ A.observationSet c e i) :=
    nativeComparisonDemand_high_jets A unit c e small (B.block r) N hN g F p.position smooth
      p.smooth μ p.amplitude p.width room p.positive p.width_pos p.width_le_one pos.le
      (atSlot.trans spec.2.2.2) st.1 lowPaid i y hy ((obs c e small i y hy).lower_grade under)
  have raw := (elliptic c e small (B.block r) F p.position μ p.amplitude p.width
    hμ p.positive st.1).2 hμ₁ (entered.trans (min_le_right _ _))
  have low := lowJets.at_state F smooth relative.relative c e small source B.block tail room pos allowed
    r p μ hμ hμ₁ (atSlot.trans (finiteExitCap_le_uniform A B tail room pos r)) lowPaid
  refine ⟨⟨raw,low,?_⟩,?_⟩
  · intro i y hy
    exact ⟨row _ monotone (le_max_right _ _) i y hy,
      fun j hj limit => array i y hy j hj (limit.trans beyond)⟩
  · intro i y hy
    exact ⟨array i y hy,row _ enough (le_max_left _ _) i y hy⟩

theorem prepaid_registered_connection_order (A : BufferedScalarAtlas iAtlas n M)
    (unit : ∀ i w, |A.cutoff i w| ≤ 1) (g : Draft.Metric n M) :
    ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
    ∀ (B : PhysicalTransferBlocks A) (room : ℝ) (pos : 0 < room), room ≤ radius →
    ∃ gate > (0 : ℝ), ∀ (F : M → Target) (e : Rad) (μ : ℝ),
      0 < μ → μ ≤ 1 → ContMDiff IM 𝓘(ℝ,Target) ∞ F →
      CurrentPhysicalEllipticity g F →
      (∀ (c : iAtlas → X) i, ∀ y ∈ A.observationSet c e i, ∀ j : ℕ,
        1 ≤ j → j ≤ connectionPriceOrder n 1 →
        ‖iteratedFDeriv ℝ (j+1)
          (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) e) y‖ ≤ 1/2) →
      RegisteredConnectionReadings A g B room pos L α gate F e μ :=
  prepaid_registered_connection_order_for (connectionPriceOrder n) (fun _ => le_rfl) A unit g

#print axioms prepaid_registered_connection_order_for
#print axioms prepaid_registered_connection_order

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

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


open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline Installation.PolarGap
open scoped NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) installedFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open Installation.FiniteInstallationFamily
open scoped Manifold
open NativeStress
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh B spray q}
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)

local notation "ψ" => originalPaidCopyWeight core copies
variable {rawSmooth core copies}
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
private local instance (priority := 2100) quotedRiemannianTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

/-- The angle law, registered movement and centered high-order rows all use the
same installed map. The extra gate can be included in the receiver's prior
ceiling before the installation amplitude or terminal scale are selected. -/
def ConnectionMeasuredInstallation (A₀ : BufferedScalarAtlas «ι» n M)
    (g₁ : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb₁ db₁ : ℝ)
    (shapeOrder : ℕ) : Prop :=
  ∃ (limit : ℝ) (alive : 0 < limit), limit ≤ 1/2 ∧ WeightMetricAllowance g₁ A₀ limit ∧
  ∃ L α roomCap : ℝ, 0 < L ∧ 0 < α ∧ 0 < roomCap ∧ roomCap ≤ 1 ∧
  ∀ bl : PhysicalTransferBlocks A₀,
  let G := max (shapeOrder+1) (max 2 (max (bl.block 0).grade (bl.block 1).grade))
  ∀ (radius : ℝ) (positive : 0 < radius), radius ≤ roomCap → ∃ gate > (0:ℝ), ∀ (fine : ℕ → ℝ) (finePos : ∀ i, 0 < fine i),
  weightInitialAllowance fine limit = fine →
  ∀ slopeBound > (0:ℝ), ∃ slope ∈ Ioc (0:ℝ) 1, slope ≤ slopeBound ∧
  ∀ bound > (0:ℝ), ∃ (F : M → CriticalEmbedding.E (criticalDim n))
    (e : Installation.FiniteInstallationFamily.Scale), (e:ℝ) ≤ bound ∧ (e:ℝ) ≤ 1 ∧
    EmbeddedMetricStart (g:=g₁) (h₇:=seven) (blocks:=bl)
      (analytic:=weightInitialAllowance fine limit) (hα:=weightInitialAllowance_pos finePos alive)
      (guard:=radius) (hg:=positive) mark cb₁ db₁ F e slope ∧
    (∀ (centers : «ι» → Model) (i : «ι») (y : Model), y ∈ A₀.observationSet centers e i →
      ∀ j ≤ G, ‖iteratedFDeriv ℝ j (chartHistoryTensor g₁ ((e:ℝ)*slope) F
        (A₀.nativeCharts centers e i)) y‖ ≤ installedQuarticAmplitude A₀ bl fine radius positive) ∧
    RegisteredConnectionReadings A₀ g₁ bl radius positive L α gate F e slope

include hh seed q spray rawSmooth core copies in
theorem elect_connection_measured_installation (shapeOrder : ℕ)
    (buy : connectionPriceOrder n 1 ≤ shapeOrder)
    (cut : ∀ i w, |atlas.cutoff i w| ≤ 1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    ConnectionMeasuredInstallation atlas g h₇ (fun x => s • height x) cb db shapeOrder := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distance
  obtain ⟨metric,mpos,half,allowance,purchase⟩ :=
    elect_registered_metric_starts (atlas:=atlas) (hh:=hh) (seed:=seed) (q:=q)
      (spray:=spray) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      shapeOrder refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz
      solved prices distance
  obtain ⟨L,α,roomCap,hL,hα,hRoom,room₁,buyOrder⟩ := prepaid_registered_connection_order atlas cut g
  refine ⟨metric,mpos,half,allowance,L,α,roomCap,hL,hα,hRoom,room₁,?_⟩
  intro bl G radius positive within
  obtain ⟨gate,gpos,service⟩ := buyOrder bl radius positive within
  refine ⟨gate,gpos,?_⟩
  intro fine finePos same slopeBound live
  obtain ⟨_,_,_,booked⟩ := purchase bl
  obtain ⟨threshold,_,rates⟩ := booked radius positive fine finePos same
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,chooseRatio⟩ := rates threshold le_rfl
  obtain ⟨τ,hτ,_,t,ht,maxA,hmax,below,_,fee,hfee,atAmplitude⟩ :=
    chooseRatio 1 zero_lt_one slopeBound live
  let a := maxA/2
  have inside : a ∈ Ioo (0:ℝ) maxA := ⟨half_pos hmax,half_lt_self hmax⟩
  obtain ⟨_,_,_,_,hμ,unit,history⟩ := atAmplitude a inside
  have le : a * totalRatio τ t ≤ a :=
    mul_le_of_le_one_right inside.1.le
      ((mul_le_of_le_one_right hτ.1.le
        (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2)
  refine ⟨a * totalRatio τ t,⟨hμ,unit⟩,le.trans (inside.2.le.trans below),?_⟩
  intro bound boundPos
  obtain ⟨_,_,_,_,_,_,e,_,_,narrow,small,installed,measured,rows,_⟩ :=
    history bound boundPos
  obtain ⟨_,_,_,relative,_⟩ := installed.2.2.2.2 (fun _ => 0)
  refine ⟨_,e,narrow,small,installed,measured,service _ e _ hμ unit installed.1 relative ?_⟩
  intro centers i y hy j hj order
  have enough : j ≤ G := (order.trans buy).trans
    ((Nat.le_succ shapeOrder).trans (le_max_left _ _))
  exact rows centers i y hy j hj enough

#print axioms elect_connection_measured_installation

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

