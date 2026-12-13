import CriticalEmbedding.Feedback.ActualTrialComparison
import CriticalEmbedding.Feedback.RescaledModes
import CriticalEmbedding.Feedback.ActualAngularPrimary
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualPaidPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredJointCharges

variable {L : Type*} [Fintype L] {h : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "JointSite" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "JointWeight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "JointLetter" => (ℕ ⊕ ℕ)

variable {site : JointSite} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R)

section RegisteredPointPurchase
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 87000000
set_option maxRecDepth 32000

/-- One may take the two position fields at each slot from a different
constant-gain purchase. The bound on the number of slots is inherited
from the full table, even if many gains vanish. -/
theorem registered_point_purchase [DecidableEq L]
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (nextGrid : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (v : Pos) (site : JointSite) (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ)
    (grade J : ℕ) (fit : grade+3 ≤ J) (count cap : ℝ) (cp : 0 < count) :
    let installed := site.withMaterialPhases phase wave
    let B := registeredClosedMultiplicity n (Fintype.card L)
    let G := ∀ i, Fin (points i) → angle i → ℝ
    let fixed := fun t : ℝ => (fun _ _ _ => t : G)
    let W := fun g : G => (⟨originalSiteLatticeWeight atoms
      (fun i l => (nextGrid i l).reweight (g i l)) (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩ : JointWeight)
    let whole := W (fixed 2)
    (∀ t : ℝ, t ≤ 2 → ∀ j,
      let F := (W (fixed t)).weight.realField j
      let H := (W (fixed t)).weight.imagField j
      ContMDiff IM 𝓘(ℝ,Y) ∞ H ∧ ∃ a : ℝ, |a|*B*cap ≤ count ∧
        RegisteredFineWeightedSlot site F H J ⟨1,one_pos⟩ count a) →
    (∀ x : M, ((registeredFineReplaceActive Finset.univ
      whole.weight.realField whole.weight.imagField x).card:ℝ) ≤ cap) →
    ∀ g : G, (∀ i l θ, g i l θ ≤ 2) →
    (∃ p : PrimaryFeedbackComponents installed grade 1 1, p.selected = W g ∧
        ∀ o, p.data.carrier o = (registeredPrimaryCarrierTable installed p.selected o).phase) ∧
    ∀ (o : L) (k : ℕ) (width : Pos) (price : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : X),
      installed.observedVelocityWindow whole o k width price τ prior z →
      installed.observedVelocityWindow (W g) o k width price τ prior z := by
  classical
  intro installed B G fixed W whole paid crowded g bound
  let layout := Σ a : (Σ i, Fin (points i)), Fin 1 × Fin (atoms a.1 a.2).count
  let enum : Fin whole.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let val := fun s =>
    let i := (enum s).1.1
    let l := (enum s).1.2
    g i l ((atoms i l).point (enum s).2.2)
  let b := fun s => Real.sqrt (val s) / Real.sqrt 2
  have le (s) : val s ≤ 2 := bound _ _ _
  have small (s) : |b s| ≤ 1 := by
    have pos : 0 < Real.sqrt 2 := by positivity
    unfold b
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) pos.le)]
    exact (div_le_one pos).mpr (Real.sqrt_le_sqrt (le s))
  have scaled (s : Fin whole.weight.count) (F : M → Y) (a : ℝ) :
      a • (Real.sqrt (val s) • F) = b s • (a • (Real.sqrt 2 • F)) := by
    rw [smul_comm (b s) a,smul_smul (b s),show b s * Real.sqrt 2 = Real.sqrt (val s)
      from div_mul_cancel₀ _ (by positivity)]
  have re : (W g).weight.realField = (whole.rescaledModes b).weight.realField := by
    funext s
    let i := (enum s).1.1
    let l := (enum s).1.2
    let j := (enum s).2.2
    exact scaled s ((nextGrid i l).realPosition ((atoms i l).point j)) (Real.sqrt ((atoms i l).weight j))
  have im : (W g).weight.imagField = (whole.rescaledModes b).weight.imagField := by
    funext s
    let i := (enum s).1.1
    let l := (enum s).1.2
    let j := (enum s).2.2
    exact scaled s ((nextGrid i l).imagPosition ((atoms i l).point j)) (Real.sqrt ((atoms i l).weight j))
  let build := fun (F H : Fin whole.weight.count → M → Y)
    (sf : ∀ s, ContMDiff IM 𝓘(ℝ,Y) ∞ (F s)) =>
    (⟨⟨whole.weight.count,0,F,H,contMDiff_const,sf,whole.weight.wavelength⟩,whole.label⟩ : JointWeight)
  have agree {F H F' H' : Fin whole.weight.count → M → Y}
      {sf : ∀ s, ContMDiff IM 𝓘(ℝ,Y) ∞ (F s)}
      {sf' : ∀ s, ContMDiff IM 𝓘(ℝ,Y) ∞ (F' s)}
      (r : F = F') (i : H = H') : build F H sf = build F' H' sf' := by
    cases r
    cases i
    rfl
  have eq : W g = whole.rescaledModes b :=
    agree (sf:=(W g).weight.realSmooth) (sf':=(whole.rescaledModes b).weight.realSmooth) re im
  have table (s : Fin whole.weight.count) :
      ContMDiff IM 𝓘(ℝ,Y) ∞ ((W g).weight.imagField s) ∧
        ∃ a : ℝ, |a|*B*cap ≤ count ∧ RegisteredFineWeightedSlot site
          ((W g).weight.realField s) ((W g).weight.imagField s) J ⟨1,one_pos⟩ count a :=
    paid (val s) (le s) s
  have active (x : M) :
      ((registeredFineReplaceActive Finset.univ
        (W g).weight.realField (W g).weight.imagField x).card:ℝ) ≤ cap := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (crowded x)
    intro s hs
    unfold registeredFineReplaceActive at hs ⊢
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    refine whole.rescaledModes_support b s ?_
    rw [← re,← im]
    exact (Finset.mem_filter.mp hs).2
  choose a budget rows using fun s => (table s).2
  have joint := registered_fine_all_weighted site (W g).weight.realField (W g).weight.imagField
    (W g).weight.realSmooth (fun j => (table j).1) J ⟨1,one_pos⟩ a count cap cp active budget rows
  refine ⟨registered_weighted_primary (site:=site) (W g) rfl J a count cap cp active budget
    rows joint phase wave grade fit,?_⟩
  intro o k width price τ prior z window
  rw [eq]
  exact MixedPhysicalSite.observedVelocityWindow_rescaledModes (L:=installed) (U:=whole)
    b small (fun s => (paid 2 le_rfl s).1) window

#print axioms registered_point_purchase

end RegisteredPointPurchase


theorem registered_primary_point_product {Θ : Type*} (G : GlobalSamplingPrimary Θ n M)
    (r : Θ → ℝ) (a : ℝ) (nn : ∀ θ, 0 ≤ r θ) :
    (G.reweight r).reweight (fun _ => a) = G.reweight (fun θ => a*r θ) := by
  have pair {F H : GlobalSamplingPrimary Θ n M}
      (sameR : F.realPosition = H.realPosition) (sameI : F.imagPosition = H.imagPosition) :
      F = H := by
    cases F
    cases H
    cases sameR
    cases sameI
    rfl
  apply pair
  · funext θ
    change Real.sqrt a • Real.sqrt (r θ) • G.realPosition θ =
      Real.sqrt (a*r θ) • G.realPosition θ
    rw [smul_smul,mul_comm a (r θ),Real.sqrt_mul (nn θ),mul_comm]
  · funext θ
    change Real.sqrt a • Real.sqrt (r θ) • G.imagPosition θ =
      Real.sqrt (a*r θ) • G.imagPosition θ
    rw [smul_smul,mul_comm a (r θ),Real.sqrt_mul (nn θ),mul_comm]

#print axioms registered_primary_point_product
section RegisteredTrialRetention

open Set
set_option maxHeartbeats 52000000
set_option backward.isDefEq.respectTransparency false

variable {I K : Type*} [Fintype I] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The signed price of a physical column relative to a second column.
The diagonal strength cancels on the response side. On the chart side
the functional acts on the difference before any norms are taken. -/
def registeredTrialSignedColumn (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos) :
    RegisteredTrialScalarProbe I O N V → I → ℝ
  | .inl (i,l), j => l.val (Z i j - R i j)
  | .inr ⟨i,k,z,l⟩, j => (w:ℝ)^k.val * l.val
      (iteratedFDeriv ℝ k.val (B i j) z.val - iteratedFDeriv ℝ k.val (A i j) z.val)

def registeredTrialColumnPrice (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos)
    (T : Finset (RegisteredTrialScalarProbe I O N V)) (α : ↥T → ℝ) (j : I) : ℝ :=
  ∑ t, α t * registeredTrialSignedColumn R Z O A B N w t.val j

theorem registered_trial_mix_price (P : I → ℝ) (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ)
    (T : Finset (RegisteredTrialScalarProbe I O N V)) (α : ↥T → ℝ) (j : I) :
    (registeredScalarMix (registeredTrialScalarRow P R Z O A B N w total) T α).2 (j,true) =
      2 * registeredTrialColumnPrice R Z O A B N w T α j := by
  have each (p : RegisteredTrialScalarProbe I O N V) :
      (registeredTrialScalarRow P R Z O A B N w total p).2 (j,true) =
        2 * registeredTrialSignedColumn R Z O A B N w p j := by
    rcases p with ⟨i,l⟩ | ⟨i,k,z,l⟩ <;>
      simp [registeredTrialScalarRow,registeredTrialScalarLine,registeredTrialSignedColumn,
        map_add,map_sub] <;> ring
  change (∑ t, α t * (registeredTrialScalarRow P R Z O A B N w total t.val).2 (j,true)) = _
  unfold registeredTrialColumnPrice
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [each,mul_left_comm]

/-- Subtracting the two actual prices eliminates the common frozen sheet
from every derivative order and every signed response. -/
theorem registered_trial_price_change (R Y Z : I → I → ℝ) (O : K → Set X)
    (A F B : K → I → X → V) (N : ℕ) (w : Pos)
    (T : Finset (RegisteredTrialScalarProbe I O N V)) (α : ↥T → ℝ) (j : I) :
    registeredTrialColumnPrice R Z O A B N w T α j -
      registeredTrialColumnPrice R Y O A F N w T α j =
        registeredTrialColumnPrice Y Z O F B N w T α j := by
  unfold registeredTrialColumnPrice
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_sub]
  apply congrArg (α t * ·)
  rcases t.val with ⟨i,l⟩ | ⟨i,k,z,l⟩ <;>
    simp [registeredTrialSignedColumn,map_sub] <;> ring

/-- The same finite family must both exhaust the reserve through the
actual chart and response changes and lose more than one third of the
magnitude of a negative original price. -/
theorem registered_trial_column_deficit (P : I → ℝ) (R Y Z : I → I → ℝ) (O : K → Set X)
    (A F B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) (u : I → ℝ)
    (bad : RegisteredTrialDeficit P R Y Z O A F B N w total u) :
    ∃ (T : Finset (RegisteredTrialScalarProbe I O N V)) (α : ↥T → ℝ),
      T.card ≤ Fintype.card (I × Bool) + 1 ∧ (∀ t, 0 ≤ α t) ∧ (∑ t, α t) = 1 ∧
      let live := registeredScalarMix (registeredTrialScalarRow P R Z O A B N w total) T α
      let f := registeredTrialColumnPrice R Y O A F N w T α
      let g := registeredTrialColumnPrice R Z O A B N w T α
      0 < registeredScalarMinimum live ∧
      (3/4)*(∑ t, α t * registeredTrialJetFlag t.val) +
        (∑ j, (|live.2 (j,false)|/5 + (2/3)*|g j|)) <
          ∑ j, u j * registeredTrialColumnPrice Y Z O F B N w T α j ∧
      ∃ j, f j < 0 ∧ (2/3)*f j < g j := by
  obtain ⟨T,α,size,nn,unit,loss⟩ := bad
  refine ⟨T,α,size,nn,unit,?_⟩
  intro live f g
  let old := registeredScalarMix (registeredTrialScalarRow P R Y O A F N w total) T α
  have before (j : I) : old.2 (j,true) = 2*f j :=
    registered_trial_mix_price P R Y O A F N w total T α j
  have after (j : I) : live.2 (j,true) = 2*g j :=
    registered_trial_mix_price P R Z O A B N w total T α j
  have positive : 0 < registeredScalarMinimum live := loss.1
  refine ⟨positive,?_,?_⟩
  · let s := (3/4)*(∑ t, α t * registeredTrialJetFlag t.val)
    have high : registeredScalarMinimum live + s +
        (∑ j, (|live.2 (j,false)|/5 + |live.2 (j,true)|/3)) ≤
        ∑ j, (live.2 (j,true)-old.2 (j,true)) * (u j/2) := loss.2.1
    have move : (∑ j, (live.2 (j,true)-old.2 (j,true)) * (u j/2)) =
        ∑ j, u j * registeredTrialColumnPrice Y Z O F B N w T α j := by
      apply Finset.sum_congr rfl
      intro j _
      have changePrice : g j - f j = registeredTrialColumnPrice Y Z O F B N w T α j :=
        registered_trial_price_change R Y Z O A F B N w T α j
      rw [after,before,← changePrice]
      ring
    have debit : (∑ j, (|live.2 (j,false)|/5 + |live.2 (j,true)|/3)) =
        ∑ j, (|live.2 (j,false)|/5 + (2/3)*|g j|) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [after,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      ring
    rw [move,debit,add_assoc] at high
    exact (lt_add_of_pos_left _ positive).trans_le high
  obtain ⟨j,hj,miss⟩ := loss.2.2
  change old.2 (j,true) < 0 at hj
  change (2/3)*old.2 (j,true) < live.2 (j,true) at miss
  rw [before] at hj
  rw [before,after] at miss
  exact ⟨j,by linarith only [hj],by linarith only [miss]⟩

#print axioms registered_trial_column_deficit

end RegisteredTrialRetention

section RegisteredTrialPhysicalPrice

open Metric Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms
set_option maxHeartbeats 62000000
set_option backward.isDefEq.respectTransparency false

/-- Read every signed trial price on one physical pair. The common
reference cancels in the signed history and in all chart derivatives.
Choosing the zero-density family for old gives the two prices of a
retention test. Choosing the original family gives its actual change. -/
theorem ReachedGaussianPartition.registered_trial_physical_price
    [DecidableEq L] (order q : ℕ) (step width : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (base old live : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (N : ℕ) (w : Pos) :
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => (width:ℝ)^2 * registeredSignedResponse q (width:ℝ) (density U V) i j
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let chart := fun U V i j => (seed U V j).chartRead i
    ∀ (T : Finset (RegisteredTrialScalarProbe I₀ O N (StrongDual ℝ S))) (α : ↥T → ℝ) (j : I₀),
      registeredTrialColumnPrice (response base old) (response base live) O
        (chart base old) (chart base live) N w T α j =
      registeredTrialColumnPrice 0 (response old live) O
        (fun _ _ _ => 0) (chart old live) N w T α j := by
  intro I₀ loc c Family seed Hⱼ density response O chart T α j
  have diff (i : I₀) :
      response base live i j - response base old i j = response old live i j := by
    have hc : c i ∈ (E₀.equation R i.1).domain :=
      (E₀.buffer i.1.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
          (isCompact_closedBall _ _) step _).mp (loc i).2.property)
    dsimp only [response,registeredSignedResponse]
    rw [← mul_sub,show ∀ s t : ℝ, -s - -t = -(s-t) from fun s t => by ring,← Finset.sum_sub_distrib]
    apply congrArg (fun y : ℝ => (width:ℝ)^2 * -y)
    apply Finset.sum_congr rfl
    intro m _
    rw [← mul_sub]
    exact congrArg (fun y : ℝ => (width:ℝ)^m.val * y)
      (E₀.registered_density_change R width (atoms j.1 j.2) (base j.1 j.2) (old j.1 j.2)
        (live j.1 j.2) order m.val i.1 (loc i).1 (c i) hc)
  unfold registeredTrialColumnPrice
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (α t * ·)
  rcases t.val with ⟨i,l⟩ | ⟨i,k,z,l⟩
  · simp only [registeredTrialSignedColumn,Pi.zero_apply,sub_zero,diff]
  have eq : EqOn (chart base live i j - chart base old i j) (chart old live i j) (O i) := by
    intro y hy
    exact E₀.registered_column_change R width (atoms j.1 j.2) (base j.1 j.2)
      (old j.1 j.2) (live j.1 j.2) i y hy
  have germ := eq.eventuallyEq_of_mem ((E₀.equation R i).openDomain.mem_nhds z.property)
  have smooth (V : Family) : ContDiffAt ℝ k.val (chart base V i j) z.val :=
    ((seed base V j).smooth i).contDiffAt.of_le (by simp)
  have jet := (germ.iteratedFDeriv ℝ k.val).eq_of_nhds
  rw [iteratedFDeriv_sub_apply (smooth live) (smooth old)] at jet
  simp only [registeredTrialSignedColumn,jet,iteratedFDeriv_fun_zero,Pi.zero_apply,sub_zero]

#print axioms ReachedGaussianPartition.registered_trial_physical_price

end RegisteredTrialPhysicalPrice

set_option maxHeartbeats 125000000
set_option backward.isDefEq.respectTransparency false
abbrev ReachedGaussianPartition.RegisteredPointComparison
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ)
    (N : ℕ) (total : ℝ) (grade : ℕ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ) : Prop :=
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let P := fun r : I₀ → ℝ => fun i l => (nextGrid i l).reweight (fun _ => r ⟨i,l⟩)
    let K := fun r j => seed frozen (P r) j
    let D := fun r i j => response frozen (P r) i j

    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let last := N+q+5
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let A := fun b i j => (K b j).chartRead i
    let Y := response frozen prim
    let original := fun i j => (seed frozen prim j).chartRead i
    let installed := site.withMaterialPhases phase wave
    let selected := fun gain : I₀ → ℝ =>
      (⟨originalSiteLatticeWeight atoms (P gain) (fun _ => a),sampledPrimaryLabel⟩ : JointWeight)
    let data := fun W : JointWeight =>
      (∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase) ∧
      ∀ j : Fin 3,
        let k := quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) j
        ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        let edge : Pos := ⟨Real.sqrt (site.amplitude^y),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ o : L, ∀ z ∈ site.obs o,
          installed.observedVelocityWindow W o k edge cost.primary (par.β+par.η) 0 z
    (∃ u ρ g : I₀ → ℝ, (∀ j, 1/4 ≤ u j ∧ u j ≤ 2) ∧ (∀ j, 0 ≤ ρ j) ∧
      (∀ j, 0 ≤ g j ∧ g j ≤ 2) ∧ (∀ j, ρ j * u j = g j) ∧
      (∀ i, u i * B i = B i - ∑ j, u j * D ρ i j) ∧
      (∀ i, WeightedJetBound last v (O i)
        ((E₀.registeredAggregateTarget R (K ρ) u).chartRead i) total) ∧
      let W := selected g
      data W ∧
      ∀ (φ : JointLetter → M → ℝ) (ω : JointLetter → ℝ),
        Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site φ ω stage grade rates
          (registeredFirstMeanShare cost 2) W W W (0:Fin 2).castSucc) ∧
        ∀ V Z : JointWeight, Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site φ ω
          stage grade rates cost W V Z (0:Fin 2).castSucc)) ∨

    let chart := fun U V i j => (seed U V j).chartRead i
    ∃ (T : Finset (RegisteredTrialScalarProbe I₀ O last (StrongDual ℝ S))) (α : ↥T → ℝ),
      T.card ≤ Fintype.card (I₀ × Bool) + 1 ∧ (∀ t, 0 ≤ α t) ∧ (∑ t, α t) = 1 ∧
      let live := registeredScalarMix (registeredTrialScalarRow B (D 0) (D 1) O (A 0) (A 1) last v total) T α
      let read := fun U V => registeredTrialColumnPrice 0 (response U V) O
        (fun _ _ _ => 0) (chart U V) last v T α
      0 < registeredScalarMinimum live ∧
      (3/4)*(∑ t, α t * registeredTrialJetFlag t.val) +
        (∑ j, (|live.2 (j,false)|/5 + (2/3)*|read (P 0) (P 1) j|)) <
          ∑ j, u j * read prim (P 1) j ∧
      ∃ j, read (P 0) prim j < 0 ∧ (2/3)*read (P 0) prim j < read (P 0) (P 1) j
theorem ReachedGaussianPartition.registered_point_compare
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ)
    (N : ℕ) (total : ℝ) (grade : ℕ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ) :

    E₀.RegisteredTrialComparison (codim:=codim) R dual basis order step atoms p q C par nextGrid prim u
      N total grade rates cost phase wave →
    E₀.RegisteredPointComparison (codim:=codim) R dual basis order step atoms p q C par nextGrid prim u
      N total grade rates cost phase wave := by
  intro compare
  unfold ReachedGaussianPartition.RegisteredPointComparison
  intro x band width d a frozen I₀ loc c Family seed Hⱼ density response P K D
    B v last O A Y original installed selected data
  rcases compare with hit | miss
  · exact Or.inl hit
  apply Or.inr
  intro chart
  obtain ⟨T,α,size,pos,one,paid⟩ := registered_trial_column_deficit B (D 0) Y (D 1)
    O (A 0) original (A 1) last v total u miss
  refine ⟨T,α,size,pos,one,?_⟩
  intro live read
  have link (U V : Family) :
      registeredTrialColumnPrice (response frozen U) (response frozen V) O
        (chart frozen U) (chart frozen V) last v T α = read U V := by
    funext j
    exact E₀.registered_trial_physical_price R order q step width atoms frozen U V last v T α j
  rw [← link prim (P 1),← link (P 0) prim,← link (P 0) (P 1)]
  exact paid

#print axioms ReachedGaussianPartition.registered_point_compare

end RegisteredJointCharges
end ActualPaidPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
