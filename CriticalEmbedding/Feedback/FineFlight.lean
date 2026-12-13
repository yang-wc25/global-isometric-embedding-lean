import CriticalEmbedding.Feedback.FineSlowJets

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
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}
section RegisteredFineShell
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}
section RegisteredReadPaid
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

section RegisteredFineGridMotion
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical
set_option maxHeartbeats 30000000

/-- One transition allowance covers every derivative grade used by the
two fields. Its arguments are fixed before the amplitude is chosen. -/
def registeredFineGridTransport [DecidableEq L] (geometry : MixedPriceGeometry atlas)
    (J : ℕ) : ℝ :=
  1 + ∑ m ∈ Finset.range (J+1),
    |packetTransitionPrice
      (atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside m) (m+2)|

theorem registered_fine_grid_transport_one [DecidableEq L] (geometry : MixedPriceGeometry atlas)
    (J : ℕ) : 1 ≤ registeredFineGridTransport geometry J :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

#print axioms registeredFineGridTransport
#print axioms registered_fine_grid_transport_one

private theorem registered_fine_grid_transport_le [DecidableEq L]
    {atlas' : BufferedScalarAtlas L n M}
    (geometry : MixedPriceGeometry atlas) (geometry' : MixedPriceGeometry atlas')
    (same : atlas' = atlas) (windows : geometry'.window = geometry.window)
    (J m : ℕ) (order : m+3 ≤ J) :
    packetTransitionPrice
      (atlas'.integerPacketTransitionCost geometry'.window geometry'.closed geometry'.inside m)
      (m+2) ≤ registeredFineGridTransport geometry J := by
  subst atlas'
  obtain ⟨s,hs,hsi⟩ := geometry
  obtain ⟨t,ht,hti⟩ := geometry'
  change t = s at windows
  subst t
  let value := fun l => packetTransitionPrice (atlas.integerPacketTransitionCost s hs hsi l) (l+2)
  change value m ≤ 1 + ∑ l ∈ Finset.range (J+1), |value l|
  exact (le_abs_self (value m)).trans
    ((Finset.single_le_sum (f:=fun l => |value l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : m < J+1))).trans (le_add_of_nonneg_left zero_le_one))

#print axioms registered_fine_grid_transport_le

/-- The same summed fields are priced on the full owner chart. The
observer estimates retain the exact support test for each field. -/
def RegisteredFineGridMotion (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (o : L)
    (J : ℕ) (d₀ fineWidth : Pos) (U V : M → Y) (count speed : ℝ) : Prop :=
  let ob := site.chart o
  let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
  0 ≤ speed ∧ speed*count ≤ site.amplitude^(-(1:ℝ)/40) ∧
  ForcingJet J δₚ ob.target ob.target (U ∘ (ob.symm : X → M)) ((d₀:ℝ)^2*speed) ∧
  ForcingJet J δₚ ob.target ob.target (V ∘ (ob.symm : X → M)) ((d₀:ℝ)^2*speed) ∧
  ∀ m : ℕ, m+3 ≤ J →
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
    let moved := packetTransitionPrice T (m+2)*speed
    0 ≤ moved ∧ moved*count ≤ site.amplitude^(-(1:ℝ)/40) ∧
    (∀ z ∈ ob.target, NativePacketBound ob z (m+2) ((fineWidth:ℝ)^2) U speed ∧
      NativePacketBound ob z (m+2) ((fineWidth:ℝ)^2) V speed) ∧
    (site.δ ≤ (d₀:ℝ)^2 → ∀ b, ∀ z ∈ site.obs b,
      NativePacketBound (site.chart b) z (m+2) site.δ U
        (if (site.chart b).symm z ∈ tsupport U then moved else 0) ∧
      NativePacketBound (site.chart b) z (m+2) site.δ V
        (if (site.chart b).symm z ∈ tsupport V then moved else 0))

#print axioms RegisteredFineGridMotion

theorem registered_fine_grid_motion [DecidableEq L] (geometry : MixedPriceGeometry atlas)
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (o : L)
    (same : site.atlas = atlas) (windows : site.window = geometry.window)
    (J : ℕ) (fineWidth : Pos) (U V : M → Y)
    (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (sv : ContMDiff IM 𝓘(ℝ,Y) ∞ V)
    (ku : tsupport U ⊆ site.window o) (kv : tsupport V ⊆ site.window o)
    {count speed : ℝ} (nc : 0 ≤ count) (ns : 0 ≤ speed)
    (paid : registeredFineGridTransport geometry J*speed*count ≤ site.amplitude^(-(1:ℝ)/40)) :
    let d₀ := registeredPrimaryWidth fineWidth
    let ob := site.chart o
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    (d₀:ℝ) ≤ 1 →
    ForcingJet J δₚ ob.target ob.target (U ∘ (ob.symm : X → M)) ((d₀:ℝ)^2*speed) →
    ForcingJet J δₚ ob.target ob.target (V ∘ (ob.symm : X → M)) ((d₀:ℝ)^2*speed) →
    RegisteredFineGridMotion site o J d₀ fineWidth U V count speed := by
  intro d₀ ob δₚ small realJet imagJet
  have base := registered_fine_grid_transport_one geometry J
  have own := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ns base) nc).trans paid
  refine ⟨ns,own,realJet,imagJet,?_⟩
  intro m order T moved
  have positive : 0 ≤ T := zero_le_one.trans
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside m).1
  have price : 0 ≤ packetTransitionPrice T (m+2) := by
    unfold packetTransitionPrice
    exact add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => by positivity))
  have upper : packetTransitionPrice T (m+2) ≤ registeredFineGridTransport geometry J :=
    registered_fine_grid_transport_le (atlas':=site.atlas) geometry
      ⟨site.window,site.closed,site.inside⟩ same windows J m order
  have wide : (fineWidth:ℝ)^2 ≤ (d₀:ℝ)^2 := by
    rw [show (d₀:ℝ)^2 = 2*(fineWidth:ℝ)^2 from registeredPrimaryWidth_sq fineWidth]
    exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
  have lower (f : M → Y)
      (jet : ForcingJet J δₚ ob.target ob.target (f ∘ (ob.symm : X → M)) ((d₀:ℝ)^2*speed)) :
      ForcingJet (m+3) δₚ ob.target ob.target (f ∘ (ob.symm : X → M)) ((d₀:ℝ)^2*speed) :=
    ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
      fun k hk => jet.budget.2.2 k (hk.trans order)⟩
  have realLow := lower U realJet
  have imagLow := lower V imagJet
  refine ⟨mul_nonneg price ns,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right upper ns) nc).trans paid,?_,?_⟩
  · intro z hz
    exact ⟨registered_fine_native_packet (m:=m) ob U d₀ (sq_nonneg _) wide small realLow z hz,
      registered_fine_native_packet (m:=m) ob V d₀ (sq_nonneg _) wide small imagLow z hz⟩
  · intro fit b z hz
    exact ⟨registered_fine_native_observed site o m U su ku d₀ fit small realLow b z hz,
      registered_fine_native_observed site o m V sv kv d₀ fit small imagLow b z hz⟩

#print axioms registered_fine_grid_motion


section RegisteredFinePrimaryMark
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
set_option maxHeartbeats 32000000

/-- Read the leading coefficient at the width of the actual draw.
The two complementary covectors retain their relative signs. -/
def RegisteredFineDraw (m : PolynomialMark (Fin 1) n (criticalDim n))
    (ξ : StrongDual ℝ X) (c : X) (w : Pos) (χ : X → ℝ)
    (β : Fin 2 → StrongDual ℝ X) (A : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) : Prop :=
  let d₀ := registeredPrimaryWidth w
  let φ := fun _ : Unit => fun u => ξ (u-c)
  let wave := fun _ : Unit => (d₀:ℝ)^2
  let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
  let cov := ordinaryReturnCovectors c d₀ β carrier A 0 a b
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  m.frequency = ξ ∧ ∀ ρ : ℝ,
    let re := registeredGroundCarrier m χ ρ w c false
    let im := registeredGroundCarrier m χ ρ w c true
    re c = (w:ℝ)^2 ∧ im c = 0 ∧ fderiv ℝ re c = 0 ∧ fderiv ℝ im c = ξ ∧
    ∀ x : X,
      let y := GaussianPrimary.offset c d₀ x
      let g := χ (ρ • GaussianPrimary.offset c w x)
      let r := (carrier x).re • a y - (carrier x).im • b y
      let s := (carrier x).re • b y + (carrier x).im • a y
      (g:ℂ)*(Complex.I*(2/((d₀:ℝ):ℂ)) * (carrier x * A y)) =
        (re x:ℂ) + Complex.I*(im x:ℂ) ∧
      g • (cov x).1 = (w:ℝ)^2 • (im x • sharp (β 0) + re x • sharp (β 1)) +
        (d₀:ℝ)^2 • (g • sharp r) ∧
      g • (cov x).2 = (w:ℝ)^2 • (-(re x • sharp (β 0)) + im x • sharp (β 1)) +
        (d₀:ℝ)^2 • (g • sharp s)

#print axioms RegisteredFineDraw

theorem registered_fine_draw (m : PolynomialMark (Fin 1) n (criticalDim n))
    (ξ : StrongDual ℝ X) (c : X) (w : Pos) (χ : X → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (unit : ∀ x : X, ‖x‖ < 1 → χ x = 1)
    (β : Fin 2 → StrongDual ℝ X) (A : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X))
    (freq : m.frequency = ξ)
    (lead : ∀ y, A y = registeredPrimaryScale (registeredPrimaryWidth w) *
      (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) :
    RegisteredFineDraw m ξ c w χ β A a b := by
  subst ξ
  unfold RegisteredFineDraw
  intro d₀ φ wave carrier cov sharp
  refine ⟨rfl,?_⟩
  intro ρ re im
  obtain ⟨_,_,rc,ic,dr,di⟩ := registered_ground_carrier m χ smooth unit ρ w c
  refine ⟨rc,ic,dr,di,?_⟩
  intro x y g r s
  let R := registeredGroundCarrier m (fun _ => 1) 1 w c false x
  let T := registeredGroundCarrier m (fun _ => 1) 1 w c true x
  have real : re x = g*R := by simp only [re,g,R,registeredGroundCarrier,mul_one]; ring
  have imag : im x = g*T := by simp only [im,g,T,registeredGroundCarrier,mul_one]; ring
  have ph := (registered_primary_frequency m w c x A (lead y)).2
  obtain ⟨first,second⟩ := registered_primary_covectors m w c x β A a b (lead y)
  rw [real,imag]
  refine ⟨?_,?_,?_⟩
  · rw [ph,Complex.ofReal_mul,Complex.ofReal_mul]
    change (g:ℂ)*((R:ℂ)+Complex.I*(T:ℂ)) = _
    ring
  · rw [first,smul_add,smul_comm g ((w:ℝ)^2),smul_comm g ((d₀:ℝ)^2),smul_add g,
      smul_smul g,smul_smul g]
  · rw [second,smul_add,smul_comm g ((w:ℝ)^2),smul_comm g ((d₀:ℝ)^2),smul_add g,
      smul_neg,smul_smul g,smul_smul g]

#print axioms registered_fine_draw

/-- Both signs use the same old grid cell. The open ball is essential
for a compact cutoff supported strictly inside it. -/
def RegisteredFineCellPair (e : OpenPartialHomeomorph M X) (z : X) (r : ℝ)
    (U V : M → Y) : Prop :=
  ∃ su : ContMDiff IM 𝓘(ℝ,Y) ∞ U,
    let mode := registeredHarmonicMode U V su
    RegisteredCutoffMode e z r mode ∧ RegisteredCutoffMode e z r mode.registered_neg_imag

#print axioms RegisteredFineCellPair

theorem registered_fine_cell_pair (e : OpenPartialHomeomorph M X) (z : X) (r : ℝ)
    (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (target : closedBall z r ⊆ e.target)
    (held : tsupport U ∪ tsupport V ⊆ e.symm '' ball z r) :
    RegisteredFineCellPair e z r U V := by
  let mode := registeredHarmonicMode U V su
  have neg : tsupport (-V) ⊆ tsupport V := by
    refine closure_mono ?_
    intro x hx
    change V x ≠ 0
    intro zero
    apply hx
    simp only [Pi.neg_apply,zero,neg_zero]
  have visible : ball z r ⊆ e.target := ball_subset_closedBall.trans target
  exact ⟨su,registered_mapped_cutoff e z r mode visible held,
    registered_mapped_cutoff e z r mode.registered_neg_imag visible
      ((union_subset_union (Subset.refl _) neg).trans held)⟩

#print axioms registered_fine_cell_pair
end RegisteredFinePrimaryMark

end RegisteredFineGridMotion

/-- The two corrections of the selected draw use one solution per step.
The same cutoff is flat on the full old mask and has visible support. -/
abbrev OriginalTerminalTemplates.registeredFineGridFieldsWith [DecidableEq L]
    (_book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r)
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} (par : PhysicalFeedbackParameters n stage)
    (floor freq : ℝ) (err : Pos) (fee solution : Fin (L₀+1) → ℝ)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms)
      (positionPrice : ℝ) (detailed : Bool) : Prop :=
    let ids₀ := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame)).choose
    let slots := registeredFineSlots ids₀
    let N := registeredFineMoments par
    let grade := fun p => registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1-p)
    let need := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1+1)
    let rect := registeredPrimaryRectangles slots N J (L₀+1)
    let gain := 7*(blockExponent stage/5120)
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let initial := ∑ q ∈ rect 0, registeredVacuumPrice n floor freq q.1 q.2
    ∀ (origins : L → X) (gridChart : L) (idx : Fin n → ℤ),
    let h₀ := site.amplitude
    let e := blockExponent stage
    let mesh : Pos := ⟨Real.sqrt (h₀^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let fineWidth : Pos := ⟨Real.sqrt (h₀^(e+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₀ := registeredPrimaryWidth fineWidth
    let mask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx
    ∃ ψ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ ψ ∧
    (∀ x ∈ tsupport mask, ψ =ᶠ[𝓝 x] fun _ => 1) ∧
    ∀ (step : Fin 2 → Pos)
      (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
      (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
      {count : ℕ}
      (packets : ∀ b : Fin 2, ∀ v : Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b),
        RadialFixedMomentPacket (arity v.1) degree count)
      {halo : ℝ}, 0 ≤ halo →
    let Node := Σ b : Fin 2, Σ i : ↥part.labels, part.chargedGridIndex rooms i (step b) × Fin count
    let center := fun a : Node => physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone := chargedVisibleClusterZone site.chart (fun a : Node => owner a.2.1.val)
      center (fun a => (rooms a.2.1.val).packet.window) halo
    let ratio := fun a : Node => (rooms a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
      (rooms a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (rooms a.2.1.val).packet.sheet
        (rooms a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
    let draw := fun a : Node => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
    (∀ a, a ∈ zone a → draw a ∉ Endpoint.spectralFailure (ratio a) (site.amplitude^par.η)) →
    ∀ key : Node,
      let i := key.2.1
      let j := key.2.2.1.1
      let c := center key
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw key))
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let ξ := field.frequency addr
    ∀ anchor ∈ tsupport mask ∩ tsupport (part.amplitude rooms i),
    let ob := site.chart (owner i.val)
    let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
    let guard := ob.target.indicator (ψ ∘ (ob.symm : X → M))
    let vals := registeredFineValues fee h₀ par.η gain initial
    let Ω := P.window ∩ ob.target
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    ∃ hc : c ∈ closedBall (rooms i.val).center (part.width i.val),
    let room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
    let physical := field.angular.physical addr (field.inside c room t)
    let β := field.angular.right addr
    let V₀ := (N₁.row c).ker
    let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : V₀)
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    ∃ χ : ℕ → X → ℝ, (∀ p, tsupport (χ p) ⊆ tsupport guard) ∧
    (∀ p, ∀ y ∈ tsupport source, χ p =ᶠ[𝓝 y] fun _ => 1) ∧
    (∀ p, (fun y => χ p y * source y) = source) ∧
    (∀ p, ContDiff ℝ ∞ (χ p)) ∧
    (∀ p < L₀, ∀ y ∈ tsupport (χ p), χ (p+1) y = 1) ∧
    tsupport guard ⊆ Ω ∧ tsupport guard ⊆ CenteredGaussianMenu.sourceInterior site (owner i.val) ∧
    (closedBall (nativeGridCenter (origins gridChart) mesh idx) (materialGridRadius n mesh)
        ⊆ (site.chart gridChart).target ∧
      ∀ x ∈ ob.symm '' tsupport guard, x ∈ (site.chart gridChart).source ∧
        site.chart gridChart x ∈ closedBall (nativeGridCenter (origins gridChart) mesh idx)
          (materialGridRadius n mesh)) ∧
    ∃ (src : ℕ → SchwartzMap X (V₀ →L[ℝ] ℂ))
      (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)),
    src 0 = 0 ∧ B 0 = 0 ∧
    let raw := field.angular.hessian addr
    let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let chirp := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    (∀ y, A 0 y = registeredPrimaryScale d₀ * (physicalSchwartzChirp 2 0 chirp y *
      (Real.exp (-Q y y) : ℂ))) ∧
    (∀ p y q, P.ordinaryKernelAction j c t 2 (A p) (B p) y q +
      Complex.I*2*((sym (a p y) q : ℂ)+Complex.I*(sym (b p y) q : ℂ)) = src p y q) ∧
    (∀ p y q, src (p+1) y q =
      -P.ordinaryDoubleKernelRemainder j c y t q d₀ (A p) (B p) (a p) (b p) (χ p)) ∧
    (∀ p : Fin (L₀+1+1),
      RegisteredFineReading (rect p) tests (src p.val) ((d₀:ℝ)^3*vals p.val) ∧
      RegisteredFineRaw (rect p) tests (src p.val) ((d₀:ℝ)^3*vals p.val)) ∧
    (∀ p : Fin (L₀+1), ∀ k ≤ grade p.val, RegisteredProfileCosts (grade p.val) k
      (A p.val) (B p.val) (a p.val) (b p.val) (solution p*h₀^(-par.η)*((d₀:ℝ)^3*vals p.val))) ∧
    let φ := fun _ : Unit => fun w => ξ (w-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let cov := fun i => ordinaryReturnCovectors c d₀ β carrier (A i) (B i) (a i) (b i)
    ∃ U V : ℕ → M → Y,
      (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) ∧ (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V i)) ∧
      (∀ i, tsupport (U i) ⊆ ob.symm '' tsupport (χ i)) ∧
      (∀ i, tsupport (V i) ⊆ ob.symm '' tsupport (χ i)) ∧
      (∀ i, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω (χ i)
        (cov i) carrier 0 0 (U i) (V i)) ∧
      let I := Finset.range (L₀+1)
      tsupport (∑ i ∈ I, U i) ⊆ ob.symm '' tsupport (χ L₀) ∧
      tsupport (∑ i ∈ I, V i) ⊆ ob.symm '' tsupport (χ L₀) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, U i) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, V i) ∧
      let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
      let realStrain := linearStrain (I:=IM) site.σ site.reference (∑ i ∈ I, U i)
      let imagStrain := linearStrain (I:=IM) site.σ site.reference (∑ i ∈ I, V i)
      let stressPaid : Prop :=
        ∃ bill : ℝ, 0 ≤ bill ∧
          bill*h₀^(-(4*C₀*(par.β+par.η))) ≤ h₀^(2:ℝ)*(err:ℝ)*(d₀:ℝ)^2 ∧
          ForcingJet J δₚ ob.target ob.target (chartTensorField ob realStrain) bill ∧
          ForcingJet J δₚ ob.target ob.target (chartTensorField ob imagStrain) bill
      match detailed with
      | false => stressPaid
      | true =>
        stressPaid ∧
        (let room₀ := rooms i.val
         let sample := radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw key)
         let menu := P.groundPacket j room₀.ground.gate room₀.ground.smoothGate room₀.ground.gateSupport
           room₀.ground.cut room₀.ground.smoothCut room₀.ground.compactCut room₀.ground.unitCut
         let mark := menu.mark sample ((fineWidth:ℝ),c)
         RegisteredFineDraw mark ξ c fineWidth room₀.ground.cut β (A 0) (a 0) (b 0)) ∧
        RegisteredFineCellPair (site.chart gridChart)
          (nativeGridCenter (origins gridChart) mesh idx) (materialGridRadius n mesh)
          (∑ p ∈ I, U p) (∑ p ∈ I, V p) ∧
        (∀ p : Fin (L₀+1),
          let amount := positionPrice*(d₀:ℝ)^2*(solution p*h₀^(-par.η)*vals p.val)
          ForcingJet J δₚ ob.target ob.target (U p.val ∘ (ob.symm : X → M)) amount ∧
          ForcingJet J δₚ ob.target ob.target (V p.val ∘ (ob.symm : X → M)) amount) ∧
        tsupport guard ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
        RegisteredFineSlowMotion ob J d₀ carrier (∑ p ∈ I, U p) (∑ p ∈ I, V p)
          (tsupport guard) h₀ (h₀^(-(4*C₀*(par.β+par.η)))) ∧
        RegisteredFineSharpClock ob (J+N) d₀ carrier (∑ p ∈ I, U p) (∑ p ∈ I, V p)
          (tsupport guard) (positionPrice*h₀^(-par.η)) ∧
        ∃ speed : ℝ, RegisteredFineGridMotion site (owner i.val) J d₀ fineWidth
          (∑ p ∈ I, U p) (∑ p ∈ I, V p) (h₀^(-(4*C₀*(par.β+par.η)))) speed

#print axioms OriginalTerminalTemplates.registeredFineGridFieldsWith

/-- The two corrections of the selected draw use one solution per step.
The same cutoff is flat on the full old mask and has visible support. -/
abbrev OriginalTerminalTemplates.registeredFineGridFields [DecidableEq L]
    (_book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r)
    {stage J L₀ dim degree : ℕ} {pow₀ : Pos} (par : PhysicalFeedbackParameters n stage)
    (floor freq : ℝ) (err : Pos) (fee solution : Fin (L₀+1) → ℝ)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms) : Prop :=
    OriginalTerminalTemplates.registeredFineGridFieldsWith (parameter:=parameter) _book
      (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀)
      par floor freq err fee solution (site:=site) (owner:=owner) rooms part 0 false

/-- The same lifted grid solution supplies both strains and, when requested,
the position and speed estimates. The cut pays for all observer changes
before the bank or the sample is chosen. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_fine_grid_positions [DecidableEq L]
    (geometry : MixedPriceGeometry atlas)
    (shell : cbk.originalOuterShell) (std : eb = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    {stage J L₀ dim a₀ material degree : ℕ} {pow₀ : Pos}
    (par : PhysicalFeedbackParameters n stage)
    (schedule : L₀ = 2*nativeGridFeedbackDepth n stage+1)
    (floor freq cG G₀ B₁ invoice : ℝ)
    (lower : 0 < floor) (high : 0 ≤ freq) (cg : 0 < cG) (hg : 0 ≤ G₀)
    (old err : Pos) :
    let ids₀ := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame)).choose
    let slots := registeredFineSlots ids₀
    let N := registeredFineMoments par
    let grade := fun p => registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1-p)
    let need := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1+1)
    let rect := registeredPrimaryRectangles slots N J (L₀+1)
    let gain := 7*(blockExponent stage/5120)
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let initial := ∑ q ∈ rect 0, registeredVacuumPrice n floor freq q.1 q.2
    RegisteredHermiteBudget ids₀ 7 J L₀ par dim pow₀ a₀ material degree →
    need+1 ≤ material →
    ∃ (limit : Pos) (fee solution : Fin (L₀+1) → ℝ) (positionPrice : ℝ),
    (∀ p, 0 ≤ fee p) ∧ (∀ p, 0 ≤ solution p) ∧ 0 ≤ positionPrice ∧ (limit:ℝ) ≤ old ∧
    ∀ detailed : Bool,
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius floor freq) →
      site.amplitude ≤ limit →
      ∀ {spectral detPrice : Pos},
      site.atlas = atlas → site.window = geometry.window →
      OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
        par spectral detPrice site.amplitude site.positive →
      (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
      ∀ {τ : ℝ} (w : Pos), (w:ℝ) = τ/128 →
      (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
      (∀ i : ↥part.labels, (rooms i.val).radius = τ/4 ∧
        part.width i.val = (rooms i.val).radius/2 ∧
        (∀ l ≤ material, PurchasedNormalRowBounds (rooms i.val).normal met l
          (rooms i.val).packet.window τ B₁ invoice) ∧
        RegisteredOffsetMap (site.G ∘ ((site.chart (owner i.val)).symm : X → M))
          need w (rooms i.val).active cG G₀ ∧
        (∀ x ∈ (site.chart (owner i.val)).target, Injective
          (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) x))) →
      OriginalTerminalTemplates.registeredFineGridFieldsWith (parameter:=parameter) cbk
        (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
        fee solution (site:=site) (owner:=owner) rooms part
        (if detailed then positionPrice else 0) detailed := by
  classical
  intro ids₀ slots N grade need rect gain C₀ initial budget bought
  have grades : ∀ p, grade p+1 ≤ need :=
    fun p => ((registered_primary_profile_orders slots N J (L₀+1)).2.1 p).2
  have one : 1 ≤ need := (Nat.succ_le_succ (Nat.zero_le (grade 0))).trans (grades 0)
  obtain ⟨ρ₀,Cχ,B₀,entry,np,_,_,_,price,_,grid⟩ :=
    registered_fine_grid_prepaid_open (h:=qFrame) (S:=S) atlas geometry par need L₀ N one
      (registered_fine_moments par).le
  let prior : Pos := ⟨min (old:ℝ) (entry:ℝ),lt_min old.property entry.property⟩
  obtain ⟨stressLimit,fee,solution,nf,ns,under,stress⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_fine_stress
      (parameter:=parameter) (cbk:=cbk) (J:=J) (dim:=dim) (a₀:=a₀) (material:=material)
      (degree:=degree) (pow₀:=pow₀) shell std par schedule floor freq Cχ cG G₀ B₀ ρ₀ B₁ invoice
      lower high cg hg np price prior (registeredFineAssemblyTolerance j₀ err) budget bought
  obtain ⟨Bβ,_,phasePay⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_fine_phase
      (parameter:=parameter) (cbk:=cbk) shell
  let D₀ := registeredFinePhasePrice J freq
  let positionPrice := registeredFinePositionPrice j₀ qFrame J cG G₀ Cχ D₀ Bβ B₁ invoice
  have npos : 0 ≤ positionPrice :=
    registered_fine_position_nonneg j₀ qFrame J cG G₀ Cχ D₀ Bβ B₁ invoice
  have start : 0 ≤ initial :=
    Finset.sum_nonneg fun q _ => registeredVacuumPrice_nonneg n floor freq q.1 q.2
  let transport := registeredFineGridTransport geometry J
  have nt : 0 ≤ transport := zero_le_one.trans (registered_fine_grid_transport_one geometry J)
  obtain ⟨capSpeed,speedPaid⟩ := budget.fine_velocity_pair (M:=M)
    fee solution nf ns initial start positionPrice npos transport nt
  let full := J+N
  let slowPrice := registeredFineSlowLiftPrice j₀ qFrame full cG G₀ Cχ freq Bβ B₁ invoice
  have slowNN : 0 ≤ slowPrice := abs_nonneg _
  let unit₁ := registeredFineValues fee 1 par.η gain initial
  let base₁ := ∑ p : Fin (L₀+1), solution p*unit₁ p.val
  let K₁ := (1+(2:ℝ)^full*(2*freq))*(slowPrice*base₁)
  have sharpGate := budget.fine_sharp_count K₁
  let capSlow : Pos := ⟨fixedSourceThreshold |K₁| ((3:ℝ)/160) 1,sharpGate.1⟩
  let limit : Pos := ⟨min (stressLimit:ℝ) (min (capSpeed:ℝ) (capSlow:ℝ)),
    lt_min stressLimit.property (lt_min capSpeed.property capSlow.property)⟩
  have belowStress : (limit:ℝ) ≤ stressLimit := min_le_left _ _
  let quoted := max positionPrice K₁
  have quotedNN : 0 ≤ quoted := npos.trans (le_max_left _ _)
  refine ⟨limit,fee,solution,quoted,nf,ns,quotedNN,
    belowStress.trans (under.trans (min_le_left _ _)),?_⟩
  intro detailed δ₀ positive tiny bank radius site owner rooms part trace early entered
    spectral detPrice same windows funded carry τ w width size receipt
  unfold OriginalTerminalTemplates.registeredFineGridFieldsWith
  intro idsG slotsG momentsG gradeG needG rectG gainG coeffG initialG
    origins gridChart idx h₀ e mesh fineWidth d₀ mask
  have enteredStress : site.amplitude ≤ stressLimit := entered.trans belowStress
  have atGrid : site.amplitude ≤ entry := enteredStress.trans (under.trans (min_le_right _ _))
  obtain ⟨ψ,smooth,flat,offer⟩ := grid (site:=site) (owner:=owner) (tensor:=j₀) (met:=met)
    (Host:=fun i => momentCore i) (law:=fun i => nativeRadialLaws (ordinaryLaw i))
    (body:=fun i => nativeRadialBodies (ordinaryBody i)) (rad:=radius)
    rooms part same windows atGrid funded carry origins gridChart idx
  refine ⟨ψ,smooth,flat,?_⟩
  intro step arity selected count packets halo haloNN Node center zone ratio draw tested
    key i j c P N₁ t field addr ξ anchor atCell ob source guard vals Ω G str
  obtain ⟨hc,room,sep,_⟩ :=
    OriginalTerminalTemplates.Anchors.registered_fine_sample (parameter:=parameter) (cbk:=cbk)
      bank rooms part trace par step arity selected packets haloNN tested key
  obtain ⟨rad,kept,purchased,position,immersion⟩ := receipt i
  have wide : 16*(33*h₀^(e/2-e/640)/128) ≤ part.width i.val := by
    rw [← size,kept,rad,width]
    exact le_of_eq (by ring)
  obtain ⟨_,unit,_,fits,narrow,within,_,short,fine,home,inside,interior,_,heldGuard,placed,inOpen,_,_,
      χ,compact,below,held,reg,cut,flatSource,identity,nested,plateau,far,_⟩ :=
    offer i wide anchor atCell c
  let cmp := original_charged_chart_displacement_near site.atlas
    ⟨site.window,site.closed,site.inside⟩
  let r₁ := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
  let z := ob anchor
  let U₀ := ball z (2*r₁)
  have sized : (w:ℝ) ≤ 1 := size.trans_le unit
  have close : (d₀:ℝ) ≤ w := narrow.trans_eq size.symm
  have radius₀ : r₁ ≤ 4*(w:ℝ) := by rw [size]; exact short
  have paid : r₁ ≤ B₀*(w:ℝ)*h₀^gain := by rw [size]; exact fine
  obtain ⟨src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,U,V,sU,sV,kU,kV,reps,
      lastU,lastV,smoothU,smoothV,amount,nn,bill,pair⟩ :=
    stress bank rooms part trace early enteredStress i j c hc t sep
      w width sized rad kept purchased position immersion
      (d₀:=d₀) (mesh:=mesh) (r₁:=r₁) (z:=z) fits within close home radius₀ paid
      χ compact held reg (fun p => cut p (grade p) (grades p)) nested far plateau
  refine ⟨hc,χ,below,flatSource,identity,reg,nested,heldGuard.trans inside,heldGuard.trans interior,placed,
    src,A,B,a,b,init,zero,seed,solve,nextRead,path,profiles,U,V,sU,sV,kU,kV,reps,
    lastU,lastV,smoothU,smoothV,?_⟩
  have strained := registered_fine_counted_tensors j₀ N₁.stress (rooms i.val).tensor_eq ob site.σ site.reference
    U V χ L₀ site.smooth smoothU smoothV lastU lastV (U₀:=U₀) isOpen_ball
    (inside.trans inter_subset_right) (held L₀) d₀ err (J:=J) (C₀:=C₀) (β:=par.β) (η:=par.η)
    site.positive nn bill pair
  cases detailed
  · exact strained
  let room₀ := rooms i.val
  let sample₀ := radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (draw key)
  let menu := P.groundPacket j room₀.ground.gate room₀.ground.smoothGate room₀.ground.gateSupport
    room₀.ground.cut room₀.ground.smoothCut room₀.ground.compactCut room₀.ground.unitCut
  let mark := menu.mark sample₀ ((fineWidth:ℝ),c)
  have active : c ∈ room₀.active := ((part.buffer i.val).2 hc).1
  have raw := P.ground_packet_at j room₀.ground.smoothGate room₀.ground.gateSupport
    room₀.ground.smoothCut room₀.ground.compactCut room₀.ground.unitCut c room
    (room₀.ground.plateau c (subset_closure active)).eq_of_nhds sample₀
  have damp : mark.damping = markHessianForm (field.angular.hessian addr)
      (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM := raw.2.2.1
  have spin : mark.chirp = markHessianForm (field.angular.hessian addr)
      (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM := raw.2.2.2.1
  have first := registered_fine_draw mark ξ c fineWidth room₀.ground.cut
    room₀.ground.smoothCut room₀.ground.unitCut (field.angular.right addr) (A 0) (a 0) (b 0)
    raw.1 (by intro y; rw [damp,spin]; exact seed y)
  have cell := registered_fine_cell_pair (site.chart gridChart)
    (nativeGridCenter (origins gridChart) mesh idx) (materialGridRadius n mesh)
    _ _ smoothU placed.1
    ((union_subset lastU lastV).trans ((image_mono (below L₀)).trans inOpen))
  refine ⟨strained,first,cell,?_⟩
  have fit : (w:ℝ) ≤ 2*τ := by linarith only [width,w.2]
  have rows := purchased (need+1) bought
  obtain ⟨domain,geo⟩ := registered_offset_owner_geometry (J:=need) (w:=w) (rooms i.val) fit
    (fun y hy => immersion y (N₁.inside hy)) rows position
  have sample : U₀ ⊆ (rooms i.val).active := fun _ hx => ((part.buffer i.val).2 (home hx)).1
  have dom : U₀ ⊆ N₁.domain := fun _ hx => P.inDomain (inside hx).1
  have profileOrder := registered_primary_profile_orders slots N J (L₀+1)
  have order : J+1 ≤ need+1 :=
    (Nat.succ_le_succ (profileOrder.2.1 0).1).trans ((grades 0).trans (Nat.le_succ need))
  obtain ⟨frequency,rightPaid,phase⟩ := phasePay bank rooms part trace floor freq early i j c hc t
  let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
  let φ := fun _ : Unit => fun x => ξ (x-c)
  let wave := fun _ : Unit => (d₀:ℝ)^2
  let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
  have osc : ForcingJet (J+1) δₚ U₀ U₀ carrier D₀ := phase J d₀ U₀ U₀
  have jets (p : Fin (L₀+1)) :=
    registered_fine_positions (site:=site) (o:=owner i.val)
      (J:=J) (d₀:=d₀) (δₚ:=δₚ) (h₀:=h₀) (η:=par.η)
      N₁ j₀ met c (P.inDomain room) (rooms i.val).tensor_eq (congrFun (rooms i.val).metric_eq c)
      geo (U₀:=U₀) isOpen_ball inside sample dom (inside.trans inter_subset_left) order
      fits close (close.trans sized) fit rfl cg hg rows (field.angular.right addr) carrier rightPaid osc
      A B a b χ grade solution vals p (profileOrder.2.1 p.val).1
      (cut p.val (grade p.val) (grades p.val)).2 (held p.val)
      (profiles p) (U p.val) (V p.val) (kU p.val) (kV p.val) (reps p.val)
  have speedEntry : h₀ ≤ capSpeed :=
    entered.trans ((min_le_right _ _).trans (min_le_left _ _))
  have slowEntry : h₀ ≤ capSlow :=
    entered.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ownerAtlas : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val))
      (site.center (owner i.val)) site.scale
  have visits (p : Fin (L₀+1)) : full ≤ grade p.val :=
    (registered_fine_visit_order slots N J L₀ p).1
  have fullOrder : full+1 ≤ need+1 :=
    (Nat.succ_le_succ (visits 0)).trans ((grades 0).trans (Nat.le_succ need))
  have envelopes (p : Fin (L₀+1)) :=
    registered_fine_slow_fields (site:=site) (o:=owner i.val)
      (J:=full) (d₀:=d₀) (h₀:=h₀) (η:=par.η)
      N₁ j₀ met c (P.inDomain room) (rooms i.val).tensor_eq (congrFun (rooms i.val).metric_eq c)
      geo (U₀:=U₀) isOpen_ball inside sample dom (inside.trans inter_subset_left) fullOrder
      fits close (close.trans sized) fit cg hg rows (field.angular.right addr) ξ rightPaid frequency
      A B a b χ grade solution vals p (visits p)
      (cut p.val (grade p.val) (grades p.val)).2
      (profiles p) (U p.val) (V p.val) (reps p.val)
  obtain ⟨speed,speedNN,speedCount,uJet,vJet⟩ :=
    speedPaid h₀ site.positive site.small speedEntry ob U V d₀ (fun p => (jets p).2.2)
  have heldOwner : ob.symm '' tsupport (χ L₀) ⊆ site.window (owner i.val) := by
    rintro _ ⟨y,hy,rfl⟩
    exact (interior_subset (interior (held L₀ hy))).2
  have sharp := registered_fine_slow_velocity_sharp (M:=M) (J:=full) (ℓ:=L₀) par
    fee solution nf ns initial start slowPrice freq slowNN h₀ site.positive site.small
    ob ownerAtlas U V d₀ (close.trans sized) c ξ frequency (O:=U₀)
    isOpen_ball (inside.trans inter_subset_right) envelopes
  have sharpPaid := sharpGate.2 h₀ site.positive slowEntry
  have slowMotion : RegisteredFineSlowMotion ob J d₀ carrier
      (∑ p ∈ Finset.range (L₀+1), U p) (∑ p ∈ Finset.range (L₀+1), V p)
      (tsupport guard) h₀ (h₀^(-(4*C₀*(par.β+par.η)))) := by
    refine ⟨U₀,K₁*h₀^(-par.η),isOpen_ball,heldGuard,inside.trans inter_subset_right,
      sharp.2.1,sharpPaid,?_⟩
    intro W tab l u₁ v₁ B₂ opened sub eq k hk
    exact sharp.2.2 tab l u₁ v₁ opened sub eq k (hk.trans (Nat.le_add_right J N))
  have sharpLe : K₁*h₀^(-par.η) ≤ quoted*h₀^(-par.η) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg site.positive.le _)
  refine ⟨?_,heldGuard.trans home,slowMotion,?_,speed,?_⟩
  · intro p amount₁
    obtain ⟨re,im⟩ := (jets p).2.2
    have positive := (registered_fine_values_sharp par fee solution nf ns h₀ initial
      site.positive site.small start).1 p.val
    have cost : positionPrice*(d₀:ℝ)^2*(solution p*h₀^(-par.η)*vals p.val) ≤ amount₁ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left positionPrice K₁) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (ns p) (Real.rpow_nonneg site.positive.le _)) positive.1)
    exact ⟨re.increase cost,im.increase cost⟩
  · refine ⟨U₀,isOpen_ball,heldGuard,inside.trans inter_subset_right,sharp.2.1.trans sharpLe,?_⟩
    intro W tab l eqU eqV B₀ opened sub eq k hk
    have pair := sharp.2.2 tab l eqU eqV opened sub eq k hk
    exact ⟨pair.1.increase sharpLe,pair.2.increase sharpLe⟩
  exact registered_fine_grid_motion geometry site (owner i.val) same windows J fineWidth
    _ _ smoothU smoothV (lastU.trans heldOwner) (lastV.trans heldOwner)
    (count:=h₀^(-(4*C₀*(par.β+par.η)))) (Real.rpow_nonneg site.positive.le _)
    speedNN speedCount (close.trans sized) uJet vJet

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_fine_grid_positions

/-- On each occupied old cell, use the very same lattice entry and draw
for the spectral test and for both actual strain tensors. The radius,
cutoffs, derivative losses and tensor price are paid before the bank. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_fine_grid_stress [DecidableEq L]
    (geometry : MixedPriceGeometry atlas)
    (shell : cbk.originalOuterShell) (std : eb = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    {stage J L₀ dim a₀ material degree : ℕ} {pow₀ : Pos}
    (par : PhysicalFeedbackParameters n stage)
    (schedule : L₀ = 2*nativeGridFeedbackDepth n stage+1)
    (floor freq cG G₀ B₁ invoice : ℝ)
    (lower : 0 < floor) (high : 0 ≤ freq) (cg : 0 < cG) (hg : 0 ≤ G₀)
    (old err : Pos) :
    let ids₀ := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=qFrame)).choose
    let slots := registeredFineSlots ids₀
    let N := registeredFineMoments par
    let grade := fun p => registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1-p)
    let need := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (L₀+1+1)
    let rect := registeredPrimaryRectangles slots N J (L₀+1)
    let gain := 7*(blockExponent stage/5120)
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let initial := ∑ q ∈ rect 0, registeredVacuumPrice n floor freq q.1 q.2
    RegisteredHermiteBudget ids₀ 7 J L₀ par dim pow₀ a₀ material degree →
    need+1 ≤ material →
    ∃ (limit : Pos) (fee solution : Fin (L₀+1) → ℝ),
    (∀ p, 0 ≤ fee p) ∧ (∀ p, 0 ≤ solution p) ∧ (limit:ℝ) ≤ old ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius floor freq) →
      site.amplitude ≤ limit →
      ∀ {spectral detPrice : Pos},
      site.atlas = atlas → site.window = geometry.window →
      OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
        par spectral detPrice site.amplitude site.positive →
      (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
      ∀ {τ : ℝ} (w : Pos), (w:ℝ) = τ/128 →
      (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
      (∀ i : ↥part.labels, (rooms i.val).radius = τ/4 ∧
        part.width i.val = (rooms i.val).radius/2 ∧
        (∀ l ≤ material, PurchasedNormalRowBounds (rooms i.val).normal met l
          (rooms i.val).packet.window τ B₁ invoice) ∧
        RegisteredOffsetMap (site.G ∘ ((site.chart (owner i.val)).symm : X → M))
          need w (rooms i.val).active cG G₀ ∧
        (∀ x ∈ (site.chart (owner i.val)).target, Injective
          (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) x))) →
      OriginalTerminalTemplates.registeredFineGridFields (parameter:=parameter) cbk
        (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree) (pow₀:=pow₀) par floor freq err
        fee solution (site:=site) (owner:=owner) rooms part := by
  intro ids₀ slots N grade need rect gain C₀ initial budget bought
  obtain ⟨limit,fee,solution,positionPrice,nf,ns,_,under,offer⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_fine_grid_positions
      (parameter:=parameter) (cbk:=cbk) (J:=J) (dim:=dim) (a₀:=a₀) (material:=material)
      (degree:=degree) (pow₀:=pow₀) geometry shell std par schedule floor freq cG G₀ B₁ invoice
      lower high cg hg old err budget bought
  exact ⟨limit,fee,solution,nf,ns,under,offer false⟩

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_fine_grid_stress

end RegisteredReadPaid

end RegisteredFineShell

/-- Preserve every clause of the ordinary payment when extra numerical
bounds are recorded on its witnesses. -/
abbrev registeredKeptDegree
    (record : Option (∀ k, PhysicalFeedbackParameters n k → ℕ → Pos → ℕ → ℕ → ℕ → Prop))
    (k : ℕ) (par : PhysicalFeedbackParameters n k) (d : ℕ) (power : Pos)
    (a material degree : ℕ) (paid : Prop) : Prop :=
  match record with
  | none => paid
  | some read => paid ∧ read k par d power a material degree

set_option maxHeartbeats 42000000 in
/-- Take the degree receipt and the tail receipt of one and the same
table. No bound on the material order is inferred from angular degree. -/
theorem registered_guarded_stage
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    (geometry : MixedPriceGeometry atlas)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model))
    (basis : Module.Basis (Fin n) ℝ Model)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ : ℕ → ℕ)
    (k m : ℕ) (early : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos)
    (d : ℕ) (power : Pos) (a trunc extra material degree : ℕ) (required : ℝ) :
    let reserve := registeredPrimaryReserve ids (N k) (J k) (ℓ k+1)
    let top := fun i => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N i) (J i) (ℓ i+1+1)
    let par := registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k m early (registeredReservedSeed det reserve) d power
    (9/8:ℝ) < par.β*((a:ℝ)+1) →
    registeredIntegralDepth n a (extra+a+5) trunc + 1 ≤ material →
    registeredStageDemand (some top) k required < ((degree+1:ℕ):ℝ)*par.β →
    RegisteredHermiteBudget ids (N k) (J k) (ℓ k) par d power a material degree := by
  intro reserve top par large depth gap
  let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) (N k) (J k) (ℓ k+1)
  have angular := registered_elected_degree_covers ids N J (fun i => ℓ i+1) k par degree required gap
  have mem : (need,need+1) ∈ registeredPrimaryRectangles ids (N k) (J k) (ℓ k+1) 0 :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have degreeOK : need+1 ≤ degree := (angular.2.2 0 _ mem).2
  -- The count loss is definitionally independent of the late coefficients.
  have pay := registered_guarded_table_loss (q:=criticalDim n-n)
    (registeredMaterialTensor n) dual basis geometry ids (N k) (J k) (ℓ k) k m
    early early det d power 1 1 0 1 1 1 1
  have order : need ≤ a := pay.2.1 a large
  have low : registeredIntegralDepth n a (extra+a+5) (trunc-trunc) ≤
      registeredIntegralDepth n a (extra+a+5) trunc :=
    (registered_integral_depth_schedule n a (extra+a+5) trunc).2.2 trunc le_rfl
  rw [Nat.sub_self,registeredIntegralDepth] at low
  have fits : need+1 ≤ material := (Nat.succ_le_succ
    ((order.trans ((Nat.le_add_left a extra).trans (Nat.le_add_right _ 5))).trans low)).trans depth
  refine ⟨order,degreeOK,fits,?_,pay.1,pay.2.2⟩
  intro i
  have fit := (registered_primary_rectangles_fit ids (N k) (J k) (ℓ k)).2 i
  exact ⟨fit.2.2.1.trans fit.1,fit.2.2.2.1.trans fit.1⟩

#print axioms registered_guarded_stage

/-- Observing the actual primary at its own width uses the same four
count payments at every jet order. Only its finite coefficient changes. -/
theorem RegisteredHermiteBudget.primary_width
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    (tags : ℕ) (sample shape freq chart : ℝ≥0) (r s : ℕ) (hs : s ≤ ℓ+1) :
    let rate := registeredPrimaryWidthRate (primaryGridCountRate n tags 2 2)
      sample shape freq chart r 0
    (registeredPrimaryReserve ids N J ℓ:ℝ)*par.β + (s:ℝ)*par.η +
      4*(rate.loss:ℝ)*(par.β+par.η) ≤ 1/160 := by
  intro rate
  let C := (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)
  have le : rate.loss ≤ C := by
    dsimp only [rate]
    rw [registered_primary_width_loss]
    change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)
    exact le_add_of_nonneg_right (zero_le _)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr le) (by norm_num : (0:ℝ) ≤ 4))
    (add_nonneg par.beta_pos.le par.eta_pos.le))).trans (paid.2.2.2.2.2 s hs)

#print axioms RegisteredHermiteBudget.primary_width

/-- At either receiving width the full velocity coefficient stays in
the constant, while all four velocity powers, moments and spectral
losses fit within the same purchased exponent. -/
theorem RegisteredHermiteBudget.velocity_product
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    (tags : ℕ) (sample shape freq chart : ℝ≥0) (r s : ℕ) (hs : s ≤ ℓ+1)
    (R : Fin (ℓ+1) → ℝ) (p : Fin (ℓ+1) → ℕ) (h H δ : ℝ)
    (hp : 0 < h) (small : h ≤ 1) (hn : 0 ≤ H) (one : ∀ i, 1 ≤ R i)
    (orders : ∀ i, p i ≤ (registeredPrimaryRectangles ids N J ℓ i).sup Prod.fst)
    (step : ∀ i, ∀ b : ℕ, (R i)^b ≤ H^b*h^(-((b:ℝ)*par.β))) :
    let rate := registeredPrimaryWidthRate (primaryGridCountRate n tags 2 2)
      sample shape freq chart r 0
    (∏ i, (R i)^(p i))*(h^(-par.η))^s*(rate.value h δ (par.β+par.η) 0)^4 ≤
      H^(registeredPrimaryReserve ids N J ℓ)*h^(-(1:ℝ)/160)*(rate.coefficient:ℝ)^4 := by
  intro rate
  have moments := registered_slot_product_joint (registeredPrimaryRectangles ids N J ℓ) R p h H
    par.β par.η (rate.loss:ℝ) s hp small hn one orders step
    (paid.primary_width tags sample shape freq chart r s hs)
  have vel : (rate.value h δ (par.β+par.η) 0)^4 =
      (rate.coefficient:ℝ)^4*h^(-(4*(rate.loss:ℝ)*(par.β+par.η))) := by
    simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    rw [show -(rate.loss:ℝ)*(par.β+par.η)*((4:ℕ):ℝ) =
      -(4*(rate.loss:ℝ)*(par.β+par.η)) by push_cast; ring]
  rw [vel,mul_comm ((rate.coefficient:ℝ)^4),← mul_assoc]
  exact mul_le_mul_of_nonneg_right moments (pow_nonneg rate.coefficient.property 4)

#print axioms RegisteredHermiteBudget.velocity_product

/-- The integral observation for the auxiliary block covers the Hermite
request and the spare derivative, with the whole original margin. -/
theorem RegisteredHermiteBudget.integral_observation
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    {L : Type*} [Fintype L] {atlas : BufferedScalarAtlas L n M} {B : TransferBlock} {m : ℕ}
    (obs : CorrectionSourceObservation atlas B (max m (max 1 material+514))) :
    let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
    ∀ j ≤ need+1+514, CorrectionSourceObservation atlas B j := by
  intro need j hj
  have fits : need+1 ≤ material := paid.2.2.1
  exact registered_integral_observation_lower obs
    (hj.trans ((Nat.add_le_add_right (fits.trans (le_max_right 1 material)) 514).trans
      (le_max_right _ _)))

#print axioms RegisteredHermiteBudget.integral_observation

/-- The elected Hermite budget pays for the additional projection
derivative, including the annular order N, on the same cell. -/
theorem RegisteredHermiteBudget.purchased_rows
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
    {D₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n) F e σ}
    {Z : Set (CriticalEmbedding.E n)} {y : CriticalEmbedding.E n} {t B I : ℝ}
    (budget : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    (paid : RegisteredMaterialWindow true D₁ Z y t t material B I)
    {w : Pos} (width : (w:ℝ) = t/128) :
    let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
    let K := registeredMaterialInversePrice n material B I
    PurchasedNormalRowBounds D₁ (registeredStressCoordinateMetric n) (N+1) Z
      (128*(w:ℝ)) (B+1) K ∧
    ∀ j ≤ need, PurchasedNormalRowBounds D₁ (registeredStressCoordinateMetric n) (j+1) Z
      (128*(w:ℝ)) (B+1) K := by
  intro need K
  have enough : need+1 ≤ material := budget.2.2.1
  have lower : N ≤ need := (Nat.le_add_left _ _).trans (budget.2.2.2.1 0).1
  rw [show 128*(w:ℝ) = t by rw [width]; ring]
  exact ⟨paid.2.2.2 (N+1) ((Nat.succ_le_succ lower).trans enough),
    fun j hj => paid.2.2.2 (j+1) ((Nat.succ_le_succ hj).trans enough)⟩

#print axioms RegisteredHermiteBudget.purchased_rows

/-- Read all late projection jets on the installed material window. -/
theorem registered_fine_purchased_rows
    {k : ℕ} {P : PhysicalFeedbackParameters n k} {material : ℕ}
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
    {D₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n) F e σ}
    {Z : Set (CriticalEmbedding.E n)} {y : CriticalEmbedding.E n} {t B I : ℝ}
    (enough : registeredFineNeed (M:=M) P + 1 ≤ material)
    (paid : RegisteredMaterialWindow true D₁ Z y t t material B I)
    {w : Pos} (width : (w:ℝ) = t/128) :
    let need := registeredFineNeed (M:=M) P
    let K := registeredMaterialInversePrice n material B I
    ∀ j ≤ need, PurchasedNormalRowBounds D₁ (registeredStressCoordinateMetric n) (j+1) Z
      (128*(w:ℝ)) (B+1) K := by
  intro need K j hj
  rw [show 128*(w:ℝ) = t by rw [width]; ring]
  exact paid.2.2.2 (j+1) ((Nat.succ_le_succ hj).trans enough)

#print axioms registered_fine_purchased_rows

section RegisteredActualFineFlight

local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option backward.isDefEq.respectTransparency false

/-- The retained order in the failed-stage budget pays for the full
fine flight. The extra derivative of every gate fits at the same grade. -/
theorem registered_fine_flight_orders {k : ℕ} (par : PhysicalFeedbackParameters n k)
    {q trunc tail p material : ℕ}
    (budget : (9/8:ℝ) < par.β*((q:ℝ)+1) ∧
      RegisteredSourceFields true (0 < trunc) (registeredFineNeed (M:=M) par+1 ≤ q) ∧
      registeredIntegralDepth n q (tail+q+5) trunc + p ≤ material ∧
      registeredIntegralDepth n q (tail+q+5) trunc + 1 ≤ material) :
    let ids := registeredFineSlots (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
      (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let depth := nativeGridFeedbackDepth n k
    let J := quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1))) depth 0+3
    let L₀ := 2*depth+1
    let grade := fun i => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (registeredFineMoments par) J (L₀+1-i)
    let need := registeredFineNeed (M:=M) par
    1 ≤ need ∧ need+1 ≤ material ∧ ∀ i, grade i+1 ≤ need := by
  intro ids depth J L₀ grade need
  have top : ∀ i, grade i+1 ≤ need := fun i =>
    ((registered_primary_profile_orders ids (registeredFineMoments par) J (L₀+1)).2.1 i).2
  have lower := registered_tail_depth n q (tail+q+5) trunc
  have fit : q ≤ material :=
    (((Nat.le_add_left q tail).trans (Nat.le_add_right _ 5)).trans lower).trans
      ((Nat.le_add_right _ 1).trans budget.2.2.2)
  have paid : need+1 ≤ q := budget.2.1.2
  exact ⟨(Nat.le_add_left 1 (grade 0)).trans (top 0),paid.trans fit,top⟩

#print axioms registered_fine_flight_orders

/-- The grid and the solution use the same failed state, normal rows
and active set. The source observation on the original block supplies
immersion on the full chart target. -/
theorem RegisteredFailedStage.registered_fine_flight
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    {weightL α : ℝ} (hα : 0 < α) (par : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas) (chart : L → M)
    (charted : ∀ o, (atlas.chart o).toPartialEquiv = extChartAt IM (chart o))
    (covering : ∀ o, originalCutoffBody atlas chart o ⊆ interior (geometry.window o))
    (phase : L → (ℕ⊕ℕ) → X → ℝ) (wave : L → (ℕ⊕ℕ) → ℝ)
    (prices : ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity)
    {material base : ℕ} {aux : ℕ → TransferBlock}
    (enough : registeredFineNeed (M:=M) par+1 ≤ material)
    (sourceHere : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage base failed.state)
    (integral : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux)
      g Fout μ weightL α room failed.stage
      (max (chosen.block (failed.stage+1)).grade (max 1 material+514)) failed.state) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage par.β par.beta_pos.le par.fine_width failed.state phase wave
    let ε := blockExponent failed.stage
    let t := (1+32:ℝ)*site.amplitude^(ε/2-par.β-(ε/640-par.β))
    let need := registeredFineNeed (M:=M) par
    ∀ (w : Pos), (w:ℝ) = t/128 →
    site.atlas = atlas ∧ site.window = geometry.window ∧
    (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) ∧
    (w:ℝ) = 33*site.amplitude^(ε/2-ε/640)/128 ∧ (w:ℝ) ≤ 1 ∧
    ∀ {o : L} {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
      {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ} {x : M}
      (R : OriginalSpatialSiteRoom (h:=criticalDim n-n) site o (registeredMaterialTensor n)
        (registeredStressCoordinateMetric n) law body rad x) {u B I : ℝ},
      R.radius = t/4 → u = R.radius/2 → R.active ⊆ site.obs o →
      RegisteredMaterialWindow true R.normal R.packet.window R.center t t material B I →
      let ob := site.chart o
      16*(33*site.amplitude^(ε/2-ε/640)/128) ≤ u ∧
      (∀ l ≤ material, PurchasedNormalRowBounds R.normal (registeredStressCoordinateMetric n) l
        R.packet.window t (B+1) (registeredMaterialInversePrice n material B I)) ∧
      RegisteredOffsetMap (site.G ∘ (ob.symm : X → M)) need w R.active (α^2) (max weightL 1) ∧
      ∀ z ∈ ob.target, Injective (fderiv ℝ (site.reference ∘ (ob.symm : X → M)) z) := by
  intro site ε t need w width
  have order : need+1 ≤ max (chosen.block (failed.stage+1)).grade (max 1 material+514) :=
    enough.trans (((le_max_right 1 material).trans (Nat.le_add_right _ 514)).trans (le_max_right _ _))
  obtain ⟨scale,unit,_,active⟩ := registered_offset_active_source
    (J:=need) (aux:=aux) geometry smooth hμ hμ₁ hα par failed.standard
    (prices.prices failed.stage).2.1 order integral phase wave w width
  refine ⟨rfl,rfl,fun o => (registered_part_carried atlas chart charted o).trans
    ((covering o).trans interior_subset),scale,unit,?_⟩
  intro o Host law body rad x R u B I radius kept seen window ob
  refine ⟨?_,window.2.2.2,active o R.active seen,
    registered_sheet_immersion sourceHere geometry small smooth hμ hμ₁ par phase wave o⟩
  have exactWidth : u = 16*(w:ℝ) := by rw [kept,radius,width]; ring
  exact ((congrArg (fun a : ℝ => 16*a) scale).symm.trans exactWidth.symm).le

#print axioms RegisteredFailedStage.registered_fine_flight

end RegisteredActualFineFlight



section RegisteredActualFineCount
open Metric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000

/-- The count covers the alphabet of any occupied cell. The point used
to read the alphabet may differ from the point of observation. -/
theorem registered_fine_palette_count
    {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (c : Cut) (hit : (tsupport (G.partition c)).Nonempty) :
    ((G.palette c).card:ℝ) ≤ (cover.countRate:ℝ)*site.amplitude^(-(cover.loss:ℝ)) := by
  obtain ⟨p,hp⟩ := hit
  obtain ⟨pool,price,held⟩ := rooms p
  exact (Nat.cast_le.mpr (Finset.card_le_card (held c hp))).trans price

#print axioms registered_fine_palette_count

/-- Count only the native balls containing the same point. The multiplier
is two for the quadratic pair and eight for the general harmonic count. -/
theorem registered_fine_active_count
    {L Cut Idx : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (o : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (x : M) (cells : Finset Cut)
    (hit : ∀ c ∈ cells, (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) x ∈ closedBall (nativeGridCenter (o (G.origin c)) mesh (idx c))
        (materialGridRadius n mesh))
    (A : Finset Idx) (mult : ℕ)
    (count : A.card ≤ ∑ c ∈ cells, mult*(G.palette c).card) :
    let B := registeredClosedMultiplicity n (Fintype.card L)
    (A.card:ℝ) ≤ (B*(mult:ℝ)*(cover.countRate:ℝ))*site.amplitude^(-(cover.loss:ℝ)) := by
  intro B
  let coord := fun l : L => (fun j => ((mesh:ℝ)⁻¹ • (site.chart l x - o l)) j)
  have size : (cells.card:ℝ) ≤ B := by
    apply primary_grid_card_of_real_coordinate_bounds cells G.origin idx distinct coord
      (show 0 ≤ Real.sqrt (n:ℝ)+1 by positivity)
    intro c hc
    apply primaryGrid_coordinate_bound (o (G.origin c)) (site.chart (G.origin c) x) mesh (idx c)
    intro j
    have h := (hit c hc).2
    rw [mem_closedBall,dist_eq_norm,materialGridRadius,mul_comm (Real.sqrt (n:ℝ)+1)] at h
    simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (site.chart (G.origin c) x - nativeGridCenter (o (G.origin c)) mesh (idx c)) j).trans h
  let bound := (cover.countRate:ℝ)*site.amplitude^(-(cover.loss:ℝ))
  have nn : 0 ≤ bound := mul_nonneg cover.countRate.2 (Real.rpow_nonneg site.positive.le _)
  calc
    _ ≤ ∑ c ∈ cells, (mult:ℝ)*((G.palette c).card:ℝ) := by exact_mod_cast count
    _ ≤ ∑ _c ∈ cells, (mult:ℝ)*bound := Finset.sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left
        (registered_fine_palette_count (site:=site) (phase:=phase) (wave:=wave) G cover rooms c
          (hit c hc).1) (Nat.cast_nonneg _)
    _ = (cells.card:ℝ)*((mult:ℝ)*bound) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ B*((mult:ℝ)*bound) := mul_le_mul_of_nonneg_right size (mul_nonneg (Nat.cast_nonneg _) nn)
    _ = _ := by unfold bound; ring

#print axioms registered_fine_active_count

/-- Choose this threshold together with the other entries of the stage,
before seeing the amplitude. For a single occupied alphabet take scale one.
For active harmonics use the fixed closed-ball multiplicity times the
number of harmonics per letter. -/
theorem registered_fine_count_entry
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (hn : 0 < n)
    (tags slots d : ℕ) (power : Pos) (scale : ℝ) :
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    let rate := ((samplingGridCountRate n (tags*slots) 2 (fun _ : Unit => d) (fun _ => power)).coefficient:ℝ)
    ∃ entry : Pos, ∀ a : ℝ, 0 < a → a ≤ entry →
      ∀ q : ℕ, (q:ℝ) ≤ scale*rate*a^(-(C₀*(par.β+par.η))) →
        (q:ℝ) ≤ a^(-(4*C₀*(par.β+par.η))) := by
  intro C₀ rate
  have cp : 0 < C₀ := by
    dsimp only [C₀]
    rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_ofNat]
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    exact add_pos_of_pos_of_nonneg (mul_pos np (by norm_num))
      (finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)).property
  let gap := 3*C₀*(par.β+par.η)
  have gp : 0 < gap :=
    mul_pos (mul_pos (by norm_num) cp) (add_pos par.beta_pos par.eta_pos)
  let K := |scale*rate|
  have nn : 0 ≤ K := abs_nonneg _
  have cut := fixedSourceThreshold_spec nn gp one_pos
  refine ⟨⟨_,cut.1⟩,?_⟩
  intro a hp below q paid
  have small : K*a^gap ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      cut.2.2 a 1 hp below one_pos le_rfl 1 le_rfl K nn le_rfl
  calc
    _ ≤ scale*rate*a^(-(C₀*(par.β+par.η))) := paid
    _ ≤ K*a^(-(C₀*(par.β+par.η))) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hp.le _)
    _ = (K*a^gap)*a^(-(4*C₀*(par.β+par.η))) := by
      rw [mul_assoc,← Real.rpow_add hp,
        show gap + -(4*C₀*(par.β+par.η)) = -(C₀*(par.β+par.η)) by unfold gap; ring]
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) small

#print axioms registered_fine_count_entry

end RegisteredActualFineCount

section RegisteredLocalFineSum
open Metric Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000

/-- The stored count receipt can be used after the choice of the box,
the alphabet and the observation point. -/
theorem registered_fine_harmonic_count_paid
    {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M} {i : Fin 2}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i.castSucc Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (o : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (x : M) (A : Finset (Fin G.count))
    (single : ∀ a ∈ A, (mixedGridLabel G.labels a).support.card ≤ 1)
    (hit : ∀ a ∈ A,
      let c := mixedGridCell G.labels a
      (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) x ∈ closedBall (nativeGridCenter (o (G.origin c)) mesh (idx c))
        (materialGridRadius n mesh)) :
    (A.card:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))) := by
  let cells := A.image (mixedGridCell G.labels)
  have placed : ∀ a ∈ A, mixedGridCell G.labels a ∈ cells :=
    fun _ ha => Finset.mem_image_of_mem _ ha
  have live : ∀ c ∈ cells, (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) x ∈ closedBall (nativeGridCenter (o (G.origin c)) mesh (idx c))
        (materialGridRadius n mesh) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    exact hit a ha
  have counted := registered_fine_active_count (site:=site) (phase:=phase) (wave:=wave)
    G cover rooms o mesh idx distinct x cells live A 8 (G.harmonic_count A cells single placed)
  apply ticket A.card
  simpa only [amount,loss,show ((8:ℕ):ℝ) = 8 by norm_num] using counted

#print axioms registered_fine_harmonic_count_paid

@[reducible] private local instance registeredFineLocalFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFineLocalFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- The full sum can be differentiated on the chart using the finite
set active at each point separately. No bound on the total number of
lattice entries is used. -/
theorem registered_fine_local_sum {Idx : Type*} [Fintype Idx]
    (R T : Idx → X → ChartForm X) {O : Set X} (op : IsOpen O)
    (d₀ err : Pos) {J : ℕ} {h₀ C₀ β η : ℝ} (hp : 0 < h₀) :
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    let cap := h₀^(2:ℝ)*(err:ℝ)*(d₀:ℝ)^2
    (∀ i, ∃ fee : ℝ, 0 ≤ fee ∧ fee*h₀^(-(4*C₀*(β+η))) ≤ cap ∧
      ForcingJet J δₚ O O (R i) fee ∧ ForcingJet J δₚ O O (T i) fee) →
    (∀ z ∈ O, ∃ A : Finset Idx, (A.card:ℝ) ≤ h₀^(-(4*C₀*(β+η))) ∧
      ∀ i, z ∈ tsupport (R i) ∪ tsupport (T i) → i ∈ A) →
    ForcingJet J δₚ O O (fun x => ∑ i, R i x) cap ∧
    ForcingJet J δₚ O O (fun x => ∑ i, T i x) cap := by
  classical
  intro δₚ cap each active
  have nc : 0 ≤ cap := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hp.le _) err.property.le) (sq_nonneg _)
  have sr : ContDiffOn ℝ ∞ (fun x => ∑ i, R i x) O :=
    ContDiffOn.sum (s:=Finset.univ) fun i _ => (each i).choose_spec.2.2.1.smooth
  have st : ContDiffOn ℝ ∞ (fun x => ∑ i, T i x) O :=
    ContDiffOn.sum (s:=Finset.univ) fun i _ => (each i).choose_spec.2.2.2.smooth
  have point (k : ℕ) (hk : k ≤ J) (z : X) (hz : z ∈ O) :
      (δₚ:ℝ)^k*‖iteratedFDeriv ℝ k (fun x => ∑ i, R i x) z‖ ≤ cap ∧
      (δₚ:ℝ)^k*‖iteratedFDeriv ℝ k (fun x => ∑ i, T i x) z‖ ≤ cap := by
    obtain ⟨A,card,support⟩ := active z hz
    have stable : ∀ᶠ x in 𝓝 z, ∀ i, i ∉ A → R i x = 0 ∧ T i x = 0 := by
      apply eventually_all.mpr
      intro i
      by_cases hi : i ∈ A
      · exact Eventually.of_forall fun _ no => (no hi).elim
      have offR : z ∉ tsupport (R i) := fun h => hi (support i (Or.inl h))
      have offT : z ∉ tsupport (T i) := fun h => hi (support i (Or.inr h))
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp offR,
        notMem_tsupport_iff_eventuallyEq.mp offT] with x rx tx
      exact fun _ => ⟨rx,tx⟩
    have re : (fun x => ∑ i, R i x) =ᶠ[𝓝 z] (fun x => ∑ i ∈ A, R i x) := by
      filter_upwards [stable] with x hx
      symm
      exact Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => (hx i hi).1)
    have im : (fun x => ∑ i, T i x) =ᶠ[𝓝 z] (fun x => ∑ i ∈ A, T i x) := by
      filter_upwards [stable] with x hx
      symm
      exact Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => (hx i hi).2)
    have paid := registered_fine_assembly_sum A R T op d₀ err (J:=J)
      (C₀:=C₀) (β:=β) (η:=η) hp card (fun i _ => each i)
    rw [(re.iteratedFDeriv ℝ k).eq_of_nhds,(im.iteratedFDeriv ℝ k).eq_of_nhds]
    exact ⟨paid.1.budget.2.2 k hk z hz,paid.2.budget.2.2 k hk z hz⟩
  exact ⟨⟨sr,sr.of_le (by simp),nc,fun k hk z hz => (point k hk z hz).1⟩,
    ⟨st,st.of_le (by simp),nc,fun k hk z hz => (point k hk z hz).2⟩⟩

#print axioms registered_fine_local_sum

end RegisteredLocalFineSum


section RegisteredFineActiveAnchor
open Metric MeasureTheory Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 48000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096

variable {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
  {U : MixedPhysicalWeight (ℕ⊕ℕ) n M}

/-- The actual body already lies in the chart target, without requiring
a separate bound on the diameter of the cell. -/
theorem registered_fine_anchor_domain
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origins
      mesh (G.origin c) (idx c)) (c : Cut) :
    G.body c ⊆ (site.chart (G.origin c)).target := by
  rw [body c]
  have windows := nativeGridPaletteWindow_spec site origins mesh (G.origin c) (idx c)
  exact fun _ hz => (windows.2.2 hz).1

#print axioms registered_fine_anchor_domain

/-- Decode a selected single-letter entry on the quadratic spectrum.
The two signs use the same unsigned slot. -/
theorem registered_fine_anchor_slot
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (zero : U.weight.mean = 0) (named : ∀ t, U.label t = Finsupp.single (Sum.inl t.val) 1)
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origins
      mesh (G.origin c) (idx c))
    (a : Fin G.count) (ha : (mixedGridLabel G.labels a).support.card ≤ 1) :
    ∃ t : Fin U.weight.count, mixedGridLabel G.labels a = Finsupp.single (Sum.inl t.val) (2:ℤ) ∨
      mixedGridLabel G.labels a = -Finsupp.single (Sum.inl t.val) (2:ℤ) := by
  obtain ⟨t,_,dir,_⟩ := G.quadratic_double_slot cover zero named a ha
    (registered_fine_anchor_domain (site:=site) (phase:=phase) (wave:=wave)
      G origins mesh idx body (mixedGridCell G.labels a))
  exact ⟨t,dir⟩

#print axioms registered_fine_anchor_slot

variable {h : ℕ} {owner : M → L} {radius : ℝ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
  {Host : L → Type*} {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
  {bodies : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)}

/-- Retain the contact with the slot's actual body. The same point is in
the support of the corresponding room amplitude. -/
theorem registered_fine_charged_contact
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=h) site (owner p) tensor met
      (law (owner p)) (bodies (owner p)) radius p)
    (part : ReachedGaussianPartition rooms)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    {src : Fin U.weight.count → FixedGaussianMaterial site}
    {geo : Fin U.weight.count → L × X × StrongDual ℝ X}
    {groups : Fin U.weight.count → ↥part.labels}
    (layout : part.ChargedBufferedLayout rooms cover src geo groups)
    (named : ∀ t, U.label t = Finsupp.single (Sum.inl t.val) 1)
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origins
      mesh (G.origin c) (idx c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale
      origins mesh (G.origin c) (idx c))
    (c : Cut) (t : Fin U.weight.count)
    (used : ∃ a, mixedGridCell G.labels a = c ∧
      (mixedGridLabel G.labels a = Finsupp.single (Sum.inl t.val) (2:ℤ) ∨
       mixedGridLabel G.labels a = -Finsupp.single (Sum.inl t.val) (2:ℤ))) :
    ∃ anchor : M, anchor ∈ tsupport (G.partition c) ∧
      anchor ∈ (site.chart (cover.source t)).symm '' cover.body t ∧
      anchor ∈ tsupport (physicalGridMask site.atlas site.center site.scale origins mesh
        (G.origin c) (idx c)) ∩ tsupport (part.amplitude rooms (groups t)) := by
  have inside := registered_fine_anchor_domain (site:=site) (phase:=phase) (wave:=wave)
    G origins mesh idx body c
  have back : (site.chart (G.origin c)).symm '' G.body c = tsupport (G.partition c) := by
    rw [body c,mask c]
    exact physicalGridSourceBody_inverse_image site origins mesh (G.origin c) (idx c)
  obtain ⟨anchor,hp,hq⟩ := registered_pair_contact G cover named c t inside back.subset used
  have carried := (layout.2 t).2.2
  change (site.chart (src t).source).symm '' cover.body t ⊆
    tsupport (part.amplitude rooms (groups t)) at carried
  rw [(layout.1 t).2.1] at carried
  refine ⟨anchor,hp,hq,?_,carried hq⟩
  rw [← mask c]
  exact hp

#print axioms registered_fine_charged_contact

/-- The number is the actual equivalence used for the primary table.
Decoding it never changes the lattice site or the angular slot. A single
contact with the room amplitude works for every key in that room, including
both copies of this node on the constant step family. -/
theorem registered_fine_group_anchor
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=h) site (owner p) tensor met
      (law (owner p)) (bodies (owner p)) radius p)
    (part : ReachedGaussianPartition rooms)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    {src : Fin U.weight.count → FixedGaussianMaterial site}
    {geo : Fin U.weight.count → L × X × StrongDual ℝ X}
    {groups : Fin U.weight.count → ↥part.labels}
    (layout : part.ChargedBufferedLayout rooms cover src geo groups)
    (named : ∀ t, U.label t = Finsupp.single (Sum.inl t.val) 1)
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origins
      mesh (G.origin c) (idx c))
    (mask : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale
      origins mesh (G.origin c) (idx c))
    (step : Pos) (slots : ℕ)
    (number : (Σ i : ↥part.labels, part.chargedGridIndex rooms i step × Fin slots) ≃
      Fin U.weight.count)
    (read : ∀ a, groups (number a) = a.1)
    (c : Cut) (t : Fin U.weight.count)
    (used : ∃ a, mixedGridCell G.labels a = c ∧
      (mixedGridLabel G.labels a = Finsupp.single (Sum.inl t.val) (2:ℤ) ∨
       mixedGridLabel G.labels a = -Finsupp.single (Sum.inl t.val) (2:ℤ))) :
    let Node := Σ i : ↥part.labels, part.chargedGridIndex rooms i step × Fin slots
    let Keys := Σ _b : Fin 2, Node
    let node : Node := number.symm t
    let key : Fin 2 → Keys := fun b => ⟨b,node⟩
    let mask₀ := physicalGridMask site.atlas site.center site.scale origins mesh (G.origin c) (idx c)
    ∃ anchor : M, anchor ∈ tsupport (G.partition c) ∧
      anchor ∈ (site.chart (cover.source t)).symm '' cover.body t ∧
      (∀ b, number (key b).2 = t) ∧
      (∀ b, anchor ∈ tsupport mask₀ ∩ tsupport (part.amplitude rooms (key b).2.1)) ∧
      ∀ k : Keys, k.2.1 = node.1 →
        anchor ∈ tsupport mask₀ ∩ tsupport (part.amplitude rooms k.2.1) := by
  intro Node Keys node key mask₀
  obtain ⟨anchor,hp,hq,hit⟩ := registered_fine_charged_contact
    (site:=site) (phase:=phase) (wave:=wave) (owner:=owner) (tensor:=tensor) (met:=met)
    (Host:=Host) (law:=law) (bodies:=bodies) (radius:=radius) (h:=h)
    rooms part G cover layout named origins mesh idx body mask c t used
  have slot : number node = t := number.apply_symm_apply t
  have roomEq : groups t = node.1 := (congrArg groups slot.symm).trans (read node)
  rw [roomEq] at hit
  refine ⟨anchor,hp,hq,fun _ => slot,fun _ => hit,?_⟩
  intro k hk
  rw [hk]
  exact hit

#print axioms registered_fine_group_anchor

end RegisteredFineActiveAnchor

end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
