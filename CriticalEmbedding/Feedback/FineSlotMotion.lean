import CriticalEmbedding.Feedback.ReadPaid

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

section RegisteredFineActualSlot
open Metric MeasureTheory Filter Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical MeasureTheory
set_option maxHeartbeats 72000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Change one pair of physical positions without changing the register. -/
def registeredFineSwap (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin W.weight.count)
    (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U) : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
  let T : QuarticWeight n M :=
    ⟨W.weight.count,W.weight.mean,
      (fun k => if k = i then U else W.weight.realField k),
      (fun k => if k = i then V else W.weight.imagField k),
      W.weight.meanSmooth,fun k => by
        by_cases hi : k = i
        · rw [if_pos hi]
          exact su
        · rw [if_neg hi]
          exact W.weight.realSmooth k,
      W.weight.wavelength⟩
  ⟨T,W.label⟩

#print axioms registeredFineSwap

/-- The other slots agree as operators in every observer chart. The
mean, integer names, phase table and physical wavelengths are fixed. -/
theorem registered_fine_swap_same (W : MixedPhysicalWeight (ℕ⊕ℕ) n M)
    (i : Fin W.weight.count) (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (φ : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ) :
    let R := registeredFineSwap W i U V su
    let T := WeightCarrierTable.integer W.weight W.label φ wave
    let S₁ := WeightCarrierTable.integer R.weight R.label φ wave
    R.weight.count = W.weight.count ∧ R.weight.mean = W.weight.mean ∧
    R.weight.wavelength = W.weight.wavelength ∧ R.label = W.label ∧
    (∀ k, S₁.phase k = T.phase k) ∧
    R.weight.realField i = U ∧ R.weight.imagField i = V ∧
    ∀ k : Fin W.weight.count, k ≠ i →
      R.weight.realField k = W.weight.realField k ∧ R.weight.imagField k = W.weight.imagField k ∧
      ∀ (e : OpenPartialHomeomorph M X) (x : X),
        fullIntegerVelocityOperators S₁ e x (some k) = fullIntegerVelocityOperators T e x (some k) := by
  intro R T S₁
  refine ⟨rfl,rfl,rfl,rfl,fun _ => rfl,?_,?_,?_⟩
  · change (if i = i then U else W.weight.realField i) = U
    exact if_pos rfl
  · change (if i = i then V else W.weight.imagField i) = V
    exact if_pos rfl
  intro k hi
  have re : R.weight.realField k = W.weight.realField k := by
    change (if k = i then U else W.weight.realField k) = _
    exact if_neg hi
  have im : R.weight.imagField k = W.weight.imagField k := by
    change (if k = i then V else W.weight.imagField k) = _
    exact if_neg hi
  refine ⟨re,im,?_⟩
  intro e x
  have carrier : S₁.phase k x = T.phase k x := rfl
  simp only [fullIntegerVelocityOperators,weightRealSlot,weightImagSlot,weightPhaseSlot,
    carrier,re,im] <;> rfl

#print axioms registered_fine_swap_same

/-- Replace the one fee and the one pair in an existing velocity table.
No smoothness or estimate for an unchanged slot has to be purchased again. -/
theorem registered_fine_swap_table (W : MixedPhysicalWeight (ℕ⊕ℕ) n M)
    (i : Fin W.weight.count) (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (φ : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ) (e : OpenPartialHomeomorph M X)
    {N : ℕ} {v : Pos} {O Z : Set X} {fee : Option (Fin W.weight.count) → ℝ} {price : ℝ}
    (op : IsOpen O) (sub : Z ⊆ O) (target : O ⊆ e.target)
    (old : FullVelocityJetTable (WeightCarrierTable.integer W.weight W.label φ wave) e N v O Z fee) :
    let R := registeredFineSwap W i U V su
    let tab := WeightCarrierTable.integer R.weight R.label φ wave
    ForcingJet N v e.target e.target (fun x => (fullIntegerVelocityOperators tab e x (some i)).1) price →
    ForcingJet N v e.target e.target (fun x => (fullIntegerVelocityOperators tab e x (some i)).2) price →
    let next := fun k : Option (Fin W.weight.count) => if k = some i then price else fee k
    FullVelocityJetTable tab e N v O Z next ∧
      (∑ k, next k) = (∑ k, fee k) + (price - fee (some i)) := by
  intro R tab re im next
  have trim {f : X → X →L[ℝ] Y} (jet : ForcingJet N v e.target e.target f price) :
      ForcingJet N v O Z f price :=
    ⟨jet.smooth.mono target,jet.budget.1.mono target,jet.budget.2.1,
      fun j hj y hy => jet.budget.2.2 j hj y (target (sub hy))⟩
  refine ⟨?_,?_⟩
  swap
  · have eq (k : Option (Fin W.weight.count)) :
        next k = fee k + (if k = some i then price - fee (some i) else 0) := by
      by_cases hk : k = some i
      · subst k
        simp only [next,if_pos rfl]
        ring
      · simp only [next,if_neg hk,add_zero]
    simp_rw [eq]
    rw [Finset.sum_add_distrib]
    simp
  intro k
  cases k with
  | none =>
    simp only [next,if_neg (show (none : Option (Fin W.weight.count)) ≠ some i by simp)]
    exact old none
  | some k =>
    by_cases hi : k = i
    · subst k
      simp only [next,if_pos (show some i = some i from rfl)]
      exact ⟨trim re,trim im⟩
    have same := (registered_fine_swap_same W i U V su φ wave).2.2.2.2.2.2.2 k hi
    have off : some k ≠ some i := fun eq => hi (Option.some.inj eq)
    simp only [next,if_neg off]
    exact ⟨ForcingJet.congr op sub (old (some k)).1 (fun x _ => congrArg Prod.fst (same.2.2 e x)),
      ForcingJet.congr op sub (old (some k)).2 (fun x _ => congrArg Prod.snd (same.2.2 e x))⟩

#print axioms registered_fine_swap_table

/-- Recover the carrier on an open neighborhood of the full material
body, including its boundary, by the extension germ at each point. -/
theorem registered_fine_actual_clock
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {total : ℕ}
    (src : Fin total → FixedGaussianMaterial site) (i : Fin total)
    (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ)
    (v : Pos) (o : L) (c : X) (ξ : StrongDual ℝ X)
    (source : (src i).source = o) (center : (src i).center = c)
    (frequency : (src i).frequency = ξ) :
    let wave := chargedWaveRegister total v later
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let d₀ := registeredPrimaryWidth v
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
    let key := (Sum.inl i.val : ℕ⊕ℕ)
    actual.wavelength o key = (v:ℝ)^2 ∧
    ∃ H : Set X, IsOpen H ∧ (src i).body ⊆ H ∧
      EqOn (materialIntegerPhase (Finsupp.single key (1:ℤ)) (actual.phase o)
        (actual.wavelength o)) carrier H := by
  intro wave actual d₀ carrier key
  let H := interior {x : X | actual.phase o key x = ξ (x-c)}
  have w : actual.wavelength o key = (v:ℝ)^2 := by
    change chargedWaveRegister total v later (.inl i.val) = _
    simp [chargedWaveRegister,i.isLt]
  refine ⟨w,H,isOpen_interior,?_,registered_fine_slow_first key (actual.phase o)
    (actual.wavelength o) c v ξ H w (fun _ hx => interior_subset hx)⟩
  intro z hz
  apply mem_interior_iff_mem_nhds.mpr
  have chart : (src i).chart = site.chart o := congrArg site.chart source
  have germ : (src i).extension.phase ∘ ((src i).chart.symm : X → M) =ᶠ[𝓝 z]
      fun x => (src i).frequency (x-(src i).center) := ((src i).extension.body_germ hz).symm
  rw [chart,frequency,center] at germ
  change chargedPhaseRegister src other (.inl i.val) ∘ ((site.chart o).symm : X → M) =ᶠ[𝓝 z]
    fun x => ξ (x-c)
  simpa only [chargedPhaseRegister,dif_pos i.isLt] using germ

#print axioms registered_fine_actual_clock

/-- The local reading extends by zero on the observer target because
the two physical positions vanish together outside the open cell.
Shrinking the observation width from the auxiliary width to the original
primary width costs no factor. -/
theorem registered_fine_swap_outer {W : QuarticWeight n M} (tab : WeightCarrierTable W)
    (i : Fin W.count) (e : OpenPartialHomeomorph M X) {O : Set X} (op : IsOpen O)
    (inside : O ⊆ e.target)
    (supp : tsupport (W.realField i) ∪ tsupport (W.imagField i) ⊆ e.symm '' O)
    {N : ℕ} {v : Pos} {price : ℝ} :
    let d₀ := registeredPrimaryWidth v
    let F := fun x => fullIntegerVelocityOperators tab e x (some i)
    (ForcingJet N d₀ O O (fun x => (F x).1) price ∧
      ForcingJet N d₀ O O (fun x => (F x).2) price) →
    ForcingJet N v e.target e.target (fun x => (F x).1) price ∧
      ForcingJet N v e.target e.target (fun x => (F x).2) price := by
  intro d₀ F jets
  have narrow : (v:ℝ) ≤ d₀ := by
    have sq : (d₀:ℝ)^2 = 2*(v:ℝ)^2 := registeredPrimaryWidth_sq v
    apply (sq_le_sq₀ v.property.le d₀.property.le).mp
    rw [sq]
    exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
  have off (x : X) (hx : x ∈ e.target) (out : x ∉ O) :
      F =ᶠ[𝓝 x] fun _ => 0 := by
    have away : e.symm x ∉ tsupport (W.realField i) ∪ tsupport (W.imagField i) := by
      intro h
      obtain ⟨y,hy,same⟩ := supp h
      have eq : y = x := (e.right_inv (inside hy)).symm.trans
        ((congrArg (fun p => e p) same).trans (e.right_inv hx))
      exact out (eq ▸ hy)
    have nearby : ∀ᶠ y in 𝓝 x, e.symm y ∉ tsupport (W.realField i) ∪ tsupport (W.imagField i) :=
      (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hx)).preimage_mem_nhds
        (((isClosed_tsupport _).union (isClosed_tsupport _)).isOpen_compl.mem_nhds away)
    exact nearby.mono fun y hy => fullIntegerVelocityOperators_zero_off_positions tab e y i
      (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h))
  have extend (g : X → X →L[ℝ] Y) (jet : ForcingJet N d₀ O O g price)
      (dead : ∀ x ∈ e.target, x ∉ O → g =ᶠ[𝓝 x] fun _ => 0) :
      ForcingJet N v e.target e.target g price := by
    have sm : ContDiffOn ℝ ∞ g e.target := by
      intro x hx
      by_cases live : x ∈ O
      · exact (jet.smooth.contDiffAt (op.mem_nhds live)).contDiffWithinAt
      · have zero : ContDiffAt ℝ ∞ g x := contDiffAt_const.congr_of_eventuallyEq (dead x hx live)
        exact zero.contDiffWithinAt
    refine ⟨sm,sm.of_le (by simp),jet.budget.2.1,?_⟩
    intro k hk x hx
    by_cases live : x ∈ O
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.2.le narrow k)
        (norm_nonneg _)).trans (jet.budget.2.2 k hk x live)
    change (v:ℝ)^k * ‖iteratedFDeriv ℝ k g x‖ ≤ price
    rw [((dead x hx live).iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,
      Pi.zero_apply,norm_zero,mul_zero]
    exact jet.budget.2.1
  refine ⟨extend _ jets.1 ?_,extend _ jets.2 ?_⟩
  · intro x hx out
    filter_upwards [off x hx out] with y hy
    exact congrArg Prod.fst hy
  · intro x hx out
    filter_upwards [off x hx out] with y hy
    exact congrArg Prod.snd hy

#print axioms registered_fine_swap_outer

/-- Use the actual unsigned slot of the charged grid. The inverse ticket
selects the original radial sample. The installed one-band table uses
the zeroth packet family, so this lemma takes precisely that family.
The chosen positions may extend outside the old cover body. Only the
material body, identified with the room's closed ball, is needed. -/
theorem registered_fine_slow_actual [DecidableEq L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    {Host : L → Type*} {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=h) (Hh:=Host (owner p)) site (owner p)
      tensor metric (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) radius p)
    (part : ReachedGaussianPartition rooms) (order : ℕ) (step v : Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {degree slots : ℕ}
    (packets : ∀ z : Σ i : ↥part.labels, part.chargedGridIndex rooms i step,
      RadialFixedMomentPacket (arity z.1) degree slots)
    (fresh : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
      GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
    (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ) :
    let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm
    let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i)
      (packets ⟨i,index i l⟩)
    let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let wave := chargedWaveRegister W.weight.count v later
    ∀ src : Fin W.weight.count → FixedGaussianMaterial site,
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    ∀ cover : MixedPrimaryCover actual W,
    part.ChargedBufferedLayout rooms cover src (part.chargedGridPhaseData rooms order step v atoms)
      (part.chargedGridRoom rooms order step atoms) →
    let number := registered_actual_ticket (fun i => part.chargedGridIndex rooms i step) slots
    ∀ slot : Fin W.weight.count,
    let node := number.symm slot
    let i := node.1
    let j := node.2.1.1
    let c := physicalLatticeSite (step:ℝ) node.2.1.2.val
    let P := (rooms i.val).packet
    let draw := (packets ⟨i,node.2.1⟩).rule.node node.2.2
    let t := P.key j (radialMomentCommonRead P.sheet P.arity (arity i) (selected i) draw)
    let field := P.original j
    let ξ := field.frequency (c,field.offset c+P.samplingRadius • t.val)
    let o := owner i.val
    let ob := site.chart o
    let d₀ := registeredPrimaryWidth v
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
    ∀ (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
      {guard : Set X} {J : ℕ} {count : ℝ},
      guard ⊆ closedBall (rooms i.val).center (part.width i.val) →
      tsupport U ∪ tsupport V ⊆ ob.symm '' guard →
      RegisteredFineSlowMotion ob J d₀ carrier U V guard site.amplitude count →
    let R := registeredFineSwap W slot U V su
    let tab := WeightCarrierTable.integer R.weight R.label (actual.phase o) (actual.wavelength o)
    cover.source slot = o ∧ actual.wavelength o (Sum.inl slot.val) = (v:ℝ)^2 ∧
    (∀ k : Fin W.weight.count, R.weight.wavelength k = actual.wavelength o (Sum.inl k.val)) ∧
    ∃ (B₀ : Set X) (price : ℝ), IsOpen B₀ ∧ guard ⊆ B₀ ∧ B₀ ⊆ ob.target ∧
      EqOn (tab.phase slot) carrier B₀ ∧
      0 ≤ price ∧ price*count ≤ site.amplitude^(-(1:ℝ)/40) ∧
      ∀ k : ℕ, k+1 ≤ J →
        ForcingJet k v ob.target ob.target
          (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).1) price ∧
        ForcingJet k v ob.target ob.target
          (fun x => (fullIntegerVelocityOperators tab ob x (some slot)).2) price := by
  intro index atoms W wave src actual cover layout number slot node i j c P draw t field ξ
    o ob d₀ carrier U V su guard J count home supp slow R tab
  have address : part.chargedGridPhaseData rooms order step v atoms slot = (o,c,ξ) :=
    (Endpoint.charged_grid_ordinary_address (site:=site) (owner:=owner)
      (tensor:=tensor) (met:=metric) (H:=Host) (r:=radius)
      (law:=fun j => nativeRadialLaws
        (fun (_ : Host j) k => (volume : Measure (NativeMarkSource 96 k))))
      (body:=fun j => nativeRadialBodies (fun (_ : Host j) k => nativeSamplingUnitBall k))
      rooms part order step v atoms slot).1
  have own : cover.source slot = o := (layout.1 slot).1.trans (congrArg Prod.fst address)
  have source : (src slot).source = o := (layout.1 slot).2.1.trans own
  have center : (src slot).center = c :=
    (layout.1 slot).2.2.1.trans (congrArg (fun p => p.2.1) address)
  have frequency : (src slot).frequency = ξ :=
    (layout.1 slot).2.2.2.1.trans (congrArg (fun p => p.2.2) address)
  have body : (src slot).body = closedBall (rooms i.val).center (part.width i.val) :=
    (layout.2 slot).2.1
  obtain ⟨width,H,opened,material,same⟩ :=
    registered_fine_actual_clock src slot other later v o c ξ source center frequency
  obtain ⟨O,price,op,held,target,nn,bound,read⟩ := slow
  let B₀ := O ∩ H
  have openB : IsOpen B₀ := op.inter opened
  rw [body] at material
  have inB : guard ⊆ B₀ := subset_inter held (home.trans material)
  have inChart : B₀ ⊆ ob.target := inter_subset_left.trans target
  have phase : EqOn (tab.phase slot) carrier B₀ := fun _ hx => same hx.2
  obtain ⟨_,_,_,_,_,real,imag,_⟩ :=
    registered_fine_swap_same W slot U V su (actual.phase o) (actual.wavelength o)
  change R.weight.realField slot = U at real
  change R.weight.imagField slot = V at imag
  have inside : tsupport (R.weight.realField slot) ∪ tsupport (R.weight.imagField slot) ⊆
      ob.symm '' B₀ := by
    rw [real,imag]
    exact supp.trans (image_mono inB)
  have widths (k : Fin W.weight.count) :
      R.weight.wavelength k = actual.wavelength o (Sum.inl k.val) := by
    change (v:ℝ)^2 = chargedWaveRegister W.weight.count v later (.inl k.val)
    simp [chargedWaveRegister,k.isLt]
  refine ⟨own,width,widths,B₀,price,openB,inB,inChart,phase,nn,bound,?_⟩
  intro k orderK
  exact registered_fine_swap_outer tab slot ob openB inChart inside
    (read tab slot real imag openB inter_subset_left phase k orderK)

#print axioms registered_fine_slow_actual

end RegisteredFineActualSlot


end RegisteredReadPaid
end RegisteredFineShell

section RegisteredFineChosenSlots
open Metric
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 44000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096

variable {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
  {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
  {U : MixedPhysicalWeight (ℕ⊕ℕ) n M}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)

/-- One index per occupied cell and unsigned primary slot. Both signs
give witnesses of the same proposition on that pair. -/
abbrev registeredFineSlotsUsed :=
  {p : Cut × Fin U.weight.count // ∃ a, mixedGridCell G.labels a = p.1 ∧
    (mixedGridLabel G.labels a = Finsupp.single (Sum.inl p.2.val) (2:ℤ) ∨
      mixedGridLabel G.labels a = -Finsupp.single (Sum.inl p.2.val) (2:ℤ))}

def registeredFineSlotEntry (p : registeredFineSlotsUsed G) : Fin G.count :=
  p.property.choose

theorem registered_fine_slot_entry_spec (p : registeredFineSlotsUsed G) :
    mixedGridCell G.labels (registeredFineSlotEntry G p) = p.val.1 ∧
    (mixedGridLabel G.labels (registeredFineSlotEntry G p) =
        Finsupp.single (Sum.inl p.val.2.val) (2:ℤ) ∨
      mixedGridLabel G.labels (registeredFineSlotEntry G p) =
        -Finsupp.single (Sum.inl p.val.2.val) (2:ℤ)) :=
  p.property.choose_spec

#print axioms registered_fine_slot_entry_spec

theorem registered_fine_slot_entry_support (p : registeredFineSlotsUsed G) :
    (mixedGridLabel G.labels (registeredFineSlotEntry G p)).support =
      {Sum.inl p.val.2.val} := by
  ext l
  rw [Finsupp.mem_support_iff,Finset.mem_singleton]
  by_cases h : l = Sum.inl p.val.2.val
  · subst l
    rcases (registered_fine_slot_entry_spec G p).2 with eq | eq <;> rw [eq] <;> simp
  · rcases (registered_fine_slot_entry_spec G p).2 with eq | eq <;>
      rw [eq] <;> simp [Finsupp.single_eq_of_ne h,h]

#print axioms registered_fine_slot_entry_support

theorem registered_fine_slot_entry_injective :
    Function.Injective (registeredFineSlotEntry G) := by
  intro p q same
  apply Subtype.ext
  apply Prod.ext
  · exact (registered_fine_slot_entry_spec G p).1.symm.trans
      ((congrArg (mixedGridCell G.labels) same).trans (registered_fine_slot_entry_spec G q).1)
  · have atKey : Sum.inl p.val.2.val ∈
        (mixedGridLabel G.labels (registeredFineSlotEntry G p)).support := by
      rw [registered_fine_slot_entry_support]
      exact Finset.mem_singleton_self _
    rw [same,registered_fine_slot_entry_support] at atKey
    exact Fin.ext (Sum.inl.inj (Finset.mem_singleton.mp atKey))

#print axioms registered_fine_slot_entry_injective

theorem registered_fine_slot_entry_single (p : registeredFineSlotsUsed G) :
    (mixedGridLabel G.labels (registeredFineSlotEntry G p)).support.card ≤ 1 := by
  simp only [registered_fine_slot_entry_support,Finset.card_singleton,le_refl]

#print axioms registered_fine_slot_entry_single

@[reducible] private local instance registeredFineChosenFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFineChosenFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- The grid estimation step works with one copy of each used pair even
if both of its orientations occur. The physical support test is indexed
directly by the given cell, with no choice of sign in that test. -/
theorem registered_fine_slot_observer_sum [DecidableEq Cut]
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (o : L) (R T : registeredFineSlotsUsed G → X → ChartForm X) (err : Pos) {J : ℕ} :
    let h₀ := site.amplitude
    let ob := site.chart o
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let cap := h₀^(2:ℝ)*(err:ℝ)*site.δ
    (∀ p, ∃ fee : ℝ, 0 ≤ fee ∧ fee*h₀^(-(4*C₀*(β+η))) ≤ cap ∧
      ForcingJet J δ ob.target (site.obs o) (R p) fee ∧
      ForcingJet J δ ob.target (site.obs o) (T p) fee ∧
      ∀ z ∈ ob.target, z ∈ tsupport (R p) ∪ tsupport (T p) →
        (tsupport (G.partition p.val.1)).Nonempty ∧
        site.chart (G.origin p.val.1) (ob.symm z) ∈ closedBall
          (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
          (materialGridRadius n mesh)) →
    ForcingJet J δ ob.target (site.obs o) (fun z => ∑ p, R p z) cap ∧
    ForcingJet J δ ob.target (site.obs o) (fun z => ∑ p, T p z) cap := by
  intro h₀ ob δ cap each
  refine registered_fine_harmonic_observer_sum (site:=site) (phase:=phase) (wave:=wave)
    (i:=(0:Fin 2)) G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket
    origins mesh idx distinct (registeredFineSlotEntry G)
    (registered_fine_slot_entry_injective G) (registered_fine_slot_entry_single G)
    o R T err (J:=J) ?_
  intro p
  obtain ⟨fee,nn,paid,re,im,live⟩ := each p
  refine ⟨fee,nn,paid,re,im,?_⟩
  intro z hz hit
  rw [(registered_fine_slot_entry_spec G p).1]
  exact live z hz hit

#print axioms registered_fine_slot_observer_sum

end RegisteredFineChosenSlots

section RegisteredFinePositionSums
open Metric
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 44000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The price for each observed position already contains the inverse
count. Only the active supports at the point of differentiation enter
the price of the two sums. -/
theorem registered_fine_observer_position_sum {Idx : Type*} [Fintype Idx]
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (o : L)
    (R T : Idx → X → Y) (m : ℕ) {count : ℝ} (cp : 0 < count) :
    let ob := site.chart o
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let speed := site.amplitude^(-(1:ℝ)/40)
    let per := 2*site.δ*(speed/count)
    (∀ a, ForcingJet (m+3) δ ob.target (site.obs o) (R a) per ∧
      ForcingJet (m+3) δ ob.target (site.obs o) (T a) per) →
    (∀ z ∈ site.obs o, ∃ A : Finset Idx, (A.card:ℝ) ≤ count ∧
      ∀ a, z ∈ tsupport (R a) ∪ tsupport (T a) → a ∈ A) →
    ForcingJet (m+3) δ ob.target (site.obs o) (fun z => ∑ a, R a z) (2*site.δ*speed) ∧
    ForcingJet (m+3) δ ob.target (site.obs o) (fun z => ∑ a, T a z) (2*site.δ*speed) := by
  classical
  intro ob δ speed per each active
  have domain : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have dp : 0 < site.δ := δ.property
  have ns : 0 ≤ speed := Real.rpow_nonneg site.positive.le _
  have np : 0 ≤ per :=
    mul_nonneg (mul_nonneg (by norm_num) dp.le) (div_nonneg ns cp.le)
  have price : (⌊count⌋₊:ℝ)*per ≤ 2*site.δ*speed := by
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le cp.le) np).trans_eq ?_
    change count*(2*site.δ*(speed/count)) = 2*site.δ*speed
    rw [mul_left_comm count, mul_comm count, div_mul_cancel₀ _ cp.ne']
  have total (f : Idx → X → Y)
      (jets : ∀ a, ForcingJet (m+3) δ ob.target (site.obs o) (f a) per)
      (sub : ∀ a, tsupport (f a) ⊆ tsupport (R a) ∪ tsupport (T a)) :
      ForcingJet (m+3) δ ob.target (site.obs o) (fun z => ∑ a, f a z) (2*site.δ*speed) := by
    have smooth : ContDiffOn ℝ ∞ (fun z => ∑ a, f a z) ob.target :=
      ContDiffOn.sum (s:=Finset.univ) fun a _ => (jets a).smooth
    have old : ForcingJet (m+3) δ ob.target (site.obs o) (fun z => ∑ a, f a z)
        ((⌊count⌋₊:ℝ)*per) := by
      refine ⟨smooth,smooth.of_le (by simp),?_⟩
      refine weighted_jet_sum_overlap f ob.open_target (fun a => (jets a).smooth)
        domain δ (m+3) ⌊count⌋₊ (fun a => (jets a).budget.2) np ?_
      intro z hz
      obtain ⟨A,card,covered⟩ := active z hz
      refine (Finset.card_le_card ?_).trans (Nat.le_floor card)
      intro a ha
      exact covered a (sub a (Finset.mem_filter.mp ha).2)
    exact old.increase price
  exact ⟨total R (fun a => (each a).1) (fun _ => subset_union_left),
    total T (fun a => (each a).2) (fun _ => subset_union_right)⟩

#print axioms registered_fine_observer_position_sum

/-- Use the same injection and the same count ticket as for the strains.
For each harmonic the two chart positions are read from its single
observation receipt, including the support implication for its guard. -/
theorem registered_fine_harmonic_position_sum
    {Cut Idx : Type*} [Fintype Cut] [DecidableEq Cut] [Fintype Idx]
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
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (entry : Idx → Fin G.count) (inj : Function.Injective entry)
    (single : ∀ a, (mixedGridLabel G.labels (entry a)).support.card ≤ 1)
    (o : L) (R T : Idx → M → Y) (err : Pos) {J m : ℕ} (enough : m+3 ≤ J) :
    let h₀ := site.amplitude
    let ob := site.chart o
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let count := h₀^(-(4*C₀*(β+η)))
    let cap := 2*site.δ*h₀^(-(1:ℝ)/40)
    (∀ a, ∃ (owner : L) (guard : Set X),
      RegisteredFineObservation site owner guard (R a) (T a) J err count ∧
      ∀ x ∈ (site.chart owner).symm '' guard,
        let c := mixedGridCell G.labels (entry a)
        (tsupport (G.partition c)).Nonempty ∧
        site.chart (G.origin c) x ∈ closedBall
          (nativeGridCenter (origins (G.origin c)) mesh (idx c)) (materialGridRadius n mesh)) →
    ForcingJet (m+3) δ ob.target (site.obs o) ((∑ a, R a) ∘ (ob.symm : X → M)) cap ∧
    ForcingJet (m+3) δ ob.target (site.obs o) ((∑ a, T a) ∘ (ob.symm : X → M)) cap := by
  classical
  intro h₀ ob δ count cap each
  have cp : 0 < count := Real.rpow_pos_of_pos site.positive _
  let read := fun (F : Idx → M → Y) (a : Idx) => F a ∘ (ob.symm : X → M)
  have total (F : Idx → M → Y) :
      (∑ a, F a) ∘ (ob.symm : X → M) = fun z => ∑ a, read F a z := by
    funext z
    simp only [Function.comp_apply,Finset.sum_apply,read]
  rw [total R,total T]
  refine registered_fine_observer_position_sum site o (read R) (read T) m cp ?_ ?_
  · intro a
    obtain ⟨owner,guard,obs,_⟩ := each a
    have pair := obs.2.2.2 m enough o
    exact ⟨pair.1,pair.2.1⟩
  intro z hz
  let A := Finset.univ.filter fun a => z ∈ tsupport (read R a) ∪ tsupport (read T a)
  have target : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  refine ⟨A,?_,fun a h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [← Finset.card_image_of_injective A inj]
  refine registered_fine_harmonic_count_paid (site:=site) (phase:=phase) (wave:=wave)
    (i:=i) G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct
    (ob.symm z) (A.image entry) ?_ ?_
  · intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact single b
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨owner,guard,obs,placed⟩ := each b
    have pair := obs.2.2.2 m enough o
    exact placed _ (pair.2.2.2 z (target hz) (Finset.mem_filter.mp hb).2)

#print axioms registered_fine_harmonic_position_sum

end RegisteredFinePositionSums

section RegisteredFineSlotPosition
open Metric
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 44000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- The two position sums use one copy per occupied cell and unsigned
slot, even when both orientations occur in the spectrum. -/
theorem registered_fine_slot_position_sum
    {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {U : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (o : L) (R T : registeredFineSlotsUsed G → M → Y) (err : Pos)
    {J m : ℕ} (enough : m+3 ≤ J) :
    let h₀ := site.amplitude
    let ob := site.chart o
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let count := h₀^(-(4*C₀*(β+η)))
    let cap := 2*site.δ*h₀^(-(1:ℝ)/40)
    (∀ p, ∃ (owner : L) (guard : Set X),
      RegisteredFineObservation site owner guard (R p) (T p) J err count ∧
      ∀ x ∈ (site.chart owner).symm '' guard,
        (tsupport (G.partition p.val.1)).Nonempty ∧
        site.chart (G.origin p.val.1) x ∈ closedBall
          (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
          (materialGridRadius n mesh)) →
    ForcingJet (m+3) δ ob.target (site.obs o) ((∑ p, R p) ∘ (ob.symm : X → M)) cap ∧
    ForcingJet (m+3) δ ob.target (site.obs o) ((∑ p, T p) ∘ (ob.symm : X → M)) cap := by
  intro h₀ ob δ count cap each
  refine registered_fine_harmonic_position_sum (site:=site) (phase:=phase) (wave:=wave)
    (i:=(0:Fin 2)) G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket
    origins mesh idx distinct (registeredFineSlotEntry G)
    (registered_fine_slot_entry_injective G) (registered_fine_slot_entry_single G)
    o R T err enough ?_
  intro p
  obtain ⟨owner,guard,obs,placed⟩ := each p
  refine ⟨owner,guard,obs,?_⟩
  intro x hx
  rw [(registered_fine_slot_entry_spec G p).1]
  exact placed x hx

#print axioms registered_fine_slot_position_sum

end RegisteredFineSlotPosition

section RegisteredFineAssemblyFields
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


section RegisteredFineContributions
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
set_option maxHeartbeats 96000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false

/-- A pair with one physical support for both positions and both strains.
The observation price is already expressed in the caller's tolerance. -/
def RegisteredFineContribution [DecidableEq L] (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (o grid : L) (base : X) (radius : ℝ) (J : ℕ) (err : Pos)
    (count : ℝ) (w : Pos) (c : X) (ξ : StrongDual ℝ X) (guard : Set X) (U V : M → Y) : Prop :=
  let ob := site.chart o
  let d₀ := registeredPrimaryWidth w
  let φ := fun _ : Unit => fun x => ξ (x-c)
  let wave := fun _ : Unit => (d₀:ℝ)^2
  let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
  ContMDiff IM 𝓘(ℝ,Y) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
  tsupport U ⊆ ob.symm '' guard ∧ tsupport V ⊆ ob.symm '' guard ∧
  guard ⊆ CenteredGaussianMenu.sourceInterior site o ∧
  (closedBall base radius ⊆ (site.chart grid).target ∧
    ∀ x ∈ ob.symm '' guard, x ∈ (site.chart grid).source ∧
      site.chart grid x ∈ closedBall base radius) ∧
  RegisteredFineCellPair (site.chart grid) base radius U V ∧
  RegisteredFineSlowMotion ob J d₀ carrier U V guard site.amplitude count ∧
  RegisteredFineObservation site o guard U V J err count

#print axioms RegisteredFineContribution

/-- The leading mark and the visits come from the very same sheet.
The physical fields are the finite sums of those representatives. -/
def OriginalSpatialSiteRoom.RegisteredFineVisits
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Host → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law bodies rad x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (c : X)
    (w : Pos) (L₀ : ℕ) (source : X → ℝ) (guard : Set X) (F H : M → Y) : Prop :=
  let ob := site.chart o
  let d₀ := registeredPrimaryWidth w
  let P := R.packet
  let N₁ := R.normal
  let field := P.original j
  let addr := (c,field.offset c+P.samplingRadius • (P.key j θ).val)
  let ξ := field.frequency addr
  let β := field.angular.right addr
  let φ := fun _ : Unit => fun z => ξ (z-c)
  let wave := fun _ : Unit => (d₀:ℝ)^2
  let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
  let menu := P.groundPacket j R.ground.gate R.ground.smoothGate R.ground.gateSupport
    R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut
  let mark := menu.mark θ ((w:ℝ),c)
  let G := site.reference ∘ (ob.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
  let I := Finset.range (L₀+1)
  ∃ (χ : ℕ → X → ℝ) (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (U V : ℕ → M → Y),
    F = ∑ i ∈ I, U i ∧ H = ∑ i ∈ I, V i ∧
    B 0 = 0 ∧ RegisteredFineDraw mark ξ c w R.ground.cut β (A 0) (a 0) (b 0) ∧
    (∀ i, tsupport (χ i) ⊆ guard) ∧ (∀ i, (fun z => χ i z * source z) = source) ∧
    (∀ i < L₀, ∀ z ∈ tsupport (χ i), χ (i+1) z = 1) ∧
    ∀ i, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob
      (P.window ∩ ob.target) (χ i)
      (ordinaryReturnCovectors c d₀ β carrier (A i) (B i) (a i) (b i)) carrier 0 0 (U i) (V i)

#print axioms OriginalSpatialSiteRoom.RegisteredFineVisits

@[reducible] private local instance registeredFinePackFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFinePackFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

theorem registered_fine_observation_at_width [DecidableEq L]
    {atlas : BufferedScalarAtlas L n M} (geometry : MixedPriceGeometry atlas)
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (owner : L)
    (same : site.atlas = atlas) (windows : site.window = geometry.window)
    (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (sv : ContMDiff IM 𝓘(ℝ,Y) ∞ V)
    {guard : Set X} (inside : guard ⊆ CenteredGaussianMenu.sourceInterior site owner)
    (ku : tsupport U ⊆ (site.chart owner).symm '' guard)
    (kv : tsupport V ⊆ (site.chart owner).symm '' guard)
    (fineWidth : Pos) (width : (fineWidth:ℝ) = Real.sqrt site.δ)
    (err : Pos) {J : ℕ} {C₀ β η : ℝ} :
    let h₀ := site.amplitude
    let count := h₀^(-(4*C₀*(β+η)))
    let d₀ := registeredPrimaryWidth fineWidth
    let e := site.chart owner
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    let small := registeredFineTransitionTolerance atlas geometry J err
    let realStrain := linearStrain (I:=IM) site.σ site.reference U
    let imagStrain := linearStrain (I:=IM) site.σ site.reference V
    (∃ bill : ℝ, 0 ≤ bill ∧ bill*count ≤ h₀^(2:ℝ)*(small:ℝ)*(d₀:ℝ)^2 ∧
      ForcingJet J δₚ e.target e.target (chartTensorField e realStrain) bill ∧
      ForcingJet J δₚ e.target e.target (chartTensorField e imagStrain) bill) →
    (∃ speed : ℝ, RegisteredFineGridMotion site owner J d₀ fineWidth U V count speed) →
    RegisteredFineObservation site owner guard U V J err count := by
  have eq : fineWidth = (⟨Real.sqrt site.δ,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) := Subtype.ext width
  subst fineWidth
  exact registered_fine_observation geometry site owner same windows U V su sv inside ku kv err
    (J:=J) (C₀:=C₀) (β:=β) (η:=η)

#print axioms registered_fine_observation_at_width

section RegisteredFineWholeStrain
open Metric Convergence.Smoothing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 52000000
set_option maxRecDepth 28000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

@[reducible] private local instance registeredFineWholeFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFineWholeFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- The linear strain identity also holds before choosing any chart. -/
theorem registered_fine_whole_linear_strain {Idx : Type*} [Fintype Idx]
    (σ : ℝ) (F : M → Y) (W : Idx → M → Y)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W i)) :
    linearStrain (I:=IM) σ F (∑ i, W i) = ∑ i, linearStrain (I:=IM) σ F (W i) := by
  classical
  let strain := fun i => linearStrain (I:=IM) σ F (W i)
  have law := finite_normal_mean_strain (Finset.univ : Finset Idx)
    (fun i => (⟨W i,sw i⟩ : QuarticMeanField n M)) F σ
  funext x
  ext u v
  have eval (s : Finset Idx) :
      (∑ i ∈ s, strain i) x u v = ∑ i ∈ s, strain i x u v := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty] <;> rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih] <;> rfl
  exact (law.2 x u v).trans (eval Finset.univ).symm

#print axioms registered_fine_whole_linear_strain

/-- The sum of the actual displacements is smooth. Its chart strain is
the pointwise sum of their chart strains on the entire model space. -/
theorem registered_fine_whole_strain_eq {Idx : Type*} [Fintype Idx]
    (σ : ℝ) (F : M → Y) (W : Idx → M → Y)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W i)) :
    ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i, W i) ∧
    ∀ ob : OpenPartialHomeomorph M X,
      chartTensorField ob (linearStrain (I:=IM) σ F (∑ i, W i)) =
        fun z => ∑ i, chartTensorField ob (linearStrain (I:=IM) σ F (W i)) z := by
  have law := finite_normal_mean_strain (Finset.univ : Finset Idx)
    (fun i => (⟨W i,sw i⟩ : QuarticMeanField n M)) F σ
  refine ⟨law.1,?_⟩
  intro ob
  funext z
  ext u v
  simp only [ContinuousLinearMap.sum_apply]
  exact law.2 (ob.symm z) (inverseChartTangent ob z u) (inverseChartTangent ob z v)

#print axioms registered_fine_whole_strain_eq

/-- Each occupied unsigned slot contributes its two physical fields once.
Only the slots active at the observation enter the derivative estimate. -/
theorem registered_fine_whole_strain
    {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (source : registeredFineSlotsUsed G → L)
    (guard : registeredFineSlotsUsed G → Set X)
    (center : registeredFineSlotsUsed G → X)
    (freq : registeredFineSlotsUsed G → StrongDual ℝ X)
    (U V : registeredFineSlotsUsed G → M → Y) (J : ℕ) (err v : Pos) :
    let h₀ := site.amplitude
    let count := h₀^(-(4*C₀*(β+η)))
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let cap := h₀^(2:ℝ)*(err:ℝ)*site.δ
    (∀ p : registeredFineSlotsUsed G, (tsupport (G.partition p.val.1)).Nonempty ∧
      RegisteredFineContribution site (source p) (G.origin p.val.1)
        (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
        (materialGridRadius n mesh) J err count v (center p) (freq p) (guard p) (U p) (V p)) →
    ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ p, U p) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ p, V p) ∧
    ∀ o : L,
      let ob := site.chart o
      ForcingJet J δ ob.target (site.obs o)
        (chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (∑ p, U p))) cap ∧
      ForcingJet J δ ob.target (site.obs o)
        (chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (∑ p, V p))) cap := by
  intro h₀ count δ cap each
  obtain ⟨su,readU⟩ := registered_fine_whole_strain_eq site.σ site.reference U
    (fun p => (each p).2.1)
  obtain ⟨sv,readV⟩ := registered_fine_whole_strain_eq site.σ site.reference V
    (fun p => (each p).2.2.1)
  refine ⟨su,sv,?_⟩
  intro o ob
  rw [readU ob,readV ob]
  let R := fun p => chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (U p))
  let T := fun p => chartTensorField ob (linearStrain (I:=IM) site.σ site.reference (V p))
  refine registered_fine_slot_observer_sum (site:=site) (phase:=phase) (wave:=wave)
    G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket
    origins mesh idx distinct o R T err (J:=J) ?_
  intro p
  obtain ⟨occupied,_,_,_,_,_,placed,_,_,obs⟩ := each p
  obtain ⟨fee,nn,paid,charts⟩ := obs.1
  obtain ⟨re,im,held⟩ := charts o
  refine ⟨fee,nn,paid,re,im,?_⟩
  intro z hz hit
  exact ⟨occupied,(placed.2 (ob.symm z) (held z hz hit)).2⟩

#print axioms registered_fine_whole_strain

end RegisteredFineWholeStrain

section RegisteredFineJoint
open Metric Convergence.Smoothing
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 82000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096

local notation "Y" => CriticalEmbedding.E (criticalDim n)

@[reducible] private local instance registeredFineJointFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredFineJointFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- Sum the original native velocity prices at a fixed point. The active
count applies once, even when both fields are supported over a guard. -/
theorem registered_fine_native_sum {Idx : Type*} [Fintype Idx]
    (ob : OpenPartialHomeomorph M X) (F : Idx → M → Y) (S : Idx → Set M)
    (z : X) (hz : z ∈ ob.target) (k : ℕ) (δ : Pos)
    {count speed : ℝ} (cp : 0 < count) (ns : 0 ≤ speed)
    (smooth : ∀ p, ContDiffOn ℝ ∞ (F p ∘ (ob.symm : X → M)) ob.target)
    (held : ∀ p, tsupport (F p) ⊆ S p)
    (active : ((Finset.univ.filter fun p => ob.symm z ∈ S p).card:ℝ) ≤ count)
    (paid : ∀ p, NativePacketBound ob z k (δ:ℝ) (F p)
      (if ob.symm z ∈ tsupport (F p) then speed/count else 0)) :
    NativePacketBound ob z k (δ:ℝ) (∑ p, F p) speed := by
  classical
  let price := fun p => if ob.symm z ∈ tsupport (F p) then speed/count else 0
  have card : ((Finset.univ.filter fun p => ob.symm z ∈ tsupport (F p)).card:ℝ) ≤ count := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) active
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,held p (Finset.mem_filter.mp hp).2⟩
  have bill : ∑ p, price p ≤ speed := by
    dsimp only [price]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right card (div_nonneg ns cp.le)).trans_eq ?_
    rw [mul_comm,div_mul_cancel₀ _ cp.ne']
  constructor
  · change ‖(∑ p, F p) (ob.symm z)‖ ≤ speed
    rw [Finset.sum_apply]
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g:=price) (fun p _ => (paid p).1)).trans bill)
  intro j hj
  let f := fun p => F p ∘ (ob.symm : X → M)
  have eq : (∑ p, F p) ∘ (ob.symm : X → M) = fun x => ∑ p, f p x := by
    funext x
    simp only [f,Function.comp_apply,Finset.sum_apply]
  have reg (p : Idx) (_ : p ∈ (Finset.univ : Finset Idx)) : ContDiffAt ℝ (j+1 : ℕ) (f p) z :=
    ((smooth p).contDiffAt (ob.open_target.mem_nhds hz)).of_le (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ ob.open_target hz]
  change (δ:ℝ)^j * ‖iteratedFDeriv ℝ (j+1) ((∑ p, F p) ∘ (ob.symm : X → M)) z‖ ≤ speed
  rw [eq,iteratedFDeriv_fun_sum_apply reg]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg δ.property.le j)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g:=price) ?_).trans bill
  intro p _
  have row := (paid p).2 j hj
  rw [iteratedFDerivWithin_of_isOpen _ ob.open_target hz] at row
  exact row

#print axioms registered_fine_native_sum

/-- Velocity at order k uses the position at k+1. Its bound comes
directly from the native jets, retaining their full price. -/
theorem registered_fine_velocity_jet
    (ob : OpenPartialHomeomorph M X) (F : M → Y) {Z : Set X} (domain : Z ⊆ ob.target)
    {k : ℕ} {δ : Pos} {price speed : ℝ} (ns : 0 ≤ speed)
    (jet : ForcingJet (k+1) δ ob.target Z (F ∘ (ob.symm : X → M)) price)
    (native : ∀ z ∈ Z, NativePacketBound ob z k (δ:ℝ) F speed) :
    ForcingJet k δ ob.target Z (fderiv ℝ (F ∘ (ob.symm : X → M))) speed := by
  apply ForcingJet.derivative ob.open_target jet.smooth ns
  intro j hj z hz
  have row := (native z hz).2 j hj
  rw [iteratedFDerivWithin_of_isOpen _ ob.open_target (domain hz)] at row
  exact row

#print axioms registered_fine_velocity_jet

/-- A single pair of actual sums, observed on every chart. The strain
tolerance, the position width factor, and the velocity allowance are
kept separate. -/
abbrev RegisteredFineJointAt {L : Type*} [Fintype L]
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (U V : M → Y) (k : ℕ) (err : Pos) : Prop :=
  let h₀ := site.amplitude
  let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  let speed := h₀^(-(1:ℝ)/40)
  let position := 2*site.δ*speed
  let cap := h₀^(2:ℝ)*(err:ℝ)*site.δ
  ∀ o : L,
    let ob := site.chart o
    ForcingJet (k+1) δ ob.target (site.obs o) (U ∘ (ob.symm : X → M)) position ∧
    ForcingJet (k+1) δ ob.target (site.obs o) (V ∘ (ob.symm : X → M)) position ∧
    ForcingJet (k+1) δ ob.target (site.obs o)
      (chartTensorField ob (linearStrain (I:=IM) site.σ site.reference U)) cap ∧
    ForcingJet (k+1) δ ob.target (site.obs o)
      (chartTensorField ob (linearStrain (I:=IM) site.σ site.reference V)) cap ∧
    ForcingJet k δ ob.target (site.obs o) (fderiv ℝ (U ∘ (ob.symm : X → M))) speed ∧
    ForcingJet k δ ob.target (site.obs o) (fderiv ℝ (V ∘ (ob.symm : X → M))) speed ∧
    ∀ z ∈ site.obs o, NativePacketBound ob z k site.δ U speed ∧
      NativePacketBound ob z k site.δ V speed

#print axioms RegisteredFineJointAt

/-- Read the original occupied slots together, preserving the two sums
and the active count of the given spectrum at every derivative order. -/
theorem registered_fine_whole_joint
    {L Cut : Type*} [Fintype L] [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    {C₀ β η : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β+η))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β+η))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β+η))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (G.origin c,idx c)))
    (source : registeredFineSlotsUsed G → L)
    (guard : registeredFineSlotsUsed G → Set X)
    (center : registeredFineSlotsUsed G → X)
    (freq : registeredFineSlotsUsed G → StrongDual ℝ X)
    (U V : registeredFineSlotsUsed G → M → Y) (J : ℕ) (err v : Pos) :
    let h₀ := site.amplitude
    let count := h₀^(-(4*C₀*(β+η)))
    (∀ p : registeredFineSlotsUsed G, (tsupport (G.partition p.val.1)).Nonempty ∧
      RegisteredFineContribution site (source p) (G.origin p.val.1)
        (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
        (materialGridRadius n mesh) J err count v (center p) (freq p) (guard p) (U p) (V p)) →
    ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ p, U p) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ p, V p) ∧
    ∀ m : ℕ, m+3 ≤ J → RegisteredFineJointAt site (∑ p, U p) (∑ p, V p) (m+2) err := by
  classical
  intro h₀ count each
  obtain ⟨su,sv,strains⟩ := registered_fine_whole_strain
    (site:=site) (phase:=phase) (wave:=wave) G cover rooms
    (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct
    source guard center freq U V J err v each
  have cp : 0 < count := Real.rpow_pos_of_pos site.positive _
  let speed := h₀^(-(1:ℝ)/40)
  have ns : 0 ≤ speed := Real.rpow_nonneg site.positive.le _
  let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  let S := fun p => (site.chart (source p)).symm '' guard p
  have data (p : registeredFineSlotsUsed G) :
      tsupport (U p) ⊆ S p ∧ tsupport (V p) ⊆ S p ∧
      RegisteredFineObservation site (source p) (guard p) (U p) (V p) J err count ∧
      ∀ x ∈ S p, (tsupport (G.partition p.val.1)).Nonempty ∧
        site.chart (G.origin p.val.1) x ∈ closedBall
          (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
          (materialGridRadius n mesh) := by
    obtain ⟨occupied,_,_,ku,kv,_,placed,_,_,obs⟩ := each p
    exact ⟨ku,kv,obs,fun x hx => ⟨occupied,(placed.2 x hx).2⟩⟩
  have active (x : M) : ((Finset.univ.filter fun p => x ∈ S p).card:ℝ) ≤ count := by
    let A := Finset.univ.filter fun p => x ∈ S p
    change (A.card:ℝ) ≤ count
    rw [← Finset.card_image_of_injective A (registered_fine_slot_entry_injective G)]
    refine registered_fine_harmonic_count_paid (site:=site) (phase:=phase) (wave:=wave)
      (i:=(0:Fin 2)) G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket
      origins mesh idx distinct x (A.image (registeredFineSlotEntry G)) ?_ ?_
    · intro a ha
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
      exact registered_fine_slot_entry_single G p
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      rw [(registered_fine_slot_entry_spec G p).1]
      exact (data p).2.2.2 x (Finset.mem_filter.mp hp).2
  refine ⟨su,sv,?_⟩
  intro m enough
  unfold RegisteredFineJointAt
  intro _ _ _ _ _ o ob
  have domain : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  obtain ⟨posU,posV⟩ := registered_fine_slot_position_sum
    (site:=site) (phase:=phase) (wave:=wave) G cover rooms
    (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct o U V err enough
    (fun p => ⟨source p,guard p,(data p).2.2.1,(data p).2.2.2⟩)
  have read (p : registeredFineSlotsUsed G) := (data p).2.2.1.2.2.2 m enough o
  have native (z : X) (hz : z ∈ site.obs o) :
      NativePacketBound ob z (m+2) site.δ (∑ p, U p) speed ∧
      NativePacketBound ob z (m+2) site.δ (∑ p, V p) speed := by
    have covered := active (ob.symm z)
    exact ⟨registered_fine_native_sum ob U S z (domain hz) (m+2) δ cp ns
        (fun p => (read p).1.smooth) (fun p => (data p).1) covered
        (fun p => ((read p).2.2.1 z hz).1),
      registered_fine_native_sum ob V S z (domain hz) (m+2) δ cp ns
        (fun p => (read p).2.1.smooth) (fun p => (data p).2.1) covered
        (fun p => ((read p).2.2.1 z hz).2)⟩
  have lower {f : X → ChartForm X} {a : ℝ}
      (paid : ForcingJet J δ ob.target (site.obs o) f a) :
      ForcingJet (m+3) δ ob.target (site.obs o) f a :=
    ⟨paid.smooth,paid.smooth.of_le (by simp),paid.budget.2.1,
      fun l hl => paid.budget.2.2 l (hl.trans enough)⟩
  exact ⟨posU,posV,lower (strains o).1,lower (strains o).2,
    registered_fine_velocity_jet ob (∑ p, U p) domain (k:=m+2) (δ:=δ) ns posU (fun z hz => (native z hz).1),
    registered_fine_velocity_jet ob (∑ p, V p) domain (k:=m+2) (δ:=δ) ns posV (fun z hz => (native z hz).2),native⟩

#print axioms registered_fine_whole_joint

/-- The first grade pays all three actual feedback orders. -/
theorem registered_fine_joint_grade (base depth : ℕ) (i : Fin 3) :
    quarticFeedbackBase base depth i+3 ≤ quarticFeedbackBase base depth 0+3 := by
  fin_cases i <;> simp [quarticFeedbackBase] <;> omega

#print axioms registered_fine_joint_grade

/-- The immediately following source uses the preceding velocity order
exactly. No extra derivative of either sum is requested. -/
theorem registered_fine_joint_feedback {L : Type*} [Fintype L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {U V : M → Y} {err : Pos}
    (base depth : ℕ)
    (read : ∀ m : ℕ, m+3 ≤ quarticFeedbackBase base depth 0+3 →
      RegisteredFineJointAt site U V (m+2) err) :
    (∀ i : Fin 3, RegisteredFineJointAt site U V (quarticFeedbackBase base depth i+2) err) ∧
    (∀ i : Fin 2, RegisteredFineJointAt site U V (quarticFeedbackSourceOrder base depth i.succ) err) := by
  have all (i : Fin 3) := read (quarticFeedbackBase base depth i)
    (registered_fine_joint_grade base depth i)
  refine ⟨all,?_⟩
  intro i
  rw [← quarticFeedback_successive_orders base depth i]
  exact all i.castSucc

#print axioms registered_fine_joint_feedback

end RegisteredFineJoint

end RegisteredFineContributions
end RegisteredFineAssemblyFields
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
