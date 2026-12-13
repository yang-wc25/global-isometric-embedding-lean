import CriticalEmbedding.Feedback.GaugeNodeBudget
import CriticalEmbedding.Feedback.PrimaryWeightedVisit
import CriticalEmbedding.Feedback.ShellGramPrice

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1

@[reducible] private local instance (priority := 2500) registeredRawRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

universe uraw
variable {n q : ℕ} {M : Type uraw} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)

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


/-- The old field and the frozen address use the same vector. Only the
dependent type of the vector changes when its arity equality is used. -/
private theorem registered_shifted_arity_pair_read {V : Type*} {k₁ k₂ : ℕ} (arity : k₁=k₂)
    {f₁ : NativeMarkSource 96 k₁ → V} {f₂ : NativeMarkSource 96 k₂ → V}
    (field : HEq f₁ f₂) (scale : ℝ) (t : NativeMarkSource 96 k₁)
    (member : t ∈ nativeSamplingUnitBall k₁) :
    ∃ u ∈ nativeSamplingUnitBall k₂, f₁ (scale • t) = f₂ (scale • u) := by
  cases arity
  exact ⟨t,member,congrFun (eq_of_heq field) _⟩

/-- Retaining the outer template at the original half-radius election gives
one fee before the choice of anchors and before any site is reached. The
registered trace reads both matrices and the Hessian at the actual draw. -/
theorem OriginalTerminalTemplates.registered_half_radius_gram_price
    (rp : 0 < r) (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r/2}
      (bank : (cbk.halfRadius rp).Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {i : L} {xm : M}
      (R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
        (nativeRadialBodies (ordinaryBody i)) rad xm),
      OriginalRadialRoomTrace (δ₁:=δ₀) bank R true →
      ∀ j : Fin R.packet.count, ∀ c ∈ R.packet.window,
      ∀ t : nativeRadialBodies (ordinaryBody i) (R.packet.sheet j) (R.packet.arity j),
      let actual := (R.packet.original j).physicalPairAtShift c (R.packet.samplingRadius • t.val)
      let W := sqrtWeightedColumns (phaseImaginaryWeight actual.2) actual.1.1
      ∀ a b η : ℝ, 0 < a → a ≤ 1 → 0 ≤ b → 0 ≤ η →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * a^η)
      (1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹) ≤
        fee*a^(-(1:ℝ)*(b+η)) := by
  classical
  let J := Σ i : L, cbk.rooms i true
  have each (u : J) := (cbk.template u.1 true u.2).registered_shell_gram_price
    (windows u.1 true u.2) (fun _ k => nativeSamplingUnitBall_compact k)
  choose fee nn pay using each
  refine ⟨∑ u, fee u, Finset.sum_nonneg (fun u _ => nn u),?_⟩
  intro δ₀ positive small bank rad site i xm R trace j c hc t
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,readings,window,_⟩ := trace
  subst N
  obtain ⟨j,rfl⟩ := labels.surjective j
  have hcP : c ∈ P.window := window ▸ hc
  obtain ⟨observer,member,fit⟩ := receipt.2.1 j
  let book := cbk.halfRadius rp
  let l : bank.Label i true := (menu.index j).val
  let frozen := bank.frozen l
  let live := bank.matched l observer member
  let raw := frozen_mean_jet R.normal (frozen.mark,frozen.action) c
  have close : _root_.Dist.dist raw ((live.mark,live.action),live.nominalJetPair book) ≤ r/2 :=
    (fit c hcP).le
  have scale : P.samplingRadius = R.packet.samplingRadius := menu.radius.trans R.sample_eq.symm
  have range : P.samplingRadius ∈ Icc 0 r :=
    ⟨P.radius_pos.le,menu.radius.le.trans (menu.scale_le.trans (half_le_self rp.le))⟩
  obtain ⟨change,bodyMap,formula⟩ := readings j
  let draw := nativeRadialSourceSplit (P.arity j) (change.symm t.val)
  let α := 1+P.samplingRadius/2+P.samplingRadius*draw.2
  have bounds : -(1/2:ℝ) ≤ draw.2 ∧ draw.2 ≤ 1/2 := (bodyMap t).2
  have radial : α ∈ Icc 1 (1+r) := by
    have lo := mul_le_mul_of_nonneg_left bounds.1 range.1
    have hi := mul_le_mul_of_nonneg_left bounds.2 range.1
    refine ⟨?_,?_⟩ <;> dsimp only [α] <;> linarith only [lo,hi,range.2]
  have gate : 0 < 1+P.samplingRadius/2+
      (nativeRadialSourceSplit (P.arity j) (change.symm (P.samplingRadius • t.val))).2 := by
    simpa [α,draw,map_smul,smul_eq_mul] using (zero_lt_one.trans_le radial.1)
  let old := (P.original j).physicalPairAtShift c (P.samplingRadius • draw.1)
  have pair :
      (R.packet.original (labels j)).physicalPairAtShift c (R.packet.samplingRadius • t.val) =
        ((old.1.1,α • old.1.2),α • old.2) := by
    rw [← scale]
    simpa only [old,α,draw,map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using
      (formula c (P.samplingRadius • t.val) gate).2
  have metric : R.normal.metric c = met := by rw [R.metric_eq]
  obtain ⟨u,hu,eqn⟩ := registered_shifted_arity_pair_read (menu.arity_eq j) (menu.pair_eq j c metric)
    P.samplingRadius draw.1 (bodyMap t).1
  let pos : J := ⟨i,live.room⟩
  have marked : old = frozen.physicalPairAtShift (registry:=book) (N:=R.normal) c
      (P.samplingRadius • u) := eqn
  have price := pay pos live.center observer live.selected raw close
    P.samplingRadius range u hu α radial
  intro actual W a b η ha h1 bp ep
  dsimp only [W,actual]
  rw [pair,marked]
  exact (price a b η ha h1 bp ep).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun v _ => nn v) (Finset.mem_univ pos))
      (Real.rpow_nonneg ha.le _))

#print axioms OriginalTerminalTemplates.registered_half_radius_gram_price

/-- The actual closed collars of all later partitions use this same price.
The outer-radius witness is supplied by the original pivot election. -/
theorem OriginalTerminalTemplates.registered_outer_shell_partition_price
    (shell : ∃ R₀ : ℝ, ∃ hR₀ : 0 < R₀,
      ∃ large : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (q:=parameter) (fields:=fields) j₀ basis₀ chart met eb
        (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k ↦ nativeSamplingUnitBall k) R₀,
        r = R₀/2 ∧ HEq cbk (large.halfRadius hR₀) ∧
          ∀ i side room, (large.template i side room).QuadraticWindows) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
      ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : nativeRadialBodies (ordinaryBody (owner i.val))
        ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      ∀ (a b η : ℝ), 0 < a → a ≤ 1 → 0 ≤ b → 0 ≤ η →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * a^η)
      (1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹) ≤
        C*a^(-(1:ℝ)*(b+η)) := by
  obtain ⟨R₀,hR₀,large,same,eqn,windows⟩ := shell
  subst r
  have book : cbk = large.halfRadius hR₀ := eq_of_heq eqn
  subst cbk
  obtain ⟨C,nn,pay⟩ := OriginalTerminalTemplates.registered_half_radius_gram_price
    (parameter:=parameter) (cbk:=large) hR₀ windows
  refine ⟨C,nn,?_⟩
  intro δ₀ positive small bank rad site owner rooms part trace i j c hc t
  exact pay bank (rooms i.val) (trace i.val) j c
    ((rooms i.val).subset ((part.buffer i.val).2 hc).1) t

#print axioms OriginalTerminalTemplates.registered_outer_shell_partition_price

/-- A unit loss covers the inverse spectral gap. It is charged once per
row, with its own coefficient independent of the stage and of the draw. -/
def OriginalTerminalTemplates.registeredShellBills
    (cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
      (fun _ _ k ↦ nativeSamplingUnitBall k) r) : Prop :=
    ∃ coeff : ℝ≥0, ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
      ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : nativeRadialBodies (ordinaryBody (owner i.val))
        ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      ∀ (a b η : ℝ), 0 < a → a ≤ 1 → 0 ≤ b → 0 ≤ η →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * a^η)
      ∀ width : ℝ, (⟨coeff,1⟩ : ForcingSeedRate).Pays a width (b+η) 0
        ((1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹))

theorem OriginalTerminalTemplates.originalOuterShell.pays_rows (shell : cbk.originalOuterShell) :
    OriginalTerminalTemplates.registeredShellBills (parameter:=parameter) cbk := by
  obtain ⟨C₀,nn,pay⟩ := OriginalTerminalTemplates.registered_outer_shell_partition_price
    (parameter:=parameter) (cbk:=cbk) shell
  refine ⟨⟨C₀,nn⟩,?_⟩
  intro δ₀ pos small bank rad site owner rooms part trace i j c hc t P N₁ field addr ξ β pair W
    a b η hp tiny bp ep gap width
  have bound := pay bank rooms part trace i j c hc t a b η hp tiny bp ep
  have hp₀ : 0 ≤ 1+ordinaryPrimitiveGramPrice 2 W := by
    unfold ordinaryPrimitiveGramPrice
    positivity
  have hg : 0 ≤ gap := mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hp.le _))
  refine ⟨mul_nonneg (mul_nonneg hp₀ (sq_nonneg _)) (add_nonneg zero_le_one (inv_nonneg.mpr hg)),?_⟩
  simpa [ForcingSeedRate.value] using bound

/-- The same templates also satisfy the two window hypotheses of
registered_joined_reference_rescaled at the elected radius. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_joined_windows
    (shell : cbk.originalOuterShell) :
    (∀ i side room,(cbk.template i side room).QuadraticWindows) ∧
      ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r) := by
  obtain ⟨R₀,hR₀,large,same,eqn,windows⟩ := shell
  subst r
  have book : cbk = large.restrictHalf hR₀ := eq_of_heq eqn
  subst cbk
  constructor
  · intro i side room
    exact (large.template i side room).quadraticWindows_smaller (windows i side room)
      (R₀/2) (half_pos hR₀) (half_le_self hR₀.le)
  · intro i side room
    rw [show 2*(R₀/2) = R₀ by ring]
    exact (large.template i side room).shapePivotRadius_smaller (windows i side room)
      (R₀/2) (half_pos hR₀) (half_le_self hR₀.le)

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_joined_windows

/-- A uniform price on the actual radial fields. The coefficient precedes
all anchors, amplitudes, material windows and signed feedback orders. -/
def OriginalTerminalTemplates.registeredRightBills
    (cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
      (fun _ _ k ↦ nativeSamplingUnitBall k) r) : Prop :=
    ∃ K>0, ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {i : L} {xm : M}
      (R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
        (nativeRadialBodies (ordinaryBody i)) rad xm),
      OriginalRadialRoomTrace (δ₁:=δ₀) bank R true → R.packet.RightPrice K

theorem OriginalTerminalTemplates.originalOuterShell.pays_right (shell : cbk.originalOuterShell) :
    OriginalTerminalTemplates.registeredRightBills (parameter:=parameter) cbk := by
  obtain ⟨K,hK,price⟩ := OriginalTerminalTemplates.originalOuterShell.right_bounds (book:=cbk) shell (fun _ _ k => nativeSamplingUnitBall_compact k)
  have rp : 0 < r := by
    obtain ⟨ρ,hρ,_,eqn,_⟩ := shell
    rw [eqn]
    exact half_pos hρ
  refine ⟨(1+r)^n*K,by positivity,?_⟩
  intro δ₀ positive small bank rad site i xm R trace
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,readings,window,_⟩ := trace
  subst N
  have before : P.RightPrice K :=
    menu.registered_right_price bank hx stamp kernel frames receipt.2.1 R.tensor_eq R.metric_eq price
  have radius : R.packet.samplingRadius = P.samplingRadius := R.sample_eq.trans menu.radius.symm
  exact MaterialHaarRoom.RadialGaussianReadings.right_price (P:=P) readings window radius
    (menu.radius.le.trans menu.scale_le) before

/-- Read the two columns at every charged center of the same partition. -/
theorem OriginalTerminalTemplates.registeredRightBills.node_slope
    (paid : OriginalTerminalTemplates.registeredRightBills (parameter:=parameter) cbk) :
    ∃ K>0, ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
      (∀ y, (rooms y).packet.RightPrice K) ∧
      ∀ (α:ℝ), 0<α → ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ (part.equation rooms i).domain, ∀ θ : (rooms i.val).packet.commonBody,
      let P := (rooms i.val).packet
      let field := P.original j
      let p := (c,field.offset c + P.samplingRadius • (P.key j θ).val)
      let b := field.angular.right p
      |site.slope| * (max ‖b 0‖ ‖b 1‖ / α) ≤ K/α := by
  obtain ⟨K,hK,read⟩:=paid
  refine ⟨K,hK,?_⟩
  intro δ₀ positive small bank rad site owner rooms part trace
  have paidField (x:M):=(read bank (rooms x) (trace x))
  exact ⟨paidField,fun α pos i j c hc θ=>
    part.registered_node_slope rooms i j c hc θ pos (paidField i.val)⟩

#print axioms OriginalTerminalTemplates.originalOuterShell.pays_right

/-- The two right columns and the entire angular part of the weighted
visit have fixed prices before the amplitude, rooms and partition. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_visit_angles
    (shell : cbk.originalOuterShell) (J : ℕ) (fee : ℕ → ℕ → ℝ)
    (nonnegative : ∀ k l, 0 ≤ fee k l) :
    ∃ K W₀ : ℝ, 0 < K ∧ 0 ≤ W₀ ∧ ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
      ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : nativeRadialBodies (ordinaryBody (owner i.val))
        ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      ‖β‖ ≤ K ∧ ∀ a η : ℝ, 0 < a → a ≤ 1 → 0 ≤ η →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * a^η)
      let out := Finset.Iic (J+2,J+1)
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v := (1+ordinaryPhysicalRowPrice 2 W)^2
      let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
      price*(1+gap⁻¹) ≤ W₀*a^(-η) := by
  obtain ⟨K,hK,right⟩ := OriginalTerminalTemplates.originalOuterShell.pays_right
    (parameter:=parameter) (cbk:=cbk) shell
  obtain ⟨C₀,nn,pay⟩ := OriginalTerminalTemplates.registered_outer_shell_partition_price
    (parameter:=parameter) (cbk:=cbk) shell
  let A := (2:ℝ)^(J+2)*(2*∑ i ∈ Finset.Iic (J+2,J+1), fee i.1 i.2)
  have pa : 0 ≤ A := mul_nonneg (by positivity)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => nonnegative _ _))
  refine ⟨K,A*C₀,hK,mul_nonneg pa nn,?_⟩
  intro δ₀ positive small bank rad site owner rooms part trace i j c hc t P N₁ field addr ξ β pair W
  constructor
  · have bound := (right bank (rooms i.val) (trace i.val) c
      ((rooms i.val).subset ((part.buffer i.val).2 hc).1) j t).2
    apply (pi_norm_le_iff_of_nonneg hK.le).2
    intro l
    fin_cases l
    · exact (le_max_left _ _).trans bound
    · exact (le_max_right _ _).trans bound
  intro a η hp ha ep gap out u v price
  have bound : u*v*(1+gap⁻¹) ≤ C₀*a^(-η) := by
    simpa only [zero_add,neg_mul,one_mul] using pay bank rooms part trace i j c hc t a 0 η hp ha le_rfl ep
  change A*u*v*(1+gap⁻¹) ≤ (A*C₀)*a^(-η)
  simp only [mul_assoc] at bound ⊢
  exact mul_le_mul_of_nonneg_left bound pa

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_visit_angles

/-- Move the purchased section and column prices to each actual
radial sample through the frequency equality of that same sheet. -/
theorem OriginalTerminalTemplates.registered_half_radius_section_price
    (inverse : ℝ) (rp : 0 < r) (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r/2}
      (bank : (cbk.halfRadius rp).Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {i : L} {xm : M}
      (R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
        (nativeRadialBodies (ordinaryBody i)) rad xm),
      OriginalRadialRoomTrace (δ₁:=δ₀) bank R true →
      ∀ j : Fin R.packet.count, ∀ c ∈ R.packet.window,
      ∀ t : nativeRadialBodies (ordinaryBody i) (R.packet.sheet j) (R.packet.arity j),
      let field := R.packet.original j
      let pt := (c,field.offset c + R.packet.samplingRadius • t.val)
      let row := R.normal.row c
      ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv row‖ ≤ inverse →
      ContinuousLinearMap.opNorm (E:=StrongDual ℝ row.ker)
        (F:=StrongDual ℝ X) (σ₁₂:=RingHom.id ℝ)
          (mixedStressRangeSection R.normal.stress row (field.frequency pt)) ≤ fee ∧
      ‖fderiv ℝ R.normal.row c‖ ≤ fee ∧ ‖metricRowRightInverse met row‖ ≤ fee := by
  classical
  let J := Σ i : L, cbk.rooms i true
  have each (u : J) := (cbk.template u.1 true u.2).registered_shell_section_price inverse
    (windows u.1 true u.2) (fun _ k => nativeSamplingUnitBall_compact k)
  choose fee nn pay using each
  refine ⟨∑ u, fee u, Finset.sum_nonneg (fun u _ => nn u),?_⟩
  intro δ₀ positive small bank rad site i xm R trace j c hc t
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,_,window,_,_,fieldsAt⟩ := trace
  subst N
  obtain ⟨j,rfl⟩ := labels.surjective j
  intro fresh pt row hi
  obtain ⟨read,_,_,whole,_⟩ := fieldsAt j
  obtain ⟨observer,member,toLive,_,matched⟩ :=
    menu.registered_radial_sheet bank hx stamp kernel frames receipt.2.1 j
  let book := cbk.halfRadius rp
  let l : bank.Label i true := (menu.index j).val
  let frozen := bank.frozen l
  let live := bank.matched l observer member
  let raw := frozen_mean_jet R.normal (frozen.mark,frozen.action) c
  let draw := read.symm t
  let source := (nativeRadialAngularKey _ draw).val
  let key := nativeRadialAngularKey _ (toLive draw)
  let α := 1+P.samplingRadius*((nativeRadialSourceSplit _ draw.val).2+1/2)
  let ξ := live.directionAt (book:=book) raw P.samplingRadius key.val
  have hcP : c ∈ P.window := window ▸ hc
  have fit := matched c hcP
  have one : 1 ≤ α := by
    have low := draw.property.2.1
    exact le_add_of_nonneg_right (mul_nonneg P.radius_pos.le (by linarith only [low]))
  let old := P.original j
  have tuple := menu.sheet_gaussian_at_shift bank hx stamp kernel frames j c
    (show R.normal.metric c=met by rw [R.metric_eq]) P.samplingRadius source 0
  have value : old.frequency (c,old.offset c+P.samplingRadius • source) =
      frozen.directionAt (book:=book) raw P.samplingRadius
        (menu.sourceAngle bank hx stamp kernel frames j source) := by
    simpa only [MaterialHaarRoom.sheetPolynomial,one_smul] using congrArg Prod.fst tuple
  have equal : fresh.frequency pt = α • ξ := (whole.2.2 c hcP t).trans
    (congrArg (fun v : StrongDual ℝ X => α • v) (value.trans (fit.2.2 draw).2.symm))
  let slot : J := ⟨i,live.room⟩
  let riesz := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have rhs : RightInverse (metricRowRightInverse riesz row) row :=
    metricRowRightInverse_rightInverse riesz (fun _ hu => real_inner_self_pos.mpr hu) row fit.1
  have radius : P.samplingRadius ∈ Icc 0 r :=
    ⟨P.radius_pos.le,menu.radius.le.trans (menu.scale_le.trans (half_le_self rp.le))⟩
  have cost := pay slot live.center observer live.selected raw fit.2.1.le
    P.samplingRadius radius key.val key.property α one
    ⟨metricRowRightInverse riesz row,ContinuousLinearMap.ext rhs,hi⟩
  have le : fee slot ≤ ∑ v, fee v := Finset.single_le_sum (fun u _ => nn u) (Finset.mem_univ slot)
  have pos : ∀ u : S, u ≠ 0 → 0 < met u u := by
    simpa only [R.metric_eq] using R.normal.positive c (R.packet.inDomain hc)
  rw [R.tensor_eq,equal]
  exact ⟨cost.1.trans le,cost.2.1.trans le,(cost.2.2 pos).trans le⟩

#print axioms OriginalTerminalTemplates.registered_half_radius_section_price

theorem OriginalTerminalTemplates.originalOuterShell.registered_section_price
    (shell : cbk.originalOuterShell) (inverse : ℝ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {i : L} {xm : M}
      (R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
        (nativeRadialBodies (ordinaryBody i)) rad xm),
      OriginalRadialRoomTrace (δ₁:=δ₀) bank R true →
      ∀ j : Fin R.packet.count, ∀ c ∈ R.packet.window,
      ∀ t : nativeRadialBodies (ordinaryBody i) (R.packet.sheet j) (R.packet.arity j),
      let field := R.packet.original j
      let pt := (c,field.offset c + R.packet.samplingRadius • t.val)
      let row := R.normal.row c
      ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv row‖ ≤ inverse →
      ContinuousLinearMap.opNorm (E:=StrongDual ℝ row.ker)
        (F:=StrongDual ℝ X) (σ₁₂:=RingHom.id ℝ)
          (mixedStressRangeSection R.normal.stress row (field.frequency pt)) ≤ fee ∧
      ‖fderiv ℝ R.normal.row c‖ ≤ fee ∧ ‖metricRowRightInverse met row‖ ≤ fee := by
  obtain ⟨R₀,hR₀,large,same,eqn,windows⟩ := shell
  subst r
  have book : cbk = large.halfRadius hR₀ := eq_of_heq eqn
  subst cbk
  exact OriginalTerminalTemplates.registered_half_radius_section_price
    (parameter:=parameter) (cbk:=large) inverse hR₀ windows

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_section_price

section RegisteredOuterAction
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 72000000

/-- Before the stage or amplitude, pay the full section and action
rectangles. The row inverse at a sampled centre is the one already
controlled by the physical geometry. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_prepaid_section_fee
    (shell : cbk.originalOuterShell) (inverse value : ℝ)
    (J : ℕ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (nn : ∀ k l, 0 ≤ fee k l) :
    ∃ Ksec Kact : ℝ, 0 ≤ Ksec ∧ 0 ≤ Kact ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      ∀ rate : ℝ, (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius rate value) →
    ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : nativeRadialBodies (ordinaryBody (owner i.val)) ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (N₁.row c)‖ ≤ inverse →
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      ∀ h₀ η : ℝ, 0 < h₀ → h₀ ≤ 1 → 0 ≤ η →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * h₀^η)
      ∀ (A B : SchwartzMap X ℂ) (input : Fin 2 → SchwartzMap X ℂ)
        (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X)
        (r₀ s₀ : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
        (a b : SchwartzMap X (StrongDual ℝ X)),
      (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
        fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
          ∑ u : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input u)) →
      T = mixedStressRangeSection N₁.stress (N₁.row c) ξ →
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r₀-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM) H
      let ei := s₀-SchwartzMap.postcompCLM ((ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM) H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
      (∀ k l : ℕ,
        SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
        SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er) →
      ∀ w ≤ J,
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l ei) +
        ∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l er)
      let size := ∑ u : Fin 2, ((registeredPrimarySectionSlots ids J).sup (schwartzSeminormFamily ℂ X ℂ)) (input u)
      let action := Kact*h₀^(-η)*size
      let direct := (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l s₀) +
        ∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l r₀
      invFee ≤ Ksec ∧ (∀ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l H ≤ action) ∧
      ((∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l a) +
        (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l b) ≤ sectionFee) ∧
      sectionFee ≤ |(2:ℝ)|⁻¹ * Ksec * (direct +
        ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*action) := by
  classical
  let out := Finset.Iic (J+1,J+2)
  obtain ⟨Ksec,ns,uniform⟩ := OriginalTerminalTemplates.originalOuterShell.registered_section_price
    (parameter:=parameter) (cbk:=cbk) shell inverse
  obtain ⟨Kang,ng,angular⟩ := OriginalTerminalTemplates.registered_outer_shell_partition_price
    (parameter:=parameter) (cbk:=cbk) shell
  obtain ⟨right,_,rightPaid⟩ := OriginalTerminalTemplates.originalOuterShell.pays_right
    (parameter:=parameter) (cbk:=cbk) shell
  obtain ⟨C,nc,control⟩ := registered_prepaid_columns j₀ met eb qFrame J value right Ksec
  let charge := 2*∑ z ∈ out, fee z.1 z.2
  have pos : 0 ≤ charge := mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ => nn z.1 z.2)
  refine ⟨Ksec,C*charge*Kang,ns,mul_nonneg (mul_nonneg nc pos) ng,?_⟩
  intro δ₀ positive tiny bank radius site owner rooms part trace rate early i j c hc t P N₁ hi field addr ξ β pair W h₀ η hp small ep gap A B input T r₀ s₀ a b
    pay sectionEq H er ei invFee paid w hw sectionFee size action direct
  have room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
  obtain ⟨sec,jet,rin⟩ := uniform bank (rooms i.val) (trace i.val) j c room t hi
  have inv : invFee ≤ Ksec := by
    unfold invFee
    rw [sectionEq]
    exact sec
  obtain ⟨hf,hb⟩ := P.registered_visit_symbols (early i) (rooms i.val).sample_eq.le
    (rightPaid bank (rooms i.val) (trace i.val)) j c room t
  have ang : (1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹) ≤
      Kang*h₀^(-η) := by
    simpa only [zero_add,neg_mul,one_mul] using
      angular bank rooms part trace i j c hc t h₀ 0 η hp small le_rfl ep
  have frozen := control (N₁.row c) (fderiv ℝ N₁.row c) ξ β hf hb jet rin
  have tensor : N₁.stress = j₀ := (rooms i.val).tensor_eq
  have metric : N₁.metric c = met := congrFun (rooms i.val).metric_eq c
  have basis : P.basis = eb := (trace i.val).basis_eq (anchors:=bank) (q:=parameter)
  rw [← tensor,← metric,← basis] at frozen
  have bound := CriticalEmbedding.Convergence.registered_signed_schwartz_cap out ids fee nn input A B
    (mul_nonneg ng (Real.rpow_nonneg hp.le _)) ang (fun k l => by
      apply (pay k l).trans_eq
      dsimp only [gap]
      ring)
  have kernel (l) (hl : l ∈ Finset.range (J+2)) : SchwartzMap.seminorm ℝ w l H ≤ action := by
    apply (frozen A B w hw l hl).trans
    apply (mul_le_mul_of_nonneg_left bound nc).trans_eq
    change C*(charge*(Kang*h₀^(-η))*size) = C*charge*Kang*h₀^(-η)*size
    ring
  refine ⟨inv,kernel,registered_section_rectangle a b er ei (le_refl invFee) paid w J,?_⟩
  have im := registered_weighted_signed_residual_sum w J Complex.imCLM s₀ H kernel
  have re := registered_weighted_signed_residual_sum w J Complex.reCLM r₀ H kernel
  unfold sectionFee
  refine mul_le_mul (mul_le_mul_of_nonneg_left inv (by positivity)) ?_
    (add_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)) (by positivity)
  apply (add_le_add im re).trans_eq
  unfold direct
  ring

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_prepaid_section_fee

section RegisteredLeftTransfer
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
open Matrix GlobalEmbedding.Paper.SymmetricSquareNorms GlobalEmbedding.Upgrade
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

/-- The shifted matrix and its two Gaussian ground vectors use the same
point in the frozen angular cell, including the arity transport. -/
private theorem registered_shifted_arity_joint {V W : Type*} {k₁ k₂ : ℕ} (arity : k₁=k₂)
    {f₁ : NativeMarkSource 96 k₁ → V} {f₂ : NativeMarkSource 96 k₂ → V}
    {g₁ : NativeMarkSource 96 k₁ → W} {g₂ : NativeMarkSource 96 k₂ → W}
    (pair : HEq f₁ f₂) (ground : HEq g₁ g₂) (scale : ℝ) (t : NativeMarkSource 96 k₁)
    (member : t ∈ nativeSamplingUnitBall k₁) :
    ∃ u ∈ nativeSamplingUnitBall k₂, f₁ (scale • t) = f₂ (scale • u) ∧
      g₁ (scale • t) = g₂ (scale • u) := by
  cases arity
  exact ⟨t,member,congrFun (eq_of_heq pair) _,congrFun (eq_of_heq ground) _⟩

/-- The two actual test vectors obey the original shell price times
the explicit radial factor. No bound on a reached partition occurs. -/
theorem OriginalTerminalTemplates.registered_half_radius_left_price
    (rp : 0 < r) (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r/2}
      (bank : (cbk.halfRadius rp).Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {i : L} {xm : M}
      (R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
        (nativeRadialBodies (ordinaryBody i)) rad xm),
      OriginalRadialRoomTrace (δ₁:=δ₀) bank R true →
      ∀ j : Fin R.packet.count, ∀ c ∈ R.packet.window,
      ∀ t : nativeRadialBodies (ordinaryBody i) (R.packet.sheet j) (R.packet.arity j),
      let field := R.packet.original j
      let pt := (c,field.offset c+R.packet.samplingRadius • t.val)
      ∀ k, ‖field.angular.left pt k‖ ≤ fee := by
  classical
  let J := Σ i : L, cbk.rooms i true
  have each (u : J) := (cbk.template u.1 true u.2).registered_shell_left_price
    (windows u.1 true u.2) (fun _ k => nativeSamplingUnitBall_compact k)
  choose fee nn pay using each
  refine ⟨(1+r)^2*(∑ u, fee u),mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun u _ => nn u)),?_⟩
  intro δ₀ positive small bank rad site i xm R trace j c hc t
  have rank := trace.sheet_kernel_dimension (anchors:=bank) (q:=parameter) j c hc t
  have basis : R.packet.basis = eb := trace.basis_eq (anchors:=bank) (q:=parameter)
  obtain ⟨y,N,P,hx,stamp,kernel,frames,menu,receipt,labels,_,normal,readings,window,_⟩ := trace
  subst N
  obtain ⟨j,rfl⟩ := labels.surjective j
  have hcP : c ∈ P.window := window ▸ hc
  obtain ⟨observer,member,fit⟩ := receipt.2.1 j
  let book := cbk.halfRadius rp
  let l : bank.Label i true := (menu.index j).val
  let frozen := bank.frozen l
  let live := bank.matched l observer member
  let raw := frozen_mean_jet R.normal (frozen.mark,frozen.action) c
  have close : _root_.Dist.dist raw ((live.mark,live.action),live.nominalJetPair book) ≤ r/2 :=
    (fit c hcP).le
  have scale : P.samplingRadius = R.packet.samplingRadius := menu.radius.trans R.sample_eq.symm
  have range : P.samplingRadius ∈ Icc 0 r :=
    ⟨P.radius_pos.le,menu.radius.le.trans (menu.scale_le.trans (half_le_self rp.le))⟩
  obtain ⟨change,bodyMap,formula⟩ := readings j
  let draw := nativeRadialSourceSplit (P.arity j) (change.symm t.val)
  let α := 1+P.samplingRadius/2+P.samplingRadius*draw.2
  have bounds : -(1/2:ℝ) ≤ draw.2 ∧ draw.2 ≤ 1/2 := (bodyMap t).2
  have radial : α ∈ Icc 1 (1+r) := by
    have lo := mul_le_mul_of_nonneg_left bounds.1 range.1
    have hi := mul_le_mul_of_nonneg_left bounds.2 range.1
    refine ⟨?_,?_⟩ <;> dsimp only [α] <;> linarith only [lo,hi,range.2]
  have gate : 0 < 1+P.samplingRadius/2+
      (nativeRadialSourceSplit (P.arity j) (change.symm (P.samplingRadius • t.val))).2 := by
    simpa [α,draw,map_smul,smul_eq_mul] using (zero_lt_one.trans_le radial.1)
  let old := (P.original j).physicalPairAtShift c (P.samplingRadius • draw.1)
  have pair :
      (R.packet.original (labels j)).physicalPairAtShift c (R.packet.samplingRadius • t.val) =
        ((old.1.1,α • old.1.2),α • old.2) := by
    rw [← scale]
    simpa only [old,α,draw,map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using
      (formula c (P.samplingRadius • t.val) gate).2
  have metric : R.normal.metric c = met := by rw [R.metric_eq]
  obtain ⟨u,hu,eqn,ground⟩ := registered_shifted_arity_joint (menu.arity_eq j)
    (menu.pair_eq j c metric) (menu.gaussian_eq j c metric) P.samplingRadius draw.1 (bodyMap t).1
  let pos : J := ⟨i,live.room⟩
  let T := cbk.template i true live.room
  let cell := T.cell live.center
  let src := T.source live.center.val
  let p := (raw,cell.sectionPoint raw+P.samplingRadius • u)
  let ξ := src.chart (1,cell.angle p)
  let b := cell.right p
  let Q := cell.left p
  let field := R.packet.original (labels j)
  let pt := (c,field.offset c+R.packet.samplingRadius • t.val)
  have marked : old = frozen.physicalPairAtShift (registry:=book) (N:=R.normal) c
      (P.samplingRadius • u) := eqn
  have price := pay pos live.center observer live.selected raw close P.samplingRadius range u hu
  have phys : NativePhysicalSampleAt R.normal.stress (R.normal.metric c) R.packet.basis (R.normal.row c)
      (fderiv ℝ R.normal.row c) ξ b Q (cell.hessian p) := by
    rw [R.tensor_eq,metric,basis]
    exact price.1
  have actual : field.gaussianParameters c (R.packet.samplingRadius • t.val) =
      radialGaussianParameters n α ((P.original j).gaussianParameters c (P.samplingRadius • draw.1)) := by
    rw [← scale]
    simpa only [field,α,draw,map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using
      (formula c (P.samplingRadius • t.val) gate).1
  have observed := ground.trans (jointPhysicalGaussianRaw_at_chart j₀ met eb src cell R.normal c
    (frozen.mark,frozen.action) P.samplingRadius u R.tensor_eq metric)
  have exactData := actual.trans (congrArg (radialGaussianParameters n α) observed)
  have freq : field.frequency pt = α • ξ := congrArg (fun v : RadialGaussianTuple n => v.1) exactData
  have vectors (k : Fin 2) : field.angular.realGround k pt =
      radialGroundGain n α • R.normal.groundVector c ξ (b k) := by
    fin_cases k
    · exact congrArg (fun v : RadialGaussianTuple n => v.2.2.2.1) exactData
    · exact congrArg (fun v : RadialGaussianTuple n => v.2.2.2.2) exactData
  let matrix := nativePhysicalPair R.normal.stress (R.normal.metric c) R.packet.basis (R.normal.row c)
    (fderiv ℝ R.normal.row c)
  have same : (matrix (field.frequency pt) (field.angular.right pt) (field.angular.left pt)).1 =
      (matrix ξ b Q).1 := by
    have first := congrArg Prod.fst (congrArg Prod.fst pair)
    apply first.trans
    have oldEq := congrArg Prod.fst (congrArg Prod.fst marked)
    unfold matrix
    rw [R.tensor_eq,metric,basis]
    exact oldEq
  have bound := R.packet.registered_radial_left (labels j) c hc t ξ b Q (cell.hessian p)
    phys α radial.1 rank freq vectors same
  intro actualField actualPoint k
  have cost : fee pos ≤ ∑ v, fee v := Finset.single_le_sum (fun v _ => nn v) (Finset.mem_univ pos)
  exact (bound k).trans (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans radial.1) radial.2 2)
    ((price.2 k).trans cost) (norm_nonneg _) (sq_nonneg _))

#print axioms registered_shifted_arity_joint
#print axioms OriginalTerminalTemplates.registered_half_radius_left_price

theorem OriginalTerminalTemplates.originalOuterShell.registered_left_price
    (shell : cbk.originalOuterShell) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {i : L} {xm : M}
      (R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
        (nativeRadialBodies (ordinaryBody i)) rad xm),
      OriginalRadialRoomTrace (δ₁:=δ₀) bank R true →
      ∀ j : Fin R.packet.count, ∀ c ∈ R.packet.window,
      ∀ t : nativeRadialBodies (ordinaryBody i) (R.packet.sheet j) (R.packet.arity j),
      let field := R.packet.original j
      let pt := (c,field.offset c+R.packet.samplingRadius • t.val)
      ∀ k, ‖field.angular.left pt k‖ ≤ fee := by
  obtain ⟨R₀,hR₀,large,same,eqn,windows⟩ := shell
  subst r
  have book : cbk = large.halfRadius hR₀ := eq_of_heq eqn
  subst cbk
  exact OriginalTerminalTemplates.registered_half_radius_left_price
    (parameter:=parameter) (cbk:=large) hR₀ windows

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_left_price
end RegisteredLeftTransfer

section RegisteredOuterVisit
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 110000000
set_option maxRecDepth 32000


/-- Undo the constant rescaling for the original projection. Both
normalized normal forms and their assembled material row are unchanged.
Only the two position estimates carry the scale. -/
theorem registered_visit_unscale_geometry
    {L₁ : Type*} [Fintype L₁] {site : MixedPhysicalSite (ℕ⊕ℕ) L₁ n M} {o : L₁}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {dim ord : ℕ} {frame : X → CriticalEmbedding.E dim →L[ℝ] Y}
    {str : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω Z : Set X} {ℓ Δ cG G₀ R₀ inverse F₀ E₀ : ℝ}
    (op : IsOpen Ω) (sub : Z ⊆ Ω)
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart o).symm : X → M))
      frame str Ω Z ℓ Δ ord cG G₀ R₀ inverse F₀ E₀) :
    PhysicalSourceRowGeometry tensor site.σ (site.reference ∘ ((site.chart o).symm : X → M))
      frame str Ω Z ℓ Δ ord ((site.scale:ℝ)^2*cG) ((site.scale:ℝ)*G₀) R₀ inverse F₀ E₀ := by
  let a : ℝ := site.scale
  let F := site.reference ∘ ((site.chart o).symm : X → M)
  let G := site.G ∘ ((site.chart o).symm : X → M)
  have ap : 0 < a := site.scale.property
  have eq : F = a • G := by
    funext x
    exact (smul_inv_smul₀ ap.ne' (F x)).symm
  change PhysicalSourceRowGeometry tensor site.slope G frame str Ω Z ℓ Δ ord cG G₀ R₀ inverse F₀ E₀ at geo
  change PhysicalSourceRowGeometry tensor site.σ F frame str Ω Z ℓ Δ ord (a^2*cG) (a*G₀) R₀ inverse F₀ E₀
  have first : fderiv ℝ F = a • fderiv ℝ G := by rw [eq,fderiv_const_smul_field]
  have second : fderiv ℝ (fderiv ℝ F) = a • fderiv ℝ (fderiv ℝ G) := by
    rw [first,fderiv_const_smul_field]
  have normal (x : X) : firstJetNormal (fderiv ℝ F x) = firstJetNormal (fderiv ℝ G x) := by
    have ranges : LinearMap.range (fderiv ℝ F x).toLinearMap =
        LinearMap.range (fderiv ℝ G x).toLinearMap := by
      rw [first]
      ext y
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨a • u,(fderiv ℝ G x).map_smul a u⟩
      · rintro ⟨u,rfl⟩
        refine ⟨a⁻¹ • u,?_⟩
        change a • fderiv ℝ G x (a⁻¹ • u) = fderiv ℝ G x u
        rw [map_smul,smul_inv_smul₀ ap.ne']
    exact congrArg (fun V : Submodule ℝ Y => Vᗮ) ranges
  have component (i : Fin dim) :
      normalizedNormalShapeRow site.σ F (physicalShapeColumns frame str i) =
      normalizedNormalShapeRow site.slope G (physicalShapeColumns frame str i) := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    let q := physicalShapeColumns frame str i x
    change (a*site.slope)⁻¹ * inner ℝ q ((firstJetNormal (fderiv ℝ F x)).starProjection
      (fderiv ℝ (fderiv ℝ F) x u v)) =
        site.slope⁻¹ * inner ℝ q ((firstJetNormal (fderiv ℝ G x)).starProjection
          (fderiv ℝ (fderiv ℝ G) x u v))
    rw [normal,second]
    simp only [Pi.smul_apply,ContinuousLinearMap.smul_apply,map_smul,real_inner_smul_right]
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left₀ ap.ne']
  have row : physicalMaterialShapeRow tensor site.σ F frame str =
      physicalMaterialShapeRow tensor site.slope G frame str := by
    simp only [physicalMaterialShapeRow,component]
  have smooth : ContDiffOn ℝ ∞ F Ω := by
    rw [eq]
    exact geo.smooth.const_smul a
  refine ⟨smooth,?_,?_,?_,?_,?_,?_,?_,?_,?_,geo.frameSmooth,geo.strengthSmooth,?_,geo.frameJets⟩
  · intro x hx
    rw [first]
    intro u v huv
    change a • fderiv ℝ G x u = a • fderiv ℝ G x v at huv
    apply geo.immersion x hx
    simpa only [inv_smul_smul₀ ap.ne'] using congrArg (fun y : Y => a⁻¹ • y) huv
  · intro x hx u
    rw [first]
    change a^2*cG*‖u‖^2 ≤ ‖a • fderiv ℝ G x u‖^2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ap,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (geo.gram x hx u) (sq_nonneg _)
  · intro k hk x hx
    have reg := geo.smooth.contDiffAt (op.mem_nhds (sub hx))
    rw [eq,iteratedFDeriv_const_smul_apply (i:=k+1) (reg.of_le (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_pos ap,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (geo.position k hk x hx) ap.le
  · rw [row]
    exact geo.rowSmooth
  · rw [row]
    exact geo.onto
  · intro x hx
    exact physicalMaterialShapeRow_read tensor site.σ F frame str (smooth.contDiffAt (op.mem_nhds hx))
  · intro x hx
    rw [normal]
    exact geo.normal x hx
  · intro i
    rw [component]
    exact geo.components i
  · simp only [component]
    exact geo.rows
  · rw [row]
    exact geo.inverse

#print axioms registered_visit_unscale_geometry

open CriticalEmbedding.Phase1 Correction.IntegerCarriers in
/-- Read the very same material window for offsets, visits and the
original primary fields. Only the last read needs a scale-dependent
Gram floor. The row cost and inverse invoice do not change. -/
theorem registered_offset_actual_owner
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {o : «ι»}
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=criticalDim n-n) site o (registeredMaterialTensor n)
      (registeredStressCoordinateMetric n) law body rad x)
    {J material : ℕ} {w : {s : ℝ // 0 < s}} {t α L₀ B₁ I₁ : ℝ}
    (width : (w:ℝ) = t/128) (positive : 0 < α) (rank : J+1 ≤ material)
    (imm : ∀ z ∈ R.normal.domain, Injective
      (fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M)) z))
    (window : RegisteredMaterialWindow true R.normal R.packet.window R.center t t material B₁ I₁)
    (position : RegisteredOffsetMap (site.G ∘ ((site.chart o).symm : X → M)) J w R.active
      (α^2) (max L₀ 1)) :
    let ob := site.chart o
    let Ω := R.packet.window ∩ ob.target
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n-n))
    let price := (∑ l : Fin (criticalDim n-n), ‖physicalNormalColumnRead (registeredMaterialTensor n) l‖)*(B₁+1)
    let invoice := registeredMaterialInversePrice n material B₁ I₁
    PurchasedNormalRowBounds R.normal (registeredStressCoordinateMetric n) (J+1)
      R.packet.window t (B₁+1) invoice ∧
    PhysicalSourceRowGeometry R.normal.stress site.slope (site.G ∘ (ob.symm : X → M))
      R.normal.frame str Ω R.active w 1 (J+1) (α^2) (max L₀ 1) price (1+invoice) 2 1 ∧
    0 < (site.scale:ℝ)^2*α^2 ∧
    PhysicalSourceRowGeometry R.normal.stress site.σ (site.reference ∘ (ob.symm : X → M))
      R.normal.frame str Ω R.active w 1 (J+1) ((site.scale:ℝ)^2*α^2)
      ((site.scale:ℝ)*max L₀ 1) price (1+invoice) 2 1 := by
  intro ob Ω str price invoice
  have fit : (w:ℝ) ≤ 2*t := by linarith only [width,w.2]
  have rows := window.2.2.2 (J+1) rank
  obtain ⟨sub,geo⟩ := registered_offset_owner_geometry R fit imm rows position
  exact ⟨rows,geo,mul_pos (pow_pos site.scale.property _) (pow_pos positive _),
    registered_visit_unscale_geometry (site:=site) (o:=o)
      (R.packet.openWindow.inter ob.open_target) sub geo⟩

#print axioms registered_offset_actual_owner

/-- Fix all visit prices before choosing a bank. The projection tests
only use the old cell. A centre outside it uses the purchased row
inverse on the full window for the complementary section. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_visit_price
    (shell : cbk.originalOuterShell) (J N : ℕ) (rect : Finset (ℕ × ℕ))
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (nn : ∀ k l, 0 ≤ fee k l)
    (K Cχ cG G₀ upper inverse B₀ ρ₀ value invoice : ℝ) :
    ∃ Ksec Kact W₀ T cap : ℝ, 0 ≤ Ksec ∧ 0 ≤ Kact ∧ 0 ≤ W₀ ∧ 0 ≤ T ∧ 0 ≤ cap ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      ∀ rate : ℝ, (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius rate value) →
      ∀ (i : ↥part.labels) (j : Fin (rooms i.val).packet.count)
        (c : X) (hc : c ∈ closedBall (rooms i.val).center (part.width i.val))
        (t : nativeRadialBodies (ordinaryBody (owner i.val))
          ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j)),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let ob := site.chart (owner i.val)
      let room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
      ∀ {J₀ : ℕ} {τ R₁ : ℝ}, PurchasedNormalRowBounds N₁ met J₀ P.window τ R₁ invoice →
      ∀ {ord : ℕ} {Z : Set X} {ℓ Δ R₀ F₀ E₀ : ℝ},
      PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ (ob.symm : X → M)) N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (P.window ∩ ob.target)
        Z ℓ Δ ord cG G₀ R₀ inverse F₀ E₀ →
      R₀*Δ ≤ upper → J+1 ≤ ord → 0 < ℓ → ℓ ≤ 1 →
      ∀ {d₀ : {s : ℝ // 0<s}} {r₁ : ℝ} {z : X}, (d₀:ℝ) ≤ r₁ → (d₀:ℝ) ≤ ℓ →
      let U := ball z (2*r₁)
      U ⊆ P.window → U ⊆ Z →
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let physical := field.angular.physical addr (field.inside c room t)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let V := (N₁.row c).ker
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : V)
      let basis := (P.registered_visit_basis c room).toBasis
      let attach := fun i => ContinuousLinearMap.smulRightL ℝ V ℂ (basis.coord i).toContinuousLinearMap
      let evaluate := fun i => ContinuousLinearMap.apply ℝ ℂ (tests i)
      let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
      let E := ∑ i, max 1 ‖evaluate i‖
      let D₀ := ((J+2:ℕ):ℝ)*(‖im‖+‖re‖)
      let row := (max 1 ((d₀:ℝ)/ℓ))^(J+1)*|G₀|
      let unit := registeredVisitUnit N₁.stress J N K Cχ T cG row Ksec Kact W₀ B₀ ρ₀ ξ β E D₀
      let k := fun i y => metricKernelProjection (N₁.metric y) (N₁.row y) (basis i).val
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c)
        (fderiv ℝ N₁.row c) ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v := (1+ordinaryPhysicalRowPrice 2 W)^2
      let price := (2:ℝ)^(J+2)*(2*∑ i ∈ Finset.Iic (J+2,J+1), fee i.1 i.2)*u*v
      (∑ i, ‖attach i‖ * ((rect.card:ℝ)*unit)) ≤ cap ∧
      (∀ i, ForcingJet J d₀ U U (k i) T) ∧
      (∀ i, ForcingJet J d₀ U U (fun y => k i y-(basis i).val)
        (T*(if c ∈ U then 4*(r₁/ℓ) else 2))) ∧
      ∀ h₀ η : ℝ, 0 < h₀ → h₀ ≤ 1 → 0 ≤ η →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * h₀^η)
      price*(1+gap⁻¹) ≤ W₀*h₀^(-η) ∧
      ∀ (A B : SchwartzMap X ℂ) (input : Fin 2 → SchwartzMap X ℂ)
        (L₀ : StrongDual ℝ V →L[ℝ] StrongDual ℝ X)
        (r₀ s₀ : SchwartzMap X (StrongDual ℝ V))
        (a b : SchwartzMap X (StrongDual ℝ X)),
      (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
        fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) →
      L₀ = mixedStressRangeSection N₁.stress (N₁.row c) ξ →
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r₀-SchwartzMap.postcompCLM re H
      let ei := s₀-SchwartzMap.postcompCLM im H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ V)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) L₀
      (∀ k l : ℕ,
        SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
        SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er) →
      ∀ w ≤ J,
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l ei) +
        ∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l er)
      let action := Kact*h₀^(-η)*registeredGainSize input (registeredPrimarySectionSlots ids J)
      sectionFee ≤ |(2:ℝ)|⁻¹*Ksec *
        (registeredPrimaryDirect w J r₀ s₀ + ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*action) := by
  classical
  obtain ⟨win,_,winPaid⟩ := registered_visit_window_inverse (n:=n) (M:=M) qFrame met invoice
  obtain ⟨Ksec,Kact,ns,nk,sectionPaid⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_prepaid_section_fee
      (parameter:=parameter) (cbk:=cbk) shell win value J ids fee nn
  obtain ⟨_,W₀,_,nw,anglePaid⟩ := OriginalTerminalTemplates.originalOuterShell.registered_visit_angles
    (parameter:=parameter) (cbk:=cbk) shell J fee nn
  obtain ⟨left,_,leftPaid⟩ := OriginalTerminalTemplates.originalOuterShell.registered_left_price
    (parameter:=parameter) (cbk:=cbk) shell
  obtain ⟨right,_,rightPaid⟩ := OriginalTerminalTemplates.originalOuterShell.pays_right
    (parameter:=parameter) (cbk:=cbk) shell
  obtain ⟨T,cap,nt,nc,fixed⟩ := registered_visit_factor_actual_old_cell_scaled (M:=M) j₀ met qFrame J N rect
    K Cχ cG G₀ upper inverse Ksec Kact W₀ B₀ ρ₀ value right left
  refine ⟨Ksec,Kact,W₀,T,cap,ns,nk,nw,nt,nc,?_⟩
  intro δ₀ positive tiny bank radius site owner rooms part trace rate early i j c hc t
    P N₁ ob room J₀ τ R₁ purchased ord Z ℓ Δ R₀ F₀ E₀ geo rows order lp small
    d₀ r₁ z fits narrow U inside sample field addr physical ξ β V tests basis attach
    evaluate re im E D₀ row unit k pair W u v price
  have domain : U ⊆ P.window ∩ ob.target := fun _ hy =>
    ⟨inside hy,N₁.inside (P.inDomain (inside hy))⟩
  have localGeo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ (ob.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (P.window ∩ ob.target)
      U ℓ Δ ord cG G₀ R₀ inverse F₀ E₀ :=
    {geo with
      gram := fun y hy => geo.gram y (sample hy)
      position := fun k hk y hy => geo.position k hk y (sample hy)
      rows := fun k hk hJ y hy => geo.rows k hk hJ y (sample hy)
      inverse := fun y hy => geo.inverse y (sample hy)
      frameJets := fun k hk y hy => geo.frameJets k hk y (sample hy)}
  have unscaled := registered_visit_unscale_geometry (site:=site) (o:=owner i.val)
    (P.openWindow.inter ob.open_target) domain localGeo
  have result := fixed P j c room t (early i) (rooms i.val).sample_eq.le
    (rightPaid bank (rooms i.val) (trace i.val)) (rooms i.val).tensor_eq (rooms i.val).metric_eq
    unscaled rows order lp small (d:=d₀) (r:=r₁) (u:=z) fits narrow inside Subset.rfl
    (leftPaid bank (rooms i.val) (trace i.val) j c room t)
  refine ⟨result.1,result.2.1,result.2.2,?_⟩
  intro h₀ η hp ha ep gap
  refine ⟨(anglePaid bank rooms part trace i j c hc t).2 h₀ η hp ha ep,?_⟩
  intro A B input L₀ r₀ s₀ a b cost eqn H er ei invFee paid w hw
  exact (sectionPaid bank rooms part trace rate early i j c hc t
    (winPaid N₁ purchased c room) h₀ η hp ha ep A B input L₀ r₀ s₀ a b cost eqn paid w hw).2.2.2

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_visit_price

/-- Pay the two signs for all vectors of the very basis used in
registered_visit_price. The old owner ball contains the gate and the
sampling center separately, with no requirement that they intersect. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_visit_offsets
    (shell : cbk.originalOuterShell) (J : ℕ) (B₁ I₁ value cG G₀ : ℝ)
    (hcG : 0 < cG) (hg : 0 ≤ G₀) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      ∀ rate : ℝ, (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius rate value) →
      ∀ (i : ↥part.labels) (j : Fin (rooms i.val).packet.count)
        (c : X) (hc : c ∈ closedBall (rooms i.val).center (part.width i.val))
        (t : nativeRadialBodies (ordinaryBody (owner i.val))
          ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j)),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let ob := site.chart (owner i.val)
      let room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
      let basis := (P.registered_visit_basis c room).toBasis
      ∀ (w : {s : ℝ // 0 < s}) {τ : ℝ}, (w:ℝ) = τ/128 → (w:ℝ) ≤ 1 →
      (rooms i.val).radius = τ/4 → part.width i.val = (rooms i.val).radius/2 →
      PurchasedNormalRowBounds N₁ met (J+1) P.window τ B₁ I₁ →
      RegisteredOffsetMap (site.G ∘ (ob.symm : X → M)) J w (rooms i.val).active cG G₀ →
      ∀ U ⊆ closedBall (rooms i.val).center (part.width i.val), ∀ p : Fin n,
        Nonempty (RegisteredOffsetExtension c U w J K (P.ordinaryOffsetSymbols j c t (basis p) 1)) ∧
        Nonempty (RegisteredOffsetExtension c U w J K (P.ordinaryOffsetSymbols j c t (basis p) (-1))) := by
  obtain ⟨right,_,rightPaid⟩ := OriginalTerminalTemplates.originalOuterShell.pays_right
    (parameter:=parameter) (cbk:=cbk) shell
  let cap := max 1 (max value right)
  have one : 1 ≤ cap := le_max_left _ _
  by_cases hm : ∀ v : S, v ≠ 0 → 0 < met v v
  · obtain ⟨K,nn,pay⟩ := registered_primary_offset_purchase (M:=M)
      qFrame J j₀ met hm B₁ I₁ cap cG G₀ hcG hg (zero_le_one.trans one)
    refine ⟨K,nn,?_⟩
    intro δ₀ positive tiny bank radius site owner rooms part trace rate early i j c hc t
      P N₁ ob room basis w τ width small rad kept rows geo U sub p
    have wp := w.2
    have fit : (w:ℝ) ≤ 2*τ := by linarith only [wp,width]
    let u := (rooms i.val).center
    let O := ball u (2*(16*(w:ℝ)))
    let V := ball u ((7/4:ℝ)*(16*(w:ℝ)))
    have active : O = (rooms i.val).active := by
      change ball u (2*(16*(w:ℝ))) = ball u (rooms i.val).radius
      rw [rad,width]
      congr 1
      ring
    have inside : O ⊆ P.window := by rw [active]; exact (rooms i.val).subset
    have inner : closedBall u (part.width i.val) ⊆ V := by
      apply closedBall_subset_ball
      linarith only [wp,width,rad,kept]
    have same : site.reference ∘ (ob.symm : X → M) =
        (site.scale:ℝ) • (site.G ∘ (ob.symm : X → M)) := by
      funext x
      exact (smul_inv_smul₀ site.scale.property.ne' (site.reference (ob.symm x))).symm
    obtain ⟨hf,hr⟩ := P.registered_visit_symbols (early i) (rooms i.val).sample_eq.le
      (rightPaid bank (rooms i.val) (trace i.val)) j c room t
    have unit : ‖(basis p).val‖ = 1 := (P.registered_visit_basis c room).norm_eq_one p
    rw [← active] at geo
    obtain ⟨⟨pos⟩,⟨neg⟩⟩ := pay P (rooms i.val).tensor_eq (rooms i.val).metric_eq u w
      small fit inside rows _ _ site.scale.property.ne' same geo j c (inner hc) t
      (hf.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (hr.trans ((le_max_right _ _).trans (le_max_right _ _))) (basis p) (unit.le.trans one)
    exact ⟨⟨pos.restrict (sub.trans inner)⟩,⟨neg.restrict (sub.trans inner)⟩⟩
  · refine ⟨0,le_rfl,?_⟩
    intro δ₀ positive tiny bank radius site owner rooms part trace rate early i j c hc t P N₁ ob room
    apply False.elim
    apply hm
    have fixed : N₁.metric c = met := congrFun (rooms i.val).metric_eq c
    simpa only [fixed] using N₁.positive c (P.inDomain room)

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_visit_offsets
end RegisteredOuterVisit

end RegisteredOuterAction
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
