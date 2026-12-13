import CriticalEmbedding.Feedback.ActualSupportCosts
import CriticalEmbedding.Feedback.AngularCost
import CriticalEmbedding.Feedback.IntegralDepth
import CriticalEmbedding.Feedback.PricedObstruction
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
/-- Each partition of this book inherits the same charge before the
amplitude, the two bands and the angular tables are selected. -/
def OriginalTerminalTemplates.registeredActualFields
    (cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
      (fun _ _ k ↦ nativeSamplingUnitBall k) r) : Prop :=
    ∃ K>0, ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
      (∀ y, (rooms y).packet.RightPrice K) ∧ part.RegisteredGridPurchase rooms K

theorem OriginalTerminalTemplates.registeredRightBills.actual_grid
    (paid : OriginalTerminalTemplates.registeredRightBills (parameter:=parameter) cbk) :
    OriginalTerminalTemplates.registeredActualFields (parameter:=parameter) cbk := by
  obtain ⟨K,hK,read⟩ := paid
  refine ⟨K,hK,?_⟩
  intro δ₀ positive small bank rad site owner rooms part trace
  have paidField (x:M) := read bank (rooms x) (trace x)
  exact ⟨paidField,part.registered_gauge_actual_grid rooms (fun i => paidField i.val)⟩

#print axioms OriginalTerminalTemplates.registeredRightBills.actual_grid

section RegisteredActualAdmission
open Installation.PolarGap

/-- Read the actual failed stage. No further lower singular value,
Gaussian cap, admitted bandwidth or cutoff radius has to be chosen. -/
theorem OriginalTerminalTemplates.registeredActualFields.admission [DecidableEq L]
    (paid : OriginalTerminalTemplates.registeredActualFields (parameter:=parameter) cbk) :
    ∃ K > 0, ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {tol physical γ scalar : ℝ} {firstGrade : ℕ}
      (quote : bank.WeakMaterialQuote tol physical γ scalar firstGrade)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ) {weightL α : ℝ}, 0 < α →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
          (nativeGridFeedbackDepth n failed.stage)) failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      let value := radialMaterialValueFee n r quote.gaussianValue
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        part.PhysicalBumps rooms (t/128) →
        (∀ order x, (x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β) →
          ∀ i a, part.admitsBand rooms order P x failed.state.amplitude i a) →
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        (∀ y, (rooms y).ground.cut = physicalGroundCutoff n ∧
          (rooms y).packet.PolynomialGaussianBounds rad quote.«λ» value) →
        (∀ y, (rooms y).packet.RightPrice K) ∧
        ∃ hp : 0 < quote.«λ», part.RegisteredAdmittedGrids rooms P scalar quote.«λ» value α K hp := by
  obtain ⟨K,hK,buy⟩ := paid
  refine ⟨K,hK,?_⟩
  intro δ₀ positive small bank tol physical γ scalar firstGrade quote chosen centers e widthSmall
    Fout μ h₀ room cap failed smooth hμ hμ₁ P geometry phase wave weightL α hα flight source
    site t rad value owner rooms part bumps admitted trace seen material
  obtain ⟨right,grid⟩ := buy bank rooms part trace
  obtain ⟨_,_,_,_,_,_,_,_,hp,_⟩ := quote.numbers
  refine ⟨right,hp,?_⟩
  intro x band d₀ τ step F
  refine ⟨fun k => registeredGaugeNodePrice_nonneg _ _ _ _ _,?_⟩
  intro order p atoms
  let w : {v:ℝ // 0<v} := ⟨t/128,bumps.choose⟩
  have width : (d₀:ℝ) ≤ w := by
    change Real.sqrt (failed.state.amplitude^x) ≤
      (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))/128
    rw [show blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β) =
      blockExponent failed.stage/2-blockExponent failed.stage/640 by ring]
    exact (flight.2.2 x band).2.1
  have floor := RegisteredFailedStage.radial_slow_floor failed smooth hμ hμ₁ P geometry
    phase wave source
  exact (grid order p scalar step atoms P band w width bumps (fun i => (material i.val).1)
    quote.«λ» value hp (fun i => (material i.val).2) weightL α hα (admitted order x band)
    (fun i z hz => floor (owner i.val) z (seen i.val hz))).2

#print axioms OriginalTerminalTemplates.registeredActualFields.admission

private def registered_axis {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (chart : (ℝ × W) ≃L[ℝ] StrongDual ℝ X) : X :=
  let d := (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv
  (InnerProductSpace.toDual ℝ X).symm
    ((ContinuousLinearMap.fst ℝ ℝ W).comp (chart.symm.toContinuousLinearMap.comp d.toContinuousLinearMap))

private theorem registered_axis_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (chart : (ℝ × W) ≃L[ℝ] StrongDual ℝ X) (p : W) :
    chart (1,p) (registered_axis chart) = 1 := by
  let d := InnerProductSpace.toDual ℝ X
  let v := d.symm (chart (1,p))
  have same : d v = chart (1,p) := d.apply_symm_apply _
  let read := (ContinuousLinearMap.fst ℝ ℝ W).comp (chart.symm.toContinuousLinearMap.comp
    d.toContinuousLinearEquiv.toContinuousLinearMap)
  have eq : d (registered_axis chart) = read := d.apply_symm_apply _
  calc
    _ = inner ℝ v (registered_axis chart) :=
      congrArg (fun f : StrongDual ℝ X => f (registered_axis chart)) same.symm
    _ = inner ℝ (registered_axis chart) v := real_inner_comm _ _
    _ = read v := DFunLike.congr_fun eq v
    _ = 1 := by
      change (chart.symm (d v)).1 = 1
      rw [same,chart.symm_apply_apply]

/-- The vector normalizing the phase is constant along the entire
material sheet. Its norm is bounded on the finite original book. -/
theorem OriginalTerminalTemplates.registered_angle_axis :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
      (part : ReachedGaussianPartition rooms) (i : ↥part.labels)
      (trace : OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms i.val) true)
      (a : Fin (rooms i.val).packet.count)
      (N : ℕ) (first : 1 ≤ N) (v : {s:ℝ // 0<s}) (rate value fee : ℝ),
      (rooms i.val).packet.PolynomialGaussianBounds rad rate value →
      (∀ K ⊆ (rooms i.val).packet.window, (rooms i.val).packet.JointCoefficientPrice N v K fee) →
      let P := (rooms i.val).packet
      let field := P.original a
      ∃ q₀ : X, ‖q₀‖ ≤ B₀ ∧ ∀ θ : P.commonBody,
      let p := fun z => (z,field.offset z + P.samplingRadius • (P.key a θ).val)
      ∃ κ ∈ Icc 1 (1+rad), ∀ z ∈ (part.equation rooms i).domain, field.frequency (p z) q₀ = κ := by
  classical
  let I := Σ o : L, Σ l : cbk.rooms o true, (cbk.template o true l).centers
  let axis := fun j : I => registered_axis ((cbk.template j.1 true j.2.1).source j.2.2.val).chart
  refine ⟨∑ j, ‖axis j‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro δ₀ positive small bank rad site owner rooms part i trace a N first v rate value fee early joint
    P field
  let sheet := trace.registered_sheet (anchors:=bank) a
  let j : I := ⟨owner i.val,sheet.live.room,sheet.live.center⟩
  refine ⟨axis j,Finset.single_le_sum (fun l _ => norm_nonneg (axis l)) (Finset.mem_univ j),?_⟩
  intro θ p
  let t := nativeRadialSourceSplit _ (sheet.take (P.key a θ)).val
  let κ := 1+rad*(t.2+1/2)
  have rp : 0 ≤ rad := P.radius_pos.le.trans_eq (rooms i.val).sample_eq
  have low : -(1/2:ℝ) ≤ t.2 := (sheet.take (P.key a θ)).property.2.1
  have one : 1 ≤ κ := le_add_of_nonneg_right (mul_nonneg rp (by linarith only [low]))
  have high : t.2 ≤ 1/2 := (sheet.take (P.key a θ)).property.2.2
  refine ⟨κ,⟨one,add_le_add le_rfl (mul_le_of_le_one_right rp (by linarith only [high]))⟩,?_⟩
  intro z hz
  let raw := frozen_mean_jet (rooms i.val).normal (sheet.frozen.mark,sheet.frozen.action) z
  let ξ := κ • sheet.live.directionAt (book:=cbk) raw rad t.1
  let id₀ := ContinuousLinearMap.id ℝ X
  have same := (sheet.reference z ((rooms i.val).subset hz)).2.2.2
    (materialChartPart (site.chart (owner i.val)) (part.part i)) (part.charts i).1
    (part.charts i).2.1 (part.charts i).2.2.1 0 θ 0 v N first rate value fee early joint z hz id₀ id₀
  change ‖((rooms i.val).ground.gate z • field.frequency (p z)).comp id₀ - ξ.comp id₀‖ ≤ _ at same
  rw [((rooms i.val).ground.plateau z (subset_closure hz)).eq_of_nhds,one_smul] at same
  have matchFreq : field.frequency (p z) = ξ := by
    have e : ‖field.frequency (p z) - ξ‖ ≤ 0 := by
      simpa only [id₀,ContinuousLinearMap.comp_id,dist_self,mul_zero,zero_mul,sub_self,norm_zero,
        add_zero] using same
    exact sub_eq_zero.mp (norm_le_zero_iff.mp e)
  rw [matchFreq]
  change κ * (sheet.live.directionAt (book:=cbk) raw rad t.1 (axis j)) = κ
  have unit : sheet.live.directionAt (book:=cbk) raw rad t.1 (axis j) = 1 :=
    registered_axis_eq ((cbk.template j.1 true j.2.1).source j.2.2.val).chart _
  rw [unit,mul_one]

#print axioms OriginalTerminalTemplates.registered_angle_axis

theorem OriginalTerminalTemplates.registered_center_axis :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {rad : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
      (part : ReachedGaussianPartition rooms) (i : ↥part.labels)
      (trace : OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms i.val) true)
      (a : Fin (rooms i.val).packet.count) (θ : (rooms i.val).packet.commonBody)
      (N : ℕ) (first : 1 ≤ N) (v : {s:ℝ // 0<s}) (rate value fee : ℝ),
      (rooms i.val).packet.PolynomialGaussianBounds rad rate value →
      (∀ K ⊆ (rooms i.val).packet.window, (rooms i.val).packet.JointCoefficientPrice N v K fee) →
      let P := (rooms i.val).packet
      let field := P.original a
      let p := fun z => (z,field.offset z + P.samplingRadius • (P.key a θ).val)
      ∃ q₀ : X, ‖q₀‖ ≤ B₀ ∧ ∀ z ∈ (part.equation rooms i).domain, field.frequency (p z) q₀ = 1 := by
  obtain ⟨B₀,nn,buy⟩ := OriginalTerminalTemplates.registered_angle_axis (cbk:=cbk) (parameter:=parameter)
  refine ⟨B₀,nn,?_⟩
  intro δ₀ positive small bank rad site owner rooms part i trace a θ N first v rate value fee early joint
    P field p
  obtain ⟨q₀,cap,all⟩ := buy bank rooms part i trace a N first v rate value fee early joint
  obtain ⟨κ,range,same⟩ := all θ
  have pos := zero_lt_one.trans_le range.1
  refine ⟨κ⁻¹ • q₀,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ range.1)).trans cap
  intro z hz
  rw [map_smul,smul_eq_mul,show field.frequency (p z) q₀ = κ from same z hz,inv_mul_cancel₀ pos.ne']

#print axioms OriginalTerminalTemplates.registered_center_axis

set_option maxHeartbeats 50000000 in
/-- The constants depend on the elected book, first jet floor, order
and the prepaid joint Gaussian fee. The failed state and its frames
are quantified only afterwards. -/
theorem OriginalTerminalTemplates.registered_paid_center_columns_with_prices [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ B₀ D₀ D₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        let field := P₀.original a
        let p := fun z => (z,field.offset z + P₀.samplingRadius • (P₀.key a θ).val)
        let ξ := fun z => field.frequency (p z)
        let b := fun k z => field.angular.right (p z) k
        let F := site.reference ∘ ((site.chart (owner i.val)).symm : X → M)
        let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
        ForcingJet J w O O ξ fee ∧
        ForcingJet J w O O (fun z => dualTangentLift (T z) (ξ z)) D₀ ∧
        ∀ k, ForcingJet J w O O (site.slope • b k)
          (registeredRightJetPrice n J B₀ (max 1 weightL) fee) ∧
          ForcingJet J w O O (fun z => registeredSlowColumn (site:=site) (owner i.val) z (b k z)) D₁ := by
  obtain ⟨B₀,nn,axes⟩ := OriginalTerminalTemplates.registered_center_axis (cbk:=cbk) (parameter:=parameter)
  obtain ⟨D₀,D₁,h₀,h₁,buy⟩ := registered_center_columns (h:=qFrame) (tensor:=j₀)
    (metric:=met) (M:=M) (L:=L) J weightL α B₀ fee ha
  refine ⟨B₀,D₀,D₁,nn,h₀,h₁,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap aux grade flight source site t rad owner rooms part
    trace seen i a θ N rate value v width first enough P₀ early joint w O field p ξ b F T
  have axis := axes bank rooms part i (trace i.val) a θ N first v rate value fee early joint
  have within : (w:ℝ) ≤ v := (registered_flight_grid_gain P site rfl v width flight).2.1
  have target : O ⊆ (site.chart (owner i.val)).target :=
    fun z hz => (rooms i.val).normal.inside (P₀.inDomain ((rooms i.val).subset hz))
  obtain ⟨floor,tangent,hess⟩ := RegisteredFailedStage.registered_center_jets_with_prices (aux:=aux) failed smooth hμ hμ₁
    P geometry phase wave (prices.prices failed.stage).2.1 source J grade (owner i.val) O
    (part.equation rooms i).openDomain target (seen i.val)
  exact buy (site:=site) (owner:=owner) (rad:=rad) (hosts:=fun o => momentCore o) (law:=fun o => nativeRadialLaws (ordinaryLaw o))
    (bodies:=fun o => nativeRadialBodies (ordinaryBody o)) rooms part i a θ N v w enough within
    joint axis floor tangent hess

set_option maxHeartbeats 50000000 in
theorem OriginalTerminalTemplates.registered_paid_center_columns_at_order [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ B₀ D₀ D₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        let field := P₀.original a
        let p := fun z => (z,field.offset z + P₀.samplingRadius • (P₀.key a θ).val)
        let ξ := fun z => field.frequency (p z)
        let b := fun k z => field.angular.right (p z) k
        let F := site.reference ∘ ((site.chart (owner i.val)).symm : X → M)
        let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
        ForcingJet J w O O ξ fee ∧
        ForcingJet J w O O (fun z => dualTangentLift (T z) (ξ z)) D₀ ∧
        ∀ k, ForcingJet J w O O (site.slope • b k)
          (registeredRightJetPrice n J B₀ (max 1 weightL) fee) ∧
          ForcingJet J w O O (fun z => registeredSlowColumn (site:=site) (owner i.val) z (b k z)) D₁ := by
  obtain ⟨B₀,D₀,D₁,nn,h₀,h₁,buy⟩ := OriginalTerminalTemplates.registered_paid_center_columns_with_prices
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨B₀,D₀,D₁,nn,h₀,h₁,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap grade
  exact buy bank failed smooth hμ hμ₁ P geometry phase wave prices (orderCap:=orderCap) (aux:=chosen.block) grade

set_option maxHeartbeats 50000000 in
theorem OriginalTerminalTemplates.registered_paid_center_columns [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ B₀ D₀ D₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      J+1 ≤ quarticFeedbackOrder (chosen.block (failed.stage+1)).grade (nativeGridFeedbackDepth n failed.stage) →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
          (nativeGridFeedbackDepth n failed.stage)) failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        let field := P₀.original a
        let p := fun z => (z,field.offset z + P₀.samplingRadius • (P₀.key a θ).val)
        let ξ := fun z => field.frequency (p z)
        let b := fun k z => field.angular.right (p z) k
        let F := site.reference ∘ ((site.chart (owner i.val)).symm : X → M)
        let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
        ForcingJet J w O O ξ fee ∧
        ForcingJet J w O O (fun z => dualTangentLift (T z) (ξ z)) D₀ ∧
        ∀ k, ForcingJet J w O O (site.slope • b k)
          (registeredRightJetPrice n J B₀ (max 1 weightL) fee) ∧
          ForcingJet J w O O (fun z => registeredSlowColumn (site:=site) (owner i.val) z (b k z)) D₁ := by
  obtain ⟨B₀,D₀,D₁,nn,h₀,h₁,buy⟩ := OriginalTerminalTemplates.registered_paid_center_columns_at_order
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨B₀,D₀,D₁,nn,h₀,h₁,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices grade
  exact buy bank failed smooth hμ hμ₁ P geometry phase wave prices grade

#print axioms OriginalTerminalTemplates.registered_paid_center_columns

set_option maxHeartbeats 50000000 in
/-- The constants depend on the elected book, first jet floor, order
and the prepaid joint Gaussian fee. The failed state and its frames
are quantified only afterwards. -/
theorem OriginalTerminalTemplates.registered_paid_center_parameters_with_prices [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        ∀ d : ℝ, |d| ≤ 1 → ForcingJet J w O O (part.registeredCenterParameters rooms i a θ d) A := by
  obtain ⟨B₀,D₀,D₁,_,_,_,buy⟩ := OriginalTerminalTemplates.registered_paid_center_columns_with_prices
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  let C := registeredRightJetPrice n J B₀ (max 1 weightL) fee
  refine ⟨registeredCenterParameterPrice J fee C D₀ D₁,le_max_left _ _,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap aux grade flight source site t rad owner rooms part
    trace seen i a θ N rate value v width first enough P₀ early joint w O
  have input := buy bank failed smooth hμ hμ₁ P geometry phase wave prices (aux:=aux) grade flight source
    rooms part trace seen i a θ N rate value v width first enough early joint
  have within : (w:ℝ) ≤ v := (registered_flight_grid_gain P site rfl v width flight).2.1
  exact part.registered_center_parameters rooms i a θ enough within joint input

set_option maxHeartbeats 50000000 in
theorem OriginalTerminalTemplates.registered_paid_center_parameters_at_order [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        ∀ d : ℝ, |d| ≤ 1 → ForcingJet J w O O (part.registeredCenterParameters rooms i a θ d) A := by
  obtain ⟨A,ha₀,buy⟩ := OriginalTerminalTemplates.registered_paid_center_parameters_with_prices
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨A,ha₀,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap grade
  exact buy bank failed smooth hμ hμ₁ P geometry phase wave prices (orderCap:=orderCap) (aux:=chosen.block) grade

set_option maxHeartbeats 50000000 in
theorem OriginalTerminalTemplates.registered_paid_center_parameters [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      J+1 ≤ quarticFeedbackOrder (chosen.block (failed.stage+1)).grade (nativeGridFeedbackDepth n failed.stage) →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
          (nativeGridFeedbackDepth n failed.stage)) failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (θ : (rooms i.val).packet.commonBody) (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        ∀ d : ℝ, |d| ≤ 1 → ForcingJet J w O O (part.registeredCenterParameters rooms i a θ d) A := by
  obtain ⟨A,ha₀,buy⟩ := OriginalTerminalTemplates.registered_paid_center_parameters_at_order
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨A,ha₀,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices grade
  exact buy bank failed smooth hμ hμ₁ P geometry phase wave prices grade

#print axioms OriginalTerminalTemplates.registered_paid_center_parameters

set_option maxHeartbeats 70000000 in
/-- One center table bought at the largest order serves every lower
integral order. The same angular rule and mass are used in all slots. -/
theorem OriginalTerminalTemplates.registered_paid_fine_integrals_with_prices [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        let d : {s:ℝ // 0<s} :=
          ⟨Real.sqrt (site.amplitude^(blockExponent failed.stage+2*P.β)),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        part.PhysicalBumps rooms v → 16*(v:ℝ) ≤ part.width i.val →
        (rooms i.val).ground.cut = physicalGroundCutoff n →
        ∀ (rp : 0 < rate) (order j l : ℕ), j+(l+n+1) ≤ J →
        ∀ (Q : OriginalAngularAtoms (part.gaussian rooms order i).law₀)
          (mass : X → ℝ) (B : ℝ), ForcingJet (j+(l+n+1)) w O O mass B →
        let depth := j+(l+n+1)
        let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (depth+1)
        let cap := fun s : Fin n × Fin n =>
          let cost := registeredCommonFee depth (nativeSlotBasis n s.1) (nativeSlotBasis n s.2)
            rate A amp rp
          registeredKernelIntegral n rate
            ((2:ℝ)^depth * ((P₀.density a:ℝ)*B) * ((part.gaussian rooms order i).law₀.real univ * cost))
        let center := ∑ s, cap s
        let mixed := ((l+n+1+1:ℕ):ℝ)*center
        let K := closedBall (rooms i.val).center (part.width i.val)
        let Z := closedBall (0:X) (2/τ)
        0 ≤ center ∧ 0 ≤ mixed ∧ IsCompact Z ∧ ∀ p₀ p₁ : Fin n,
          let H₀ := part.registeredCommonSource rooms order i a Q mass d τ
            (nativeSlotBasis n p₀) (nativeSlotBasis n p₁)
          ContDiff ℝ ∞ H₀ ∧
          (∀ z ∉ K, ∀ y, H₀ (z,y) = 0) ∧ (∀ y ∉ Z, ∀ z, H₀ (z,y) = 0) ∧
          (∀ k ≤ j, ∀ x : X, (w:ℝ)^k *
            (∫ y : X, ‖iteratedFDeriv ℝ k (fun t => H₀ (t-(d:ℝ) • y,y)) x‖) ≤ center) ∧
          ∀ k ≤ j, ∀ x : X, (∑ m ∈ Finset.range (l+n+1+1),
            ∫ y, ‖iteratedFDeriv ℝ m (shiftedBanachSource (frozenSiteTensor H₀ k) d x) y‖) ≤ mixed := by
  obtain ⟨A,one,table⟩ := OriginalTerminalTemplates.registered_paid_center_parameters_with_prices
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨A,one,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cutoff failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap aux grade flight source site t rad owner rooms part
    trace seen i a N rate value v width first enough P₀ early joint w O d τ bumps wide cut
    rp order j l low Q mass B mp depth amp cap center mixed K Z
  have coarse : (w:ℝ) ≤ v := (registered_flight_grid_gain P site rfl v width flight).2.1
  obtain ⟨tp,smallτ,_,fine,reach⟩ := part.registered_common_fine_flight rooms i P v wide coarse
  have narrow : |(d:ℝ)| ≤ 1 := by
    rw [abs_of_pos d.property]
    exact fine.trans (coarse.trans bumps.choose_spec.1)
  have data (θ : P₀.commonBody) : ForcingJet depth w O O
      (part.registeredCenterParameters rooms i a θ d) A :=
    registered_integral_lower low (table bank failed smooth hμ hμ₁ P geometry phase wave prices (aux:=aux) grade
      flight source rooms part trace seen i a θ N rate value v width first enough early joint d narrow)
  have each (s : Fin n × Fin n) :=
    (part.registered_common_integrals rooms order i a j l d w v fine coarse bumps cut τ rate value A
      tp smallτ rp reach early (nativeSlotBasis n s.1) (nativeSlotBasis n s.2) data).2 Q mass B mp
  have nn (s : Fin n × Fin n) : 0 ≤ cap s := (each s).2.2.2.1
  have cn : 0 ≤ center := Finset.sum_nonneg (fun s _ => nn s)
  refine ⟨cn,mul_nonneg (Nat.cast_nonneg _) cn,isCompact_closedBall _ _,?_⟩
  intro p₀ p₁ H₀
  have bound : cap (p₀,p₁) ≤ center :=
    Finset.single_le_sum (fun s _ => nn s) (Finset.mem_univ (p₀,p₁))
  obtain ⟨reg,off,dead,_,_,slow,fast⟩ := each (p₀,p₁)
  exact ⟨reg,off,dead,fun k hk x => (slow k hk x).trans bound,
    fun k hk x => (fast k hk x).trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))⟩

set_option maxHeartbeats 50000000 in
theorem OriginalTerminalTemplates.registered_paid_fine_integrals [DecidableEq L]
    (J : ℕ) (weightL α fee : ℝ) (ha : 0 < α) :
    ∃ A : ℝ, 1 ≤ A ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage) (geometry : MixedPriceGeometry atlas)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ}, J+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count)
          (N : ℕ) (rate value : ℝ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → J ≤ N →
        let P₀ := (rooms i.val).packet
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let O := (part.equation rooms i).domain
        let d : {s:ℝ // 0<s} :=
          ⟨Real.sqrt (site.amplitude^(blockExponent failed.stage+2*P.β)),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        part.PhysicalBumps rooms v → 16*(v:ℝ) ≤ part.width i.val →
        (rooms i.val).ground.cut = physicalGroundCutoff n →
        ∀ (rp : 0 < rate) (order j l : ℕ), j+(l+n+1) ≤ J →
        ∀ (Q : OriginalAngularAtoms (part.gaussian rooms order i).law₀)
          (mass : X → ℝ) (B : ℝ), ForcingJet (j+(l+n+1)) w O O mass B →
        let depth := j+(l+n+1)
        let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (depth+1)
        let cap := fun s : Fin n × Fin n =>
          let cost := registeredCommonFee depth (nativeSlotBasis n s.1) (nativeSlotBasis n s.2)
            rate A amp rp
          registeredKernelIntegral n rate
            ((2:ℝ)^depth * ((P₀.density a:ℝ)*B) * ((part.gaussian rooms order i).law₀.real univ * cost))
        let center := ∑ s, cap s
        let mixed := ((l+n+1+1:ℕ):ℝ)*center
        let K := closedBall (rooms i.val).center (part.width i.val)
        let Z := closedBall (0:X) (2/τ)
        0 ≤ center ∧ 0 ≤ mixed ∧ IsCompact Z ∧ ∀ p₀ p₁ : Fin n,
          let H₀ := part.registeredCommonSource rooms order i a Q mass d τ
            (nativeSlotBasis n p₀) (nativeSlotBasis n p₁)
          ContDiff ℝ ∞ H₀ ∧
          (∀ z ∉ K, ∀ y, H₀ (z,y) = 0) ∧ (∀ y ∉ Z, ∀ z, H₀ (z,y) = 0) ∧
          (∀ k ≤ j, ∀ x : X, (w:ℝ)^k *
            (∫ y : X, ‖iteratedFDeriv ℝ k (fun t => H₀ (t-(d:ℝ) • y,y)) x‖) ≤ center) ∧
          ∀ k ≤ j, ∀ x : X, (∑ m ∈ Finset.range (l+n+1+1),
            ∫ y, ‖iteratedFDeriv ℝ m (shiftedBanachSource (frozenSiteTensor H₀ k) d x) y‖) ≤ mixed := by
  obtain ⟨A,ha₀,buy⟩ := OriginalTerminalTemplates.registered_paid_fine_integrals_with_prices
    (cbk:=cbk) (parameter:=parameter) J weightL α fee ha
  refine ⟨A,ha₀,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P geometry phase wave prices orderCap grade
  exact buy bank failed smooth hμ hμ₁ P geometry phase wave prices (orderCap:=orderCap) (aux:=chosen.block) grade

#print axioms OriginalTerminalTemplates.registered_paid_center_parameters_at_order
#print axioms OriginalTerminalTemplates.registered_paid_fine_integrals


open Installation.FirstJetClass

end RegisteredActualAdmission
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
