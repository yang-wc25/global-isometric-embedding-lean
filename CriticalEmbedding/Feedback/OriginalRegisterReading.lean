import CriticalEmbedding.Feedback.QuadraticTotals
import CriticalEmbedding.Feedback.RegisteredTickets

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000
open GaussianPrimary Metric
open scoped MeasureTheory
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M

section OriginalRegisterReading
open SignedPencils SignedPencils.P03 SignedPencils.P04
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
variable (fullBank : cbk.Anchors δ₁ δpos δsmall)


set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 18000

section RegisteredSignedSectionPrices
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The signed bank supplies rank on the entire sheet. The inverse
therefore costs no power of the amplitude. The solve on that same
sheet loses just η, independently of the derivative order. -/
theorem registered_signed_section_prices
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (part : ReachedGaussianPartition rooms)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (rooms p) true) :
    ∃ Ksec Kang : ℝ, 0 ≤ Ksec ∧ 0 ≤ Kang ∧
    ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : nativeRadialBodies (ordinaryBody (owner i.val)) ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      (∀ T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X,
        T = mixedStressRangeSection N₁.stress (N₁.row c) ξ →
        ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T ≤ Ksec) ∧
      ∀ a η : ℝ, 0 < a → a ≤ 1 → 0 ≤ η →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * a^η)
      (1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹) ≤
        Kang*a^(-η) := by
  classical
  have select (i : ↥part.labels) (j : Fin (rooms i.val).packet.count) :=
    registered_section_on_sheet (rooms i.val).packet j
      (isCompact_closedBall (rooms i.val).center (part.width i.val))
      (fun _ hz => (rooms i.val).subset ((part.buffer i.val).2 hz).1)
      ((rooms i.val).compact j)
      (fun c hc t => (trace i.val).sheet_kernel_dimension (anchors:=fullBank) (q:=parameter) j c
        ((rooms i.val).subset ((part.buffer i.val).2 hc).1) t)
  choose cap positive uniform using select
  obtain ⟨Kang,nK,angular⟩ := ReachedGaussianPartition.registered_leading_gap_price
    (site:=site) (owner:=owner) (tensor:=j₀) (met:=met) (Host:=fun i => momentCore i)
    (law:=fun i => nativeRadialLaws (ordinaryLaw i))
    (body:=fun i => nativeRadialBodies (ordinaryBody i)) (rad:=radius) rooms part
  have nn (i : ↥part.labels) : 0 ≤ ∑ j, cap i j :=
    Finset.sum_nonneg fun j _ => (positive i j).le
  refine ⟨∑ i, ∑ j, cap i j,Kang,Finset.sum_nonneg (fun i _ => nn i),nK,?_⟩
  intro i j c hc t P N₁ field addr ξ β pair W
  constructor
  · intro T hT
    rw [hT]
    have row : cap i j ≤ ∑ k, cap i k :=
      Finset.single_le_sum (fun k _ => (positive i k).le) (Finset.mem_univ j)
    have all : (∑ k, cap i k) ≤ ∑ l, ∑ k, cap l k :=
      Finset.single_le_sum (fun l _ => nn l) (Finset.mem_univ i)
    exact (uniform i j c hc t).trans (row.trans all)
  intro a η ha small ep gap
  simpa only [zero_add,neg_mul,one_mul] using angular i j c hc t a 0 η ha small le_rfl ep

#print axioms registered_signed_section_prices

private theorem registered_first_order_slots (J : ℕ) :
    ∃ out : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ A : SchwartzMap X ℂ, ∀ l ∈ Finset.range (J+2), ∀ i : Fin n,
      let cost := C*(out.sup (schwartzSeminormFamily ℂ X ℂ)) A
      SchwartzMap.seminorm ℂ 0 l (∂_{EuclideanSpace.single i (1:ℝ)} A) ≤ cost ∧
      SchwartzMap.seminorm ℂ 0 l (SchwartzMap.smulLeftCLM ℂ (fun y:X ↦ (y i:ℂ)) A) ≤ cost := by
  classical
  let p := (Finset.Iic (0,J+1)).sup (schwartzSeminormFamily ℂ X ℂ)
  have hp : Continuous p := Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℂ X ℂ).continuous_seminorm i
  let op := fun (b : Bool) (i : Fin n) =>
    if b then LineDeriv.lineDerivOpCLM ℂ (SchwartzMap X ℂ) (EuclideanSpace.single i (1:ℝ))
    else SchwartzMap.smulLeftCLM ℂ (fun y:X ↦ (y i:ℂ))
  let q := (Finset.univ : Finset (Bool × Fin n)).sup
    (fun a => p.comp (op a.1 a.2).toLinearMap)
  have hq : Continuous q := Seminorm.continuous_finsetSup fun a _ => hp.comp (op a.1 a.2).continuous
  obtain ⟨out,C,_,bound⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ X ℂ) q hq
  refine ⟨out,C,C.property,?_⟩
  intro A l hl i cost
  have hi : (0,l) ∈ Finset.Iic (0,J+1) := Finset.mem_Iic.mpr
    ⟨le_rfl,Nat.le_of_lt_succ (Finset.mem_range.mp hl)⟩
  have each (b : Bool) : SchwartzMap.seminorm ℂ 0 l (op b i A) ≤ cost := by
    have step : p (op b i A) ≤ q A :=
      Seminorm.le_finset_sup_apply (p:=fun a : Bool × Fin n => p.comp (op a.1 a.2).toLinearMap)
        (i:=(b,i)) (Finset.mem_univ _)
    exact (Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℂ X ℂ)
      (x:=op b i A) hi).trans (step.trans (bound A))
  constructor
  · simpa [op,LineDeriv.lineDerivOpCLM] using each true
  · simpa [op] using each false

private theorem registered_frozen_row_fee {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (x f : Fin n → K →L[ℝ] ℂ) (A : SchwartzMap X ℂ) (l : ℕ) {C cost : ℝ}
    (nc : 0 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C) (hf : ∀ i, ‖f i‖ ≤ C)
    (bounds : ∀ i : Fin n,
      SchwartzMap.seminorm ℂ 0 l (∂_{EuclideanSpace.single i (1:ℝ)} A) ≤ cost ∧
      SchwartzMap.seminorm ℂ 0 l (SchwartzMap.smulLeftCLM ℂ (fun y:X ↦ (y i:ℂ)) A) ≤ cost) :
    SchwartzMap.seminorm ℝ 0 l (registeredProfileRow 2 x f A) ≤
      ((1+‖Complex.I*((2:ℝ):ℂ)‖)*(n:ℝ)*C)*cost := by
  let attach := fun (L : K →L[ℝ] ℂ) (u : SchwartzMap X ℂ) =>
    SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight L) u
  let p : Seminorm ℂ (SchwartzMap X (K →L[ℝ] ℂ)) := SchwartzMap.seminorm ℂ 0 l
  have sum (g : Fin n → K →L[ℝ] ℂ) (hg : ∀ i, ‖g i‖ ≤ C)
      (u : Fin n → SchwartzMap X ℂ) (hu : ∀ i, SchwartzMap.seminorm ℂ 0 l (u i) ≤ cost) :
      p (∑ i, attach (g i) (u i)) ≤ (n:ℝ)*(C*cost) := by
    apply (Finset.map_sum_le_sum p _ _).trans
    calc
      _ ≤ ∑ _i : Fin n, C*cost := by
        apply Finset.sum_le_sum
        intro i _
        let L := ((ContinuousLinearMap.id ℂ ℂ).smulRight (g i)).restrictScalars ℝ
        have op : ‖L‖ ≤ C := by
          apply ContinuousLinearMap.opNorm_le_bound _ nc
          intro z
          change ‖z • g i‖ ≤ C*‖z‖
          rw [norm_smul,mul_comm]
          exact mul_le_mul_of_nonneg_right (hg i) (norm_nonneg _)
        exact (schwartz_seminorm_postcompCLM_le L (u i) 0 l).trans
          (mul_le_mul op (hu i) (apply_nonneg _ _) nc)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have dx := sum x hx (fun i => ∂_{EuclideanSpace.single i (1:ℝ)} A) (fun i => (bounds i).1)
  have pos := sum f hf (fun i => SchwartzMap.smulLeftCLM ℂ (fun y:X ↦ (y i:ℂ)) A)
    (fun i => (bounds i).2)
  change p (registeredProfileRow 2 x f A) ≤ _
  unfold registeredProfileRow
  apply (map_sub_le_add p _ _).trans
  rw [map_smul_eq_mul]
  exact (add_le_add dx (mul_le_mul_of_nonneg_left pos (norm_nonneg _))).trans_eq (by ring)

/-- Bound the whole ambient covector rows before restricting their
domains. This avoids transporting norms between varying kernel spaces. -/
private theorem registered_sheet_columns
    {site : Site} {o : L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {Host : Type*}
    {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law body rad x)
    (j : Fin R.packet.count) {Z : Set X} (compact : IsCompact Z) (inside : Z ⊆ R.packet.window) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Z, ∀ t : body (R.packet.sheet j) (R.packet.arity j),
      let P := R.packet
      let N₁ := R.normal
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let cols := registeredProfileColumns N₁.stress (N₁.metric c) P.basis (N₁.row c)
        (fderiv ℝ N₁.row c) ξ β
      (∀ i, ‖cols.1 i‖ ≤ C) ∧ (∀ i, ‖cols.2 i‖ ≤ C) := by
  classical
  let N₁ := R.normal
  let P := R.packet
  let field := P.original j
  let Ω := Z ×ˢ body (P.sheet j) (P.arity j)
  let A := X × NativeMarkSource 96 (P.arity j)
  let point := fun p : A => (p.1,field.offset p.1 + P.samplingRadius • p.2)
  have center : MapsTo Prod.fst Ω P.window := fun _ hp => inside hp.1
  have domain : MapsTo Prod.fst Ω N₁.domain := fun _ hp => P.inDomain (inside hp.1)
  have off : ContDiffOn ℝ ∞ (fun p : A => field.offset p.1) Ω :=
    field.offsetSmooth.comp contDiffOn_fst center
  have angle : ContDiffOn ℝ ∞ point Ω :=
    contDiffOn_fst.prodMk (off.add (contDiffOn_snd.const_smul P.samplingRadius))
  have lands : MapsTo point Ω field.angular.guard :=
    fun p hp => field.inside p.1 (inside hp.1) ⟨p.2,hp.2⟩
  let op := contractionKernelCovectorOperator N₁.stress.toLinearMap
  let B := fun (u : Fin 2) (p : A) => op (field.angular.right (point p) u)
  have reg (u) : ContDiffOn ℝ ∞ (B u) Ω :=
    op.contDiff.comp_contDiffOn ((field.angular.smoothRight u).comp angle lands)
  let rin := fun p : A => metricRowRightInverse (N₁.metric p.1) (N₁.row p.1)
  have inv : ContDiffOn ℝ ∞ rin Ω :=
    (contMDiffOn_metricRowRightInverse N₁.metric N₁.row N₁.metricSmooth.contMDiffOn
      N₁.rowSmooth.contMDiffOn N₁.positive N₁.onto).contDiffOn.comp contDiffOn_fst domain
  have jet : ContDiffOn ℝ ∞ (fun p : A => fderiv ℝ N₁.row p.1) Ω :=
    (N₁.rowSmooth.fderiv_of_isOpen N₁.openDomain (by simp)).comp contDiffOn_fst domain
  let xx := fun (u : Fin 2) (i : Fin n) (p : A) =>
    (P.basis.coord i).toContinuousLinearMap.comp (B u p)
  let ff := fun (u : Fin 2) (i : Fin n) (p : A) =>
    (((field.frequency (point p)).comp (B u p)).comp (rin p)).comp
      (fderiv ℝ N₁.row p.1 (P.basis i))
  have sx (u i) : ContDiffOn ℝ ∞ (xx u i) Ω :=
    (contDiffOn_const (c:=(P.basis.coord i).toContinuousLinearMap)).clm_comp (reg u)
  have sf₀ (u i) : ContDiffOn ℝ ∞ (ff u i) Ω :=
    ((((field.angular.face.comp angle lands).clm_comp (reg u)).clm_comp inv).clm_comp
      (jet.clm_apply (contDiffOn_const (c:=P.basis i))))
  let combine := fun (a b : StrongDual ℝ S) => Complex.ofRealCLM.comp a+Complex.I • Complex.ofRealCLM.comp b
  let left := fun (p : A) (i : Fin n) => combine (xx 0 i p) (xx 1 i p)
  let right := fun (p : A) (i : Fin n) => combine (ff 0 i p) (ff 1 i p)
  have rl : ContDiffOn ℝ ∞ left Ω := by
    apply contDiffOn_pi.mpr
    intro i
    exact ((contDiffOn_const (c:=Complex.ofRealCLM)).clm_comp (sx 0 i)).add (((contDiffOn_const (c:=Complex.ofRealCLM)).clm_comp (sx 1 i)).const_smul Complex.I)
  have rr : ContDiffOn ℝ ∞ right Ω := by
    apply contDiffOn_pi.mpr
    intro i
    exact ((contDiffOn_const (c:=Complex.ofRealCLM)).clm_comp (sf₀ 0 i)).add (((contDiffOn_const (c:=Complex.ofRealCLM)).clm_comp (sf₀ 1 i)).const_smul Complex.I)
  have cp : IsCompact Ω := compact.prod (R.compact j)
  obtain ⟨U,hU⟩ := cp.exists_bound_of_continuousOn rl.continuousOn
  obtain ⟨V,hV⟩ := cp.exists_bound_of_continuousOn rr.continuousOn
  let C := max |U| |V|
  have nn : 0 ≤ C := (abs_nonneg U).trans (le_max_left _ _)
  refine ⟨C,nn,?_⟩
  intro c hc t P₀ N₀ field₀ addr ξ β cols
  let p : A := (c,t.val)
  have hp : p ∈ Ω := ⟨hc,t.property⟩
  have sub (g : S →L[ℝ] ℂ) (hg : ‖g‖ ≤ C) :
      ‖g.comp (N₁.row c).ker.subtypeL‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ nn
    intro u
    exact (g.le_opNorm u.val).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  constructor
  · intro i
    exact sub (left p i) ((norm_le_pi_norm (left p) i).trans
      ((hU p hp).trans ((le_abs_self U).trans (le_max_left _ _))))
  · intro i
    exact sub (right p i) ((norm_le_pi_norm (right p) i).trans
      ((hV p hp).trans ((le_abs_self V).trans (le_max_right _ _))))

/-- Uniform seminorm estimate for the whole frozen kernel action on
the varying kernels. The input rectangle depends on the derivative
order and dimension alone. -/
theorem registered_signed_action_price (J : ℕ) :
    ∃ out : Finset (ℕ × ℕ),
    ∀ {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : body (owner i.val) ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      ∀ A B : SchwartzMap X ℂ, ∀ l ∈ Finset.range (J+2),
      let p := out.sup (schwartzSeminormFamily ℂ X ℂ)
      SchwartzMap.seminorm ℝ 0 l (P.ordinaryKernelAction j c t 2 A B) ≤ C*(p A+p B) := by
  classical
  obtain ⟨out,D₀,dn,read⟩ := registered_first_order_slots (n:=n) J
  refine ⟨out,?_⟩
  intro site owner tensor met Host law body rad rooms part
  have select (i : ↥part.labels) (j : Fin (rooms i.val).packet.count) :=
    registered_sheet_columns (rooms i.val) j
      (isCompact_closedBall (rooms i.val).center (part.width i.val))
      (fun _ hz => (rooms i.val).subset ((part.buffer i.val).2 hz).1)
  choose k nk bound using select
  let K := ∑ i, ∑ j, k i j
  have nn (i : ↥part.labels) : 0 ≤ ∑ j, k i j := Finset.sum_nonneg fun j _ => nk i j
  have nK : 0 ≤ K := Finset.sum_nonneg fun i _ => nn i
  let C := (1+‖Complex.I*((2:ℝ):ℂ)‖)*(n:ℝ)*K
  have nC : 0 ≤ C := by unfold C; positivity
  refine ⟨C*D₀,mul_nonneg nC dn,?_⟩
  intro i j c hc t P N₁ A B l hl p
  have cost : k i j ≤ K := by
    have first : k i j ≤ ∑ l, k i l := Finset.single_le_sum (fun l _ => nk i l) (Finset.mem_univ j)
    exact first.trans (Finset.single_le_sum (fun m _ => nn m) (Finset.mem_univ i))
  let field := P.original j
  let addr := (c,field.offset c + P.samplingRadius • t.val)
  let cols := registeredProfileColumns N₁.stress (N₁.metric c) P.basis (N₁.row c)
    (fderiv ℝ N₁.row c) (field.frequency addr) (field.angular.right addr)
  have left (u) : ‖cols.1 u‖ ≤ K := ((bound i j c hc t).1 u).trans cost
  have right (u) : ‖cols.2 u‖ ≤ K := ((bound i j c hc t).2 u).trans cost
  let star₀ := fun q : (N₁.row c).ker →L[ℝ] ℂ => Complex.conjCLE.toContinuousLinearMap.comp q
  have same (q : (N₁.row c).ker →L[ℝ] ℂ) (hq : ‖q‖ ≤ K) : ‖star₀ q‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ nK
    intro u
    change ‖Complex.conjCLE (q u)‖ ≤ _
    rw [show Complex.conjCLE (q u) = conj (q u) from rfl,Complex.norm_conj]
    exact (q.le_opNorm u).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  have first := registered_frozen_row_fee cols.1 cols.2 A l nK left right (read A l hl)
  have second := registered_frozen_row_fee (fun i => star₀ (cols.1 i)) (fun i => star₀ (cols.2 i))
    B l nK (fun i => same _ (left i)) (fun i => same _ (right i)) (read B l hl)
  change SchwartzMap.seminorm ℝ 0 l (registeredProfileRow 2 cols.1 cols.2 A +
    registeredProfileRow 2 (fun i => star₀ (cols.1 i)) (fun i => star₀ (cols.2 i)) B) ≤ _
  apply (map_add_le_add (SchwartzMap.seminorm ℝ 0 l) _ _).trans
  apply (add_le_add first second).trans_eq
  change C*(D₀*p A)+C*(D₀*p B) = _
  ring

#print axioms registered_signed_action_price

private theorem registered_signed_residual_sum
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (J : ℕ) (T : ℂ →L[ℝ] ℝ) (r : SchwartzMap X (StrongDual ℝ K))
    (H : SchwartzMap X (K →L[ℝ] ℂ))
    {price : ℝ} (bound : ∀ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l H ≤ price) :
    let read := (ContinuousLinearMap.compL ℝ K ℂ ℝ) T
    (∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i (r-SchwartzMap.postcompCLM read H)) ≤
      (∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i r) + ((J+2:ℕ):ℝ)*(‖T‖*price) := by
  intro read
  have op : ‖read‖ ≤ ‖T‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun v => T.opNorm_comp_le v)
  have constant : ((J+2:ℕ):ℝ)*(‖T‖*price) =
      ∑ _i ∈ Finset.range (J+2), ‖T‖*price := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [constant,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  apply (map_sub_le_add (SchwartzMap.seminorm ℝ 0 i) _ _).trans
  exact add_le_add le_rfl ((schwartz_seminorm_postcompCLM_le read H 0 i).trans
    (mul_le_mul op (bound i hi) (apply_nonneg _ _) (norm_nonneg _)))

/-- Price both complementary quadratures, the exact section term used
by the offset estimate and the full kernel action. Only the scalar
two-row inputs incur the angular loss. Both direct kernel sources are
charged without that factor. -/
theorem registered_signed_section_fee
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (part : ReachedGaussianPartition rooms)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (rooms p) true)
    (J : ℕ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (nn : ∀ k l, 0 ≤ fee k l) :
    ∃ req : Finset (ℕ × ℕ), ∃ Ksec Kact : ℝ, 0 ≤ Ksec ∧ 0 ≤ Kact ∧
    ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : nativeRadialBodies (ordinaryBody (owner i.val)) ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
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
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l ei) +
        ∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l er)
      let size := ∑ u : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input u)
      let action := Kact*h₀^(-η)*size
      let direct := (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l s₀) +
        ∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l r₀
      invFee ≤ Ksec ∧ (∀ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l H ≤ action) ∧
      ((∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l a) +
        (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l b) ≤ sectionFee) ∧
      sectionFee ≤ |(2:ℝ)|⁻¹ * Ksec * (direct +
        ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*action) := by
  classical
  obtain ⟨Ksec,Kang,ns,ng,uniform⟩ := registered_signed_section_prices (fullBank:=fullBank) (owner:=owner) (site:=site) (radius:=radius) rooms part trace
  obtain ⟨out,chooseAct⟩ := registered_signed_action_price (n:=n) (h:=qFrame) (L:=L) (S:=S) (M:=M) J
  obtain ⟨C,nc,control⟩ := chooseAct (site:=site) (owner:=owner) (tensor:=j₀) (met:=met)
    (Host:=fun i => momentCore i) (law:=fun i => nativeRadialLaws (ordinaryLaw i))
    (body:=fun i => nativeRadialBodies (ordinaryBody i)) (rad:=radius) rooms part
  let charge := 2*∑ z ∈ out, fee z.1 z.2
  have pos : 0 ≤ charge := mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ => nn z.1 z.2)
  refine ⟨out.biUnion (fun i => ids i.1 i.2),Ksec,C*charge*Kang,ns,mul_nonneg (mul_nonneg nc pos) ng,?_⟩
  intro i j c hc t P N₁ field addr ξ β pair W h₀ η hp small ep gap A B input T r₀ s₀ a b
    pay sectionEq H er ei invFee paid sectionFee size action direct
  obtain ⟨sec,spec⟩ := uniform i j c hc t
  have inv : invFee ≤ Ksec := sec T sectionEq
  have ang := spec h₀ η hp small ep
  have bound := CriticalEmbedding.Convergence.registered_signed_schwartz_cap out ids fee nn input A B
    (mul_nonneg ng (Real.rpow_nonneg hp.le _)) ang (fun k l => by
      apply (pay k l).trans_eq
      dsimp only [gap]
      ring)
  have kernel (l) (hl : l ∈ Finset.range (J+2)) : SchwartzMap.seminorm ℝ 0 l H ≤ action := by
    apply (control i j c hc t A B l hl).trans
    apply (mul_le_mul_of_nonneg_left bound nc).trans_eq
    change C*(charge*(Kang*h₀^(-η))*size) = C*charge*Kang*h₀^(-η)*size
    ring
  refine ⟨inv,kernel,registered_section_rectangle a b er ei (le_refl invFee) paid 0 J,?_⟩
  have im := registered_signed_residual_sum J Complex.imCLM s₀ H kernel
  have re := registered_signed_residual_sum J Complex.reCLM r₀ H kernel
  unfold sectionFee
  refine mul_le_mul (mul_le_mul_of_nonneg_left inv (by positivity)) ?_
    (add_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)) (by positivity)
  apply (add_le_add im re).trans_eq
  unfold direct
  ring

#print axioms registered_signed_section_fee

/-- First order multiplication uses at most one more weight and
differentiation uses at most one further derivative. -/
def registeredPrimarySectionSlots (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (J : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic (J+1,J+2)).biUnion fun z => ids z.1 z.2

private theorem registered_weighted_first_order_slots (J : ℕ) :
    ∃ out : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ A : SchwartzMap X ℂ, ∀ r ≤ J, ∀ l ∈ Finset.range (J+2), ∀ i : Fin n,
      let cost := C*(out.sup (schwartzSeminormFamily ℂ X ℂ)) A
      SchwartzMap.seminorm ℂ r l (∂_{EuclideanSpace.single i (1:ℝ)} A) ≤ cost ∧
      SchwartzMap.seminorm ℂ r l (SchwartzMap.smulLeftCLM ℂ (fun y:X ↦ (y i:ℂ)) A) ≤ cost := by
  exact ⟨Finset.Iic (J+1,J+2),ordinary_weighted_first_order_slots (n:=n) J⟩

private theorem registered_weighted_frozen_row_fee {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (x f : Fin n → K →L[ℝ] ℂ) (A : SchwartzMap X ℂ) (r l : ℕ) {C cost : ℝ}
    (nc : 0 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C) (hf : ∀ i, ‖f i‖ ≤ C)
    (bounds : ∀ i : Fin n,
      SchwartzMap.seminorm ℂ r l (∂_{EuclideanSpace.single i (1:ℝ)} A) ≤ cost ∧
      SchwartzMap.seminorm ℂ r l (SchwartzMap.smulLeftCLM ℂ (fun y:X ↦ (y i:ℂ)) A) ≤ cost) :
    SchwartzMap.seminorm ℝ r l (registeredProfileRow 2 x f A) ≤
      ((1+‖Complex.I*((2:ℝ):ℂ)‖)*(n:ℝ)*C)*cost := by
  let attach := fun (L : K →L[ℝ] ℂ) (u : SchwartzMap X ℂ) =>
    SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight L) u
  let p : Seminorm ℂ (SchwartzMap X (K →L[ℝ] ℂ)) := SchwartzMap.seminorm ℂ r l
  have sum (g : Fin n → K →L[ℝ] ℂ) (hg : ∀ i, ‖g i‖ ≤ C)
      (u : Fin n → SchwartzMap X ℂ) (hu : ∀ i, SchwartzMap.seminorm ℂ r l (u i) ≤ cost) :
      p (∑ i, attach (g i) (u i)) ≤ (n:ℝ)*(C*cost) := by
    apply (Finset.map_sum_le_sum p _ _).trans
    calc
      _ ≤ ∑ _i : Fin n, C*cost := by
        apply Finset.sum_le_sum
        intro i _
        let L := ((ContinuousLinearMap.id ℂ ℂ).smulRight (g i)).restrictScalars ℝ
        have op : ‖L‖ ≤ C := by
          apply ContinuousLinearMap.opNorm_le_bound _ nc
          intro z
          change ‖z • g i‖ ≤ C*‖z‖
          rw [norm_smul,mul_comm]
          exact mul_le_mul_of_nonneg_right (hg i) (norm_nonneg _)
        exact (schwartz_seminorm_postcompCLM_le L (u i) r l).trans
          (mul_le_mul op (hu i) (apply_nonneg _ _) nc)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have dx := sum x hx (fun i => ∂_{EuclideanSpace.single i (1:ℝ)} A) (fun i => (bounds i).1)
  have pos := sum f hf (fun i => SchwartzMap.smulLeftCLM ℂ (fun y:X ↦ (y i:ℂ)) A)
    (fun i => (bounds i).2)
  change p (registeredProfileRow 2 x f A) ≤ _
  unfold registeredProfileRow
  apply (map_sub_le_add p _ _).trans
  rw [map_smul_eq_mul]
  exact (add_le_add dx (mul_le_mul_of_nonneg_left pos (norm_nonneg _))).trans_eq (by ring)

/-- Both signed profiles use one fixed rectangle for every kernel
in the family. The column bound is the only chart input. -/
private theorem registered_weighted_signed_profiles (J : ℕ) :
    let out := Finset.Iic (J+1,J+2)
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧
    ∀ {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
      (x f : Fin n → U →L[ℝ] ℂ) {K : ℝ}, 0 ≤ K → (∀ i, ‖x i‖ ≤ K) → (∀ i, ‖f i‖ ≤ K) →
      ∀ A B : SchwartzMap X ℂ, ∀ r ≤ J, ∀ l ∈ Finset.range (J+2),
        let p := out.sup (schwartzSeminormFamily ℂ X ℂ)
        let star₀ := fun q : U →L[ℝ] ℂ => Complex.conjCLE.toContinuousLinearMap.comp q
        SchwartzMap.seminorm ℝ r l (registeredProfileRow 2 x f A +
          registeredProfileRow 2 (fun i => star₀ (x i)) (fun i => star₀ (f i)) B) ≤
          ((1+‖Complex.I*((2:ℝ):ℂ)‖)*(n:ℝ)*K)*D₀*(p A+p B) := by
  intro out
  obtain ⟨D₀,dn,read⟩ := ordinary_weighted_first_order_slots (n:=n) J
  refine ⟨D₀,dn,?_⟩
  intro U _ _ x f K nK left right A B r hr l hl p star₀
  have same (q : U →L[ℝ] ℂ) (hq : ‖q‖ ≤ K) : ‖star₀ q‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ nK
    intro u
    change ‖Complex.conjCLE (q u)‖ ≤ _
    rw [show Complex.conjCLE (q u) = conj (q u) from rfl,Complex.norm_conj]
    exact (q.le_opNorm u).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  have first := registered_weighted_frozen_row_fee x f A r l nK left right (read A r hr l hl)
  have second := registered_weighted_frozen_row_fee (fun i => star₀ (x i)) (fun i => star₀ (f i))
    B r l nK (fun i => same _ (left i)) (fun i => same _ (right i)) (read B r hr l hl)
  apply (map_add_le_add (SchwartzMap.seminorm ℝ r l) _ _).trans
  apply (add_le_add first second).trans_eq
  let C := (1+‖Complex.I*((2:ℝ):ℂ)‖)*(n:ℝ)*K
  change C*(D₀*p A)+C*(D₀*p B) = C*D₀*(p A+p B)
  ring

#print axioms registered_weighted_signed_profiles

/-- Uniform seminorm estimate for the whole frozen kernel action on
the varying kernels. The input rectangle depends on the derivative
order alone. -/
theorem registered_weighted_signed_action_exact (J : ℕ)
    {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : body (owner i.val) ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      ∀ A B : SchwartzMap X ℂ, ∀ r ≤ J, ∀ l ∈ Finset.range (J+2),
      let p := (Finset.Iic (J+1,J+2)).sup (schwartzSeminormFamily ℂ X ℂ)
      SchwartzMap.seminorm ℝ r l (P.ordinaryKernelAction j c t 2 A B) ≤ C*(p A+p B) := by
  classical
  obtain ⟨D₀,dn,read⟩ := registered_weighted_signed_profiles (n:=n) J
  have select (i : ↥part.labels) (j : Fin (rooms i.val).packet.count) :=
    registered_sheet_columns (rooms i.val) j
      (isCompact_closedBall (rooms i.val).center (part.width i.val))
      (fun _ hz => (rooms i.val).subset ((part.buffer i.val).2 hz).1)
  choose k nk bound using select
  let K := ∑ i, ∑ j, k i j
  have nn (i : ↥part.labels) : 0 ≤ ∑ j, k i j := Finset.sum_nonneg fun j _ => nk i j
  have nK : 0 ≤ K := Finset.sum_nonneg fun i _ => nn i
  let C := (1+‖Complex.I*((2:ℝ):ℂ)‖)*(n:ℝ)*K
  have nC : 0 ≤ C := by unfold C; positivity
  refine ⟨C*D₀,mul_nonneg nC dn,?_⟩
  intro i j c hc t P N₁ A B r hr l hl p
  have cost : k i j ≤ K := by
    have first : k i j ≤ ∑ l, k i l := Finset.single_le_sum (fun l _ => nk i l) (Finset.mem_univ j)
    exact first.trans (Finset.single_le_sum (fun m _ => nn m) (Finset.mem_univ i))
  let field := P.original j
  let addr := (c,field.offset c + P.samplingRadius • t.val)
  let cols := registeredProfileColumns N₁.stress (N₁.metric c) P.basis (N₁.row c)
    (fderiv ℝ N₁.row c) (field.frequency addr) (field.angular.right addr)
  have left (u) : ‖cols.1 u‖ ≤ K := ((bound i j c hc t).1 u).trans cost
  have right (u) : ‖cols.2 u‖ ≤ K := ((bound i j c hc t).2 u).trans cost
  exact read cols.1 cols.2 nK left right A B r hr l hl

#print axioms registered_weighted_signed_action_exact

theorem registered_weighted_signed_action_price (J : ℕ) :
    ∃ out : Finset (ℕ × ℕ),
    ∀ {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : body (owner i.val) ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      ∀ A B : SchwartzMap X ℂ, ∀ r ≤ J, ∀ l ∈ Finset.range (J+2),
      let p := out.sup (schwartzSeminormFamily ℂ X ℂ)
      SchwartzMap.seminorm ℝ r l (P.ordinaryKernelAction j c t 2 A B) ≤ C*(p A+p B) := by
  refine ⟨Finset.Iic (J+1,J+2),?_⟩
  intro site owner tensor met Host law body rad rooms part
  exact registered_weighted_signed_action_exact J (h:=h) (site:=site) (owner:=owner)
    (tensor:=tensor) (met:=met) (Host:=Host) (law:=law) (body:=body) (rad:=rad) rooms part

#print axioms registered_weighted_signed_action_price

private theorem registered_weighted_signed_residual_sum
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (w J : ℕ) (T : ℂ →L[ℝ] ℝ) (r : SchwartzMap X (StrongDual ℝ K))
    (H : SchwartzMap X (K →L[ℝ] ℂ))
    {price : ℝ} (bound : ∀ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l H ≤ price) :
    let read := (ContinuousLinearMap.compL ℝ K ℂ ℝ) T
    (∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w i (r-SchwartzMap.postcompCLM read H)) ≤
      (∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w i r) + ((J+2:ℕ):ℝ)*(‖T‖*price) := by
  intro read
  have op : ‖read‖ ≤ ‖T‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun v => T.opNorm_comp_le v)
  have constant : ((J+2:ℕ):ℝ)*(‖T‖*price) =
      ∑ _i ∈ Finset.range (J+2), ‖T‖*price := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [constant,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  apply (map_sub_le_add (SchwartzMap.seminorm ℝ w i) _ _).trans
  exact add_le_add le_rfl ((schwartz_seminorm_postcompCLM_le read H w i).trans
    (mul_le_mul op (bound i hi) (apply_nonneg _ _) (norm_nonneg _)))


/-- Choose the extra rectangle before the material rooms. It covers
every spatial moment through J of both section errors. -/
theorem registered_primary_section_fee_exact
    (J : ℕ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (nn : ∀ k l, 0 ≤ fee k l)
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (part : ReachedGaussianPartition rooms)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (rooms p) true) :
    ∃ Ksec Kact : ℝ, 0 ≤ Ksec ∧ 0 ≤ Kact ∧
    ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : nativeRadialBodies (ordinaryBody (owner i.val)) ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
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
  obtain ⟨Ksec,Kang,ns,ng,uniform⟩ := registered_signed_section_prices (fullBank:=fullBank) (owner:=owner) (site:=site) (radius:=radius) rooms part trace
  obtain ⟨C,nc,control⟩ := registered_weighted_signed_action_exact J
    (h:=qFrame) (site:=site) (owner:=owner) (tensor:=j₀) (met:=met)
    (Host:=fun i => momentCore i) (law:=fun i => nativeRadialLaws (ordinaryLaw i))
    (body:=fun i => nativeRadialBodies (ordinaryBody i)) (rad:=radius) rooms part
  let charge := 2*∑ z ∈ out, fee z.1 z.2
  have pos : 0 ≤ charge := mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ => nn z.1 z.2)
  refine ⟨Ksec,C*charge*Kang,ns,mul_nonneg (mul_nonneg nc pos) ng,?_⟩
  intro i j c hc t P N₁ field addr ξ β pair W h₀ η hp small ep gap A B input T r₀ s₀ a b
    pay sectionEq H er ei invFee paid w hw sectionFee size action direct
  obtain ⟨sec,spec⟩ := uniform i j c hc t
  have inv : invFee ≤ Ksec := sec T sectionEq
  have ang := spec h₀ η hp small ep
  have bound := CriticalEmbedding.Convergence.registered_signed_schwartz_cap out ids fee nn input A B
    (mul_nonneg ng (Real.rpow_nonneg hp.le _)) ang (fun k l => by
      apply (pay k l).trans_eq
      dsimp only [gap]
      ring)
  have kernel (l) (hl : l ∈ Finset.range (J+2)) : SchwartzMap.seminorm ℝ w l H ≤ action := by
    apply (control i j c hc t A B w hw l hl).trans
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

#print axioms registered_primary_section_fee_exact

theorem registered_primary_section_fee
    (J : ℕ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (nn : ∀ k l, 0 ≤ fee k l) :
    ∃ req : Finset (ℕ × ℕ), ∀
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (part : ReachedGaussianPartition rooms)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (rooms p) true),
    ∃ Ksec Kact : ℝ, 0 ≤ Ksec ∧ 0 ≤ Kact ∧
    ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : nativeRadialBodies (ordinaryBody (owner i.val)) ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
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
      let size := ∑ u : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input u)
      let action := Kact*h₀^(-η)*size
      let direct := (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l s₀) +
        ∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l r₀
      invFee ≤ Ksec ∧ (∀ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l H ≤ action) ∧
      ((∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l a) +
        (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l b) ≤ sectionFee) ∧
      sectionFee ≤ |(2:ℝ)|⁻¹ * Ksec * (direct +
        ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*action) := by
  refine ⟨registeredPrimarySectionSlots ids J,?_⟩
  intro site owner radius rooms part trace
  exact registered_primary_section_fee_exact (fullBank:=fullBank) J ids fee nn (site:=site)
    (owner:=owner) (radius:=radius) rooms part trace

#print axioms registered_primary_section_fee

/-- The direct section now uses every requested spatial moment. An
additional N powers are reserved on the preceding annulus. -/
def registeredPrimaryRequest (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (extra : ℕ → Finset (ℕ × ℕ)) (J : ℕ) : Finset (ℕ × ℕ) :=
  registeredGainSlots ids J ∪ extra J ∪ Finset.Iic (J,J+1)

def registeredPrimaryOrder (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (extra : ℕ → Finset (ℕ × ℕ)) (N J : ℕ) : ℕ → ℕ
  | 0 => J
  | k+1 =>
    let rect := registeredPrimaryRequest ids extra (registeredPrimaryOrder ids extra N J k)
    max (rect.sup Prod.fst+N) (rect.sup Prod.snd)

theorem registered_primary_orders (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (extra : ℕ → Finset (ℕ × ℕ)) (N J L₀ : ℕ) :
    let grade := fun i => registeredPrimaryOrder ids extra N J (L₀-i)
    grade L₀ = J ∧ (∀ i, grade i ≤ grade 0) ∧
    ∀ i < L₀,
      let rect := registeredPrimaryRequest ids extra (grade (i+1))
      rect.sup Prod.fst+N ≤ grade i ∧ rect.sup Prod.snd ≤ grade i ∧
      grade (i+1)+N ≤ grade i ∧ grade (i+1)+1 ≤ grade i := by
  intro grade
  have step (i : ℕ) (hi : i < L₀) :
      let rect := registeredPrimaryRequest ids extra (grade (i+1))
      rect.sup Prod.fst+N ≤ grade i ∧ rect.sup Prod.snd ≤ grade i ∧
      grade (i+1)+N ≤ grade i ∧ grade (i+1)+1 ≤ grade i := by
    intro rect
    have eq : grade i = max (rect.sup Prod.fst+N) (rect.sup Prod.snd) := by
      change registeredPrimaryOrder ids extra N J (L₀-i) = _
      rw [show L₀-i = L₀-(i+1)+1 from by omega,registeredPrimaryOrder] <;> rfl
    have mem : (grade (i+1),grade (i+1)+1) ∈ rect :=
      Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
    have one : grade (i+1) ≤ rect.sup Prod.fst := Finset.le_sup (f:=Prod.fst) mem
    have two : grade (i+1)+1 ≤ rect.sup Prod.snd := Finset.le_sup (f:=Prod.snd) mem
    omega
  refine ⟨by simp [grade,registeredPrimaryOrder],?_,step⟩
  intro i
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    by_cases hi : i < L₀
    · exact (Nat.le_of_succ_le (step i hi).2.2.2).trans ih
    have eq : grade (i+1) = grade i := by
      unfold grade
      rw [show L₀-(i+1) = L₀-i by omega]
    exact eq.le.trans ih

#print axioms registered_primary_orders

/-- Table of input rectangles in evaluation order, including the
terminal section. This table depends on no material or amplitude. -/
def registeredPrimaryRectangles (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (N J ℓ : ℕ) (i : Fin (ℓ+1)) : Finset (ℕ × ℕ) :=
  let extra := registeredPrimarySectionSlots ids
  registeredPrimaryRequest ids extra (registeredPrimaryOrder ids extra N J (ℓ-i.val))

def registeredPrimaryReserve (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ : ℕ) : ℕ :=
  ∑ i, (registeredPrimaryRectangles ids N J ℓ i).sup Prod.fst

/-- Each requested pair is available from the preceding order, with
N spare moments. The first order therefore bounds the whole chain. -/
theorem registered_primary_rectangles_fit (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (N J ℓ : ℕ) :
    let extra := registeredPrimarySectionSlots ids
    let grade := fun i => registeredPrimaryOrder ids extra N J (ℓ+1-i)
    let rect := registeredPrimaryRectangles ids N J ℓ
    grade (ℓ+1) = J ∧
    ∀ i : Fin (ℓ+1), grade i.val ≤ grade 0 ∧
      rect i = registeredPrimaryRequest ids extra (grade (i.val+1)) ∧
      (rect i).sup Prod.fst + N ≤ grade i.val ∧
      (rect i).sup Prod.snd ≤ grade i.val ∧
      ∀ z ∈ rect i, z.1 + N ≤ grade 0 ∧ z.2 ≤ grade 0 := by
  intro extra grade rect
  obtain ⟨terminal,cap,step⟩ := registered_primary_orders ids extra N J (ℓ+1)
  refine ⟨terminal,?_⟩
  intro i
  have eq : rect i = registeredPrimaryRequest ids extra (grade (i.val+1)) := by
    dsimp only [rect,grade,registeredPrimaryRectangles,extra]
    rw [show ℓ+1-(i.val+1) = ℓ-i.val by omega]
  have cover := step i.val i.isLt
  change (registeredPrimaryRequest ids extra (grade (i.val+1))).sup Prod.fst + N ≤ grade i.val ∧
    (registeredPrimaryRequest ids extra (grade (i.val+1))).sup Prod.snd ≤ grade i.val ∧ _ at cover
  rw [← eq] at cover
  refine ⟨cap i.val,eq,cover.1,cover.2.1,?_⟩
  intro z hz
  exact ⟨((Nat.add_le_add_right (Finset.le_sup (f:=Prod.fst) hz) N).trans cover.1).trans
    (cap i.val), ((Finset.le_sup (f:=Prod.snd) hz).trans cover.2.1).trans (cap i.val)⟩

#print axioms registered_primary_rectangles_fit

/-- The degree request uses only the a priori upper bound on β.
It can be passed to the physical election even before the shape
dimension and Gaussian exponent have been selected. -/
def registeredPrimaryDemand (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (stage N J ℓ : ℕ) (required : ℝ) : ℝ :=
  let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
  max required ((need:ℝ)*(blockExponent stage/4096))

theorem registered_primary_demand_paid (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (N J ℓ deg : ℕ) (required : ℝ)
    (gap : registeredPrimaryDemand ids stage N J ℓ required < ((deg+1:ℕ):ℝ)*P.β) :
    required < ((deg+1:ℕ):ℝ)*P.β ∧
    registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1) ≤ deg ∧
    ∀ i, ∀ z ∈ registeredPrimaryRectangles ids N J ℓ i, z.1 + N ≤ deg ∧ z.2 ≤ deg := by
  let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
  have top : P.β ≤ blockExponent stage/4096 := by linarith only [P.beta_pos,P.fine_width]
  have lt : (need:ℝ)*P.β < ((deg+1:ℕ):ℝ)*P.β :=
    ((mul_le_mul_of_nonneg_left top (Nat.cast_nonneg need)).trans (le_max_right _ _)).trans_lt gap
  have lt' : (need:ℝ) < ((deg+1:ℕ):ℝ) := lt_of_mul_lt_mul_right lt P.beta_pos.le
  have fit : need ≤ deg := Nat.le_of_lt_succ (show need < deg+1 by exact_mod_cast lt')
  refine ⟨(le_max_left _ _).trans_lt gap,fit,?_⟩
  intro i z hz
  have v := ((registered_primary_rectangles_fit ids N J ℓ).2 i).2.2.2.2 z hz
  exact ⟨v.1.trans fit,v.2.trans fit⟩

#print axioms registered_primary_demand_paid

/-- An ordinary request passes through unchanged. When an input
order is specified, the request pays for it before β is fixed. -/
def registeredStageDemand (minimum : Option (ℕ → ℕ)) (k : ℕ) (required : ℝ) : ℝ :=
  match minimum with
  | none => required
  | some need => max required ((need k:ℝ)*(blockExponent k/4096))

theorem registered_stage_demand_ge (minimum : Option (ℕ → ℕ)) (k : ℕ) (required : ℝ) :
    required ≤ registeredStageDemand minimum k required := by
  cases minimum with
  | none => exact le_rfl
  | some _ => exact le_max_left _ _

/-- Read the actual elected degree against the same rectangles which
determined the second mean loss. -/
theorem registered_elected_degree_covers (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (N J ℓ : ℕ → ℕ) (stage : ℕ) (P : PhysicalFeedbackParameters n stage)
    (deg : ℕ) (required : ℝ) :
    let need := fun k => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N k) (J k) (ℓ k+1)
    registeredStageDemand (some need) stage required < ((deg+1:ℕ):ℝ)*P.β →
    required < ((deg+1:ℕ):ℝ)*P.β ∧ need stage ≤ deg ∧
    ∀ i, ∀ z ∈ registeredPrimaryRectangles ids (N stage) (J stage) (ℓ stage) i,
      z.1 + N stage ≤ deg ∧ z.2 ≤ deg := by
  intro need gap
  exact registered_primary_demand_paid ids P (N stage) (J stage) (ℓ stage) deg required gap

#print axioms registered_stage_demand_ge
#print axioms registered_elected_degree_covers

/-- Both Hermite tables and the direct real and imaginary sums use the
same input rectangle. At each step the spare annular moments are still
available at the preceding order, even if a smaller output is read. -/
theorem registered_primary_hermite_inputs
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ : ℕ) :
    let extra := registeredPrimarySectionSlots ids
    let grade := fun i => registeredPrimaryOrder ids extra N J (ℓ+1-i)
    let rect := registeredPrimaryRectangles ids N J ℓ
    ∀ i : Fin (ℓ+1), ∀ m ≤ grade (i.val+1),
      m+1 ≤ grade i.val ∧
      (∀ p ∈ Finset.Iic (m+2,m+1) ∪ Finset.Iic (m+1,m+2),
        ids p.1 p.2 ⊆ rect i ∧
        (ids p.1 p.2).sup Prod.fst + N ≤ grade i.val ∧
        (ids p.1 p.2).sup Prod.snd ≤ grade i.val ∧
        ∀ z ∈ ids p.1 p.2, z.1 + N ≤ grade i.val ∧ z.2 ≤ grade i.val) ∧
      (∀ w ≤ m, ∀ l ∈ Finset.range (m+2),
        (w,l) ∈ rect i ∧ w+N ≤ grade i.val ∧ l ≤ grade i.val) := by
  intro extra grade rect i m hm
  obtain ⟨_,eq,mom,der,_⟩ := (registered_primary_rectangles_fit ids N J ℓ).2 i
  change rect i = registeredPrimaryRequest ids extra (grade (i.val+1)) at eq
  have bound (z : ℕ × ℕ) (hz : z ∈ rect i) :
      z.1 + N ≤ grade i.val ∧ z.2 ≤ grade i.val :=
    ⟨(Nat.add_le_add_right (Finset.le_sup (f:=Prod.fst) hz) N).trans mom,
     (Finset.le_sup (f:=Prod.snd) hz).trans der⟩
  have direct (w l : ℕ) (hw : w ≤ m) (hl : l ≤ m+1) : (w,l) ∈ rect i := by
    rw [eq]
    exact Finset.mem_union_right _ (Finset.mem_Iic.mpr
      ⟨hw.trans hm,hl.trans (Nat.add_le_add_right hm 1)⟩)
  refine ⟨(bound (m,m+1) (direct _ _ le_rfl le_rfl)).2,?_,?_⟩
  · intro p hp
    have sub : ids p.1 p.2 ⊆ rect i := by
      rw [eq]
      intro z hz
      refine Finset.mem_union_left _ ?_
      rcases Finset.mem_union.mp hp with left | right
      · refine Finset.mem_union_left _ ?_
        exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_Iic.mpr
          ((Finset.mem_Iic.mp left).trans
            ⟨Nat.add_le_add_right hm 2,Nat.add_le_add_right hm 1⟩),hz⟩
      · refine Finset.mem_union_right _ ?_
        exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_Iic.mpr
          ((Finset.mem_Iic.mp right).trans
            ⟨Nat.add_le_add_right hm 1,Nat.add_le_add_right hm 2⟩),hz⟩
    refine ⟨sub,?_,?_,fun z hz => bound z (sub hz)⟩
    · have h : (ids p.1 p.2).sup Prod.fst ≤ (rect i).sup Prod.fst := Finset.sup_mono sub
      exact (Nat.add_le_add_right h N).trans mom
    · have h : (ids p.1 p.2).sup Prod.snd ≤ (rect i).sup Prod.snd := Finset.sup_mono sub
      exact h.trans der
  · intro w hw l hl
    have mem := direct w l hw (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    exact ⟨mem,bound (w,l) mem⟩

#print axioms registered_primary_hermite_inputs

/-- The profile at step i uses the order after reading its source.
The infinite sequence stabilizes at the final order. This supplies
the extra derivative of the cutoff at every index of primary_series. -/
theorem registered_primary_profile_orders
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ : ℕ) :
    let extra := registeredPrimarySectionSlots ids
    let need := registeredPrimaryOrder ids extra N J (ℓ+1)
    let profile := fun i => registeredPrimaryOrder ids extra N J (ℓ-i)
    profile ℓ = J ∧ (∀ i, J ≤ profile i ∧ profile i+1 ≤ need) ∧
      ∀ (i : ℕ) (hi : i < ℓ),
        let following := registeredPrimaryRectangles ids N J ℓ ⟨i+1,Nat.succ_lt_succ hi⟩
        following.sup Prod.fst+N ≤ profile i ∧ following.sup Prod.snd ≤ profile i := by
  intro extra need profile
  have orders := registered_primary_orders ids extra N J ℓ
  have top : profile 0+1 ≤ need := by
    simpa only [profile,need,Nat.sub_zero,Nat.add_sub_cancel] using
      ((registered_primary_orders ids extra N J (ℓ+1)).2.2 0 (Nat.succ_pos ℓ)).2.2.2
  refine ⟨orders.1,?_,?_⟩
  · intro i
    have sub := registered_primary_orders ids extra N J (ℓ-i)
    exact ⟨sub.1.ge.trans (sub.2.1 (ℓ-i)),
      (Nat.add_le_add_right (orders.2.1 i) 1).trans top⟩
  · intro i hi following
    have fit := (registered_primary_rectangles_fit ids N J ℓ).2 ⟨i+1,Nat.succ_lt_succ hi⟩
    have h : registeredPrimaryOrder ids extra N J (ℓ+1-(i+1)) = profile i := by
      rw [show ℓ+1-(i+1) = ℓ-i by omega]
    exact ⟨fit.2.2.1.trans h.le,fit.2.2.2.1.trans h.le⟩

#print axioms registered_primary_profile_orders

def registeredPrimaryDirect {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (w J : ℕ) (u v : SchwartzMap X (StrongDual ℝ K)) : ℝ :=
  (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l v) +
    ∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l u

theorem registered_primary_rect_inputs {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (extra : ℕ → Finset (ℕ × ℕ)) (J : ℕ)
    (input : Fin 2 → SchwartzMap X ℂ) (u v : SchwartzMap X (StrongDual ℝ K))
    (A : Fin 2 → ℝ) (B C P : ℝ) :
    let rect := registeredPrimaryRequest ids extra J
    let p := schwartzSeminormFamily ℂ X ℂ
    let q := schwartzSeminormFamily ℝ X (StrongDual ℝ K)
    (∀ i, (rect.sup p) (input i) ≤ A i * P) → (rect.sup q) u ≤ B*P → (rect.sup q) v ≤ C*P →
    registeredGainSize input (registeredGainSlots ids J) ≤ (∑ i, A i)*P ∧
      registeredGainSize input (extra J) ≤ (∑ i, A i)*P ∧
      ∀ w ≤ J, registeredPrimaryDirect w J u v ≤ ((J+2:ℕ):ℝ)*(C+B)*P := by
  intro rect p q prices left right
  have size (s : Finset (ℕ × ℕ)) (hs : s ⊆ rect) :
      registeredGainSize input s ≤ (∑ i, A i)*P := by
    have incl : s.sup p ≤ rect.sup p := Finset.sup_mono hs
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (incl (input i)).trans (prices i)
  have direct (w : ℕ) (hw : w ≤ J) (f : SchwartzMap X (StrongDual ℝ K)) {«D» : ℝ} (hf : (rect.sup q) f ≤ «D») :
      (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ w l f) ≤ ((J+2:ℕ):ℝ)*«D» := by
    have bound (l : ℕ) (hl : l ∈ Finset.range (J+2)) : SchwartzMap.seminorm ℝ w l f ≤ «D» := by
      have mem : (w,l) ∈ rect := Finset.mem_union_right _
        (Finset.mem_Iic.mpr (show (w,l) ≤ (J,J+1) from ⟨hw,Nat.le_of_lt_succ (Finset.mem_range.mp hl)⟩))
      exact (Seminorm.le_finset_sup_apply (p:=q) (x:=f) mem).trans hf
    exact (Finset.sum_le_sum bound).trans_eq (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])
  refine ⟨size _ (fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)),
    size _ (fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)),?_⟩
  intro w hw
  exact (add_le_add (direct w hw v right) (direct w hw u left)).trans_eq (by ring)

#print axioms registered_primary_rect_inputs

set_option maxHeartbeats 6400000 in
theorem registered_primary_weighted_step_price {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (R : ℝ) (N : ℕ) (rp : 0 < R) (J w : ℕ) (d width gate : Pos) (s C T shift cG G₀ price gap : ℝ)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (extra : ℕ → Finset (ℕ × ℕ))
    (input : Fin 2 → SchwartzMap X ℂ) (u v : SchwartzMap X (StrongDual ℝ K))
    (Ksec Kact h₀ η E «D» P sectionFee : ℝ)
    (ns : 0 ≤ Ksec) (na : 0 ≤ Kact) (hp : 0 < h₀) (nn : 0 ≤ sectionFee) :
    let g := registeredMomentGate gate R N rp
    let cost := fun a b => registeredKernelFee j ξ β J d width g s C T shift cG G₀ a price gap b
    let size := registeredGainSize input (registeredGainSlots ids J)
    let action := Kact*h₀^(-η)*registeredGainSize input (extra J)
    let direct := registeredPrimaryDirect w J u v
    sectionFee ≤ |(2:ℝ)|⁻¹*Ksec * (direct +
      ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*action) →
    (size ≤ E*P ∧ registeredGainSize input (extra J) ≤ E*P ∧ direct ≤ «D»*P) →
    registeredWeightedKernelFee R N j ξ β J d width gate s C T shift cG G₀ sectionFee price gap size ≤
      registeredGainStep cost J Ksec Kact h₀ η E «D» * P := by
  intro g cost size action direct sectionBound rows
  have pos : 0 ≤ size := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have limit : sectionFee ≤ |(2:ℝ)|⁻¹*Ksec * («D» +
      ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*h₀^(-η)*E)) * P := by
    have cap := mul_le_mul_of_nonneg_left rows.2.1
      (show 0 ≤ Kact*h₀^(-η) by positivity)
    apply sectionBound.trans
    refine (mul_le_mul_of_nonneg_left (add_le_add rows.2.2
      (mul_le_mul_of_nonneg_left cap (by positivity :
        0 ≤ ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)))) (by positivity :
        0 ≤ |(2:ℝ)|⁻¹*Ksec)).trans_eq ?_
    ring
  apply (registered_weighted_kernel_upper R N rp j ξ β J d width gate s C T shift cG G₀
    price gap sectionFee size nn pos).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left limit (le_max_left _ _))
    (mul_le_mul_of_nonneg_left rows.1 (le_max_left _ _))).trans_eq
      (by unfold registeredGainStep; ring)

#print axioms registered_primary_weighted_step_price

set_option maxHeartbeats 12500000 in
/-- Sum the actual weighted charges of the requested next rectangle.
One reading of the current Hermite rectangle pays the two scalar slots,
the action and the complementary sums at every weight in the next one. -/
theorem registered_primary_weighted_rectangle {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (R : ℝ) (N : ℕ) (rp : 0 < R) (J : ℕ) (d width gate : Pos) (s C T shift cG G₀ price gap : ℝ)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (input : Fin 2 → SchwartzMap X ℂ)
    (u v : SchwartzMap X (StrongDual ℝ K)) (A : Fin 2 → ℝ) (B D₀ Ksec Kact h₀ η P : ℝ)
    (sectionFee : ℕ → ℝ) (rect : Finset (ℕ × ℕ))
    (ns : 0 ≤ Ksec) (na : 0 ≤ Kact) (hp : 0 < h₀) (np : 0 ≤ P)
    (nb : 0 ≤ B) (nd : 0 ≤ D₀) (nn : ∀ i, 0 ≤ A i)
    (moments : rect.sup Prod.fst+N ≤ J) (orders : rect.sup Prod.snd ≤ J) :
    let extra := registeredPrimarySectionSlots ids
    let request := registeredPrimaryRequest ids extra J
    let p := schwartzSeminormFamily ℂ X ℂ
    let q := schwartzSeminormFamily ℝ X (StrongDual ℝ K)
    let g := registeredMomentGate gate R N rp
    let cost := fun a b => registeredKernelFee j ξ β J d width g s C T shift cG G₀ a price gap b
    let E := ∑ i, A i
    let «D» := ((J+2:ℕ):ℝ)*(D₀+B)
    let size := registeredGainSize input (registeredGainSlots ids J)
    let action := Kact*h₀^(-η)*registeredGainSize input (extra J)
    let charge := fun w => registeredWeightedKernelFee R N j ξ β J d width gate s C T shift cG G₀
      (sectionFee w) price gap size
    (∀ i, (request.sup p) (input i) ≤ A i*P) → (request.sup q) u ≤ B*P →
    (request.sup q) v ≤ D₀*P →
    (∀ w ≤ J, 0 ≤ sectionFee w ∧ sectionFee w ≤ |(2:ℝ)|⁻¹*Ksec *
      (registeredPrimaryDirect w J u v + ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*action)) →
    (∀ r ∈ rect, r.1+N ≤ J ∧ r.2 ≤ J) ∧
    (∑ r ∈ rect, max 0 (charge r.1)) ≤
      ((rect.card:ℝ)*registeredGainStep cost J Ksec Kact h₀ η E «D»)*P := by
  intro extra request p q g cost E «D» size action charge slots realPart imagPart fee
  have inputs := registered_primary_rect_inputs ids extra J input u v A B D₀ P slots realPart imagPart
  have fit (r : ℕ × ℕ) (hr : r ∈ rect) : r.1+N ≤ J ∧ r.2 ≤ J :=
    ⟨(Nat.add_le_add_right (Finset.le_sup (f:=Prod.fst) hr) N).trans moments,
     (Finset.le_sup (f:=Prod.snd) hr).trans orders⟩
  have e : 0 ≤ E := Finset.sum_nonneg fun i _ => nn i
  have nz : 0 ≤ «D» := by unfold «D»; positivity
  have pos : 0 ≤ registeredGainStep cost J Ksec Kact h₀ η E «D» := by
    unfold registeredGainStep
    have x : 0 ≤ max 0 (cost 1 0) := le_max_left _ _
    have y : 0 ≤ max 0 (cost 0 1) := le_max_left _ _
    positivity
  refine ⟨fit,?_⟩
  calc
    _ ≤ ∑ _r ∈ rect, registeredGainStep cost J Ksec Kact h₀ η E «D» * P := by
      apply Finset.sum_le_sum
      intro r hr
      have hw : r.1 ≤ J := (Nat.le_add_right _ _).trans (fit r hr).1
      exact max_le (mul_nonneg pos np)
        (registered_primary_weighted_step_price j ξ β R N rp J r.1 d width gate s C T shift cG G₀
          price gap ids extra input u v Ksec Kact h₀ η E «D» P (sectionFee r.1)
          ns na hp (fee r.1 hw).1 (fee r.1 hw).2
          ⟨inputs.1,inputs.2.1,inputs.2.2 r.1 hw⟩)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

#print axioms registered_primary_weighted_rectangle

open CriticalEmbedding.NewBatch08

private theorem registered_signed_packet_sum (J : ℕ) (f : SchwartzMap X (StrongDual ℝ X)) :
    schwartzPacketPrice 0 (J+1) f ≤
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i f := by
  unfold schwartzPacketPrice
  rw [pow_zero,one_mul]
  apply Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
  rintro ⟨p,l⟩ hi
  have low : p ≤ 0 := (Finset.mem_Iic.mp hi).1
  have high : l ≤ J+1 := (Finset.mem_Iic.mp hi).2
  have eq := Nat.eq_zero_of_le_zero low
  subst p
  exact Finset.single_le_sum (fun _ _ => apply_nonneg _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le high))

/-- The two tail inputs of the slow profile estimate. Multiplying
the exact inverse bill by the original width restores the power
y/2 on the direct term and y/2 - η on the angular term. -/
theorem registered_signed_packet_tail (J : ℕ) (a b : SchwartzMap X (StrongDual ℝ X))
    (h₀ y η direct Ksec Kact size sectionFee : ℝ) (hp : 0 < h₀)
    (paid : (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l a) +
        (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l b) ≤ sectionFee)
    (bound : sectionFee ≤ |(2:ℝ)|⁻¹*Ksec*(direct +
      ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*h₀^(-η)*size))) :
    let width := Real.sqrt (h₀^y)
    let price := |(2:ℝ)|⁻¹*Ksec*(h₀^(y/2)*direct +
      ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*Kact*h₀^(y/2-η)*size)
    width*schwartzPacketPrice 0 (J+1) a ≤ price ∧ width*schwartzPacketPrice 0 (J+1) b ≤ price := by
  intro width price
  have scale : width = h₀^(y/2) := by
    unfold width
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    congr 1
    ring
  have upper : width*sectionFee ≤ price := by
    apply (mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg _)).trans_eq
    unfold price
    rw [scale,sub_eq_add_neg,Real.rpow_add hp]
    ring
  have first := (registered_signed_packet_sum J a).trans
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      apply_nonneg (SchwartzMap.seminorm ℝ 0 i) b)).trans paid)
  have second := (registered_signed_packet_sum J b).trans
    ((le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
      apply_nonneg (SchwartzMap.seminorm ℝ 0 i) a)).trans paid)
  exact ⟨(mul_le_mul_of_nonneg_left first (Real.sqrt_nonneg _)).trans upper,
    (mul_le_mul_of_nonneg_left second (Real.sqrt_nonneg _)).trans upper⟩

#print axioms registered_signed_packet_tail

end RegisteredSignedSectionPrices

/-- A single globally indexed primary. The matrix election uses exactly
the same keys as the two original radial packets and both phase tables. -/
theorem registered_joined_radial_window [DecidableEq L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    (Rᵣ : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (Eᵣ : ReachedGaussianPartition Rᵣ)
    (trace : ∀ p, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (Rᵣ p) true)
    (order p N sheets degree slots:ℕ) (C₀:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (widthEq:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (within:∀t,Real.sqrt (site.amplitude^(x t))≤(w:ℝ))
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (wide:∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds radius rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (A δ₀ fee : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ₀) (feeNN : 0 ≤ fee) (vNN : 0 ≤ value)
    (compare : ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ₀ A)
    (carried : ∀ o:L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hJ : 1 ≤ N)
    (joint : ∀ i : ↥Eᵣ.labels, ∀ T ⊆ (Rᵣ i.val).packet.window,
      (Rᵣ i.val).packet.JointCoefficientPrice N w T fee) :
    let price := chargedReferenceJacobianPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let bill := fee*price + value*price^3
    let priceOne : 1 ≤ price := (compact_material_native_transition_price site.atlas.chart
      site.atlas.smoothChart site.window (fun k => (site.closed k).isCompact) site.inside 2).choose_spec.1.trans
        (le_max_right _ _)
    let priceNN := zero_le_one.trans priceOne
    let billNN : 0 ≤ bill := add_nonneg (mul_nonneg feeNN priceNN) (mul_nonneg vNN (pow_nonneg priceNN 3))
    let entry := (registered_wide_word_entry par A δ₀ site.atlas.radius bill hA hδ
      site.atlas.radius_pos billNN).2.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let C₁ := A*factor
    let e := blockExponent stage
    let h₀ := site.amplitude
    let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let halo := span*h₀^(e/2-par.β)
    let big := factor*Real.sqrt (h₀^e)
    let d:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let center:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>owner a.2.1.val) center
      (fun a:Key=>(Rᵣ a.2.1.val).packet.window) halo
    let own := fun a : Key => owner a.2.1.val
    let ref := fun (a k : Key) => site.chart (own k) ((site.chart (own a)).symm (center a))
    let baseRadius := ((n:ℝ)+1)*Real.sqrt (h₀^e)
    let sheet := fun a : Key => (trace a.2.1.val).registered_sheet (anchors:=fullBank) a.2.2.1.1
    1 ≤ price ∧ 0 < entry ∧ entry ≤ 1 ∧ (h₀ ≤ entry →
    0 ≤ halo ∧ halo ≤ (w:ℝ) ∧ ∃ b : Pos, (b:ℝ) = big ∧
    (site.scale:ℝ)*(A*(2*baseRadius)+2*baseRadius) ≤ δ₀ ∧
    2*materialGridRadius n b ≤ site.atlas.radius ∧
    (site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ)) ≤ δ₀ ∧ A*((2*(n+1:ℝ))*(b:ℝ)) ≤ 4*(w:ℝ) ∧
    ∃ coord : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
    let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
    let chartRead := fun a k => if a=k then idv else
      if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ price then coord a k else idv
    let rf := fun a k => if ref a k ∈ (Rᵣ k.2.1.val).packet.window then
      fun t : radialMomentBody (arity k.2.1) =>
        chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
      else fun _ => 0
    ∀ (packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots)
      (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
      let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
      let atoms:=fun t i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets t ⟨i,index t i l⟩)
      let prim:=fun t i=>Eᵣ.chargedGridPrimary Rᵣ order p C₀ par (band t) i (d t) (step t)
      let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
      let lay:=fun t:Fin 2=>Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),
        Fin 1×Fin slots
      let room:=fun (t:Fin 2) (l:Fin (U t).weight.count)=>((Fintype.equivFin (lay t)).symm l).1.1
      let ticket:=fun a:Key=>Fintype.equivFin (lay a.1)
        ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩
      let geometry := fun t => Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)
      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
      let reach := fun t : Fin 2 => Real.sqrt (n:ℝ)*((d t:ℝ)*(2/h₀^par.β))
      let W := registered_band_weight U
      let I := Σ t : Fin 2, Fin (U t).weight.count
      let decode : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
      let picked := fun l : Fin W.weight.count => geometry (decode l).1 (decode l).2
      let rooms := fun l : Fin W.weight.count => room (decode l).1 (decode l).2
      let fine := fun l : Fin W.weight.count => decide (x (decode l).1 ≠ e)
      let waves := chargedWavelengthRegister (fun l => if fine l then h₀^(e+2*par.β) else h₀^e) later
      let rate₀ := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2
      W.weight.field = (U 0).weight.field + (U 1).weight.field ∧
      (∀ l, W.label l = Finsupp.single (Sum.inl l.val) 1) ∧
      (∀ l : Fin W.weight.count, W.weight.wavelength l = waves (Sum.inl l.val)) ∧
      ∃ number : Key ≃ Fin W.weight.count,
        (∀ a, decode (number a) = ⟨a.1,ticket a⟩) ∧
      ∃ (src : Fin W.weight.count → FixedGaussianMaterial site)
        (P : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other) waves) W),
        P.countRate = 2*rate₀.coefficient ∧ P.loss = rate₀.loss*⟨par.β,par.beta_pos.le⟩ ∧
        Eᵣ.ChargedBufferedLayout Rᵣ P src picked rooms ∧
        (∀ l, ‖(picked l).2.2‖ ≤ value) ∧
        (∀ a : Key, rooms (number a) = a.2.1 ∧ (src (number a)).center = center a ∧
          P.body (number a) ⊆ Metric.closedBall (center a) (reach a.1) ∧
          center a ∈ Metric.closedBall (Rᵣ a.2.1.val).center (Eᵣ.width a.2.1.val) ∧
          (picked (number a)).1 = own a) ∧
        ∀ (origins:L→Model) (o:L) (idx:Fin n→ℤ),
          (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
          let z₀ := nativeGridCenter (origins o) b idx
          let hit := fun a : Key => ∃ y ∈ nativeGridPaletteWindow site origins b o idx,
            (site.chart o).symm y ∈ (site.chart (P.source (number a))).symm '' P.body (number a)
          let J := fun a : Key => fderiv ℝ ((site.chart (own a):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
          ∀ a k, hit a → hit k →
            k ∈ zone a ∧ ref a a = center a ∧
            ‖(picked (number k)).2.2.comp (J k) - (rf a k (draw k)).comp (J a)‖ ≤ h₀^par.detLoss/4) := by
  intro price bill priceOne priceNN billNN entry factor C₁ e h₀ span halo big d Sites Key center zone own ref baseRadius sheet
  obtain ⟨one,posEntry,entryOne,all⟩ := registered_radial_ticket_window (fullBank:=fullBank)
    Rᵣ Eᵣ trace order p N sheets degree slots C₀ par x band step spacing w widthEq within bumps wide
    siteSmall sheetBound cut rate value positive early admitted arity selected A δ₀ fee hA hδ feeNN vNN
    compare carried hJ joint
  refine ⟨one,posEntry,entryOne,?_⟩
  intro low
  obtain ⟨hp,hw,b,bigEq,path,fits,collar,mesh,coord,read⟩ := all low
  refine ⟨hp,hw,b,bigEq,path,fits,collar,mesh,coord,?_⟩
  intro idv chartRead rf packets other later index atoms prim U lay room ticket geometry draw reach
    W I decode picked rooms fine waves rate₀
  obtain ⟨enumerate,encoded,src,cover,layout,baseData,pair⟩ :=
    read packets (fun _ => other) (fun _ => later)
  let number : Key ≃ Fin W.weight.count := enumerate.trans decode.symm
  have decodeNumber (a : Key) : decode (number a) = ⟨a.1,ticket a⟩ :=
    (decode.apply_symm_apply (enumerate a)).trans (encoded a)
  refine ⟨registered_band_weight_field U,fun _ => rfl,?_,number,decodeNumber,?_⟩
  · intro l
    have expEq : (if fine l then h₀^(e+2*par.β) else h₀^e) = h₀^(x (decode l).1) := by
      by_cases h : x (decode l).1 = e
      · simp [fine,h]
      · have second := (band (decode l).1).resolve_left h
        have hf : fine l = true := decide_eq_true h
        rw [if_pos hf,second]
    have sq : (d (decode l).1:ℝ)^2 = h₀^(x (decode l).1) :=
      Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)
    change (d (decode l).1:ℝ)^2 = _
    simp only [sq,waves,chargedWavelengthRegister,dif_pos l.isLt,expEq]
  let joined := fun l : Fin W.weight.count => src (decode l).1 (decode l).2
  obtain ⟨P,sourceEq,bodyEq,rateEq,lossEq,buffered⟩ :=
    registered_band_cover Rᵣ Eᵣ U src geometry room
      (fun t => chargedPhaseRegister (src t) other)
      (fun t => chargedWaveRegister (U t).weight.count (d t) later) cover
      rate₀.coefficient (rate₀.loss*⟨par.β,par.beta_pos.le⟩) layout
      (chargedPhaseRegister joined other) waves
  have geomEq (a : Key) : picked (number a) = geometry a.1 (ticket a) := by
    exact congrArg (fun p : I => geometry p.1 p.2) (decodeNumber a)
  have labelEq (a : Key) : P.source (number a) = (cover a.1).source (ticket a) := by
    rw [sourceEq]
    exact congrArg (fun p : I => (cover p.1).source p.2) (decodeNumber a)
  have supportEq (a : Key) : P.body (number a) = (cover a.1).body (ticket a) := by
    rw [bodyEq]
    exact congrArg (fun p : I => (cover p.1).body p.2) (decodeNumber a)
  refine ⟨joined,P,rateEq,lossEq,buffered,?_,?_,?_⟩
  · intro l
    obtain ⟨a,rfl⟩ := number.surjective l
    rw [geomEq]
    exact (baseData a).2.2.2.2.2
  · intro a
    have roomEq : rooms (number a) = room a.1 (ticket a) := by
      exact congrArg (fun p : I => room p.1 p.2) (decodeNumber a)
    have srcEq : joined (number a) = src a.1 (ticket a) := by
      exact congrArg (fun p : I => src p.1 p.2) (decodeNumber a)
    rw [roomEq,srcEq,supportEq,geomEq]
    obtain ⟨p₁,p₂,p₃,p₄,p₅,_⟩ := baseData a
    exact ⟨p₁,p₂,p₃,p₄,p₅⟩
  intro origins o idx active z₀ hit J a k ha hk
  simp only [hit,labelEq,supportEq] at ha hk
  rw [geomEq]
  exact pair origins o idx active a k ha hk

#print axioms registered_joined_radial_window
end OriginalRegisterReading
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
