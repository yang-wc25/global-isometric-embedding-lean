import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Endpoint.NativeOriginalCubature

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.MasterGroup Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open SmallEndpoint Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint
  PolynomialEndpoint
open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  NewBatch01 NewBatch06 NewBatch09 SignedPencils.P04
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Filter Matrix Metric IsManifold
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped LineDeriv ComplexConjugate TensorProduct InnerProductSpace
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
open Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {qFrame : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

/-- Package the frozen first-order readings as a Schwartz function on all
kernel tests. Differentiation and multiplication by an offset coordinate act
on the two physical envelopes. -/
def registeredProfileRow {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (m:ℝ) (x f:Fin n→K→L[ℝ]ℂ) (A:SchwartzMap Model ℂ) :
    SchwartzMap Model (K→L[ℝ]ℂ) :=
  let attach:=fun (L:K→L[ℝ]ℂ)↦SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight L)
  (∑i,attach (x i) (∂_{EuclideanSpace.single i (1:ℝ)} A)) -
    (Complex.I*(m:ℂ)) • ∑i,attach (f i) (SchwartzMap.smulLeftCLM ℂ (fun y:Model↦(y i:ℂ)) A)

private theorem registeredProfileRow_read {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (m:ℝ) (x f:Fin n→K→L[ℝ]ℂ) (A:SchwartzMap Model ℂ) (y:Model) (q:K):
    registeredProfileRow m x f A y q=physicalOrdinaryStressRow m (fun i↦x i q) (fun i↦f i q) A y:=by
  have temp (i:Fin n):(fun z:Model↦(z i:ℂ)).HasTemperateGrowth:=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
  simp only [registeredProfileRow,SchwartzMap.sum_apply,SchwartzMap.sub_apply,SchwartzMap.smul_apply,
    SchwartzMap.postcompCLM_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    SchwartzMap.smulLeftCLM_apply_apply (temp _),SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    physicalOrdinaryStressRow]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

/-- Complex position and covector columns for an arbitrary fixed kernel test.
Their two real parts are taken from the same ordered pair of sampled right
covectors as the two-by-two Hermite solve. -/
def registeredProfileColumns
    {S W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (stress:S≃ₗ[ℝ]SymmetricSquare Model) (metric:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis (Fin n) ℝ Model) (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ Model) (b:Fin 2→StrongDual ℝ Model) :
    (Fin n→C.ker→L[ℝ]ℂ)×(Fin n→C.ker→L[ℝ]ℂ) :=
  let x:=fun (u:Fin 2) (i:Fin n)↦
    ((basis.coord i).toContinuousLinearMap.comp (contractionKernelCovectorOperator stress.toLinearMap (b u))).comp C.ker.subtypeL
  let f:=fun (u:Fin 2) (i:Fin n)↦
    ((metricRowCoefficient metric C (mixedStressCovector stress ξ (b u))).comp (dC (basis i))).comp C.ker.subtypeL
  let combine:=fun (a b:StrongDual ℝ C.ker)↦Complex.ofRealCLM.comp a+Complex.I • Complex.ofRealCLM.comp b
  (fun i↦combine (x 0 i) (x 1 i),fun i↦combine (f 0 i) (f 1 i))

theorem registeredProfileColumns_read
    {S W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (stress:S≃ₗ[ℝ]SymmetricSquare Model) (metric:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis (Fin n) ℝ Model) (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ Model) (b:Fin 2→StrongDual ℝ Model) (l:Fin 2→S)
    (keep:∀i,l i∈C.ker) (i:Fin n) (k:Fin 2) :
    let columns:=registeredProfileColumns stress metric basis C dC ξ b
    let pair:=nativePhysicalPair stress metric basis C dC ξ b l
    columns.1 i ⟨_,keep k⟩=pair.1 i k ∧ columns.2 i ⟨_,keep k⟩=pair.2 i k := by
  have opened (w : Fin 2 → Matrix (Fin n) (Fin 2) ℝ) :
      openedRightTable w = columnsOfRealImag (w 0) (w 1) := by
    unfold openedRightTable physicalRightColumns
    rw [Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single, one_smul, one_smul]
  dsimp only [nativePhysicalPair]
  rw [opened,opened]
  simp only [registeredProfileColumns,columnsOfRealImag,fullShapeJetTable,fullShapeJetTableFor]
  constructor <;> apply Complex.ext <;> simp

/-- First-order image of the two solved kernel columns, evaluated on the
entire fixed kernel. -/
private def MaterialHaarRoom.registeredProfileAction
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (t:body (P.sheet j) (P.arity j)) (m:ℝ)
    (A B:SchwartzMap Model ℂ) : SchwartzMap Model ((N₁.row c).ker→L[ℝ]ℂ) :=
  let field:=P.original j
  let p:=(c,field.offset c+P.samplingRadius • t.val)
  let columns:=registeredProfileColumns N₁.stress (N₁.metric c) P.basis (N₁.row c)
    (fderiv ℝ N₁.row c) (field.frequency p) (field.angular.right p)
  registeredProfileRow m columns.1 columns.2 A+
    registeredProfileRow m (fun i↦Complex.conjCLE.toContinuousLinearMap.comp (columns.1 i))
      (fun i↦Complex.conjCLE.toContinuousLinearMap.comp (columns.2 i)) B

/-- Place real slot data in the fixed native basis, with both covariant
slots retaining their actual coefficients. -/
private def registeredHarmonicSlot (f:Fin n×Fin n→ℝ) : ChartForm Model :=
  ∑ i:Fin n,∑ j:Fin n,f (i,j) •
    (((nativeSlotBasis n).coord i).toContinuousLinearMap.smulRight ((nativeSlotBasis n).coord j).toContinuousLinearMap)

theorem registeredHarmonicSlot_read (f:Fin n×Fin n→ℝ) (i j:Fin n) :
    registeredHarmonicSlot f (nativeSlotBasis n i) (nativeSlotBasis n j)=f (i,j) := by
  classical
  simp [registeredHarmonicSlot,ContinuousLinearMap.smulRight_apply,Module.Basis.coord_apply]

theorem registeredHarmonicSlot_smooth {O:Set Model} (f:Model→Fin n×Fin n→ℝ)
    (regular:∀ i j,ContDiffOn ℝ ∞ (fun z=>f z (i,j)) O) :
    ContDiffOn ℝ ∞ (fun z=>registeredHarmonicSlot (f z)) O := by
  classical
  apply ContDiffOn.sum (s:=Finset.univ)
  intro i _
  apply ContDiffOn.sum (s:=Finset.univ)
  intro j _
  exact (regular i j).smul contDiffOn_const

theorem registeredHarmonicSlots_ext {F G : ChartForm Model}
    (same:∀i j,F (nativeSlotBasis n i) (nativeSlotBasis n j)=G (nativeSlotBasis n i) (nativeSlotBasis n j)) :
    F=G := by
  have line (i:Fin n) : F (nativeSlotBasis n i)=G (nativeSlotBasis n i) := by
    have h : (F (nativeSlotBasis n i)).toLinearMap=(G (nativeSlotBasis n i)).toLinearMap :=
      (nativeSlotBasis n).ext (fun j=>same i j)
    exact ContinuousLinearMap.ext fun v=>DFunLike.congr_fun h v
  have h : F.toLinearMap=G.toLinearMap := (nativeSlotBasis n).ext line
  exact ContinuousLinearMap.ext fun v=>DFunLike.congr_fun h v

variable {Letter:Type*} [DecidableEq Letter]
local notation "Wordₛ" => Letter →₀ ℤ

private theorem registered_slot_velocity_regular {W:QuarticWeight n M} (carrier:WeightCarrierTable W)
    (chart:OpenPartialHomeomorph M Model) (he:chart∈maximalAtlas IM ∞ M)
    {O:Set Model} (opened:IsOpen O) (inside:O⊆chart.target)
    (imag:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (W.imagField i))
    (phase:∀i,ContDiffOn ℝ ∞ (carrier.phase i) O) (s:Option (Fin W.count)) (u:Model) :
    ContDiffOn ℝ ∞ (fun z↦realVelocityCoefficients carrier chart z u s) O := by
  have velocity (f:M→Target) (hf:ContMDiff IM 𝓘(ℝ,Target) ∞ f) :
      ContDiffOn ℝ ∞ (fun z↦weightChartVelocity chart f z u) O := by
    have repr:=((hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono inside
    apply ((repr.fderiv_of_isOpen opened (m:=∞) (by simp)).clm_apply (g:=fun _:Model↦u) contDiffOn_const).congr
    intro z hz
    exact (fderiv_chart_repr_apply f chart he (inside hz) (hf.contMDiffAt.mdifferentiableAt (by simp)) u).symm
  have rf:ContMDiff IM 𝓘(ℝ,Target) ∞ (weightRealSlot W s) := by
    cases s with | none => exact W.meanSmooth | some i => exact W.realSmooth i
  have ifld:ContMDiff IM 𝓘(ℝ,Target) ∞ (weightImagSlot W s) := by
    cases s with | none => exact contMDiff_const | some i => exact imag i
  have cf:ContDiffOn ℝ ∞ (weightPhaseSlot carrier.phase s) O := by
    cases s with | none => exact contDiffOn_const | some i => exact phase i
  have inv:=cf.inv (fun z _↦carrier.slot_ne_zero s z)
  let a:=fun z↦(weightPhaseSlot carrier.phase s z)⁻¹
  have re:=Complex.reCLM.contDiff.comp_contDiffOn inv
  have im:=Complex.imCLM.contDiff.comp_contDiffOn inv
  let vr:=fun z↦weightChartVelocity chart (weightRealSlot W s) z u
  let vi:=fun z↦weightChartVelocity chart (weightImagSlot W s) z u
  have hr:=velocity _ rf
  have hi:=velocity _ ifld
  have eq (z:Model):realVelocityCoefficients carrier chart z u s =
      ((a z).re • vr z-(a z).im • vi z,(-(a z).im) • vr z-(a z).re • vi z):=by
    rw [←fullIntegerVelocityOperators_apply carrier chart z u s]
    rfl
  simp_rw [eq]
  exact ((re.smul hr).sub (im.smul hi)).prodMk ((im.neg.smul hr).sub (re.smul hi))

private theorem registered_gram_binary_regular {A B:QuarticWeight n M}
    {pa:WeightCarrierTable A} {pb:WeightCarrierTable B}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ)
    (chart:OpenPartialHomeomorph M Model) (he:chart∈maximalAtlas IM ∞ M)
    {O:Set Model} (opened:IsOpen O) (inside:O⊆chart.target)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) O) (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) O)
    (w:Wordₛ) :
    ContDiffOn ℝ ∞ (fun z↦integerGramBinary ka kb chart z w) O := by
  classical
  have left (u:Model) (a:Option (Fin A.count)⊕Option (Fin B.count)):
      ContDiffOn ℝ ∞ (fun z↦jointLeftVelocity (B:=B) pa chart z u a) O := by
    cases a with
    | inl a => exact registered_slot_velocity_regular pa chart he opened inside ia sa a u
    | inr a => exact contDiffOn_const
  have right (u:Model) (a:Option (Fin A.count)⊕Option (Fin B.count)):
      ContDiffOn ℝ ∞ (fun z↦jointRightVelocity (A:=A) pb chart z u a) O := by
    cases a with
    | inl a => exact contDiffOn_const
    | inr a => exact registered_slot_velocity_regular pb chart he opened inside ib sb a u
  let b:=nativeSlotBasis n
  have both (u v:Model) :
      ContDiffOn ℝ ∞ (fun z↦(physicalGramCoefficients ka kb chart z u v).1 w) O ∧
      ContDiffOn ℝ ∞ (fun z↦(physicalGramCoefficients ka kb chart z u v).2 w) O := by
    constructor <;>
      simp only [physicalGramCoefficients,trigGramCoefficients,Prod.fst_sum,Prod.snd_sum,
        Finsupp.finsetSum_apply,Finsupp.add_apply,Finsupp.single_apply] <;>
      apply ContDiffOn.sum (s:=Finset.univ) <;> intro i _ <;>
      apply ContDiffOn.sum (s:=Finset.univ) <;> intro j _ <;>
      have li := (left u i).fst <;> have lj := (left u i).snd <;>
      have ri := (right v j).fst <;> have rj := (right v j).snd <;>
      by_cases hd:jointVelocityLabels ka kb i-jointVelocityLabels ka kb j=w <;>
      by_cases hs:jointVelocityLabels ka kb i+jointVelocityLabels ka kb j=w <;>
      simp only [hd,hs,if_false,if_true] <;> fun_prop
  let re:=fun z (ij:Fin n×Fin n)↦(physicalGramCoefficients ka kb chart z (b ij.1) (b ij.2)).1 w
  let im:=fun z (ij:Fin n×Fin n)↦(physicalGramCoefficients ka kb chart z (b ij.1) (b ij.2)).2 w
  apply ((registeredHarmonicSlot_smooth re (fun i j↦(both (b i) (b j)).1)).prodMk
    (registeredHarmonicSlot_smooth im (fun i j↦(both (b i) (b j)).2))).congr
  intro z _
  apply Prod.ext <;> apply registeredHarmonicSlots_ext <;> intro i j <;> rw [registeredHarmonicSlot_read]
  · exact (integerGramBinary_apply ka kb chart z (b i) (b j) w).1
  · exact (integerGramBinary_apply ka kb chart z (b i) (b j) w).2

private theorem registered_quartic_binary_regular {A B C:QuarticWeight n M}
    {pa:WeightCarrierTable A} {pb:WeightCarrierTable B} {pc:WeightCarrierTable C}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ) (kc:LiftedWeightCarriers pc Wordₛ)
    (chart:OpenPartialHomeomorph M Model) (he:chart∈maximalAtlas IM ∞ M)
    {O:Set Model} (opened:IsOpen O) (inside:O⊆chart.target)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (ic:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (C.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) O) (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) O)
    (sc:∀i,ContDiffOn ℝ ∞ (pc.phase i) O) (w:Wordₛ) (j:Fin 3) :
    ContDiffOn ℝ ∞ (fun z↦quarticIntegerBinary ka kb kc chart z w j) O := by
  have aa:=registered_gram_binary_regular ka ka chart he opened inside ia ia sa sa w
  have ab:=registered_gram_binary_regular ka kb chart he opened inside ia ib sa sb w
  have ba:=registered_gram_binary_regular kb ka chart he opened inside ib ia sb sa w
  have ac:=registered_gram_binary_regular ka kc chart he opened inside ia ic sa sc w
  have ca:=registered_gram_binary_regular kc ka chart he opened inside ic ia sc sa w
  have bb:=registered_gram_binary_regular kb kb chart he opened inside ib ib sb sb w
  fin_cases j
  · exact aa.neg
  · exact (ab.add ba).neg
  · exact ((ac.add ca).add bb).neg

open GlobalEmbedding.Continuation

/-- Place any given four profiles on the same source. Keeping them as inputs
lets the physical residual and the seminorm bounds refer to identical functions. -/
private theorem MaterialHaarRoom.place_registered_harmonic_profiles
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ chart.target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ chart.target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ chart.target))
    (source : Model → ℝ) (ss : ContDiff ℝ ∞ source) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ P.window ∩ chart.target)
    (χ : Model → ℝ) (regularχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ)
    (insideχ : tsupport χ ⊆ P.window ∩ chart.target)
    (hnear : ∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1)
    (l : κ) (harmonic : ℤ) (hp : 0 < harmonic) (grade : Fin 3)
    (d : ℝ) (hd : 0 < d) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ chart.target))
    (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
    {Z : Set Model} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l harmonic
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : Model → M)
    let str := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (U V : M → Target),
      ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
        (ordinaryReturnCovectors c d β carrier A B a b) carrier rows.1 rows.2 U V ∧
      ∀ z ∈ Ω, ∀ u w : Model,
        let v := N₁.stress.symm (symmetricSquareProduct Model u w)
        let k := metricKernelProjection (N₁.metric z) (N₁.row z) v
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I := IM) σ₁ F₁ f) z
        ((strain U : ℝ) : ℂ) + Complex.I*((strain V : ℝ) : ℂ) =
          carrier z * (((rows.1 z v - rows.1 z k : ℝ) : ℂ) +
            Complex.I*((rows.2 z v - rows.2 z k : ℝ) : ℂ)) +
          2 * ((homogeneousStress N₁.stress G (fun y ↦ χ y • (cov y).1) z k : ℂ) +
            Complex.I * (homogeneousStress N₁.stress G (fun y ↦ χ y • (cov y).2) z k : ℂ)) := by
  classical
  intro Ω field addr ξ β sym label rows carrier G str metric geo
  have op : IsOpen Ω := P.openWindow.inter chart.open_target
  have outside : ∀ z ∈ Ω, z ∉ tsupport χ → rows.1 z = 0 ∧ rows.2 z = 0 := by
    intro z _ off
    have inactive : z ∉ tsupport source := fun hit ↦ off (subset_tsupport χ
      (show χ z ≠ 0 by rw [(hnear z hit).eq_of_nhds]; exact one_ne_zero))
    simp [rows,quarticFoldedSourceRows,image_eq_zero_of_notMem_tsupport inactive]
  let H := fun w z ↦ quarticIntegerBinary ka kb kc chart z w grade
  let re := fun z ↦ integerFeedbackStressRead N₁.stress ((H label z).1+(H (-label) z).1)
  let im := fun z ↦ integerFeedbackStressRead N₁.stress ((H (-label) z).2-(H label z).2)
  have binary := fun w ↦ registered_quartic_binary_regular ka kb kc chart he op inter_subset_right
    ia ib ic sa sb sc w grade
  have sr : ContDiffOn ℝ ∞ re Ω := (integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary label).fst.add (binary (-label)).fst)
  have si : ContDiffOn ℝ ∞ im Ω := (integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary (-label)).snd.sub (binary label).snd)
  let path := (chart : M → Model) ∘ (chart.symm : Model → M)
  have same (z : Model) (hz : z ∈ Ω) : rows.1 z = source z • re z ∧ rows.2 z = source z • im z := by
    have eq : path =ᶠ[𝓝 z] id := (chart.open_target.mem_nhds hz.2).mono fun y hy ↦ chart.right_inv hy
    have df : fderiv ℝ path z = ContinuousLinearMap.id ℝ Model := eq.fderiv_eq.trans fderiv_id
    change source z • integerFeedbackStressRead _ (((H label (path z)).1 + (H (-label) (path z)).1).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _ ∧
      source z • integerFeedbackStressRead _ (((H (-label) (path z)).2 - (H label (path z)).2).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _
    rw [df,eq.eq_of_nhds]; exact ⟨rfl,rfl⟩
  have smoothR : ContDiffOn ℝ ∞ rows.1 Ω := (ss.contDiffOn.smul sr).congr (fun z hz ↦ (same z hz).1)
  have smoothI : ContDiffOn ℝ ∞ rows.2 Ω := (ss.contDiffOn.smul si).congr (fun z hz ↦ (same z hz).2)
  have angle : carrier = fun z ↦ Complex.exp (Complex.I*(((harmonic:ℝ) * φ l z / wave l : ℝ) : ℂ)) := by
    funext z
    have value := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp label φ wave) z
    simpa [carrier,materialIntegerPhase,label,hp.ne',Finsupp.prod] using value
  have frequency : ContDiffOn ℝ ∞ carrier Ω := by
    rw [angle]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul regφ).div_const _))).cexp
  have positive := N₁.positive c (P.inDomain hc)
  obtain ⟨U,V,su,sv,ku,kv,germs,read⟩ := registeredSlotCovectors_placed F₁ sF chart he
    N₁.stress (N₁.metric c) positive nonzero c d β carrier A B a b χ rows.1 rows.2 N₁.frame str
    op inter_subset_right compactχ insideχ Subset.rfl outside frequency regularχ.contDiffOn smoothR smoothI geo
  refine ⟨U,V,su,sv,ku,kv,germs,?_⟩
  intro z hz u w v k cov strain
  have row := normalChart_physical_shape N₁ z (P.inDomain hz.1)
    (geo.smooth.contDiffAt (op.mem_nhds hz))
  simpa only [k,metric z hz,row] using read z hz u w

/-- Select the two physical columns with their seminorm estimates before
placing the return. The finite input indices and constants precede the
choice of the sheet, center, radius, test directions and source mask.
The complementary amplitudes use the fixed section of the original
pencil, with its operator norm as price at every Schwartz order. -/
private abbrev RegisteredHarmonicProfilesAt
    (floor cap : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) : Prop :=
    ∃ fee : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ fee k l) ∧
    ∀ {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ chart.target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ chart.target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ chart.target))
    (source : Model → ℝ) (ss : ContDiff ℝ ∞ source) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ P.window ∩ chart.target)
    (χ : Model → ℝ) (regularχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ)
    (insideχ : tsupport χ ⊆ P.window ∩ chart.target)
    (hnear : ∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1)
    (l : κ) (harmonic : ℤ) (hp : 0 < harmonic) (grade : Fin 3)
    (d : ℝ) (hd : 0 < d) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ chart.target))
    {Z : Set Model} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ},
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l harmonic
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : Model → M)
    let str := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
      (U V : M → Target),
      (∃ input : Fin 2 → SchwartzMap Model ℂ,
        (∀ i y, let x := c+d • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (input i)) ∧
      (∃ (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ Model)
          (r s : SchwartzMap Model (StrongDual ℝ (N₁.row c).ker)),
        (∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+d • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
        T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
        let er := r-SchwartzMap.postcompCLM re H
        let ei := s-SchwartzMap.postcompCLM im H
        let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ Model) (σ₁₂ := RingHom.id ℝ) T
        (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
        ∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
        (ordinaryReturnCovectors c d β carrier A B a b) carrier rows.1 rows.2 U V ∧
      ∀ (y u w center : Model), let x := c+d • y
        x ∈ Ω → 0 < wave l → d = registeredHarmonicScale (wave l) harmonic → (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) →
        let v := N₁.stress.symm (symmetricSquareProduct Model u w)
        let proj := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z)
        let k := proj x v
        let q : (N₁.row c).ker := ⟨proj c k,metricKernelProjection_mem (N₁.metric c)
          (N₁.positive c (P.inDomain hc)) (N₁.row c) (N₁.onto c (P.inDomain hc)) k⟩
        let R₀ := metricRowRightInverse (N₁.metric c) (N₁.row c)
        let drift := (proj x-proj c) (R₀ ((N₁.row x-N₁.row c) k))
        let row := fun v : Vg ↦ (rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ)
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let hom := fun v : Vg ↦ (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x v : ℂ) +
          Complex.I*(homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x v : ℂ)
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ f) x
        (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row v =
          2*carrier x*P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ +
            carrier x*row drift - 2*hom drift

theorem exists_priced_registered_harmonic_residual_with_section_and_fields_uniform
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    let ids := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame)).choose
    RegisteredHarmonicProfilesAt (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame) floor cap ids := by
  classical
  intro ids
  unfold RegisteredHarmonicProfilesAt
  obtain ⟨fee,nonneg,buy⟩ := (exists_physical_double_rows_uniform_rectangle
    (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame)).choose_spec floor cap lower upper
  refine ⟨fee,nonneg,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P j std c hc t ε pos sel paid he sF nonzero κ _ A₀ B₀ C₀ pa pb pc
    ka kb kc ia ib ic sa sb sc source ss cs sub χ hχ cχ kχ buffer l harmonic hp grade d hd φ wave regφ Z ℓ Δ cG G₀ R₀ R_B F₀ E₀ ord
    Ω field addr ξ β sym label rows carrier G str physical tests pair W gap rank metric geo
  obtain ⟨input,reading,_,_⟩ := P.pure_quartic_schwartz_source j c hc t he ka kb kc ia ib ic sa sb sc
    source ss cs sub l harmonic grade d hd
  obtain ⟨A,B,left,prices⟩ := buy P j c hc t pos sel paid input
  obtain ⟨r,s,actual⟩ := P.quartic_full_kernel_source c he ka kb kc ia ib ic sa sb sc
    source ss cs sub l harmonic grade d hd
  let K := (N₁.row c).ker
  let H := P.ordinaryKernelAction j c t 2 A B
  let re := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
  let im := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
  let er := r-SchwartzMap.postcompCLM re H
  let ei := s-SchwartzMap.postcompCLM im H
  have readings (i : Fin 2) (y : Model) :
      H y (tests i) = (r y (tests i) : ℂ)+Complex.I*(s y (tests i) : ℂ) := by
    have col := registeredProfileColumns_read N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr) (fun k ↦ (physical.2.1 k).1)
    have h := (left i y).trans (reading i y)
    have data := actual y (tests i)
    change P.registeredProfileAction j c t 2 A B y (tests i) = _
    simp only [MaterialHaarRoom.registeredProfileAction, SchwartzMap.add_apply, ContinuousLinearMap.add_apply,
      registeredProfileRow_read, ContinuousLinearMap.comp_apply, (show ∀ v : ℂ, Complex.conjCLE v = conj v from fun _ ↦ rfl),
      fun k ↦ (col k i).1, fun k ↦ (col k i).2]
    rw [h,data.1,data.2]
    push_cast
    ring
  obtain ⟨T₀,hit,_⟩ := P.pure_draw_complementary_section j c hc t rank
  let T := mixedStressRangeSection N₁.stress (N₁.row c) ξ
  have compatible (f : StrongDual ℝ (N₁.row c).ker) (h : ∀ i, f (tests i) = 0) :
      f ∈ sym.range := ⟨T₀ f,(hit f).mp h⟩
  have sectionT (f : StrongDual ℝ (N₁.row c).ker) : (∀ i, f (tests i) = 0) ↔ sym (T f) = f := by
    constructor
    · exact fun h ↦ apply_mixedStressRangeSection N₁.stress (N₁.row c) ξ f (compatible f h)
    · intro h i
      rw [← h]
      exact (physical.2.1 i).2 (T f)
  have eR (y : Model) (i : Fin 2) : er y (tests i) = 0 := by
    change r y (tests i) - (H y (tests i)).re = 0
    simp [readings]
  have eI (y : Model) (i : Fin 2) : ei y (tests i) = 0 := by
    change s y (tests i) - (H y (tests i)).im = 0
    simp [readings]
  let a := (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T ei
  let b := (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T er
  let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
    (F := StrongDual ℝ Model) (σ₁₂ := RingHom.id ℝ) T
  have estimates := mixedStressPencil_schwartz_section_estimates N₁.stress (N₁.row c) ξ T
    (apply_mixedStressRangeSection N₁.stress (N₁.row c) ξ) (price := price) le_rfl
    (m := 2) (by norm_num) er ei (fun y ↦ compatible (er y) (eR y)) (fun y ↦ compatible (ei y) (eI y))
  have back (y : Model) : (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y :=
    estimates.1 y
  have solve (y : Model) (test : (N₁.row c).ker) :
      let z := c+d • y
      let v := metricKernelProjection (N₁.metric z) (N₁.row z) test.val
      H y test + Complex.I*2*((sym (a y) test : ℂ)+Complex.I*(sym (b y) test : ℂ)) =
        ((rows.1 z v : ℂ)+Complex.I*(rows.2 z v : ℂ))/2 := by
    intro z v
    have br := DFunLike.congr_fun (back y).1 test
    have bi := DFunLike.congr_fun (back y).2 test
    change (-2:ℝ)*(sym (b y) test) = r y test - (H y test).re at br
    change (2:ℝ)*(sym (a y) test) = s y test - (H y test).im at bi
    have rr : r y test = rows.1 z v/2 := (actual y test).1
    have ii : s y test = rows.2 z v/2 := (actual y test).2
    apply Complex.ext <;> simp [Complex.div_re,Complex.div_im] <;> linarith only [br,bi,rr,ii]
  obtain ⟨U,V,sU,sV,kU,kV,germs,read⟩ :=
    P.place_registered_harmonic_profiles j c hc t he sF nonzero ka kb kc ia ib ic sa sb sc
      source ss cs sub χ hχ cχ kχ buffer l harmonic hp grade d hd φ wave regφ A B a b metric geo
  refine ⟨A,B,a,b,U,V,⟨input,reading,prices⟩,⟨T,r,s,sectionT,actual,rfl,rfl,rfl,back,estimates.2⟩,
    sU,sV,kU,kV,germs,?_⟩
  intro y u w center x hx posWave scale affine v proj k q R₀ drift row cov hom strain
  have px : N₁.metric x = N₁.metric c := metric x hx
  have delta : proj x q.val-k = drift := by
    change metricKernelProjection (N₁.metric x) (N₁.row x)
      (metricKernelProjection (N₁.metric c) (N₁.row c)
        (metricKernelProjection (N₁.metric x) (N₁.row x) v)) -
      metricKernelProjection (N₁.metric x) (N₁.row x) v =
      (metricKernelProjection (N₁.metric x) (N₁.row x)-metricKernelProjection (N₁.metric c) (N₁.row c))
        (metricRowRightInverse (N₁.metric c) (N₁.row c)
          ((N₁.row x-N₁.row c) (metricKernelProjection (N₁.metric x) (N₁.row x) v)))
    rw [px]
    exact ordinary_reprojected_kernel_drift (N₁.metric c) (N₁.positive c (P.inDomain hc))
      (N₁.row x) (N₁.row c) (N₁.onto x (P.inDomain hx.1)) (N₁.onto c (P.inDomain hc)) v
  have hr : row (proj x q.val) - row k = row drift := by
    rw [←delta]; simp only [row,map_sub,Complex.ofReal_sub]; ring
  have hh : hom (proj x q.val) - hom k = hom drift := by
    rw [←delta]; simp only [hom,map_sub,Complex.ofReal_sub]; ring
  have mask : (χ x : ℂ)*row (proj x q.val) = row (proj x q.val) := by
    by_cases src : x ∈ tsupport source
    · rw [(buffer x src).eq_of_nhds]; simp
    · have zero : source x = 0 := image_eq_zero_of_notMem_tsupport src
      simp [row,rows,quarticFoldedSourceRows,zero]
  have kern := P.ordinary_double_kernel_strain_error std j c y hc t q d hd A B a b χ
    l φ (fun _ ↦ d^2) center rfl affine (hχ.differentiable (by simp) x)
  have phase : materialIntegerPhase (Finsupp.single l (2:ℤ)) φ (fun _ ↦ d^2) = carrier := by
    rw [scale]
    exact (registered_harmonic_phase l harmonic hp φ wave posWave).symm
  rw [phase] at kern
  change hom (proj x q.val)-carrier x*(χ x : ℂ)*(P.ordinaryKernelAction j c t 2 A B y q+
      Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ))) =
    carrier x * P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ at kern
  have solved : P.ordinaryKernelAction j c t 2 A B y q + Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) =
      row (proj x q.val)/2 := solve y q
  rw [solved] at kern
  have masked : carrier x*(χ x : ℂ)*(row (proj x q.val)/2) = carrier x*row (proj x q.val)/2 := by
    calc
      _ = carrier x*((χ x : ℂ)*row (proj x q.val))/2 := by ring
      _ = _ := by rw [mask]
  rw [masked] at kern
  have actual : (strain U : ℂ) + Complex.I*(strain V : ℂ) = carrier x*(row v-row k)+2*hom k := by
    have h := read x hx u w
    change (strain U : ℂ) + Complex.I*(strain V : ℂ) =
      carrier x*((((rows.1 x v-rows.1 x k : ℝ) : ℂ))+Complex.I*((rows.2 x v-rows.2 x k : ℝ) : ℂ))+2*hom k at h
    rw [h]
    dsimp only [row]; push_cast; ring
  rw [actual]
  linear_combination (norm := ring_nf) 2*kern + carrier x*hr - 2*hh

theorem exists_priced_registered_harmonic_residual_with_section_and_fields
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ),
      RegisteredHarmonicProfilesAt (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame) floor cap ids := by
  exact ⟨(exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame)).choose,
    exists_priced_registered_harmonic_residual_with_section_and_fields_uniform (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame) floor cap lower upper⟩

theorem exists_priced_registered_harmonic_residual_with_section
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ fee k l) ∧
    ∀ {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ chart.target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ chart.target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ chart.target))
    (source : Model → ℝ) (ss : ContDiff ℝ ∞ source) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ P.window ∩ chart.target)
    (χ : Model → ℝ) (regularχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ)
    (insideχ : tsupport χ ⊆ P.window ∩ chart.target)
    (hnear : ∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1)
    (l : κ) (harmonic : ℤ) (hp : 0 < harmonic) (grade : Fin 3)
    (d : ℝ) (hd : 0 < d) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ chart.target))
    {Z : Set Model} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ},
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l harmonic
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : Model → M)
    let str := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
      (U V : M → Target),
      (∃ input : Fin 2 → SchwartzMap Model ℂ,
        (∀ i y, let x := c+d • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (input i)) ∧
      (∃ (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ Model)
          (r s : SchwartzMap Model (StrongDual ℝ (N₁.row c).ker)),
        (∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+d • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H) ∧
        T = mixedStressRangeSection N₁.stress (N₁.row c) ξ ∧
        let er := r-SchwartzMap.postcompCLM re H
        let ei := s-SchwartzMap.postcompCLM im H
        let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
          (F := StrongDual ℝ Model) (σ₁₂ := RingHom.id ℝ) T
        (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
        ∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      ∀ (y u w center : Model), let x := c+d • y
        x ∈ Ω → 0 < wave l → d = registeredHarmonicScale (wave l) harmonic → (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) →
        let v := N₁.stress.symm (symmetricSquareProduct Model u w)
        let proj := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z)
        let k := proj x v
        let q : (N₁.row c).ker := ⟨proj c k,metricKernelProjection_mem (N₁.metric c)
          (N₁.positive c (P.inDomain hc)) (N₁.row c) (N₁.onto c (P.inDomain hc)) k⟩
        let R₀ := metricRowRightInverse (N₁.metric c) (N₁.row c)
        let drift := (proj x-proj c) (R₀ ((N₁.row x-N₁.row c) k))
        let row := fun v : Vg ↦ (rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ)
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let hom := fun v : Vg ↦ (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x v : ℂ) +
          Complex.I*(homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x v : ℂ)
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ f) x
        (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row v =
          2*carrier x*P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ +
            carrier x*row drift - 2*hom drift := by
  obtain ⟨ids,fee,nonneg,buy⟩ := exists_priced_registered_harmonic_residual_with_section_and_fields
    (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame) floor cap lower upper
  refine ⟨ids,fee,nonneg,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P j std c hc t ε pos sel paid he sF nonzero κ _ A₀ B₀ C₀ pa pb pc
    ka kb kc ia ib ic sa sb sc source ss cs sub χ hχ cχ kχ buffer l harmonic hp grade d hd φ wave regφ Z ℓ Δ cG G₀ R₀ R_B F₀ E₀ ord
    Ω field addr ξ β sym label rows carrier G str physical tests pair W gap rank metric geo
  obtain ⟨A,B,a,b,U,V,raw,sectionData,sU,sV,kU,kV,_,actual⟩ :=
    buy P j std c hc t pos sel paid he sF nonzero ka kb kc ia ib ic sa sb sc
      source ss cs sub χ hχ cχ kχ buffer l harmonic hp grade d hd φ wave regφ rank metric geo
  exact ⟨A,B,a,b,U,V,raw,sectionData,sU,sV,kU,kV,actual⟩

#print axioms exists_priced_registered_harmonic_residual_with_section

/-- Select the two physical columns with their seminorm estimates before
placing the return. The finite input indices and constants precede the
choice of the sheet, center, radius, test directions and source mask. -/
theorem exists_priced_registered_harmonic_residual
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ fee k l) ∧
    ∀ {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ chart.target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ chart.target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ chart.target))
    (source : Model → ℝ) (ss : ContDiff ℝ ∞ source) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ P.window ∩ chart.target)
    (χ : Model → ℝ) (regularχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ)
    (insideχ : tsupport χ ⊆ P.window ∩ chart.target)
    (hnear : ∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1)
    (l : κ) (harmonic : ℤ) (hp : 0 < harmonic) (grade : Fin 3)
    (d : ℝ) (hd : 0 < d) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ chart.target))
    {Z : Set Model} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ},
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l harmonic
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : Model → M)
    let str := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
      (U V : M → Target),
      (∃ input : Fin 2 → SchwartzMap Model ℂ,
        (∀ i y, let x := c+d • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (input i)) ∧
      (∃ (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ Model)
          (r s : SchwartzMap Model (StrongDual ℝ (N₁.row c).ker)),
        (∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+d • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H)) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      ∀ (y u w center : Model), let x := c+d • y
        x ∈ Ω → 0 < wave l → d = registeredHarmonicScale (wave l) harmonic → (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) →
        let v := N₁.stress.symm (symmetricSquareProduct Model u w)
        let proj := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z)
        let k := proj x v
        let q : (N₁.row c).ker := ⟨proj c k,metricKernelProjection_mem (N₁.metric c)
          (N₁.positive c (P.inDomain hc)) (N₁.row c) (N₁.onto c (P.inDomain hc)) k⟩
        let R₀ := metricRowRightInverse (N₁.metric c) (N₁.row c)
        let drift := (proj x-proj c) (R₀ ((N₁.row x-N₁.row c) k))
        let row := fun v : Vg ↦ (rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ)
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let hom := fun v : Vg ↦ (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x v : ℂ) +
          Complex.I*(homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x v : ℂ)
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ f) x
        (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row v =
          2*carrier x*P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ +
            carrier x*row drift - 2*hom drift := by
  classical
  obtain ⟨ids,fee,nonneg,buy⟩ := exists_priced_registered_harmonic_residual_with_section
    (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame) floor cap lower upper
  refine ⟨ids,fee,nonneg,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P j std c hc t ε pos sel paid he sF nonzero κ _ A₀ B₀ C₀ pa pb pc
    ka kb kc ia ib ic sa sb sc source ss cs sub χ hχ cχ kχ buffer l harmonic hp grade d hd φ wave regφ Z ℓ Δ cG G₀ R₀ R_B F₀ E₀ ord
    Ω field addr ξ β sym label rows carrier G str physical tests pair W gap rank metric geo
  obtain ⟨A,B,a,b,U,V,priced,⟨T,r,s,sectionT,actual,ha,hb,_⟩,result⟩ :=
    buy P j std c hc t pos sel paid he sF nonzero ka kb kc ia ib ic sa sb sc
      source ss cs sub χ hχ cχ kχ buffer l harmonic hp grade d hd φ wave regφ rank metric geo
  exact ⟨A,B,a,b,U,V,priced,⟨T,r,s,sectionT,actual,ha,hb⟩,result⟩

#print axioms exists_priced_registered_harmonic_residual

/-- Undo the nonzero observed character in the strain defect. This is
linear on all tests in the frozen kernel, with the cutoff still present. -/
private def registeredProfileLinear {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (p : ℂ) (mask : ℝ) (u v : StrongDual ℝ L) (f : L →L[ℝ] ℂ) (r s : StrongDual ℝ L) :
    L →ₗ[ℝ] ℂ where
  toFun q := p⁻¹ * ((u q : ℂ) + Complex.I * (v q : ℂ) -
    p * (mask : ℂ) * (f q + Complex.I * 2 * ((r q : ℂ) + Complex.I * (s q : ℂ))))
  map_add' := by
    intro x y
    simp only [map_add,Complex.ofReal_add]
    ring
  map_smul' := by
    intro a x
    simp only [map_smul,RingHom.id_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
    ring

/-- The observed remainder, as a function of a frozen kernel test, is
the restriction of a linear family throughout the affine phase window. -/
theorem MaterialHaarRoom.registered_remainder_linear
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (d : ℝ) (hd : 0 < d) (A B : SchwartzMap Model ℂ)
    (a b : SchwartzMap Model (StrongDual ℝ Model)) (χ : Model → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {κ : Type*} [DecidableEq κ] (l : κ) (φ : κ → Model → ℝ)
    (center : Model) (U : Set Model) :
    let field := P.original j
    let pt := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency pt
    (∀ y ∈ U, φ l =ᶠ[𝓝 (c+d • y)] fun z ↦ ξ (z-center)) →
    ∃ rem : Model → (N₁.row c).ker →ₗ[ℝ] ℂ, ∀ y ∈ U, ∀ q,
      rem y q = P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ := by
  intro field pt ξ affine
  let wave := fun _ : κ ↦ d^2
  let carrier := materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ wave
  let β := field.angular.right pt
  let cov := ordinaryReturnCovectors c d β carrier A B a b
  let G := F₁ ∘ (chart.symm : Model → M)
  let x := fun y ↦ c+d • y
  let proj := fun y ↦ (metricKernelProjection (N₁.metric (x y)) (N₁.row (x y))).comp
    (N₁.row c).ker.subtypeL
  let hom := fun (V : Model → Model) y ↦
    (homogeneousStress N₁.stress G (fun z ↦ χ z • V z) (x y)).comp (proj y)
  let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
  let rem := fun y ↦ registeredProfileLinear (carrier (x y)) (χ (x y))
    (hom (fun z ↦ (cov z).1) y) (hom (fun z ↦ (cov z).2) y)
    (P.ordinaryKernelAction j c t 2 A B y) (sym (a y)) (sym (b y))
  refine ⟨rem,?_⟩
  intro y hy q
  have nz : carrier (x y) ≠ 0 := norm_ne_zero_iff.mp
    ((materialIntegerPhase_unit (Finsupp.single l (2:ℤ)) φ wave (x y)).trans_ne one_ne_zero)
  have eq := P.ordinary_double_kernel_strain_error std j c y hc t q d hd A B a b χ
    l φ wave center rfl (affine y hy) (hχ.differentiable (by simp) (x y))
  exact (congrArg (fun z : ℂ ↦ (carrier (x y))⁻¹ * z) eq).trans
    (inv_mul_cancel_left₀ nz _)

/-- Fixed kernel tests suffice for the real moving projection in the
placed residual. Both projection differences in its drift are charged. -/
theorem MaterialHaarRoom.registered_remainder_moving_tests
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (d : {s : ℝ // 0 < s}) (A B : SchwartzMap Model ℂ)
    (a b : SchwartzMap Model (StrongDual ℝ Model)) (χ : Model → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {κ : Type*} [DecidableEq κ] (l : κ) (φ : κ → Model → ℝ)
    (center : Model) {J : ℕ} {U Z : Set Model} (op : IsOpen U) (sub : Z ⊆ U)
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (fee : I → ℝ) (C Δ : ℝ)
    (fixed : ∀ i, ForcingJet J d U Z
      (fun y ↦ P.ordinaryDoubleKernelRemainder j c y t (basis i) d A B a b χ) (fee i)) :
    let field := P.original j
    let pt := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let x := fun y ↦ c+(d:ℝ) • y
    let met := fun y ↦ N₁.metric (x y)
    let row := fun y ↦ N₁.row (x y)
    let proj := fun y ↦ metricKernelProjection (met y) (row y)
    let p₀ := metricKernelProjection (N₁.metric c) (N₁.row c)
    let back := p₀.codRestrict (N₁.row c).ker
      (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
        (N₁.row c) (N₁.onto c (P.inDomain hc)))
    let R₀ := metricRowRightInverse (N₁.metric c) (N₁.row c)
    let read := fun i ↦ Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    let price := ∑ i, (2:ℝ)^J * (‖read i‖ * (‖back‖ * C)) * fee i
    let drift := ((2:ℝ)^J*Δ)^2 * ((2:ℝ)^J*C)
    (∀ y ∈ U, φ l =ᶠ[𝓝 (x y)] fun z ↦ ξ (z-center)) → MapsTo x U N₁.domain →
    ForcingJet J d U Z proj C → ForcingJet J d U Z (fun y ↦ proj y-p₀) Δ →
    0 ≤ price ∧ 0 ≤ drift ∧
    (∀ v, ForcingJet J d U Z (fun y ↦ P.ordinaryDoubleKernelRemainder j c y t
      (back (proj y v)) d A B a b χ) (price * ‖v‖)) ∧
    (∀ v, ForcingJet J d U Z
      (fun y ↦ (proj y-p₀) (R₀ ((row y-N₁.row c) (proj y v)))) (drift*‖v‖)) := by
  intro field pt ξ x met row proj p₀ back R₀ read price drift affine inside bound diff
  obtain ⟨rem,equal⟩ := P.registered_remainder_linear std j c hc t d d.property A B a b χ hχ
    l φ center U affine
  obtain ⟨pos,nn,kernel,drifting⟩ := ForcingJet.double_return_moving_tests op sub met
    (N₁.metric c) row (N₁.row c) (fun y hy ↦ N₁.positive (x y) (inside hy))
    (fun y hy ↦ N₁.onto (x y) (inside hy)) back basis rem fee C Δ
    (fun i ↦ ForcingJet.congr op sub (fixed i) (fun y hy ↦ equal y hy (basis i))) bound diff
  exact ⟨pos,nn,fun v ↦ ForcingJet.congr op sub (kernel v)
    (fun y hy ↦ (equal y hy (back (proj y v))).symm),drifting⟩

/-- Solve the next kernel equation on a general Schwartz source, with
the sampled sheet, frequency and center fixed. The input already carries
the sign of the previous error and receives no additional factor. -/
abbrev RegisteredFeedbackProfilesAt
    (floor cap : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) : Prop :=
    ∃ fee : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ fee k l) ∧
    ∀ {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap),
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    ∀ F : SchwartzMap Model ((N₁.row c).ker →L[ℝ] ℂ),
    let input := fun i => SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests i)) F
    let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
    let r := SchwartzMap.postcompCLM re F
    let s := SchwartzMap.postcompCLM im F
    let T := mixedStressRangeSection N₁.stress (N₁.row c) ξ
    ∃ (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model)),
      (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
        fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
          ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (input i)) ∧
      (∀ y q, P.ordinaryKernelAction j c t 2 A B y q +
        Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) = F y q) ∧
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r-SchwartzMap.postcompCLM re H
      let ei := s-SchwartzMap.postcompCLM im H
      let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ Model) (σ₁₂ := RingHom.id ℝ) T
      a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T ei ∧
      b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T er ∧
      (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
      ∀ k l : ℕ,
        SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
        SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er

theorem exists_priced_registered_feedback_profiles_uniform
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    let ids := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame)).choose
    RegisteredFeedbackProfilesAt (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame) floor cap ids := by
  classical
  intro ids
  unfold RegisteredFeedbackProfilesAt
  obtain ⟨fee,nonneg,buy⟩ := (exists_physical_double_rows_uniform_rectangle
    (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame)).choose_spec floor cap lower upper
  refine ⟨fee,nonneg,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P j c hc t ε pos sel paid field addr ξ β sym
    physical tests pair W gap rank F input re im r s T
  obtain ⟨A,B,left,prices⟩ := buy P j c hc t pos sel paid input
  let H := P.ordinaryKernelAction j c t 2 A B
  let er := r-SchwartzMap.postcompCLM re H
  let ei := s-SchwartzMap.postcompCLM im H
  have readings (i : Fin 2) (y : Model) : H y (tests i) = F y (tests i) := by
    have col := registeredProfileColumns_read N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr) (fun k ↦ (physical.2.1 k).1)
    change P.registeredProfileAction j c t 2 A B y (tests i) = _
    simp only [MaterialHaarRoom.registeredProfileAction, SchwartzMap.add_apply, ContinuousLinearMap.add_apply,
      registeredProfileRow_read, ContinuousLinearMap.comp_apply, (show ∀ v : ℂ, Complex.conjCLE v = conj v from fun _ ↦ rfl),
      fun k ↦ (col k i).1, fun k ↦ (col k i).2]
    exact left i y
  obtain ⟨T₀,hit,_⟩ := P.pure_draw_complementary_section j c hc t rank
  have compatible (f : StrongDual ℝ (N₁.row c).ker) (h : ∀ i, f (tests i) = 0) :
      f ∈ sym.range := ⟨T₀ f,(hit f).mp h⟩
  have eR (y : Model) (i : Fin 2) : er y (tests i) = 0 := by
    change (F y (tests i)).re - (H y (tests i)).re = 0
    rw [readings, sub_self]
  have eI (y : Model) (i : Fin 2) : ei y (tests i) = 0 := by
    change (F y (tests i)).im - (H y (tests i)).im = 0
    rw [readings, sub_self]
  let a := (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T ei
  let b := (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T er
  let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
    (F := StrongDual ℝ Model) (σ₁₂ := RingHom.id ℝ) T
  have estimates := mixedStressPencil_schwartz_section_estimates N₁.stress (N₁.row c) ξ T
    (apply_mixedStressRangeSection N₁.stress (N₁.row c) ξ) (price := price) le_rfl
    (m := 2) (by norm_num) er ei (fun y ↦ compatible (er y) (eR y)) (fun y ↦ compatible (ei y) (eI y))
  have back (y : Model) : (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y :=
    estimates.1 y
  refine ⟨A,B,a,b,prices,?_,?_⟩
  · intro y q
    have br := DFunLike.congr_fun (back y).1 q
    have bi := DFunLike.congr_fun (back y).2 q
    change (-2:ℝ)*(sym (b y) q) = (F y q).re - (H y q).re at br
    change (2:ℝ)*(sym (a y) q) = (F y q).im - (H y q).im at bi
    change H y q + Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) = F y q
    apply Complex.ext <;> simp <;> linarith only [br,bi]
  · exact ⟨rfl,rfl,back,estimates.2⟩

#print axioms exists_priced_registered_feedback_profiles_uniform

theorem exists_priced_registered_feedback_profiles
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ),
      RegisteredFeedbackProfilesAt (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame) floor cap ids := by
  exact ⟨(exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame)).choose,
    exists_priced_registered_feedback_profiles_uniform (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame) floor cap lower upper⟩

#print axioms exists_priced_registered_feedback_profiles

/-- The positive-frequency vacuum decays at one quarter in the
whitened coordinate. The negative-frequency branch is not used. -/
def registeredVacuum : SchwartzMap Model ℂ :=
  let vacuum:SchwartzMap Model ℝ := polynomialGaussian (fun _:Model ↦ (1:ℝ))
    (fun x ↦ (1/4:ℝ)*‖x‖^2) (by fun_prop) (by fun_prop) (by norm_num : 0<(1/4:ℝ)) (fun _ ↦ le_rfl)
  vacuum.postcompCLM Complex.ofRealCLM

theorem registeredVacuum_apply (x : Model) :
    registeredVacuum (n:=n) x = (Real.exp (-‖x‖^2/4) : ℂ) := by
  change ((1*Real.exp (-((1/4:ℝ)*‖x‖^2)):ℝ):ℂ)=_
  rw [one_mul,show -((1/4:ℝ)*‖x‖^2) = -‖x‖^2/4 by ring]

set_option maxHeartbeats 3500000 in
theorem registeredVacuum_row (m : ℝ) (a : Fin n → ℂ) :
    physicalSchwartzRow m a false (registeredVacuum (n:=n)) = 0 := by
  have down (i : Fin n) :
      SchwartzMap.smulLeftCLM ℂ (fun x : Model ↦ (x i:ℂ)/2) (registeredVacuum (n:=n)) +
      ∂_{EuclideanSpace.single i (1:ℝ)} (registeredVacuum (n:=n)) = 0 := by
    ext x : 1
    have hg:(fun y:Model ↦ (y i:ℂ)/2).HasTemperateGrowth := by
      simp only [div_eq_mul_inv]
      exact (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth.mul (.const _)
    let v:=EuclideanSpace.single i (1:ℝ)
    let scalar:=fun y:Model ↦ (Real.exp (-‖y‖^2/4):ℂ)
    have gDeriv:fderiv ℝ scalar x v=(-(x i:ℂ)/2)*scalar x := by
      let t:=fun y:Model ↦ ((-(1/4:ℝ))*‖y‖^2)
      have dg:=((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1/4:ℝ))).exp
      have composed:=Complex.ofRealCLM.hasFDerivAt.comp x dg
      have represented:scalar=Complex.ofRealCLM ∘ (fun y:Model ↦ Real.exp (t y)) := by
        funext y; change (Real.exp (-‖y‖^2/4):ℂ)=(Real.exp ((-(1/4:ℝ))*‖y‖^2):ℂ)
        rw [show -‖y‖^2/4=(-(1/4:ℝ))*‖y‖^2 by ring]
      rw [represented,composed.fderiv]
      simp [t,v,ContinuousLinearMap.comp_apply,EuclideanSpace.inner_single_right]
      <;> push_cast <;> ring
    have repr : (registeredVacuum (n:=n) : Model → ℂ) = scalar := funext registeredVacuum_apply
    rw [SchwartzMap.add_apply,SchwartzMap.smulLeftCLM_apply_apply hg,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change (x i:ℂ)/2 * registeredVacuum (n:=n) x + fderiv ℝ (registeredVacuum (n:=n) : Model → ℂ) x v = 0
    rw [repr,gDeriv]
    ring
  simp only [physicalSchwartzRow,ite_false,Bool.false_eq_true,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply]
  have vanishes : (∑ i : Fin n, a i • (SchwartzMap.smulLeftCLM ℂ (fun x : Model ↦ (x i:ℂ)/2)
      (registeredVacuum (n:=n)) + ∂_{EuclideanSpace.single i (1:ℝ)} (registeredVacuum (n:=n)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [down,smul_zero]
  exact congrArg ((Real.sqrt (2*m):ℂ) • ·) vanishes |>.trans (smul_zero _)

#print axioms registeredVacuum_row

set_option maxHeartbeats 8000000 in
/-- A prescribed nonzero homogeneous leading profile, including its
complementary columns. The same range section as the iterated inverse
pays for those columns. No small divisor is charged for this first step. -/
theorem MaterialHaarRoom.registered_primary_profile
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (scale : ℂ) :
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let raw := field.angular.hessian addr
    let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let B := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    Module.finrank ℝ sym.ker = 2 →
    let F : SchwartzMap Model ((N₁.row c).ker →L[ℝ] ℂ) := 0
    let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
    let r := SchwartzMap.postcompCLM re F
    let s := SchwartzMap.postcompCLM im F
    let T := mixedStressRangeSection N₁.stress (N₁.row c) ξ
    ∃ (A : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model)),
      (∀ y, A y = scale * (physicalSchwartzChirp 2 0 B y *
        (Real.exp (-Q y y) : ℂ))) ∧
      (∀ y q, P.ordinaryKernelAction j c t 2 A 0 y q +
        Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) = F y q) ∧
      let H := P.ordinaryKernelAction j c t 2 A 0
      let er := r-SchwartzMap.postcompCLM re H
      let ei := s-SchwartzMap.postcompCLM im H
      let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ Model) (σ₁₂ := RingHom.id ℝ) T
      a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T ei ∧
      b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T er ∧
      (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
      ∀ k l : ℕ,
        SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
        SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er := by
  classical
  intro field addr ξ β sym physical tests pair raw Q B rank F re im r s T
  obtain ⟨e,read,energy,_,mass⟩ := physical_packet_whitening raw physical.2.2.1
    physical.2.2.2.2.1 2 (by norm_num)
  let S := CFC.sqrt (raw.map Complex.im)
  let W := S.map Complex.ofRealHom * pair.1
  let f := scale • (registeredVacuum (n:=n))
  let transport := physicalSchwartzTransport 2 0 B e (0:Model)
  let A := transport f
  have value (y : Model) : A y = scale * (physicalSchwartzChirp 2 0 B y *
      (Real.exp (-Q y y) : ℂ)) := by
    have mass' : Real.exp (-‖e y‖^2/4) = Real.exp (-Q y y) := by
      rw [mass]
      norm_num [Q]
    rw [show A = transport f from rfl]
    simp only [transport,physicalSchwartzTransport_apply,sub_zero,f,SchwartzMap.smul_apply,
      smul_eq_mul,registeredVacuum_apply,mass']
    ring
  have left (i : Fin 2) (y : Model) :
      physicalOrdinaryStressRow 2 (pair.1.col i) (pair.2.col i) A y = 0 := by
    have first := (physical_ordinary_whitened_rows raw physical.2.2.1 pair.1 pair.2
      physical.2.2.2.1 2 e S read energy i f y).1
    have down : physicalSchwartzRow 2 (W.col i) false f = 0 := by
      rw [show f = scale • (registeredVacuum (n:=n)) from rfl,map_smul,registeredVacuum_row,smul_zero]
    change transport (physicalSchwartzRow 2 (W.col i) false f) y =
      physicalOrdinaryStressRow 2 (pair.1.col i) (pair.2.col i) A y at first
    rw [← first,down,map_zero] <;> rfl
  let H := P.ordinaryKernelAction j c t 2 A 0
  let er := r-SchwartzMap.postcompCLM re H
  let ei := s-SchwartzMap.postcompCLM im H
  have readings (i : Fin 2) (y : Model) : H y (tests i) = F y (tests i) := by
    have col := registeredProfileColumns_read N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr) (fun k ↦ (physical.2.1 k).1)
    change P.registeredProfileAction j c t 2 A 0 y (tests i) = _
    simp only [MaterialHaarRoom.registeredProfileAction, SchwartzMap.add_apply, ContinuousLinearMap.add_apply,
      registeredProfileRow_read, ContinuousLinearMap.comp_apply, (show ∀ v : ℂ, Complex.conjCLE v = conj v from fun _ ↦ rfl),
      fun k ↦ (col k i).1, fun k ↦ (col k i).2]
    have zero (x z : Fin n → ℂ) : physicalOrdinaryStressRow 2 x z 0 y = 0 := by
      unfold physicalOrdinaryStressRow
      rw [show ((0 : SchwartzMap Model ℂ) : Model → ℂ) = fun _ => 0 from rfl]
      simp
    rw [zero,add_zero]
    exact left i y
  obtain ⟨T₀,hit,_⟩ := P.pure_draw_complementary_section j c hc t rank
  have compatible (f : StrongDual ℝ (N₁.row c).ker) (h : ∀ i, f (tests i) = 0) :
      f ∈ sym.range := ⟨T₀ f,(hit f).mp h⟩
  have eR (y : Model) (i : Fin 2) : er y (tests i) = 0 := by
    change (F y (tests i)).re - (H y (tests i)).re = 0
    rw [readings, sub_self]
  have eI (y : Model) (i : Fin 2) : ei y (tests i) = 0 := by
    change (F y (tests i)).im - (H y (tests i)).im = 0
    rw [readings, sub_self]
  let a := (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T ei
  let b := (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T er
  let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
    (F := StrongDual ℝ Model) (σ₁₂ := RingHom.id ℝ) T
  have estimates := mixedStressPencil_schwartz_section_estimates N₁.stress (N₁.row c) ξ T
    (apply_mixedStressRangeSection N₁.stress (N₁.row c) ξ) (price := price) le_rfl
    (m := 2) (by norm_num) er ei (fun y ↦ compatible (er y) (eR y)) (fun y ↦ compatible (ei y) (eI y))
  have back (y : Model) : (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y :=
    estimates.1 y
  refine ⟨A,a,b,value,?_,?_⟩
  · intro y q
    have br := DFunLike.congr_fun (back y).1 q
    have bi := DFunLike.congr_fun (back y).2 q
    change (-2:ℝ)*(sym (b y) q) = (F y q).re - (H y q).re at br
    change (2:ℝ)*(sym (a y) q) = (F y q).im - (H y q).im at bi
    change H y q + Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) = F y q
    apply Complex.ext <;> simp <;> linarith only [br,bi]
  · exact ⟨rfl,rfl,back,estimates.2⟩

#print axioms MaterialHaarRoom.registered_primary_profile

/-- One transport radius for the positive frequency vacuum at every
center and draw of the elected Gaussian family. -/
def registeredVacuumRadius (floor cap : ℝ) : ℝ :=
  max 2 (max cap (max (Real.sqrt (2*2*cap)) (Real.sqrt (2*2*floor))⁻¹))

theorem registeredVacuumRadius_one (floor cap : ℝ) : 1 ≤ registeredVacuumRadius floor cap :=
  (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)

/-- The input is fixed. No cutoff radius, mesh, spectral gap or center
enters this price, even at arbitrarily large spatial weights. -/
def registeredVacuumPrice (n : ℕ) (floor cap : ℝ) (k l : ℕ) : ℝ :=
  let buy := physicalSchwartzTransport_uniform_prices (X:=CriticalEmbedding.E n)
    (registeredVacuumRadius floor cap) (registeredVacuumRadius_one floor cap) k l
  buy.choose_spec.choose * ((Finset.Iic (buy.choose+k,l)).sup
    (schwartzSeminormFamily ℝ (CriticalEmbedding.E n) ℂ)) (registeredVacuum (n:=n))

theorem registeredVacuumPrice_nonneg (n : ℕ) (floor cap : ℝ) (k l : ℕ) :
    0 ≤ registeredVacuumPrice n floor cap k l := by
  let buy := physicalSchwartzTransport_uniform_prices (X:=CriticalEmbedding.E n)
    (registeredVacuumRadius floor cap) (registeredVacuumRadius_one floor cap) k l
  exact mul_nonneg buy.choose_spec.choose_spec.1 (apply_nonneg _ _)

set_option maxHeartbeats 3500000 in
/-- The whitening identity gives both operator bounds directly. The
scale is complex and need not be bounded away from zero. -/
theorem registered_vacuum_transport_price {floor cap : ℝ} (lower : 0 < floor)
    (Q B : Model →L[ℝ] Model →L[ℝ] ℝ)
    (lo : ∀ x, floor*‖x‖^2 ≤ Q x x) (hq : ‖Q‖ ≤ cap) (hb : ‖B‖ ≤ cap)
    (e : Model ≃L[ℝ] Model) (energy : ∀ x, ‖e x‖^2 = (2*2)*Q x x)
    (scale : ℂ) (A : SchwartzMap Model ℂ)
    (value : ∀ y, A y = scale * (physicalSchwartzChirp 2 0 B y * (Real.exp (-Q y y) : ℂ))) :
    ∀ k l, SchwartzMap.seminorm ℂ k l A ≤ ‖scale‖ * registeredVacuumPrice n floor cap k l := by
  let R := registeredVacuumRadius floor cap
  have big : 2 ≤ R := le_max_left _ _
  have room : max (Real.sqrt (2*2*cap)) (Real.sqrt (2*2*floor))⁻¹ ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have upper := (norm_nonneg Q).trans hq
  have data : ‖((2:ℝ),(0:StrongDual ℝ Model),B,(0:Model))‖ ≤ R := by
    have bound : ‖B‖ ≤ R := hb.trans ((le_max_left _ _).trans (le_max_right _ _))
    have nn : 0 ≤ R := zero_le_one.trans (registeredVacuumRadius_one floor cap)
    simp only [Prod.norm_def,norm_zero,Real.norm_eq_abs,
      abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),max_le_iff]
    exact ⟨big,nn,bound,nn⟩
  have fwd : ‖e.toContinuousLinearMap‖ ≤ R := by
    apply le_trans _ ((le_max_left _ _).trans room)
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    change ‖e x‖ ≤ _
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [energy,mul_pow,Real.sq_sqrt (by positivity),mul_assoc (2*2:ℝ) cap]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      Q x x ≤ ‖Q x x‖ := le_abs_self _
      _ ≤ ‖Q x‖*‖x‖ := (Q x).le_opNorm x
      _ ≤ (cap*‖x‖)*‖x‖ := mul_le_mul_of_nonneg_right ((Q.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hq (norm_nonneg x))) (norm_nonneg x)
      _ = _ := by ring
  have bwd : ‖e.symm.toContinuousLinearMap‖ ≤ R := by
    let r := Real.sqrt (2*2*floor)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    apply le_trans _ ((le_max_right _ _).trans room)
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le)
    intro x
    change ‖e.symm x‖ ≤ r⁻¹*‖x‖
    rw [inv_mul_eq_div,le_div_iff₀ hr]
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hr.le) (norm_nonneg _)).mp
    rw [mul_pow,show r^2 = 2*2*floor from Real.sq_sqrt (by positivity)]
    have mass := energy (e.symm x)
    rw [e.apply_symm_apply] at mass
    linarith only [mass,lo (e.symm x)]
  let tr := physicalSchwartzTransport 2 0 B e (0:Model)
  have rep : A = scale • tr (registeredVacuum (n:=n)) := by
    apply DFunLike.ext
    intro y
    have eq : -‖e y‖^2/4 = -Q y y := by rw [energy]; ring
    rw [value,SchwartzMap.smul_apply]
    simp only [tr,smul_eq_mul,physicalSchwartzTransport_apply,sub_zero,registeredVacuum_apply,eq]
  intro k l
  let buy := physicalSchwartzTransport_uniform_prices (X:=Model) R
    (registeredVacuumRadius_one floor cap) k l
  have bound : SchwartzMap.seminorm ℂ k l (tr (registeredVacuum (n:=n))) ≤
      registeredVacuumPrice n floor cap k l :=
    buy.choose_spec.choose_spec.2 2 0 B e 0 data fwd bwd (registeredVacuum (n:=n))
  rw [rep,map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left bound (norm_nonneg scale)

#print axioms registeredVacuumRadius_one
#print axioms registeredVacuumPrice_nonneg
#print axioms registered_vacuum_transport_price

set_option maxHeartbeats 4500000 in
/-- Read the actual initial profile from its defining formula. This
uses the paid Gaussian bounds at the chosen radius and no inverse solve. -/
theorem MaterialHaarRoom.registered_primary_vacuum
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {floor cap : ℝ} (lower : 0 < floor)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (scale : ℂ) (A : SchwartzMap Model ℂ) :
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let raw := field.angular.hessian addr
    let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let B := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    (∀ y, A y = scale * (physicalSchwartzChirp 2 0 B y * (Real.exp (-Q y y) : ℂ))) →
    ∀ k l, SchwartzMap.seminorm ℂ k l A ≤ ‖scale‖ * registeredVacuumPrice n floor cap k l := by
  intro field addr raw Q B value
  have data := field.angular.physical addr (field.inside c hc t)
  obtain ⟨e,_,energy,_,_⟩ := physical_packet_whitening raw data.2.2.1 data.2.2.2.2.1 2 (by norm_num)
  let mark := P.sheetPolynomial j 1 addr 0
  have eqB : mark.chirp = B := by simp [mark,MaterialHaarRoom.sheetPolynomial,B,raw,field,addr]
  have eqQ : mark.damping = Q := by simp [mark,MaterialHaarRoom.sheetPolynomial,Q,raw,field,addr]
  have mat := paid c hc j P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩ t 0
  have capQ : ‖mark.damping‖ ≤ cap := ((le_max_left _ _).trans (le_max_right _ _)).trans mat.2
  have capB : ‖mark.chirp‖ ≤ cap :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans mat.2
  exact registered_vacuum_transport_price lower Q B (by rw [← eqQ]; exact mat.1)
    (by rw [← eqQ]; exact capQ) (by rw [← eqB]; exact capB) e energy scale A value

#print axioms MaterialHaarRoom.registered_primary_vacuum

/-- This is the exact two-column input used at step zero. A sum over
the requested indices works also for the empty rectangle. -/
theorem registered_vacuum_rectangle {floor cap : ℝ} {scale : ℂ} {A B : SchwartzMap Model ℂ}
    (zero : B = 0)
    (paid : ∀ k l, SchwartzMap.seminorm ℂ k l A ≤ ‖scale‖ * registeredVacuumPrice n floor cap k l)
    (rect : Finset (ℕ × ℕ)) :
    let input : Fin 2 → SchwartzMap Model ℂ := ![A,B]
    (∑ i, (rect.sup (schwartzSeminormFamily ℂ Model ℂ)) (input i)) ≤
      ‖scale‖ * ∑ r ∈ rect, registeredVacuumPrice n floor cap r.1 r.2 := by
  intro input
  let p := schwartzSeminormFamily ℂ Model ℂ
  rw [Fin.sum_univ_two]
  change (rect.sup p) A + (rect.sup p) B ≤ _
  rw [zero,map_zero,add_zero]
  apply Seminorm.finset_sup_apply_le (p:=p) (s:=rect) (x:=A)
    (mul_nonneg (norm_nonneg scale) (Finset.sum_nonneg fun r _ =>
      registeredVacuumPrice_nonneg n floor cap r.1 r.2))
  intro r hr
  exact (paid r.1 r.2).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f:=fun i : ℕ × ℕ => registeredVacuumPrice n floor cap i.1 i.2)
    (fun i _ => registeredVacuumPrice_nonneg n floor cap i.1 i.2) hr) (norm_nonneg scale))

#print axioms registered_vacuum_rectangle

/-- Both the scalar cutoff and its differential vanish outside the
same closed support. This applies to the complementary columns as well. -/
theorem MaterialHaarRoom.registered_remainder_off
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c y : Model) (t : body (P.sheet j) (P.arity j))
    (q : (N₁.row c).ker) (d : ℝ) (A B : SchwartzMap Model ℂ)
    (a b : SchwartzMap Model (StrongDual ℝ Model)) (χ : Model → ℝ)
    (off : c+d • y ∉ tsupport χ) :
    P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ = 0 := by
  simp only [MaterialHaarRoom.ordinaryDoubleKernelRemainder,
    image_eq_zero_of_notMem_tsupport off, fderiv_of_notMem_tsupport ℝ off,
    mixedStressCovector_apply, ContinuousLinearMap.zero_apply, Complex.ofReal_zero,
    zero_mul,mul_zero,add_zero]

#print axioms MaterialHaarRoom.registered_remainder_off

#print axioms MaterialHaarRoom.registered_remainder_linear
#print axioms MaterialHaarRoom.registered_remainder_moving_tests

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
