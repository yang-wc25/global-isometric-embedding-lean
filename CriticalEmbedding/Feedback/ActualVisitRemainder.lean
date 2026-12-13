import CriticalEmbedding.Feedback.ActualVisitGram
import CriticalEmbedding.Feedback.ActualHermiteSymbols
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

section RegisteredCenterDrift

open Endpoint.PrimaryGaussianTransport IsManifold GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Metric Filter Installation.FirstJetClass
open scoped InnerProductSpace
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 96000000
set_option maxRecDepth 36000

/-- At the centre, the slow lift in the divided chart agrees exactly
with the tangential part of the first physical representative. -/
theorem registered_center_lift (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (o : L) (c : X)
    (imm : Injective (fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M)) c))
    (v : X) :
    registeredLeadingLift site o c v =
      freeGramRightInverse (fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M)) c)
        (site.σ • v) := by
  let A := fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M)) c
  let a := (site.scale:ℝ)
  have nz : a ≠ 0 := site.scale.property.ne'
  change site.slope • freeGramRightInverse (a⁻¹ • A) v =
    freeGramRightInverse A ((a*site.slope) • v)
  rw [map_smul,← registered_offset_lift_scale A imm a⁻¹ (inv_ne_zero nz) v,
    smul_smul,mul_comm a site.slope,mul_assoc,mul_inv_cancel₀ nz,mul_one]

#print axioms registered_center_lift

/-- At the centre the two fast derivative defects vanish. The two
connection terms have opposite signs and the fourth power of the
original width. -/
theorem registered_symbol_slow_center (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (ξ : StrongDual ℝ X)
    (freq : m.frequency = ξ) (c : X) (w : Pos) (β : Fin 2 → StrongDual ℝ X) :
    let r := registeredGroundCarrier m (fun _ => 1) 0 w c false
    let t := registeredGroundCarrier m (fun _ => 1) 0 w c true
    let K := fun k => homogeneousStress j G (fun _ => (InnerProductSpace.toDual ℝ X).symm (β k)) c
    let slow := registeredSymbolSlow j G ((w:ℝ)^2) ξ β
    slow r t c = (w:ℝ)^4 • K 1 ∧ slow t (-r) c = -((w:ℝ)^4 • K 0) := by
  intro r t K slow
  obtain ⟨sr,_,rc,tc,dr,dt⟩ := registered_ground_carrier m (fun _ => 1)
    contDiff_const (fun _ _ => rfl) 0 w c
  change r c = (w:ℝ)^2 at rc
  change t c = 0 at tc
  change fderiv ℝ r c = 0 at dr
  have dt' : fderiv ℝ t c = ξ := dt.trans freq
  have dn : fderiv ℝ (-r) c = 0 := by
    have eq : fderiv ℝ (-r) c = -fderiv ℝ r c :=
      (sr.differentiable (by simp) c).hasFDerivAt.neg.fderiv
    rw [eq,dr,neg_zero]
  have null (b : StrongDual ℝ X) : mixedStressCovector j 0 b = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [mixedStressCovector_apply,ContinuousLinearMap.zero_apply]
  constructor <;> simp only [slow,registeredSymbolSlow,Pi.neg_apply,rc,tc,dr,dt',dn,
    sub_self,zero_smul,smul_zero,zero_add,add_zero,sub_zero,neg_smul,add_neg_cancel,
    null,smul_neg,smul_smul,show (w:ℝ)^2*(w:ℝ)^2 = (w:ℝ)^4 by ring,K]

#print axioms registered_symbol_slow_center

private theorem registered_center_drift_single {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
    (N : NormalMeanChart S h site.reference (site.chart o) site.σ)
    (c : X) (δ : ℝ) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (r t χ : X → ℝ) (cov tail : X → X) (L₀ L₁ : X →L[ℝ] Y)
    (imm : Injective (fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M)) c))
    (plate : χ =ᶠ[𝓝 c] (fun _ => 1))
    (eq : (fun y => χ y • cov y - χ y • registeredSymbolCut δ β r t y) =ᶠ[𝓝 c] tail) :
    let G := site.reference ∘ ((site.chart o).symm : X → M)
    let lift := registeredLeadingLift site o c
    let slope := r c • L₀ (c-c) - t c • L₁ (c-c)
    let slot := registeredSlotTail N c δ ξ β r t χ (fun y => χ y • cov y) c
    lift (cov c - tail c) - slope - slot =
      -(lift (tail c) + registeredSymbolLift N c c (homogeneousStress N.stress G tail c +
        registeredSymbolSlow N.stress G δ ξ β r t c)) := by
  intro G lift slope slot
  have flat : χ c = 1 := plate.eq_of_nhds
  have dc : fderiv ℝ χ c = 0 :=
    plate.fderiv_eq.trans (hasFDerivAt_const (1:ℝ) c).fderiv
  have zeros : slope = 0 := by simp [slope]
  have off : cutoffStress N.stress χ (registeredSymbolCut δ β r t) c = 0 := by
    simp [cutoffStress,dc]
  have measured := homogeneousStress_congr_germ N.stress G eq
  have tan : freeGramRightInverse (fderiv ℝ G c) (site.σ • cov c) = lift (cov c) :=
    (registered_center_lift site o c imm (cov c)).symm
  have value : slot = lift (cov c) + registeredSymbolLift N c c
      (homogeneousStress N.stress G tail c + registeredSymbolSlow N.stress G δ ξ β r t c) := by
    change freeGramRightInverse (fderiv ℝ G c) (site.σ • (χ c • cov c)) +
      χ c • (registeredSymbolLift N c c (registeredSymbolFast N.stress ξ β r t c) -
        registeredSymbolLift N c c (registeredSymbolFast N.stress ξ β r t c)) +
      registeredSymbolLift N c c (homogeneousStress N.stress G
        (fun y => χ y • cov y - χ y • registeredSymbolCut δ β r t y) c +
        cutoffStress N.stress χ (registeredSymbolCut δ β r t) c +
        χ c • registeredSymbolSlow N.stress G δ ξ β r t c) = _
    simp only [measured,off,flat,sub_self,smul_zero,add_zero,one_smul,tan]
  rw [zeros,value,map_sub]
  abel

/-- The exact two centre gaps of the first comparison. Both the affine
slopes and the motion of the frozen normal inverse disappear. The only
ground term left is the connection at fourth order. The same A, B, a, b,
cut and two representatives are used throughout. -/
theorem registered_center_drift (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (o : L)
    (N : NormalMeanChart S h site.reference (site.chart o) site.σ)
    {m : PolynomialMark (Fin 1) n (criticalDim n)}
    {ξ : StrongDual ℝ X} {c : X} {w : Pos} {gate : X → ℝ}
    {β : Fin 2 → StrongDual ℝ X} {A B : SchwartzMap X ℂ}
    {a b : SchwartzMap X (StrongDual ℝ X)}
    (zero : B = 0) (draw : RegisteredFineDraw m ξ c w gate β A a b)
    (χ : X → ℝ) (Ω : Set X) (U H : M → Y) (L₀ L₁ : X →L[ℝ] Y) :
    let ob := site.chart o
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let d₀ := registeredPrimaryWidth w
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun u => ξ (u-c)) (fun _ : Unit => (d₀:ℝ)^2)
    let r := registeredGroundCarrier m (fun _ => 1) 0 w c false
    let t := registeredGroundCarrier m (fun _ => 1) 0 w c true
    let slope := fun (f g : X → ℝ) (x : X) => f x • L₀ (x-c) - g x • L₁ (x-c)
    let T := registeredSlotTail N c ((w:ℝ)^2) ξ β
    let lift := registeredLeadingLift site o c
    let cov := ordinaryReturnCovectors c d₀ β carrier A B a b
    let tail := ordinaryReturnCovectors c d₀ β carrier 0 0 a b
    let J := fun z => χ z • (cov z).1
    let K := fun z => χ z • (cov z).2
    let conn := fun k => homogeneousStress N.stress G (fun _ => (InnerProductSpace.toDual ℝ X).symm (β k)) c
    RegisteredSlotRepresentatives N.stress (N.metric c) site.σ G N.frame str ob Ω
      χ cov carrier 0 0 U H →
    Injective (fderiv ℝ G c) → χ =ᶠ[𝓝 c] (fun _ => 1) →
    lift ((cov c).1 - (tail c).1) - slope r t c - T r t χ J c =
      -(lift ((tail c).1) + registeredSymbolLift N c c
        (homogeneousStress N.stress G (fun z => (tail z).1) c + (w:ℝ)^4 • conn 1)) ∧
    lift ((cov c).2 - (tail c).2) - slope t (-r) c - T t (-r) χ K c =
      -(lift ((tail c).2) + registeredSymbolLift N c c
        (homogeneousStress N.stress G (fun z => (tail z).2) c - (w:ℝ)^4 • conn 0)) := by
  subst B
  intro ob G str d₀ carrier r t slope T lift cov tail J K conn reps imm plate
  have first := registered_first_draw_position N draw χ Ω U H reps
  have re : (fun y => χ y • (cov y).1 - χ y • registeredSymbolCut ((w:ℝ)^2) β r t y)
      =ᶠ[𝓝 c] fun z => (tail z).1 := by
    filter_upwards [plate] with y hy
    refine (first.1 y).trans ?_
    simp [show χ y = 1 from hy,tail,ordinaryReturnCovectors,carrier,GaussianPrimary.offset,d₀]
  have im : (fun y => χ y • (cov y).2 - χ y • registeredSymbolCut ((w:ℝ)^2) β t (-r) y)
      =ᶠ[𝓝 c] fun z => (tail z).2 := by
    filter_upwards [plate] with y hy
    refine (first.2.1 y).trans ?_
    simp [show χ y = 1 from hy,tail,ordinaryReturnCovectors,carrier,GaussianPrimary.offset,d₀]
  have slow := registered_symbol_slow_center N.stress G m ξ draw.1 c w β
  constructor
  · refine (registered_center_drift_single (site:=site) (o:=o) N c ((w:ℝ)^2) ξ β r t χ
      (fun y => (cov y).1) (fun y => (tail y).1) L₀ L₁ imm plate re).trans ?_
    rw [slow.1]
  · refine (registered_center_drift_single (site:=site) (o:=o) N c ((w:ℝ)^2) ξ β t (-r) χ
      (fun y => (cov y).2) (fun y => (tail y).2) L₀ L₁ imm plate im).trans ?_
    rw [slow.2,sub_eq_add_neg]

#print axioms registered_center_drift

/-- Operator size of the actual Christoffel term at the centre. -/
def registeredCenterConnectionPrice (G : X → Y) (c : X) : ℝ :=
  let A := fderiv ℝ G c
  ‖(A.adjoint.comp A).inverse.comp A.adjoint‖ * ‖fderiv ℝ (fderiv ℝ G) c‖

theorem registered_center_stress_norm
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (V : X → X) (c : X) :
    ‖homogeneousStress j G V c‖ ≤ ‖integerFeedbackStressRead j‖ *
      (‖fderiv ℝ V c‖ + registeredCenterConnectionPrice G c * ‖V c‖) := by
  let A := fderiv ℝ G c
  let P := (A.adjoint.comp A).inverse.comp A.adjoint
  let H := fderiv ℝ (fderiv ℝ G) c
  let D₁ := fderiv ℝ V c
  let C := ‖D₁‖ + (‖P‖*‖H‖)*‖V c‖
  have form : ‖packetLeviCivitaForm G V c‖ ≤ 2*C := by
    have nn : 0 ≤ C := by unfold C; positivity
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have first (p q : X) : ‖inner ℝ (D₁ p) q‖ ≤ ‖D₁‖*‖p‖*‖q‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (D₁.le_opNorm p) (norm_nonneg _))
    have hess : ‖P (H u v)‖ ≤ ‖P‖ * (‖H‖*‖u‖*‖v‖) :=
      (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((H u).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg _))) (norm_nonneg _))
    change ‖inner ℝ (D₁ u) v + inner ℝ (D₁ v) u - 2 * inner ℝ (P (H u v)) (V c)‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (first u v) (first v u)))
      (le_refl _)).trans ?_
    rw [norm_mul,Real.norm_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hess (norm_nonneg _)))
        (show (0:ℝ) ≤ 2 by norm_num))).trans_eq ?_
    unfold C
    ring
  unfold homogeneousStress
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left (((integerFeedbackStressRead j).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left form (norm_nonneg _))) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  change 1/2 * (‖integerFeedbackStressRead j‖ * (2*C)) = ‖integerFeedbackStressRead j‖ * C
  ring

#print axioms registered_center_stress_norm

private theorem registered_center_tail_deriv
    (c : X) (d : Pos) (ξ : StrongDual ℝ X)
    (a b : SchwartzMap X (StrongDual ℝ X)) (fee : ℝ)
    (da : ‖fderiv ℝ a 0‖ ≤ fee) (vb : ‖b 0‖ ≤ fee)
    (r t : X → ℝ) (K : StrongDual ℝ X)
    (dr : HasFDerivAt r 0 c) (dt : HasFDerivAt t K c)
    (rc : r c = 1) (tc : t c = 0) (nk : ‖K‖ = 2/(d:ℝ)^2*‖ξ‖) :
    let y := GaussianPrimary.offset c d
    let sharp := (InnerProductSpace.toDual ℝ X).symm
    let V := fun x => (d:ℝ)^2 • sharp (r x • a (y x) + t x • b (y x))
    ‖fderiv ℝ V c‖ ≤ ((d:ℝ) + 2*‖ξ‖)*fee := by
  intro y sharp V
  let R := sharp.toContinuousLinearEquiv.toContinuousLinearMap
  let D₁ := (d:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X
  have dy : HasFDerivAt y D₁ c := ((hasFDerivAt_id c).sub_const c).const_smul ((d:ℝ)⁻¹)
  have yc : y c = 0 := by simp [y,GaussianPrimary.offset]
  have pa := (a.smooth'.differentiable (by simp) (y c)).hasFDerivAt.comp c dy
  have pb := (b.smooth'.differentiable (by simp) (y c)).hasFDerivAt.comp c dy
  have dev := (R.hasFDerivAt.comp c ((dr.smul pa).add (dt.smul pb))).const_smul ((d:ℝ)^2)
  have hp := d.property
  have nonneg := (norm_nonneg _).trans da
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have value : fderiv ℝ V c u = (d:ℝ)^2 •
      sharp (fderiv ℝ a 0 ((d:ℝ)⁻¹ • u) + K u • b 0) := by
    have same : fderiv ℝ V c = _ := dev.fderiv
    rw [same]
    simp [Function.comp_apply,ContinuousLinearMap.smulRight_apply,rc,tc,yc,D₁,R]
  rw [value,norm_smul,Real.norm_of_nonneg (sq_nonneg _),sharp.norm_map]
  have p : ‖fderiv ℝ a 0 ((d:ℝ)⁻¹ • u)‖ ≤ fee * ((d:ℝ)⁻¹*‖u‖) := by
    refine ((fderiv ℝ a 0).le_opNorm _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr d.property.le)]
    exact mul_le_mul_of_nonneg_right da (by positivity)
  have q : ‖K u • b 0‖ ≤ (2/(d:ℝ)^2*‖ξ‖*‖u‖)*fee := by
    rw [norm_smul,← nk]
    exact mul_le_mul (K.le_opNorm u) vb (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add p q)) (sq_nonneg _)).trans_eq ?_
  field_simp [d.property.ne']
  <;> ring

/-- Both complementary columns are priced with the zeroth weight in
the original profile ledger. Differentiation of the double carrier costs
exactly its indicated frequency. -/
theorem registered_center_tail_price (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y)
    (c : X) (d : Pos) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    {A B : SchwartzMap X ℂ} {a b : SchwartzMap X (StrongDual ℝ X)}
    {J : ℕ} {fee : ℝ} (book : RegisteredProfileCosts J 0 A B a b fee) :
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun u => ξ (u-c)) (fun _ : Unit => (d:ℝ)^2)
    let tail := ordinaryReturnCovectors c d β carrier 0 0 a b
    let Γ := registeredCenterConnectionPrice G c
    let price := ‖integerFeedbackStressRead j‖ * (((d:ℝ) + 2*‖ξ‖ + (d:ℝ)^2*Γ) * fee)
    ‖tail c‖ ≤ (d:ℝ)^2*fee ∧
      ‖homogeneousStress j G (fun z => (tail z).1) c‖ ≤ price ∧
      ‖homogeneousStress j G (fun z => (tail z).2) c‖ ≤ price := by
  intro carrier tail Γ price
  let y := GaussianPrimary.offset c d
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  let r := fun x => (carrier x).re
  let t := fun x => (carrier x).im
  let K := (2/(d:ℝ)^2) • ξ
  have identity : carrier c = 1 := by simp [carrier,materialIntegerPhase,Finsupp.prod]
  have rc : r c = 1 := by simp [r,identity]
  have tc : t c = 0 := by simp [t,identity]
  have unit : ‖carrier c‖ = 1 := by rw [identity,norm_one]
  have nk : ‖K‖ = 2/(d:ℝ)^2*‖ξ‖ := by
    unfold K
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2/(d:ℝ)^2)]
  have dr : HasFDerivAt r 0 c := by
    have eq : HasFDerivAt r ((-t c) • K) c := (registered_fine_slow_clock c d ξ c).1
    simpa only [tc,neg_zero,zero_smul] using eq
  have dt : HasFDerivAt t K c := by
    have eq : HasFDerivAt t (r c • K) c := (registered_fine_slow_clock c d ξ c).2
    simpa only [rc,one_smul] using eq
  have values : ‖a 0‖ + ‖b 0‖ ≤ fee :=
    (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (book.values 0)
  obtain ⟨_,_,_,pa,pb⟩ := book.2 1 (Nat.succ_le_succ (Nat.zero_le _))
  have da : ‖fderiv ℝ a 0‖ ≤ fee := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_one] using
      (SchwartzMap.le_seminorm ℝ 0 1 a 0).trans pa
  have db : ‖fderiv ℝ b 0‖ ≤ fee := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_one] using
      (SchwartzMap.le_seminorm ℝ 0 1 b 0).trans pb
  have re : (fun z => (tail z).1) =
      fun z => (d:ℝ)^2 • sharp (r z • a (y z) + (-t z) • b (y z)) := by
    funext z
    simp [tail,ordinaryReturnCovectors,sharp,y,r,t,GaussianPrimary.offset,sub_eq_add_neg]
  have im : (fun z => (tail z).2) =
      fun z => (d:ℝ)^2 • sharp (r z • b (y z) + t z • a (y z)) := by
    funext z
    simp [tail,ordinaryReturnCovectors,sharp,y,r,t,GaussianPrimary.offset]
  have size : ‖tail c‖ ≤ (d:ℝ)^2*fee :=
    (registered_actual_covector_price c d β carrier book c unit).1
  have ng : 0 ≤ Γ := by unfold Γ registeredCenterConnectionPrice; positivity
  have bound (V : X → X) (v : ‖V c‖ ≤ (d:ℝ)^2*fee)
      (s : ‖fderiv ℝ V c‖ ≤ ((d:ℝ) + 2*‖ξ‖)*fee) :
      ‖homogeneousStress j G V c‖ ≤ price := by
    unfold price
    apply (registered_center_stress_norm j G V c).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (add_le_add s (mul_le_mul_of_nonneg_left v ng)).trans_eq ?_
    ring
  refine ⟨size,?_⟩
  rw [Prod.norm_def,max_le_iff] at size
  constructor
  · refine bound (fun z => (tail z).1) size.1 ?_
    rw [re]
    exact registered_center_tail_deriv c d ξ a b fee da
      ((le_add_of_nonneg_left (norm_nonneg _)).trans values) r (fun x => -t x) (-K)
      dr dt.neg rc (by rw [tc,neg_zero]) (by rw [norm_neg,nk])
  · refine bound (fun z => (tail z).2) size.2 ?_
    rw [im]
    exact registered_center_tail_deriv c d ξ b a fee db
      ((le_add_of_nonneg_right (norm_nonneg _)).trans values) r t K dr dt rc tc nk

#print axioms registered_center_tail_price

/-- A price solely in the centre geometry and the original zeroth
profile bill. No inverse width remains. -/
def registeredCenterGapPrice (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (o : L)
    (N : NormalMeanChart S h site.reference (site.chart o) site.σ) (c : X)
    (w : Pos) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X) (fee : ℝ) : ℝ :=
  let d := (registeredPrimaryWidth w : ℝ)
  let G := site.reference ∘ ((site.chart o).symm : X → M)
  let Γ := registeredCenterConnectionPrice G c
  let R := ‖integerFeedbackStressRead N.stress‖
  let H := (registeredSymbolLift N c c).toContinuousLinearMap
  ‖registeredLeadingLift site o c‖ * (d^2*fee) +
    ‖H‖ * (R * ((d + 2*‖ξ‖ + d^2*Γ)*fee) + (w:ℝ)^4 * (R * (Γ * max ‖β 0‖ ‖β 1‖)))

theorem registered_center_drift_price (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (o : L)
    (N : NormalMeanChart S h site.reference (site.chart o) site.σ)
    {m : PolynomialMark (Fin 1) n (criticalDim n)}
    {ξ : StrongDual ℝ X} {c : X} {w : Pos} {gate : X → ℝ}
    {β : Fin 2 → StrongDual ℝ X} {A B : SchwartzMap X ℂ}
    {a b : SchwartzMap X (StrongDual ℝ X)}
    (zero : B = 0) (draw : RegisteredFineDraw m ξ c w gate β A a b)
    {grade : ℕ} {fee : ℝ} (book : RegisteredProfileCosts grade 0 A B a b fee)
    (χ : X → ℝ) (Ω : Set X) (U H : M → Y) (L₀ L₁ : X →L[ℝ] Y) :
    let ob := site.chart o
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let d₀ := registeredPrimaryWidth w
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun u => ξ (u-c)) (fun _ : Unit => (d₀:ℝ)^2)
    let r := registeredGroundCarrier m (fun _ => 1) 0 w c false
    let t := registeredGroundCarrier m (fun _ => 1) 0 w c true
    let slope := fun (f g : X → ℝ) (x : X) => f x • L₀ (x-c) - g x • L₁ (x-c)
    let T := registeredSlotTail N c ((w:ℝ)^2) ξ β
    let lift := registeredLeadingLift site o c
    let cov := ordinaryReturnCovectors c d₀ β carrier A B a b
    let tail := ordinaryReturnCovectors c d₀ β carrier 0 0 a b
    let J := fun z => χ z • (cov z).1
    let K := fun z => χ z • (cov z).2
    RegisteredSlotRepresentatives N.stress (N.metric c) site.σ G N.frame str ob Ω
      χ cov carrier 0 0 U H →
    Injective (fderiv ℝ G c) → χ =ᶠ[𝓝 c] (fun _ => 1) →
    max ‖lift ((cov c).1 - (tail c).1) - slope r t c - T r t χ J c‖
      ‖lift ((cov c).2 - (tail c).2) - slope t (-r) c - T t (-r) χ K c‖ ≤
        registeredCenterGapPrice site o N c w ξ β fee := by
  intro ob G str d₀ carrier r t slope T lift cov tail J K reps imm plate
  let Γ := registeredCenterConnectionPrice G c
  let R := ‖integerFeedbackStressRead N.stress‖
  let L := (registeredSymbolLift N c c).toContinuousLinearMap
  let Z := max ‖β 0‖ ‖β 1‖
  let W := R * (((d₀:ℝ) + 2*‖ξ‖ + (d₀:ℝ)^2*Γ)*fee)
  let conn := fun k => homogeneousStress N.stress G
    (fun _ => (InnerProductSpace.toDual ℝ X).symm (β k)) c
  have ng : 0 ≤ Γ := by unfold Γ registeredCenterConnectionPrice; positivity
  have nr : 0 ≤ R := norm_nonneg _
  have dc (v : X) : fderiv ℝ (fun _ : X => v) c = 0 := (hasFDerivAt_const v c).fderiv
  have cost (k : Fin 2) (le : ‖β k‖ ≤ Z) : ‖(w:ℝ)^4 • conn k‖ ≤ (w:ℝ)^4*(R*(Γ*Z)) := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (w:ℝ)^4)]
    refine mul_le_mul_of_nonneg_left ((registered_center_stress_norm N.stress G
      (fun _ => (InnerProductSpace.toDual ℝ X).symm (β k)) c).trans ?_) (by positivity)
    simp only [dc,norm_zero,zero_add,LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le ng) nr
  have join (v : X) (P Q : StrongDual ℝ S) (size : ‖v‖ ≤ (d₀:ℝ)^2*fee)
      (a₁ : ‖P‖ ≤ W) (a₂ : ‖Q‖ ≤ (w:ℝ)^4*(R*(Γ*Z))) :
      ‖-(lift v + L (P + Q))‖ ≤ registeredCenterGapPrice site o N c w ξ β fee := by
    rw [norm_neg]
    exact (norm_add_le _ _).trans (add_le_add
      ((lift.le_opNorm v).trans (mul_le_mul_of_nonneg_left size (norm_nonneg _)))
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add a₁ a₂)) (norm_nonneg _))))
  have pair := registered_center_drift site o N zero draw χ Ω U H L₀ L₁ reps imm plate
  obtain ⟨size,real,imag⟩ := registered_center_tail_price N.stress G c d₀ ξ β book
  rw [Prod.norm_def,max_le_iff] at size
  refine max_le ?_ ?_
  · refine (congrArg (fun y : Y => ‖y‖) pair.1).trans_le ?_
    exact join ((tail c).1) (homogeneousStress N.stress G (fun z => (tail z).1) c)
      ((w:ℝ)^4 • conn 1) size.1 real (cost 1 (le_max_right _ _))
  · refine (congrArg (fun y : Y => ‖y‖) pair.2).trans_le ?_
    rw [sub_eq_add_neg]
    exact join ((tail c).2) (homogeneousStress N.stress G (fun z => (tail z).2) c)
      (-((w:ℝ)^4 • conn 0)) size.2 imag
      ((norm_neg _).trans_le (cost 0 (le_max_left _ _)))

#print axioms registered_center_drift_price
end RegisteredCenterDrift

section RegisteredGaugeFirstSymbol
open Endpoint.PrimaryGaussianTransport IsManifold GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Metric Filter
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 96000000
set_option maxRecDepth 36000

private theorem registered_gauge_first_gap (amp α : ℝ) (lift : X →L[ℝ] Y)
    (C : X) (old base now fast slope tail : Y)
    (price : old - amp • base = amp • lift (α • C))
    (value : base = α • (fast - slope)) (visit : now = fast + tail) :
    old - amp • (α • now) = amp • (α • (lift C - slope - tail)) := by
  rw [sub_eq_iff_eq_add.mp price,value,visit,map_smul]
  module

/-- Compare the original, actually weighted gauge position to the first
representative in the same cell. The old affine terms survive with their
original signs. The fast symbol cancels against the first draw, leaving
the restricted tangent lift, the affine term and the physical slot tail. -/
theorem ReachedGaussianPartition.registered_first_symbol_remainder [DecidableEq L]
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {e : ℝ}
    (band : e = blockExponent stage ∨ e = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count) :
    let Q := atoms i l
    let θ := Q.point j
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let k := loc.1
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let w : Pos := ⟨Real.sqrt (site.amplitude^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let jac := ((step:ℝ)/(w:ℝ))^n
    let room := R i.val
    let P := room.packet
    let strength := (P.density k:ℝ)*max 0 (E₀.actualStrength R order p scalar i k w c)
    let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
    let field := P.original k
    let addr := (c,field.offset c+P.samplingRadius • (P.key k θ).val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let N := fun t => field.angular.realGround t addr
    let m := ((E₀.gaussian R order i).menu k).mark θ ((w:ℝ),c)
    let o := owner i.val
    let ob := site.chart o
    let part := fun y : X => materialChartPart ob (E₀.amplitude R i) (c+(w:ℝ) • y)
    let ρ := site.amplitude^par.β
    let cut := fun y => part y * room.ground.cut (ρ • y)
    let cr := registeredGroundCarrier m cut 1 w c false
    let si := registeredGroundCarrier m cut 1 w c true
    let slow := registeredSlowColumn (site:=site) o c
    let C := fun t => slow (β t)
    let L₀ := registeredGaugeSlope m.frequency (β 0) (C 0) (slow m.frequency)
    let L₁ := registeredGaugeSlope m.frequency (β 1) (C 1) (slow m.frequency)
    let V := fun (δ : ℝ) r s => registeredGaugeField r s c δ (N 0) (N 1) (C 0) (C 1) L₀ L₁
    let d₀ := registeredPrimaryWidth w
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun u => ξ (u-c)) (fun _ : Unit => (d₀:ℝ)^2)
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let r := registeredGroundCarrier m (fun _ => 1) 0 w c false
    let t := registeredGroundCarrier m (fun _ => 1) 0 w c true
    let fast := fun f g x =>
      registeredSymbolLift room.normal c c (registeredSymbolFast room.normal.stress ξ β f g x)
    let slope := fun (f g : X → ℝ) (x : X) => f x • L₀ (x-c) - g x • L₁ (x-c)
    let T := registeredSlotTail room.normal c ((w:ℝ)^2) ξ β
    let lift := registeredLeadingLift site o c
    ∀ (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U H : M → Y), B = 0 → RegisteredFineDraw m ξ c w room.ground.cut β A a b →
      let cov := ordinaryReturnCovectors c d₀ β carrier A B a b
      let tail := ordinaryReturnCovectors c d₀ β carrier 0 0 a b
      let J := fun z => χ z • (cov z).1
      let K := fun z => χ z • (cov z).2
      RegisteredSlotRepresentatives room.normal.stress (room.normal.metric c) site.σ
        G room.normal.frame str ob (P.window ∩ ob.target) χ cov carrier 0 0 U H →
      ∀ x ∈ P.window ∩ ob.target, χ =ᶠ[𝓝 x] (fun _ => 1) →
        let α := cut (GaussianPrimary.offset c w x)
        V 0 cr si x = α • (fast r t x - slope r t x) ∧
        V 0 si (-cr) x = α • (fast t (-r) x - slope t (-r) x) ∧
        (Q.positions (prim i l)).realPosition j (ob.symm x) - amp • (α • U (ob.symm x)) =
          amp • (α • (lift ((cov x).1 - (tail x).1) - slope r t x - T r t χ J x)) ∧
        (Q.positions (prim i l)).imagPosition j (ob.symm x) - amp • (α • H (ob.symm x)) =
          amp • (α • (lift ((cov x).2 - (tail x).2) - slope t (-r) x - T t (-r) χ K x)) := by
  intro Q θ loc k c w jac room P strength amp field addr ξ β N m o ob part ρ cut
    cr si slow C L₀ L₁ V d₀ carrier G str r t fast slope T lift χ A B a b U H zero draw
  subst B
  intro cov tail J K reps x hx plate α
  have hc : c ∈ (E₀.equation R i).domain := by
    apply ((E₀.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp loc.2.property
  have dom : c ∈ room.normal.domain := P.inDomain (room.subset hc)
  have atlas₀ : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have reg : ContDiffAt ℝ ∞ G c :=
    ((site.smooth (ob.symm c)).comp c
      (contMDiffAt_symm_of_mem_maximalAtlas atlas₀ (room.normal.inside dom))).contDiffAt
  have polar (f g : X → ℝ) : fast f g x = f x • N 0 - g x • N 1 :=
    registered_symbol_ground room.normal c dom reg ξ β f g x
  have rc : cr x = α * r x := by
    simp only [cr,r,registeredGroundCarrier,one_smul,α]
    ring
  have it : si x = α * t x := by
    simp only [si,t,registeredGroundCarrier,one_smul,α]
    ring
  have applyBase (f g u v : X → ℝ) (hf : f x = α * u x) (hg : g x = α * v x) :
      V 0 f g x = α • (fast u v x - slope u v x) := by
    rw [polar]
    simp only [V,registeredGaugeField,hf,hg,slope,zero_smul,add_zero,sub_zero]
    module
  have real := applyBase cr si r t rc it
  have imag := applyBase si (-cr) t (-r) it (by rw [Pi.neg_apply,Pi.neg_apply,rc,mul_neg])
  have first := registered_first_draw_position room.normal draw χ (P.window ∩ ob.target) U H reps
  have dχ : DifferentiableAt ℝ χ x := by
    apply DifferentiableAt.congr_of_eventuallyEq _ plate
    exact differentiableAt_const _
  have flat : χ x = 1 := plate.eq_of_nhds
  have ur : U (ob.symm x) = fast r t x + T r t χ J x := by
    have eq : U (ob.symm x) = χ x • fast r t x + T r t χ J x := (first.2.2 x hx dχ).1
    rwa [flat,one_smul] at eq
  have hi : H (ob.symm x) = fast t (-r) x + T t (-r) χ K x := by
    have eq : H (ob.symm x) = χ x • fast t (-r) x + T t (-r) χ K x := (first.2.2 x hx dχ).2
    rwa [flat,one_smul] at eq
  have old := E₀.registered_leading_slot R order p scalar step atoms par band prim F grid
    i l j A 0 a b rfl draw x hx.2
  exact ⟨real,imag,
    registered_gauge_first_gap amp α lift ((cov x).1 - (tail x).1)
      ((Q.positions (prim i l)).realPosition j (ob.symm x)) (V 0 cr si x)
      (U (ob.symm x)) (fast r t x) (slope r t x) (T r t χ J x) old.1 real ur,
    registered_gauge_first_gap amp α lift ((cov x).2 - (tail x).2)
      ((Q.positions (prim i l)).imagPosition j (ob.symm x)) (V 0 si (-cr) x)
      (H (ob.symm x)) (fast t (-r) x) (slope t (-r) x) (T t (-r) χ K x) old.2 imag hi⟩

#print axioms ReachedGaussianPartition.registered_first_symbol_remainder
/-- Read the restricted first draw with the exact same manifold mask
used for the paid live columns. -/
theorem ReachedGaussianPartition.registered_leading_mask [DecidableEq L]
    (step w : Pos) (β : ℝ) (i : ↥E₀.labels)
    (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) :
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let ob := site.chart (owner i.val)
    let cut := fun y : X => materialChartPart ob (E₀.amplitude R i) (c+(w:ℝ) • y) *
      (R i.val).ground.cut (site.amplitude^β • y)
    ∀ x ∈ ob.target, cut (GaussianPrimary.offset c w x) =
      E₀.registeredColumnMask R step w β ⟨i,l⟩ (ob.symm x) := by
  intro loc c ob cut x hx
  let y := GaussianPrimary.offset c w x
  have centre : c+(w:ℝ) • y = x := by
    simp only [y,GaussianPrimary.offset,smul_smul,mul_inv_cancel₀ w.property.ne',one_smul]
    abel
  have inside : c+(w:ℝ) • y ∈ ob.target := by rw [centre]; exact hx
  have atCentre : E₀.registeredColumnMask R step w β ⟨i,l⟩ (ob.symm (c+(w:ℝ) • y)) =
      cut y := E₀.registered_column_mask_offset R step w β ⟨i,l⟩ y inside
  rw [centre] at atCentre
  exact atCentre.symm

#print axioms ReachedGaussianPartition.registered_leading_mask

private theorem registered_add_later (amp α : ℝ) (old now one gap err : Y)
    (paid : old - amp • (α • one) = amp • (α • gap))
    (late : err = amp • (now - one)) :
    old - amp • now = amp • (α • gap + (α-1) • one) - err := by
  rw [sub_eq_iff_eq_add.mp paid,late]
  module
def ReachedGaussianPartition.RegisteredVisitSymbol [DecidableEq L]
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {e : ℝ}
    (band : e = blockExponent stage ∨ e = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count)
    (ℓ J₀ : ℕ) (positionPrice : ℝ) (source : X → ℝ) (F₁ H₁ : M → Y) (bill : Fin (ℓ+1) → ℝ) : Prop :=
    let Q := atoms i l
    let θ := Q.point j
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let k := loc.1
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let w : Pos := ⟨Real.sqrt (site.amplitude^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let jac := ((step:ℝ)/(w:ℝ))^n
    let room := R i.val
    let P := room.packet
    let strength := (P.density k:ℝ)*max 0 (E₀.actualStrength R order p scalar i k w c)
    let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
    let field := P.original k
    let addr := (c,field.offset c+P.samplingRadius • (P.key k θ).val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let N := fun t => field.angular.realGround t addr
    let m := ((E₀.gaussian R order i).menu k).mark θ ((w:ℝ),c)
    let o := owner i.val
    let ob := site.chart o
    let part := fun y : X => materialChartPart ob (E₀.amplitude R i) (c+(w:ℝ) • y)
    let ρ := site.amplitude^par.β
    let cut := fun y => part y * room.ground.cut (ρ • y)
    let cr := registeredGroundCarrier m cut 1 w c false
    let si := registeredGroundCarrier m cut 1 w c true
    let slow := registeredSlowColumn (site:=site) o c
    let C := fun t => slow (β t)
    let L₀ := registeredGaugeSlope m.frequency (β 0) (C 0) (slow m.frequency)
    let L₁ := registeredGaugeSlope m.frequency (β 1) (C 1) (slow m.frequency)
    let V := fun (δ : ℝ) r s => registeredGaugeField r s c δ (N 0) (N 1) (C 0) (C 1) L₀ L₁
    let d₀ := registeredPrimaryWidth w
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun u => ξ (u-c)) (fun _ : Unit => (d₀:ℝ)^2)
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let r := registeredGroundCarrier m (fun _ => 1) 0 w c false
    let t := registeredGroundCarrier m (fun _ => 1) 0 w c true
    let fast := fun f g x =>
      registeredSymbolLift room.normal c c (registeredSymbolFast room.normal.stress ξ β f g x)
    let slope := fun (f g : X → ℝ) (x : X) => f x • L₀ (x-c) - g x • L₁ (x-c)
    let T := registeredSlotTail room.normal c ((w:ℝ)^2) ξ β
    let lift := registeredLeadingLift site o c

    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    let cost := |amp| * (positionPrice * ((d₀:ℝ)^2 * site.amplitude^(blockExponent stage/1024)))
    ∃ (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U H : M → Y) (R₁ R₂ : X → Y),
      B = 0 ∧ RegisteredFineDraw m ξ c w room.ground.cut β A a b ∧
      (∀ x ∈ tsupport source, χ =ᶠ[𝓝 x] fun _ => 1) ∧
      (R₁ = fun y => amp • (F₁ (ob.symm y) - U (ob.symm y))) ∧
      (R₂ = fun y => amp • (H₁ (ob.symm y) - H (ob.symm y))) ∧
      ForcingJet J₀ δₚ ob.target ob.target R₁ cost ∧
      ForcingJet J₀ δₚ ob.target ob.target R₂ cost ∧
      ContDiff ℝ ∞ χ ∧
      (∀ (k : ℕ), k+1 ≤ J₀ → ∀ d : Pos, (d:ℝ) ≤ (d₀:ℝ)^2 →
        let baseFee := |amp|*positionPrice*(bill 0/(d₀:ℝ)^3)
        let tailFee := |amp|*positionPrice*site.amplitude^(blockExponent stage/1024)
        RegisteredClockJet k d ob.target
          (registeredVisitVelocity ob (amp • F₁) (amp • H₁) - registeredVisitVelocity ob (amp • U) (amp • H)) tailFee ∧
        ForcingJet k d ob.target ob.target
          (chartTensorField ob (physicalHermitianMeanTensor (amp • F₁) (amp • H₁)).val -
            chartTensorField ob (physicalHermitianMeanTensor (amp • U) (amp • H)).val)
          (2^k*((2*baseFee+tailFee)*tailFee))) ∧
      let cov := ordinaryReturnCovectors c d₀ β carrier A B a b
      let tail := ordinaryReturnCovectors c d₀ β carrier 0 0 a b
      let J := fun z => χ z • (cov z).1
      let K := fun z => χ z • (cov z).2
      RegisteredSlotRepresentatives room.normal.stress (room.normal.metric c) site.σ
        G room.normal.frame str ob (P.window ∩ ob.target) χ cov carrier 0 0 U H ∧
      (∀ x ∈ P.window ∩ ob.target,
        U (ob.symm x) = χ x • fast r t x + T r t χ J x ∧
        H (ob.symm x) = χ x • fast t (-r) x + T t (-r) χ K x) ∧
      (c ∈ tsupport source →
        max ‖lift ((cov c).1 - (tail c).1) - slope r t c - T r t χ J c‖
          ‖lift ((cov c).2 - (tail c).2) - slope t (-r) c - T t (-r) χ K c‖ ≤
            registeredCenterGapPrice site o room.normal c w ξ β (bill 0)) ∧
      ∀ x ∈ P.window ∩ ob.target, x ∈ tsupport source →
        let α := E₀.registeredColumnMask R step w par.β ⟨i,l⟩ (ob.symm x)
        let u := F₁ (ob.symm x)
        let v := H₁ (ob.symm x)
        let realGap := lift ((cov x).1 - (tail x).1) - slope r t x - T r t χ J x
        let imagGap := lift ((cov x).2 - (tail x).2) - slope t (-r) x - T t (-r) χ K x
        let realOld := (Q.positions (prim i l)).realPosition j (ob.symm x)
        let imagOld := (Q.positions (prim i l)).imagPosition j (ob.symm x)
        V 0 cr si x = α • (fast r t x - slope r t x) ∧
        V 0 si (-cr) x = α • (fast t (-r) x - slope t (-r) x) ∧
        realOld - amp • u = amp • (α • realGap + (α-1) • U (ob.symm x)) - R₁ x ∧
        imagOld - amp • v = amp • (α • imagGap + (α-1) • H (ob.symm x)) - R₂ x
theorem ReachedGaussianPartition.registered_visit_symbol [DecidableEq L]
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {e : ℝ}
    (band : e = blockExponent stage ∨ e = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count)
    (ℓ J₀ : ℕ) (positionPrice : ℝ) (source : X → ℝ) (F₁ H₁ : M → Y)
    (grade : ℕ → ℕ) (bill : Fin (ℓ+1) → ℝ) (guard : Set X) (np : 0 ≤ positionPrice)
    (imm : ∀ z ∈ (R i.val).normal.domain,
      Injective (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) z)) :
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let w : Pos := ⟨Real.sqrt (site.amplitude^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ((registeredPrimaryWidth w:ℝ)*bill 0 + (∑ p : Fin (ℓ+1) with 0 < p.val, bill p) ≤
      (registeredPrimaryWidth w:ℝ)^3*site.amplitude^(blockExponent stage/1024)) →
    (R i.val).RegisteredBilledVisits loc.1 ((atoms i l).point j) c w ℓ source guard F₁ H₁ grade bill J₀ positionPrice →
    E₀.RegisteredVisitSymbol R order p scalar step atoms par band prim i l j ℓ J₀ positionPrice source F₁ H₁ bill := by
  intro loc₀ c₀ w₀ paid receipt
  obtain ⟨χ,A,B,a,b,U,H,real,imag,zero,draw,_,_,_,plateau,smooth,prices,positions,reps⟩ := receipt
  unfold ReachedGaussianPartition.RegisteredVisitSymbol
  intro Q θ loc k c w jac room P strength amp field addr ξ β N m o ob part ρ cut
    cr si slow C L₀ L₁ V d₀ carrier G str r t fast slope T lift δₚ cost
  let I := Finset.range (ℓ+1)
  let later := fun Z : ℕ → M → Y => fun x => amp • (∑ k ∈ I.erase 0, Z k (ob.symm x))
  have drop (Z : ℕ → M → Y) :
      later Z = fun x => amp • ((∑ k ∈ I, Z k) (ob.symm x) - Z 0 (ob.symm x)) := by
    funext x
    have full := Finset.add_sum_erase I (fun k => Z k (ob.symm x))
      (Finset.mem_range.mpr (Nat.zero_lt_succ ℓ))
    rw [Finset.sum_apply,← full,add_sub_cancel_left] <;> rfl
  have budget := registered_visit_later_positions ob d₀ U H bill J₀ positionPrice positions amp
  have firstNN : 0 ≤ bill 0 := by
    have val := (prices 0 0 (Nat.zero_le _)).values 0
    exact le_trans (by positivity) val
  have rate : |amp|*(positionPrice*((∑ p : Fin (ℓ+1) with 0 < p.val, bill p)/(d₀:ℝ))) ≤ cost := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ np) (abs_nonneg _)
    apply (div_le_iff₀ d₀.property).mpr
    refine (le_add_of_nonneg_left (mul_nonneg d₀.property.le firstNN)).trans (paid.trans_eq ?_)
    ring
  refine ⟨χ 0,A 0,B 0,a 0,b 0,U 0,H 0,later U,later H,zero,draw,plateau 0,?_,?_,
    budget.1.increase rate,budget.2.1.increase rate,smooth 0,?_,?_⟩
  · rw [real]
    exact drop U
  · rw [imag]
    exact drop H
  · intro j hj d narrow
    rw [real,imag]
    have hob : ob ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    exact registered_visit_actual_gram ob hob d₀ U H bill positionPrice amp
      (site.amplitude^(blockExponent stage/1024)) np positions paid hj d narrow
  intro cov tail J K
  refine ⟨reps 0,?_,?_,?_⟩
  · intro y hy
    exact (registered_first_draw_position room.normal draw (χ 0) (P.window ∩ ob.target)
      (U 0) (H 0) (reps 0)).2.2 y hy ((smooth 0).differentiable (by simp) y)
  · intro hit
    have hc : c ∈ (E₀.equation R i).domain := by
      apply ((E₀.buffer i.val).2.trans inter_subset_left)
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp loc.2.property
    have dom : c ∈ room.normal.domain := P.inDomain (room.subset hc)
    exact registered_center_drift_price site o room.normal zero draw (prices 0 0 (Nat.zero_le _))
      (χ 0) (P.window ∩ ob.target) (U 0) (H 0) L₀ L₁ (reps 0) (imm c dom) (plateau 0 c hit)
  intro x hx hit α u v realGap imagGap realOld imagOld
  obtain ⟨rr,ii,eq1,eq2⟩ := E₀.registered_first_symbol_remainder R order p scalar step atoms par band prim F grid
    i l j (χ 0) (A 0) (B 0) (a 0) (b 0) (U 0) (H 0) zero draw (reps 0) x hx (plateau 0 x hit)
  have mask : cut (GaussianPrimary.offset c w x) = α :=
    E₀.registered_leading_mask R step w par.β i l x hx.2
  rw [mask] at rr ii eq1 eq2
  refine ⟨rr,ii,registered_add_later amp α realOld u (U 0 (ob.symm x)) realGap _ eq1 ?_,
    registered_add_later amp α imagOld v (H 0 (ob.symm x)) imagGap _ eq2 ?_⟩
  · dsimp only [u]
    rw [real]
    exact congrFun (drop U) x
  · dsimp only [v]
    rw [imag]
    exact congrFun (drop H) x

#print axioms ReachedGaussianPartition.registered_visit_symbol
end RegisteredGaugeFirstSymbol
end RegisteredJointCharges
end ActualPaidPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
