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

section RegisteredPackedVelocity
open Endpoint.PrimaryGaussianTransport IsManifold GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Filter
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option maxHeartbeats 47000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false

/-- Sum before differentiating or taking any products. Every visit
after the first remains in the same remainder as its own first tail. -/
theorem registered_pack_fiber {D : Type*} [Fintype D]
    (ob : OpenPartialHomeomorph M X) (Ω : Set X)
    (F U : D → M → Y) (χ : D → X → ℝ) (T R : D → X → Y)
    (amp : ℝ) (P : X → Y)
    (first : ∀ q, ∀ x ∈ Ω, U q (ob.symm x) = χ q x • P x + T q x)
    (later : ∀ q, R q = fun x => amp • (F q (ob.symm x) - U q (ob.symm x))) :
    let mask := fun x => ∑ q, χ q x
    let full := amp • (∑ q, F q)
    let main := fun x => amp • (mask x • P x)
    let error := full ∘ (ob.symm : X → M) - main
    let tail := fun x => amp • (∑ q, T q x) + ∑ q, R q x
    EqOn error tail Ω ∧
      ∀ x, Ω ∈ 𝓝 x → fderiv ℝ error x = fderiv ℝ tail x := by
  intro mask full main error tail
  have same : EqOn error tail Ω := by
    intro x hx
    change amp • ((∑ q, F q) (ob.symm x)) - amp • ((∑ q, χ q x) • P x) =
      amp • (∑ q, T q x) + ∑ q, R q x
    rw [Finset.sum_apply,Finset.sum_smul,
      Finset.smul_sum,Finset.smul_sum,Finset.smul_sum,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro q _
    rw [later,first q x hx]
    module
  exact ⟨same,fun x hx => (same.eventuallyEq_of_mem hx).fderiv_eq⟩

#print axioms registered_pack_fiber

def registeredPackSize (P : RegisteredClockPair n) : ℝ := max ‖P.1‖ ‖P.2‖

private theorem registered_pack_product {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : X →L[ℝ] V) :
    ‖CriticalEmbedding.NewBatch09.orderedGram a b‖ ≤ ‖a‖*‖b‖ :=
  ((CriticalEmbedding.NewBatch09.orderedGram (X:=X) (H:=V)).le_opNorm₂ a b).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg a)
      CriticalEmbedding.NewBatch09.norm_orderedGram_le_one) (norm_nonneg b))

private theorem registered_pack_clock (P Q : RegisteredClockPair n) :
    ‖registeredClockForm P Q‖ ≤ registeredPackSize P * registeredPackSize Q := by
  have pp := mul_le_mul (le_max_left ‖P.1‖ ‖P.2‖) (le_max_left ‖Q.1‖ ‖Q.2‖)
    (norm_nonneg Q.1) ((norm_nonneg P.1).trans (le_max_left _ _))
  have qq := mul_le_mul (le_max_right ‖P.1‖ ‖P.2‖) (le_max_right ‖Q.1‖ ‖Q.2‖)
    (norm_nonneg Q.2) ((norm_nonneg P.2).trans (le_max_right _ _))
  unfold registeredClockForm registeredPackSize
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((registered_pack_product P.1 Q.1).trans pp) ((registered_pack_product P.2 Q.2).trans qq)))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

/-- Both mixed products and the quadratic remainder of one actual field. -/
def registeredPackDrift (P T : RegisteredClockPair n) : ChartForm X :=
  registeredClockForm P T + registeredClockForm T P + registeredClockForm T T

private theorem registered_pack_square (P T : RegisteredClockPair n) :
    registeredClockForm (P+T) (P+T) = registeredClockForm P P + registeredPackDrift P T := by
  simp only [registeredPackDrift,registeredClockForm,show (P+T).1 = P.1 + T.1 by rfl,
    show (P+T).2 = P.2 + T.2 by rfl,map_add,ContinuousLinearMap.add_apply]
  module

/-- A common tail is charged against the difference of the principal
velocities. A common principal pair is charged against the tail difference. -/
def registeredPackDriftPrice (P Q T S : RegisteredClockPair n) : ℝ :=
  2*registeredPackSize (P-Q)*registeredPackSize T +
    (2*registeredPackSize Q + registeredPackSize T + registeredPackSize S)*registeredPackSize (T-S)

theorem registered_pack_drift_price (P Q T S : RegisteredClockPair n) :
    ‖registeredPackDrift P T - registeredPackDrift Q S‖ ≤ registeredPackDriftPrice P Q T S := by
  have split : registeredPackDrift P T - registeredPackDrift Q S =
      (registeredClockForm (P-Q) T + registeredClockForm Q (T-S)) +
      (registeredClockForm T (P-Q) + registeredClockForm (T-S) Q) +
      (registeredClockForm (T-S) T + registeredClockForm S (T-S)) := by
    simp only [registeredPackDrift,registeredClockForm,
      show (P-Q).1 = P.1 - Q.1 by rfl,show (P-Q).2 = P.2 - Q.2 by rfl,
      show (T-S).1 = T.1 - S.1 by rfl,show (T-S).2 = T.2 - S.2 by rfl,
      map_sub,ContinuousLinearMap.sub_apply]
    module
  rw [split]
  have pair (a b c d : RegisteredClockPair n) :=
    (norm_add_le (registeredClockForm a b) (registeredClockForm c d)).trans
      (add_le_add (registered_pack_clock a b) (registered_pack_clock c d))
  refine ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (pair (P-Q) T Q (T-S)) (pair T (P-Q) (T-S) Q)))
    (pair (T-S) T S (T-S)))).trans_eq ?_
  unfold registeredPackDriftPrice
  ring

#print axioms registered_pack_drift_price

/-- The scalar part of the Gram difference after rotation. -/
def registeredPackMain (a b ω : StrongDual ℝ X) (d mass lag : ℝ) : ChartForm X :=
  let prod := CriticalEmbedding.NewBatch09.orderedGram (X:=X) (H:=ℝ)
  mass • (d^4 • (prod a a - prod b b) + lag • prod ω ω)

def registeredPackMainPrice (a b ω : StrongDual ℝ X) (d mass lag : ℝ) : ℝ :=
  |mass|*(d^4*((‖a‖+‖b‖)*‖a-b‖) + |lag|*‖ω‖^2)

theorem registered_pack_main_price (a b ω : StrongDual ℝ X) (d mass lag : ℝ) :
    ‖registeredPackMain a b ω d mass lag‖ ≤ registeredPackMainPrice a b ω d mass lag := by
  let prod := CriticalEmbedding.NewBatch09.orderedGram (X:=X) (H:=ℝ)
  have radial : ‖prod a a - prod b b‖ ≤ (‖a‖+‖b‖)*‖a-b‖ := by
    rw [show prod a a - prod b b = prod a (a-b) + prod (a-b) b by
      rw [map_sub,map_sub,ContinuousLinearMap.sub_apply]; abel]
    exact ((norm_add_le _ _).trans (add_le_add (registered_pack_product a (a-b))
      (registered_pack_product (a-b) b))).trans_eq (by ring)
  dsimp only [registeredPackMain,registeredPackMainPrice]
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ d^4)]
    exact mul_le_mul_of_nonneg_left radial (by positivity)
  · rw [norm_smul,Real.norm_eq_abs,sq]
    exact mul_le_mul_of_nonneg_left (registered_pack_product ω ω) (abs_nonneg _)

#print axioms registered_pack_main_price

def registeredPackVelocity (r i : X → Y) (x : X) : RegisteredClockPair n :=
  (fderiv ℝ r x,fderiv ℝ i x)

def registeredPackTail {Θ : Type*} (A : GlobalSamplingPrimary Θ n M) (j : Θ)
    (ob : OpenPartialHomeomorph M X) (r i : X → Y) (x : X) : RegisteredClockPair n :=
  registeredPackVelocity ((A.realPosition j ∘ (ob.symm : X → M)) - r)
    ((A.imagPosition j ∘ (ob.symm : X → M)) - i) x

private theorem registered_pack_position {Θ : Type*}
    (A : GlobalSamplingPrimary Θ n M) (j : Θ)
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (r i : X → Y) (x : X) (hx : x ∈ ob.target)
    (dr : DifferentiableAt ℝ r x) (di : DifferentiableAt ℝ i x) :
    let P := registeredPackVelocity r i x
    let T := registeredPackTail A j ob r i x
    A.chartMean ob j x = registeredClockForm (P+T) (P+T) := by
  intro P T
  have repr (F : M → Y) (s : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (f : X → Y)
      (df : DifferentiableAt ℝ f x) (u : X) :
      weightChartVelocity ob F x u =
        (fderiv ℝ f x + fderiv ℝ ((F ∘ (ob.symm : X → M)) - f) x) u := by
    have smooth := (s.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hob)).contDiffOn
    have d := (smooth.contDiffAt (ob.open_target.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_sub d df,show fderiv ℝ f x +
      (fderiv ℝ (F ∘ (ob.symm : X → M)) x - fderiv ℝ f x) =
      fderiv ℝ (F ∘ (ob.symm : X → M)) x by abel]
    exact (fderiv_chart_repr_apply F ob hob hx (s.contMDiffAt.mdifferentiableAt (by simp)) u).symm
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (1/2:ℝ)*(inner ℝ (weightChartVelocity ob (A.realPosition j) x u)
    (weightChartVelocity ob (A.realPosition j) x v) +
    inner ℝ (weightChartVelocity ob (A.imagPosition j) x u)
    (weightChartVelocity ob (A.imagPosition j) x v)) = _
  rw [repr _ (A.realSmooth j) r dr u,repr _ (A.realSmooth j) r dr v,
    repr _ (A.imagSmooth j) i di u,repr _ (A.imagSmooth j) i di v] <;> rfl

private theorem registered_pack_subtract
    (P Q T S : RegisteredClockPair n) (a b ω : StrongDual ℝ X) (d mass lag : ℝ)
    (principal : registeredClockForm P P - registeredClockForm Q Q =
      registeredPackMain a b ω d mass lag) :
    let raw := registeredClockForm (P+T) (P+T) - registeredClockForm (Q+S) (Q+S)
    raw = registeredPackMain a b ω d mass lag +
      (registeredPackDrift P T - registeredPackDrift Q S) ∧
    ‖raw‖ ≤ registeredPackMainPrice a b ω d mass lag + registeredPackDriftPrice P Q T S := by
  intro raw
  have eq : raw = registeredPackMain a b ω d mass lag +
      (registeredPackDrift P T - registeredPackDrift Q S) := by
    unfold raw
    rw [registered_pack_square,registered_pack_square,← principal]
    abel
  refine ⟨eq,?_⟩
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add
    (registered_pack_main_price a b ω d mass lag) (registered_pack_drift_price P Q T S))

variable {F₀ : M → Y} {ob : OpenPartialHomeomorph M X} {σ₀ : ℝ}

/-- Both arguments of the full Gram are the actual angular positions.
The residual operators differentiate the difference of positions.
The cell mask is summed first and may be identically zero. -/
def RegisteredPackGram (N₀ : NormalMeanChart S h F₀ ob σ₀)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (ξ : StrongDual ℝ X)
    (c : X) (w : Pos) (β : Fin 2 → StrongDual ℝ X)
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (j : Fin Q.count) (step : Pos) (strength : ℝ)
    (old live : GlobalSamplingPrimary (Fin Q.count) n M) (α χ : X → ℝ) (x : X) : Prop :=
  let jac := ((step:ℝ)/(w:ℝ))^n
  let amp := Real.sqrt jac * Real.sqrt (Q.weight j*strength)
  let r := registeredGroundCarrier m (fun _ => 1) 0 w c false
  let t := registeredGroundCarrier m (fun _ => 1) 0 w c true
  let fast := fun p q y =>
    registeredSymbolLift N₀ c c (registeredSymbolFast N₀.stress ξ β p q y)
  let re := fun (s : X → ℝ) (y : X) => amp • (s y • fast r t y)
  let im := fun (s : X → ℝ) (y : X) => amp • (s y • fast t (-r) y)
  let N := fun k => N₀.groundVector c ξ (β k)
  let mass := jac*(Q.weight j*strength)*((‖N 0‖^2 + ‖N 1‖^2)/2)
  let y := GaussianPrimary.offset c w
  let env := fun (s : X → ℝ) (p : X) => s p * Real.exp (-(m.damping (y p) (y p))/2)
  let chirp := fun p => m.chirp (y p) (y p)/2
  let ω := ξ + (w:ℝ)^2 • fderiv ℝ chirp x
  let lag := (α x^2 - χ x^2)*(Real.exp (-(m.damping (y x) (y x))/2))^2
  let a := fderiv ℝ (env α) x
  let b := fderiv ℝ (env χ) x
  let P := registeredPackVelocity (re α) (im α) x
  let V := registeredPackVelocity (re χ) (im χ) x
  let T := registeredPackTail old j ob (re α) (im α) x
  let U := registeredPackTail live j ob (re χ) (im χ) x
  let raw := old.chartMean ob j x - live.chartMean ob j x
  raw = registeredPackMain a b ω (w:ℝ) mass lag +
    (registeredPackDrift P T - registeredPackDrift V U) ∧
  ‖raw‖ ≤ registeredPackMainPrice a b ω (w:ℝ) mass lag + registeredPackDriftPrice P V T U

theorem registered_pack_gram (N₀ : NormalMeanChart S h F₀ ob σ₀)
    {m : PolynomialMark (Fin 1) n (criticalDim n)} {ξ : StrongDual ℝ X}
    {c : X} (w : Pos) (β : Fin 2 → StrongDual ℝ X)
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (j : Fin Q.count) (step : Pos) (strength : ℝ)
    (old live : GlobalSamplingPrimary (Fin Q.count) n M) (α χ : X → ℝ) (x : X)
    (hob : ob ∈ maximalAtlas IM ∞ M) (hc : c ∈ N₀.domain)
    (reg : ContDiffAt ℝ ∞ (F₀ ∘ (ob.symm : X → M)) c) (freq : m.frequency = ξ)
    (nn : 0 ≤ strength) (hx : x ∈ ob.target)
    (da : DifferentiableAt ℝ α x) (db : DifferentiableAt ℝ χ x) :
    RegisteredPackGram N₀ m ξ c w β Q j step strength old live α χ x := by
  unfold RegisteredPackGram
  intro jac amp r t fast re im N mass y env chirp ω lag a b P V T U raw
  have hj : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le w.property.le) n
  have sq : amp^2 = jac*(Q.weight j*strength) := by
    dsimp only [amp]
    rw [mul_pow,Real.sq_sqrt hj,Real.sq_sqrt (mul_nonneg (Q.positive j).le nn)]
  obtain ⟨sr,st,_⟩ := registered_ground_carrier m (fun _ => 1) contDiff_const
    (fun _ _ => rfl) 0 w c
  have polar (p q : X → ℝ) : fast p q = fun z => p z • N 0 - q z • N 1 :=
    funext fun z => registered_symbol_ground N₀ c hc reg ξ β p q z
  have dr : DifferentiableAt ℝ r x := sr.differentiable (by simp) x
  have dt : DifferentiableAt ℝ t x := st.differentiable (by simp) x
  have dR : DifferentiableAt ℝ (fast r t) x := by
    rw [polar]
    exact (dr.smul (differentiableAt_const _)).sub (dt.smul (differentiableAt_const _))
  have dI : DifferentiableAt ℝ (fast t (-r)) x := by
    rw [polar]
    exact (dt.smul (differentiableAt_const _)).sub (dr.neg.smul (differentiableAt_const _))
  have first := registered_pack_position old j ob hob (re α) (im α) x hx
    ((da.smul dR).const_smul amp) ((da.smul dI).const_smul amp)
  have second := registered_pack_position live j ob hob (re χ) (im χ) x hx
    ((db.smul dR).const_smul amp) ((db.smul dI).const_smul amp)
  have cost : registeredClockForm P P - registeredClockForm V V =
      registeredPackMain a b ω (w:ℝ) mass lag := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have eval (s : X → ℝ) (ds : DifferentiableAt ℝ s x) :
        registeredClockForm (registeredPackVelocity (re s) (im s) x)
          (registeredPackVelocity (re s) (im s) x) u v =
        mass * ((w:ℝ)^4*fderiv ℝ (env s) x u*fderiv ℝ (env s) x v +
          env s x*env s x*ω u*ω v) := by
      have value := registered_draw_ordered_gram_of_frequency (w:=w)
        N₀ hc reg freq β amp s s x u v ds ds
      unfold mass
      rw [← sq]
      exact value
    change registeredClockForm (registeredPackVelocity (re α) (im α) x)
        (registeredPackVelocity (re α) (im α) x) u v -
      registeredClockForm (registeredPackVelocity (re χ) (im χ) x)
        (registeredPackVelocity (re χ) (im χ) x) u v = _
    rw [eval α da,eval χ db]
    simp only [registeredPackMain,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,CriticalEmbedding.NewBatch09.orderedGram_apply,
      Real.inner_apply,lag,a,b,env]
    ring
  unfold raw
  rw [first,second]
  exact registered_pack_subtract P V T U a b ω (w:ℝ) mass lag cost

#print axioms registered_pack_gram
end RegisteredPackedVelocity

section RegisteredVisitSum
open Metric Filter Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 96000000
set_option maxRecDepth 36000

/-- At each observer the entire chart field agrees in a neighborhood
with the sum over the guards containing that observer. The derivative
order need not be fixed when this equality is proved. -/
theorem registered_visit_sparse_position {D : Type*} [Fintype D]
    (ob : OpenPartialHomeomorph M X) (J : ℕ) (ell : Pos)
    (guard : D → Set X) (f : D → M → Y) (cap price : ℝ) (nn : 0 ≤ cap)
    (overlap : ∀ x ∈ ob.target,
      ((Finset.univ.filter fun q => ob.symm x ∈ ob.symm '' guard q).card:ℝ) ≤ cap)
    (off : ∀ q y, y ∉ ob.symm '' guard q → f q =ᶠ[𝓝 y] 0)
    (paid : ∀ q, ForcingJet J ell ob.target ob.target (f q ∘ (ob.symm : X → M))
      ((ell:ℝ)*price)) :
    ForcingJet J ell ob.target ob.target ((∑ q, f q) ∘ (ob.symm : X → M))
      ((ell:ℝ)*(cap*max 0 price)) := by
  classical
  let read := fun q => f q ∘ (ob.symm : X → M)
  let total := fun z => ∑ q, read q z
  have identity : ((∑ q, f q) ∘ (ob.symm : X → M)) = total := by
    funext z
    simp only [total,read,Function.comp_apply,Finset.sum_apply]
  rw [identity]
  have globalJet := ForcingJet.sum ob.open_target Subset.rfl Finset.univ read
    (fun _ => (ell:ℝ)*price) (fun q _ => paid q)
  refine ⟨globalJet.smooth,globalJet.budget.1,
    mul_nonneg ell.property.le (mul_nonneg nn (le_max_left _ _)),?_⟩
  intro k hk x hx
  let active := Finset.univ.filter (fun q => ob.symm x ∈ ob.symm '' guard q)
  have same : total =ᶠ[𝓝 x] (fun z => ∑ q ∈ active, read q z) := by
    have stable : ∀ᶠ z in 𝓝 x, ∀ q : D, q ∉ active → read q z = 0 := by
      apply eventually_all.mpr
      intro q
      by_cases hq : q ∈ active
      · exact Eventually.of_forall fun _ miss => (miss hq).elim
      have out : ob.symm x ∉ ob.symm '' guard q :=
        fun h => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      filter_upwards [(ob.symm.continuousAt hx).tendsto.eventually (off q (ob.symm x) out)]
        with z hz
      exact fun _ => hz
    filter_upwards [stable] with z hz
    symm
    exact Finset.sum_subset (Finset.subset_univ active) (fun q _ miss => hz q miss)
  have localJet := ForcingJet.sum ob.open_target Subset.rfl active read
    (fun _ => (ell:ℝ)*price) (fun q _ => paid q)
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
  refine (localJet.budget.2.2 k hk x hx).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm (active.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ ell.property.le
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 price) (Nat.cast_nonneg active.card)).trans
    (mul_le_mul_of_nonneg_right (overlap x hx) (le_max_left 0 price))

#print axioms registered_visit_sparse_position

/-- The first position and the remaining visits have the same guard.
Their prices can therefore be summed separately on the same active set. -/
private theorem registered_visit_sum_axis {D : Type*} [Fintype D]
    (ob : OpenPartialHomeomorph M X) (J : ℕ) (d : Pos)
    (guard : D → Set X) (U A : D → M → Y) (cap price amp bill err : ℝ) (nn : 0 ≤ cap)
    (overlap : ∀ x ∈ ob.target,
      ((Finset.univ.filter fun q => ob.symm x ∈ ob.symm '' guard q).card:ℝ) ≤ cap)
    (held : ∀ q, tsupport (U q) ⊆ ob.symm '' guard q)
    (first : ∀ q, tsupport (A q) ⊆ ob.symm '' guard q) :
    let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    (∀ q, ForcingJet J ell ob.target ob.target (A q ∘ (ob.symm : X → M))
      (price*(bill/(d:ℝ)))) →
    (∀ q, ForcingJet J ell ob.target ob.target
      (fun z => amp • (U q (ob.symm z) - A q (ob.symm z)))
      (|amp|*(price*((d:ℝ)^2*err)))) →
    let b := cap*max 0 (|amp|*price*(bill/(d:ℝ)^3))
    let r := cap*max 0 (|amp|*price*err)
    let full := amp • (∑ q, U q)
    let base := amp • (∑ q, A q)
    ForcingJet J ell ob.target ob.target (base ∘ (ob.symm : X → M)) ((ell:ℝ)*b) ∧
    ForcingJet J ell ob.target ob.target ((full-base) ∘ (ob.symm : X → M)) ((ell:ℝ)*r) ∧
    ForcingJet J ell ob.target ob.target (full ∘ (ob.symm : X → M)) ((ell:ℝ)*(b+r)) := by
  intro ell leading later b r full base
  have init (q : D) : ForcingJet J ell ob.target ob.target
      ((amp • A q) ∘ (ob.symm : X → M)) ((ell:ℝ)*(|amp|*price*(bill/(d:ℝ)^3))) := by
    have eq : (ell:ℝ)*(|amp|*price*(bill/(d:ℝ)^3)) = |amp|*(price*(bill/(d:ℝ))) := by
      change (d:ℝ)^2*(|amp|*price*(bill/(d:ℝ)^3)) = _
      field_simp [d.property.ne'] <;> ring
    rw [eq]
    exact ForcingJet.scale ob.open_target Subset.rfl amp (leading q)
  have rest (q : D) : ForcingJet J ell ob.target ob.target
      ((amp • (U q - A q)) ∘ (ob.symm : X → M)) ((ell:ℝ)*(|amp|*price*err)) := by
    have eq : (ell:ℝ)*(|amp|*price*err) = |amp|*(price*((d:ℝ)^2*err)) := by
      change (d:ℝ)^2*(|amp|*price*err) = _
      ring
    rw [eq]
    exact later q
  have gone (q : D) (y : M) (hy : y ∉ ob.symm '' guard q) :
      A q =ᶠ[𝓝 y] 0 ∧ U q =ᶠ[𝓝 y] 0 :=
    ⟨notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (first q h)),
     notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (held q h))⟩
  have original : ForcingJet J ell ob.target ob.target (base ∘ (ob.symm : X → M))
      ((ell:ℝ)*b) := by
    unfold base
    rw [Finset.smul_sum]
    refine registered_visit_sparse_position ob J ell guard (fun q => amp • A q) cap
      (|amp|*price*(bill/(d:ℝ)^3)) nn overlap ?_ init
    intro q y hy
    filter_upwards [(gone q y hy).1] with z hz
    change amp • (A q z) = 0
    rw [show A q z = 0 from hz,smul_zero]
  have changeJet : ForcingJet J ell ob.target ob.target ((full-base) ∘ (ob.symm : X → M))
      ((ell:ℝ)*r) := by
    unfold full base
    rw [← smul_sub,← Finset.sum_sub_distrib,Finset.smul_sum]
    refine registered_visit_sparse_position ob J ell guard (fun q => amp • (U q - A q)) cap
      (|amp|*price*err) nn overlap ?_ rest
    intro q y hy
    filter_upwards [(gone q y hy).1,(gone q y hy).2] with z hz hu
    change amp • (U q z - A q z) = 0
    rw [show U q z = 0 from hu,show A q z = 0 from hz,sub_self,smul_zero]
  refine ⟨original,changeJet,?_⟩
  rw [mul_add]
  refine ForcingJet.congr ob.open_target Subset.rfl
    (ForcingJet.add ob.open_target Subset.rfl original changeJet) ?_
  intro z _
  change full (ob.symm z) = base (ob.symm z) + (full (ob.symm z) - base (ob.symm z))
  abel

/-- Assemble a single angular fibre at its original physical scalar.
The Gram is evaluated after summing the real fields, so every mixed
cell product remains present. The geometric overlap is paid once in
each input velocity, regardless of the number of cells in the grid. -/
theorem registered_visit_fiber_gram
    {Cut : Type*} [DecidableEq L] [Fintype Cut] [DecidableEq Cut]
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
    (live : Cut → Prop) (o : L) (c : X) (ξ : StrongDual ℝ X)
    (J : ℕ) (err v : Pos) (count price amp bill revisit : ℝ) :
    let D := {q : Cut // live q}
    let ob := site.chart o
    let d := registeredPrimaryWidth v
    let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    let cap := min (registeredClosedMultiplicity n (Fintype.card L))
      (site.amplitude^(-(4*C₀*(β+η))))
    let b := cap*max 0 (|amp|*price*(bill/(d:ℝ)^3))
    let r := cap*max 0 (|amp|*price*revisit)
    ∀ (guard : D → Set X) (U V A B : D → M → Y) (R₁ R₂ : D → X → Y),
    (∀ q : D, (tsupport (G.partition q.val)).Nonempty ∧
      RegisteredFineContribution site o (G.origin q.val)
        (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh)
        J err count v c ξ (guard q) (U q) (V q) ∧
      (∃ p : registeredFineSlotsUsed G, p.val.1 = q.val) ∧
      RegisteredVisitFirstPosition ob J ell (guard q) (A q) (B q) (price*(bill/(d:ℝ))) ∧
      R₁ q = (fun z => amp • (U q (ob.symm z) - A q (ob.symm z))) ∧
      R₂ q = (fun z => amp • (V q (ob.symm z) - B q (ob.symm z))) ∧
      ForcingJet J ell ob.target ob.target (R₁ q) (|amp|*(price*((d:ℝ)^2*revisit))) ∧
      ForcingJet J ell ob.target ob.target (R₂ q) (|amp|*(price*((d:ℝ)^2*revisit)))) →
    let F := amp • (∑ q, U q)
    let H₁ := amp • (∑ q, V q)
    let A₀ := amp • (∑ q, A q)
    let B₀ := amp • (∑ q, B q)
    (ForcingJet J ell ob.target ob.target (A₀ ∘ (ob.symm : X → M)) ((ell:ℝ)*b) ∧
     ForcingJet J ell ob.target ob.target (B₀ ∘ (ob.symm : X → M)) ((ell:ℝ)*b)) ∧
    (ForcingJet J ell ob.target ob.target ((F-A₀) ∘ (ob.symm : X → M)) ((ell:ℝ)*r) ∧
     ForcingJet J ell ob.target ob.target ((H₁-B₀) ∘ (ob.symm : X → M)) ((ell:ℝ)*r)) ∧
    (ForcingJet J ell ob.target ob.target (F ∘ (ob.symm : X → M)) ((ell:ℝ)*(b+r)) ∧
     ForcingJet J ell ob.target ob.target (H₁ ∘ (ob.symm : X → M)) ((ell:ℝ)*(b+r))) ∧
    ∀ m : ℕ, m+1 ≤ J → ∀ w : Pos, (w:ℝ) ≤ ell →
      RegisteredClockJet m w ob.target
        (registeredVisitVelocity ob F H₁ - registeredVisitVelocity ob A₀ B₀) r ∧
      ForcingJet m w ob.target ob.target
        (chartTensorField ob (physicalHermitianMeanTensor F H₁).val -
          chartTensorField ob (physicalHermitianMeanTensor A₀ B₀).val) (2^m*((2*b+r)*r)) := by
  intro D ob d ell cap b r guard U V A B R₁ R₂ each F H₁ A₀ B₀
  have nn : 0 ≤ cap := by
    apply le_min
    · unfold registeredClosedMultiplicity
      positivity
    · exact Real.rpow_nonneg site.positive.le _
  have overlap (x : X) (_hx : x ∈ ob.target) :
      ((Finset.univ.filter fun q => ob.symm x ∈ ob.symm '' guard q).card:ℝ) ≤ cap := by
    refine registered_fine_fiber_overlap (site:=site) (phase:=phase) (wave:=wave)
      G cover rooms (C₀:=C₀) (β:=β) (η:=η) amount loss ticket origins mesh idx distinct live
      (fun q => (each q).2.2.1) (fun q => (each q).1) (ob.symm x) _ ?_
    intro q hq
    obtain ⟨_,_,_,_,_,placed,_⟩ := (each q).2.1
    exact (placed.2 _ (Finset.mem_filter.mp hq).2).2
  have pair (q : D) := (each q).2.2.2.1
  have left := registered_visit_sum_axis ob J d guard U A cap price amp bill revisit nn overlap
    (fun q => (each q).2.1.2.2.1) (fun q => (pair q).1.1) (fun q => (pair q).2.1) (by
      intro q
      obtain ⟨_,re,_,paid,_⟩ := (each q).2.2.2
      rw [← re]
      exact paid)
  have right := registered_visit_sum_axis ob J d guard V B cap price amp bill revisit nn overlap
    (fun q => (each q).2.1.2.2.2.1) (fun q => (pair q).1.2) (fun q => (pair q).2.2) (by
      intro q
      obtain ⟨_,_,im,_,paid⟩ := (each q).2.2.2
      rw [← im]
      exact paid)
  have hob : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  refine ⟨⟨left.1,right.1⟩,⟨left.2.1,right.2.1⟩,⟨left.2.2,right.2.2⟩,?_⟩
  intro m hm w hw
  exact registered_visit_gram_of_positions ob hob F H₁ A₀ B₀
    (ell:=ell) (w:=w) (b:=b) (r:=r) hm hw ⟨left.1,right.1⟩ ⟨left.2.1,right.2.1⟩

#print axioms registered_visit_fiber_gram
end RegisteredVisitSum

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
def ReachedGaussianPartition.RegisteredVisitData [DecidableEq L]
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {e : ℝ}
    (band : e = blockExponent stage ∨ e = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count)
    (ℓ J₀ : ℕ) (positionPrice : ℝ) (source : X → ℝ) (F₁ H₁ : M → Y) (bill : Fin (ℓ+1) → ℝ)
    (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U H : M → Y) (R₁ R₂ : X → Y) : Prop :=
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
    ∃ (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U H : M → Y) (R₁ R₂ : X → Y),
      E₀.RegisteredVisitData R order p scalar step atoms par band prim i l j ℓ J₀ positionPrice source F₁ H₁ bill χ A B a b U H R₁ R₂

def ReachedGaussianPartition.RegisteredGuardedSymbol [DecidableEq L]
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {e : ℝ}
    (band : e = blockExponent stage ∨ e = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count)
    (ℓ J₀ : ℕ) (positionPrice : ℝ) (source : X → ℝ) (F₁ H₁ : M → Y) (bill : Fin (ℓ+1) → ℝ)
    (guard : Set X) : Prop :=

    let ob := site.chart (owner i.val)
    let w : Pos := ⟨Real.sqrt (site.amplitude^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₀ := registeredPrimaryWidth w
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    ∃ (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (U H : M → Y) (R₁ R₂ : X → Y),
      E₀.RegisteredVisitData R order p scalar step atoms par band prim i l j ℓ J₀ positionPrice source F₁ H₁ bill χ A B a b U H R₁ R₂ ∧
      RegisteredVisitFirstPosition ob J₀ δₚ guard U H (positionPrice*(bill 0/(d₀:ℝ)))

theorem ReachedGaussianPartition.registered_guarded_symbol [DecidableEq L]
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
    E₀.RegisteredGuardedSymbol R order p scalar step atoms par band prim i l j ℓ J₀ positionPrice source F₁ H₁ bill guard := by
  intro loc₀ c₀ w₀ paid receipt
  obtain ⟨χ,A,B,a,b,U,H,real,imag,zero,draw,_,_,_,plateau,smooth,prices,positions,firstSupport,reps⟩ := receipt
  unfold ReachedGaussianPartition.RegisteredGuardedSymbol
  intro ob₀ w₁ d₁ δ₁
  let amp₀ := Real.sqrt (((step:ℝ)/(w₁:ℝ))^n) *
    Real.sqrt ((atoms i l).weight j * (((R i.val).packet.density loc₀.1:ℝ) *
      max 0 (E₀.actualStrength R order p scalar i loc₀.1 w₁ c₀)))
  let I := Finset.range (ℓ+1)
  let later := fun Z : ℕ → M → Y => fun x => amp₀ • (∑ k ∈ I.erase 0, Z k (ob₀.symm x))
  refine ⟨χ 0,A 0,B 0,a 0,b 0,U 0,H 0,later U,later H,?_,firstSupport,positions 0⟩
  unfold ReachedGaussianPartition.RegisteredVisitData
  intro Q θ loc k c w jac room P strength amp field addr ξ β N m o ob part ρ cut
    cr si slow C L₀ L₁ V d₀ carrier G str r t fast slope T lift δₚ cost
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
  refine ⟨zero,draw,plateau 0,?_,?_,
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

#print axioms ReachedGaussianPartition.registered_guarded_symbol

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
  obtain ⟨χ,A,B,a,b,U,H,R₁,R₂,fields,_⟩ := E₀.registered_guarded_symbol R order p scalar step
    atoms par band prim F grid i l j ℓ J₀ positionPrice source F₁ H₁ grade bill guard np imm paid receipt
  exact ⟨χ,A,B,a,b,U,H,R₁,R₂,fields⟩

#print axioms ReachedGaussianPartition.registered_visit_symbol
def ReachedGaussianPartition.RegisteredVisitFiber [DecidableEq L]
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {e : ℝ}
    (band : e = blockExponent stage ∨ e = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count)
    (ℓ J₀ : ℕ) (positionPrice : ℝ)
    (bill : Fin (ℓ+1) → ℝ) (cap : ℝ) (raw : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    {D : Type*} [Fintype D] (source : D → X → ℝ) (guard : D → Set X) (U V₁ : D → M → Y) : Prop :=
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

    let initial := cap*max 0 (|amp|*positionPrice*(bill 0/(d₀:ℝ)^3))
    let revisit := cap*max 0 (|amp|*positionPrice*site.amplitude^(blockExponent stage/1024))
    let actual := Q.positions (raw.reweight (fun _ => jac*strength))
    let F := amp • (∑ q, U q)
    let H₁ := amp • (∑ q, V₁ q)
    actual.realPosition j = F ∧ actual.imagPosition j = H₁ ∧
    ∃ (χ : D → X → ℝ) (P₀ P₁ : D → SchwartzMap X ℂ)
      (a b : D → SchwartzMap X (StrongDual ℝ X)) (A B : D → M → Y) (R₁ R₂ : D → X → Y),
      (∀ q, E₀.RegisteredVisitData R order p scalar step atoms par band prim i l j ℓ J₀ positionPrice
        (source q) (U q) (V₁ q) bill (χ q) (P₀ q) (P₁ q) (a q) (b q) (A q) (B q) (R₁ q) (R₂ q) ∧
        RegisteredVisitFirstPosition ob J₀ δₚ (guard q) (A q) (B q) (positionPrice*(bill 0/(d₀:ℝ)))) ∧
      let A₀ := amp • (∑ q, A q)
      let B₀ := amp • (∑ q, B q)
      let mask := fun x => ∑ q, χ q x
      let cov := fun q => ordinaryReturnCovectors c d₀ β carrier (P₀ q) (P₁ q) (a q) (b q)
      let J := fun q z => χ q z • (cov q z).1
      let K := fun q z => χ q z • (cov q z).2
      ContDiff ℝ ∞ mask ∧
      (∀ x ∈ P.window ∩ ob.target,
        A₀ (ob.symm x) = amp • (mask x • fast r t x + ∑ q, T r t (χ q) (J q) x) ∧
        B₀ (ob.symm x) = amp • (mask x • fast t (-r) x + ∑ q, T t (-r) (χ q) (K q) x)) ∧
      (RegisteredDrawSampledGram room.normal m ξ c w β Q j step strength ∧
       (∀ x ∈ ob.target, RegisteredPackGram room.normal m ξ c w β Q j step strength
         (Q.positions (prim i l)) actual
         (E₀.registeredColumnMask R step w par.β ⟨i,l⟩ ∘ (ob.symm : X → M)) mask x) ∧
       let re := fun x => amp • (mask x • fast r t x)
       let im := fun x => amp • (mask x • fast t (-r) x)
       let realT := fun x => amp • (∑ q, T r t (χ q) (J q) x) + ∑ q, R₁ q x
       let imagT := fun x => amp • (∑ q, T t (-r) (χ q) (K q) x) + ∑ q, R₂ q x
       ∀ x, P.window ∩ ob.target ∈ 𝓝 x →
         registeredPackTail actual j ob re im x = registeredPackVelocity realT imagT x) ∧
      (ForcingJet J₀ δₚ ob.target ob.target (A₀ ∘ (ob.symm : X → M)) ((δₚ:ℝ)*initial) ∧
       ForcingJet J₀ δₚ ob.target ob.target (B₀ ∘ (ob.symm : X → M)) ((δₚ:ℝ)*initial)) ∧
      (ForcingJet J₀ δₚ ob.target ob.target ((F-A₀) ∘ (ob.symm : X → M)) ((δₚ:ℝ)*revisit) ∧
       ForcingJet J₀ δₚ ob.target ob.target ((H₁-B₀) ∘ (ob.symm : X → M)) ((δₚ:ℝ)*revisit)) ∧
      (ForcingJet J₀ δₚ ob.target ob.target (F ∘ (ob.symm : X → M)) ((δₚ:ℝ)*(initial+revisit)) ∧
       ForcingJet J₀ δₚ ob.target ob.target (H₁ ∘ (ob.symm : X → M)) ((δₚ:ℝ)*(initial+revisit))) ∧
      ∀ j₀ : ℕ, j₀+1 ≤ J₀ → ∀ z : Pos, (z:ℝ) ≤ δₚ →
        RegisteredClockJet j₀ z ob.target
          (registeredVisitVelocity ob F H₁ - registeredVisitVelocity ob A₀ B₀) revisit ∧
        ForcingJet j₀ z ob.target ob.target
          (actual.chartMean ob j - chartTensorField ob (physicalHermitianMeanTensor A₀ B₀).val)
          (2^j₀*((2*initial+revisit)*revisit))

theorem ReachedGaussianPartition.registered_visit_fiber [DecidableEq L]
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {e : ℝ}
    (band : e = blockExponent stage ∨ e = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count)
    (ℓ J₀ : ℕ) (positionPrice : ℝ)
    (bill : Fin (ℓ+1) → ℝ) (raw : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
    {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    (layout : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave layout cover)
    {C₀ β₀ η₀ : ℝ} {rate : ℝ≥0} (amount : cover.countRate = rate)
    (loss : (cover.loss:ℝ) = C₀*(β₀+η₀))
    (ticket : ∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*site.amplitude^(-(C₀*(β₀+η₀))) → (q:ℝ) ≤ site.amplitude^(-(4*C₀*(β₀+η₀))))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun c => (layout.origin c,idx c)))
    (live : Cut → Prop) (count : ℝ) :
    let D := {q : Cut // live q}
    let θ := (atoms i l).point j
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let P := (R i.val).packet
    let field := P.original loc.1
    let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key loc.1 θ).val)
    let w : Pos := ⟨Real.sqrt (site.amplitude^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cap := min (registeredClosedMultiplicity n (Fintype.card L))
      (site.amplitude^(-(4*C₀*(β₀+η₀))))
    ∀ (source : D → X → ℝ) (guard : D → Set X) (U V₁ : D → M → Y),
      raw.realPosition θ = ∑ q, U q → raw.imagPosition θ = ∑ q, V₁ q →
      (∀ q : D, (tsupport (layout.partition q.val)).Nonempty ∧
        RegisteredFineContribution site (owner i.val) (layout.origin q.val)
          (nativeGridCenter (origins (layout.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh)
          J₀ (⟨1,one_pos⟩ : Pos) count w c ξ (guard q) (U q) (V₁ q) ∧
        (∃ p : registeredFineSlotsUsed layout, p.val.1 = q.val) ∧
        E₀.RegisteredGuardedSymbol R order p scalar step atoms par band prim i l j ℓ J₀
          positionPrice (source q) (U q) (V₁ q) bill (guard q)) →
      E₀.RegisteredVisitFiber R order p scalar step atoms par band prim i l j ℓ J₀
        positionPrice bill cap raw source guard U V₁ := by
  intro D θ₁ loc₁ c₁ packet field₁ freq width cap source guard U V₁ re im each
  unfold ReachedGaussianPartition.RegisteredVisitFiber
  intro Q θ loc k c w jac room P strength amp field addr ξ β N m o ob part ρ cut
    cr si slow C L₀ L₁ V d₀ carrier G str r t fast slope T lift δₚ initial revisit actual F H₁
  have jacNN : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le w.property.le) n
  have ampEq : Real.sqrt (Q.weight j)*Real.sqrt (jac*strength) = amp := by
    unfold amp
    rw [Real.sqrt_mul jacNN,Real.sqrt_mul (Q.positive j).le]
    ring
  have left : actual.realPosition j = F := by
    change Real.sqrt (Q.weight j) • (Real.sqrt (jac*strength) • raw.realPosition θ₁) = _
    rw [re,smul_smul,ampEq]
  have right : actual.imagPosition j = H₁ := by
    change Real.sqrt (Q.weight j) • (Real.sqrt (jac*strength) • raw.imagPosition θ₁) = _
    rw [im,smul_smul,ampEq]
  choose χ P₀ P₁ a b A B R₁ R₂ piece using fun q => (each q).2.2.2
  refine ⟨left,right,χ,P₀,P₁,a,b,A,B,R₁,R₂,piece,?_⟩
  intro A₀ B₀ mask cov J K
  have aggregate := registered_visit_fiber_gram (site:=site) (phase:=phase) (wave:=wave)
    layout cover rooms (C₀:=C₀) (β:=β₀) (η:=η₀) amount loss ticket origins mesh idx distinct live
    o c ξ J₀ ⟨1,one_pos⟩ w count positionPrice amp (bill 0) (site.amplitude^(blockExponent stage/1024))
    guard U V₁ A B R₁ R₂ (by
      intro q
      obtain ⟨_,_,_,er,ei,jr,ji,_⟩ := (piece q).1
      exact ⟨(each q).1,(each q).2.1,(each q).2.2.1,(piece q).2,er,ei,jr,ji⟩)
  have pair (x : X) (hx : x ∈ P.window ∩ ob.target) (q : D) :
        A q (ob.symm x) = χ q x • fast r t x + T r t (χ q) (J q) x ∧
        B q (ob.symm x) = χ q x • fast t (-r) x + T t (-r) (χ q) (K q) x := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,live₀,_⟩ := (piece q).1
      exact live₀ x hx
  have sm : ContDiff ℝ ∞ mask := ContDiff.sum fun q _ => (piece q).1.2.2.2.2.2.2.2.1
  refine ⟨sm,?_,?_,aggregate.1,aggregate.2.1,aggregate.2.2.1,?_⟩
  · intro x hx
    constructor
    · simp only [A₀,Pi.smul_apply,Finset.sum_apply,fun q => (pair x hx q).1,
        Finset.sum_add_distrib,mask,Finset.sum_smul]
    · simp only [B₀,Pi.smul_apply,Finset.sum_apply,fun q => (pair x hx q).2,
        Finset.sum_add_distrib,mask,Finset.sum_smul]
  · have hc : c ∈ (E₀.equation R i).domain := by
      apply ((E₀.buffer i.val).2.trans inter_subset_left)
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp loc.2.property
    have dom : c ∈ room.normal.domain := P.inDomain (room.subset hc)
    have hob : ob ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have reg : ContDiffAt ℝ ∞ G c :=
      ((site.smooth (ob.symm c)).comp c
        (contMDiffAt_symm_of_mem_maximalAtlas hob (room.normal.inside dom))).contDiffAt
    have fq : m.frequency = ξ := by
      change room.ground.gate c • ξ = ξ
      rw [(room.ground.plateau c (subset_closure hc)).eq_of_nhds,one_smul]
    have nn : 0 ≤ strength := mul_nonneg (P.density k).property (le_max_left _ _)
    refine ⟨registered_draw_sampled_gram (w:=w) room.normal Q j step strength nn dom reg fq β,?_,?_⟩
    · intro x hx
      have da := ((E₀.registered_column_mask_smooth R step w par.β ⟨i,l⟩).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas hob)).contDiffOn.contDiffAt (ob.open_target.mem_nhds hx)
      exact registered_pack_gram room.normal w β Q j step strength (Q.positions (prim i l)) actual
        _ mask x hob dom reg fq nn hx (da.differentiableAt (by simp)) (sm.differentiable (by simp) x)
    intro re₀ im₀ realT imagT x hx
    have eu := registered_pack_fiber ob (P.window ∩ ob.target) U A χ
      (fun q => T r t (χ q) (J q)) R₁ amp (fast r t)
      (fun q y hy => (pair y hy q).1) (fun q => (piece q).1.2.2.2.1)
    have ev := registered_pack_fiber ob (P.window ∩ ob.target) V₁ B χ
      (fun q => T t (-r) (χ q) (K q)) R₂ amp (fast t (-r))
      (fun q y hy => (pair y hy q).2) (fun q => (piece q).1.2.2.2.2.1)
    unfold registeredPackTail
    rw [left,right]
    exact Prod.ext (eu.2 x hx) (ev.2 x hx)
  · intro j₀ hj z hz
    have part₁ := aggregate.2.2.2 j₀ hj z hz
    refine ⟨part₁.1,?_⟩
    unfold GlobalSamplingPrimary.chartMean
    rw [left,right]
    exact part₁.2

#print axioms ReachedGaussianPartition.registered_visit_fiber
end RegisteredGaugeFirstSymbol
end RegisteredJointCharges
end ActualPaidPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
