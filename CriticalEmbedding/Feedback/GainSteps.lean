import CriticalEmbedding.Feedback.KernelProjection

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
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section RegisteredPhysicalSlotSolve
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference SignedPencils.P04 Endpoint.InvoicePrimitives GlobalEmbedding.Upgrade
open SliceCoordinates Incidence.ActualCopies DirectedMasterFunding Matrix
open scoped AtlasParameterInstances
open scoped TensorProduct ComplexConjugate InnerProductSpace
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 4096
variable [DecidableEq L]
section RegisteredKernelProjection

section RegisteredGainSteps

/-- The first table is the request made by the two scalar slots. The
second is the extra table used by registered_signed_section_fee. -/
def registeredGainSlots (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (J : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic (J+2,J+1)).biUnion fun p => ids p.1 p.2

def registeredGainRequest (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (extra : ℕ → Finset (ℕ × ℕ)) (J : ℕ) : Finset (ℕ × ℕ) :=
  registeredGainSlots ids J ∪ extra J ∪ Finset.Iic (0,J+1)

/-- Starting at the final requested order, work backwards. The direct
real and imaginary sections need precisely the derivatives 0 through J+1. -/
def registeredGainOrder (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (extra : ℕ → Finset (ℕ × ℕ)) (J : ℕ) : ℕ → ℕ
  | 0 => J
  | k+1 => (registeredGainRequest ids extra (registeredGainOrder ids extra J k)).sup Prod.snd

theorem registered_gain_orders (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (extra : ℕ → Finset (ℕ × ℕ)) (J L : ℕ) :
    let grade := fun a : Fin (L+1) => registeredGainOrder ids extra J (L-a.val)
    grade (Fin.last L) = J ∧ ∀ a : Fin L,
      let rect := registeredGainRequest ids extra (grade a.succ)
      grade a.castSucc = rect.sup Prod.snd ∧ grade a.succ+1 ≤ grade a.castSucc ∧
      ∀ N : ℕ, (∀ p ∈ rect, p.2 ≤ N) ↔ grade a.castSucc ≤ N := by
  intro grade
  constructor
  · simp [grade,registeredGainOrder]
  intro a rect
  have eq : grade a.castSucc = rect.sup Prod.snd := by
    change registeredGainOrder ids extra J (L-a.val) = _
    rw [show L-a.val = L-(a.val+1)+1 from by omega,registeredGainOrder] <;> rfl
  rw [eq]
  refine ⟨rfl,?_,?_⟩
  · have mem : (0,grade a.succ+1) ∈ rect :=
      Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
    exact Finset.le_sup (f:=Prod.snd) mem
  intro N
  exact ⟨fun h => Finset.sup_le h,fun h p hp => (Finset.le_sup (f:=Prod.snd) hp).trans h⟩

/-- Separate the actual kernel cost into its scalar and complementary
inputs, without estimating the latter by the spectral gap twice. -/
theorem registered_gain_kernel_linear (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d width gate : Pos) (K C T shift cG G₀ price gap : ℝ) :
    let cost := fun a b => registeredKernelFee j ξ β J d width gate K C T shift cG G₀ a price gap b
    ∀ a b : ℝ, 0 ≤ b → cost a b = cost 1 0 * a + cost 0 1 * b := by
  intro cost a b nb
  let H := registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T
  let comp := registeredComplementFee j ξ J d C T shift H
  let off := fun s : ℝ => (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*
    (s*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K*price)*(2:ℝ)^J*((d:ℝ)/width*(1+gap⁻¹))))
  let grad := fun s : ℝ => s*((2:ℝ)^J*registeredCutCost j β J C T*price*((d:ℝ)/gate*(1+gap⁻¹)))
  let read := fun u v => max 0 (off v) + max 0 (grad v) + comp u + (2:ℝ)^J*‖Complex.I‖*comp u
  change read a b = read 1 0*a + read 0 1*b
  have oc : off b = b*off 1 := by unfold off; ring
  have gc : grad b = b*grad 1 := by unfold grad; ring
  have oz : off 0 = 0 := by simp [off]
  have gz : grad 0 = 0 := by simp [grad]
  have lin (t : ℝ) : comp t = comp 1*t := by
    dsimp only [comp,registeredComplementFee]
    ring
  have scale (x : ℝ) : max 0 (b*x) = b*max 0 x := by
    rw [mul_max_of_nonneg _ _ nb,mul_zero]
  dsimp only [read]
  rw [oc,gc,oz,gz,lin a,lin 0,scale,scale,max_self]
  ring

#print axioms registered_gain_orders
#print axioms registered_gain_kernel_linear

def registeredGainDirect {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (J : ℕ) (u v : SchwartzMap X (StrongDual ℝ K)) : ℝ :=
  (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l v) +
    ∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l u

def registeredGainSize (input : Fin 2 → SchwartzMap X ℂ) (req : Finset (ℕ × ℕ)) : ℝ :=
  ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)

/-- A single extension pays both scalar rectangles and both complementary
sums. In particular the sum over J+2 terms is not a supremum. -/
theorem registered_gain_rect_inputs {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (extra : ℕ → Finset (ℕ × ℕ)) (J : ℕ)
    (input : Fin 2 → SchwartzMap X ℂ) (u v : SchwartzMap X (StrongDual ℝ K))
    (A : Fin 2 → ℝ) (B C P : ℝ) :
    let rect := registeredGainRequest ids extra J
    let p := schwartzSeminormFamily ℂ X ℂ
    let q := schwartzSeminormFamily ℝ X (StrongDual ℝ K)
    (∀ i, (rect.sup p) (input i) ≤ A i * P) → (rect.sup q) u ≤ B*P → (rect.sup q) v ≤ C*P →
    registeredGainSize input (registeredGainSlots ids J) ≤ (∑ i, A i)*P ∧
      registeredGainSize input (extra J) ≤ (∑ i, A i)*P ∧
      registeredGainDirect J u v ≤ ((J+2:ℕ):ℝ)*(C+B)*P := by
  intro rect p q prices left right
  have size (s : Finset (ℕ × ℕ)) (hs : s ⊆ rect) :
      registeredGainSize input s ≤ (∑ i, A i)*P := by
    have incl : s.sup p ≤ rect.sup p := Finset.sup_mono hs
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (incl (input i)).trans (prices i)
  have direct (f : SchwartzMap X (StrongDual ℝ K)) {«D» : ℝ} (hf : (rect.sup q) f ≤ «D») :
      (∑ l ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 l f) ≤ ((J+2:ℕ):ℝ)*«D» := by
    have bound (l : ℕ) (hl : l ∈ Finset.range (J+2)) : SchwartzMap.seminorm ℝ 0 l f ≤ «D» := by
      have mem : (0,l) ∈ rect := Finset.mem_union_right _
        (Finset.mem_Iic.mpr (show (0,l) ≤ (0,J+1) from ⟨le_rfl,Nat.le_of_lt_succ (Finset.mem_range.mp hl)⟩))
      exact (Seminorm.le_finset_sup_apply (p:=q) (x:=f) mem).trans hf
    exact (Finset.sum_le_sum bound).trans_eq (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])
  refine ⟨size _ (fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)),
    size _ (fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)),?_⟩
  exact (add_le_add (direct v right) (direct u left)).trans_eq (by ring)

/-- One coefficient multiplying the previous weighted basis bill.
Its two factors are computed by the very same kernel formula at the
two unit inputs. The action constant is the one from the signed section. -/
def registeredGainStep (cost : ℝ → ℝ → ℝ) (J : ℕ) (Ksec Kact h₀ η E «D» : ℝ) : ℝ :=
  max 0 (cost 1 0) * (|(2:ℝ)|⁻¹*Ksec *
    («D» + ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*h₀^(-η)*E))) +
    max 0 (cost 0 1) * E

theorem registered_gain_step_price {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d width gate : Pos) (s C T shift cG G₀ price gap : ℝ)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (extra : ℕ → Finset (ℕ × ℕ))
    (input : Fin 2 → SchwartzMap X ℂ) (u v : SchwartzMap X (StrongDual ℝ K))
    (Ksec Kact h₀ η E «D» P sectionFee : ℝ)
    (ns : 0 ≤ Ksec) (na : 0 ≤ Kact) (hp : 0 < h₀) (nn : 0 ≤ sectionFee) :
    let cost := fun a b => registeredKernelFee j ξ β J d width gate s C T shift cG G₀ a price gap b
    let size := registeredGainSize input (registeredGainSlots ids J)
    let action := Kact*h₀^(-η)*registeredGainSize input (extra J)
    let direct := registeredGainDirect J u v
    sectionFee ≤ |(2:ℝ)|⁻¹*Ksec * (direct +
      ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*action) →
    (size ≤ E*P ∧ registeredGainSize input (extra J) ≤ E*P ∧ direct ≤ «D»*P) →
    cost sectionFee size ≤ registeredGainStep cost J Ksec Kact h₀ η E «D» * P := by
  intro cost size action direct sectionBound rows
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
  have lin : cost sectionFee size = cost 1 0 * sectionFee + cost 0 1 * size :=
    registered_gain_kernel_linear j ξ β J d width gate s C T shift cG G₀ price gap sectionFee size pos
  rw [lin]
  exact (add_le_add (mul_le_mul (le_max_right 0 _) limit nn (le_max_left _ _))
    (mul_le_mul (le_max_right 0 _) rows.1 pos (le_max_left _ _))).trans_eq
      (by unfold registeredGainStep; ring)

#print axioms registered_gain_rect_inputs
#print axioms registered_gain_step_price


/-- Apply the backward request to the actual harmonic remainder. The
Schwartz field, its support, the two tests and the identity on every
subsequent plateau are retained unchanged. -/
theorem MaterialHaarRoom.registered_kernel_step_input
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (d : Pos) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    {z : X} {radius : ℝ} (held : tsupport χ ⊆ ball z radius)
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (tests : Fin 2 → (N₁.row c).ker) {J : ℕ} {fee : I → ℝ} :
    let K := (N₁.row c).ker
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' ball z radius
    let Z := x ⁻¹' tsupport χ
    let R := max 1 ((radius+dist z c)/(d:ℝ))
    let rem := fun y q => P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ K ℂ (basis.coord i).toContinuousLinearMap
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
    (∀ i, ForcingJet J ⟨1,zero_lt_one⟩ O O (fun y => rem y (basis i)) (fee i)) →
    ∃ F : SchwartzMap X (K →L[ℝ] ℂ),
      let input := fun j => SchwartzMap.postcompCLM (evaluate j) F
      let u := SchwartzMap.postcompCLM re F
      let v := SchwartzMap.postcompCLM im F
      tsupport (F : X → K →L[ℝ] ℂ) ⊆ Z ∧
      (∀ y q, F y q = -rem y q) ∧
      (∀ i y, input i y = (u y (tests i) : ℂ) + Complex.I * (v y (tests i) : ℂ)) ∧
      (∀ θ : X → ℝ, (∀ w ∈ tsupport χ, θ w = 1) → ∀ y q,
        (θ (x y) : ℂ) * ((u y q : ℂ) + Complex.I * (v y q : ℂ)) = -rem y q) ∧
      ∀ (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (extra : ℕ → Finset (ℕ × ℕ)) (m : ℕ),
        let rect := registeredGainRequest ids extra m
        rect.sup Prod.snd ≤ J →
        let price := R^(rect.sup Prod.fst)*(∑ i, ‖attach i‖ * fee i)
        let E := ∑ i, ‖evaluate i‖
        let «D» := ((m+2:ℕ):ℝ)*(‖im‖+‖re‖)
        registeredGainSize input (registeredGainSlots ids m) ≤ E*price ∧
          registeredGainSize input (extra m) ≤ E*price ∧ registeredGainDirect m u v ≤ «D»*price := by
  intro K x O Z R rem attach evaluate re im paid
  obtain ⟨F,supp,read,link,gate,prices⟩ := P.registered_kernel_next_source std j c hc t d
    A B a b χ reg compact held basis tests paid
  refine ⟨F,?_⟩
  intro input u v
  refine ⟨supp,read,link,gate,?_⟩
  intro ids extra m rect ord price E «D»
  obtain ⟨left,realPart,imagPart⟩ := prices rect ord
  have eq : (∑ i, ‖attach i‖*(R^(rect.sup Prod.fst)*fee i)) = price := by
    unfold price
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact registered_gain_rect_inputs ids extra m input u v (fun i => ‖evaluate i‖) ‖re‖ ‖im‖ price
    (fun i => (left i).trans_eq (congrArg (fun t => ‖evaluate i‖*t) eq))
    (realPart.trans_eq (congrArg (fun t => ‖re‖*t) eq))
    (imagPart.trans_eq (congrArg (fun t => ‖im‖*t) eq))

#print axioms MaterialHaarRoom.registered_kernel_step_input

set_option maxHeartbeats 9500000 in
/-- The leading packet is given independently of the forced solves. Its
measured seminorms can enter the common two-column estimate directly. -/
theorem registered_primary_rectangle (A B : SchwartzMap X ℂ) :
    let ids := fun k l : ℕ => ({(k,l)} : Finset (ℕ × ℕ))
    let input : Fin 2 → SchwartzMap X ℂ := ![A,B]
    ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      1*1*1*(1+(1:ℝ)⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i) := by
  intro ids input k l
  have heq : (ids k l).sup (schwartzSeminormFamily ℂ X ℂ) = SchwartzMap.seminorm ℂ k l := by
    rw [show ids k l = {(k,l)} from rfl,Finset.sup_singleton] <;> rfl
  rw [heq,Fin.sum_univ_two]
  change _ ≤ 1*1*1*(1+(1:ℝ)⁻¹)*(SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B)
  have hA := apply_nonneg (SchwartzMap.seminorm ℂ k l) A
  have hB := apply_nonneg (SchwartzMap.seminorm ℂ k l) B
  rw [inv_one]
  linarith

#print axioms registered_primary_rectangle

set_option maxHeartbeats 28000000 in
/-- Compute the first feedback source from the masked primary profile.
The negative residual, support and rectangle for the next solve refer
to the same Schwartz function. -/
theorem MaterialHaarRoom.registered_primary_start
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (χ : X → ℝ) (compact : HasCompactSupport χ)
    {J ord : ℕ} {Z : Set X} {mesh : Pos} {y₀ : X} {r ℓ Δ cG G₀ R₀ R_B F₀ E₀ C : ℝ}
    (room : ball y₀ r ⊆ P.window) (sample : ball y₀ r ⊆ Z) (held : tsupport χ ⊆ ball y₀ r)
    (metric : ∀ z ∈ P.window ∩ chart.target, N₁.metric z = N₁.metric c)
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : J+1 ≤ ord) (ell : 0 < ℓ) (hc : 0 < cG)
    (reg : ContDiff ℝ ∞ χ) (cut : ForcingJet (J+1) mesh univ univ χ C) :
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let physical := field.angular.physical addr (field.inside c center t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let raw := field.angular.hessian addr
    let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let B := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    Module.finrank ℝ sym.ker = 2 →
    ∃ K F : ℝ, 0 ≤ K ∧ 0 ≤ F ∧ ∀ (d : Pos), (d:ℝ) ≤ 1 → ∀ z ∈ ball y₀ r,
    let U := ball y₀ r
    let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let clock := registeredProjectionScale J (R₀*Δ)*ℓ
    let w := max (d:ℝ) clock
    let total := (max 1 (w/clock))^(J+1)*F
    let drift := max ((r+dist y₀ z)/w) ((d:ℝ)/w)*total + ‖proj z-proj c‖
    let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
    let mask := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(J+1)*C
    ForcingJet J d O O (proj ∘ x) total ∧
    ForcingJet J d O O (fun y => proj (x y)-proj c) drift ∧
    ∀ scale : ℂ,
    let zero : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ) := 0
    let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
    let r₀ := SchwartzMap.postcompCLM re zero
    let s₀ := SchwartzMap.postcompCLM im zero
    let T := mixedStressRangeSection N₁.stress (N₁.row c) ξ
    ∃ (A : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)),
      (∀ y, A y = scale * (physicalSchwartzChirp 2 0 B y *
        (Real.exp (-Q y y) : ℂ))) ∧
      (∀ y q, P.ordinaryKernelAction j c t 2 A 0 y q +
        Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) = zero y q) ∧
      let H := P.ordinaryKernelAction j c t 2 A 0
      let er := r₀-SchwartzMap.postcompCLM re H
      let ei := s₀-SchwartzMap.postcompCLM im H
      let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
      a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T ei ∧
      b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T er ∧
      (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
      (∀ k l : ℕ,
        SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
        SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      let ids := fun k l : ℕ => ({(k,l)} : Finset (ℕ × ℕ))
      let fee := fun _ _ : ℕ => (1:ℝ)
      let input : Fin 2 → SchwartzMap X ℂ := ![A,0]
      let invFee := price
      let u : ℝ := 1
      let v : ℝ := 1
      let gap : ℝ := 1
      let out := Finset.Iic (J+2,J+1)
      let req := out.biUnion fun i => ids i.1 i.2
      let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
      let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i ei) +
        ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i er)
      let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
      let fixed := fun i : I =>
        let ev := ContinuousLinearMap.apply ℝ S (basis i).val
        (registeredKernelFee N₁.stress ξ β J d ⟨1,zero_lt_one⟩ gate K mask
            (‖ev‖*total) (‖ev‖*drift) cG row sectionFee price gap size)
      let rem := fun y q => P.ordinaryDoubleKernelRemainder j c y t q d A 0 a b χ
      let attach := fun i => ContinuousLinearMap.smulRightL ℝ (N₁.row c).ker ℂ (basis.coord i).toContinuousLinearMap
      let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
      let R := max 1 ((r+dist y₀ c)/(d:ℝ))
      (∀ i, ForcingJet J ⟨1,zero_lt_one⟩ O O (fun y => rem y (basis i)) (fixed i)) ∧
      ∃ F : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ),
        let input := fun j => SchwartzMap.postcompCLM (evaluate j) F
        let u := SchwartzMap.postcompCLM re F
        let v := SchwartzMap.postcompCLM im F
        tsupport (F : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆ x ⁻¹' tsupport χ ∧
        (∀ y q, F y q = -rem y q) ∧
        (∀ i y, input i y = (u y (tests i) : ℂ) + Complex.I * (v y (tests i) : ℂ)) ∧
        (∀ θ : X → ℝ, (∀ w ∈ tsupport χ, θ w = 1) → ∀ y q,
          (θ (x y) : ℂ) * ((u y q : ℂ) + Complex.I * (v y q : ℂ)) = -rem y q) ∧
        ∀ (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (extra : ℕ → Finset (ℕ × ℕ)) (m : ℕ),
          let rect := registeredGainRequest ids extra m
          rect.sup Prod.snd ≤ J →
          let price := R^(rect.sup Prod.fst)*(∑ i, ‖attach i‖ * fixed i)
          let E := ∑ i, ‖evaluate i‖
          let «D» := ((m+2:ℕ):ℝ)*(‖im‖+‖re‖)
          registeredGainSize input (registeredGainSlots ids m) ≤ E*price ∧
            registeredGainSize input (extra m) ≤ E*price ∧ registeredGainDirect m u v ≤ «D»*price := by

  intro field addr ξ β sym physical tests raw Q B rank
  obtain ⟨K,F,kp,fp,all⟩ := P.registered_kernel_on_ball_gain_unit j c center t
    (fun i => basis i) χ compact room sample held metric geo order ell hc cut
  refine ⟨K,F,kp,fp,?_⟩
  intro d small z hz U proj x O clock w total drift gate mask
  obtain ⟨first,second,buy⟩ := all d small z hz
  refine ⟨first,second,?_⟩
  intro scale zero re im r₀ s₀ T
  obtain ⟨A,a,b,value,solved,af,bf,back,pricing⟩ :=
    P.registered_primary_profile j c center t scale rank
  refine ⟨A,a,b,value,solved,?_⟩
  intro H er ei price
  refine ⟨af,bf,back,pricing,?_⟩
  intro ids fee input invFee u v gap out req size cost sectionFee row fixed rem attach evaluate R
  have jets : ∀ i, ForcingJet J ⟨1,zero_lt_one⟩ O O (fun y => rem y (basis i)) (fixed i) :=
    buy A 0 a b ids fee (fun _ _ => zero_le_one) input er ei (invFee:=invFee) pricing
      (u:=1) (v:=1) (gap:=1) zero_le_one zero_le_one one_pos (registered_primary_rectangle A 0)
  exact ⟨jets,P.registered_kernel_step_input std j c center t d A 0 a b χ reg compact held
    basis tests (J:=J) (fee:=fixed) jets⟩

#print axioms MaterialHaarRoom.registered_primary_start

set_option maxHeartbeats 6500000 in
/-- Realize the kernel reading as the two actual covector stresses.
This applies to the unforced profile and to every later correction. -/
theorem MaterialHaarRoom.registered_primary_link
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc) (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c y : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (q : (N₁.row c).ker) (d : ℝ) (hd : 0 < d) (A B : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)

    (reg : ContDiff ℝ ∞ χ) (input next : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) :
    let field := P.original j
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let x := c+d • y
    let G := F₁ ∘ (chart.symm : X → M)
    let k := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
    let φ := fun _ : Unit => fun z => ξ (z-c)
    let wave := fun _ : Unit => d^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    let H := (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x k : ℂ) +
      Complex.I*(homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x k : ℂ)
    P.ordinaryKernelAction j c t 2 A B y q +
      Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) = input y q →
    next y q = -P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ →
    H = carrier x * ((χ x : ℂ) * input y q - next y q) := by
  intro field pt ξ β sym x G k φ wave carrier cov H solved feedback
  have raw := P.ordinary_double_kernel_strain_error std j c y hc t q d hd A B a b χ
    () φ wave c rfl Filter.EventuallyEq.rfl (reg.differentiable (by simp) x)
  change H - carrier x*(χ x : ℂ)*(P.ordinaryKernelAction j c t 2 A B y q +
      Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ))) =
      carrier x * P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ at raw
  rw [solved] at raw
  rw [feedback,sub_neg_eq_add,sub_eq_iff_eq_add.mp raw]
  ring

#print axioms MaterialHaarRoom.registered_primary_link

/-- Choose one compatible infinite sequence. A finite prefix uses only
the windows indexed by that prefix. -/
private theorem registered_primary_recursion
    {D₀ A₀ B₀ : Type*} [Zero D₀]
    (R : ℕ → D₀ → D₀ → A₀ → A₀ → B₀ → B₀ → Prop)
    (step : ∀ i f, (i = 0 → f = 0) → ∃ g A B a b, R i f g A B a b) :
    ∃ (f : ℕ → D₀) (A B : ℕ → A₀) (a b : ℕ → B₀),
      f 0 = 0 ∧ ∀ i, R i (f i) (f (i+1)) (A i) (B i) (a i) (b i) := by
  classical
  have all (i : ℕ) (x : D₀) := step i (if i = 0 then 0 else x) (by intro hi; rw [if_pos hi])
  choose g A B a b good using all
  let f : ℕ → D₀ := Nat.rec (motive:=fun _ => D₀) 0 g
  refine ⟨f,fun i => A i (f i),fun i => B i (f i),fun i => a i (f i),fun i => b i (f i),rfl,?_⟩
  intro i
  have eq : (if i = 0 then 0 else f i) = f i := by
    split
    · subst i
      rfl
    · rfl
  have h := good i (f i)
  rw [eq] at h
  exact h


set_option maxHeartbeats 75000000 in
/-- Start with the prescribed homogeneous Gaussian and force every
subsequent solve by the negative of the preceding measured remainder.
Both columns retain their actual section and all moment prices. -/
abbrev MaterialHaarRoom.RegisteredPrimarySeriesPriceAt
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids₀ : ℕ → ℕ → Finset (ℕ × ℕ)) (fee₀ : ℕ → ℕ → ℝ) : Prop :=
    (∀ k l, 0 ≤ fee₀ k l) ∧
    ∀ (χ : ℕ → X → ℝ) (compact : ∀ i, HasCompactSupport (χ i))
    (J₀ : ℕ → ℕ) {ord : ℕ} {Z : Set X} {mesh : Pos} {y₀ : X} {r ℓ Δ cG G₀ R₀ R_B F₀ E₀ C : ℝ}
    (room : ball y₀ r ⊆ P.window) (sample : ball y₀ r ⊆ Z) (held : ∀ i, tsupport (χ i) ⊆ ball y₀ r)
    (metric : ∀ z ∈ P.window ∩ chart.target, N₁.metric z = N₁.metric c)
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : ∀ i, J₀ i+1 ≤ ord) (ell : 0 < ℓ) (hc : 0 < cG)
    (reg : ∀ i, ContDiff ℝ ∞ (χ i)) (cut : ∀ i, ForcingJet (J₀ i+1) mesh univ univ (χ i) C),
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let physical := field.angular.physical addr (field.inside c center t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    let raw := field.angular.hessian addr
    let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let chirp := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    Module.finrank ℝ sym.ker = 2 →
    ∃ K₀ F₀' : ℕ → ℝ, (∀ i, 0 ≤ K₀ i) ∧ (∀ i, 0 ≤ F₀' i) ∧
    ∀ (d : Pos), (d:ℝ) ≤ 1 → ∀ z ∈ ball y₀ r, ∀ scale : ℂ,
    let R := fun (p : ℕ) (src dst : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
        (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) =>
      let J := J₀ p
      let K := K₀ p
      let F := F₀' p
      let mask₀ := χ p
      let U := ball y₀ r
      let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
      let x := fun y : X => c+(d:ℝ) • y
      let O := x ⁻¹' U
      let clock := registeredProjectionScale J (R₀*Δ)*ℓ
      let w := max (d:ℝ) clock
      let total := (max 1 (w/clock))^(J+1)*F
      let drift := max ((r+dist y₀ z)/w) ((d:ℝ)/w)*total + ‖proj z-proj c‖
      let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
      let mask := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(J+1)*C
      ForcingJet J d O O (proj ∘ x) total ∧
      ForcingJet J d O O (fun y => proj (x y)-proj c) drift ∧
      (p = 0 → B = 0 ∧ ∀ y, A y = scale * (physicalSchwartzChirp 2 0 chirp y *
        (Real.exp (-Q y y) : ℂ))) ∧
      (∀ y q, P.ordinaryKernelAction j c t 2 A B y q +
        Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) = src y q) ∧
      let ids := if p = 0 then fun k l => ({(k,l)} : Finset (ℕ × ℕ)) else ids₀
      let fee := if p = 0 then fun _ _ => (1:ℝ) else fee₀
      let input : Fin 2 → SchwartzMap X ℂ := if p = 0 then ![A,B] else
        fun i => SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests i)) src
      let u := if p = 0 then 1 else 1+ordinaryPrimitiveGramPrice 2 W
      let v := if p = 0 then 1 else (1+ordinaryPhysicalRowPrice 2 W)^2
      let gap₁ := if p = 0 then 1 else gap
      (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
        fee k l*u*v*(1+gap₁⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
      let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
      let r₀ := SchwartzMap.postcompCLM re src
      let s₀ := SchwartzMap.postcompCLM im src
      let T := mixedStressRangeSection N₁.stress (N₁.row c) ξ
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r₀-SchwartzMap.postcompCLM re H
      let ei := s₀-SchwartzMap.postcompCLM im H
      let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
      a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T ei ∧
      b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T er ∧
      (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
      (∀ k l : ℕ,
        SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
        SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      let invFee := price
      let out := Finset.Iic (J+2,J+1)
      let req := out.biUnion fun i => ids i.1 i.2
      let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
      let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i ei) +
        ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i er)
      let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
      let fixed := fun i : I =>
        let ev := ContinuousLinearMap.apply ℝ S (basis i).val
        (registeredKernelFee N₁.stress ξ β J d ⟨1,zero_lt_one⟩ gate K mask
            (‖ev‖*total) (‖ev‖*drift) cG row sectionFee price gap₁ size)
      let rem := fun y q => P.ordinaryDoubleKernelRemainder j c y t q d A B a b mask₀
      let attach := fun i => ContinuousLinearMap.smulRightL ℝ (N₁.row c).ker ℂ (basis.coord i).toContinuousLinearMap
      let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
      let R := max 1 ((r+dist y₀ c)/(d:ℝ))
      (∀ i, ForcingJet J ⟨1,zero_lt_one⟩ O O (fun y => rem y (basis i)) (fixed i)) ∧
        let input := fun j => SchwartzMap.postcompCLM (evaluate j) dst
        let u := SchwartzMap.postcompCLM re dst
        let v := SchwartzMap.postcompCLM im dst
        tsupport (dst : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆ x ⁻¹' tsupport mask₀ ∧
        (∀ y q, dst y q = -rem y q) ∧
        (∀ i y, input i y = (u y (tests i) : ℂ) + Complex.I * (v y (tests i) : ℂ)) ∧
        (∀ θ : X → ℝ, (∀ w ∈ tsupport mask₀, θ w = 1) → ∀ y q,
          (θ (x y) : ℂ) * ((u y q : ℂ) + Complex.I * (v y q : ℂ)) = -rem y q) ∧
        ∀ (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (extra : ℕ → Finset (ℕ × ℕ)) (m : ℕ),
          let rect := registeredGainRequest ids extra m
          rect.sup Prod.snd ≤ J →
          let price := R^(rect.sup Prod.fst)*(∑ i, ‖attach i‖ * fixed i)
          let E := ∑ i, ‖evaluate i‖
          let «D» := ((m+2:ℕ):ℝ)*(‖im‖+‖re‖)
          registeredGainSize input (registeredGainSlots ids m) ≤ E*price ∧
            registeredGainSize input (extra m) ≤ E*price ∧ registeredGainDirect m u v ≤ «D»*price
    ∃ (src : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
      (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)),
      src 0 = 0 ∧ (∀ p, R p (src p) (src (p+1)) (A p) (B p) (a p) (b p)) ∧
    ∀ (L₀ : ℕ), (∀ i < L₀, ∀ w ∈ tsupport (χ i), χ (i+1) w = 1) →
    ∀ (y : X) (q : (N₁.row c).ker),
    let x := c+(d:ℝ) • y
    let G := F₁ ∘ (chart.symm : X → M)
    let k := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
    let φ := fun _ : Unit => fun w => ξ (w-c)
    let wave := fun _ : Unit => (d:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let cov := fun i => ordinaryReturnCovectors c d β carrier (A i) (B i) (a i) (b i)
    let H := fun i => (homogeneousStress N₁.stress G (fun w ↦ χ i w • (cov i w).1) x k : ℂ) +
      Complex.I*(homogeneousStress N₁.stress G (fun w ↦ χ i w • (cov i w).2) x k : ℂ)
    (∑ i ∈ Finset.range (L₀+1), H i) = -(carrier x * src (L₀+1) y q)

abbrev MaterialHaarRoom.RegisteredPrimarySeriesAt
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids₀ : ℕ → ℕ → Finset (ℕ × ℕ)) : Prop :=
    ∃ fee₀ : ℕ → ℕ → ℝ, MaterialHaarRoom.RegisteredPrimarySeriesPriceAt P j c center t basis ε ids₀ fee₀

set_option maxHeartbeats 75000000 in
theorem MaterialHaarRoom.registered_primary_series_prepaid
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    {floor cap ε : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    :
    let ids₀ := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h)).choose
    let fee₀ := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h) floor cap lower upper).choose
    MaterialHaarRoom.RegisteredPrimarySeriesPriceAt P j c center t basis ε ids₀ fee₀ := by
  classical
  intro ids₀ fee₀
  unfold MaterialHaarRoom.RegisteredPrimarySeriesPriceAt
  let priced := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h) floor cap lower upper)
  have nn := priced.choose_spec.1
  have inverse := priced.choose_spec.2
  refine ⟨nn,?_⟩
  intro χ compact J₀ ord Z mesh y₀ r ℓ Δ cG G₀ R₀ R_B F₀ E₀ C room sample held metric geo
    order ell hc reg cut field addr ξ β sym physical tests pair W gap raw Q chirp rank
  have banks (i : ℕ) := P.registered_kernel_on_ball_gain_unit j c center t
    (fun k => basis k) (χ i) (compact i) room sample (held i) metric geo (order i) ell hc (cut i)
  choose K₀ F₀' nk nf kernels using banks
  refine ⟨K₀,F₀',nk,nf,?_⟩
  intro d small z hz scale R
  have step : ∀ p src, (p = 0 → src = 0) → ∃ dst A B a b, R p src dst A B a b := by
    intro p src initial
    obtain ⟨proj,change₀,buy⟩ := kernels p d small z hz
    by_cases hp : p = 0
    · have init := initial hp
      subst src
      subst p
      obtain ⟨A,a,b,value,solved,af,bf,back,pricing⟩ :=
        P.registered_primary_profile j c center t scale rank
      have jet := buy A 0 a b (fun k l => {(k,l)}) (fun _ _ => 1) (fun _ _ => zero_le_one)
        ![A,0] _ _ pricing (u:=1) (v:=1) (gap:=1) zero_le_one zero_le_one one_pos
        (registered_primary_rectangle A 0)
      obtain ⟨dst,paidDst⟩ := P.registered_kernel_step_input std j c center t d A 0 a b
        (χ 0) (reg 0) (compact 0) (held 0) basis tests (J:=J₀ 0) jet
      exact ⟨dst,A,0,a,b,proj,change₀,fun _ => ⟨rfl,value⟩,solved,registered_primary_rectangle A 0,
        af,bf,back,pricing,jet,paidDst⟩
    · obtain ⟨A,B,a,b,cost,solved,af,bf,back,pricing⟩ :=
        inverse P j c center t pos sel paid rank src
      have gapPos : 0 < gap := mul_pos (by norm_num : (0:ℝ) < 2)
        (mul_pos (abs_pos.mpr (P.pure_draw_transport j c center t pos sel).1.ne) pos)
      have hu : 0 ≤ 1+ordinaryPrimitiveGramPrice 2 W := by
        dsimp only [ordinaryPrimitiveGramPrice]
        positivity
      have jet := buy A B a b ids₀ fee₀ nn
        (fun i => SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests i)) src)
        _ _ pricing hu (sq_nonneg (1+ordinaryPhysicalRowPrice 2 W)) gapPos cost
      obtain ⟨dst,paidDst⟩ := P.registered_kernel_step_input std j c center t d A B a b
        (χ p) (reg p) (compact p) (held p) basis tests (J:=J₀ p) jet
      refine ⟨dst,A,B,a,b,?_⟩
      simp only [R,if_neg hp]
      exact ⟨proj,change₀,fun h => (hp h).elim,solved,cost,af,bf,back,pricing,jet,paidDst⟩

  obtain ⟨src,A,B,a,b,init,record⟩ := registered_primary_recursion R step
  refine ⟨src,A,B,a,b,init,record,?_⟩
  intro L₀ nested y q x G k φ wave carrier cov H
  have one (i : ℕ) (hi : i ≤ L₀) : (χ i x : ℂ) * src i y q = src i y q := by
    cases i with
    | zero => rw [init]; change (χ 0 x : ℂ)*0 = 0; ring
    | succ i =>
      by_cases active : x ∈ tsupport (χ i)
      · rw [nested i hi x active,Complex.ofReal_one,one_mul]
      · have support : tsupport (src (Nat.succ i) : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
            (fun y : X => c+(d:ℝ) • y) ⁻¹' tsupport (χ i) :=
          (record i).2.2.2.2.2.2.2.2.2.2.1
        have off : y ∉ tsupport (src (Nat.succ i) : X → (N₁.row c).ker →L[ℝ] ℂ) :=
          fun h => active (support h)
        rw [image_eq_zero_of_notMem_tsupport off,ContinuousLinearMap.zero_apply,mul_zero]
  have actual (i : ℕ) (hi : i ≤ L₀) :
      H i = carrier x * (src i y q - src (i+1) y q) := by
    have solved := (record i).2.2.2.1
    have next := (record i).2.2.2.2.2.2.2.2.2.2.2.1
    have eq := P.registered_primary_link std j c y center t q d d.property
      (A i) (B i) (a i) (b i) (χ i) (reg i) (src i) (src (i+1)) (solved y q) (next y q)
    exact eq.trans (congrArg (fun v : ℂ => carrier x * (v - src (i+1) y q)) (one i hi))
  have telescopes (m : ℕ) (hm : m ≤ L₀+1) :
      (∑ i ∈ Finset.range m, H i) = -(carrier x * src m y q) := by
    induction m with
    | zero =>
      rw [Finset.range_zero,Finset.sum_empty,init]
      change (0:ℂ) = -(carrier x*0)
      ring
    | succ m ih =>
      rw [Finset.sum_range_succ,ih (by omega),actual m (by omega)]
      ring
  exact telescopes (L₀+1) le_rfl

#print axioms MaterialHaarRoom.registered_primary_series_prepaid

set_option maxHeartbeats 75000000 in
theorem MaterialHaarRoom.registered_primary_series_uniform
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    {floor cap ε : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    :
    let ids₀ := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h)).choose
    MaterialHaarRoom.RegisteredPrimarySeriesAt P j c center t basis ε ids₀ := by
  intro ids₀
  exact ⟨(exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h) floor cap lower upper).choose,
    P.registered_primary_series_prepaid std j c center t basis lower upper pos sel paid⟩

#print axioms MaterialHaarRoom.registered_primary_series_uniform

set_option maxHeartbeats 75000000 in
theorem MaterialHaarRoom.registered_primary_series
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    {floor cap ε : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    :
    ∃ ids₀ : ℕ → ℕ → Finset (ℕ × ℕ),
      MaterialHaarRoom.RegisteredPrimarySeriesAt P j c center t basis ε ids₀ := by
  exact ⟨(exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h)).choose,
    P.registered_primary_series_uniform std j c center t basis lower upper pos sel paid⟩

#print axioms MaterialHaarRoom.registered_primary_series

set_option maxHeartbeats 7500000 in
/-- Place a primary slot with zero inhomogeneous forcing. The amplitude
and complementary columns are the ones in the kernel calculation. -/
theorem MaterialHaarRoom.registered_primary_place
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    (χ : X → ℝ) (regularχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ)
    (insideχ : tsupport χ ⊆ P.window ∩ chart.target)
    (d : ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let φ := fun _ : Unit => fun w => ξ (w-c)
    let wave := fun _ : Unit => d^2
    let label := Finsupp.single () (2 : ℤ)
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (U V : M → Y),
      ContMDiff IM 𝓘(ℝ,Y) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω χ
        (ordinaryReturnCovectors c d β carrier A B a b) carrier 0 0 U V ∧
      ∀ z ∈ Ω, ∀ u w : X,
        let v := N₁.stress.symm (symmetricSquareProduct X u w)
        let k := metricKernelProjection (N₁.metric z) (N₁.row z) v
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I := IM) σ₁ F₁ f) z
        ((strain U : ℝ) : ℂ) + Complex.I*((strain V : ℝ) : ℂ) =
          2 * ((homogeneousStress N₁.stress G (fun y ↦ χ y • (cov y).1) z k : ℂ) +
            Complex.I * (homogeneousStress N₁.stress G (fun y ↦ χ y • (cov y).2) z k : ℂ)) := by
  classical
  intro Ω field addr ξ β φ wave label carrier G str metric geo
  have op : IsOpen Ω := P.openWindow.inter chart.open_target
  have regφ : ContDiffOn ℝ ∞ (φ ()) Ω :=
    (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have angle : carrier = fun z ↦ Complex.exp (Complex.I*((((2:ℤ):ℝ) * φ () z / wave () : ℝ) : ℂ)) := by
    funext z
    have value := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp label φ wave) z
    simpa [carrier,materialIntegerPhase,label,Finsupp.prod] using value
  have frequency : ContDiffOn ℝ ∞ carrier Ω := by
    rw [angle]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul regφ).div_const _))).cexp
  have positive := N₁.positive c (P.inDomain hc)
  obtain ⟨U,V,su,sv,ku,kv,germs,read⟩ := registeredSlotCovectors_placed F₁ sF chart he
    N₁.stress (N₁.metric c) positive nonzero c d β carrier A B a b χ 0 0 N₁.frame str
    op inter_subset_right compactχ insideχ Subset.rfl (fun _ _ _ => ⟨rfl,rfl⟩)
    frequency regularχ.contDiffOn contDiffOn_const contDiffOn_const geo
  refine ⟨U,V,su,sv,ku,kv,germs,?_⟩
  intro z hz u w v k cov strain
  have row := normalChart_physical_shape N₁ z (P.inDomain hz.1)
    (geo.smooth.contDiffAt (op.mem_nhds hz))
  simpa [k,metric z hz,row] using read z hz u w

#print axioms MaterialHaarRoom.registered_primary_place

set_option maxHeartbeats 12000000 in
/-- Compare the strain of the actual finite sum to its last projected
source. The remaining projection drift has an independent order. -/
theorem MaterialHaarRoom.registered_primary_lift
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    (χ : ℕ → X → ℝ) (reg : ∀ i, ContDiff ℝ ∞ (χ i)) (compact : ∀ i, HasCompactSupport (χ i))
    (held : ∀ i, tsupport (χ i) ⊆ P.window ∩ chart.target) (d : ℝ)
    (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let φ := fun _ : Unit => fun w => ξ (w-c)
    let wave := fun _ : Unit => d^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let cov := fun i => ordinaryReturnCovectors c d β carrier (A i) (B i) (a i) (b i)
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ U V : ℕ → M → Y,
      (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) ∧ (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V i)) ∧
      (∀ i, tsupport (U i) ⊆ chart.symm '' tsupport (χ i)) ∧
      (∀ i, tsupport (V i) ⊆ chart.symm '' tsupport (χ i)) ∧
      (∀ i, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω (χ i)
        (cov i) carrier 0 0 (U i) (V i)) ∧
      ∀ I : Finset ℕ,
      ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, U i) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, V i) ∧
      ∀ x ∈ Ω, ∀ u w : X,
        let v := N₁.stress.symm (symmetricSquareProduct X u w)
        let proj := fun z => metricKernelProjection (N₁.metric z) (N₁.row z)
        let hom := fun i t => (homogeneousStress N₁.stress G (fun y ↦ χ i y • (cov i y).1) x t : ℂ) +
          Complex.I * (homogeneousStress N₁.stress G (fun y ↦ χ i y • (cov i y).2) x t : ℂ)
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I := IM) σ₁ F₁ f) x
        let back := (proj c).codRestrict (N₁.row c).ker
          (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain center))
            (N₁.row c) (N₁.onto c (P.inDomain center)))
        ∀ source : (N₁.row c).ker → ℂ,
        (∀ q : (N₁.row c).ker, (∑ i ∈ I, hom i (proj x q.val)) = -(carrier x * source q)) →
        ∀ m : ℕ,
        let q := back (registeredProjectionSeries (proj x - proj c) v m)
        let drift := -proj x ((⇑(proj x-proj c))^[m+1] v)
        (strain (∑ i ∈ I, U i) : ℂ) + Complex.I*(strain (∑ i ∈ I, V i) : ℂ) =
          2 * (-(carrier x * source q) - ∑ i ∈ I, hom i drift) := by

  classical
  intro Ω field addr ξ β φ wave carrier cov G str metric geo
  choose U V su sv ku kv rep read using fun i =>
    P.registered_primary_place j c center t he sF nonzero (χ i) (reg i) (compact i) (held i)
      d (A i) (B i) (a i) (b i) metric geo
  refine ⟨U,V,su,sv,ku,kv,rep,?_⟩
  intro I
  have ur := finite_normal_mean_strain I (fun i => ⟨U i,su i⟩) F₁ σ₁
  have vr := finite_normal_mean_strain I (fun i => ⟨V i,sv i⟩) F₁ σ₁
  refine ⟨ur.1,vr.1,?_⟩
  intro x hx u w v proj hom strain back source close m q drift
  have sumU : strain (∑ i ∈ I, U i) = ∑ i ∈ I, strain (U i) :=
    ur.2 (chart.symm x) (inverseChartTangent chart x u) (inverseChartTangent chart x w)
  have sumV : strain (∑ i ∈ I, V i) = ∑ i ∈ I, strain (V i) :=
    vr.2 (chart.symm x) (inverseChartTangent chart x u) (inverseChartTangent chart x w)
  have sum : (strain (∑ i ∈ I, U i) : ℂ) + Complex.I*(strain (∑ i ∈ I, V i) : ℂ) =
      2 * (∑ i ∈ I, hom i (proj x v)) := by
    rw [sumU,sumV,Complex.ofReal_sum,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => read i x hx u w)
  have idem (v₀ : S) : proj x (proj x v₀) = proj x v₀ :=
    metricKernelProjection_of_mem (N₁.metric x) (N₁.row x) _ (metricKernelProjection_mem
      (N₁.metric x) (N₁.positive x (P.inDomain hx.1)) (N₁.row x) (N₁.onto x (P.inDomain hx.1)) v₀)
  have delta : proj x q.val - proj x v = drift := registered_projection_error (proj x) (proj c) idem v m
  rw [sum,← close q,← delta,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [hom,map_sub,Complex.ofReal_sub]
  ring

#print axioms MaterialHaarRoom.registered_primary_lift

private theorem registered_primary_nested_sum
    (chart : OpenPartialHomeomorph M X) (χ : ℕ → X → ℝ)
    (compact : ∀ i, HasCompactSupport (χ i)) (held : ∀ i, tsupport (χ i) ⊆ chart.target)
    (U : ℕ → M → Y) (placed : ∀ i, tsupport (U i) ⊆ chart.symm '' tsupport (χ i))
    (L₀ : ℕ) (nested : ∀ i < L₀, ∀ w ∈ tsupport (χ i), χ (i+1) w = 1) :
    tsupport (∑ i ∈ Finset.range (L₀+1), U i) ⊆ chart.symm '' tsupport (χ L₀) := by
  have mono (i k : ℕ) (hik : i ≤ k) (hk : k ≤ L₀) : tsupport (χ i) ⊆ tsupport (χ k) := by
    induction k, hik using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k _ ih =>
      intro w hw
      apply subset_tsupport
      exact (nested k hk w (ih (by omega) hw)).trans_ne one_ne_zero
  have cp : IsCompact (tsupport (χ L₀)) := compact L₀
  apply closure_minimal _ (cp.image_of_continuousOn
    (chart.symm.continuousOn.mono (held L₀))).isClosed
  intro x hx
  by_contra off
  apply hx
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  apply image_eq_zero_of_notMem_tsupport
  exact fun bad => off (Set.image_mono (mono i L₀ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) le_rfl)
    (placed i bad))

set_option maxHeartbeats 95000000 in
/-- The actual smooth primary positions with the last feedback and
the projection error displayed separately. The same fixed rectangles
certify all finite prefixes, and their depth is not tied to the order
of the projection series. -/
abbrev MaterialHaarRoom.RegisteredPrimaryFieldsPriceAt
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids₀ : ℕ → ℕ → Finset (ℕ × ℕ)) (fee₀ : ℕ → ℕ → ℝ) : Prop :=
    (∀ k l, 0 ≤ fee₀ k l) ∧
    ∀ (χ : ℕ → X → ℝ) (compact : ∀ i, HasCompactSupport (χ i))
    (J₀ : ℕ → ℕ) {ord : ℕ} {Z : Set X} {mesh : Pos} {y₀ : X} {r ℓ Δ cG G₀ R₀ R_B F₀ E₀ C : ℝ}
    (room : ball y₀ r ⊆ P.window) (sample : ball y₀ r ⊆ Z) (held : ∀ i, tsupport (χ i) ⊆ ball y₀ r)
    (metric : ∀ z ∈ P.window ∩ chart.target, N₁.metric z = N₁.metric c)
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : ∀ i, J₀ i+1 ≤ ord) (ell : 0 < ℓ) (hc : 0 < cG)
    (reg : ∀ i, ContDiff ℝ ∞ (χ i)) (cut : ∀ i, ForcingJet (J₀ i+1) mesh univ univ (χ i) C),
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let physical := field.angular.physical addr (field.inside c center t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    let raw := field.angular.hessian addr
    let Q := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    let chirp := markHessianForm raw (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    Module.finrank ℝ sym.ker = 2 →
    ∃ K₀ F₀' : ℕ → ℝ, (∀ i, 0 ≤ K₀ i) ∧ (∀ i, 0 ≤ F₀' i) ∧
    ∀ (d : Pos), (d:ℝ) ≤ 1 → ∀ z ∈ ball y₀ r, ∀ scale : ℂ,
    let R := fun (p : ℕ) (src dst : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
        (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) =>
      let J := J₀ p
      let K := K₀ p
      let F := F₀' p
      let mask₀ := χ p
      let U := ball y₀ r
      let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
      let x := fun y : X => c+(d:ℝ) • y
      let O := x ⁻¹' U
      let clock := registeredProjectionScale J (R₀*Δ)*ℓ
      let w := max (d:ℝ) clock
      let total := (max 1 (w/clock))^(J+1)*F
      let drift := max ((r+dist y₀ z)/w) ((d:ℝ)/w)*total + ‖proj z-proj c‖
      let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.2.trans_le (le_max_left _ _)⟩
      let mask := (max 1 ((gate:ℝ)/(mesh:ℝ)))^(J+1)*C
      ForcingJet J d O O (proj ∘ x) total ∧
      ForcingJet J d O O (fun y => proj (x y)-proj c) drift ∧
      (p = 0 → B = 0 ∧ ∀ y, A y = scale * (physicalSchwartzChirp 2 0 chirp y *
        (Real.exp (-Q y y) : ℂ))) ∧
      (∀ y q, P.ordinaryKernelAction j c t 2 A B y q +
        Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) = src y q) ∧
      let ids := if p = 0 then fun k l => ({(k,l)} : Finset (ℕ × ℕ)) else ids₀
      let fee := if p = 0 then fun _ _ => (1:ℝ) else fee₀
      let input : Fin 2 → SchwartzMap X ℂ := if p = 0 then ![A,B] else
        fun i => SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests i)) src
      let u := if p = 0 then 1 else 1+ordinaryPrimitiveGramPrice 2 W
      let v := if p = 0 then 1 else (1+ordinaryPhysicalRowPrice 2 W)^2
      let gap₁ := if p = 0 then 1 else gap
      (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
        fee k l*u*v*(1+gap₁⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
      let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
      let r₀ := SchwartzMap.postcompCLM re src
      let s₀ := SchwartzMap.postcompCLM im src
      let T := mixedStressRangeSection N₁.stress (N₁.row c) ξ
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r₀-SchwartzMap.postcompCLM re H
      let ei := s₀-SchwartzMap.postcompCLM im H
      let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
      a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T ei ∧
      b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T er ∧
      (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
      (∀ k l : ℕ,
        SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
        SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
      let invFee := price
      let out := Finset.Iic (J+2,J+1)
      let req := out.biUnion fun i => ids i.1 i.2
      let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
      let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
      let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i ei) +
        ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i er)
      let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
      let fixed := fun i : I =>
        let ev := ContinuousLinearMap.apply ℝ S (basis i).val
        (registeredKernelFee N₁.stress ξ β J d ⟨1,zero_lt_one⟩ gate K mask
            (‖ev‖*total) (‖ev‖*drift) cG row sectionFee price gap₁ size)
      let rem := fun y q => P.ordinaryDoubleKernelRemainder j c y t q d A B a b mask₀
      let attach := fun i => ContinuousLinearMap.smulRightL ℝ (N₁.row c).ker ℂ (basis.coord i).toContinuousLinearMap
      let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
      let R := max 1 ((r+dist y₀ c)/(d:ℝ))
      (∀ i, ForcingJet J ⟨1,zero_lt_one⟩ O O (fun y => rem y (basis i)) (fixed i)) ∧
        let input := fun j => SchwartzMap.postcompCLM (evaluate j) dst
        let u := SchwartzMap.postcompCLM re dst
        let v := SchwartzMap.postcompCLM im dst
        tsupport (dst : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆ x ⁻¹' tsupport mask₀ ∧
        (∀ y q, dst y q = -rem y q) ∧
        (∀ i y, input i y = (u y (tests i) : ℂ) + Complex.I * (v y (tests i) : ℂ)) ∧
        (∀ θ : X → ℝ, (∀ w ∈ tsupport mask₀, θ w = 1) → ∀ y q,
          (θ (x y) : ℂ) * ((u y q : ℂ) + Complex.I * (v y q : ℂ)) = -rem y q) ∧
        ∀ (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (extra : ℕ → Finset (ℕ × ℕ)) (m : ℕ),
          let rect := registeredGainRequest ids extra m
          rect.sup Prod.snd ≤ J →
          let price := R^(rect.sup Prod.fst)*(∑ i, ‖attach i‖ * fixed i)
          let E := ∑ i, ‖evaluate i‖
          let «D» := ((m+2:ℕ):ℝ)*(‖im‖+‖re‖)
          registeredGainSize input (registeredGainSlots ids m) ≤ E*price ∧
            registeredGainSize input (extra m) ≤ E*price ∧ registeredGainDirect m u v ≤ «D»*price
    ∃ (src : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
      (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)),
      src 0 = 0 ∧ (∀ p, R p (src p) (src (p+1)) (A p) (B p) (a p) (b p)) ∧
    let Ω := P.window ∩ chart.target
    let φ := fun _ : Unit => fun w => ξ (w-c)
    let wave := fun _ : Unit => (d:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let cov := fun i => ordinaryReturnCovectors c d β carrier (A i) (B i) (a i) (b i)
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    ∃ U V : ℕ → M → Y,
      (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) ∧ (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V i)) ∧
      (∀ i, tsupport (U i) ⊆ chart.symm '' tsupport (χ i)) ∧
      (∀ i, tsupport (V i) ⊆ chart.symm '' tsupport (χ i)) ∧
      (∀ i, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω (χ i)
        (cov i) carrier 0 0 (U i) (V i)) ∧
      ∀ (L₀ : ℕ), (∀ i < L₀, ∀ w ∈ tsupport (χ i), χ (i+1) w = 1) →
      let I := Finset.range (L₀+1)
      tsupport (∑ i ∈ I, U i) ⊆ chart.symm '' tsupport (χ L₀) ∧
      tsupport (∑ i ∈ I, V i) ⊆ chart.symm '' tsupport (χ L₀) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, U i) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i ∈ I, V i) ∧
      ∀ x ∈ Ω, ∀ u w : X,
        let v := N₁.stress.symm (symmetricSquareProduct X u w)
        let proj := fun z => metricKernelProjection (N₁.metric z) (N₁.row z)
        let hom := fun i t => (homogeneousStress N₁.stress G (fun y ↦ χ i y • (cov i y).1) x t : ℂ) +
          Complex.I * (homogeneousStress N₁.stress G (fun y ↦ χ i y • (cov i y).2) x t : ℂ)
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I := IM) σ₁ F₁ f) x
        let back := (proj c).codRestrict (N₁.row c).ker
          (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain center))
            (N₁.row c) (N₁.onto c (P.inDomain center)))
        ∀ m : ℕ,
        let q := back (registeredProjectionSeries (proj x - proj c) v m)
        let drift := -proj x ((⇑(proj x-proj c))^[m+1] v)
        (strain (∑ i ∈ I, U i) : ℂ) + Complex.I*(strain (∑ i ∈ I, V i) : ℂ) =
          2 * (-(carrier x * src (L₀+1) ((d:ℝ)⁻¹ • (x-c)) q) - ∑ i ∈ I, hom i drift)

abbrev MaterialHaarRoom.RegisteredPrimaryFieldsAt
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids₀ : ℕ → ℕ → Finset (ℕ × ℕ)) : Prop :=
    ∃ fee₀ : ℕ → ℕ → ℝ, MaterialHaarRoom.RegisteredPrimaryFieldsPriceAt P j c center t basis ε ids₀ fee₀

set_option maxHeartbeats 95000000 in
theorem MaterialHaarRoom.registered_primary_fields_prepaid
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {floor cap ε : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    :
    let ids₀ := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h)).choose
    let fee₀ := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h) floor cap lower upper).choose
    MaterialHaarRoom.RegisteredPrimaryFieldsPriceAt P j c center t basis ε ids₀ fee₀ := by
  classical
  intro ids₀ fee₀
  unfold MaterialHaarRoom.RegisteredPrimaryFieldsPriceAt
  have given := P.registered_primary_series_prepaid std j c center t basis lower upper pos sel paid
  have nn : ∀ k l, 0 ≤ fee₀ k l := given.1
  have purchase := given.2
  refine ⟨nn,?_⟩
  intro χ compact J₀ ord Z mesh y₀ r ℓ Δ cG G₀ R₀ R_B F₀ E₀ C room sample held metric geo
    order ell hc reg cut field addr ξ β sym physical tests pair W gap raw Q chirp rank
  obtain ⟨K₀,F₀',nk,nf,bank⟩ := purchase χ compact J₀ room sample held metric geo order ell hc reg cut rank
  refine ⟨K₀,F₀',nk,nf,?_⟩
  intro d small z hz scale R
  obtain ⟨src,A,B,a,b,init,record,close⟩ := bank d small z hz scale
  refine ⟨src,A,B,a,b,init,record,?_⟩
  intro Ω φ wave carrier cov G str
  have inside (i : ℕ) : tsupport (χ i) ⊆ Ω :=
    fun _ hw => ⟨room (held i hw),N₁.inside (P.inDomain (room (held i hw)))⟩
  obtain ⟨U,V,su,sv,ku,kv,reps,lifted⟩ := P.registered_primary_lift j c center t he sF nonzero
    χ reg compact inside d A B a b metric geo
  refine ⟨U,V,su,sv,ku,kv,reps,?_⟩
  intro L₀ nested I
  have target (i : ℕ) : tsupport (χ i) ⊆ chart.target := (inside i).trans inter_subset_right
  refine ⟨registered_primary_nested_sum chart χ compact target U ku L₀ nested,
    registered_primary_nested_sum chart χ compact target V kv L₀ nested,(lifted I).1,(lifted I).2.1,?_⟩
  intro x hx u w v proj hom strain back
  let y := (d:ℝ)⁻¹ • (x-c)
  refine (lifted I).2.2 x hx u w (src (L₀+1) y) ?_
  intro q
  have eq := close L₀ nested y q
  have backX : c+(d:ℝ) • y = x := by
    unfold y
    rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
  dsimp only at eq
  rw [backX] at eq
  exact eq

#print axioms MaterialHaarRoom.registered_primary_fields_prepaid

set_option maxHeartbeats 95000000 in
theorem MaterialHaarRoom.registered_primary_fields_uniform
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {floor cap ε : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    :
    let ids₀ := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h)).choose
    MaterialHaarRoom.RegisteredPrimaryFieldsAt P j c center t basis ε ids₀ := by
  intro ids₀
  exact ⟨(exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h) floor cap lower upper).choose,
    P.registered_primary_fields_prepaid std j c center t basis he sF nonzero lower upper pos sel paid⟩

#print axioms MaterialHaarRoom.registered_primary_fields_uniform

set_option maxHeartbeats 95000000 in
theorem MaterialHaarRoom.registered_primary_fields
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {floor cap ε : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    :
    ∃ ids₀ : ℕ → ℕ → Finset (ℕ × ℕ),
      MaterialHaarRoom.RegisteredPrimaryFieldsAt P j c center t basis ε ids₀ := by
  exact ⟨(exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h)).choose,
    P.registered_primary_fields_uniform std j c center t basis he sF nonzero lower upper pos sel paid⟩

#print axioms MaterialHaarRoom.registered_primary_fields

end RegisteredGainSteps
end RegisteredKernelProjection
end RegisteredPhysicalSlotSolve
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
