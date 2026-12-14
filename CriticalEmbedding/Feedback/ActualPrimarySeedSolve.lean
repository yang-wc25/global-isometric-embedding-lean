import CriticalEmbedding.Feedback.GainSteps
import CriticalEmbedding.Feedback.ActualPrimaryTerminal

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory Metric GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers SignedPencils.P04
open GlobalEmbedding.Paper.SymmetricSquareNorms Matrix
open scoped Classical ContDiff Topology BigOperators TensorProduct ComplexConjugate InnerProductSpace
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

variable {n h : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

variable {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
  {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ₁ : ℝ}
  {N₁ : NormalMeanChart S h F₁ chart σ₁} {yc : CriticalEmbedding.E n}

/-- The two test evaluations and the real and imaginary sections use
one rectangle and the same bound before taking operator norms. -/
abbrev RegisteredActualKernelReading {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → V)
    (F : SchwartzMap X (V →L[ℝ] ℂ)) (value : ℝ) : Prop :=
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
    0 ≤ value ∧
    (∀ j, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate j) F) ≤
      ‖evaluate j‖ * value) ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM re F) ≤ ‖re‖ * value ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM im F) ≤ ‖im‖ * value

/-- A forced step at the selected sheet. The two inverse estimates and
the outgoing kernel source refer to the given seed. Every admissible
rectangle reads that same outgoing source at the basis jet prices. -/
abbrev MaterialHaarRoom.RegisteredActualSeedStepAt
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (χ : X → ℝ) (y₀ : X) (r : ℝ) (J : ℕ) (d : Pos)
    (seed dst : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (total drift : ℝ) (basisFee : I → ℝ) : Prop :=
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
    let input := fun i => SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests i)) seed
    let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
    let T := mixedStressRangeSection N₁.stress (N₁.row c) ξ
    let price := ContinuousLinearMap.opNorm (E := StrongDual ℝ (N₁.row c).ker)
      (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) T
    let proj := fun w => metricKernelProjection (N₁.metric w) (N₁.row w)
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' ball y₀ r
    ForcingJet J d O O (proj ∘ x) total ∧
    ForcingJet J d O O (fun y => proj (x y)-proj c) drift ∧
    0 < gap ∧
    (∀ y q, P.ordinaryKernelAction j c t 2 A B y q +
      Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) = seed y q) ∧
    (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
        ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
    let H := P.ordinaryKernelAction j c t 2 A B
    let er := SchwartzMap.postcompCLM re seed-SchwartzMap.postcompCLM re H
    let ei := SchwartzMap.postcompCLM im seed-SchwartzMap.postcompCLM im H
    a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T ei ∧
    b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T er ∧
    (∀ y, (-2:ℝ) • sym (b y) = er y ∧ (2:ℝ) • sym (a y) = ei y) ∧
    (∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * price * SchwartzMap.seminorm ℝ k l er) ∧
    let rem := fun y q => P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ
    (∀ i, ForcingJet J ⟨1,zero_lt_one⟩ O O (fun y => rem y (basis i)) (basisFee i)) ∧
    tsupport (dst : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆ x ⁻¹' tsupport χ ∧
    (∀ y q, dst y q = -rem y q) ∧
    (∀ y (q : (N₁.row c).ker),
      let G := F₁ ∘ (chart.symm : X → M)
      let k := proj (x y) q.val
      let φ := fun _ : Unit => fun z => ξ (z-c)
      let wave := fun _ : Unit => (d:ℝ)^2
      let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
      let cov := ordinaryReturnCovectors c d β carrier A B a b
      (homogeneousStress N₁.stress G (fun w ↦ χ w • (cov w).1) (x y) k : ℂ) +
        Complex.I*(homogeneousStress N₁.stress G (fun w ↦ χ w • (cov w).2) (x y) k : ℂ) =
        carrier (x y)*((χ (x y) : ℂ)*seed y q-dst y q)) ∧
    (∀ k l, 0 ≤ fee k l) ∧
    let R := max 1 ((r+dist y₀ c)/(d:ℝ))
    let attach := fun i =>
      ContinuousLinearMap.smulRightL ℝ (N₁.row c).ker ℂ (basis.coord i).toContinuousLinearMap
    (∀ rect : Finset (ℕ × ℕ), rect.sup Prod.snd ≤ J →
      RegisteredActualKernelReading rect tests dst (∑ i, ‖attach i‖ * (R^(rect.sup Prod.fst) * basisFee i))) ∧
    let value := ∑ i, ‖attach i‖ * basisFee i
    ForcingJet J ⟨1,zero_lt_one⟩ univ univ (dst : X → (N₁.row c).ker →L[ℝ] ℂ) value ∧
      ForcingJet J d univ univ (fun w => dst ((d:ℝ)⁻¹ • (w-c))) value

/-- Choose the two projection bounds and all basis prices for one step. -/
abbrev MaterialHaarRoom.RegisteredActualSeedStep
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (χ : X → ℝ) (y₀ : X) (r : ℝ) (J : ℕ) (d : Pos)
    (seed dst : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) : Prop :=
    ∃ (total drift : ℝ) (basisFee : I → ℝ),
      P.RegisteredActualSeedStepAt j c center t basis ε ids fee χ y₀ r J d
        seed dst A B a b total drift basisFee

/-- One set of profiles and its outgoing source realize the full step. -/
abbrev MaterialHaarRoom.RegisteredActualSeedSolve
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (χ : X → ℝ) (y₀ : X) (r : ℝ) (J : ℕ) (d : Pos)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) : Prop :=
    ∃ (dst : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (A B : SchwartzMap X ℂ)
      (a b : SchwartzMap X (StrongDual ℝ X)),
      P.RegisteredActualSeedStep j c center t basis ε ids fee χ y₀ r J d seed dst A B a b

/-- Use the same uniform two-column inverse at the first forced step
and on subsequent remainders. The input rectangle is evaluated on the
two actual kernel tests of the supplied source. -/
theorem MaterialHaarRoom.registered_actual_seed_solve
    (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    {floor cap ε : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (χ : X → ℝ) (compact : HasCompactSupport χ)
    {J ord : ℕ} {Z : Set X} {mesh : Pos} {y₀ : X} {r ℓ Δ cG G₀ R₀ R_B F₀ E₀ C : ℝ}
    (room : ball y₀ r ⊆ P.window) (sample : ball y₀ r ⊆ Z) (held : tsupport χ ⊆ ball y₀ r)
    (metric : ∀ z ∈ P.window ∩ chart.target, N₁.metric z = N₁.metric c)
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (order : J+1 ≤ ord) (ell : 0 < ℓ) (hc : 0 < cG)
    (reg : ContDiff ℝ ∞ χ) (cut : ForcingJet (J+1) mesh univ univ χ C)
    (rank : Module.finrank ℝ (mixedStressPencil N₁.stress (N₁.row c)
      ((P.original j).frequency (c,(P.original j).offset c+P.samplingRadius • t.val))).ker = 2)
    (d : Pos) (small : (d:ℝ) ≤ 1) (z : X) (hz : z ∈ ball y₀ r)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) :
    let ids := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h)).choose
    let fee := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=S) (qFrame:=h) floor cap lower upper).choose
    MaterialHaarRoom.RegisteredActualSeedSolve P j c center t basis ε ids fee χ y₀ r J d seed := by
  classical
  intro ids fee
  let field := P.original j
  let addr := (c,field.offset c + P.samplingRadius • t.val)
  let physical := field.angular.physical addr (field.inside c center t)
  let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
  let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
    (field.frequency addr) (field.angular.right addr) (field.angular.left addr)
  let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
  let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
  let input := fun i => SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests i)) seed
  let priced := exists_priced_registered_feedback_profiles_uniform
    (n:=n) (M:=M) (Vg:=S) (qFrame:=h) floor cap lower upper
  obtain ⟨A,B,a,b,cost,solved,af,bf,back,pricing⟩ :=
    priced.choose_spec.2 P j c center t pos sel paid rank seed
  obtain ⟨_,_,_,_,kernel⟩ := P.registered_kernel_on_ball_gain_unit j c center t
    (fun i => basis i) χ compact room sample held metric geo order ell hc cut
  obtain ⟨projection,variation,buy⟩ := kernel d small z hz
  have gapPos : 0 < gap := mul_pos (by norm_num : (0:ℝ) < 2)
    (mul_pos (abs_pos.mpr (P.pure_draw_transport j c center t pos sel).1.ne) pos)
  have hu : 0 ≤ 1+ordinaryPrimitiveGramPrice 2 W := by
    dsimp only [ordinaryPrimitiveGramPrice]
    positivity
  have jets := buy A B a b ids fee priced.choose_spec.1 input _ _ pricing hu
    (sq_nonneg (1+ordinaryPhysicalRowPrice 2 W)) gapPos cost
  obtain ⟨dst,support,nextEq,_,_,readings⟩ := P.registered_kernel_next_source std j c center t d A B a b
    χ reg compact held basis tests (J:=J) jets
  refine ⟨dst,A,B,a,b,?_⟩
  refine ⟨_,_,_,projection,variation,gapPos,solved,cost,af,bf,back,pricing,jets,
    support,nextEq,?_,priced.choose_spec.1,?_⟩
  · intro y q
    exact P.registered_primary_link std j c y center t q d d.property A B a b χ reg
      seed dst (solved y q) (nextEq y q)
  · intro R attach
    refine ⟨?_,?_⟩
    · intro rect low
      have nr : 0 ≤ R := le_max_of_le_left zero_le_one
      refine ⟨?_,readings rect low⟩
      exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _)
        (mul_nonneg (pow_nonneg nr _) (jets i).budget.2.1)
    · exact P.registered_actual_primary_terminal j c t d A B a b χ held basis dst nextEq jets

#print axioms MaterialHaarRoom.registered_actual_seed_solve

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
