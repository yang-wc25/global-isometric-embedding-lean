import CriticalEmbedding.Feedback.ActualPrimarySeedSolve

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Endpoint.PrimaryGaussianTransport Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09 SignedPencils.P04
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology BigOperators TensorProduct
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- The gated covectors agree as functions before taking the derivative
in the stress. Outside the gate both the preserved input and the outgoing
remainder vanish, so the elected carrier gives the identity everywhere. -/
theorem registered_actual_forced_carrier
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (test : X → K → S)
    (χ : X → ℝ) (c : X) (d : ℝ) (β : Fin 2 → StrongDual ℝ X)
    (actual solver : X → ℂ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (seed dst : SchwartzMap X (K →L[ℝ] ℂ)) {V : Set X}
    (same : EqOn actual solver V) (held : tsupport χ ⊆ V) :
    let x := fun y : X => c+d • y
    (∀ y, χ (x y) • seed y = seed y) →
    tsupport (dst : X → K →L[ℝ] ℂ) ⊆ x ⁻¹' tsupport χ →
    let old := ordinaryReturnCovectors c d β solver A B a b
    (∀ y q,
      (homogeneousStress stress G (fun w => χ w • (old w).1) (x y) (test (x y) q) : ℂ) +
        Complex.I*(homogeneousStress stress G (fun w => χ w • (old w).2) (x y) (test (x y) q) : ℂ) =
        solver (x y)*((χ (x y) : ℂ)*seed y q-dst y q)) →
    let cov := ordinaryReturnCovectors c d β actual A B a b
    ∀ y q,
      (homogeneousStress stress G (fun w => χ w • (cov w).1) (x y) (test (x y) q) : ℂ) +
        Complex.I*(homogeneousStress stress G (fun w => χ w • (cov w).2) (x y) (test (x y) q) : ℂ) =
        actual (x y)*(seed y q-dst y q) := by
  intro x kept support old link cov
  have cut (p : X × X → X) :
      (fun w => χ w • p (cov w)) = fun w => χ w • p (old w) := by
    funext w
    by_cases hw : w ∈ tsupport χ
    · simp only [cov,old,ordinaryReturnCovectors,same (held hw)]
    · simp only [image_eq_zero_of_notMem_tsupport hw,zero_smul]
  intro y q
  have read : (χ (x y) : ℂ)*seed y q = seed y q := by
    simpa only [ContinuousLinearMap.smul_apply,Complex.real_smul] using
      congrArg (fun f : K →L[ℝ] ℂ => f q) (kept y)
  rw [cut Prod.fst,cut Prod.snd,link y q,read]
  by_cases hit : x y ∈ tsupport χ
  · rw [same (held hit)]
  · have off : y ∉ tsupport (dst : X → K →L[ℝ] ℂ) := fun h => hit (support h)
    have gone := kept y
    rw [image_eq_zero_of_notMem_tsupport hit,zero_smul] at gone
    rw [← gone,image_eq_zero_of_notMem_tsupport off]
    simp only [ContinuousLinearMap.zero_apply,sub_zero,mul_zero]

#print axioms registered_actual_forced_carrier

variable {h : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
  {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ₁ : ℝ}
  {N₁ : NormalMeanChart S h F₁ chart σ₁} {yc : CriticalEmbedding.E n}

set_option maxHeartbeats 28000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

/-- The elected carrier reads the very profiles and remainder whose
Schwartz estimates and complementary section the inverse supplied. -/
abbrev MaterialHaarRoom.RegisteredActualCarriedSeedSolve
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (χ : X → ℝ) (y₀ : X) (r : ℝ) (J : ℕ) (d : Pos)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (actual : X → ℂ) : Prop :=
    ∃ (dst : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (A B : SchwartzMap X ℂ)
      (a b : SchwartzMap X (StrongDual ℝ X)),
      P.RegisteredActualSeedStep j c center t basis ε ids fee χ y₀ r J d seed dst A B a b ∧
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let β := field.angular.right addr
      let G := F₁ ∘ (chart.symm : X → M)
      let cov := ordinaryReturnCovectors c d β actual A B a b
      ∀ y (q : (N₁.row c).ker),
        let z := c+(d:ℝ) • y
        let k := metricKernelProjection (N₁.metric z) (N₁.row z) q.val
        (homogeneousStress N₁.stress G (fun w => χ w • (cov w).1) z k : ℂ) +
          Complex.I*(homogeneousStress N₁.stress G (fun w => χ w • (cov w).2) z k : ℂ) =
          actual z*(seed y q-dst y q)

/-- Transfer the link on the gate support while preserving the full
inverse receipt under the same existential witnesses. -/
theorem MaterialHaarRoom.registered_actual_carried_seed_solve
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (χ : X → ℝ) (y₀ : X) (r : ℝ) (J : ℕ) (d : Pos)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (actual : X → ℂ)
    (solve : P.RegisteredActualSeedSolve j c center t basis ε ids fee χ y₀ r J d seed) :
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let solver := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun z => ξ (z-c)) (fun _ : Unit => (d:ℝ)^2)
    EqOn actual solver (tsupport χ) →
    (∀ y, χ (c+(d:ℝ) • y) • seed y = seed y) →
    P.RegisteredActualCarriedSeedSolve j c center t basis ε ids fee χ y₀ r J d seed actual := by
  intro field addr ξ solver same kept
  obtain ⟨dst,A,B,a,b,step⟩ := solve
  refine ⟨dst,A,B,a,b,step,?_⟩
  obtain ⟨_,_,_,data⟩ := step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,support,_,link,_⟩ := data
  exact registered_actual_forced_carrier N₁.stress (F₁ ∘ (chart.symm : X → M))
    (fun w (q : (N₁.row c).ker) => metricKernelProjection (N₁.metric w) (N₁.row w) q.val)
    χ c d (field.angular.right addr) actual solver A B a b seed dst same (Subset.refl _)
    kept support link

#print axioms MaterialHaarRoom.registered_actual_carried_seed_solve

/-- Forget only the elected carrier identity, retaining the original
unit carrier and every estimate on the same profiles. -/
theorem MaterialHaarRoom.RegisteredActualCarriedSeedSolve.forget
    {P : MaterialHaarRoom law body N₁ yc}
    {j : Fin P.count} {c : X} {center : c ∈ P.window} {t : body (P.sheet j) (P.arity j)}
    {I : Type*} [Fintype I] {basis : Module.Basis I ℝ (N₁.row c).ker}
    {ε : ℝ} {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {fee : ℕ → ℕ → ℝ}
    {χ : X → ℝ} {y₀ : X} {r : ℝ} {J : ℕ} {d : Pos}
    {seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)} {actual : X → ℂ}
    (carried : P.RegisteredActualCarriedSeedSolve j c center t basis ε ids fee χ y₀ r J d seed actual) :
    P.RegisteredActualSeedSolve j c center t basis ε ids fee χ y₀ r J d seed := by
  obtain ⟨dst,A,B,a,b,step,_⟩ := carried
  exact ⟨dst,A,B,a,b,step⟩

#print axioms MaterialHaarRoom.RegisteredActualCarriedSeedSolve.forget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
