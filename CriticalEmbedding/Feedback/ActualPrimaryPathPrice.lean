import CriticalEmbedding.Feedback.ActualPrimarySeedSolve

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

variable {n h depth : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

variable {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
  {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ₁ : ℝ}
  {N₁ : NormalMeanChart S h F₁ chart σ₁} {yc : CriticalEmbedding.E n}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

private theorem actual_kernel_read_request {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {rect request : Finset (ℕ × ℕ)} {tests : Fin 2 → V}
    {F : SchwartzMap X (V →L[ℝ] ℂ)} {value : ℝ}
    (read : RegisteredActualKernelReading rect tests F value) (sub : request ⊆ rect) :
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    (∑ j : Fin 2, (request.sup (schwartzSeminormFamily ℂ X ℂ))
      (SchwartzMap.postcompCLM (evaluate j) F)) ≤ (∑ j, ‖evaluate j‖) * value := by
  intro evaluate
  have grow : request.sup (schwartzSeminormFamily ℂ X ℂ) ≤
      rect.sup (schwartzSeminormFamily ℂ X ℂ) := Finset.sup_mono sub
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ =>
    (grow (SchwartzMap.postcompCLM (evaluate j) F)).trans (read.2.1 j)

/-- Choose projection and basis prices once for the given path. Every
outgoing source has a rectangle bound, including the last one. When the
next inverse requests a subset of that rectangle its two profiles use
the same bound and the norms of the original two tests. -/
abbrev MaterialHaarRoom.RegisteredActualSeedPathPrice
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (gate : ℕ → X → ℝ) (y₀ : X) (r : ℝ) (order : Fin depth → ℕ) (d : Pos)
    (src : Fin (depth+1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (A B : Fin depth → SchwartzMap X ℂ) (a b : Fin depth → SchwartzMap X (StrongDual ℝ X)) : Prop :=
    ∃ (total drift : Fin depth → ℝ) (basisFee : Fin depth → I → ℝ),
      (∀ i : Fin depth,
        P.RegisteredActualSeedStepAt j c center t basis ε ids fee (gate i.val) y₀ r (order i) d
          (src i.castSucc) (src i.succ) (A i) (B i) (a i) (b i) (total i) (drift i) (basisFee i)) ∧
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let physical := field.angular.physical addr (field.inside c center t)
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
      let R := max 1 ((r+dist y₀ c)/(d:ℝ))
      let attach := fun k =>
        ContinuousLinearMap.smulRightL ℝ (N₁.row c).ker ℂ (basis.coord k).toContinuousLinearMap
      let evaluate := fun l => ContinuousLinearMap.apply ℝ ℂ (tests l)
      ∀ (i : Fin depth) (rect : Finset (ℕ × ℕ)), rect.sup Prod.snd ≤ order i →
        let value := ∑ k, ‖attach k‖ * (R^(rect.sup Prod.fst) * basisFee i k)
        RegisteredActualKernelReading rect tests (src i.succ) value ∧
        ∀ next : Fin depth, i.succ = next.castSucc →
          ∀ k l, ids k l ⊆ rect →
            SchwartzMap.seminorm ℂ k l (A next) + SchwartzMap.seminorm ℂ k l (B next) ≤
              fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*
                (1+gap⁻¹)*((∑ u, ‖evaluate u‖)*value)

/-- Pass each measured source directly to its adjacent inverse. The step
itself supplies positivity of the gap and nonnegativity of the fee. -/
theorem MaterialHaarRoom.registered_actual_seed_path_price
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (gate : ℕ → X → ℝ) (y₀ : X) (r : ℝ) (order : Fin depth → ℕ) (d : Pos)
    (src : Fin (depth+1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (A B : Fin depth → SchwartzMap X ℂ) (a b : Fin depth → SchwartzMap X (StrongDual ℝ X))
    (steps : ∀ i : Fin depth,
      P.RegisteredActualSeedStep j c center t basis ε ids fee (gate i.val) y₀ r (order i) d
        (src i.castSucc) (src i.succ) (A i) (B i) (a i) (b i)) :
    P.RegisteredActualSeedPathPrice j c center t basis ε ids fee gate y₀ r order d src A B a b := by
  classical
  unfold MaterialHaarRoom.RegisteredActualSeedStep at steps
  choose total drift basisFee paid using steps
  refine ⟨total,drift,basisFee,paid,?_⟩
  intro field addr ξ β physical tests pair W gap R attach evaluate i rect low value
  have read : RegisteredActualKernelReading rect tests (src i.succ) value := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,readings,_⟩ := paid i
    exact readings rect low
  refine ⟨read,?_⟩
  intro next adjacent k l sub
  have nextRead : RegisteredActualKernelReading rect tests (src next.castSucc) value := by
    rw [← adjacent]
    exact read
  obtain ⟨_,_,positive,_,cost,_,_,_,_,_,_,_,_,nn,_⟩ := paid next
  have gram : 0 ≤ 1+ordinaryPrimitiveGramPrice 2 W := by
    dsimp only [ordinaryPrimitiveGramPrice]
    positivity
  have factor : 0 ≤ fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*
      (1+gap⁻¹) :=
    mul_nonneg (mul_nonneg (mul_nonneg (nn k l) gram) (sq_nonneg _))
      (add_nonneg zero_le_one (inv_nonneg.mpr positive.le))
  exact (cost k l).trans (mul_le_mul_of_nonneg_left (actual_kernel_read_request nextRead sub) factor)

#print axioms MaterialHaarRoom.registered_actual_seed_path_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
