import CriticalEmbedding.Feedback.ActualPrimaryForcedCarrier
import CriticalEmbedding.Feedback.ActualPrimaryPathPrice

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Endpoint.PrimaryGaussianTransport Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09 SignedPencils.P04
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology BigOperators TensorProduct
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

variable {n h : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

variable {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
  {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ₁ : ℝ}
  {N₁ : NormalMeanChart S h F₁ chart σ₁} {yc : CriticalEmbedding.E n} {depth : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

private theorem actual_seed_telescope (w : ℂ) (f : Fin (depth+1) → ℂ) :
    (∑ i : Fin depth, w*(f i.castSucc-f i.succ)) = w*(f 0-f (Fin.last depth)) := by
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  exact congrArg (fun v : ℂ => w*v) (sub_eq_sub_iff_add_eq_add.mpr
    ((Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)))

/-- The original seed and its successive outgoing sources are indexed
by the vertices of a finite path. Each edge keeps its own order, inverse
estimates, and stress identity for the elected carrier. -/
abbrev MaterialHaarRoom.RegisteredActualSeedRecursion
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (gate : ℕ → X → ℝ) (y₀ : X) (r : ℝ) (order : Fin depth → ℕ) (d : Pos)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (actual : X → ℂ) : Prop :=
    ∃ (src : Fin (depth+1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
      (A B : Fin depth → SchwartzMap X ℂ) (a b : Fin depth → SchwartzMap X (StrongDual ℝ X)),
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let β := field.angular.right addr
      let x := fun y : X => c+(d:ℝ) • y
      let G := F₁ ∘ (chart.symm : X → M)
      let cov := fun i => ordinaryReturnCovectors c d β actual (A i) (B i) (a i) (b i)
      let hom := fun (i : Fin depth) (y : X) (q : (N₁.row c).ker) =>
        let k := metricKernelProjection (N₁.metric (x y)) (N₁.row (x y)) q.val
        (homogeneousStress N₁.stress G (fun w => gate i.val w • (cov i w).1) (x y) k : ℂ) +
          Complex.I*(homogeneousStress N₁.stress G (fun w => gate i.val w • (cov i w).2) (x y) k : ℂ)
      src 0 = seed ∧
      (∀ (i : Fin (depth+1)) y, gate i.val (x y) • src i y = src i y) ∧
      (∀ i : Fin depth,
        P.RegisteredActualSeedStep j c center t basis ε ids fee (gate i.val) y₀ r (order i) d
          (src i.castSucc) (src i.succ) (A i) (B i) (a i) (b i) ∧
        ∀ y q, hom i y q = actual (x y)*(src i.castSucc y q-src i.succ y q)) ∧
      (∀ y q, (∑ i : Fin depth, hom i y q) = actual (x y)*(seed y q-src (Fin.last depth) y q)) ∧
      P.RegisteredActualSeedPathPrice j c center t basis ε ids fee gate y₀ r order d src A B a b

/-- Advance the actual source only through the requested gates. The next
gate is one on the support of the preceding remainder, so every outgoing
source is also the unmodified input of its successor. -/
theorem MaterialHaarRoom.registered_actual_seed_recursion
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (gate : ℕ → X → ℝ) (y₀ : X) (r : ℝ) (order : Fin depth → ℕ) (d : Pos)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (actual : X → ℂ)
    (initial : ∀ y, gate 0 (c+(d:ℝ) • y) • seed y = seed y)
    (nest : ∀ i : Fin depth, ∀ z ∈ tsupport (gate i.val), gate (i.val+1) z = 1)
    (solve : ∀ (i : Fin depth) (f : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)),
      (∀ y, gate i.val (c+(d:ℝ) • y) • f y = f y) →
      P.RegisteredActualCarriedSeedSolve j c center t basis ε ids fee (gate i.val) y₀ r (order i)
        d f actual) :
    P.RegisteredActualSeedRecursion j c center t basis ε ids fee gate y₀ r order d seed actual := by
  classical
  let x₀ := fun y : X => c+(d:ℝ) • y
  let State := fun i : Fin (depth+1) =>
    {f : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ) // ∀ y, gate i.val (x₀ y) • f y = f y}
  have run (i : Fin depth) (v : State i.castSucc) := solve i v.val v.property
  unfold MaterialHaarRoom.RegisteredActualCarriedSeedSolve at run
  choose dst A B a b record using run
  have held (i : Fin depth) (v : State i.castSucc) :
      tsupport (dst i v : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆ x₀ ⁻¹' tsupport (gate i.val) := by
    obtain ⟨_,_,_,data⟩ := (record i v).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,support,_⟩ := data
    exact support
  let next := fun (i : Fin depth) (v : State i.castSucc) =>
    (⟨dst i v,by
      intro y
      change gate (i.val+1) (x₀ y) • dst i v y = dst i v y
      by_cases hit : x₀ y ∈ tsupport (gate i.val)
      · rw [nest i _ hit,one_smul]
      · have off : y ∉ tsupport (dst i v : X → (N₁.row c).ker →L[ℝ] ℂ) :=
          fun h => hit (held i v h)
        rw [image_eq_zero_of_notMem_tsupport off,smul_zero]⟩ : State i.succ)
  let seq := Fin.induction (motive:=State) ⟨seed,initial⟩ next
  let src := fun i => (seq i).val
  have advance (i : Fin depth) : src i.succ = dst i (seq i.castSucc) := by
    change (seq i.succ).val = (next i (seq i.castSucc)).val
    simp only [seq,Fin.induction_succ]
  refine ⟨src,fun i => A i (seq i.castSucc),fun i => B i (seq i.castSucc),
    fun i => a i (seq i.castSucc),fun i => b i (seq i.castSucc),?_⟩
  intro field addr β x G cov hom
  have link (i : Fin depth) (y : X) (q : (N₁.row c).ker) :
      hom i y q = actual (x y)*(src i.castSucc y q-src i.succ y q) := by
    rw [advance i]
    exact (record i (seq i.castSucc)).2 y q
  have steps (i : Fin depth) :
      P.RegisteredActualSeedStep j c center t basis ε ids fee (gate i.val) y₀ r (order i) d
        (src i.castSucc) (src i.succ) (A i (seq i.castSucc)) (B i (seq i.castSucc))
        (a i (seq i.castSucc)) (b i (seq i.castSucc)) := by
    rw [advance i]
    exact (record i (seq i.castSucc)).1
  refine ⟨rfl,fun i => (seq i).property,fun i => ⟨steps i,link i⟩,?_,?_⟩
  · intro y q
    calc
      _ = ∑ i : Fin depth, actual (x y)*(src i.castSucc y q-src i.succ y q) :=
        Finset.sum_congr rfl fun i _ => link i y q
      _ = _ := actual_seed_telescope (actual (x y)) (fun i => src i y q)
  · exact P.registered_actual_seed_path_price j c center t basis ε ids fee gate y₀ r order d src
      (fun i => A i (seq i.castSucc)) (fun i => B i (seq i.castSucc))
      (fun i => a i (seq i.castSucc)) (fun i => b i (seq i.castSucc)) steps

#print axioms MaterialHaarRoom.registered_actual_seed_recursion

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
