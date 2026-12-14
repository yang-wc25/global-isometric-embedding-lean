import CriticalEmbedding.Feedback.ActualTerminalPlacement

/-! Keep the not-yet-injected part of the original source in the remainder.
The physical fields are those of the supplied steps. Reindexing their source
does not choose another inverse, another carrier, or another solution. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Endpoint.PrimaryGaussianTransport Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09 SignedPencils.P04
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology BigOperators TensorProduct
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option backward.isDefEq.respectTransparency false

section Source

variable {n N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The unspent source consists of the actual residual and the portion of
the original source that has not entered the finite iteration. -/
def registeredDelayedRemainder (seed : SchwartzMap (CriticalEmbedding.E n) V)
    (balance «prefix» : Fin (N+1) → SchwartzMap (CriticalEmbedding.E n) V)
    (i : Fin (N+1)) : SchwartzMap (CriticalEmbedding.E n) V :=
  balance i + (seed-«prefix» i)

theorem registered_delayed_remainder_initial
    (seed : SchwartzMap (CriticalEmbedding.E n) V)
    (balance «prefix» : Fin (N+1) → SchwartzMap (CriticalEmbedding.E n) V)
    (start : balance 0 = «prefix» 0) :
    registeredDelayedRemainder seed balance «prefix» 0 = seed := by
  unfold registeredDelayedRemainder
  rw [start]
  abel

/-- At every edge, the untouched portion of the source cancels. The
remaining increment is exactly the newly injected prefix difference. -/
theorem registered_delayed_remainder_difference
    (seed : SchwartzMap (CriticalEmbedding.E n) V)
    (balance «prefix» : Fin (N+1) → SchwartzMap (CriticalEmbedding.E n) V)
    (i : Fin N) :
    registeredDelayedRemainder seed balance «prefix» i.castSucc -
      registeredDelayedRemainder seed balance «prefix» i.succ =
        balance i.castSucc + («prefix» i.succ-«prefix» i.castSucc)-balance i.succ := by
  unfold registeredDelayedRemainder
  abel

/-- A gate that keeps the three actual pieces also keeps their total.
In particular the not-yet-injected tail is retained, rather than set to zero. -/
theorem registered_delayed_remainder_kept
    (seed : SchwartzMap (CriticalEmbedding.E n) V)
    (balance «prefix» : Fin (N+1) → SchwartzMap (CriticalEmbedding.E n) V)
    (i : Fin (N+1)) (y : CriticalEmbedding.E n) (a : ℝ)
    (residual : a • balance i y = balance i y)
    (original : a • seed y = seed y)
    (entered : a • «prefix» i y = «prefix» i y) :
    a • registeredDelayedRemainder seed balance «prefix» i y =
      registeredDelayedRemainder seed balance «prefix» i y := by
  change a • (balance i y+(seed y-«prefix» i y)) = balance i y+(seed y-«prefix» i y)
  rw [smul_add,smul_sub,residual,original,entered]

#print axioms registeredDelayedRemainder
#print axioms registered_delayed_remainder_initial
#print axioms registered_delayed_remainder_difference
#print axioms registered_delayed_remainder_kept

end Source

section Prefix

variable {V : Type*} [AddCommGroup V]

/-- The source increment with index k enters at edge k+2. -/
def registeredDelayedPrefix (increments : ℕ → V) (i : ℕ) : V :=
  ∑ k ∈ Finset.range (i-2), increments k

theorem registered_delayed_prefix_zero (increments : ℕ → V) :
    registeredDelayedPrefix increments 0 = 0 := by
  simp only [registeredDelayedPrefix,Nat.zero_sub,Finset.sum_range_zero]

theorem registered_delayed_prefix_step (increments : ℕ → V) (i : ℕ) :
    registeredDelayedPrefix increments (i+1)-registeredDelayedPrefix increments i =
      if 2 ≤ i then increments (i-2) else 0 := by
  by_cases late : 2 ≤ i
  · rw [if_pos late]
    unfold registeredDelayedPrefix
    rw [show i+1-2 = (i-2)+1 by omega,Finset.sum_range_succ]
    abel
  · have first : i-2 = 0 := by omega
    have next : i+1-2 = 0 := by omega
    simp only [if_neg late,registeredDelayedPrefix,first,next,Finset.sum_range_zero,sub_self]

/-- After the last edge, exactly two increments remain when the source
schedule has at least two entries. Neither term is discarded. -/
theorem registered_delayed_prefix_tail (increments : ℕ → V) (L : ℕ) (positive : 1 ≤ L) :
    (∑ k ∈ Finset.range (L+1), increments k)-registeredDelayedPrefix increments (L+1) =
      increments (L-1)+increments L := by
  have before : (∑ k ∈ Finset.range L, increments k) =
      (∑ k ∈ Finset.range (L-1), increments k)+increments (L-1) := by
    simpa only [Nat.sub_add_cancel positive] using Finset.sum_range_succ increments (L-1)
  unfold registeredDelayedPrefix
  rw [show L+1-2 = L-1 by omega,Finset.sum_range_succ,before]
  abel

/-- A one-entry schedule has one unentered term, not two copies. -/
theorem registered_delayed_prefix_single (increments : ℕ → V) :
    (∑ k ∈ Finset.range (0+1), increments k)-registeredDelayedPrefix increments (0+1) =
      increments 0 := by
  simp [registeredDelayedPrefix]

#print axioms registeredDelayedPrefix
#print axioms registered_delayed_prefix_zero
#print axioms registered_delayed_prefix_step
#print axioms registered_delayed_prefix_tail
#print axioms registered_delayed_prefix_single

end Prefix

theorem registered_delayed_last_remainder
    {n L : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (seed : SchwartzMap (CriticalEmbedding.E n) V)
    (increments : ℕ → SchwartzMap (CriticalEmbedding.E n) V)
    (balance : Fin (L+1+1) → SchwartzMap (CriticalEmbedding.E n) V)
    (positive : 1 ≤ L) (total : seed = ∑ k ∈ Finset.range (L+1), increments k) :
    registeredDelayedRemainder seed balance
      (fun i => registeredDelayedPrefix increments i.val) (Fin.last (L+1)) =
        balance (Fin.last (L+1))+increments (L-1)+increments L := by
  change balance (Fin.last (L+1))+(seed-registeredDelayedPrefix increments (L+1)) = _
  rw [total,registered_delayed_prefix_tail increments L positive]
  abel

#print axioms registered_delayed_last_remainder

variable {n h depth : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
  {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ₁ : ℝ}
  {N₁ : NormalMeanChart S h F₁ chart σ₁} {yc : CriticalEmbedding.E n}

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {s : ℝ // 0 < s}

/-- Place the actual delayed returns using the original full folded row.
The finite prefix and residual refer to the same frozen kernel, center,
carrier, gate family and physical columns. The last formula preserves
the residual and every unentered source term with their signs. -/
theorem MaterialHaarRoom.registered_actual_delayed_terminal_placement
    (P : MaterialHaarRoom law body N₁ yc)
    (c : X) (center : c ∈ P.window) (d : Pos) (β : Fin 2 → StrongDual ℝ X)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    (gate : ℕ → X → ℝ) (reg : ∀ i, ContDiff ℝ ∞ (gate i))
    (compact : ∀ i, HasCompactSupport (gate i))
    (held : ∀ i, tsupport (gate i) ⊆ P.window ∩ chart.target)
    (nested : ∀ i < depth+1, ∀ z ∈ tsupport (gate i), gate (i+1) z = 1)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (balance «prefix» : Fin (depth+1+1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (start : balance 0 = «prefix» 0)
    (A B : Fin (depth+1) → SchwartzMap X ℂ)
    (a b : Fin (depth+1) → SchwartzMap X (StrongDual ℝ X))
    (actual : X → ℂ) (R I : X → StrongDual ℝ S)
    {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let cov := fun i => ordinaryReturnCovectors c d β actual (A i) (B i) (a i) (b i)
    let first := fun (F : X → StrongDual ℝ S) (i : Fin (depth+1)) => if i = 0 then F else 0
    let row := fun z v => (R z v : ℂ)+Complex.I*(I z v : ℂ)
    let x := fun y : X => c+(d:ℝ) • y
    let proj := fun z => metricKernelProjection (N₁.metric z) (N₁.row z)
    let hom := fun (i : Fin (depth+1)) z k =>
      (homogeneousStress N₁.stress G (fun y => gate i.val y • (cov i y).1) z k : ℂ)+
        Complex.I*(homogeneousStress N₁.stress G (fun y => gate i.val y • (cov i y).2) z k : ℂ)
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ContDiffOn ℝ ∞ actual Ω → ContDiffOn ℝ ∞ R Ω → ContDiffOn ℝ ∞ I Ω →
    (∀ z ∈ Ω, z ∉ tsupport (gate 0) → R z = 0 ∧ I z = 0) →
    (∀ y (q : (N₁.row c).ker), seed y q = row (x y) (proj (x y) q.val)/2) →
    (∀ i y (q : (N₁.row c).ker), hom i (x y) (proj (x y) q.val) =
      actual (x y)*(balance i.castSucc y q+
        («prefix» i.succ y q-«prefix» i.castSucc y q)-balance i.succ y q)) →
    ∃ U V : Fin (depth+1) → M → Y,
      (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) ∧ (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V i)) ∧
      (∀ i, tsupport (U i) ⊆ chart.symm '' tsupport (gate i.val)) ∧
      (∀ i, tsupport (V i) ⊆ chart.symm '' tsupport (gate i.val)) ∧
      (∀ i, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω
        (gate i.val) (cov i) actual (first R i) (first I i) (U i) (V i)) ∧
      tsupport (∑ i, U i) ⊆ chart.symm '' tsupport (gate depth) ∧
      tsupport (∑ i, V i) ⊆ chart.symm '' tsupport (gate depth) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i, U i) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i, V i) ∧
      ∀ z ∈ Ω, ∀ u w : X,
        let v := N₁.stress.symm (symmetricSquareProduct X u w)
        let strain := fun f => quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ f) z
        ∀ q : (N₁.row c).ker, proj z q.val = proj z v →
          let y := (d:ℝ)⁻¹ • (z-c)
          (strain (∑ i, U i) : ℂ)+Complex.I*(strain (∑ i, V i) : ℂ)-actual z*row z v =
            -(2*(actual z*(balance (Fin.last (depth+1)) y q+
              (seed y q-«prefix» (Fin.last (depth+1)) y q)))) := by
  intro Ω G str cov first row x proj hom metric geo phase realPart imagPart off initial link
  let src := registeredDelayedRemainder seed balance «prefix»
  have init (y : X) (q : (N₁.row c).ker) :
      src 0 y q = row (x y) (proj (x y) q.val)/2 := by
    rw [show src 0 = seed from registered_delayed_remainder_initial seed balance «prefix» start]
    exact initial y q
  have links (i : Fin (depth+1)) (y : X) (q : (N₁.row c).ker) :
      hom i (x y) (proj (x y) q.val) = actual (x y)*(src i.castSucc y q-src i.succ y q) := by
    have step := congrArg (fun f : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ) => f y q)
      (registered_delayed_remainder_difference seed balance «prefix» i)
    change src i.castSucc y q-src i.succ y q =
      balance i.castSucc y q+(«prefix» i.succ y q-«prefix» i.castSucc y q)-balance i.succ y q at step
    rw [step]
    exact link i y q
  obtain ⟨U,V,su,sv,ku,kv,rep,heldU,heldV,smoothU,smoothV,read⟩ :=
    P.registered_actual_terminal_placement c center d β he sF nonzero gate reg compact held nested
      src A B a b actual R I metric geo phase realPart imagPart off init links
  refine ⟨U,V,su,sv,ku,kv,rep,heldU,heldV,smoothU,smoothV,?_⟩
  intro z hz u w v strain q same y
  exact read z hz u w q same

#print axioms MaterialHaarRoom.registered_actual_delayed_terminal_placement

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
