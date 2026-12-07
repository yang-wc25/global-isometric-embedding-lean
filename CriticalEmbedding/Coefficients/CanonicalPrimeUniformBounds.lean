import CriticalEmbedding.Coefficients.Checks.SparseSupport
import CriticalEmbedding.Coefficients.Continuation.RestoredDirectedShifts
import CriticalEmbedding.Coefficients.Continuation.StrongPhysicalDetection
import CriticalEmbedding.Coefficients.Continuation.CompactPrincipalMinorMargin
import CriticalEmbedding.Incidence.MeasuringCoupling

/-!
# Numerical elections, restricted row counts, and the measuring coupling

For a block of held scores the left kernel consists of the relations
among the scores, whereas the right kernel consists of the stresses they
annihilate. The first two sections pass from the sparse bound on the former
to bounds on the latter, through the actual list of appended scalar scores.

For the restriction-rank test in manuscript lines 1322–1335, the independent
ordinary rows are outside the five-slot measuring blocks. Keeping these
rows, rather than transporting a rank ratio on a varying image by openness,
gives an exact transfer to the solved array. In particular this transfer
does not require a uniform lower bound on all positive singular values.
-/

namespace CriticalEmbedding.Coefficients

open Continuation Matrix Set Manifold
open scoped Classical ContDiff

section SparseBlock

variable {K : Type*} [Field K]

/-- Transfer the sparse coefficient-space bound to the space of actual
row relations by the injective formal synthesis. The true rows are the
rows of `B`. A relation in their coefficients is in the kernel of its
transpose, even if the material restriction plane has lowered the rank. -/
theorem sparseHeldRelationBound {v m d r Δ : ℕ}
    (B : Matrix (Fin m) (Fin d) K)
    (F : (Fin m → K) →ₗ[K] Matrix (Fin v) (Fin v) K)
    (hF : Function.Injective F) (star : Fin v → Finset (Fin v))
    (hdegree : ∀ i, (star i).card ≤ Δ + 1)
    (hformal : ∀ c ∈ B.transpose.mulVecLin.ker,
      (F c).IsSymm ∧ (F c).rank ≤ r ∧ ∀ i j, j ∉ star i → F c i j = 0) :
    Module.finrank K B.transpose.mulVecLin.ker ≤ r * (Δ + 1) := by
  let L := B.transpose.mulVecLin.ker
  let U := L.map F
  have hU : ∀ D ∈ U,
      D.IsSymm ∧ D.rank ≤ r ∧ ∀ i j, j ∉ star i → D i j = 0 := by
    rintro _ ⟨c, hc, rfl⟩
    exact hformal c hc
  let f : L →ₗ[K] U :=
    (F.comp L.subtype).codRestrict U (fun c => ⟨c.val, c.property, rfl⟩)
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (hF (congrArg Subtype.val h))
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans
    (Phase1Check.sparseFinrankBound star U hdegree hU)

/-- The number of stress coordinates surviving the special rows,
including the reserve, counts each independent row exactly once. -/
theorem restrictedRowBalance {m d : ℕ} (B : Matrix (Fin m) (Fin d) K) :
    Module.finrank K B.mulVecLin.ker + m =
      d + Module.finrank K B.transpose.mulVecLin.ker := by
  have h := B.mulVecLin.finrank_range_add_finrank_ker
  have ht := B.transpose.mulVecLin.finrank_range_add_finrank_ker
  change B.rank + Module.finrank K B.mulVecLin.ker = _ at h
  change B.transpose.rank + Module.finrank K B.transpose.mulVecLin.ker = _ at ht
  simp only [Module.finrank_pi, Fintype.card_fin] at h ht
  rw [B.rank_transpose] at ht
  omega

end SparseBlock

section NumericalElection

variable {Master Slot D : Type*} [Fintype Master] [Fintype Slot] [Fintype D]
  {Row Name Axis : Master → Type*}
  [∀ m, Fintype (Row m)] [∀ m, Fintype (Name m)] [∀ m, Fintype (Axis m)]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The restored numerical election and the physical material test on its
original integer rows. All master identities, restored denominators, and the
specified joint open window refer to the scales chosen in the same election.
Every full minor gives the dual image of the one material differential. -/
theorem physicalNumericalElection {n : ℕ} (hn : 0 < n)
    (T : ∀ m, Matrix (Name m) (Row m) ℚ)
    (W : Set (OldRealArray n × MasterRealArrays Row Name Axis × (Slot → ℝ)))
    (hW : IsOpen W) (hseed : HasNumericalSeed n T W) (Nmin : Master → ℕ)
    (owner : Slot → Fin (2 * n) ⊕ Fin (2 * n))
    (left right : D → Slot) (hdistinct : ∀ d, left d ≠ right d)
    (u v : D → ℝ) (huv : ∀ d, u d ≠ 0 ∨ v d ≠ 0)
    (Ψ : M → Fin (n / 20) → ℝ) :
    ∃ (N₁ N₂ : ℕ) (A : Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℤ)
      (N : Master → ℕ) (a : ∀ m, Row m × Axis m → ℤ)
      (b : ∀ m, Matrix (Name m) (Axis m) ℤ) (normalized actual : Slot → ℝ),
      0 < N₁ ∧ 0 < N₂ ∧ ElectedOldRowTests n A ∧
      (∀ m, 0 < N m ∧ Nmin m ≤ N m) ∧
      ((fun i j => (A i j : ℝ) / oldBatchScale N₁ N₂ i),
        ((fun m => scaledIntegerVector (a m) (N m)),
          fun m (ij : Name m × Axis m) => (b m ij.1 ij.2 : ℝ) / N m), normalized) ∈ W ∧
      (∀ m i j, (b m i j : ℚ) / N m = ∑ k, T m i k * ((a m (k, j) : ℚ) / N m)) ∧
      (∀ i, actual i = oldBatchScale N₁ N₂ (owner i) * normalized i) ∧
      (∀ d, u d * actual (left d) + v d * actual (right d) ≠ 0) ∧
      ∀ x : M, MDifferentiableAt I 𝓘(ℝ, Fin (n / 20) → ℝ) Ψ x →
        (∀ e : Fin (n / 20) ↪ (Fin (2 * n) ⊕ Fin (2 * n)),
          Submodule.span ℝ (Set.range fun k : Fin (n / 20) => (mvfderiv I
            (fun y => dotProduct (fun j => (A (e k) j : ℝ)) (Ψ y)) x :
            TangentSpace I x →L[ℝ] ℝ).toLinearMap) =
          LinearMap.range (mvfderiv I Ψ x :
            TangentSpace I x →L[ℝ] (Fin (n / 20) → ℝ)).toLinearMap.dualMap) ∧
        (∀ (s : ℝ), 0 < s → ∀ w : TangentSpace I x, mvfderiv I Ψ x w ≠ 0 →
          let active := Finset.univ.filter fun i => mvfderiv I
            (fun y => dotProduct (fun j => (A i j : ℝ)) (Ψ y) / s) x w ≠ 0
          4 * n - n / 20 + 1 ≤ active.card ∧ ∃ L ⊆ active, L.card = (31 * n + 9) / 10) := by
  obtain ⟨N₁, N₂, A, N, a, b, normalized, actual, h₁, h₂, hA, hN,
      hwindow, hmaster, hscale, havoid⟩ :=
    commonNumericalElectionRestoredDirected hn T W hW hseed Nmin
      owner left right hdistinct u v huv
  refine ⟨N₁, N₂, A, N, a, b, normalized, actual, h₁, h₂, hA, hN,
    hwindow, hmaster, hscale, havoid, ?_⟩
  intro x hx
  exact ⟨fun e => materialCharacterDualImage A e (hA.fullMinor e) Ψ x hx,
    fun s hs w hw => twoBatchPhysicalVaryingLabels A hA.fullMinor Ψ s hs x w hx hw⟩

end NumericalElection

section AppendedScores

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Read the fresh scores in their prescribed order, within the stress
space that already kills the initial special block and its reserve. -/
def appendedKernel (L : Submodule K V) (scores : List (V →ₗ[K] K)) : Submodule K V :=
  match scores with
  | [] => L
  | f :: rest => appendedKernel (L ⊓ f.ker) rest

@[simp] theorem mem_appendedKernel (L : Submodule K V) (scores : List (V →ₗ[K] K))
    (v : V) : v ∈ appendedKernel L scores ↔ v ∈ L ∧ ∀ f ∈ scores, f v = 0 := by
  induction scores generalizing L with
  | nil => simp [appendedKernel]
  | cons f scores ih =>
    rw [appendedKernel, ih]
    constructor
    · rintro ⟨⟨hL, hf⟩, hrest⟩
      refine ⟨hL, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with heq | hmem
      · subst g
        exact hf
      · exact hrest g hmem
    · rintro ⟨hL, h⟩
      exact ⟨⟨hL, h f (List.mem_cons_self)⟩,
        fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

theorem appendedKernel_le (L : Submodule K V) (scores : List (V →ₗ[K] K)) :
    appendedKernel L scores ≤ L :=
  fun v hv => ((mem_appendedKernel L scores v).mp hv).1

/-- Count a stall only while the prefix annihilator still has at least
`k` dimensions. Whether the incoming score vanishes is tested on that very
prefix, with all the earlier scores present. -/
noncomputable def largePrefixStalls (k : ℕ) (L : Submodule K V)
    (scores : List (V →ₗ[K] K)) : ℕ := by
  classical
  exact match scores with
  | [] => 0
  | f :: rest =>
    (if k ≤ Module.finrank K L ∧ L ≤ f.ker then 1 else 0) +
      largePrefixStalls k (L ⊓ f.ker) rest

/-- When the final kernel has at least `k` dimensions, every stall belongs
to the charged part of the process. Every other score reduces dimension. -/
theorem appendedKernel_rank_balance (k : ℕ) (scores : List (V →ₗ[K] K))
    (L : Submodule K V) (hk : k ≤ Module.finrank K (appendedKernel L scores)) :
    Module.finrank K (appendedKernel L scores) + scores.length ≤
      Module.finrank K L + largePrefixStalls k L scores := by
  classical
  induction scores generalizing L with
  | nil =>
    have hnil : appendedKernel L [] = L := by rw [appendedKernel]
    exact Nat.add_le_add
      (le_of_eq (congrArg (fun S : Submodule K V => Module.finrank K S) hnil))
      (Nat.zero_le _)
  | cons f scores ih =>
    change k ≤ Module.finrank K (appendedKernel (L ⊓ f.ker) scores) at hk
    have h := ih (L ⊓ f.ker) hk
    have hL : k ≤ Module.finrank K L :=
      hk.trans (Submodule.finrank_mono
        (le_trans (appendedKernel_le (L ⊓ f.ker) scores) inf_le_left))
    change Module.finrank K (appendedKernel (L ⊓ f.ker) scores) +
        (f :: scores).length ≤ Module.finrank K L + largePrefixStalls k L (f :: scores)
    have step : largePrefixStalls k L (f :: scores) =
        (if k ≤ Module.finrank K L ∧ L ≤ f.ker then 1 else 0) +
          largePrefixStalls k (L ⊓ f.ker) scores := by rw [largePrefixStalls]
    rw [step, List.length_cons]
    by_cases hf : L ≤ f.ker
    · have heq : L ⊓ f.ker = L := inf_eq_left.mpr hf
      rw [if_pos ⟨hL,hf⟩,heq]
      rw [heq] at h
      omega
    · have hstrict : Module.finrank K ↥(L ⊓ f.ker : Submodule K V) < Module.finrank K L := by
        apply lt_of_not_ge
        intro hge
        have heq : L ⊓ f.ker = L := Submodule.eq_of_le_of_finrank_le inf_le_left hge
        have hsub : L ⊓ f.ker ≤ f.ker := inf_le_right
        rw [heq] at hsub
        exact hf hsub
      rw [if_neg (fun h => hf h.2), zero_add]
      omega

/-- The two possible endings of the prefix argument in lines 1381–1391.
The input matrix and list can depend on the material plane. The returned
inequality itself has no election or rank assumptions. -/
theorem restrictedHeldCount {m d : ℕ} (B : Matrix (Fin m) (Fin d) K)
    (scores : List ((Fin d → K) →ₗ[K] K)) (k : ℕ) :
    Module.finrank K (appendedKernel B.mulVecLin.ker scores) < k ∨
      Module.finrank K (appendedKernel B.mulVecLin.ker scores) + m + scores.length ≤
        d + Module.finrank K B.transpose.mulVecLin.ker +
          largePrefixStalls k B.mulVecLin.ker scores := by
  by_cases hk : k ≤ Module.finrank K (appendedKernel B.mulVecLin.ker scores)
  · right
    have hp := appendedKernel_rank_balance k scores B.mulVecLin.ker hk
    have hb := restrictedRowBalance B
    omega
  · exact Or.inl (lt_of_not_ge hk)

/-- The same count after inserting the sparse rank-sixteen initial estimate.
The `extra` term is `n-1` on a hyperplane and zero on a codimension-two
plane. Omitted rows and chargeable stalls are displayed separately. This
is the deterministic consequence of the sparse and stall exclusions. -/
theorem oneTwoDirectionCount {v m d Δ S dropped extra : ℕ}
    (B : Matrix (Fin m) (Fin d) K)
    (F : (Fin m → K) →ₗ[K] Matrix (Fin v) (Fin v) K)
    (hF : Function.Injective F) (star : Fin v → Finset (Fin v))
    (hdegree : ∀ i, (star i).card ≤ Δ + 1)
    (hformal : ∀ c ∈ B.transpose.mulVecLin.ker,
      (F c).IsSymm ∧ (F c).rank ≤ 16 ∧ ∀ i j, j ∉ star i → F c i j = 0)
    (scores : List ((Fin d → K) →ₗ[K] K))
    (hinventory : d ≤ m + scores.length + dropped + extra) :
    Module.finrank K (appendedKernel B.mulVecLin.ker scores) ≤
      max (S / 2) (extra + dropped + 16 * (Δ + 1) +
        largePrefixStalls (S / 2) B.mulVecLin.ker scores) := by
  obtain hsmall | hlarge := restrictedHeldCount B scores (S / 2)
  · exact hsmall.le.trans (le_max_left _ _)
  · have hrel := sparseHeldRelationBound B F hF star hdegree hformal
    apply le_trans _ (le_max_right _ _)
    omega

/-- Explicit constants for the absolute square-root loss. The degree and
omission multipliers are fixed independently of the plane and of the material
manifold. The geometric exclusion of eight square-root-many stalls supplies
the final inequality on the computed prefix count. -/
theorem oneTwoDirectionAbsoluteBound {v m d Δ S dropped extra Cdegree Comitted : ℕ}
    (B : Matrix (Fin m) (Fin d) K)
    (F : (Fin m → K) →ₗ[K] Matrix (Fin v) (Fin v) K)
    (hF : Function.Injective F) (star : Fin v → Finset (Fin v))
    (hdegree : ∀ i, (star i).card ≤ Δ + 1)
    (hformal : ∀ c ∈ B.transpose.mulVecLin.ker,
      (F c).IsSymm ∧ (F c).rank ≤ 16 ∧ ∀ i j, j ∉ star i → F c i j = 0)
    (scores : List ((Fin d → K) →ₗ[K] K))
    (hinventory : d ≤ m + scores.length + dropped + extra)
    (hΔ : Δ + 1 ≤ Cdegree * S) (hdrop : dropped ≤ Comitted * S)
    (hstalls : largePrefixStalls (S / 2) B.mulVecLin.ker scores ≤ 8 * S) :
    Module.finrank K (appendedKernel B.mulVecLin.ker scores) ≤
      extra + (Comitted + 16 * Cdegree + 8) * S := by
  apply (oneTwoDirectionCount B F hF star hdegree hformal scores hinventory).trans
  apply max_le
  · have hhalf : S / 2 ≤ S := Nat.div_le_self _ _
    have h8 : S ≤ 8 * S := by omega
    simpa only [Nat.add_mul, Nat.mul_assoc] using
      (show S / 2 ≤ extra + (Comitted * S + 16 * (Cdegree * S) + 8 * S) by omega)
  · simp only [Nat.add_mul, Nat.mul_assoc]
    omega

end AppendedScores

section OrdinaryCoupling

open Incidence

variable {Site Color Name E H M : Type*} [Fintype Site] [Fintype Name]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The exact ordinary covectors in the jointly solved system. Dependencies
of a five-slot row on its receiver, including mutual coupling across colors,
cannot affect this equality on an unassigned row. -/
theorem ordinaryMeasuringDifferentials
    (A : MeasuringLayout Site Color Name) (η : Site → M → ℝ)
    (b Φ : M → Name → ℝ) (ε : ℝ)
    (hsolve : ∀ y, couplingOperator (A.operator η) (ε, y) (Φ y) = b y)
    (x : M) (i : Name) (hi : A.slot i = none) :
    mvfderiv I (fun y => Φ y i) x = mvfderiv I (fun y => b y i) x := by
  have heq : (fun y => Φ y i) = fun y => b y i :=
    funext fun y => A.solved_unassigned_row η (b y) (Φ y) ε y (hsolve y) i hi
  rw [heq]

/-- The ordinary restrictions as a set of stresses. `coordinate` may read
the real firsts in a material chart or read them in its complexification.
No inverse for that coordinate map is used in the equality below. -/
def ordinarySquareKernel {K : Type*} [Field K] {d : ℕ}
    (live : Set Name) (first : Name → Fin d → K) :
    Set (Matrix (Fin d) (Fin d) K) :=
  {Q | ∀ i ∈ live, dotProduct (first i) (Q *ᵥ first i) = 0}

/-- One actual solution radius, with equality of the entire ordinary
annihilator on every material fiber, for every permissible retained list.
This includes nonreal symmetric stresses through complex coordinates. -/
theorem measuredOrdinaryKernelAgreement [CompactSpace M]
    (A : MeasuringLayout Site Color Name) (η : Site → M → ℝ)
    (b : M → Name → ℝ) (hη : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (η s))
    (hb : ContMDiff I 𝓘(ℝ, Name → ℝ) ∞ b) {K : Type*} [Field K] {d : ℕ}
    (coordinate : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) → Fin d → K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (-δ) δ,
      let Φ := fun x => couplingInverse (A.operator η) (ε, x) (b x)
      ContMDiff I 𝓘(ℝ, Name → ℝ) ∞ Φ ∧
      ∀ (x : M) (live : Set Name), (∀ i ∈ live, A.slot i = none) →
        ordinarySquareKernel live
            (fun i => coordinate x (mvfderiv I (fun y => Φ y i) x)) =
          ordinarySquareKernel live
            (fun i => coordinate x (mvfderiv I (fun y => b y i) x)) := by
  obtain ⟨δ, hδ, hall⟩ := A.exists_solved_material η b hη hb
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨hsmooth, hsolve⟩ := hall ε hε
  refine ⟨hsmooth, ?_⟩
  intro x live hlive
  ext Q
  change (∀ i ∈ live, _ = 0) ↔ ∀ i ∈ live, _ = 0
  constructor
  · intro h i hi
    have heq := ordinaryMeasuringDifferentials (I := I) A η b _ ε hsolve x i (hlive i hi)
    simpa only [heq] using h i hi
  · intro h i hi
    have heq := ordinaryMeasuringDifferentials (I := I) A η b _ ε hsolve x i (hlive i hi)
    simpa only [heq] using h i hi

/-- The actual stress satisfies the original ordinary equations when its
held scores on these names are positive rescalings of their true squares.
The multiplier may depend on the material, pulse and angle mark. -/
theorem stress_mem_ordinarySquareKernel {K : Type*} [Field K] {d : ℕ}
    (live : Set Name) (first : Name → Fin d → K) (Q : Matrix (Fin d) (Fin d) K)
    (weight : Name → K) (hnz : ∀ i ∈ live, weight i ≠ 0)
    (hheld : ∀ i ∈ live, weight i * dotProduct (first i) (Q *ᵥ first i) = 0) :
    Q ∈ ordinarySquareKernel live first := by
  intro i hi
  exact (mul_eq_zero.mp (hheld i hi)).resolve_left (hnz i hi)

/-- Apply the raw erasure test directly on the moving basic image of the
same public map. The implication is simultaneous for every mark and every
nonzero stress annihilating the weighted ordinary measurements there. Both
ambient and restriction rank use the very same stress. -/
theorem measuredRankExclusion [CompactSpace M]
    (A : MeasuringLayout Site Color Name) (η : Site → M → ℝ)
    (b : M → Name → ℝ) (hη : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (η s))
    (hb : ContMDiff I 𝓘(ℝ, Name → ℝ) ∞ b)
    {K Mark : Type*} [Field K] {d p : ℕ} (base : Mark → M)
    (coordinate : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) → Fin d → K)
    (basic : Mark → Matrix (Fin d) (Fin p) K) (live : Mark → Set Name)
    (hlive : ∀ z i, i ∈ live z → A.slot i = none) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (-δ) δ,
      let Φ := fun x => couplingInverse (A.operator η) (ε, x) (b x)
      let first := fun z i => coordinate (base z) (mvfderiv I (fun y => Φ y i) (base z))
      let raw := fun z i => coordinate (base z) (mvfderiv I (fun y => b y i) (base z))
      ∀ z, ∀ Q : Matrix (Fin d) (Fin d) K, Q ≠ 0 → Q.IsSymm →
        (∀ Q₀ ∈ ordinarySquareKernel (live z) (raw z), Q₀ ≠ 0 → Q₀.IsSymm →
          97 * d / 100 ≤ Q₀.rank ∧
          9 * (basic z).rank < 10 * ((basic z).transpose * Q₀ * basic z).rank) →
        ∀ weight : Name → K, (∀ i ∈ live z, weight i ≠ 0) →
          (∀ i ∈ live z, weight i * dotProduct (first z i) (Q *ᵥ first z i) = 0) →
          97 * d / 100 ≤ Q.rank ∧
            9 * (basic z).rank < 10 * ((basic z).transpose * Q * basic z).rank := by
  obtain ⟨δ, hδ, hall⟩ := measuredOrdinaryKernelAgreement A η b hη hb coordinate
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  dsimp only
  intro z Q hQ hsym hraw weight hnz hheld
  have hker := (hall ε hε).2 (base z) (live z) (hlive z)
  apply hraw Q _ hQ hsym
  rw [← hker]
  exact stress_mem_ordinarySquareKernel _ _ Q weight hnz hheld

end OrdinaryCoupling

section CompactRestriction

variable {K P Z : Type*} [NontriviallyNormedField K] [PseudoMetricSpace P]
  [TopologicalSpace Z]

/-- A corank-at-most-one family has an absolute integer floor even for
arbitrary continuous perturbations of both the form and image. It is
strictly above ninety percent of the *smallest permitted* image dimension.
There is a compact determinant margin for this fixed order. At rank jumps
the sharp relative estimate for the perturbed family has an additive nine
in the integer inequality. The exact relative result for the actual solved
ordinary rows is provided separately by `measuredRankExclusion`. -/
theorem absoluteMovingRestrictionFloor {d p : ℕ}
    (A : P × Z → Matrix (Fin d) (Fin p) K)
    (Q : P × Z → Matrix (Fin d) (Fin d) K)
    (hA : Continuous A) (hQ : Continuous Q) (T : Set Z) (hT : IsCompact T)
    (p₀ : P) (hsym : ∀ z ∈ T, (Q (p₀, z)).IsSymm)
    (himage : ∀ z ∈ T, p - 1 ≤ (A (p₀, z)).rank)
    (hratio : ∀ z ∈ T, 9 * (A (p₀, z)).rank <
      10 * ((A (p₀, z)).transpose * Q (p₀, z) * A (p₀, z)).rank) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Metric.closedBall p₀ δ, ∀ z ∈ T,
      let G := (A (t, z)).transpose * Q (t, z) * A (t, z)
      (9 * (p - 1)) / 10 + 1 ≤ G.rank ∧
      9 * (A (t, z)).rank < 10 * G.rank + 9 ∧
      ∃ r : ℕ, (9 * (p - 1)) / 10 + 1 ≤ r ∧
        ∃ e : Fin r ↪ Fin p, δ < ‖(G.submatrix e e).det‖ := by
  let G := fun w : P × Z => (A w).transpose * Q w * A w
  have hG : Continuous G := by
    apply continuous_matrix
    intro i j
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  have hbase (z : Z) (hz : z ∈ T) : (G (p₀, z)).IsSymm ∧
      (9 * (p - 1)) / 10 + 1 ≤ (G (p₀, z)).rank := by
    constructor
    · have h := hsym z hz
      change (Q (p₀, z)).transpose = Q (p₀, z) at h
      change ((A (p₀, z)).transpose * Q (p₀, z) * A (p₀, z)).transpose = _
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, h, G, Matrix.mul_assoc]
    · have him := himage z hz
      have hr := hratio z hz
      change (9 * (p - 1)) / 10 + 1 ≤
        ((A (p₀, z)).transpose * Q (p₀, z) * A (p₀, z)).rank
      omega
  obtain ⟨δ, hδ, hall⟩ := compactPrincipalMinorMargin G hG T hT p₀ _ hbase
  refine ⟨δ, hδ, ?_⟩
  intro t ht z hz
  obtain ⟨hminor, hfloor⟩ := hall t ht z hz
  refine ⟨hfloor, ?_, hminor⟩
  have him : (A (t, z)).rank ≤ p := by simpa using (A (t, z)).rank_le_width
  change 9 * (A (t, z)).rank < 10 * (G (t, z)).rank + 9
  omega

end CompactRestriction

end CriticalEmbedding.Coefficients
