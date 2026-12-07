import CriticalEmbedding.Endpoint.RetainedRowDimension
import CriticalEmbedding.Coefficients.RealInertiaElection

/-!
# One fixed dimension for the retained construction

The largest square-root coefficient produced by the named graph is 13579.
It is a numerical constant: 16 times the closed-star coefficient 846, the
35 omitted targets, and the eight stalls. The threshold in this file has
no free coefficient. It simultaneously pays the actual named inventory,
all sparse-rank regimes, the real and complex inertia tests, the masked
score lists, and the logarithmic pencil charges.

The geometric exclusions are still needed on the actual material rows.
In particular neither the formal rank-sixteen assertion nor the bound on
the number of stalls follows from a large ambient dimension alone. The
last theorem applies the dimension choice to the actual appended kernel
after those two geometric assertions have been supplied. No manifold,
metric, atlas cardinality, component count or differentiability grade is
an argument of the chosen natural number.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Coefficients.Continuation
open scoped Classical

/-- Increasing a dimension-only coefficient increases its explicit tail. -/
theorem arithmeticThreshold_monotone : Monotone arithmeticThreshold := by
  intro a b hab
  exact max_le_max le_rfl (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left 200 (Nat.add_le_add_right hab 128)) 2)

theorem absoluteDimensionThreshold_monotone : Monotone absoluteDimensionThreshold := by
  intro a b hab
  exact arithmeticThreshold_monotone
    (Nat.mul_le_mul_left 100000000 (Nat.add_le_add_right hab 1))

/-- A closed natural-number expression, fixed before any geometric data. -/
def fixedDimensionThreshold : ℕ := absoluteDimensionThreshold 13579

/-- The same literal threshold covers the original masks, funded stars,
and the larger corank constant produced from the actual appended rows. -/
theorem fixedDimensionThreshold_covers {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    2 ^ 40 ≤ n ∧ absoluteDimensionThreshold 45 ≤ n ∧
      absoluteDimensionThreshold 846 ≤ n ∧ arithmeticThreshold 13579 ≤ n := by
  have hfixed : absoluteDimensionThreshold 13579 ≤ n := hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans hn
  · exact (absoluteDimensionThreshold_monotone (by decide : 45 ≤ 13579)).trans hfixed
  · exact (absoluteDimensionThreshold_monotone (by decide : 846 ≤ 13579)).trans hfixed
  · exact (arithmeticThreshold_monotone
      (by norm_num : 13579 ≤ 100000000 * (13579 + 1))).trans hfixed

/-- This is the previous numerical theorem with its last free coefficient
instantiated by the graph's actual absolute corank constant. -/
theorem fixedAbsoluteDimensionNumerics {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    AbsoluteDimensionNumerics n 13579 := absoluteDimensionNumerics 13579 n hn

private theorem fixed_degree_budget (n : ℕ) :
    846 * ceilSqrt n - 1 ≤ sqrtAllowance 13579 n := by
  unfold sqrtAllowance
  omega

private theorem fixed_loss_budget (n : ℕ) :
    13579 * ceilSqrt n ≤ sqrtAllowance 13579 n := by
  unfold sqrtAllowance
  omega

private theorem fixed_entry_budget (n : ℕ) :
    13579 * (n * ceilSqrt n) ≤ n * sqrtAllowance 13579 n := by
  calc
    _ = n * (13579 * ceilSqrt n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left n (fixed_loss_budget n)

private theorem fixed_omission_budget (n : ℕ) :
    35 * ceilSqrt n ≤ sqrtAllowance 13579 n := by
  unfold sqrtAllowance
  omega

private theorem fixed_mask_budget (n : ℕ) :
    46 * ceilSqrt n ≤ sqrtAllowance 13579 n := by
  unfold sqrtAllowance
  omega

/-- The square-root convention in the real inertia election is slightly
larger than the ceiling used by the named inventory. -/
theorem ceilSqrt_le_natSqrt_add_one (n : ℕ) : ceilSqrt n ≤ Nat.sqrt n + 1 := by
  apply Nat.ceil_le.mpr
  simpa only [Nat.cast_add, Nat.cast_one] using
    (Real.real_sqrt_le_nat_sqrt_succ (a := n))

private theorem fixed_scale_budget {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    10000000000 * sqrtAllowance 13579 n ≤ n := by
  obtain ⟨_, hroot⟩ := max_le_iff.mp hn
  have hs := sqrtLossBudget hroot
    (le_refl ((100000000 * (13579 + 1)) * ceilSqrt n))
  unfold sqrtAllowance
  nlinarith only [hs, Nat.zero_le (ceilSqrt n)]

/-- Removing the two complete preliminary batches and all paid exceptional
slots leaves the ordinary inventory required by the actual real-rank
election. Its quadratic count is derived, rather than supplied separately. -/
theorem fixed_ordinary_rank_inventory {n count : ℕ} (hn : fixedDimensionThreshold ≤ n)
    (hcount : verticalSlotCount n ≤ count + inertiaBatchSlots n + 13579 * (n * ceilSqrt n)) :
    49 * n ^ 2 ≤ 200 * count := by
  have hnum := fixedAbsoluteDimensionNumerics hn
  have hpositive : 0 < n := hnum.positive
  have hS : 0 < ceilSqrt n := by
    by_contra! hz
    have hs : ceilSqrt n = 0 := by omega
    have hdim := dimension_le_ceilSqrt_sq n
    rw [hs, zero_pow (by decide)] at hdim
    exact (not_lt_of_ge hdim) hpositive
  have hB : 0 < sqrtAllowance 13579 n := Nat.mul_pos (by decide) hS
  have hquad := quadraticReserve_of_sqrtAllowance hnum.positive hB
    (fixed_scale_budget hn) (fixed_entry_budget n)
  have htri : n * (n + 1) ≤ 2 * criticalDim n + 1 := by
    unfold criticalDim
    omega
  have hsplit := hnum.reference.1
  have hheld : n ^ 2 ≤ 2 * verticalSlotCount n + 3 * n := by
    have hm : 1 ≤ 2 * n := by omega
    have hd : 2 * n - 1 + 1 = 2 * n := by omega
    nlinarith only [htri, hsplit, hd]
  have ht : 2 * (n / 2) ≤ n := by omega
  have ht2 : 4 * (n / 2) ^ 2 ≤ n ^ 2 := by
    nlinarith only [Nat.pow_le_pow_left ht 2]
  have hbatch : inertiaBatchSlots n ≤ (n / 2) * (n / 2 + 1) := by
    unfold inertiaBatchSlots
    omega
  have hbatch4 : 4 * inertiaBatchSlots n ≤ n ^ 2 + 2 * n := by
    nlinarith only [hbatch, ht, ht2]
  have hpaid : n ^ 2 ≤ 4 * count + 4 * (13579 * (n * ceilSqrt n)) + 8 * n := by
    nlinarith only [hheld, hbatch4, hcount]
  nlinarith only [hpaid, hquad, Nat.zero_le n, Nat.zero_le (13579 * (n * ceilSqrt n))]

/-- The low-rank pivot and Gram tests cover every eligible rank, with the
closed-star degree and the full direction loss charged simultaneously. -/
theorem fixed_smallRankMargins {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    SmallSparseRankMargins n (846 * ceilSqrt n - 1) (13579 * ceilSqrt n) :=
  (fixedAbsoluteDimensionNumerics hn).smallRank _ (fixed_degree_budget n)
    _ (fixed_loss_budget n)

/-- In the high-rank range the same choice pays all formal entries and
the rectangular rank test. The projected basic image may still vary. -/
theorem fixed_largeRankMargins {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    LargeSparseRankMargins n (846 * ceilSqrt n - 1) (13579 * ceilSqrt n)
      (13579 * (n * ceilSqrt n)) :=
  (fixedAbsoluteDimensionNumerics hn).largeRank _ (fixed_degree_budget n)
    _ (fixed_loss_budget n) _ (fixed_entry_budget n)

/-- The ordinary-slot and changed-name losses use distinct budgets. -/
theorem fixed_inertiaMargins {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    InertiaDimensionMargins n (13579 * (n * ceilSqrt n)) (35 * ceilSqrt n) :=
  (fixedAbsoluteDimensionNumerics hn).inertia _ (fixed_entry_budget n)
    _ (fixed_omission_budget n)

/-- The same finite threshold covers the whole complex form and every
basic restriction of dimension at least floor(n/400). -/
theorem fixed_complexRankMargins {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    ComplexRankDimensionMargins n (13579 * (n * ceilSqrt n)) :=
  (fixedAbsoluteDimensionNumerics hn).complexRank _ (fixed_entry_budget n)

/-- The three independent losses in the score election are all paid on
the same tail, including the second-mark dimension inequality. -/
theorem fixed_scoreListMargins {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    ScoreListMargins n (846 * ceilSqrt n - 1) (35 * ceilSqrt n) (46 * ceilSqrt n) :=
  (fixedAbsoluteDimensionNumerics hn).scores _ (fixed_degree_budget n)
    _ (fixed_omission_budget n) _ (fixed_mask_budget n)

/-- Count actual retained points and flags together with both programs
and the unused reserve. The additional slots are explicitly charged. -/
theorem fixed_named_inventory {n : ℕ} (hn : fixedDimensionThreshold ≤ n)
    (hp : 0 < n) {extra : ℕ} (he : extra ≤ 13579 * (n * ceilSqrt n)) :
    Nat.card (RetainedPlanePoint n) +
      Nat.card (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hp)) +
      templateSlots (retainedOldDegree n) + ⌈2 * (n : ℝ) * Real.sqrt n⌉₊ + extra <
        verticalSlotCount n :=
  (fixedAbsoluteDimensionNumerics hn).oldInventory hp _ (le_refl _) _ he

/-- There is a literal injection into the vertical coordinates of E(N).
No extra target coordinate is introduced for any named row or reserve. -/
theorem fixed_named_injection {n : ℕ} (hn : fixedDimensionThreshold ≤ n)
    (hp : 0 < n) {extra : ℕ} (he : extra ≤ 13579 * (n * ceilSqrt n)) :
    Nonempty ((RetainedPlanePoint n ⊕
      (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hp) ⊕
      (Fin (templateSlots (retainedOldDegree n)) ⊕
      (Fin ⌈2 * (n : ℝ) * Real.sqrt n⌉₊ ⊕ Fin extra)))) ↪ Fin (verticalSlotCount n)) :=
  retainedNames_embed_held (fixedDimensionThreshold_covers hn).2.2.2 hp (le_refl _) he

/-- All finite-field characteristics are covered by the same dimension.
The integer elections therefore do not choose a later dimension threshold. -/
theorem fixed_prime_election_fees {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    (∀ m > 100, 2 ^ (2 * n) * m ^ (n / 20) < m ^ (2 * n - 7 * n / 5)) ∧
    (2 : ℝ) ^ (n / 20) * Real.exp (-(9 / 50 : ℝ) * n) < 1 ∧
    (100 : ℝ) ^ (n / 20) * Real.exp (-(361 / 450 : ℝ) * n) < 1 :=
  ⟨(fixedAbsoluteDimensionNumerics hn).pencilArithmetic.largePrimes,
    (fixedAbsoluteDimensionNumerics hn).pencilArithmetic.smallPrimes⟩

/-- The dimension of the projective pencil test is the actual ceiling
expression, and the obstruction uses the same corank 96. -/
theorem fixed_pencil_obstruction {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    SignedPencilScratch.pencilTestDim 96 n + 1 ≤ n / 9 ∧ n / 9 ≤ n / 8 ∧
    ¬ (2 : ℤ) ^ ((pencilTestDimension n + 1) / 2 - 1) ∣
      SignedPencils.P02.gapAnnihilator n 96 :=
  ⟨(fixedAbsoluteDimensionNumerics hn).definiteSlice.1,
    (fixedAbsoluteDimensionNumerics hn).definiteSlice.2,
    (fixedAbsoluteDimensionNumerics hn).divisor⟩

/-- Both Schur tests use the same full corank loss. -/
theorem fixed_retained_pencil_charges {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    PencilExclusionMargins n (13579 * ceilSqrt n) ∧
    (∀ l, n / 20 ≤ l + 1 →
      n + n / 20 + 1 + 64 * (13579 * ceilSqrt n + 128 * ceilSqrt n + pencilTestDimension n)
        < 64 * l) ∧
    n + n / 20 + 1 + 2 * (13579 * ceilSqrt n + 4 * ceilSqrt n + pencilTestDimension n)
      < 2 * n :=
  retainedPencilCharges (fixedDimensionThreshold_covers hn).2.2.2

/-- Both actual isotropic-image inequalities imply the required indices
on the same chosen tail. This conclusion uses the measured rank and the
two measured image dimensions, without selecting a new form. -/
theorem fixed_measured_inertia_indices {n rank positive negative : ℕ}
    (hn : fixedDimensionThreshold ≤ n) (hrank : inertiaRankCutoff n < rank)
    (hp : 2 * (n / 2) + rank ≤
      n + ceilSqrt n + 2 * (35 * ceilSqrt n) + 2 * positive)
    (hm : 2 * (n / 2) + rank ≤
      n + ceilSqrt n + 2 * (35 * ceilSqrt n) + 2 * negative) :
    n / 8 ≤ positive ∧ n / 8 ≤ negative :=
  (fixed_inertiaMargins hn).indices hrank hp hm

/-- No parameter remains in this dimension certificate. Its fields
separate the graph arithmetic from the still-needed geometric producers. -/
structure FixedDimensionNumerics (n : ℕ) : Prop where
  sourceDimension : 7 ≤ n
  exactTarget : (2 * n - 1) + verticalSlotCount n = criticalDim n
  verticalRoom : 2 * n + 1 ≤ verticalSlotCount n
  colors : fundedColors n ≤ 35 * ceilSqrt n
  primaries : 3 * fundedGroups n ≤ 141 * ceilSqrt n
  lowRanks : SmallSparseRankMargins n (846 * ceilSqrt n - 1) (13579 * ceilSqrt n)
  highRanks : LargeSparseRankMargins n (846 * ceilSqrt n - 1) (13579 * ceilSqrt n)
    (13579 * (n * ceilSqrt n))
  realInertia : InertiaDimensionMargins n (13579 * (n * ceilSqrt n)) (35 * ceilSqrt n)
  complexRanks : ComplexRankDimensionMargins n (13579 * (n * ceilSqrt n))
  scoreLists : ScoreListMargins n (846 * ceilSqrt n - 1) (35 * ceilSqrt n) (46 * ceilSqrt n)
  pencilRanks : PencilExclusionMargins n (13579 * ceilSqrt n)
  restrictedSchur : ∀ l, n / 20 ≤ l + 1 →
    n + n / 20 + 1 + 64 * (13579 * ceilSqrt n + 128 * ceilSqrt n + pencilTestDimension n) < 64 * l
  fullSchur : n + n / 20 + 1 + 2 * (13579 * ceilSqrt n + 4 * ceilSqrt n + pencilTestDimension n) < 2 * n
  fourPoint : n + 1 + n / 20 + 4 * (3 * 96 + 2 * (n / 20) + 2 * 96 ^ 2) < 4 * n
  allGroups : 2 * n + n / 20 < 3916 * (n / (17 * 96))
  divisor : ¬ (2 : ℤ) ^ ((pencilTestDimension n + 1) / 2 - 1) ∣ SignedPencils.P02.gapAnnihilator n 96

theorem fixedDimensionNumerics {n : ℕ} (hn : fixedDimensionThreshold ≤ n) :
    FixedDimensionNumerics n := by
  have h := fixedAbsoluteDimensionNumerics hn
  obtain ⟨hlog, _⟩ := fixedDimensionThreshold_covers hn
  obtain ⟨colors, primaries⟩ := fundedProgramSizes h.positive
  obtain ⟨pencil, restricted, full⟩ := fixed_retained_pencil_charges hn
  exact {
    sourceDimension := by omega
    exactTarget := h.reference.1
    verticalRoom := h.reference.2.2.1
    colors := colors
    primaries := primaries
    lowRanks := fixed_smallRankMargins hn
    highRanks := fixed_largeRankMargins hn
    realInertia := fixed_inertiaMargins hn
    complexRanks := fixed_complexRankMargins hn
    scoreLists := fixed_scoreListMargins hn
    pencilRanks := pencil
    restrictedSchur := restricted
    fullSchur := full
    fourPoint := h.pencilArithmetic.fourPoints
    allGroups := h.pencilArithmetic.allGroups
    divisor := h.divisor }

/-- An absolute tail rather than a family of tails indexed by unknown
geometric constants. All ranks and basic-image dimensions remain quantified
inside the certificate, after the one natural number has been chosen. -/
theorem fixedDimensionNumerics_onTail :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, FixedDimensionNumerics n :=
  ⟨fixedDimensionThreshold, fun _ hn ↦ fixedDimensionNumerics hn⟩

/-- Apply the fixed threshold to the actual selected row shapes and the
actual appended scores. The same corank value is then admissible for both
Schur exclusions; its coefficient is not a new input to the theorem. -/
theorem fixed_retained_kernel_and_charges {n v m d extra : ℕ} {O Site : Type*}
    (hn : fixedDimensionThreshold ≤ n) (hp : 0 < n)
    (name : Fin v ↪ FundedVertex n O) (shape : Fin m → RetainedRowShape n O hp)
    (B : Matrix (Fin m) (Fin d) ℂ) (rows : Fin m → Matrix (Fin v) (Fin v) ℂ)
    (hfaith : Function.Injective (fundedFormalCombination rows))
    (hentries : ∀ b i j, rows b i j ≠ 0 → name i ∈ (shape b).footprint ∧ name j ∈ (shape b).footprint)
    (hformal : ∀ c ∈ B.transpose.mulVecLin.ker,
      (fundedFormalCombination rows c).IsSymm ∧ (fundedFormalCombination rows c).rank ≤ 16)
    (scores : List ((Fin d → ℂ) →ₗ[ℂ] ℂ)) (active : Finset Site)
    (target : Site → Fin (verticalSlotCount n)) (color : Site → Fin (fundedColors n))
    (hunq : Set.InjOn color (↑active : Set Site))
    (hinventory : d ≤ m + scores.length + (active.image target).card + extra)
    (hstalls : Coefficients.largePrefixStalls (ceilSqrt n / 2) B.mulVecLin.ker scores ≤ 8 * ceilSqrt n) :
    Module.finrank ℂ (Coefficients.appendedKernel B.mulVecLin.ker scores) ≤ extra + 13579 * ceilSqrt n ∧
      FixedDimensionNumerics n :=
  ⟨retainedDirectionKernel_of_shapes hp name shape B rows hfaith hentries hformal scores
    active target color hunq hinventory hstalls, fixedDimensionNumerics hn⟩

section MaterialElection

open Set Manifold Coefficients Incidence
open scoped ContDiff Topology AtlasParameterInstances

/-- The same absolute dimension works for the numerical certificate and
the actual material inertia election. The erased row names are the image
of the real active-site set. Their number is proved from the coloring;
the ordinary count is proved from the held inventory above. In particular
the number of charts and the countable family of erasure patterns are
chosen only after the dimension threshold.

The full sparse and complex exclusions are independent geometric steps.
This theorem makes no assertion that the resulting real-inertia election
has already met those further conditions.
-/
theorem fixed_dimension_and_material_inertia :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, FixedDimensionNumerics n ∧
      ∀ {E H M N D Site : Type*}
        [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
        [Fintype N] [Countable D],
      ∀ (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ)
        (_ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i))
        (b : Module.Basis (Fin n) ℝ E) (_ : Module.finrank ℝ E = n)
        (joint : Fin (2 * (n / 2)) ↪ N) (color : Fin (2 * (n / 2)) → Bool)
        (count : D → ℕ) (live : ∀ d, Fin (count d) ↪ N)
        (active : D → Finset Site) (name : Site → Finset (Fin (2 * (n / 2))))
        (siteColor : Site → Fin (fundedColors n)),
      (∀ d, Set.InjOn siteColor (↑(active d) : Set Site)) →
      (∀ d, verticalSlotCount n ≤ count d + inertiaBatchSlots n + 13579 * (n * ceilSqrt n)) →
      (∀ d a, a ∈ (active d).image name → a.card ≤ 2) →
      ∀ U : Set (FiniteJetParameters A N), IsOpen U → U.Nonempty →
        ∃ t ∈ U, let g := affineGlobalField A f₀ t
          (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (g i)) ∧
          ∀ (x : M) (d : D) (Q : QuadraticForm ℝ (TangentSpace I x →L[ℝ] ℝ)), Q ≠ 0 →
            let first := fun i ↦ mvfderiv I (g (joint i)) x
            (∀ i, Q (mvfderiv I (g (live d i)) x) = 0) →
            (∀ i, ({i} : Finset _) ∉ (active d).image name → Q (first i) = 0) →
            (∀ i j, i ≠ j → color i = color j →
              ({i, j} : Finset _) ∉ (active d).image name → Q (first i + first j) = 0) →
            n / 8 ≤ sigPos Q ∧ n / 8 ≤ sigNeg Q := by
  classical
  obtain ⟨n₁, helect⟩ := electAbsoluteMaterialInertia 35
  refine ⟨max fixedDimensionThreshold n₁, ?_⟩
  intro n hn
  have hf : fixedDimensionThreshold ≤ n := (le_max_left _ _).trans hn
  have he : n₁ ≤ n := (le_max_right _ _).trans hn
  refine ⟨fixedDimensionNumerics hf, ?_⟩
  intro E H M N D Site _ _ _ _ I _ _ _ _ _ _ _
    A f₀ hs b hdim joint color count live active name siteColor hcolor hcount hsize U hU hne
  have hp := (fixedAbsoluteDimensionNumerics hf).positive
  exact helect n he A f₀ hs b hdim joint color count live (fun d ↦ (active d).image name)
    (fun d ↦ fixed_ordinary_rank_inventory hf (hcount d))
    (fun d ↦ (activeTargetCount_le hp (active d) name siteColor (hcolor d)).trans
      (Nat.mul_le_mul_left 35 (ceilSqrt_le_natSqrt_add_one n))) hsize U hU hne

end MaterialElection

end CriticalEmbedding.Endpoint
