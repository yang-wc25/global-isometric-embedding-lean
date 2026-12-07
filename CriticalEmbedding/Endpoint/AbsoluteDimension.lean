import CriticalEmbedding.Endpoint.UniformThreshold
import CriticalEmbedding.Endpoint.InertiaDimension
import CriticalEmbedding.Coefficients.Continuation.OldPlaneInventory
import CriticalEmbedding.Coefficients.Continuation.AbsoluteScoreBudgets
import CriticalEmbedding.Coefficients.Continuation.CompletedMaskedScores
import CriticalEmbedding.Reference.Checks.Inventory
import CriticalEmbedding.Foundations.Target
import CriticalEmbedding.SignedPencils.P02.AnnihilatorBound

/-!
# Dimension selection for the actual retained graph and the pencil tests

In the prescribed-metric manuscript, the order of the quantifiers at line
3720 matters already at lines 879–896 and 1337–1390. The finite-field
inventory is specified directly by the dimension. The omitted and changed
slots, graph degrees, and codimensions at a material mark have to be
compared with the same absolute constants at all marks.

The old graph below is the retained graph of `oldRetainedLines`. Its points
and its edge subtype are counted before the two master programs and the
ordinary reserve. In the rank comparisons, a single simultaneous upper
bound pays for the full range of sparse ranks, including the change from
a linear to a quadratic fee. The integer test dimension is identified
with the one used by the real-projective pencil obstruction.

`absoluteDimensionNumerics` is an arithmetic theorem, with the coefficient
of the geometric bounds quantified first. To use it at the geometric
endpoint one still needs the bounds for the actual elected data, including
the rank losses on every one- and two-direction restriction of the same
held kernel. The sizes of positive chart margins and the derivative orders
of the later iteration do not occur in its threshold.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Coefficients.Continuation
open scoped Classical

/-- The vertical slots of the reference graph in the order used by the
funding budget. -/
abbrev verticalSlotCount (n : ℕ) : ℕ := inertiaHeldSlots n

/-- The projected common basic register in the high-rank Gram count,
TeX 852–853 and 1011–1037. All three floors are taken before projection. -/
def projectedRegister (n : ℕ) : ℕ := (n / 20 / 5) / 2

/-- One scale for losses of order `ceilSqrt n`, including a unit multiple
when a producer's coefficient is zero. -/
def sqrtAllowance (C n : ℕ) : ℕ := (C + 1) * ceilSqrt n

/-- The factor also pays for the high-rank quadratic comparison at the
projected register of asymptotic size `n / 200`. -/
def absoluteDimensionThreshold (C : ℕ) : ℕ :=
  arithmeticThreshold (100000000 * (C + 1))

private theorem positive_sqrtAllowance {n : ℕ} (C : ℕ) (hn : 0 < n) :
    0 < sqrtAllowance C n := by
  obtain ⟨k, _, _, hk⟩ := dyadicPlaneInventory hn
  have hpow : 0 < (2 : ℕ) ^ k := by positivity
  have hs : 0 < ceilSqrt n := by omega
  exact Nat.mul_pos (by omega) hs

private theorem threshold_scale {C n : ℕ} (hn : absoluteDimensionThreshold C ≤ n) :
    2 ^ 40 ≤ n ∧ 10000000000 * sqrtAllowance C n ≤ n := by
  obtain ⟨hlog, hroot⟩ := max_le_iff.mp hn
  have hs := sqrtLossBudget hroot (le_refl ((100000000 * (C + 1)) * ceilSqrt n))
  refine ⟨hlog, ?_⟩
  unfold sqrtAllowance
  nlinarith only [hs, Nat.zero_le (ceilSqrt n)]

/-- Reference dimensions and height reserve, in the same coordinates as the
public target and the old-graph slot budget. -/
theorem criticalDimensionSplits {n : ℕ} (hn : 7 ≤ n) :
    (2 * n - 1) + verticalSlotCount n = criticalDim n ∧
    n + verticalSlotCount n + (n - 1) = criticalDim n ∧
    2 * n + 1 ≤ verticalSlotCount n ∧ 2 ≤ n - 1 := by
  simpa only [verticalSlotCount, inertiaHeldSlots, criticalDim, Nat.mul_comm (n - 2) (n - 1)] using
    Reference.Phase1Check.reference_inventory n hn

/-- There is a single bounded power of two for both the actual point type
and all the flag rows. This compares the two previously separate elections
of the least feasible power of two. -/
theorem retainedPlaneOrder_le_ceilSqrt {n : ℕ} (hn : 0 < n) :
    2 ^ retainedPlaneExponent n ≤ 4 * ceilSqrt n := by
  obtain ⟨k, hk, _, hS⟩ := dyadicPlaneInventory hn
  exact ((leastRetainedPlaneOrder n).2 ⟨⟨k, rfl⟩, hk⟩).trans hS

/-- Two disjoint old name types, funding positions, reserve squares, and
any additional named positions all fit at once. The old names are counted
on the chosen line embedding, without selecting a second abstract graph. -/
theorem retainedSlotBudget {C n : ℕ} (hn : arithmeticThreshold C ≤ n)
    {Δ extra : ℕ} (hΔ : Δ ≤ 2 ^ retainedPlaneExponent n + 1)
    (hextra : extra ≤ C * (n * ceilSqrt n)) :
    ∀ hpos : 0 < n,
      Nat.card (RetainedPlanePoint n) +
        Nat.card (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hpos)) +
        templateSlots Δ + ⌈2 * (n : ℝ) * Real.sqrt n⌉₊ + extra < verticalSlotCount n := by
  intro hpos
  rw [retainedPlaneCard hpos, oldFlagCount hpos]
  exact (arithmeticOnTail C n hn).graphSlots _ (retainedPlaneOrder_le_ceilSqrt hpos)
    _ hΔ _ hextra

/-- A concrete injection of the disjoint lists into the existing vertical
slots. This also allows an empty additional list. -/
theorem retainedNames_embed_held {C n : ℕ} (hn : arithmeticThreshold C ≤ n)
    (hpos : 0 < n) {Δ extra : ℕ} (hΔ : Δ ≤ 2 ^ retainedPlaneExponent n + 1)
    (hextra : extra ≤ C * (n * ceilSqrt n)) :
    Nonempty ((RetainedPlanePoint n ⊕
      (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hpos) ⊕
      (Fin (templateSlots Δ) ⊕ (Fin ⌈2 * (n : ℝ) * Real.sqrt n⌉₊ ⊕ Fin extra)))) ↪
        Fin (verticalSlotCount n)) := by
  classical
  let P := RetainedPlanePoint n
  let F := RetainedFlag P (oldRetainedLines n hpos)
  letI : Fintype P := Fintype.ofFinite P
  letI : Fintype F := Fintype.ofFinite F
  change Nonempty ((P ⊕ (F ⊕ (Fin _ ⊕ (Fin _ ⊕ Fin extra)))) ↪ Fin _)
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_sum, Fintype.card_fin]
  have h := retainedSlotBudget hn hΔ hextra hpos
  change Nat.card P + Nat.card F + _ + _ + _ < _ at h
  rw [Nat.card_eq_fintype_card (α := P), Nat.card_eq_fintype_card (α := F)] at h
  omega

/-- All ranks up to 10000 share the same pivot/list tests. `loss` is the
remaining charge beyond the material dimension and the angular register.
Denominators in the two Gram fees have been cleared. -/
structure SmallSparseRankMargins (n Δ loss : ℕ) : Prop where
  register : 10000 * (Δ + 1) < n / 20 / 5
  oldRegister : 10000 * (Δ + 1) < n / 20 - 2 * (n / 20 / 5)
  shortLists : ∀ j ≤ 4 * (Δ + 2), n < 2 * (n - j + 2)
  realLow : ∀ r ≤ 4, n + n / 20 + loss + r * (Δ + 1) < 2 * (n - 2) - 1
  realHigh : ∀ r, 5 ≤ r → r ≤ 10000 →
    4 * (n + n / 20 + loss + r * (Δ + 1)) < (n - 2) * r
  complex : ∀ r, 17 ≤ r → r ≤ 10000 →
    4 * (3 * n + n / 20 + loss + r * (Δ + 1)) < (n - 2) * r

/-- Cost of the short lists on the real prescribed planes and all the
complex planes (TeX 361–364, 982–1009). -/
theorem smallSparseRankMargins_of_budget {n Δ loss B : ℕ} (hn : 2 ^ 40 ≤ n)
    (hB : 0 < B) (hscale : 10000000000 * B ≤ n) (hΔ : Δ ≤ B) (hl : loss ≤ B) :
    SmallSparseRankMargins n Δ loss := by
  have hpiv (r : ℕ) (hr : r ≤ 10000) : r * (Δ + 1) ≤ 10000 * (Δ + 1) :=
    Nat.mul_le_mul_right _ hr
  constructor
  · omega
  · omega
  · intro j hj
    omega
  · intro r hr
    have h := hpiv r (by omega)
    omega
  · intro r hrlo hrhi
    have hp := hpiv r hrhi
    have hfee := Nat.mul_le_mul_left (n - 2) hrlo
    omega
  · intro r hrlo hrhi
    have hp := hpiv r hrhi
    have hfee := Nat.mul_le_mul_left (n - 2) hrlo
    omega

/-- Above rank 10000 the low-degree linear pivot charge and the cost of
all formal entries are separate alternatives, with the same projected
register in both. The last comparison is the affine full-row rank test. -/
structure LargeSparseRankMargins (n Δ loss entries : ℕ) : Prop where
  registerPositive : 0 < projectedRegister n
  rectangular : 3 * n + n / 20 + loss <
    (n / 20 / 5 - projectedRegister n + 1) * (n - 2 - projectedRegister n + 1)
  linear : ∀ r > 10000, r ≤ projectedRegister n →
    4 * (3 * n + n / 20 + loss + r * (Δ + 1)) < r * projectedRegister n
  quadratic : 8 * (3 * n + n / 20 + loss + entries) < projectedRegister n ^ 2
  affine : 2 * (3 * n + n / 20 + loss + entries) <
    projectedRegister n * (projectedRegister n + 1)

/-- The same absolute tail covers the entire interval of high ranks and
the projected quadratic fee `p₁²/8`, with the whole graph cost paid from
that quadratic fee (TeX 1011–1049). -/
theorem largeSparseRankMargins_of_budget {n Δ loss entries B : ℕ} (hn : 2 ^ 40 ≤ n)
    (hB : 0 < B) (hscale : 10000000000 * B ≤ n) (hΔ : Δ ≤ B) (hl : loss ≤ B)
    (hentries : entries ≤ n * B) : LargeSparseRankMargins n Δ loss entries := by
  let p₁ := projectedRegister n
  have hn400 : n ≤ 400 * p₁ := by dsimp [p₁, projectedRegister]; omega
  have hp : 0 < p₁ := by omega
  have hbasic : 4 * (3 * n + n / 20 + loss) < 10001 * (n / 400) := by omega
  have hregister : 4 * (Δ + 1) + n / 400 ≤ p₁ := by
    dsimp [p₁, projectedRegister]; omega
  have hbig : 19200 * B < p₁ := by omega
  have hN : n ≤ n * B := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hB
  have hcomparison : 48 * (n * B) < p₁ ^ 2 := by
    have ha := Nat.mul_le_mul_right B hn400
    have hb := Nat.mul_lt_mul_of_pos_left hbig hp
    nlinarith only [ha, hb]
  have hfee : 8 * (3 * n + n / 20 + loss + entries) < p₁ ^ 2 := by omega
  refine ⟨hp, ?_, ?_, hfee, ?_⟩
  · have ha : p₁ ≤ n / 20 / 5 - p₁ + 1 := by dsimp [p₁, projectedRegister]; omega
    have hb : p₁ ≤ n - 2 - p₁ + 1 := by dsimp [p₁, projectedRegister]; omega
    have hprod := Nat.mul_le_mul ha hb
    change _ < (n / 20 / 5 - p₁ + 1) * (n - 2 - p₁ + 1)
    rw [sq] at hfee
    omega
  · intro r hr _
    have ha := Nat.mul_le_mul_left r hregister
    have hb := Nat.mul_le_mul_right (n / 400) (show 10001 ≤ r by omega)
    change _ < r * p₁
    nlinarith only [ha, hb, hbasic]
  · change _ < p₁ * (p₁ + 1)
    have hs : p₁ ^ 2 ≤ p₁ * (p₁ + 1) := by
      rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- Distinct active sites of a color cannot increase the detector count at
one point. Multiple sites aiming at the same held name are counted once.
The bound uses the retained plane, independently of the size of the atlas
and independently of the total number of sites (TeX 668–703). -/
theorem activeTargetCount_le {n : ℕ} (hn : 0 < n) {Site Name : Type*}
    [DecidableEq Name] (active : Finset Site) (target : Site → Name)
    (color : Site → Fin (2 * (2 ^ retainedPlaneExponent n + 1 + 3) + 15 + 4))
    (hunq : Set.InjOn color (↑active : Set Site)) :
    (active.image target).card ≤ 35 * ceilSqrt n := by
  classical
  have hQ := retainedPlaneOrder_le_ceilSqrt hn
  have hpos : 0 < (2 : ℕ) ^ retainedPlaneExponent n := by positivity
  have hi : Function.Injective (fun i : ↥active => color i.val) := by
    intro i j hij
    exact Subtype.ext (hunq i.property j.property hij)
  have hcard := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_coe, Fintype.card_fin] at hcard
  exact (Finset.card_image_le).trans (by omega)

/-- A point donor disables precisely its incident retained lines. The empty
choice represents a missing first or second point donor. -/
def oldPointTurnoffs {n : ℕ} (hn : 0 < n) :
    Option (RetainedPlanePoint n) → Finset (Fin (2 * n) ⊕ Fin (2 * n))
  | none => ∅
  | some p => Finset.univ.filter (fun i => p ∈ oldRetainedLines n hn i)

/-- The cardinal bound uses the concrete point degree on the retained plane. -/
theorem oldPointTurnoffs_card {n : ℕ} (hn : 0 < n) (p : Option (RetainedPlanePoint n)) :
    (oldPointTurnoffs hn p).card ≤ 2 ^ retainedPlaneExponent n + 1 := by
  classical
  cases p with
  | none => simp [oldPointTurnoffs]
  | some p =>
    let s := oldPointTurnoffs hn (some p)
    have hmem (i) : i ∈ s ↔ p ∈ oldRetainedLines n hn i := by simp [s, oldPointTurnoffs]
    let e : ↥s ≃ {i // p ∈ oldRetainedLines n hn i} := {
      toFun := fun i => ⟨i.val, (hmem _).mp i.property⟩
      invFun := fun i => ⟨i.val, (hmem _).mpr i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    calc
      s.card = Nat.card ↥s := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = Nat.card {i // p ∈ oldRetainedLines n hn i} := Nat.card_congr e
      _ ≤ _ := oldPointDegree_le hn p

/-- At most two point donors, one reprogrammed old line and one line per
active edge site give an absolute simultaneous mask loss (TeX 386–390,
646–666, 688–703). The sets here can be taken separately at every mark.
The covering inclusion is the geometric assertion about the support layout. -/
theorem oldMaskCount_le {n : ℕ} (hn : 0 < n) {Site : Type*}
    (p₁ p₂ : Option (RetainedPlanePoint n)) (active : Finset Site)
    (line : Site → Fin (2 * n) ⊕ Fin (2 * n))
    (color : Site → Fin (2 * (2 ^ retainedPlaneExponent n + 1 + 3) + 15 + 4))
    (hunq : Set.InjOn color (↑active : Set Site))
    (rewritten masked : Finset (Fin (2 * n) ⊕ Fin (2 * n))) (hr : rewritten.card ≤ 1)
    (hmask : masked ⊆ oldPointTurnoffs hn p₁ ∪ oldPointTurnoffs hn p₂ ∪
      active.image line ∪ rewritten) :
    masked.card ≤ 46 * ceilSqrt n := by
  classical
  let a := oldPointTurnoffs hn p₁
  let b := oldPointTurnoffs hn p₂
  let t := active.image line
  have hcard := Finset.card_le_card hmask
  change masked.card ≤ (((a ∪ b) ∪ t) ∪ rewritten).card at hcard
  have hab := Finset.card_union_le a b
  have habt := Finset.card_union_le (a ∪ b) t
  have hall := Finset.card_union_le ((a ∪ b) ∪ t) rewritten
  have ha : a.card ≤ 2 ^ retainedPlaneExponent n + 1 := oldPointTurnoffs_card hn p₁
  have hb : b.card ≤ 2 ^ retainedPlaneExponent n + 1 := oldPointTurnoffs_card hn p₂
  have ht : t.card ≤ 35 * ceilSqrt n := activeTargetCount_le hn active line color hunq
  have hQ := retainedPlaneOrder_le_ceilSqrt hn
  have hpos : 0 < (2 : ℕ) ^ retainedPlaneExponent n := by positivity
  omega

/-- The deficit left by the common prefix consists of omitted names, its
low-rank relation space, and its later stalls. The floor alternative is
needed when the growing annihilator first falls below `floor (S/2)`.
The same estimate applies on both kinds of restricted plane. -/
theorem restrictedKernelFinrank_of_prefix {C n : ℕ}
    {V Y : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] (A : V →ₗ[ℂ] Y)
    {offset Δ omitted stalls : ℕ} (hn : 0 < n)
    (hdim : Module.finrank ℂ V = verticalSlotCount n + offset)
    (hΔ : Δ ≤ sqrtAllowance C n) (homit : omitted ≤ sqrtAllowance C n)
    (hstall : stalls ≤ 8 * ceilSqrt n)
    (hprefix : Module.finrank ℂ A.ker < ceilSqrt n / 2 ∨
      verticalSlotCount n ≤ Module.finrank ℂ A.range + omitted + 16 * (Δ + 1) + stalls) :
    Module.finrank ℂ A.ker ≤ offset + 64 * sqrtAllowance C n := by
  have hB := positive_sqrtAllowance C hn
  have hs : ceilSqrt n ≤ sqrtAllowance C n := by
    simpa only [sqrtAllowance, Nat.one_mul] using
      Nat.mul_le_mul_right (ceilSqrt n) (show 1 ≤ C + 1 by omega)
  have hrank := A.finrank_range_add_finrank_ker
  rcases hprefix with hsmall | hrows <;> omega

/-- Number of newly appended rows that leave the true prefix rank unchanged. -/
def unchangedPrefixSteps (rank : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => unchangedPrefixSteps rank k + if rank (k + 1) = rank k then 1 else 0

private theorem rankGrowth_add_unchanged (rank : ℕ → ℕ) (k : ℕ) :
    (∀ i < k, rank i ≤ rank (i + 1)) → rank 0 + k ≤ rank k + unchangedPrefixSteps rank k := by
  induction k with
  | zero => intro _; simp [unchangedPrefixSteps]
  | succ k ih =>
    intro hmono
    have hbefore := ih (fun i hi => hmono i (by omega))
    have hlast := hmono k (by omega)
    by_cases he : rank (k + 1) = rank k
    · rw [unchangedPrefixSteps, if_pos he]; omega
    · rw [unchangedPrefixSteps, if_neg he]; omega

/-- Count the rows of the restricted map directly from increasing subspaces
of its own image. An initial rank deficit of `16 * (Δ + 1)` is the prefix
pivot estimate of 1356–1361. Each freshly appended row is counted exactly
once. The geometric stall exclusion of 1364–1386 may stop once the final
annihilator is below `floor (S/2)`. -/
theorem restrictedKernelFinrank_of_growingRows {C n : ℕ}
    {V Y : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] (A : V →ₗ[ℂ] Y)
    (prefixSpace : ℕ → Submodule ℂ A.range) {offset Δ omitted initial fresh : ℕ}
    (hn : 0 < n) (hdim : Module.finrank ℂ V = verticalSlotCount n + offset)
    (hΔ : Δ ≤ sqrtAllowance C n) (homit : omitted ≤ sqrtAllowance C n)
    (hnames : verticalSlotCount n ≤ initial + fresh + omitted)
    (hseed : initial ≤ Module.finrank ℂ (prefixSpace 0) + 16 * (Δ + 1))
    (hstep : ∀ i < fresh, prefixSpace i ≤ prefixSpace (i + 1))
    (hstop : Module.finrank ℂ A.ker < ceilSqrt n / 2 ∨
      unchangedPrefixSteps (fun i => Module.finrank ℂ (prefixSpace i)) fresh ≤ 8 * ceilSqrt n) :
    Module.finrank ℂ A.ker ≤ offset + 64 * sqrtAllowance C n := by
  rcases hstop with hearly | hstalls
  · exact restrictedKernelFinrank_of_prefix A hn hdim hΔ homit
      (Nat.zero_le (8 * ceilSqrt n)) (Or.inl hearly)
  · apply restrictedKernelFinrank_of_prefix A hn hdim hΔ homit hstalls
    right
    have hg := rankGrowth_add_unchanged (fun i => Module.finrank ℂ (prefixSpace i)) fresh
      (fun i hi => Submodule.finrank_mono (hstep i hi))
    have hend : Module.finrank ℂ (prefixSpace fresh) ≤ Module.finrank ℂ A.range :=
      Submodule.finrank_le _
    omega

/-- The full baseline erasure test (1423–1429) and the fixed-list, moving
list and second-mark comparisons (1436–1460, 1614). In the fixed-list
test the entire omission and pivot expenses occur on the costly side. -/
structure ScoreListMargins (n Δ omitted loss : ℕ) : Prop where
  baseline : n + criticalDim n + omitted + 2 * (Δ + 1) <
    verticalSlotCount n + (123 * n + 39) / 40 + 1
  fixed : (123 * n + 39) / 40 + loss ≤ (31 * n + 9) / 10
  varying : (31 * n + 9) / 10 < 4 * n - n / 20 + 1
  secondMark : 2 * (n / 20) + 8 < (2 * n - 1 + 7 * n / 5) - (31 * n + 9) / 10
  cubicActive : (31 * n + 9) / 10 < 4 * n - loss - (n / 20 - 1)

/-- All list tests hold with the same bounds, even where the active labels
change with the mark. -/
theorem scoreListMargins_of_budget {n Δ omitted loss B : ℕ} (hn : 2 ^ 40 ≤ n)
    (hscale : 10000000000 * B ≤ n) (hΔ : Δ ≤ B) (ho : omitted ≤ B) (hl : loss ≤ B) :
    ScoreListMargins n Δ omitted loss := by
  have hsplit := (criticalDimensionSplits (n := n) (by omega)).1
  exact {
    baseline := by omega
    fixed := fixedScoreListBudget (by omega) (by omega)
    varying := varyingScoreListBudget (by omega)
    secondMark := distinguishingScoreDimension (by omega)
    cubicActive := by omega
  }

/-- Apply the fixed-list reserve on the actual marked kernels `ker (B z)`.
The positive Gram floor works at all marks and on all completion subspaces.
Only the floor itself can depend on the elected continuous fields. -/
theorem compactNamedScores_on_absoluteTail {C n : ℕ} (hn : absoluteDimensionThreshold C ≤ n)
    {I : Type*} [Fintype I] [DecidableEq I] (hlabels : Fintype.card I = 4 * n)
    {Z V Y : Type*} [TopologicalSpace Z] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : Set Z) (hK : IsCompact K) (B : Z → V →L[ℝ] Y)
    (row : Z → I → V →L[ℝ] ℝ) (mask : Z → I → ℝ)
    (hB : ContinuousOn B K) (hrow : ∀ i, ContinuousOn (fun z => row z i) K)
    (hmask : ∀ i, ContinuousOn (fun z => mask z i) K)
    (hloss : ∀ z ∈ K, (Finset.univ.filter fun i => mask z i = 0).card ≤ sqrtAllowance C n)
    (hdetect : ∀ z ∈ K, ∀ v : V, B z v = 0 → v ≠ 0 →
      ∀ t : Finset I, t.card = (123 * n + 39) / 40 → ∃ i ∈ t, row z i v ≠ 0)
    (hwidth : ∀ z ∈ K, Module.finrank ℝ (B z).toLinearMap.ker = 2 * n - 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ K, ∀ s : Finset I, s.card ≤ (31 * n + 9) / 10 →
      let W := (B z).toLinearMap.ker
      let f := fun i => (mask z i • row z i).toLinearMap.domRestrict W
      CompletedListFloor f s ((31 * n + 9) / 10) κ ∧
        (7 * n / 5 ≤ s.card → 2 * (n / 20) + 8 < Module.finrank ℝ (Stress.markedRowSpan f s)) := by
  classical
  obtain ⟨hlog, hscale⟩ := threshold_scale hn
  have hm := scoreListMargins_of_budget hlog hscale (Nat.zero_le _) (Nat.zero_le _)
    (le_refl (sqrtAllowance C n))
  have hcount : (31 * n + 9) / 10 ≤ Fintype.card I := by
    rw [hlabels]; omega
  obtain ⟨κ, hκ, hall⟩ := compactCompletedMaskedScores K hK B row mask hB hrow hmask
    ((123 * n + 39) / 40) (sqrtAllowance C n) ((31 * n + 9) / 10)
    hm.fixed hcount hloss hdetect
  refine ⟨κ, hκ, ?_⟩
  intro z hz s hs
  obtain ⟨hfloor, hrank⟩ := hall z hz s hs
  refine ⟨hfloor, ?_⟩
  intro hdist
  rw [hwidth z hz] at hrank
  have hsecond := hm.secondMark
  omega

/-- For the actual original line labels, the constant for the masked score
test can be fixed to 46. All remaining hypotheses refer to the row maps,
detection and the support inclusion of the physical layout. In particular
the number of sites and the numbers of rows in coordinate descriptions
of a field are free to vary after the choice of `n`. -/
theorem oldNamedScores_of_turnoffCover {n : ℕ} (hn : absoluteDimensionThreshold 45 ≤ n)
    (hp : 0 < n) {Site Z V Y : Type*} [TopologicalSpace Z] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : Set Z) (hK : IsCompact K) (B : Z → V →L[ℝ] Y)
    (row : Z → (Fin (2 * n) ⊕ Fin (2 * n)) → V →L[ℝ] ℝ)
    (mask : Z → (Fin (2 * n) ⊕ Fin (2 * n)) → ℝ)
    (hB : ContinuousOn B K) (hrow : ∀ i, ContinuousOn (fun z => row z i) K)
    (hmask : ∀ i, ContinuousOn (fun z => mask z i) K)
    (hcover : ∀ z ∈ K, ∃ (p₁ p₂ : Option (RetainedPlanePoint n)) (active : Finset Site)
        (line : Site → Fin (2 * n) ⊕ Fin (2 * n))
        (color : Site → Fin (2 * (2 ^ retainedPlaneExponent n + 1 + 3) + 15 + 4))
        (rewritten : Finset (Fin (2 * n) ⊕ Fin (2 * n))),
      Set.InjOn color (↑active : Set Site) ∧ rewritten.card ≤ 1 ∧
      Finset.univ.filter (fun i => mask z i = 0) ⊆ oldPointTurnoffs hp p₁ ∪
        oldPointTurnoffs hp p₂ ∪ active.image line ∪ rewritten)
    (hdetect : ∀ z ∈ K, ∀ v : V, B z v = 0 → v ≠ 0 →
      ∀ t : Finset (Fin (2 * n) ⊕ Fin (2 * n)), t.card = (123 * n + 39) / 40 →
        ∃ i ∈ t, row z i v ≠ 0)
    (hwidth : ∀ z ∈ K, Module.finrank ℝ (B z).toLinearMap.ker = 2 * n - 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ K, ∀ s : Finset (Fin (2 * n) ⊕ Fin (2 * n)),
      s.card ≤ (31 * n + 9) / 10 →
      let W := (B z).toLinearMap.ker
      let f := fun i => (mask z i • row z i).toLinearMap.domRestrict W
      CompletedListFloor f s ((31 * n + 9) / 10) κ ∧
        (7 * n / 5 ≤ s.card → 2 * (n / 20) + 8 < Module.finrank ℝ (Stress.markedRowSpan f s)) := by
  classical
  have hlabels : Fintype.card (Fin (2 * n) ⊕ Fin (2 * n)) = 4 * n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  refine compactNamedScores_on_absoluteTail hn hlabels K hK B row mask hB hrow hmask ?_ hdetect hwidth
  intro z hz
  obtain ⟨p₁, p₂, active, line, color, rewrite, hi, hsingle, hcover'⟩ := hcover z hz
  exact oldMaskCount_le hp p₁ p₂ active line color hi rewrite _ hsingle hcover'

/-- Identify the exact natural ceiling at the entrance to the real pencil
argument with its separately defined expression in the Endpoint module. -/
theorem corank96_testDimension (n : ℕ) :
    SignedPencilScratch.pencilTestDim 96 n = pencilTestDimension n := by
  norm_num [SignedPencilScratch.pencilTestDim, pencilTestDimension]

/-- The terminal integer contradiction in the same dimension as the definite
slice. Passing from a failed pencil test to this forbidden divisibility is
the geometric input from the projective gap argument. -/
theorem corank96_divisor_obstruction {n : ℕ} (hn : 96 ≤ n) :
    ¬ (2 : ℤ) ^ ((pencilTestDimension n + 1) / 2 - 1) ∣ SignedPencils.P02.gapAnnihilator n 96 := by
  simpa only [SignedPencils.P02.gapTorsionExponent, corank96_testDimension] using
    SignedPencils.P02.torsionPower_not_dvd_gapAnnihilator n 96 (by decide) hn

/-- Arithmetic for the named inventory, sparse elections, restricted kernels,
masked scores, and projective pencil obstruction on one tail. `C` bounds
the upstream degree, simultaneous losses, and surplus entry count. All
internal tests quantify over their entire allowed range at dimension `n`. -/
structure AbsoluteDimensionNumerics (n C : ℕ) : Prop where
  reference : (2 * n - 1) + verticalSlotCount n = criticalDim n ∧
    n + verticalSlotCount n + (n - 1) = criticalDim n ∧
    2 * n + 1 ≤ verticalSlotCount n ∧ 2 ≤ n - 1
  positive : 0 < n
  oldInventory : ∀ hpos : 0 < n, ∀ Δ ≤ 2 ^ retainedPlaneExponent n + 1,
    ∀ extra ≤ C * (n * ceilSqrt n),
      Nat.card (RetainedPlanePoint n) +
        Nat.card (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hpos)) +
        templateSlots Δ + ⌈2 * (n : ℝ) * Real.sqrt n⌉₊ + extra < verticalSlotCount n
  smallRank : ∀ Δ ≤ sqrtAllowance C n, ∀ loss ≤ sqrtAllowance C n,
    SmallSparseRankMargins n Δ loss
  largeRank : ∀ Δ ≤ sqrtAllowance C n, ∀ loss ≤ sqrtAllowance C n,
    ∀ entries ≤ n * sqrtAllowance C n, LargeSparseRankMargins n Δ loss entries
  inertia : ∀ lost ≤ n * sqrtAllowance C n, ∀ omitted ≤ sqrtAllowance C n,
    InertiaDimensionMargins n lost omitted
  complexRank : ∀ lost ≤ n * sqrtAllowance C n, ComplexRankDimensionMargins n lost
  scores : ∀ Δ ≤ sqrtAllowance C n, ∀ omitted ≤ sqrtAllowance C n,
    ∀ loss ≤ sqrtAllowance C n, ScoreListMargins n Δ omitted loss
  pencilArithmetic : ArithmeticOnTail n (100000000 * (C + 1))
  restrictedDirections : ∀ J ≤ 64 * sqrtAllowance C n, PencilExclusionMargins n J
  restrictedSchur : ∀ J ≤ 64 * sqrtAllowance C n, ∀ l, n / 20 ≤ l + 1 →
    n + n / 20 + 1 + 64 * (J + 128 * ceilSqrt n + pencilTestDimension n) < 64 * l
  fullSchur : ∀ J ≤ 64 * sqrtAllowance C n,
    n + n / 20 + 1 + 2 * (J + 4 * ceilSqrt n + pencilTestDimension n) < 2 * n
  definiteSlice : SignedPencilScratch.pencilTestDim 96 n + 1 ≤ n / 9 ∧ n / 9 ≤ n / 8
  divisor : ¬ (2 : ℤ) ^ ((pencilTestDimension n + 1) / 2 - 1) ∣ SignedPencils.P02.gapAnnihilator n 96

/-- Choose the common dimension before the old graph, marked direction,
finite list, coefficient-field parameter, manifold, metric or derivative
grade. The only leading natural argument is the uniform coefficient. -/
theorem absoluteDimensionNumerics (C n : ℕ) (hn : absoluteDimensionThreshold C ≤ n) :
    AbsoluteDimensionNumerics n C := by
  obtain ⟨hlog, hscale⟩ := threshold_scale hn
  have hpos : 0 < n := by omega
  have hB := positive_sqrtAllowance C hpos
  have hS : ceilSqrt n ≤ sqrtAllowance C n := by
    simpa only [sqrtAllowance, Nat.one_mul] using
      Nat.mul_le_mul_right (ceilSqrt n) (show 1 ≤ C + 1 by omega)
  have hbase := arithmeticOnTail (100000000 * (C + 1)) n hn
  have hcoeff : C ≤ 100000000 * (C + 1) := by omega
  have hJ {J : ℕ} (hj : J ≤ 64 * sqrtAllowance C n) :
      J ≤ (100000000 * (C + 1)) * ceilSqrt n := by
    rw [Nat.mul_assoc]
    exact hj.trans (Nat.mul_le_mul_right (sqrtAllowance C n) (by decide))
  refine {
    positive := hpos
    reference := criticalDimensionSplits (by omega)
    oldInventory := ?_
    smallRank := fun _ hΔ _ hl => smallSparseRankMargins_of_budget hlog hB hscale hΔ hl
    largeRank := fun _ hΔ _ hl _ he => largeSparseRankMargins_of_budget hlog hB hscale hΔ hl he
    inertia := fun _ hl _ ho => inertiaDimensionMargins_of_budget hlog hB hscale hS hl ho
    complexRank := fun _ hl => complexRankDimensionMargins_of_budget hlog hB hscale hl
    scores := fun _ hΔ _ ho _ hl => scoreListMargins_of_budget hlog hscale hΔ ho hl
    pencilArithmetic := hbase
    restrictedDirections := fun _ hj => hbase.exclusions _ (hJ hj)
    restrictedSchur := fun _ hj _ hl => hbase.restricted _ (hJ hj) _ hl
    fullSchur := fun _ hj => hbase.unrestricted _ (hJ hj)
    definiteSlice := ?_
    divisor := corank96_divisor_obstruction (by omega)
  }
  · intro hp Δ hΔ extra hextra
    exact retainedSlotBudget hn hΔ
      (hextra.trans (Nat.mul_le_mul_right (n * ceilSqrt n) hcoeff)) hp
  · rw [corank96_testDimension]
    have hfit := hbase.testDimension
    omega

/-- The uniform coefficient is chosen before the dimension; the graph,
rank intervals and score lists all belong to the same conclusion. -/
theorem uniformDimensionArithmetic (C : ℕ) : OnTail (fun n => AbsoluteDimensionNumerics n C) :=
  ⟨absoluteDimensionThreshold C, fun n hn => absoluteDimensionNumerics C n hn⟩

/-- An absolute threshold with no free coefficient for the named old graph,
both funded programs, the ordinary reserve and the actual old mask budget.
The bound `46 * ceilSqrt n` is the conclusion of `oldMaskCount_le`. -/
theorem absoluteOldInventoryTail :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ hp : 0 < n,
      (Nat.card (RetainedPlanePoint n) +
        Nat.card (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hp)) +
        templateSlots (2 ^ retainedPlaneExponent n + 1) +
        ⌈2 * (n : ℝ) * Real.sqrt n⌉₊ < verticalSlotCount n) ∧
      (∀ loss ≤ 46 * ceilSqrt n,
        (123 * n + 39) / 40 + loss ≤ (31 * n + 9) / 10 ∧
        (31 * n + 9) / 10 < 4 * n - loss - (n / 20 - 1)) ∧
      2 * (n / 20) + 8 < (2 * n - 1 + 7 * n / 5) - (31 * n + 9) / 10 := by
  refine ⟨absoluteDimensionThreshold 45, ?_⟩
  intro n hn
  have h := absoluteDimensionNumerics 45 n hn
  refine ⟨h.positive, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero] using h.oldInventory h.positive _ (le_refl _) 0 (Nat.zero_le _)
  · intro loss hl
    have hm := h.scores 0 (Nat.zero_le _) 0 (Nat.zero_le _) loss hl
    exact ⟨hm.fixed, hm.cubicActive⟩
  · exact (h.scores 0 (Nat.zero_le _) 0 (Nat.zero_le _) 0 (Nat.zero_le _)).secondMark

end CriticalEmbedding.Endpoint
