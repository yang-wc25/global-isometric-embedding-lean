import CriticalEmbedding.NewBatch09.NativePhysicalGramSeries

/-! A precompact physical observing chart whose closure is inside the chart target. -/

noncomputable section
open Filter Set Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch09

/-- Restriction to a smaller open set preserves convergence of the derivatives
of the same partial sums. The two within-derivatives there are the ordinary jet. -/
private theorem uniformJetsOn_smallerOpen {ι X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {V W : Set X} (hV : IsOpen V) (hW : IsOpen W)
    (hWV : W ⊆ V) (k : ℕ) (seq : ι → X → Z) (f : X → Z) (l : Filter ι)
    (hlim : TendstoUniformlyOn (fun j => iteratedFDerivWithin ℝ k (seq j) V)
      (iteratedFDerivWithin ℝ k f V) l V) :
    TendstoUniformlyOn (fun j => iteratedFDerivWithin ℝ k (seq j) W)
      (iteratedFDerivWithin ℝ k f W) l W := by
  have same (g : X → Z) : EqOn (iteratedFDerivWithin ℝ k g V) (iteratedFDerivWithin ℝ k g W) W := by
    intro x hx
    rw [iteratedFDerivWithin_of_isOpen _ hV (hWV hx), iteratedFDerivWithin_of_isOpen _ hW hx]
  exact ((hlim.mono hWV).congr (.of_forall fun j => same (seq j))).congr_right (same f)

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "IM" => 𝓘(ℝ, E n)
local notation "IV" => 𝓘(ℝ, E N)

/-- Each of the tensor, square-prefix and reference-row conclusions restricts
to an open sub-buffer, and the Gram identity still uses the same physical map. -/
theorem PhysicalGramBuffer.mono_open {F : M → E N} {U : ℕ → M → E N} {x : M}
    {V W : Set (E n)} (h : PhysicalGramBuffer F U x V) (hV : IsOpen V) (hW : IsOpen W)
    (hWV : W ⊆ V) : PhysicalGramBuffer F U x W := by
  obtain ⟨hs, hfinite, hsquare, hrows, heq⟩ := h
  refine ⟨hs.mono hWV, fun k => uniformJetsOn_smallerOpen hV hW hWV k _ _ _ (hfinite k),
    fun k => uniformJetsOn_smallerOpen hV hW hWV k _ _ _ (hsquare k), ?_, fun y hy => heq y (hWV hy)⟩
  intro row hinj
  obtain ⟨hrow, hlim⟩ := hrows row hinj
  exact ⟨hrow.mono hWV, fun k => uniformJetsOn_smallerOpen hV hW hWV k _ _ _ (hlim k)⟩

/-- Shrink any proved physical-buffer conclusion around its center. Its closure
is compact and lies inside both the original chart target and the supplied buffer. -/
theorem targetRestrictedGramBuffer (F : M → E N) (U : ℕ → M → E N) (x : M)
    (h : ∃ V : Set (E n), IsOpen V ∧ extChartAt IM x x ∈ V ∧ PhysicalGramBuffer F U x V) :
    ∃ W : Set (E n), IsOpen W ∧ extChartAt IM x x ∈ W ∧ IsCompact (closure W) ∧
      closure W ⊆ (extChartAt IM x).target ∧ PhysicalGramBuffer F U x W := by
  obtain ⟨V, hV, hx, hG⟩ := h
  obtain ⟨W, hW, hxW, hsub, hK⟩ := exists_open_between_and_isCompact_closure
    (K := {extChartAt IM x x}) isCompact_singleton (hV.inter (isOpen_extChartAt_target x))
    (singleton_subset_iff.mpr ⟨hx, mem_extChartAt_target x⟩)
  exact ⟨W, hW, hxW (mem_singleton _), hK, fun z hz => (hsub hz).2,
    hG.mono_open hV hW fun z hz => (hsub (subset_closure hz)).1⟩

variable [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- The original native chart data and fixed scales produce a precompact
physical observing window certified to lie inside the very same chart target. -/
theorem nativeFiniteBlocks_tensorGramSeries_inTarget (F : M → E N) (hF : ContMDiff IM IV ∞ F)
    (U : ℕ → M → E N) (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : 0 ≤ μ)
    (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ) (grade : ℕ → ℕ)
    (hgrade : Tendsto grade atTop atTop) (ht : 0 ≤ t) (hq : Summable quota)
    (hcover : ∀ j, ∃! r, j ∈ B r) (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hmaterial : ∀ x : M, ∃ material : OpenPartialHomeomorph M (E n),
      material ∈ IsManifold.maximalAtlas IM ∞ M ∧ x ∈ material.source ∧
      ∃ (c : E n) (P O : Set (E n)) (native : ℕ → E n → E N),
        IsOpen P ∧ material x ∈ P ∧ IsOpen O ∧
        MapsTo (fun z => (s : ℝ)⁻¹ • (z-c)) P O ∧
        (∀ j, ContDiffOn ℝ ∞ (native j) O) ∧
        (∀ j, EqOn (U j ∘ material.symm)
          (fun z => ((s : ℝ)*μ) • native j ((s : ℝ)⁻¹ • (z-c))) P) ∧
        (∀ i : ℕ, ∃ C : ℝ, ∀ r, i ≤ grade r → ∀ j ∈ B r, ∀ z ∈ O,
          ‖iteratedFDeriv ℝ i (native j) z‖ ≤ C * t j)) (x : M) :
    ∃ V : Set (E n), IsOpen V ∧ extChartAt IM x x ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ (extChartAt IM x).target ∧ PhysicalGramBuffer F U x V :=
  targetRestrictedGramBuffer F U x (nativeFiniteBlocks_tensorGramSeries F hF U s μ hμ
    t quota B grade hgrade ht hq hcover hblock hmaterial x)

end CriticalEmbedding.NewBatch09
