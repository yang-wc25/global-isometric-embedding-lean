import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes
import CriticalEmbedding.SignedPencils.P03.SignedGroupDimension
import CriticalEmbedding.SignedPencils.P03.WeakKernelContinuation
import CriticalEmbedding.Coefficients.Continuation.CommonElection
import GlobalEmbedding.Paper.AvoidanceDifferentiableImageNull

/-!
# Elect points on the actual signed sheet by its linear coordinate readout

The Schur sheet has an explicit left inverse in its original affine
angular coordinates. Composing this readout with a lower-dimensional bad
chart gives a null image in the sheet coordinate space. A single point in
the given open sheet therefore avoids an entire countable collection.
This is a local election on a fixed material pencil; it does not elect
the global coefficient family or replace its exceptional-set producers.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Filter Topology MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1
open scoped ContDiff

/-- A genuine affine left inverse of a chart turns each bad parametrized
image into a lower-dimensional image in its own coordinates. No measure
zero or density statement is an input. -/
theorem sheet_avoids_lower_dimensional_images
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {ι : Type*} [Countable ι] {d : ℕ}
    (φ : (Fin d → ℝ) → A) (read : A →L[ℝ] (Fin d → ℝ)) (offset : Fin d → ℝ)
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hread : ∀ y ∈ U, read (φ y) + offset = y)
    (m : ι → ℕ) (V : ∀ i, Set (Fin (m i) → ℝ)) (bad : ∀ i, (Fin (m i) → ℝ) → A)
    (hbad : ∀ i, DifferentiableOn ℝ (bad i) (V i)) (hdim : ∀ i, m i < d) :
    ∃ y ∈ U, ∀ i, φ y ∉ bad i '' V i := by
  let projected (i : ι) := fun z => read (bad i z) + offset
  have hnull (i : ι) : volume (projected i '' V i) = 0 := by
    apply avoidance_differentiable_image_null (by simpa using hdim i)
    exact (read.differentiable.comp_differentiableOn (hbad i)).add_const offset
  obtain ⟨y,hy,havoid⟩ := Coefficients.Continuation.existsAvoidingCountableNull
    U (hU.measure_pos volume hne) (fun i => projected i '' V i) hnull
  refine ⟨y,hy,?_⟩
  intro i hmem
  obtain ⟨z,hz,he⟩ := hmem
  apply havoid i
  refine ⟨z,hz,?_⟩
  change read (bad i z) + offset = y
  rw [he]
  exact hread y hy

/-- The exact-corank Schur chart itself supplies both its coordinate
readout and its positive-measure open domain. -/
theorem exists_exact_corank_point_avoiding_images
    {P V H : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {ι : Type*} [Countable ι] {r : ℕ}
    (B : V →L[ℝ] H) (hsquare : finrank ℝ V = finrank ℝ H)
    (hr : finrank ℝ B.ker = r) (D : P →L[ℝ] (V →L[ℝ] H))
    (hn : Function.Surjective ((rankQNormalBlock B).comp D))
    (G : Set P) (hG : G ∈ 𝓝 0)
    (m : ι → ℕ) (Z : ∀ i, Set (Fin (m i) → ℝ)) (bad : ∀ i, (Fin (m i) → ℝ) → P)
    (hbad : ∀ i, DifferentiableOn ℝ (bad i) (Z i))
    (hdim : ∀ i, m i + r*r < finrank ℝ P) :
    ∃ p ∈ G, finrank ℝ (B + D p).ker = r ∧ ∀ i, p ∉ bad i '' Z i := by
  obtain ⟨d,hd,φ,read,U,O,hU,hU₀,_,_,hOG,_,_,hbij,hread,_⟩ :=
    exists_exact_corank_sheet_coordinates B hsquare hr D hn G hG
  obtain ⟨y,hy,havoid⟩ := sheet_avoids_lower_dimensional_images φ read 0 U hU ⟨0,hU₀⟩
    (by intro y hy; simpa only [add_zero] using hread y hy) m Z bad hbad (by intro i; have := hdim i; omega)
  have hp := hbij.mapsTo hy
  exact ⟨φ y,hOG hp.1,hp.2,havoid⟩

/-- Use the same elected definite plane and actual physical pencil. The
bad charts may live in the entire ambient material covector space: a
linear projection extends the sheet readout to that ambient space. -/
theorem exists_signed_exact_point_avoiding_images
    {X S E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Countable ι] {r : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E)
    (hC : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X)
    (hr : 1 ≤ r) (hrn : r ≤ finrank ℝ X) (τ : C.ker) (s : ℝ)
    (D T : Submodule ℝ (StrongDual ℝ X)) (hTD : T ≤ D)
    (hdef : StressDefiniteOn j C τ s D)
    (hT : SignedPencilScratch.pencilTestDim r (finrank ℝ X)+1 ≤ finrank ℝ T)
    (hgood : ∀ u : T, ‖u‖ = 1 → r ≤ finrank ℝ (mixedStressPencil j C u).ker →
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
        ((mixedStressRieszPencil j C).comp T.subtypeL)))
    (m : ι → ℕ) (Z : ∀ i, Set (Fin (m i) → ℝ))
    (bad : ∀ i, (Fin (m i) → ℝ) → StrongDual ℝ X)
    (hbad : ∀ i, DifferentiableOn ℝ (bad i) (Z i))
    (hsmall : ∀ i, m i + r*r + 1 < finrank ℝ D) :
    ∃ (l : StrongDual ℝ (StrongDual ℝ X)) (v : StrongDual ℝ X),
      ‖l‖ = 1 ∧ v ∈ D ∧ l v = 1 ∧ v ≠ 0 ∧
      0 < s * mixedStressPencil j C v v τ ∧
      finrank ℝ (mixedStressPencil j C v).ker = r ∧
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C v)).comp
        ((mixedStressRieszPencil j C).comp (materialChartTangent D l).subtypeL)) ∧
      ∀ i, v ∉ bad i '' Z i := by
  obtain ⟨u,l,hu,hl,hlu,hsu,hhigh,γ,hγ,hγan,hnear⟩ :=
    signed_exact_corank_sheet_from_definite_plane j C hC hdim hr hrn τ s D T hTD hdef hT hgood
  obtain ⟨t,ht⟩ := hnear.exists
  let ξ := (u : StrongDual ℝ X) + (γ t : StrongDual ℝ X)
  obtain ⟨hξD,hξl,hξrank,d,hd,φ,read,U,O,hU,hU₀,hO,hO₀,hφ,hφan,hbij,hread,hback,hguard⟩ := ht
  let P := materialChartTangent D l
  obtain ⟨Q,hPQ⟩ := P.exists_isCompl
  let π : StrongDual ℝ X →L[ℝ] P := (P.projectionOnto Q hPQ).toContinuousLinearMap
  let readA := read.comp π
  let φA := fun y => ξ + (φ y : StrongDual ℝ X)
  have hreadA (y) (hy : y ∈ U) : readA (φA y) + -readA ξ = y := by
    have hp : π (φ y : StrongDual ℝ X) = φ y := P.projectionOnto_apply_left hPQ (φ y)
    change read (π (ξ + (φ y : StrongDual ℝ X))) + -(read (π ξ)) = y
    rw [map_add,hp,map_add,hread y hy]
    abel
  obtain ⟨y,hy,havoid⟩ := sheet_avoids_lower_dimensional_images φA readA (-readA ξ)
    U hU ⟨0,hU₀⟩ hreadA m Z bad hbad (by intro i; have := hsmall i; omega)
  have hyφ := hbij.mapsTo hy
  obtain ⟨hvD,hlv,hv,hsg,hnormal⟩ := hguard (φ y) hyφ.1
  exact ⟨l,φA y,hl,hvD,hlv,hv,hsg,hyφ.2,hnormal,havoid⟩

/-- A smooth constant-rank chart of the actual weak-failure locus has the
right cost for the signed-sheet election. The cost is derived at a point
of the chart by the true kernel continuation and double-stress bound. -/
theorem weak_radical_chart_cost
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (hW : finrank ℝ W = 2*finrank ℝ X-1)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (S₀ : Submodule ℝ (Module.Dual ℝ E)) {m : ℕ}
    (u : (Fin m → ℝ) → X) (x : Fin m → ℝ)
    (hu : ContDiffAt ℝ ∞ u x) (himm : Function.Injective (fderiv ℝ u x))
    (hrank : ∀ᶠ y in 𝓝 x,
      finrank ℝ (earlierRight W C S₀ (u y)) = finrank ℝ (earlierRight W C S₀ (u x)))
    (hbad : 2 ≤ finrank ℝ (earlierRight W C S₀ (u x)))
    (ell : Module.Dual ℝ X) (hell : ell (u x) ≠ 0)
    (hchart : ∀ᶠ y in 𝓝 x, ell (u y) = ell (u x))
    {n J : ℕ} (hdimX : finrank ℝ X = n) (hbudget : SignedGroupDimensionBounds n J)
    (ht : finrank ℝ S₀ ≤ 2*(n/(17*96)))
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J) :
    m + 96*96 + 1 < n/9 := by
  have h := earlier_radical_constant_rank_projective_bound W C hC hW hsymm S₀ u x hu himm
    hrank hbad ell hell hchart J hdouble
  have hcost : m ≤ finrank ℝ S₀+J := by simpa using h
  have hw := (signedGroupDimension_earlier_spans hbudget (H := 0) (by omega) ht).2
  obtain ⟨_,_,hsheet,_,_,_⟩ := hbudget
  norm_num1 at hsheet hw ⊢
  omega

end CriticalEmbedding.SignedPencils.P03
