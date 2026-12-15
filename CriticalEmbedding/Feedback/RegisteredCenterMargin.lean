import CriticalEmbedding.Feedback.RegisteredMeasuredSheetCover
import CriticalEmbedding.Endpoint.NativeMeanColumnMaterial

/-! Transfer a signed support test directly from a paid template reader.
Only the forward price of that reader is used. No early bound on the
inverse of the eventual chart or even on a basis inverse is assumed. -/

noncomputable section
open Set Function Metric Filter Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace ENNReal NNReal
namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- Dual transport uses the whole support test, not just pointwise upper
bounds on the columns. The reciprocal of the forward operator price is
a lower bound on the norm of the inverse dual on unit covectors. -/
theorem registered_signed_reader_transfer
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s d c : ℕ} (L : V ≃L[ℝ] E c) (frame : V ≃ₗᵢ[ℝ] E d)
    (v : Fin s → V) (positive : 0 < s) {γ price : ℝ} (margin : 0 < γ)
    (hp : 0 < price) (bound : ∀ x : V, ‖x‖ = 1 → ‖L x‖ ≤ price)
    (test : ∀ u : E c, ‖u‖ = 1 → ∃ a, γ ≤ inner ℝ (L (v a)) u) :
    ∀ u : E d, ‖u‖ = 1 → ∃ a, γ/price ≤ inner ℝ (frame (v a)) u := by
  intro u unit
  let read := ((InnerProductSpace.toDual ℝ (E d)) u).comp
    (frame.toContinuousLinearEquiv.toContinuousLinearMap.comp L.symm.toContinuousLinearMap)
  let w := (InnerProductSpace.toDual ℝ (E c)).symm read
  have pair (x : V) : inner ℝ (L x) w = inner ℝ (frame x) u := by
    rw [real_inner_comm w (L x),real_inner_comm u (frame x)]
    change (InnerProductSpace.toDual ℝ (E c)) w (L x) = _
    rw [show (InnerProductSpace.toDual ℝ (E c)) w = read from
      (InnerProductSpace.toDual ℝ (E c)).apply_symm_apply read]
    change inner ℝ u (frame (L.symm (L x))) = _
    rw [L.symm_apply_apply]
  have one : 1 ≤ ‖w‖ * price := by
    have cost := bound (frame.symm u) ((frame.symm.norm_map _).trans unit)
    calc
      1 = inner ℝ (L (frame.symm u)) w := by
        rw [pair,frame.apply_symm_apply,real_inner_self_eq_norm_sq,unit,one_pow]
      _ ≤ ‖L (frame.symm u)‖ * ‖w‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ price * ‖w‖ := mul_le_mul_of_nonneg_right cost (norm_nonneg _)
      _ = ‖w‖ * price := mul_comm _ _
  have lower : 1/price ≤ ‖w‖ := (div_le_iff₀ hp).mpr one
  obtain ⟨i,hit⟩ := FourthBroad.Margin.of_unit (v:=fun a => L (v a)) positive test w
  refine ⟨i,?_⟩
  rw [← pair]
  exact (show γ/price = γ*(1/price) by ring).trans_le
    ((mul_le_mul_of_nonneg_left lower margin.le).trans hit)

private theorem registered_chart_reader_bound
    {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (T : B →L[ℝ] C) (S : A →L[ℝ] B) {P : ℝ} (price : ‖T‖ ≤ P) :
    0 < 1+P*‖S‖ ∧ ∀ x : A, ‖x‖=1 → ‖T (S x)‖ ≤ 1+P*‖S‖ := by
  have nonneg : 0 ≤ P := (norm_nonneg T).trans price
  refine ⟨by positivity,?_⟩
  intro x hx
  have cost : ‖S x‖ ≤ ‖S‖ := by simpa only [hx,mul_one] using S.le_opNorm x
  exact (T.le_opNorm (S x)).trans ((mul_le_mul price cost (norm_nonneg (S x)) nonneg).trans
    (le_add_of_nonneg_left zero_le_one))

/-- Use the same owner, metric, column covectors and selected body. The
template reader can be in any old coordinates; in particular, the
orthogonal graph used for new samples need not be the old graph. -/
theorem registered_center_margin
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    (R : NormalMeanChart S k F e σ) (y : R.domain)
    (met : S ≃L[ℝ] StrongDual ℝ S) (fixed : R.metric y.val = met)
    {s d c : ℕ} (positive : 0 < s) {γ B : ℝ} (margin : 0 < γ)
    (H : Fin s → StrongDual ℝ S)
    (N : NormalMeanChart S k F e σ) (hy : y.val ∈ N.domain)
    (kernel : (R.row y.val).ker = (N.row y.val).ker)
    (old : KernelAtlasChart N.row (N.row y.val).ker y.val) (oldAt : y.val ∈ old.domain)
    (reader : (N.row y.val).ker ≃L[ℝ] E c)
    (price : ‖nativeMeanGraphRead N old reader y.val‖ ≤ B)
    (test : ∀ u : E c, ‖u‖ = 1 → ∃ a, γ ≤ inner ℝ
      (nativeMeanGraphRead N old reader y.val (H a)) u)
    (chart : KernelAtlasChart R.row (R.row y.val).ker y.val)
    (projected : chart.coordinates = (R.row y.val).ker.orthogonalProjectionOnto)
    (inside : R.domain ⊆ chart.domain) (frame : (R.row y.val).ker ≃ₗᵢ[ℝ] E d) :
    let coordinates := (chart.fiberEquiv y.val (inside y.property)).symm.trans frame.toContinuousLinearEquiv
    0 < γ/(1+B*‖met.toContinuousLinearMap‖) ∧
    ∀ u : E d, ‖u‖ = 1 → ∃ a, γ/(1+B*‖met.toContinuousLinearMap‖) ≤
      inner ℝ (coordinates (R.projectMean y.val y.property (H a))) u := by
  intro coordinates
  let read := nativeMeanGraphRead N old reader y.val
  let nominal := (old.fiberEquiv y.val oldAt).symm.trans reader
  obtain ⟨L,transfer⟩ := N.exists_projectMean_coordinates_of_same_kernel R hy y.property kernel nominal
  have exactRead (Z : StrongDual ℝ S) : read Z = L (R.projectMean y.val y.property Z) := by
    rw [transfer]
    exact nativeMeanGraphRead_same N old reader y.val hy oldAt Z
  change ∀ u : E c, ‖u‖ = 1 → ∃ a, γ ≤ inner ℝ (read (H a)) u at test
  let K := 1+B*‖met.toContinuousLinearMap‖
  obtain ⟨hp,cost⟩ := registered_chart_reader_bound read met.toContinuousLinearMap price
  have bound (x : (R.row y.val).ker) (unit : ‖x‖=1) : ‖L x‖ ≤ K := by
    have identity : R.projectMean y.val y.property (met x.val) = x := by
      apply Subtype.ext
      change metricKernelProjection (R.metric y.val) (R.row y.val)
        ((R.metric y.val).symm (met x.val)) = x.val
      rw [fixed,met.symm_apply_apply]
      exact metricKernelProjection_of_mem met _ _ x.property
    rw [← identity,← exactRead]
    exact cost x.val unit
  let v := fun a => R.projectMean y.val y.property (H a)
  have selected : ∀ u : E c, ‖u‖=1 → ∃ a, γ ≤ inner ℝ (L (v a)) u := by
    intro u hu
    obtain ⟨a,good⟩ := test u hu
    rw [exactRead] at good
    exact ⟨a,good⟩
  have same (x : (R.row y.val).ker) : coordinates x = frame x := by
    change frame ((chart.fiberEquiv y.val (inside y.property)).symm x) = frame x
    rw [←chart.coordinates_eq y.val (inside y.property) x,projected,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  refine ⟨div_pos margin hp,?_⟩
  intro u hu
  obtain ⟨a,h⟩ := registered_signed_reader_transfer L frame v positive margin hp bound selected u hu
  refine ⟨a,?_⟩
  rw [same]
  exact h

#print axioms registered_signed_reader_transfer
#print axioms registered_center_margin
end CriticalEmbedding.Endpoint
