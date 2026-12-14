import CriticalEmbedding.Feedback.MovingProjectionJets
import CriticalEmbedding.Convergence.PhysicalSourceRowGeometry
import CriticalEmbedding.ThirdBatch09.PhysicalStressImage

/-!
# The moving projection of a purchased physical shape row

Both occurrences of the native width in the original geometry matter.
At positive derivative order its row invoice contains one unspent width.
Cancel that width before choosing the material scale. The projection and
its derivative then use the original held frame and sampled right inverse.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
open Smoothing NewBatch09 CriticalEmbedding.Phase1 Correction.Phase1
private abbrev materialLiveMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialLiveMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialLiveMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] materialLiveMapNorm materialLiveMapSeminorm materialLiveMapSpace

private abbrev materialLiveMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialLiveMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := materialLiveMapNorm A B
  infer_instance

attribute [local instance 2300] materialLiveMapOpNorm materialLiveMapTopology


variable {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Column" => CriticalEmbedding.E q
local notation "Pos" => {t : ℝ // 0 < t}

/-- Cancel the width in the purchase before restricting to a smaller
measurement scale. No reciprocal enters the numerical price. -/
private theorem material_cancel_width {t b R H : ℝ} {k : ℕ}
    (pos : 0 < t) (fit : t ≤ b)
    (paid : b^(k+1)*H ≤ R*b) : t^k*H ≤ max 0 R := by
  rcases le_total H 0 with small | nn
  · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg pos.le k) small).trans (le_max_left _ _)
  have left : b*(b^k*H) ≤ b*R := by
    rw [← mul_assoc,mul_comm b (b^k),← pow_succ,mul_comm b R]
    exact paid
  have narrow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le fit k) nn
  exact narrow.trans ((le_of_mul_le_mul_left left (pos.trans_le fit)).trans (le_max_right _ _))

/-- The price of the derivative of the physical row is independent of
its unmeasured zeroth-order value. Subsets of the original domain and
samples can be used, including an empty sampling set. -/
theorem exists_physical_material_slope_price (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (R₀ : ℝ) :
    ∃ Mrow : ℝ, 0 ≤ Mrow ∧
    ∀ (J N : ℕ), J+1 ≤ N → ∀ (b : ℝ) (t : Pos), (t:ℝ) ≤ b →
    ∀ (Ω Z : Set Model) (μ cG G₀ R_B F₀ E₀ : ℝ)
      (G : Model → Target) (frame : Model → Column →L[ℝ] Target)
      (strength : Model → Column →L[ℝ] Column),
    PhysicalSourceRowGeometry j μ G frame strength Ω Z b b N cG G₀ R₀ R_B F₀ E₀ →
    ∀ (O K : Set Model), IsOpen O → O ⊆ Ω → K ⊆ O → K ⊆ Z →
      ForcingJet J t O K (fderiv ℝ (physicalMaterialShapeRow j μ G frame strength)) Mrow := by
  classical
  obtain ⟨C,hC,assemble⟩ := ThirdBatch09.exists_actual_shape_map_jet_bound_of_normalized_row_bounds j
  have nonneg := mul_nonneg hC.le (le_max_left (0:ℝ) R₀)
  refine ⟨C*max 0 R₀,nonneg,?_⟩
  intro J N high b t fit Ω Z μ cG G₀ R_B F₀ E₀ G frame strength geo O K op domain inside samples
  let row := physicalMaterialShapeRow j μ G frame strength
  let H := fun i : Fin q ↦ normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i)
  apply ForcingJet.derivative op (geo.rowSmooth.mono domain) nonneg
  intro k hk x hx
  let size (i : Fin q) (y : Model) := ‖iteratedFDeriv ℝ (k+1) (H i) y‖
  have regular (i : Fin q) : ContinuousAt (size i) x :=
    ((((geo.components i).mono domain).contDiffAt (op.mem_nhds (inside hx))).continuousAt_iteratedFDeriv
      (k:=k+1) (by simp)).norm
  have allowance (ε : ℝ) (hε : 0 < ε) :
      ‖iteratedFDeriv ℝ (k+1) row x‖ ≤ C*∑ i, (size i x + ε) := by
    let U := {y : Model | y ∈ O ∧ ∀ i, size i y < size i x + ε}
    have localPrices : ∀ᶠ y in 𝓝 x, ∀ i, size i y < size i x + ε :=
      Filter.eventually_all.mpr fun i ↦ (regular i).eventually_lt continuousAt_const
        (lt_add_of_pos_right _ hε)
    have mem : x ∈ interior U := by
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [op.mem_nhds (inside hx),localPrices] with y hy small
      exact ⟨hy,small⟩
    have sub : interior U ⊆ Ω := fun y hy ↦ domain (interior_subset hy : y ∈ U).1
    have bound := assemble q (criticalDim n) (k+1) 1 μ (Nat.succ_pos k) zero_le_one
      (interior U) isOpen_interior G frame strength row
      (fun y hy ↦ geo.reading y (sub hy)) (fun i ↦ size i x + ε)
      (fun i ↦ (contDiffOn_infty.mp (geo.components i) (k+1)).mono sub)
      (fun i y hy ↦ by
        simp only [one_pow,one_mul]
        exact ((interior_subset hy : y ∈ U).2 i).le)
    simpa only [one_pow,one_mul] using bound.2 x mem
  have limit : Tendsto (fun ε : ℝ ↦ C*∑ i, (size i x + ε)) (𝓝[>] (0:ℝ))
      (𝓝 (C*∑ i, size i x)) := by
    have cont : Continuous (fun ε : ℝ ↦ C*∑ i, (size i x + ε)) := by fun_prop
    simpa only [add_zero] using (cont.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).tendsto
  have point : ‖iteratedFDeriv ℝ (k+1) row x‖ ≤ C*∑ i, size i x := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact allowance ε hε
  have paid : b^(k+1)*(∑ i, size i x) ≤ R₀*b := by
    rw [Finset.mul_sum]
    exact geo.rows (k+1) (Nat.succ_pos k) ((Nat.succ_le_succ hk).trans high) x (samples hx)
  calc
    _ ≤ (t:ℝ)^k*(C*∑ i, size i x) := mul_le_mul_of_nonneg_left point (pow_nonneg t.property.le k)
    _ = C*((t:ℝ)^k*∑ i, size i x) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (material_cancel_width t.property fit paid) hC.le

/-- The metric used for projection can be the held room metric. The
sampled inverse of the row is the original Riesz section from geometry.
The derivative estimate also controls the centered field on every body
whose complete radial segments are in the sampled set. -/
theorem exists_physical_moving_projection_price (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (J : ℕ) (R₀ R_B : ℝ) :
    ∃ fee : ℝ, 0 ≤ fee ∧
    ∀ (N : ℕ), J+1 ≤ N → ∀ (b : ℝ) (t : Pos), (t:ℝ) ≤ b → (t:ℝ) ≤ 1 →
    ∀ (Ω Z : Set Model) (μ cG G₀ F₀ E₀ : ℝ)
      (G : Model → Target) (frame : Model → Column →L[ℝ] Target)
      (strength : Model → Column →L[ℝ] Column),
    PhysicalSourceRowGeometry j μ G frame strength Ω Z b b N cG G₀ R₀ R_B F₀ E₀ →
    ∀ (O K : Set Model), IsOpen O → O ⊆ Ω → K ⊆ O → K ⊆ Z →
      let row := physicalMaterialShapeRow j μ G frame strength
      let P := fun x ↦ metricKernelProjection met (row x)
      ForcingJet J t O K (fderiv ℝ P) fee ∧
      (∀ k, 1 ≤ k → k ≤ J+1 → ∀ x ∈ K, (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k P x‖ ≤ fee) ∧
      ∀ (center : Model) (body : Set Model) (radius : ℝ), (t:ℝ) ≤ radius →
        (∀ y ∈ body, segment ℝ center y ⊆ K) → (∀ y ∈ body, ‖y-center‖ ≤ radius) →
        ForcingJet (J+1) t O body (P - fun _ ↦ P center) (fee*radius) := by
  obtain ⟨Mrow,_,read⟩ := exists_physical_material_slope_price (q:=q) j R₀
  obtain ⟨fee,nonneg,buy⟩ := exists_metricKernelProjection_slope_jet_price
    (n:=n) (W:=Column) met positive R_B Mrow J
  refine ⟨fee,nonneg,?_⟩
  intro N high b t fit unit Ω Z μ cG G₀ F₀ E₀ G frame strength geo O K op domain inside samples row P
  have jet := read J N high b t fit Ω Z μ cG G₀ R_B F₀ E₀ G frame strength geo O K op domain inside samples
  apply buy t unit O K row op inside (fun x hx ↦ geo.onto x (domain hx)) (geo.rowSmooth.mono domain) jet
  intro x hx
  let riesz := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have pos (v : S) (hv : v ≠ 0) : 0 < riesz v v := real_inner_self_pos.mpr hv
  refine ⟨metricRowRightInverse riesz (row x),?_,geo.inverse x (samples hx)⟩
  apply ContinuousLinearMap.ext
  exact metricRowRightInverse_rightInverse riesz pos (row x) (geo.onto x (domain (inside hx)))

#print axioms exists_physical_material_slope_price
#print axioms exists_physical_moving_projection_price
end CriticalEmbedding.Convergence
end
