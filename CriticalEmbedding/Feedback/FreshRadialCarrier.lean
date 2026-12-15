import CriticalEmbedding.Feedback.FreshRadialSeedPrice

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ


variable {κ : Type*} [Fintype κ] [DecidableEq κ]


variable {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
variable {σ : ℝ} (N : NormalMeanChart S k F e σ) {o : CriticalEmbedding.E n}
variable (c : KernelAtlasChart N.row (N.row o).ker o)
variable (basis : Module.Basis κ ℝ (N.row o).ker)

/-- Pay the actual (frozen) chart inclusion by the center orthonormality.
The atlas coordinates themselves need not satisfy a uniform norm bound. -/
theorem freshRadial_inclusion_norm (b : OrthonormalBasis κ ℝ (N.row o).ker) :
    ∀ᶠ z in 𝓝 o, ∀ a, ‖c.inclusion z (freshRadial_basis N c b a)‖ ≤ 2 := by
  apply eventually_all.mpr
  intro a
  let j := c.fiberEquiv o c.center_mem
  have anchor : ‖c.inclusion o (freshRadial_basis N c b a)‖ = 1 := by
    rw [c.inclusion_eq o c.center_mem]
    change ‖j (j.symm (b a))‖ = 1
    rw [j.apply_symm_apply, b.orthonormal.norm_eq_one]
  have reg : ContinuousAt (fun z => c.inclusion z (freshRadial_basis N c b a)) o :=
    ((c.smooth_inclusion.clm_apply contDiffOn_const).continuousOn.continuousAt
      (c.isOpen_domain.mem_nhds c.center_mem))
  have small : ‖c.inclusion o (freshRadial_basis N c b a)‖ < 2 := by
    rw [anchor]; exact one_lt_two
  filter_upwards [reg.norm (Iio_mem_nhds small)] with z hz
  exact le_of_lt hz

def freshRadial_entry (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (i : Fin n) : S →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (mixedStressCovector j ξ
    (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ i)))

/-- Freeze the actual center when differentiating the principal matrix,
so the chart inclusion costs its value, not an extra derivative. -/
theorem freshRadial_carrier_low (W : X ≃L[ℝ] X) (ξ : StrongDual ℝ X)
    (z y : X) (hy : W.symm y ∈ N.domain) (a : κ) (i : Fin n) :
    let M₁ := physicalKernelSymbol N.stress (nativeGraphRows N c basis z) ξ
    let R := (Complex.I • freshRadial_entry N.stress ξ i)
    ‖fderiv ℝ (fun u => Complex.I * sourceCoordinates W M₁ u a i) y‖ ≤
      ‖R‖ * (‖c.inclusion z (basis a)‖ *
        (‖fderiv ℝ (graphMaterialProjection N) (W.symm y)‖ * ‖W.symm.toContinuousLinearMap‖)) := by
  intro M₁ R
  let u := c.inclusion z (basis a)
  let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S u
  have norm : ‖ev‖ ≤ ‖u‖ :=
    ev.opNorm_le_bound (norm_nonneg _) (fun g => (g.le_opNorm u).trans_eq (mul_comm _ _))
  let P := graphMaterialProjection N
  have smooth : ContDiffAt ℝ ∞ P (W.symm y) :=
    (nativeKernelProjector_smooth N).contDiffAt (N.openDomain.mem_nhds hy)
  have dp := (smooth.differentiableAt (by simp)).hasFDerivAt
  have eq := (R.hasFDerivAt.comp y (ev.hasFDerivAt.comp y
    (dp.comp y W.symm.toContinuousLinearMap.hasFDerivAt))).fderiv
  change ‖fderiv ℝ (R ∘ ev ∘ P ∘ W.symm) y‖ ≤ _
  rw [eq]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul norm (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (norm_nonneg _))

local notation "e₀" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "dual₀" => InnerProductSpace.toDual ℝ X

theorem freshRadial_direction_low (W : X ≃L[ℝ] X) (B : Matrix (Fin n) (Fin n) ℝ)
    (z y : X) (l : Fin n) (a : κ) (i : Fin n) :
    let dirs := fun t => physicalKernelSymbol N.stress (nativeGraphRows N c basis z) (dual₀ (e₀ t))
    ‖directionCoordinates W B dirs l y a i‖ ≤
      (∑ t, |B l t| * ‖freshRadial_entry N.stress (dual₀ (e₀ t)) i‖) *
        (‖graphMaterialProjection N (W.symm y)‖ * ‖c.inclusion z (basis a)‖) := by
  intro dirs
  let χ := graphMaterialProjection N (W.symm y)
  let u := c.inclusion z (basis a)
  change ‖∑ t, (B l t:ℂ) * freshRadial_entry N.stress (dual₀ (e₀ t)) i (χ u)‖ ≤ _
  rw [Finset.sum_mul]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun t _ => ?_))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (((freshRadial_entry N.stress (dual₀ (e₀ t)) i).le_opNorm (χ u)).trans
      (mul_le_mul_of_nonneg_left (χ.le_opNorm u) (norm_nonneg _))) (abs_nonneg _)

/-- A weighted derivative bound for the true material projection suffices.
Only value bounds at the marked chart, finite compact frequency and
inverse coframe prices remain; all connection derivatives are absent. -/
theorem freshRadial_paid_low (ξ : StrongDual ℝ X) (W : X ≃L[ℝ] X)
    (B : Matrix (Fin n) (Fin n) ℝ) (G : X → Y)
    (z x : X) (d : Pos) (scale L₀ A P : ℝ) (sc : 0 < scale) (small : scale ≤ 1)
    (a₀ : 0 ≤ A) (p₀ : 0 ≤ P) (l₀ : 0 ≤ L₀)
    (active : ∀ i, ‖Complex.I • freshRadial_entry N.stress ξ i‖ * ‖W.symm.toContinuousLinearMap‖ ≤ L₀)
    (fixed : ∀ l i, (∑ t, |B l t| * ‖freshRadial_entry N.stress (dual₀ (e₀ t)) i‖) ≤ L₀)
    (central : ∀ a, ‖c.inclusion z (basis a)‖ ≤ A)
    (ray : ∀ t ∈ Icc (0:ℝ) 1, z+t • (x-z) ∈ N.domain)
    (project : ∀ t ∈ Icc (0:ℝ) 1,
      ‖graphMaterialProjection N (z+t • (x-z))‖ ≤ P ∧
        scale * ‖fderiv ℝ (graphMaterialProjection N) (z+t • (x-z))‖ ≤ P) :
    let T := (physicalStressArrays N.stress G (nativeGraphRows N c basis z) ξ).inCoframe W B
    let obs := primaryNormalized 1 (W z) d (W x)
    T.Segment 0 0 1 (W z) obs d 0 ((L₀ * (P*A))/scale) := by
  intro T obs
  let y := fun t => W z + (t * (d:ℝ) * (Real.sqrt (2*(1:ℝ)))⁻¹) • obs
  have same (t) : W.symm (y t) = z+t • (x-z) := inverse_coframe_ray W z x d t
  apply freshRadial_segment_low T (by positivity)
  · intro a i t ht
    have inside : W.symm (y t) ∈ N.domain := by rw [same]; exact ray t ht
    refine (freshRadial_carrier_low N c basis W ξ z (y t) inside a i).trans ?_
    rw [same,le_div_iff₀ sc]
    let R := (Complex.I • freshRadial_entry N.stress ξ i)
    let B' := fderiv ℝ (graphMaterialProjection N) (z+t • (x-z))
    calc
      _ = (‖R‖ * ‖W.symm.toContinuousLinearMap‖) * ((scale*‖B'‖)*‖c.inclusion z (basis a)‖) := by
        dsimp only [R,B']
        ring
      _ ≤ _ := mul_le_mul (active i) (mul_le_mul (project t ht).2 (central a) (norm_nonneg _) p₀)
        (by positivity) l₀
  · intro l a i t ht
    refine (freshRadial_direction_low N c basis W B z (y t) l a i).trans ?_
    rw [same]
    refine le_trans ?_ (le_div_iff₀ sc |>.mpr
      (mul_le_of_le_one_right (show 0 ≤ L₀*(P*A) by positivity) small))
    exact mul_le_mul (fixed l i) (mul_le_mul (project t ht).1 (central a) (norm_nonneg _) p₀)
      (by positivity) l₀

/-- These two compact sets can be taken to be exactly the images of the
angular label and the square-root matrix in native_compact_coframe_prices.
The price is chosen before the field, atlas chart and reconstructed history. -/
theorem freshRadial_symbol_prices (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (K : Set (StrongDual ℝ X)) (H : Set (Fin n → Fin n → ℝ))
    (ck : IsCompact K) (ch : IsCompact H) (C : ℝ) :
    ∃ L₀ ≥ (0:ℝ), ∀ ξ ∈ K, ∀ (B : Matrix (Fin n) (Fin n) ℝ),
      (fun l t => B l t) ∈ H → ∀ (W : X ≃L[ℝ] X), ‖W.symm.toContinuousLinearMap‖ ≤ C →
      (∀ i, ‖Complex.I • freshRadial_entry j ξ i‖ * max 1 ‖W.symm.toContinuousLinearMap‖ ≤ L₀) ∧
      (∀ l i, (∑ t, |B l t| * ‖freshRadial_entry j (dual₀ (e₀ t)) i‖) ≤ L₀) := by
  let F₁ (ξ : StrongDual ℝ X) :=
    ∑ i, ‖Complex.I • freshRadial_entry j ξ i‖
  let F₂ (B : Fin n → Fin n → ℝ) :=
    ∑ l, ∑ i, ∑ t, |B l t| * ‖freshRadial_entry j (dual₀ (e₀ t)) i‖
  have reg : Continuous F₁ := by
    apply continuous_finsetSum
    intro i _
    have entry : Continuous (fun ξ : StrongDual ℝ X => freshRadial_entry j ξ i) := by
      unfold freshRadial_entry mixedStressCovector
      exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    have isometric : (fun ξ : StrongDual ℝ X => ‖Complex.I • freshRadial_entry j ξ i‖) =
        (fun ξ : StrongDual ℝ X => ‖freshRadial_entry j ξ i‖) := by
      funext ξ
      rw [norm_smul, Complex.norm_I, one_mul]
    change Continuous (fun ξ : StrongDual ℝ X => ‖Complex.I • freshRadial_entry j ξ i‖)
    rw [isometric]
    exact entry.norm
  have mat : Continuous F₂ := by
    unfold F₂
    fun_prop
  obtain ⟨A,hA⟩ := ck.exists_bound_of_continuousOn reg.continuousOn
  obtain ⟨D₀,hD⟩ := ch.exists_bound_of_continuousOn mat.continuousOn
  refine ⟨|A| * max 1 |C| + |D₀|,by positivity,?_⟩
  intro ξ hz B hb W hw
  constructor
  · intro i
    have major : ‖Complex.I • freshRadial_entry j ξ i‖ ≤ F₁ ξ :=
      Finset.single_le_sum (f := fun i => ‖Complex.I • freshRadial_entry j ξ i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have price := (major.trans (Real.le_norm_self _)).trans ((hA ξ hz).trans (le_abs_self _))
    exact (mul_le_mul price (max_le_max le_rfl (hw.trans (le_abs_self _)))
      (le_max_of_le_left zero_le_one) (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  · intro l i
    let R := fun l i t => |B l t| * ‖freshRadial_entry j (dual₀ (e₀ t)) i‖
    have pay : ∀ l i t, 0 ≤ R l i t := fun l i t => mul_nonneg (abs_nonneg _) (norm_nonneg _)
    have row : (∑ t, R l i t) ≤ ∑ k, ∑ t, R l k t :=
      Finset.single_le_sum (f:=fun k => ∑ t, R l k t)
        (fun k _ => Finset.sum_nonneg (fun t _ => pay l k t)) (Finset.mem_univ i)
    have major : (∑ k, ∑ t, R l k t) ≤ F₂ (fun l t => B l t) :=
      Finset.single_le_sum (f:=fun p => ∑ k, ∑ t, R p k t)
        (fun p _ => Finset.sum_nonneg (fun k _ => Finset.sum_nonneg
          (fun t _ => pay p k t))) (Finset.mem_univ l)
    exact ((row.trans major).trans (Real.le_norm_self _)).trans
      (((hD _ hb).trans (le_abs_self _)).trans (le_add_of_nonneg_left (by positivity)))

open Metric

/-- Prepay the undamped carrier and direction costs on the *entire*
registered material book. The upper width cap is selected after the
chart, not the bill. The cap is uniform in the point and ray, and the
bill has no dependence on the regularity order. -/
theorem freshRadial_early_segment
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (freq : Set (StrongDual ℝ X)) (cf : IsCompact freq)
    (mat : Set (Fin n → Fin n → ℝ)) (cm : IsCompact mat)
    (back P : ℝ) (pp : 0 ≤ P) :
    ∃ C > (0 : ℝ), ∀ {F : M → Y} {e : OpenPartialHomeomorph M X}
      {σ : ℝ} (N : NormalMeanChart S k F e σ), j = N.stress →
      ∀ {o : X} (c : KernelAtlasChart N.row (N.row o).ker o), c.domain ⊆ N.domain →
      ∀ (b₀ : OrthonormalBasis κ ℝ (N.row o).ker),
      let basis := freshRadial_basis N c b₀
      let G := F ∘ (e.symm : X → M)
      ContDiffOn ℝ ∞ G N.domain →
      (∀ x ∈ N.domain, Function.Injective (fderiv ℝ G x)) →
      ∃ r > (0:ℝ), closedBall o r ⊆ c.domain ∧
      ∀ J s : ℕ, ∃ cap > (0:ℝ), ∀ (z x : X), z ∈ closedBall o r → x ∈ closedBall o r →
      ∀ ξ ∈ freq, ∀ (B : Matrix (Fin n) (Fin n) ℝ), (fun l t => B l t) ∈ mat →
      ∀ W : X ≃L[ℝ] X, ‖W.symm.toContinuousLinearMap‖ ≤ back →
      ∀ (d b : Pos), (b:ℝ) ≤ cap →
      ∀ (scale : ℝ), 0 < scale → scale ≤ 1 →
      (∀ t ∈ Icc (0:ℝ) 1, ‖graphMaterialProjection N (z+t • (x-z))‖ ≤ P ∧
        scale*‖fderiv ℝ (graphMaterialProjection N) (z+t • (x-z))‖ ≤ P) →
      let T₀ := (physicalStressArrays N.stress G (nativeGraphRows N c basis z) ξ).inCoframe W B
      T₀.Segment J s 1 (W z) (primaryNormalized 1 (W z) d (W x)) d b (C/scale) := by
  obtain ⟨L₀,hL,cost⟩ := freshRadial_symbol_prices j freq mat cf cm back
  let C := (1+L₀) * ((1+P)*2)
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro F e σ N eq o c sub b₀ basis G reg imm
  subst j
  have nh : ∀ᶠ z in 𝓝 o, z ∈ c.domain ∧ ∀ i, ‖c.inclusion z (basis i)‖ ≤ 2 :=
    (c.isOpen_domain.eventually_mem c.center_mem).and (freshRadial_inclusion_norm N c b₀)
  obtain ⟨r,hR,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nh
  let U := closedBall o r
  have ui : U ⊆ c.domain := fun _ hz => (inside hz).1
  have ku : IsCompact U := isCompact_closedBall _ _
  refine ⟨r,hR,ui,?_⟩
  intro J s
  obtain ⟨A,hA,buy⟩ := exists_native_graph_segment_price N c basis G reg imm U U ku ku
    ui (ui.trans sub) freq cf mat cm J s back
  have ap : 0 < 1+A := by positivity
  refine ⟨min 1 (C/(1+A)),lt_min zero_lt_one (div_pos cp ap),?_⟩
  intro z x hz hx ξ hξ B hB W hw d b small scale sc sc1 project T₀
  have budget : (b:ℝ) * A ≤ C / scale := by
    apply (le_div_iff₀ sc).mpr
    have pay := (le_div_iff₀ ap).mp (small.trans (min_le_right _ _))
    exact (mul_le_of_le_one_right (mul_nonneg b.property.le hA) sc1).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) b.property.le).trans pay)
  have ray : ∀ t ∈ Icc (0:ℝ) 1, z + t • (x-z) ∈ U :=
    fun _ ht => (convex_closedBall o r).add_smul_sub_mem hz hx ht
  obtain ⟨a₁,a₂⟩ := cost ξ hξ B hB W hw
  let obs := primaryNormalized 1 (W z) d (W x)
  apply freshRadial_segment_scale T₀ ⟨b.property.le,small.trans (min_le_left _ _)⟩ budget
  · exact freshRadial_paid_low N c basis ξ W B G z x d scale (1+L₀) 2 (1+P) sc sc1
      (by norm_num) (by positivity) (by positivity)
      (fun i => (mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) ‖W.symm.toContinuousLinearMap‖)
        (norm_nonneg _)).trans ((a₁ i).trans (le_add_of_nonneg_left zero_le_one)))
      (fun l i => (a₂ l i).trans (le_add_of_nonneg_left zero_le_one))
      (inside hz).2 (fun t ht => sub (ui (ray t ht)))
      (fun t ht => ⟨(project t ht).1.trans (le_add_of_nonneg_left zero_le_one),
        (project t ht).2.trans (le_add_of_nonneg_left zero_le_one)⟩)
  · refine buy z hz ξ hξ (fun l t => B l t) hB W hw 1 (W z) obs d ⟨1,one_pos⟩ le_rfl ?_
    intro t ht
    rw [inverse_coframe_ray W z x d t]
    exact ray t ht


open scoped Matrix.Norms.Elementwise
open OrdinaryRecursionMaterial
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "RawSlot" => ((Fin n → ℂ) × Matrix (Fin n) (Fin n) ℂ)

/-- A single history, same center, packet, coframe, pivot and actual
width. Both rates precede the installed graph. The local aperture and
width threshold still depend on it; they have not been interchanged
with the failed-state quantifier. -/
theorem freshRadial_seed_chain
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (freq : Set (StrongDual ℝ X)) (cf : IsCompact freq)
    (mat : Set (Fin n → Fin n → ℝ)) (cm : IsCompact mat)
    (back P : ℝ) (pp : 0 ≤ P)
    (K : Set RawSlot) (ck : IsCompact K) (J : ℕ) :
    ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∀ {F : M → Y} {e : OpenPartialHomeomorph M X}
      {σ : ℝ} (N : NormalMeanChart S k F e σ), j = N.stress →
      ∀ {o : X} (c : KernelAtlasChart N.row (N.row o).ker o), c.domain ⊆ N.domain →
      ∀ (b₀ : OrthonormalBasis κ ℝ (N.row o).ker),
      let basis := freshRadial_basis N c b₀
      let G := F ∘ (e.symm : X → M)
      ContDiffOn ℝ ∞ G N.domain →
      (∀ x ∈ N.domain, Function.Injective (fderiv ℝ G x)) →
      Module.finrank ℝ S = Module.finrank ℝ Qn + n →
      ∃ r > (0:ℝ), closedBall o r ⊆ c.domain ∧
      ∀ (T : OrdinaryRecursionMaterial N c Z)
        {τ : Type*} [Fintype τ] [DecidableEq τ] {probe : Matrix τ κ ℂ}
        {cols : Matrix (Fin n) τ ℂ} (W₀ : T.ImageWindow basis probe cols)
        (s order : ℕ) (U : Set Z), IsCompact U → U ⊆ W₀.parameters →
      (∀ p ∈ U, T.Divisors basis s p) →
      (∀ p ∈ U, (nativeRightColumn (T.rightMark p),whitenedHessian (T.hessian p)) ∈ K) →
      (∀ p ∈ U, T.frequency p ∈ freq ∧ (fun l t => nativeRoot (T.hessian p) l t) ∈ mat ∧
        ∀ hd : p∈T.domain, ‖(T.coframe p hd).symm.toContinuousLinearMap‖ ≤ back) →
      ∃ fee ≥ (0:ℝ), T.BufferCoefficientPrice basis probe cols s order U fee ∧
      ∃ cap > (0:ℝ), ∀ p ∈ U, ∀ hd : p ∈ T.domain,
        let vs := T.history basis probe cols s p hd
        let H := whitenedHessian (T.hessian p)
        let W := T.coframe p hd
        let z := T.center p
        vs.length=s+1 ∧ CoefficientsVanish (T.operator basis p hd) vs ∧
        ∀ x ∈ closedBall o r, z ∈ closedBall o r →
        ∀ d b : Pos, (b:ℝ) ≤ cap → ∀ scale : ℝ, 0 < scale → scale ≤ 1 →
        (∀ t ∈ Icc (0:ℝ) 1, ‖graphMaterialProjection N (z+t • (x-z))‖ ≤ P ∧
          scale*‖fderiv ℝ (graphMaterialProjection N) (z+t • (x-z))‖ ≤ P) →
        let T₀ := (T.arrays basis p).inCoframe W (nativeRoot (T.hessian p))
        let obs := primaryNormalized 1 (W z) d (W x)
        T₀.Segment J s 1 (W z) obs d b (C/scale) ∧
        PrimaryColumnJets J 1 H obs b vs (A*(1+‖obs‖)^(3*s+1)) := by
  obtain ⟨C,cost,carrier⟩ := freshRadial_early_segment (κ:=κ) (M:=M) (k:=k) j freq cf mat cm back P pp
  obtain ⟨A,a,pre⟩ := freshRadial_history_preprice (κ:=κ) (M:=M) (S:=S) (k:=k) (Z:=Z) K ck J
  refine ⟨C,cost,A,a,?_⟩
  intro F e σ N eq o c sub b₀ basis G reg imm balance
  obtain ⟨r,rp,ki,first⟩ := carrier N eq c sub b₀ reg imm
  refine ⟨r,rp,ki,?_⟩
  intro T τ _ _ probe cols W₀ s order U cu inside avoid main marks
  obtain ⟨fee,hf,paid,δ,hδ,rows⟩ := pre T basis W₀ sub balance reg imm s order U cu inside avoid main
  obtain ⟨ε,hε,ray⟩ := first J s
  refine ⟨fee,hf,paid,min ε δ,lt_min hε hδ,?_⟩
  intro p hp hd vs H W z
  have stack := rows p hp hd
  refine ⟨stack.1,stack.2.1,?_⟩
  intro x hx hz d b small scale sc sc1 project T₀ obs
  have sample := marks p hp
  exact ⟨ray z x hz hx _ sample.1 (nativeRoot (T.hessian p)) sample.2.1 W (sample.2.2 hd)
      d b (small.trans (min_le_left _ _)) scale sc sc1 project,
    stack.2.2 _ ⟨b.property.le,small.trans (min_le_right _ _)⟩ obs⟩

#print axioms freshRadial_seed_chain

#print axioms freshRadial_symbol_prices
#print axioms freshRadial_inclusion_norm
#print axioms freshRadial_carrier_low
#print axioms freshRadial_direction_low
#print axioms freshRadial_paid_low
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
