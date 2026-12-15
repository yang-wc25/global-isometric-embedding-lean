import CriticalEmbedding.Feedback.FreshRadialSameSlope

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
set_option synthInstance.maxSize 1800

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ
open Metric Matrix
open scoped MatrixOrder Matrix.Norms.Elementwise
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  (N : NormalMeanChart S k F e σ)

/-- A single kernel chart covers the entire prescribed ball. We use the
orthogonal projection at its centre as the coordinate map on all fibres.
There is no radius chosen after seeing the local inverse or a basis. -/
theorem freshRadial_kernel_room
    {o : X} (Ω : Set X) (inside : Ω ⊆ N.domain) (ho : o ∈ Ω)
    (small : ∀ z ∈ Ω, ‖graphRieszProjection N z - graphRieszProjection N o‖ ≤ 1/4) :
    ∃ c : KernelAtlasChart N.row (N.row o).ker o,
      c.domain ⊆ N.domain ∧ c.coordinates = (N.row o).ker.orthogonalProjectionOnto ∧
      (∀ y ∈ c.domain, ‖c.inclusion y‖ ≤ 2) ∧ Ω ⊆ c.domain := by
  let V := (N.row o).ker
  let P := graphRieszProjection N
  let J : V →L[ℝ] S := V.subtypeL
  let Q : S →L[ℝ] V := V.orthogonalProjectionOnto
  let U := N.domain ∩ (fun z => ‖P z - P o‖) ⁻¹' Iio (1/2:ℝ)
  have regular : ContDiffOn ℝ ∞ P N.domain := graphRieszProjection_smooth N
  have op : IsOpen U :=
    (regular.continuousOn.sub continuousOn_const).norm.isOpen_inter_preimage N.openDomain isOpen_Iio
  have sub : U ⊆ N.domain := inter_subset_left
  have live : Ω ⊆ U := fun z hz => ⟨inside hz, lt_of_le_of_lt (small z hz) (by norm_num)⟩
  have center (u : V) : P o (J u) = J u := by
    let A := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    change (u:S) - metricRowRightInverse A (N.row o) (N.row o (u:S)) = (u:S)
    rw [show N.row o (u:S)=0 from u.property,map_zero,sub_zero]
  let T := fun z => Q.comp ((P z).comp J)
  have tr : ContDiffOn ℝ ∞ T U :=
    contDiffOn_const.clm_comp ((regular.mono sub).clm_comp contDiffOn_const)
  have bound (z) (hz : z ∈ U) :
      ‖T z - ContinuousLinearMap.id ℝ V‖ ≤ 1/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro u
    have step : (T z - ContinuousLinearMap.id ℝ V) u = Q ((P z - P o) (J u)) := by
      change Q (P z (J u)) - u = Q (P z (J u) - P o (J u))
      rw [center,map_sub]
      exact congrArg (Q (P z (J u)) - ·) (V.orthogonalProjectionOnto_mem_subspace_eq_self u).symm
    rw [step]
    have close : ‖P z - P o‖ < 1/2 := hz.2
    exact (V.norm_orthogonalProjectionOnto_apply_le _).trans
      (((P z - P o).le_opNorm _).trans (mul_le_mul_of_nonneg_right close.le (norm_nonneg u)))
  have inv (z) (hz : z ∈ U) := freshRadial_close_unit (T z) (bound z hz)
  let X₁ := fun z => (P z).comp (J.comp (T z).inverse)
  have proper (z) (hz : z ∈ U) (u : V) : X₁ z u ∈ (N.row z).ker :=
    graphRieszProjection_mem N z (sub hz) _
  have right (z) (hz : z ∈ U) (u : V) : Q (X₁ z u)=u := (inv z hz).self_apply_inverse u
  have eqv (z) (hz : z ∈ U) :
      ∃ φ : V ≃L[ℝ] (N.row z).ker, (∀ u, (φ u : S) = X₁ z u) ∧
        ∀ v : (N.row z).ker, φ.symm v = Q (v:S) := by
    let f := (X₁ z).codRestrict _ (proper z hz)
    have i : Injective f := fun x y eq =>
      (right z hz x).symm.trans ((congrArg (fun a : (N.row z).ker => Q (a:S)) eq).trans
        (right z hz y))
    have dim : Module.finrank ℝ V = Module.finrank ℝ (N.row z).ker :=
      (kernelAtlasModel_finrank _ (N.onto o (inside ho))).symm.trans
        (kernelAtlasModel_finrank _ (N.onto z (sub hz)))
    have sv : Surjective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) dim).mp i
    let φ := (LinearEquiv.ofBijective f.toLinearMap ⟨i,sv⟩).toContinuousLinearEquiv
    refine ⟨φ,fun _ => rfl,?_⟩
    intro v
    obtain ⟨u,rfl⟩ := φ.surjective v
    rw [φ.symm_apply_apply]
    exact (right z hz u).symm
  have sm : ContDiffOn ℝ ∞ (fun z => (T z).inverse) U :=
    fun z hz => (inv z hz).contDiffAt_map_inverse.comp_contDiffWithinAt z (tr z hz)
  choose φ fw bk using eqv
  let c : KernelAtlasChart N.row V o := {
    domain := U
    isOpen_domain := op
    center_mem := live ho
    inclusion := X₁
    smooth_inclusion := (regular.mono sub).clm_comp (contDiffOn_const.clm_comp sm)
    coordinates := Q
    fiberEquiv := φ
    inclusion_eq := fun z hz u => (fw z hz u).symm
    coordinates_eq := fun z hz u => (bk z hz u).symm }
  refine ⟨c,sub,rfl,?_,live⟩
  intro z hz
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  let v := (T z).inverse u
  have move := ((T z - ContinuousLinearMap.id ℝ V).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (bound z hz) (norm_nonneg v))
  change ‖T z v - v‖ ≤ 1/2 * ‖v‖ at move
  rw [show T z v=u from (inv z hz).self_apply_inverse u] at move
  have norm : ‖v‖ ≤ 2*‖u‖ := by linarith only [move,norm_sub_norm_le u v,norm_sub_norm_le v u,norm_sub_rev v u]
  exact ((P z).le_opNorm (J v)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (freshRadial_riesz_norm N (sub hz))).trans norm)

/-- Only the order-zero part of the derivative ledger is needed to
buy one chart and one symbol pocket over an entire registered ball. -/
theorem freshRadial_uniform_kernel
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q ≠ 0 → 0 < met q q)
    (Mrow R_B η : ℝ) (ep : 0 < η) :
    ∃ P ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ},
      ∀ (N : NormalMeanChart S k F e σ), N.metric=(fun _ => met) →
      ∀ (o : X) (t : Pos), (t:ℝ) ≤ r →
      let V := closedBall o (t:ℝ)
      V ⊆ N.domain →
      (∀ x ∈ V, ‖fderiv ℝ N.row x‖ ≤ Mrow) →
      (∀ x ∈ V, ∃ R : Qn →L[ℝ] S, (N.row x).comp R=ContinuousLinearMap.id ℝ Qn ∧ ‖R‖ ≤ R_B) →
      ∃ c : KernelAtlasChart N.row (N.row o).ker o,
        c.domain ⊆ N.domain ∧ c.coordinates=(N.row o).ker.orthogonalProjectionOnto ∧
        (∀ y ∈ c.domain, ‖c.inclusion y‖ ≤ 2) ∧ V ⊆ c.domain ∧
        ∀ z ∈ V, ‖graphMaterialProjection N z‖ ≤ P ∧
          ‖fderiv ℝ (graphMaterialProjection N) z‖ ≤ P ∧
          ‖graphMaterialProjection N z - graphMaterialProjection N o‖ < η := by
  obtain ⟨P,pn,mat⟩ := exists_graph_projection_price (n:=n) (k:=k) met positive Mrow R_B 0
  obtain ⟨Q,qn,riesz⟩ := exists_material_projection_prices (n:=n) (k:=k)
    (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (fun q hq => real_inner_self_pos.mpr hq)
    Mrow R_B 0
  let r := min ((1/4)/(1+Q)) ((η/2)/(1+P))
  refine ⟨P,pn,r,by dsimp [r]; positivity,?_⟩
  intro F e σ N eq o t tiny V inside row right
  have ho : o ∈ V := mem_closedBall_self t.property.le
  let b : Pos := ⟨1,one_pos⟩
  have price : WeightedJetBound 0 b V (fderiv ℝ N.row) Mrow := by
    constructor
    · exact (norm_nonneg (fderiv ℝ N.row o)).trans (row o ho)
    · intro i hi x hx
      rw [Nat.eq_zero_of_le_zero hi,pow_zero,one_mul,norm_iteratedFDeriv_zero]
      exact row x hx
  obtain ⟨base,higher⟩ := mat b le_rfl N eq V inside price right
  have real : WeightedJetBound 0 b V (fderiv ℝ (graphRieszProjection N)) Q :=
    (riesz b le_rfl N.domain V N.openDomain inside N.row (fun x hx => N.onto x hx)
      N.rowSmooth price right).2
  have vary (f : X → S →L[ℝ] S) (reg : ContDiffOn ℝ ∞ f N.domain)
      {A : ℝ} (paid : WeightedJetBound 0 b V (fderiv ℝ f) A) (x : X) (hx : x ∈ V) :
      ‖f x-f o‖ ≤ (1+A)*(t:ℝ) := by
    have cost (y) (hy : y ∈ V) : ‖fderiv ℝ f y‖ ≤ A := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using paid.2 0 le_rfl y hy
    have good (y) (hy : y ∈ V) : DifferentiableAt ℝ f y :=
      (reg.contDiffAt (N.openDomain.mem_nhds (inside hy))).differentiableAt (by simp)
    exact ((convex_closedBall o (t:ℝ)).norm_image_sub_le_of_norm_fderiv_le good cost ho hx).trans
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) (by rw [←dist_eq_norm]; exact mem_closedBall.mp hx : ‖x-o‖ ≤ (t:ℝ))
        (norm_nonneg _) (add_nonneg zero_le_one paid.1))
  have short (x) (hx : x ∈ V) : ‖graphRieszProjection N x - graphRieszProjection N o‖ ≤ 1/4 :=
    (vary _ (graphRieszProjection_smooth N) real x hx).trans
      (by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity : 0 < 1+Q)).mp (tiny.trans (min_le_left _ _)))
  obtain ⟨c,sub,co,lb,live⟩ := freshRadial_kernel_room N V inside ho short
  refine ⟨c,sub,co,lb,live,?_⟩
  intro z hz
  refine ⟨?_,?_,?_⟩
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      base.2 0 (Nat.zero_le _) z hz
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using higher.2 0 le_rfl z hz
  · apply (vary _ (nativeKernelProjector_smooth N) higher z hz).trans_lt
    rw [mul_comm]
    exact ((le_div_iff₀ (by positivity : 0 < 1+P)).mp
        (tiny.trans (min_le_right _ _))).trans_lt (half_lt_self ep)

#print axioms freshRadial_uniform_kernel
#print axioms freshRadial_kernel_room
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
