import CriticalEmbedding.Feedback.FreshRadialPrepaidStress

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


open Metric
variable {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
variable (N : NormalMeanChart S k F e σ) {o : CriticalEmbedding.E n}
variable (c : KernelAtlasChart N.row (N.row o).ker o)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem shrinkJet {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J : ℕ} {U : Set X} {x : X} {v : Pos} {p q P : ℝ}
    {f : X → H} (hj : ForcingJet J ⟨1,one_pos⟩ U {x} f (p * P))
    (hp : 0 ≤ p) (hq : 1 ≤ q) (hP : 0 ≤ P)
    (hv : (v:ℝ) ≤ 1) (hs : (v:ℝ)*P ≤ 1)
    (value : ‖f x‖ ≤ p * q) : ForcingJet J v U {x} f (p * q) := by
  refine ⟨hj.smooth,hj.budget.1,mul_nonneg hp (zero_le_one.trans hq),?_⟩
  intro j hj' y hy
  have ey : y = x := mem_singleton_iff.mp hy
  subst y
  cases j with
  | zero => simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using value
  | succ j =>
    have order : (v:ℝ)^(j+1) ≤ (v:ℝ) := by
      rw [pow_succ]
      exact mul_le_of_le_one_left v.property.le (pow_le_one₀ v.property.le hv)
    have jet := hj.budget.2.2 (j+1) hj' x (mem_singleton x)
    change (1:ℝ)^(j+1)*‖iteratedFDeriv ℝ (j+1) f x‖ ≤ p*P at jet
    rw [one_pow,one_mul] at jet
    calc
      _ ≤ (v:ℝ)*(p*P) := mul_le_mul order jet (norm_nonneg _) v.property.le
      _ = p*((v:ℝ)*P) := by ring
      _ ≤ p*q := mul_le_mul_of_nonneg_left (hs.trans hq) hp

theorem freshRadial_riesz_norm {x : X} (hx : x ∈ N.domain) :
    ‖graphRieszProjection N x‖ ≤ 1 := by
  let J := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have star : metricKernelProjection J (N.row x) = (N.row x).ker.starProjection :=
    metricKernelProjection_eq_starProjection J (fun _ _ ↦ rfl) (N.row x) (N.onto x hx)
  have same : graphRieszProjection N x = metricKernelProjection J (N.row x) := by
    apply ContinuousLinearMap.ext
    intro t
    rfl
  rw [same,star]
  exact (N.row x).ker.starProjection_norm_le

/-- Anchor the coordinate frame in the orthonormal basis of the actual
kernel, not in an arbitrarily stretched trivialization. -/
def freshRadial_basis (b : OrthonormalBasis κ ℝ (N.row o).ker) :
    Module.Basis κ ℝ (N.row o).ker :=
  b.toBasis.map (c.fiberEquiv o c.center_mem).symm.toLinearEquiv

theorem freshRadial_dual_diagonal (sub : c.domain ⊆ N.domain)
    (b : OrthonormalBasis κ ℝ (N.row o).ker) (a : κ) :
    ‖kernelGraphDual N c (freshRadial_basis N c b) a o o‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro t
  let y : (N.row o).ker := ⟨graphRieszProjection N o t,
    graphRieszProjection_mem N o (sub c.center_mem) t⟩
  let e₀ := c.fiberEquiv o c.center_mem
  have eq : (kernelGraphTransfer N c o o).inverse (c.coordinates (y:S)) = e₀.symm y := by
    have one := kernelGraphTransfer_diagonal N c o c.center_mem
    have inv : (kernelGraphTransfer N c o o).IsInvertible :=
      ⟨ContinuousLinearEquiv.refl ℝ (N.row o).ker,one.symm⟩
    calc
      _ = (kernelGraphTransfer N c o o) ((kernelGraphTransfer N c o o).inverse
          (c.coordinates (y:S))) := by rw [one] <;> rfl
      _ = c.coordinates (y:S) := inv.self_apply_inverse _
      _ = _ := c.coordinates_eq o c.center_mem y
  change ‖(freshRadial_basis N c b).repr ((kernelGraphTransfer N c o o).inverse
    (c.coordinates (y:S))) a‖ ≤ 1 * ‖t‖
  rw [eq]
  have coord : (freshRadial_basis N c b).repr (e₀.symm y) a = b.repr y a := by
    change b.toBasis.repr (e₀ (e₀.symm y)) a = b.repr y a
    simp only [e₀.apply_symm_apply,b.coe_toBasis_repr_apply]
  rw [coord,OrthonormalBasis.repr_apply_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.norm_eq_one]
  exact mul_le_mul_of_nonneg_left
    (((graphRieszProjection N o).le_opNorm t).trans
      (mul_le_of_le_one_left (norm_nonneg t) (freshRadial_riesz_norm N (sub c.center_mem)))) zero_le_one

/-- The actual two frame prices can be set to 2 and 1, independently
of the drawing graph, the cutoff or the history. Only the spatial chart
radius and the admissible upper width depend on the local state. -/
theorem freshRadial_dual_jet (sub : c.domain ⊆ N.domain)
    (b : OrthonormalBasis κ ℝ (N.row o).ker) :
    let basis := freshRadial_basis N c b
    ∃ r > (0:ℝ), ∃ R > (0:ℝ), r ≤ R/2 ∧ ball o R ⊆ c.domain ∧
      (∀ z ∈ ball o R, ∀ x ∈ ball o R, ∀ t : S, graphRieszProjection N x t =
        ∑ a, kernelGraphDual N c basis a z x t • nativeGraphRows N c basis z x a) ∧
      ∀ J : ℕ, ∃ width > (0:ℝ), ∀ z ∈ closedBall o r, ∀ x ∈ closedBall o r, ∀ v : Pos,
        (v:ℝ) ≤ width → ∀ t : S, (∀ a, ForcingJet J v (ball o R) {x}
          (fun y => kernelGraphDual N c basis a z y t) (‖t‖ * 2)) ∧
          ForcingJet J v (ball o R) {x} (fun y => graphRieszProjection N y t) (‖t‖ * 1) := by
  intro basis
  obtain ⟨R,hR,within,_,smooth,expand⟩ := exists_kernelGraph_transfer_window N c basis sub
  let U := ball o R
  have near₀ : ∀ᶠ q : X × X in 𝓝 (o,o), ∀ i, ‖kernelGraphDual N c basis i q.1 q.2‖ < 2 := by
    apply eventually_all.mpr
    intro i
    have op : IsOpen (U ×ˢ U) := isOpen_ball.prod isOpen_ball
    have live : (o,o) ∈ U ×ˢ U := ⟨mem_ball_self hR,mem_ball_self hR⟩
    have cen : ‖kernelGraphDual N c basis i o o‖ < 2 :=
      (freshRadial_dual_diagonal N c sub b i).trans_lt (by norm_num)
    exact ((smooth i).continuousOn.continuousAt (op.mem_nhds live)).norm.eventually (gt_mem_nhds cen)
  obtain ⟨δ,hδ,small⟩ := Metric.mem_nhds_iff.mp near₀
  let r := min (δ/2) (R/2)
  let K := closedBall o r
  have ki : K ⊆ U := closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR))
  have sat (z x : X) (hz : z ∈ K) (hx : x ∈ K) : (z,x) ∈ ball (o,o) δ := by
    have at₀ : K ⊆ ball o δ := closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ))
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (at₀ hz) (at₀ hx)
  refine ⟨r,lt_min (half_pos hδ) (half_pos hR),R,hR,min_le_right _ _,within,expand,?_⟩
  intro J
  obtain ⟨P,Q,hP,hQ,fee⟩ := exists_graph_coordinate_prices N c basis U isOpen_ball
    (within.trans sub) smooth K K ki ki (isCompact_closedBall _ _) (isCompact_closedBall _ _) J
  have pos : 0 < 1+P+Q := by positivity
  refine ⟨(1+P+Q)⁻¹,inv_pos.mpr pos,?_⟩
  intro z hz x hx v hv t
  have pay : (v:ℝ) * (1+P+Q) ≤ 1 := (le_div_iff₀ pos).mp (by rwa [one_div])
  have one : (v:ℝ) ≤ 1 := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ 1+P+Q) v.property.le).trans pay
  have cost := fee z hz x hx ⟨1,one_pos⟩ le_rfl t
  constructor
  · intro a
    apply shrinkJet (cost.1 a) (norm_nonneg _) (by norm_num) hP one
      ((mul_le_mul_of_nonneg_left (by linarith : P ≤ 1+P+Q) v.property.le).trans pay)
    exact ((kernelGraphDual N c basis a z x).le_opNorm t).trans
      ((mul_le_mul_of_nonneg_right (small (sat z x hz hx) a).le (norm_nonneg _)).trans_eq (mul_comm _ _))
  · apply shrinkJet cost.2 (norm_nonneg _) le_rfl hQ one
      ((mul_le_mul_of_nonneg_left (by linarith : Q ≤ 1+P+Q) v.property.le).trans pay)
    exact ((graphRieszProjection N x).le_opNorm t).trans
      ((mul_le_mul_of_nonneg_right (freshRadial_riesz_norm N (sub (within (ki hx)))) (norm_nonneg _)).trans_eq
        (mul_comm _ _))

#print axioms freshRadial_riesz_norm
#print axioms freshRadial_dual_diagonal
#print axioms freshRadial_dual_jet
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
