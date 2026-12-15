import CriticalEmbedding.Feedback.FreshRadialJetTable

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
set_option synthInstance.maxSize 1800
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

local notation "EndS" => (S →L[ℝ] S)

/-- The auxiliary inverse acts on the fixed ambient space S, not on a
late chosen kernel.  This is the original transfer on the frozen graph. -/
def freshRadial_ambient (z y : X) : EndS :=
  ContinuousLinearMap.id ℝ S + (graphMaterialProjection N y - graphMaterialProjection N z).comp
    ((c.inclusion z).comp c.coordinates)

theorem freshRadial_close_unit {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (U : E₀ →L[ℝ] E₀) (small : ‖U - ContinuousLinearMap.id ℝ E₀‖ ≤ 1/2) :
    U.IsInvertible := by
  have inj : Injective U := by
    apply (injective_iff_map_eq_zero U).mpr
    intro v hv
    have h := ((U - ContinuousLinearMap.id ℝ E₀).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right small (norm_nonneg v))
    change ‖U v - v‖ ≤ 1/2 * ‖v‖ at h
    rw [hv, zero_sub, norm_neg] at h
    exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v))
  have sur : Surjective U := (LinearMap.injective_iff_surjective (f:=U.toLinearMap)).mp inj
  exact ⟨(LinearEquiv.ofBijective U.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩

theorem freshRadial_inverse_early (J : ℕ) (P : ℝ) :
    ∃ A ≥ (0:ℝ), ∀ (b : Pos) (Ω U : Set X), IsOpen Ω → U ⊆ Ω →
      ∀ (T : X → EndS), ForcingJet J b Ω U T P →
      (∀ y ∈ Ω, ‖T y - ContinuousLinearMap.id ℝ S‖ ≤ 1/2) →
      ForcingJet J b Ω U (fun y => (T y).inverse) A := by
  let K := closedBall (ContinuousLinearMap.id ℝ S) (1/2:ℝ)
  have ck : IsCompact K := isCompact_closedBall _ _
  let inv := fun f : EndS => f.inverse
  have smooth (f : EndS) (hf : f ∈ K) : ContDiffAt ℝ ∞ inv f := by
    rw [show K = closedBall (ContinuousLinearMap.id ℝ S) (1/2:ℝ) from rfl,mem_closedBall,
      dist_eq_norm] at hf
    exact (freshRadial_close_unit f hf).contDiffAt_map_inverse
  obtain ⟨C₀,hn,outer⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => K)
    (fun _ => ck) (fun _ => inv) (fun _ f hf => smooth f hf) 0 J
  obtain ⟨fee,paid,buy⟩ := ForcingJet.exists_weighted_composition_price (n:=n) inv J C₀ P hn
  refine ⟨fee,paid,?_⟩
  intro b Ω U op sub T jet close
  have seen (y : X) (hy : y ∈ Ω) : T y ∈ K := by
    simpa only [K,mem_closedBall,dist_eq_norm] using close y hy
  apply buy b Ω U T op sub jet.smooth
    (fun y hy => (smooth _ (seen y hy)).comp_contDiffWithinAt _ (jet.smooth y hy))
    (fun l _ hl => jet.budget.2.2 l hl)
  intro y hy
  exact ⟨smooth _ (seen y (sub hy)),fun i hi => outer () i hi _ (seen y (sub hy))⟩

theorem freshRadial_ambient_bridge
    {z y : X} (hz : z ∈ c.domain) (hy : y ∈ c.domain) (dy : y ∈ N.domain)
    (co : ‖c.coordinates‖ ≤ 1) (incl : ‖c.inclusion z‖ ≤ 2)
    (close : ‖graphMaterialProjection N y - graphMaterialProjection N z‖ ≤ 1/4) :
    let T := freshRadial_ambient N c z y
    ‖T - ContinuousLinearMap.id ℝ S‖ ≤ 1/2 ∧
    (kernelGraphTransfer N c z y).IsInvertible ∧
    ∀ (basis : Module.Basis κ ℝ (N.row o).ker) (a : κ) (t : S),
      kernelGraphDual N c basis a z y t =
        basis.repr (c.coordinates (T.inverse (graphRieszProjection N y t))) a := by
  intro T
  let Δ := graphMaterialProjection N y - graphMaterialProjection N z
  let W := c.inclusion z
  have close₀ : ‖T - ContinuousLinearMap.id ℝ S‖ ≤ 1/2 := by
    have eq : T - ContinuousLinearMap.id ℝ S = Δ.comp (W.comp c.coordinates) :=
      add_sub_cancel_left _ _
    rw [eq]
    refine (Δ.opNorm_comp_le _).trans (le_trans (mul_le_mul close
      ((W.opNorm_comp_le _).trans (mul_le_mul incl co (norm_nonneg _) (by norm_num)))
      (norm_nonneg _) (by norm_num)) ?_)
    norm_num
  have close₁ : ‖kernelGraphTransfer N c z y - ContinuousLinearMap.id ℝ (N.row o).ker‖ ≤ 1/2 := by
    have eq : kernelGraphTransfer N c z y - ContinuousLinearMap.id ℝ (N.row o).ker =
        c.coordinates.comp (Δ.comp W) := by
      rw [← kernelGraphTransfer_diagonal N c z hz]
      apply ContinuousLinearMap.ext
      intro v
      simp only [kernelGraphTransfer,Δ,W,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply,map_sub]
    rw [eq]
    refine (c.coordinates.opNorm_comp_le _).trans (le_trans (mul_le_mul co
      ((Δ.opNorm_comp_le _).trans (mul_le_mul close incl (norm_nonneg _) (by norm_num)))
      (norm_nonneg _) zero_le_one) ?_)
    norm_num
  have inv := freshRadial_close_unit T close₀
  have unit := freshRadial_close_unit (kernelGraphTransfer N c z y) close₁
  refine ⟨close₀,unit,?_⟩
  intro basis a t
  let f := graphRieszProjection N y t
  let u := (kernelGraphTransfer N c z y).inverse (c.coordinates f)
  have onW (v : (N.row o).ker) : c.coordinates (W v)=v := by
    rw [show W = c.inclusion z from rfl,c.inclusion_eq z hz v,
      c.coordinates_eq z hz (c.fiberEquiv z hz v),(c.fiberEquiv z hz).symm_apply_apply]
  have fix : graphMaterialProjection N z (W u) = W u := by
    have ker : W u ∈ (N.row z).ker := by
      rw [show W = c.inclusion z from rfl,c.inclusion_eq z hz u]
      exact (c.fiberEquiv z hz u).property
    change W u - metricRowRightInverse _ _ (N.row z (W u)) = W u
    rw [show N.row z (W u) = 0 from ker,map_zero,sub_zero]
  have id : T (W u) = graphMaterialProjection N y (W u) := by
    change W u + (graphMaterialProjection N y (W (c.coordinates (W u))) -
      graphMaterialProjection N z (W (c.coordinates (W u)))) = _
    rw [onW,fix]; abel
  have expanded : graphMaterialProjection N y (W u)= f := by
    have eq : c.coordinates (graphMaterialProjection N y (W u)) = c.coordinates f :=
      unit.self_apply_inverse _
    let p : (N.row y).ker := ⟨_,N.kernelPart_mem dy (W u)⟩
    let q : (N.row y).ker := ⟨_,graphRieszProjection_mem N y dy t⟩
    have same := (c.coordinates_eq y hy p).symm.trans (eq.trans (c.coordinates_eq y hy q))
    exact congrArg Subtype.val ((c.fiberEquiv y hy).symm.injective same)
  have back : T.inverse f = W u :=
    (congrArg T.inverse (id.trans expanded).symm).trans (inv.inverse_apply_self _)
  change basis.repr u a = basis.repr (c.coordinates (T.inverse f)) a
  rw [back,onW]

private theorem freshRadial_ambient_post {z : X} (coord : ‖c.coordinates‖ ≤ 1)
    (inc : ‖c.inclusion z‖ ≤ 2) :
    ‖(c.inclusion z).comp c.coordinates‖ ≤ 2 :=
  ((c.inclusion z).opNorm_comp_le _).trans
    ((mul_le_mul inc coord (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))

theorem freshRadial_ambient_jet
    (P : ℝ) (pn : 0 ≤ P) (J : ℕ)
    (b : Pos) (Ω U : Set X) (op : IsOpen Ω) (sub : U ⊆ Ω)
    (z : X) (hz : z ∈ U)
    (co : ‖c.coordinates‖ ≤ 1) (inc : ‖c.inclusion z‖ ≤ 2)
    (jet : ForcingJet J b Ω U (graphMaterialProjection N) P) :
    ForcingJet J b Ω U (freshRadial_ambient N c z) (1+2*(P+P)) := by
  let factor := (c.inclusion z).comp c.coordinates
  let compose : EndS →L[ℝ] EndS := (ContinuousLinearMap.compL ℝ S S S).flip factor
  have cost : ‖compose‖ ≤ 2 := compose.opNorm_le_bound (by norm_num) (fun g => by
    change ‖g.comp factor‖ ≤ (2:ℝ)*‖g‖
    rw [mul_comm]
    exact (g.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (freshRadial_ambient_post N c co inc) (norm_nonneg _)))
  have center : ‖graphMaterialProjection N z‖ ≤ P := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      jet.budget.2.2 0 (Nat.zero_le _) z hz
  have delta := ForcingJet.sub op sub jet ((ForcingJet.const _).increase center)
  exact ForcingJet.add op sub ((ForcingJet.const (ContinuousLinearMap.id ℝ S)).increase ContinuousLinearMap.norm_id_le)
    ((ForcingJet.linear op sub compose delta).increase
      (mul_le_mul_of_nonneg_right cost (add_nonneg pn pn)))

theorem freshRadial_dual_early (J : ℕ) (P Q : ℝ) (pn : 0 ≤ P) (qn : 0 ≤ Q) :
    ∃ C₀ ≥ (0:ℝ), ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
      (N : NormalMeanChart S k F e σ) {o : X}
      (c : KernelAtlasChart N.row (N.row o).ker o)
      (basis : Module.Basis κ ℝ (N.row o).ker)
      (v : Pos) (Ω U : Set X), IsOpen Ω → U ⊆ Ω →
      Ω ⊆ c.domain → Ω ⊆ N.domain →
      ∀ z ∈ U, ‖c.coordinates‖ ≤ 1 → ‖c.inclusion z‖ ≤ 2 →
      (∀ a, ‖(basis.coord a).toContinuousLinearMap‖ ≤ 2) →
      (∀ y ∈ Ω, ‖graphMaterialProjection N y-graphMaterialProjection N z‖ ≤ 1/4) →
      ForcingJet J v Ω U (graphMaterialProjection N) P →
      ForcingJet J v Ω U (graphRieszProjection N) Q →
      (∀ y ∈ Ω, ∀ t : S, graphRieszProjection N y t =
        ∑ a, kernelGraphDual N c basis a z y t • nativeGraphRows N c basis z y a) ∧
      ∀ t : S, (∀ a, ForcingJet J v Ω U (fun y => kernelGraphDual N c basis a z y t) (‖t‖*C₀)) ∧
        ForcingJet J v Ω U (fun y => graphRieszProjection N y t) (‖t‖*Q) := by
  obtain ⟨C₁,hC,fee⟩ := freshRadial_inverse_early (S:=S) (n:=n) J (1+2*(P+P))
  refine ⟨2*((2:ℝ)^J*C₁*Q),by positivity,?_⟩
  intro F e σ N o c basis v Ω U op sub chart domain z hz co incl basisCap close gjet rjet
  let R := freshRadial_ambient N c z
  have eq y (hy : y ∈ Ω) :=
    freshRadial_ambient_bridge N c (κ:=κ) (chart (sub hz)) (chart hy) (domain hy) co incl (close y hy)
  have Rj : ForcingJet J v Ω U (fun y => (R y).inverse) C₁ :=
    fee v Ω U op sub R (freshRadial_ambient_jet N c P pn J v Ω U op sub z hz co incl gjet)
      (fun y hy => (eq y hy).1)
  refine ⟨fun y hy => kernelGraphDual_expands N c basis z y (chart hy) (domain hy) (eq y hy).2.1,?_⟩
  intro t
  let ev : EndS →L[ℝ] S := ContinuousLinearMap.apply ℝ S t
  have hd : ‖ev‖ ≤ ‖t‖ :=
    ev.opNorm_le_bound (norm_nonneg _) (fun g => (g.le_opNorm t).trans_eq (mul_comm _ _))
  have right : ForcingJet J v Ω U (fun y => graphRieszProjection N y t) (‖t‖*Q) :=
    (ForcingJet.linear op sub ev rjet).increase (mul_le_mul_of_nonneg_right hd qn)
  refine ⟨?_,right⟩
  intro a
  let operator := (basis.coord a).toContinuousLinearMap.comp c.coordinates
  have cost : ‖operator‖ ≤ 2 :=
    ((basis.coord a).toContinuousLinearMap.opNorm_comp_le _).trans
      ((mul_le_mul (basisCap a) co (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))
  have raw := ForcingJet.bilinear op sub (ContinuousLinearMap.id ℝ EndS)
    ContinuousLinearMap.norm_id_le Rj right
  refine ForcingJet.congr op sub ((ForcingJet.linear op sub operator raw).increase ?_)
    (fun y hy => (eq y hy).2.2 basis a t)
  exact (mul_le_mul_of_nonneg_right cost raw.budget.2.1).trans_eq (by ring)

theorem freshRadial_basis_cost (b : OrthonormalBasis κ ℝ (N.row o).ker)
    (inc : ‖c.inclusion o‖ ≤ 2) (a : κ) :
    ‖((freshRadial_basis N c b).coord a).toContinuousLinearMap‖ ≤ 2 := by
  let e₀ := c.fiberEquiv o c.center_mem
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have norm : ‖e₀ x‖ ≤ 2 * ‖x‖ := by
    have cost := ((c.inclusion o).le_opNorm x).trans (mul_le_mul_of_nonneg_right inc (norm_nonneg x))
    rw [c.inclusion_eq o c.center_mem x] at cost
    exact cost
  change ‖b.repr (e₀ x) a‖ ≤ (2:ℝ)*‖x‖
  rw [OrthonormalBasis.repr_apply_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.norm_eq_one,one_mul]
  exact norm

theorem freshRadial_close_projection
    (Ω : Set X) (inside : Ω ⊆ N.domain) (convex : Convex ℝ Ω)
    {J : ℕ} {b : Pos} {P : ℝ}
    (price : WeightedJetBound J b Ω (fderiv ℝ (graphMaterialProjection N)) P)
    (z : X) (hz : z ∈ Ω) (guard : ∀ y ∈ Ω, P * ‖y-z‖ ≤ 1/4) :
    ∀ y ∈ Ω, ‖graphMaterialProjection N y - graphMaterialProjection N z‖ ≤ 1/4 := by
  have cost : ∀ y ∈ Ω, ‖fderiv ℝ (graphMaterialProjection N) y‖ ≤ P := by
    intro y hy
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using price.2 0 (Nat.zero_le _) y hy
  intro y hy
  have reg (x : X) (hx : x ∈ Ω) : DifferentiableAt ℝ (graphMaterialProjection N) x :=
    ((nativeKernelProjector_smooth N).contDiffAt
      (N.openDomain.mem_nhds (inside hx))).differentiableAt (by simp)
  exact (convex.norm_image_sub_le_of_norm_fderiv_le reg cost hz hy).trans (guard y hy)


/-- The frozen-inclusion transfer is first undone in the ambient space,
then projected back to the old graph, and only then projected to the
new kernel. Omitting the middle JQ does not preserve the coordinates. -/
theorem freshRadial_frame_formula (dom : c.domain ⊆ N.domain)
    (co : ‖c.coordinates‖ ≤ 1) (inc : ‖c.inclusion o‖ ≤ 2)
    {z : X} (hz : z ∈ c.domain)
    (small : ‖graphMaterialProjection N z - graphMaterialProjection N o‖ ≤ 1/4)
    (u : (N.row o).ker) :
    let T := freshRadial_ambient N c o z
    let JQ := (c.inclusion o).comp c.coordinates
    c.inclusion z u = graphMaterialProjection N z (JQ (T.inverse (c.inclusion o u))) := by
  intro T JQ
  let v := T.inverse (c.inclusion o u)
  have center := c.center_mem
  have coords (w : (N.row o).ker) : c.coordinates (c.inclusion o w) = w := by
    rw [c.inclusion_eq o center, c.coordinates_eq o center,ContinuousLinearEquiv.symm_apply_apply]
  have fix : graphMaterialProjection N o (JQ v)=JQ v := by
    have ker : N.row o (JQ v)=0 := by
      rw [show JQ v = _ from c.inclusion_eq o center (c.coordinates v)]
      exact (c.fiberEquiv o center (c.coordinates v)).property
    change JQ v - metricRowRightInverse (N.metric o) (N.row o) (N.row o (JQ v))=JQ v
    rw [ker,map_zero,sub_zero]
  have nearby := (freshRadial_ambient_bridge N c (κ:=Fin 1) center hz (dom hz) co inc small).1
  have yes : T v = c.inclusion o u := (freshRadial_close_unit T nearby).self_apply_inverse _
  have key := congrArg c.coordinates yes
  change c.coordinates (v+(graphMaterialProjection N z (JQ v) -
    graphMaterialProjection N o (JQ v))) = c.coordinates (c.inclusion o u) at key
  rw [fix,map_add,map_sub,coords,show c.coordinates (JQ v)=c.coordinates v from coords _] at key
  let w : (N.row z).ker := ⟨_,N.kernelPart_mem (dom hz) (JQ v)⟩
  have eq : (c.fiberEquiv z hz).symm w = u := by
    rw [←c.coordinates_eq z hz w]
    exact (show c.coordinates (w:S) = c.coordinates v +
      (c.coordinates (graphMaterialProjection N z (JQ v)) - c.coordinates v) by
      change c.coordinates (graphMaterialProjection N z (JQ v)) = _
      abel).trans key
  rw [c.inclusion_eq z hz]
  exact congrArg Subtype.val ((c.fiberEquiv z hz).symm.injective
    ((c.fiberEquiv z hz).symm_apply_apply u |>.trans eq.symm))

theorem freshRadial_moving_input (J : ℕ) (P A : ℝ) (pn : 0 ≤ P) (an : 0 ≤ A) :
    ∃ C₀ ≥ (0:ℝ), ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
      (N : NormalMeanChart S k F e σ) {o : X}
      (c : KernelAtlasChart N.row (N.row o).ker o), c.domain ⊆ N.domain →
      ‖c.coordinates‖ ≤ 1 → ‖c.inclusion o‖ ≤ 2 →
      ∀ (v : Pos) (Ω U : Set X), IsOpen Ω → U ⊆ Ω → Ω ⊆ c.domain → o ∈ U →
      (∀ z ∈ Ω, ‖graphMaterialProjection N z-graphMaterialProjection N o‖ ≤ 1/4) →
      ForcingJet J v Ω U (graphMaterialProjection N) P →
      ∀ u : (N.row o).ker, ‖c.inclusion o u‖ ≤ A →
      ForcingJet J v Ω U (fun z => c.inclusion z u) C₀ := by
  obtain ⟨K,kn,price⟩ := freshRadial_inverse_early (n:=n) (S:=S) J (1+2*(P+P))
  refine ⟨2^J*P*(2*(A*K)),by positivity,?_⟩
  intro F e σ N o c dom co inc v Ω U op sub inside mark close jet u bound
  let JQ := (c.inclusion o).comp c.coordinates
  let ev : EndS →L[ℝ] S := ContinuousLinearMap.apply ℝ S (c.inclusion o u)
  have he : ‖ev‖ ≤ A := ev.opNorm_le_bound an (fun g =>
    (g.le_opNorm _).trans ((mul_le_mul_of_nonneg_left bound (norm_nonneg g)).trans_eq (mul_comm _ _)))
  have hQ : ‖JQ‖ ≤ 2 := freshRadial_ambient_post N c co inc
  have iv := price v Ω U op sub (freshRadial_ambient N c o)
    (freshRadial_ambient_jet N c P pn J v Ω U op sub o mark co inc jet)
    (fun z hz => (freshRadial_ambient_bridge N c (κ:=Fin 1) c.center_mem (inside hz)
      (dom (inside hz)) co inc (close z hz)).1)
  have back := (ForcingJet.linear op sub ev iv).increase (mul_le_mul_of_nonneg_right he kn)
  have step := (ForcingJet.linear op sub JQ back).increase
    (mul_le_mul_of_nonneg_right hQ (mul_nonneg an kn))
  exact ForcingJet.congr op sub (ForcingJet.bilinear op sub (ContinuousLinearMap.id ℝ EndS)
    ContinuousLinearMap.norm_id_le jet step)
    (fun z hz => freshRadial_frame_formula N c dom co inc (inside hz) (close z hz) u)

#print axioms freshRadial_ambient_bridge
#print axioms freshRadial_dual_early
#print axioms freshRadial_basis_cost
#print axioms freshRadial_close_projection
#print axioms freshRadial_moving_input
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
