import CriticalEmbedding.Feedback.FreshRadialLiveInput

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
set_option maxHeartbeats 4750000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "M₀" => CriticalEmbedding.E k
local notation "ColX" => Fin n → MvPolynomial (Fin n) ℂ
open Metric

open scoped MatrixOrder Matrix.Norms.Elementwise ComplexConjugate NNReal
open PhysicalSiteSampling OrdinaryRecursionMaterial
namespace FreshRadialWindow
local notation "unitJet" => (⟨1,one_pos⟩ : Pos)
local notation "SX" => (X →L[ℝ] X)
local notation "JX" => (X × SX)
local notation "JY" => (JX →L[ℝ] Y)

section JetReader
variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (μ : ℝ)
  (G : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
  (frame : CriticalEmbedding.E n → CriticalEmbedding.E k →L[ℝ] CriticalEmbedding.E (criticalDim n))
  (strength : CriticalEmbedding.E n → CriticalEmbedding.E k →L[ℝ] CriticalEmbedding.E k)

private theorem affine_jet (x v : X) (L : SX) :
    fderiv ℝ (fun u : X => v + L (u-x)) x = L := by
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
    ((L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add v).fderiv

private def affine_value (x : X) (r : JX) :=
  reconstructedPosition j μ G (fun u => r.1 + r.2 (u-x)) frame strength x

private theorem affine_lin (x : X) (a b : ℝ) (r t : JX) :
    affine_value j μ G frame strength x (a • r + b • t) =
      a • affine_value j μ G frame strength x r + b • affine_value j μ G frame strength x t := by
  let s := a • r + b • t
  let V (p : JX) (z : X) := p.1 + p.2 (z-x)
  let DG₀ := fderiv ℝ G x
  let H := fderiv ℝ (fderiv ℝ G) x
  let Q (p : JX) (u v : X) := inner ℝ (p.2 u) v + inner ℝ (p.2 v) u -
      2 * inner ℝ ((DG₀.adjoint.comp DG₀).inverse (DG₀.adjoint (H u v))) p.1
  have val (p : JX) : V p x = p.1 := by simp [V]
  have frm (p : JX) (u v : X) : packetLeviCivitaForm G (V p) x u v = Q p u v := by
    change inner ℝ (fderiv ℝ (V p) x u) v + inner ℝ (fderiv ℝ (V p) x v) u -
      2 * inner ℝ ((DG₀.adjoint.comp DG₀).inverse (DG₀.adjoint (H u v))) (V p x) = _
    rw [val,show fderiv ℝ (V p) x = p.2 from affine_jet x p.1 p.2] <;> rfl
  have form : packetLeviCivitaForm G (V s) x =
      a • packetLeviCivitaForm G (V r) x + b • packetLeviCivitaForm G (V t) x := by
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    change packetLeviCivitaForm G (V s) x u v =
      a * packetLeviCivitaForm G (V r) x u v + b * packetLeviCivitaForm G (V t) x u v
    rw [frm,frm,frm]
    simp only [Q,show s.1 = a • r.1 + b • t.1 from rfl,
      show s.2 = a • r.2 + b • t.2 from rfl,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  have stress : homogeneousStress j G (V s) x =
      a • homogeneousStress j G (V r) x + b • homogeneousStress j G (V t) x := by
    simp only [homogeneousStress,form,map_add,map_smul]
    module
  let L := freeGramRightInverse (fderiv ℝ G x)
  let R := normalSynthesisMap j μ G frame strength x
  let read := fun p : JX => L (μ • V p x) + R (homogeneousStress j G (V p) x)
  change read s = a • read r + b • read t
  dsimp only [read]
  rw [stress,val,val,val,show s.1 = a • r.1 + b • t.1 from rfl]
  simp only [map_add,map_smul]
  module

/-- Tangential and normal reconstruction at a fixed point, as a continuous
linear map of the actual affine jet, with no choice of auxiliary frame. -/
def affine_read (x : X) : JY :=
  LinearMap.toContinuousLinearMap {
    toFun := affine_value j μ G frame strength x
    map_add' := by
      intro r t
      simpa only [one_smul] using affine_lin j μ G frame strength x 1 1 r t
    map_smul' := by
      intro a r
      have sum : a • r + (0:ℝ) • r = a • r := by
        apply Prod.ext
        · change a • r.1 + (0:ℝ) • r.1 = a • r.1
          rw [zero_smul,add_zero]
        · apply ContinuousLinearMap.ext
          intro u
          change a • r.2 u + (0:ℝ) • r.2 u = a • r.2 u
          rw [zero_smul,add_zero]
      simpa only [sum,zero_smul,add_zero,RingHom.id_apply] using
        affine_lin j μ G frame strength x a 0 r r }

/-- Smoothness is purchased from the already existing ambient-row inverse
at width one with zero phase and an affine test input. -/
theorem affine_read_smooth {α : ℝ} {Ω : Set X} (op : IsOpen Ω)
    (source : PhysicalShapeRowSource μ α G frame strength Ω)
    (imm : ∀ x∈Ω, Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame Ω) (hs : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ x∈Ω, ∀ v : M₀, frame x (strength x v) ∈
      (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ) :
    ContDiffOn ℝ ∞ (affine_read j μ G frame strength) Ω := by
  apply contDiffOn_clm_apply.mpr
  intro v
  let A := fun p : X × X => v.1 + v.2 p.2
  let U := (fun p : X × X => p.1 + (1:ℝ) • p.2) ⁻¹' Ω
  have ou : IsOpen U := op.preimage (continuous_fst.add (continuous_snd.const_smul (1:ℝ)))
  have price := primaryReconstructedAmplitudes_contDiffOn j μ α G frame strength op source imm hf hs
    normal (fun u : X => u) (fun _ => 1) (fun _ => 0) A (fun _ => 0) ou
    contDiffOn_fst contDiffOn_const contDiffOn_const
    (contDiffOn_const.add (v.2.contDiff.comp_contDiffOn contDiffOn_snd))
    contDiffOn_const (fun _ h => h)
  have app : MapsTo (fun x : X => (x, (0:X))) Ω U :=
    fun _ h => by simpa [U] using h
  have F : fderiv ℝ (fun y : X => v.1 + v.2 y) 0 = v.2 :=
    (v.2.hasFDerivAt.const_add v.1).fderiv
  apply (price.fst.comp (contDiffOn_id.prodMk contDiffOn_const) app).congr
  intro x _
  change affine_value j μ G frame strength x v =
    (primaryReconstructedAmplitudes j μ G frame strength 0
      (fun y : X => v.1 + v.2 y) (fun _ => 0) x 1 0).1
  simp [primaryReconstructedAmplitudes,affine_value,F]

end JetReader

/-- Uniform pullback of material jet prices to the true positive-width
observer. Only ‖d‖≤1 is needed; the observer need not be injective. -/
theorem unit_pull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω K : Set X} (op : IsOpen Ω) (inside : K ⊆ Ω)
    {J : ℕ} {f : X → V} {B : ℝ} (fee : ForcingJet J unitJet Ω K f B)
    (z : X) {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (y : X) (hy : z + d • y ∈ K) :
    ForcingJet J unitJet ((fun u : X => z + d • u) ⁻¹' Ω) {y} (fun u => f (z + d • u)) B := by
  let L := d • ContinuousLinearMap.id ℝ X
  have small : ‖L‖ ≤ 1 := by
    rw [show L = d • ContinuousLinearMap.id ℝ X from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd.1]
    exact (mul_le_of_le_one_right hd.1 ContinuousLinearMap.norm_id_le).trans hd.2
  let O := (fun u : X => z + u) ⁻¹' Ω
  let g := fun u : X => f (z + u)
  have ou : IsOpen O := op.preimage (continuous_const.add continuous_id)
  have ov : IsOpen (L ⁻¹' O) := ou.preimage L.continuous
  have reg : ContDiffOn ℝ ∞ g O :=
    fee.smooth.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have here : L y ∈ O := inside hy
  have h := reg.comp_continuousLinearMap L
  refine ⟨h,h.of_le (by simp),fee.budget.2.1,?_⟩
  intro k hk x hx
  have e : x = y := mem_singleton_iff.mp hx
  subst x
  have eq := L.iteratedFDerivWithin_comp_right reg ou.uniqueDiffOn ov.uniqueDiffOn here (i:=k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen k ov (show y ∈ L ⁻¹' O from here),
      iteratedFDerivWithin_of_isOpen k ou here] at eq
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k (g ∘ L) y‖ ≤ _
  rw [eq,one_pow,one_mul]
  have bound := (iteratedFDeriv ℝ k g (L y)).norm_compContinuousLinearMap_le (fun _ : Fin k => L)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at bound
  apply (bound.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) small))).trans
  change ‖iteratedFDeriv ℝ k (fun u : X => f (z + u)) (L y)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left]
  have pre := fee.budget.2.2 k hk _ hy
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k f (z + d • y)‖ ≤ B at pre
  rw [one_pow,one_mul] at pre
  exact pre

def signed_jet (ξ : StrongDual ℝ X) (a d : ℝ) (A B : X → X) (y : X) : JX :=
  (d^2 • A y,d • fderiv ℝ A y + a • ξ.smulRight (B y))

def damp (A : X → X) (y : X) : X := GaussianPrimary.envelope y • A y

private theorem signed_exact (ξ : StrongDual ℝ X) (a d : ℝ) (A B : X → X)
    (sa : ContDiff ℝ ∞ A) (y : X) :
    signed_jet ξ a d (damp A) (damp B) y =
      GaussianPrimary.envelope y • ((d^2 • A y,
        d • (fderiv ℝ A y - (innerSL ℝ y).smulRight (A y)) + a • ξ.smulRight (B y)) : JX) := by
  have der (u : X) : fderiv ℝ (damp A) y u =
      GaussianPrimary.envelope y • (fderiv ℝ A y u - inner ℝ y u • A y) := by
    unfold damp
    rw [fderiv_fun_smul (GaussianPrimary.envelope_smooth.differentiable (by simp) y)
      (sa.differentiable (by simp) y)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,GaussianPrimary.envelope_derivative]
    module
  apply Prod.ext
  · exact smul_comm (d^2) (GaussianPrimary.envelope y) (A y)
  · apply ContinuousLinearMap.ext
    intro u
    change (d • fderiv ℝ (damp A) y + a • ξ.smulRight (damp B y)) u =
      (GaussianPrimary.envelope y •
        (d • (fderiv ℝ A y - (innerSL ℝ y).smulRight (A y)) + a • ξ.smulRight (B y))) u
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smulRight_apply,der,innerSL_apply_apply]
    unfold damp
    module

theorem signed_read (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (frame : X → M₀ →L[ℝ] Y) (strength : X → M₀ →L[ℝ] M₀)
    (ξ : StrongDual ℝ X) (z : X) (d : ℝ) (A B : X → X)
    (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (y : X) :
    let V := primaryReconstructedAmplitudes j μ G frame strength ξ A B z d y
    let R := affine_read j μ G frame strength (z + d • y)
    GaussianPrimary.envelope y • V.1 =
      R (signed_jet ξ (-1) d (damp A) (damp B) y) ∧
    GaussianPrimary.envelope y • V.2 =
      R (signed_jet ξ 1 d (damp B) (damp A) y) := by
  intro V R
  have minus (T U : SX) : T + (-1:ℝ) • U = T - U := by
    apply ContinuousLinearMap.ext
    intro u
    change T u + (-1:ℝ) • U u = T u - U u
    simp [sub_eq_add_neg]
  have plus (T : SX) : (1:ℝ) • T = T := by
    apply ContinuousLinearMap.ext
    intro u
    exact one_smul ℝ (T u)
  rw [signed_exact ξ (-1) d A B sa,signed_exact ξ 1 d B A sb,map_smul,map_smul,
    minus,plus]
  exact ⟨rfl,rfl⟩

private theorem jet_restrict {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {U : Set X} {y : X} {g : X → V} {rawCost : ℝ}
    (h : ForcingJet J unitJet univ {y} g rawCost) : ForcingJet J unitJet U {y} g rawCost :=
  ⟨h.smooth.mono (subset_univ _),(h.smooth.mono (subset_univ _)).of_le (by simp),
    h.budget.2⟩

theorem signed_jet_price {J : ℕ} {A B : X → X} {y : X} {a d C rawCost : ℝ} {ξ : StrongDual ℝ X}
    (ha : |a| ≤ 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hz : ‖ContinuousLinearMap.smulRightL ℝ X X ξ‖ ≤ C)
    (ap : ForcingJet (J+1) unitJet univ {y} A rawCost)
    (bp : ForcingJet (J+1) unitJet univ {y} B rawCost) :
    ForcingJet J unitJet univ {y} (signed_jet ξ a d A B) ((2+C)*rawCost) := by
  have da : ForcingJet J unitJet univ {y} (fderiv ℝ A) rawCost := by
    apply ForcingJet.derivative isOpen_univ ap.smooth ap.budget.2.1
    intro k hk x hx
    have cost := ap.budget.2.2 (k+1) (Nat.succ_le_succ hk) x hx
    change (1:ℝ)^k * ‖iteratedFDeriv ℝ (k+1) A x‖ ≤ rawCost
    change (1:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1) A x‖ ≤ rawCost at cost
    simpa only [one_pow,one_mul] using cost
  have aa : ForcingJet J unitJet univ {y} A rawCost :=
    ⟨ap.smooth,ap.smooth.of_le (by simp),ap.budget.2.1,fun k hk => ap.budget.2.2 k (by omega)⟩
  have bb : ForcingJet J unitJet univ {y} B rawCost :=
    ⟨bp.smooth,bp.smooth.of_le (by simp),bp.budget.2.1,fun k hk => bp.budget.2.2 k (by omega)⟩
  have hp := aa.budget.2.1
  have hc : 0 ≤ C := le_trans (norm_nonneg (ContinuousLinearMap.smulRightL ℝ X X ξ)) hz
  have sq : |d^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ hd.1 hd.2
  have s := (ForcingJet.scale isOpen_univ (subset_univ _) (d^2) aa).increase
    (mul_le_of_le_one_left hp sq)
  have t := (ForcingJet.scale isOpen_univ (subset_univ _) d da).increase
    (mul_le_of_le_one_left hp (by rw [abs_of_nonneg hd.1]; exact hd.2))
  have v := (ForcingJet.linear isOpen_univ (subset_univ _) (ContinuousLinearMap.smulRightL ℝ X X ξ) bb).increase
    (mul_le_mul_of_nonneg_right hz hp)
  have w := (ForcingJet.scale isOpen_univ (subset_univ _) a v).increase
    (mul_le_of_le_one_left (mul_nonneg hc hp) ha)
  have sum := ForcingJet.add isOpen_univ (subset_univ _) t w
  have l := (ForcingJet.linear isOpen_univ (subset_univ _) (ContinuousLinearMap.inl ℝ X SX) s).increase
    (mul_le_of_le_one_left hp ((ContinuousLinearMap.inl ℝ X SX).opNorm_le_bound zero_le_one
      (fun x => by change ‖(x,(0:SX))‖ ≤ (1:ℝ)*‖x‖; simp [Prod.norm_def])))
  have r := (ForcingJet.linear isOpen_univ (subset_univ _) (ContinuousLinearMap.inr ℝ X SX) sum).increase
    (mul_le_of_le_one_left sum.budget.2.1 ((ContinuousLinearMap.inr ℝ X SX).opNorm_le_bound zero_le_one
      (fun x => by change ‖((0:X),x)‖ ≤ (1:ℝ)*‖x‖; simp [Prod.norm_def])))
  refine (ForcingJet.congr isOpen_univ (subset_univ _) (ForcingJet.add isOpen_univ (subset_univ _) l r)
    ?_).increase (le_of_eq (by ring))
  intro u _
  change (d^2 • A u, d • fderiv ℝ A u + a • ξ.smulRight (B u)) = ((d^2 • A u, (0:SX)) : JX) + (0, d • fderiv ℝ A u + a • ξ.smulRight (B u))
  apply Prod.ext
  · exact (add_zero _).symm
  · exact (zero_add _).symm


/-- Once-reconstructed estimate, on the preimage of the same geometric
domain. All capacity constants refer to compact sets, not a mesh. -/
theorem signed_profile_price {J : ℕ} {Ω K : Set X} (op : IsOpen Ω)
    (inside : K ⊆ Ω) {R : X → JY} {C F rawCost d t : ℝ}
    (rp : ForcingJet J unitJet Ω K R C)
    {z y : X} (hd : d ∈ Icc (0:ℝ) 1) (hy : z + d • y ∈ K)
    {ξ : StrongDual ℝ X} (hz : ‖ContinuousLinearMap.smulRightL ℝ X X ξ‖ ≤ F)
    {A B : X → X}
    (ap : ForcingJet (J+1) unitJet univ {y} A rawCost)
    (bp : ForcingJet (J+1) unitJet univ {y} B rawCost)
    (ht : |t| ≤ 1) :
    ForcingJet J unitJet ((fun u : X => z + d • u) ⁻¹' Ω) {y}
      (fun u => R (z + d • u) (signed_jet ξ t d A B u))
      (2^J*C*((2+F)*rawCost)) := by
  let U := (fun u : X => z + d • u) ⁻¹' Ω
  have ou : IsOpen U := op.preimage (continuous_const.add (continuous_id.const_smul d))
  have sub : ({y} : Set X) ⊆ U := singleton_subset_iff.mpr (inside hy)
  have read := unit_pull op inside rp z hd y hy
  have input := signed_jet_price ht hd hz ap bp
  have paired : ForcingJet J unitJet U {y}
      (fun u => R (z + d • u) (signed_jet ξ t d A B u)) (2^J*C*((2+F)*rawCost)) :=
    ForcingJet.bilinear (V:=JY) (P:=JX) (Q:=Y) ou sub
      (ContinuousLinearMap.id ℝ JY) ContinuousLinearMap.norm_id_le read (jet_restrict input)
  exact paired

end FreshRadialWindow
#print axioms FreshRadialWindow.affine_read_smooth
#print axioms FreshRadialWindow.signed_read
#print axioms FreshRadialWindow.signed_profile_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
