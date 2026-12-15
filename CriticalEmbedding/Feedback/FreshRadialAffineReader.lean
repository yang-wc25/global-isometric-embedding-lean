import CriticalEmbedding.Feedback.FreshRadialLiveReader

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

local notation "en" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "eo" => EuclideanSpace.basisFun (Fin (criticalDim n)) ℝ
variable {τ : Type*} [Fintype τ]

def freshScale (w : ℝ) : JX →L[ℝ] JX :=
  ((w^2) • ContinuousLinearMap.fst ℝ X SX).prod (ContinuousLinearMap.snd ℝ X SX)

section Plate

variable (basis : Module.Basis τ ℝ S)
variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (μ : ℝ)
  (G : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
  (frame : CriticalEmbedding.E n → CriticalEmbedding.E k →L[ℝ] CriticalEmbedding.E (criticalDim n))
  (strength : CriticalEmbedding.E n → CriticalEmbedding.E k →L[ℝ] CriticalEmbedding.E k)

/-- Translate the affine test, erasing only the constant connection term.
The derivative at the test point is the entire prescribed first jet. -/
private theorem linear_part (x : X) (V : SX) :
    homogeneousStress j G (fun t => V (t-x)) x =
      homogeneousStress j (fun _ => (0:Y)) V 0 := by
  have frm : packetLeviCivitaForm G (fun t => V (t-x)) x =
      packetLeviCivitaForm (fun _ => (0:Y)) V 0 := by
    have drv : fderiv ℝ (fun t => V (t-x)) x = V := by
      simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
        (V.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).fderiv
    let g₀ := fun _ : X => (0:Y)
    let Γ := fun (F : X → Y) (z u v : X) =>
      let A := fderiv ℝ F z
      (A.adjoint.comp A).inverse (A.adjoint (fderiv ℝ (fderiv ℝ F) z u v))
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    let dv := fderiv ℝ (fun t => V (t-x)) x
    change inner ℝ (dv u) v + inner ℝ (dv v) u - 2 * inner ℝ (Γ G x u v) (V (x-x)) =
      inner ℝ (fderiv ℝ V 0 u) v + inner ℝ (fderiv ℝ V 0 v) u -
        2 * inner ℝ (Γ g₀ 0 u v) (V 0)
    dsimp only [dv]
    rw [drv,V.hasFDerivAt.fderiv,sub_self,map_zero,inner_zero_right,inner_zero_right]
  rw [homogeneousStress,homogeneousStress,frm]

/-- Coordinate identity at nonzero width. An unscaled zeroth-order
connection coefficient is never needed, only its paid w² multiple.
No scale is charged to the true derivative of the affine test. -/
theorem affine_read_registered (x : X) (w : ℝ) (r : JX) (a : Fin (criticalDim n)) :
    (affine_read j μ G frame strength x (freshScale w r)) a =
      (∑ i, (r.1 i) * (w^2 *
        (homogeneousStress j G (fun _ => en i) x
            (nativeAmbientRows basis j μ G frame strength x a) +
          tangentialReceiver μ G x a i))) +
      homogeneousStress j (fun _ => (0:Y)) r.2 0
        (nativeAmbientRows basis j μ G frame strength x a) := by
  let A := affine_read j μ G frame strength x
  let read := normalSynthesisMap j μ G frame strength x
  have add {q : JX} : A q a =
      freeGramRightInverse (fderiv ℝ G x) (μ • q.1) a +
        homogeneousStress j G (fun t => q.1 + q.2 (t-x)) x
          (nativeAmbientRows basis j μ G frame strength x a) := by
    let V := fun t => q.1 + q.2 (t-x)
    let B := homogeneousStress j G V x
    let L := freeGramRightInverse (fderiv ℝ G x)
    change L (μ • V x) a + read B a = L (μ • q.1) a + B (ambientStressRow basis read a)
    rw [ambientStressRow_read,show V x = q.1 from by simp [V]]
  have const (i : Fin n) : A (en i,0) a =
      homogeneousStress j G (fun _ => en i) x
        (nativeAmbientRows basis j μ G frame strength x a) +
      tangentialReceiver μ G x a i := by
    rw [add]
    simp only [ContinuousLinearMap.zero_apply, add_zero, tangentialReceiver]
    exact add_comm _ _
  have deriv : A (0,r.2) a =
      homogeneousStress j (fun _ => (0:Y)) r.2 0
        (nativeAmbientRows basis j μ G frame strength x a) := by
    rw [add]
    simp only [smul_zero,map_zero,show (0:Y) a = 0 from rfl,zero_add]
    rw [linear_part]
  have decomp : freshScale w r =
      (∑ i, (r.1 i) • (w^2 • ((en i, (0:SX)) : JX))) + (0,r.2) := by
    have sum : ∑ i, r.1 i • en i = r.1 := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr r.1
    rw [show (∑ i, r.1 i • (w^2 • ((en i, (0:SX)) : JX))) =
        (w^2) • ∑ i, r.1 i • ((en i, (0:SX)) : JX) from by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _]
    have inc := congrArg (ContinuousLinearMap.inl ℝ X SX) sum
    rw [map_sum] at inc
    simp only [map_smul] at inc
    change (∑ i, r.1 i • ((en i, (0:SX)) : JX)) = (r.1,0) at inc
    rw [inc]
    change (w^2 • r.1,r.2) = ((w^2 • r.1,w^2 • (0:SX)) : JX) + (0,r.2)
    have vanish : w^2 • (0:SX) = 0 := by
      refine ContinuousLinearMap.ext fun t => ?_
      change w^2 • (0:X) = 0
      exact smul_zero _
    rw [vanish]
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  change A (freshScale w r) a = _
  rw [decomp,map_add,map_sum]
  let πa : Y →L[ℝ] ℝ := EuclideanSpace.proj a
  change πa (∑ i, A (r.1 i • (w^2 • ((en i,(0:SX)) : JX)))) + A (0,r.2) a = _
  rw [deriv,map_sum]
  apply congrArg (fun t => t + homogeneousStress j (fun _ => (0:Y)) r.2 0
    (nativeAmbientRows basis j μ G frame strength x a))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul A,map_smul A,map_smul πa,map_smul πa]
  change r.1 i * (w^2 * A (en i,0) a) = _
  rw [const]

section JetSynthesis
private abbrev affineMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev affineMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev affineMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] affineMapNorm affineMapSeminorm affineMapSpace

private abbrev affineMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev affineMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := affineMapNorm A B
  infer_instance

attribute [local instance 2300] affineMapOpNorm affineMapTopology


/-- Uniform operator synthesis from a finite list of basis readings. -/
private theorem synthesize_rows {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (J : ℕ) (whole : A → ℝ) :
    ∃ C ≥ (0:ℝ), ∀ (w : Pos) (Ω U : Set X), IsOpen Ω → U ⊆ Ω →
      ∀ R : X → A →L[ℝ] B, (∀ r, ForcingJet J w Ω U (fun x => R x r) (whole r)) →
        ForcingJet J w Ω U R C := by
  classical
  let b := Module.finBasis ℝ A
  let embed := fun i => ContinuousLinearMap.smulRightL ℝ A B (b.coord i).toContinuousLinearMap
  let fee := fun i => ‖embed i‖ * whole (b i)
  refine ⟨max 0 (∑ i,fee i),le_max_left _ _,?_⟩
  intro w Ω U op sub R pay
  have each := fun i => ForcingJet.linear (V:=B) (P:=A →L[ℝ] B) op sub (embed i) (pay (b i))
  have all := ForcingJet.sum (V:=A →L[ℝ] B) op sub Finset.univ
    (fun i x => embed i (R x (b i))) fee (fun i _ => each i)
  refine ForcingJet.increase (ForcingJet.congr op sub all ?_) (le_max_right _ _)
  intro x _
  refine ContinuousLinearMap.ext fun r => ?_
  rw [ContinuousLinearMap.sum_apply]
  change R x r = ∑ i, (b.repr r i) • R x (b i)
  simpa only [map_sum,map_smul] using congrArg (R x) (b.sum_repr r).symm

end JetSynthesis

/-- Synthesize the affine operator from the very same finitely many
registered receiver readings; in particular w is chosen AFTER the bill. -/
theorem affine_read_early {J : ℕ} {M : ℝ} (pos : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ (μ : ℝ) (G : X → Y)
      (frame : X → M₀ →L[ℝ] Y) (strength : X → M₀ →L[ℝ] M₀)
      (w : Pos) (Ω U : Set X), IsOpen Ω → U ⊆ Ω →
      (∀ a, ForcingJet J w Ω U (fun x => nativeAmbientRows basis j μ G frame strength x a) M) →
      (∀ a i, ForcingJet J w Ω U (fun x => (w:ℝ)^2 *
        (homogeneousStress j G (fun _ => en i) x
          (nativeAmbientRows basis j μ G frame strength x a) +
         tangentialReceiver μ G x a i)) M) →
      ForcingJet J w Ω U (fun x =>
        (affine_read j μ G frame strength x).comp (freshScale w)) C := by
  let axis (a : Fin (criticalDim n)) := (ContinuousLinearMap.id ℝ ℝ).smulRight (eo a)
  let stress (r : JX) := homogeneousStress j (fun _ => (0:Y)) r.2 0
  let component (r : JX) := (∑ i, |r.1 i| * M) + ‖stress r‖ * M
  let whole (r : JX) := ∑ a, ‖axis a‖ * component r
  obtain ⟨C,cn,synth⟩ := synthesize_rows (n:=n) (B:=Y) J whole
  refine ⟨C,cn,?_⟩
  intro μ G frame strength w Ω U op sub rows bodies
  let R := fun x => (affine_read j μ G frame strength x).comp (freshScale w)
  have coord (a : Fin (criticalDim n)) (r : JX) :
      ForcingJet J w Ω U (fun x => R x r a) (component r) := by
    have values := ForcingJet.sum op sub Finset.univ _
      (fun i => |r.1 i| * M)
      (fun i _ => ForcingJet.scale op sub (r.1 i) (bodies a i))
    have offset := ForcingJet.linear op sub (stress r) (rows a)
    exact ForcingJet.congr op sub (ForcingJet.add op sub values offset)
      (fun x _ => affine_read_registered basis j μ G frame strength x w r a)
  have value (r : JX) : ForcingJet J w Ω U (fun x => R x r) (whole r) := by
    have each := fun a => ForcingJet.linear op sub (axis a) (coord a r)
    apply ForcingJet.congr op sub (ForcingJet.sum op sub Finset.univ _
      (fun a => ‖axis a‖ * component r) (fun a _ => each a))
    intro x _
    exact ((EuclideanSpace.basisFun (Fin (criticalDim n)) ℝ).sum_repr (R x r)).symm
  exact synth w Ω U op sub R value

end Plate
theorem width_pull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω K : Set X} (op : IsOpen Ω) (inside : K ⊆ Ω)
    {J : ℕ} {f : X → V} {B : ℝ} {w : Pos} (fee : ForcingJet J w Ω K f B)
    (z : X) {d : ℝ} (hd : d ∈ Icc (0:ℝ) w) (y : X) (hy : z + d • y ∈ K) :
    ForcingJet J unitJet ((fun u : X => z + d • u) ⁻¹' Ω) {y} (fun u => f (z + d • u)) B := by
  let L := d • ContinuousLinearMap.id ℝ X
  have small : ‖L‖ ≤ (w:ℝ) := by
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
  apply (bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) small k) (norm_nonneg _))).trans
  rw [mul_comm]
  change (w:ℝ)^k * ‖iteratedFDeriv ℝ k (fun u : X => f (z + u)) (L y)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left]
  have pre := fee.budget.2.2 k hk _ hy
  change (w:ℝ)^k * ‖iteratedFDeriv ℝ k f (z + d • y)‖ ≤ B at pre
  exact pre
/-- Pull back the price of the rescaled reader. Only d≤w is needed.
The correction affects the value slot, not the derivative or the phase. -/
theorem signed_width_price {J : ℕ} {Ω K : Set X} (op : IsOpen Ω)
    (inside : K ⊆ Ω) {R : X → JY} {C F rawCost d t : ℝ} {w : Pos}
    (rp : ForcingJet J w Ω K (fun x => (R x).comp (freshScale w)) C)
    {z y : X} (hd : d ∈ Icc (0:ℝ) w) (hw : (w:ℝ) ≤ 1) (hy : z + d • y ∈ K)
    {ξ : StrongDual ℝ X} (hz : ‖ContinuousLinearMap.smulRightL ℝ X X ξ‖ ≤ F)
    {A B : X → X}
    (ap : ForcingJet (J+1) unitJet univ {y} A rawCost)
    (bp : ForcingJet (J+1) unitJet univ {y} B rawCost)
    (ht : |t| ≤ 1) :
    ForcingJet J unitJet ((fun u : X => z + d • u) ⁻¹' Ω) {y}
      (fun u => R (z + d • u) (signed_jet ξ t d A B u))
      (2^J*C*((3+F)*rawCost)) := by
  let U := (fun u : X => z + d • u) ⁻¹' Ω
  have ou : IsOpen U := op.preimage (continuous_const.add (continuous_id.const_smul d))
  have sub : ({y} : Set X) ⊆ U := singleton_subset_iff.mpr (inside hy)
  have read := width_pull op inside rp z hd y hy
  have input := signed_jet_price ht (show d ∈ Icc (0:ℝ) 1 from ⟨hd.1,hd.2.trans hw⟩) hz ap bp
  let e := (d/(w:ℝ))^2 - d^2
  have small : |e| ≤ 1 := by
    have b : (d/(w:ℝ))^2 ≤ 1 := pow_le_one₀ (div_nonneg hd.1 w.property.le) ((div_le_one w.property).mpr hd.2)
    have a : d^2 ≤ 1 := pow_le_one₀ hd.1 (hd.2.trans hw)
    apply abs_le.mpr
    dsimp only [e]
    constructor <;> linarith [sq_nonneg d, sq_nonneg (d/(w:ℝ))]
  have aa : ForcingJet J unitJet univ {y} A rawCost :=
    ⟨ap.smooth,ap.smooth.of_le (by simp),ap.budget.2.1,fun k hk => ap.budget.2.2 k (by omega)⟩
  have weighted := (ForcingJet.scale isOpen_univ (subset_univ _) e aa).increase
    (mul_le_of_le_one_left ap.budget.2.1 small)
  let L := ContinuousLinearMap.inl ℝ X SX
  have lift := (ForcingJet.linear isOpen_univ (subset_univ _) L weighted).increase
    (mul_le_of_le_one_left ap.budget.2.1 (L.opNorm_le_bound zero_le_one
      (fun x => by change ‖(x,(0:SX))‖ ≤ (1:ℝ)*‖x‖; simp [Prod.norm_def])))
  let pair := signed_jet ξ t d A B + L ∘ (e • A)
  have sum := ForcingJet.add isOpen_univ (subset_univ _) input lift
  have body : ForcingJet J unitJet U {y} pair ((3+F)*rawCost) :=
    ⟨sum.smooth.mono (subset_univ _),(sum.smooth.mono (subset_univ _)).of_le (by simp),
      (sum.increase (show (2+F)*rawCost + rawCost ≤ (3+F)*rawCost from le_of_eq (by ring))).budget.2⟩
  refine ForcingJet.congr ou sub (ForcingJet.bilinear (V:=JY) (P:=JX) (Q:=Y) ou sub
      (ContinuousLinearMap.id ℝ JY) ContinuousLinearMap.norm_id_le read body) ?_
  intro u _
  change R (z + d • u) (signed_jet ξ t d A B u) = R (z + d • u) (freshScale w (pair u))
  apply congrArg (R (z + d • u))
  apply Prod.ext
  · change d^2 • A u = (w:ℝ)^2 • (d^2 • A u + e • A u)
    rw [←add_smul, smul_smul]
    congr 1
    have wp := w.property.ne'
    dsimp [e]
    field_simp
    <;> ring
  · change (signed_jet ξ t d A B u).2 = (signed_jet ξ t d A B u).2 + 0
    exact (add_zero _).symm

end FreshRadialWindow

#print axioms FreshRadialWindow.affine_read_registered
#print axioms FreshRadialWindow.affine_read_early
#print axioms FreshRadialWindow.signed_width_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
