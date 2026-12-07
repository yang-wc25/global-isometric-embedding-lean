import CriticalEmbedding.SignedPencils.P03.TransverseSignedDescent

/-!
# Coordinates of the signed exact-corank sheet

The normal coordinates are the entries of the actual kernel-to-cokernel
Schur block. On its zero level the inverse chart leaves exactly the free
coordinates. Restricting both coordinate neighborhoods gives a bijection
onto the entire local exact-corank locus, with the inverse given by a
continuous linear readout on the original angular coordinates.
-/

noncomputable section
open Set Filter Module Topology GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.SignedPencils.P03

/-- Local exact-r coordinates for the allowed affine operator pencil. The
source and target are explicitly open in their respective angular models.
An arbitrary neighborhood guard of the original point is retained. -/
theorem exists_exact_corank_sheet_coordinates
    {P V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {r : ℕ} (B : V →L[ℝ] W) (hsquare : finrank ℝ V = finrank ℝ W)
    (hr : finrank ℝ B.ker = r) (D : P →L[ℝ] (V →L[ℝ] W))
    (hn : Function.Surjective ((rankQNormalBlock B).comp D)) (G : Set P) (hG : G ∈ 𝓝 0) :
    ∃ d : ℕ, d + r*r = finrank ℝ P ∧
      ∃ (φ : (Fin d → ℝ) → P) (read : P →L[ℝ] (Fin d → ℝ))
        (U : Set (Fin d → ℝ)) (O : Set P),
        IsOpen U ∧ (0 : Fin d → ℝ) ∈ U ∧ IsOpen O ∧ (0 : P) ∈ O ∧ O ⊆ G ∧
        φ 0 = 0 ∧ AnalyticOnNhd ℝ φ U ∧
        BijOn φ U (O ∩ {x : P | finrank ℝ (B + D x).ker = r}) ∧
        (∀ y ∈ U, read (φ y) = y) ∧
        ∀ x ∈ O, finrank ℝ (B + D x).ker = r → φ (read x) = x := by
  have hnull : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ V :=
    B.toLinearMap.finrank_range_add_finrank_ker
  have horth := B.range.finrank_add_finrank_orthogonal
  have hcod : finrank ℝ B.rangeᗮ = r := by omega
  let b := finBasisOfFinrankEq ℝ B.ker hr
  let c := finBasisOfFinrankEq ℝ B.rangeᗮ hcod
  let e := schurOperatorCoordinates B b c
  let K (x : P) := e (rankQSchur B (B + D x))
  let T := e.toContinuousLinearMap.comp ((rankQNormalBlock B).comp D)
  let d := finrank ℝ T.ker
  obtain ⟨h0, ha, hd⟩ := actual_pencil_schur_data B b c D
  obtain ⟨A, ψ, ε, hε, _, hψ, _, han, hright, hleft⟩ :=
    exists_analytic_submersion_chart K T h0 ha hd (e.surjective.comp hn)
  have hmat : finrank ℝ (Matrix (Fin r) (Fin r) ℝ) = r*r := by
    change finrank ℝ (Fin r → Fin r → ℝ) = r*r
    rw [Module.finrank_pi_fintype (R := ℝ) (M := fun _ : Fin r => Fin r → ℝ)]
    simp [Module.finrank_pi]
  have hfree : finrank ℝ (Fin d → ℝ) = d := by simp
  have hdim : d + r*r = finrank ℝ P := by
    have h := A.toLinearEquiv.finrank_eq
    change finrank ℝ P = finrank ℝ (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) at h
    rw [Module.finrank_prod, hmat, hfree] at h
    omega
  let read := (ContinuousLinearMap.snd ℝ (Matrix (Fin r) (Fin r) ℝ) (Fin d → ℝ)).comp
    A.toContinuousLinearMap
  let pad := ContinuousLinearMap.inr ℝ (Matrix (Fin r) (Fin r) ℝ) (Fin d → ℝ)
  let φ := ψ ∘ pad
  have hφ : φ 0 = 0 := by simp [φ, hψ]
  have hφan : AnalyticAt ℝ φ 0 :=
    (han 0 (Metric.mem_ball_self hε)).comp_of_eq (pad.analyticAt 0) (map_zero pad)
  have hpivot : ∀ᶠ x : P in 𝓝 0, (rankQBlockA B (B + D x)).IsInvertible := by
    have hc : ContinuousAt (fun x : P => B + D x) 0 :=
      (continuous_const.add D.continuous).continuousAt
    have hp : ∀ᶠ C : V →L[ℝ] W in 𝓝 (B + D 0), (rankQBlockA B C).IsInvertible := by
      rw [map_zero,add_zero]
      exact rankQBlockA_eventually_isInvertible B
    exact hc.tendsto.eventually hp
  have hlevel : ∀ᶠ x : P in 𝓝 0,
      K x = 0 ↔ finrank ℝ (B + D x).ker = r := by
    filter_upwards [hpivot] with x hx
    have hz := rankQSchur_eq_zero_iff_rank B (B + D x) hx
    have hnull' : finrank ℝ (B + D x).range + finrank ℝ (B + D x).ker = finrank ℝ V :=
      (B + D x).toLinearMap.finrank_range_add_finrank_ker
    constructor
    · intro h
      have hk : rankQSchur B (B + D x) = 0 := e.injective (h.trans (map_zero e).symm)
      have := hz.mp hk
      omega
    · intro h
      change e (rankQSchur B (B + D x)) = 0
      rw [hz.mpr (by omega), map_zero]
  have hguard : ∀ᶠ x : P in 𝓝 0, x ∈ G := hG
  obtain ⟨O₀, hOsub, hOopen, hOzero⟩ := mem_nhds_iff.mp ((hguard.and hlevel).and hleft)
  let ball := Metric.ball (0 : Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) ε
  let U := pad ⁻¹' ball ∩ interior (φ ⁻¹' O₀)
  have hUopen : IsOpen U := (Metric.isOpen_ball.preimage pad.continuous).inter isOpen_interior
  have hUzero : (0 : Fin d → ℝ) ∈ U := by
    refine ⟨?_, mem_interior_iff_mem_nhds.mpr (hφan.continuousAt (hOopen.mem_nhds (hφ.symm ▸ hOzero)))⟩
    change pad 0 ∈ Metric.ball 0 ε
    simpa only [map_zero] using Metric.mem_ball_self hε
  let O := O₀ ∩ read ⁻¹' U
  have hO : IsOpen O := hOopen.inter (hUopen.preimage read.continuous)
  have hO0 : (0 : P) ∈ O := by
    refine ⟨hOzero,?_⟩
    change read 0 ∈ U
    rw [map_zero]
    exact hUzero
  have hread (y) (hy : y ∈ U) : read (φ y) = y := congrArg Prod.snd (hright (pad y) hy.1)
  have hback (x) (hx : x ∈ O) (hk : finrank ℝ (B + D x).ker = r) : φ (read x) = x := by
    obtain ⟨⟨_, hrank⟩, hi⟩ := hOsub hx.1
    change ψ (K x, read x) = x at hi
    rw [hrank.mpr hk] at hi
    exact hi
  refine ⟨d, hdim, φ, read, U, O, hUopen, hUzero, hO, hO0, fun _ hx => (hOsub hx.1).1.1,
    hφ, fun y hy => (han (pad y) hy.1).comp (pad.analyticAt y), ?_, hread, hback⟩
  constructor
  · intro y hy
    have hlocal : φ y ∈ O₀ :=
      show y ∈ φ ⁻¹' O₀ from interior_subset hy.2
    have hzero : K (φ y) = 0 := congrArg Prod.fst (hright (pad y) hy.1)
    have hyread : read (φ y) ∈ U := by rw [hread y hy]; exact hy
    exact ⟨⟨hlocal,hyread⟩, ((hOsub hlocal).1.2).mp hzero⟩
  · constructor
    · intro y hy z hz he
      calc
        y = read (φ y) := (hread y hy).symm
        _ = read (φ z) := congrArg read he
        _ = z := hread z hz
    · intro x hx
      exact ⟨read x, hx.1.2, hback x hx.1 hx.2⟩

/-- The opening takes place in one fixed operator space. Any original
open guard and the normal derivative are retained along the same arc. -/
theorem guarded_transverse_exact_corank_arc
    {P V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {k r : ℕ} (hr : r ≤ k) (B : V →L[ℝ] W)
    (hsquare : finrank ℝ V = finrank ℝ W) (hk : finrank ℝ B.ker = k)
    (D : P →L[ℝ] (V →L[ℝ] W))
    (hn : Function.Surjective ((rankQNormalBlock B).comp D))
    (G : Set P) (hG : G ∈ 𝓝 0) :
    ∃ γ : ℝ → P, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      finrank ℝ (B + D (γ t)).ker = r ∧ γ t ∈ G ∧
        Function.Surjective ((rankQNormalBlock (B + D (γ t))).comp D) := by
  obtain ⟨γ,hzero,hanalytic,hcorank⟩ :=
    exact_corank_arc_of_transverse_square_pencil hr B hsquare hk D hn
  let F : P → (V →L[ℝ] W) := fun p => B + D p
  have hF : Continuous F := continuous_const.add D.continuous
  have h0 : Function.Surjective ((rankQNormalBlock (F 0)).comp D) := by
    have he : F 0 = B := by
      change B + D 0 = B
      rw [map_zero,add_zero]
    rw [he]
    exact hn
  have hnormal : {p : P | Function.Surjective ((rankQNormalBlock (F p)).comp D)} ∈ 𝓝 0 :=
    ((isOpen_surjective_angular_normal D).preimage hF).mem_nhds h0
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ G ∧
      Function.Surjective ((rankQNormalBlock (F (γ t))).comp D) := by
    have ht : Tendsto γ (𝓝 0) (𝓝 (0 : P)) := hzero ▸ hanalytic.continuousAt
    exact ht.eventually (Filter.inter_mem hG hnormal)
  refine ⟨γ,hzero,hanalytic,?_⟩
  filter_upwards [hcorank,hnear.filter_mono nhdsWithin_le_nhds] with t ht hg
  exact ⟨ht,hg.1,hg.2⟩

/-- A single physical exact-corank point has coordinates on its whole
local rank stratum, with the sign and its genuine normal map retained. -/
theorem physical_exact_corank_local_sheet
    {X S E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E)
    (ξ : StrongDual ℝ X) (P : Submodule ℝ (StrongDual ℝ X)) (τ : C.ker) (s : ℝ)
    (hsquare : finrank ℝ (StrongDual ℝ X) = finrank ℝ C.ker)
    (hsign : 0 < s * mixedStressPencil j C ξ ξ τ)
    (hker : finrank ℝ (mixedStressPencil j C ξ).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C ξ)).comp
      ((mixedStressRieszPencil j C).comp P.subtypeL))) :
    ∃ d : ℕ, d + r*r = finrank ℝ P ∧
      ∃ (φ : (Fin d → ℝ) → P) (read : P →L[ℝ] (Fin d → ℝ))
        (U : Set (Fin d → ℝ)) (O : Set P),
        IsOpen U ∧ 0 ∈ U ∧ IsOpen O ∧ 0 ∈ O ∧ φ 0 = 0 ∧ AnalyticOnNhd ℝ φ U ∧
        BijOn φ U (O ∩ {p : P | finrank ℝ (mixedStressPencil j C (ξ + p)).ker = r}) ∧
        (∀ y ∈ U, read (φ y) = y) ∧
        (∀ p ∈ O, finrank ℝ (mixedStressPencil j C (ξ + p)).ker = r → φ (read p) = p) ∧
        ∀ p ∈ O, 0 < s * mixedStressPencil j C (ξ + p) (ξ + p) τ ∧
          Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (ξ + p))).comp
            ((mixedStressRieszPencil j C).comp P.subtypeL)) := by
  let B := mixedStressRieszPencil j C ξ
  let D := (mixedStressRieszPencil j C).comp P.subtypeL
  let ξ' (p : P) := ξ + (p : StrongDual ℝ X)
  have heq (p : P) : mixedStressRieszPencil j C (ξ' p) = B + D p := by
    change mixedStressRieszPencil j C (ξ + (p : StrongDual ℝ X)) = _
    exact map_add (mixedStressRieszPencil j C) ξ (p : StrongDual ℝ X)
  have hk (p : P) : finrank ℝ (B + D p).ker = finrank ℝ (mixedStressPencil j C (ξ' p)).ker := by
    rw [← heq, mixedStressRieszPencil_ker]
  have hBr : finrank ℝ B.ker = r := by
    change finrank ℝ (mixedStressRieszPencil j C ξ).ker = r
    rw [mixedStressRieszPencil_ker]
    exact hker
  let G := {p : P | 0 < s * mixedStressPencil j C (ξ' p) (ξ' p) τ ∧
    Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (ξ' p))).comp D)}
  have hξ : Continuous ξ' := continuous_const.add P.subtypeL.continuous
  have hs : Continuous (fun p => s * mixedStressPencil j C (ξ' p) (ξ' p) τ) :=
    continuous_const.mul ((((mixedStressAngularPencil j C).continuous.comp hξ).clm_apply hξ).clm_apply
      continuous_const)
  have hGopen : IsOpen G := (isOpen_Ioi.preimage hs).inter
    ((isOpen_surjective_angular_normal D).preimage ((mixedStressRieszPencil j C).continuous.comp hξ))
  have hG0 : (0 : P) ∈ G := by
    change 0 < s * mixedStressPencil j C (ξ' 0) (ξ' 0) τ ∧ _
    have hbase : ξ' 0 = ξ := by simp [ξ']
    simpa only [hbase] using And.intro hsign hn
  obtain ⟨d, hdim', φ, read, U, O, hU, hU₀, hO, hO₀, hguard, hφ, han, hbij, hread, hback⟩ :=
    exists_exact_corank_sheet_coordinates B hsquare hBr D hn G (hGopen.mem_nhds hG0)
  have hlocus : {p : P | finrank ℝ (B + D p).ker = r} =
      {p : P | finrank ℝ (mixedStressPencil j C (ξ' p)).ker = r} :=
    Set.ext fun p => by
      change finrank ℝ (B + D p).ker = r ↔ finrank ℝ (mixedStressPencil j C (ξ' p)).ker = r
      rw [hk p]
  refine ⟨d, hdim', φ, read, U, O, hU, hU₀, hO, hO₀, hφ, han, ?_, hread,
    fun p hp hpker => hback p hp ((hk p).trans hpker), fun _ hp => hguard hp⟩
  simpa only [hlocus] using hbij

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The signed physical sheet obtained from the high node is an actual
open patch in the allowed real affine plane. Each sufficiently small
nonzero opening has a chart on *all* local ordinary or higher exact-r
points. Its coordinate count is dim(plane of allowed variations) minus r².
Every point of the target guard retains the sign and the genuine Schur
normal onto its own kernel and cokernel. -/
theorem physical_signed_exact_corank_sheet_coordinates
    {X S E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k r : ℕ} (hr : r ≤ k) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (C : S →L[ℝ] E) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X)
    (ξ₀ : StrongDual ℝ X) (P : Submodule ℝ (StrongDual ℝ X)) (τ : C.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C ξ₀ ξ₀ τ)
    (hhigh : finrank ℝ (mixedStressPencil j C ξ₀).ker = k)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C ξ₀)).comp
      ((mixedStressRieszPencil j C).comp P.subtypeL))) :
    ∃ γ : ℝ → P, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      let ξ := ξ₀ + (γ t : StrongDual ℝ X)
      ∃ d : ℕ, d + r*r = finrank ℝ P ∧
        ∃ (φ : (Fin d → ℝ) → P) (read : P →L[ℝ] (Fin d → ℝ))
          (U : Set (Fin d → ℝ)) (O : Set P),
          IsOpen U ∧ 0 ∈ U ∧ IsOpen O ∧ 0 ∈ O ∧ φ 0 = 0 ∧ AnalyticOnNhd ℝ φ U ∧
          BijOn φ U (O ∩ {p : P | finrank ℝ (mixedStressPencil j C (ξ + p)).ker = r}) ∧
          (∀ y ∈ U, read (φ y) = y) ∧
          (∀ p ∈ O, finrank ℝ (mixedStressPencil j C (ξ + p)).ker = r → φ (read p) = p) ∧
          ∀ p ∈ O, 0 < s * mixedStressPencil j C (ξ + p) (ξ + p) τ ∧
            Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (ξ + p))).comp
              ((mixedStressRieszPencil j C).comp P.subtypeL)) := by
  have hc : finrank ℝ C.range = finrank ℝ E := by
    rw [show C.range = ⊤ from LinearMap.range_eq_top.mpr hC, finrank_top]
  have hnull : finrank ℝ C.range + finrank ℝ C.ker = finrank ℝ S :=
    C.toLinearMap.finrank_range_add_finrank_ker
  let dualEquiv : Module.Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X := LinearMap.toContinuousLinearMap
  have hdual : finrank ℝ (StrongDual ℝ X) = finrank ℝ X :=
    dualEquiv.symm.finrank_eq.trans Subspace.dual_finrank_eq
  have hsquare : finrank ℝ (StrongDual ℝ X) = finrank ℝ C.ker := by omega
  let B₀ := mixedStressRieszPencil j C ξ₀
  let D₀ := (mixedStressRieszPencil j C).comp P.subtypeL
  have hB₀ : finrank ℝ B₀.ker = k := by
    change finrank ℝ (mixedStressRieszPencil j C ξ₀).ker = k
    rw [mixedStressRieszPencil_ker]
    exact hhigh
  have hD₀ : Function.Surjective ((rankQNormalBlock B₀).comp D₀) := hn
  let θ : P → StrongDual ℝ X := fun p => ξ₀ + (p : StrongDual ℝ X)
  have hθ : Continuous θ := continuous_const.add P.subtypeL.continuous
  let signValue : P → ℝ := fun p => s * mixedStressPencil j C (θ p) (θ p) τ
  have hsignValue : Continuous signValue :=
    continuous_const.mul ((((mixedStressAngularPencil j C).continuous.comp hθ).clm_apply hθ).clm_apply
      continuous_const)
  have hpositive : 0 < signValue 0 := by
    simpa only [signValue,θ,Submodule.coe_zero,add_zero] using hsign
  let G₀ := signValue ⁻¹' Set.Ioi 0
  have hG₀ : G₀ ∈ 𝓝 (0 : P) := (isOpen_Ioi.preimage hsignValue).mem_nhds hpositive
  have hoperator (p : P) : B₀ + D₀ p = mixedStressRieszPencil j C (θ p) :=
    (map_add (mixedStressRieszPencil j C) ξ₀ (p : StrongDual ℝ X)).symm
  obtain ⟨γ,hγ,ha,hnear⟩ :=
    guarded_transverse_exact_corank_arc hr B₀ hsquare hB₀ D₀ hD₀ G₀ hG₀
  refine ⟨γ, hγ, ha, ?_⟩
  filter_upwards [hnear] with t ht
  obtain ⟨hker, hpos, htrans⟩ := ht
  rw [hoperator,mixedStressRieszPencil_ker] at hker
  rw [hoperator] at htrans
  change 0 < s * mixedStressPencil j C (θ (γ t)) (θ (γ t)) τ at hpos
  exact physical_exact_corank_local_sheet j C (ξ₀ + (γ t : StrongDual ℝ X)) P τ s
    hsquare hpos hker htrans

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.exists_exact_corank_sheet_coordinates
#print axioms CriticalEmbedding.SignedPencils.P03.physical_signed_exact_corank_sheet_coordinates
