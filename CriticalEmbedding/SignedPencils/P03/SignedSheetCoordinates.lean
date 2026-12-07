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

/-- A transverse square-pencil point has genuinely invertible values
arbitrarily near it in the same allowed affine plane. -/
theorem exists_bijective_affine_pencil_near
    {P V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (B : V →L[ℝ] W) (hsquare : finrank ℝ V = finrank ℝ W)
    (D : P →L[ℝ] (V →L[ℝ] W)) (hn : Function.Surjective ((rankQNormalBlock B).comp D))
    (G : Set P) (hG : G ∈ 𝓝 0) :
    ∃ p ∈ G, Function.Bijective (B + D p) := by
  obtain ⟨γ,_hzero,_hanalytic,hnear⟩ := guarded_transverse_exact_corank_arc
    (r := 0) (Nat.zero_le (finrank ℝ B.ker)) B hsquare rfl D hn G hG
  obtain ⟨t,ht⟩ := hnear.exists
  have hi : Function.Injective (B + D (γ t)) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ht.1)
  exact ⟨γ t,ht.2.1,hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hsquare).mp hi⟩

/-- Invertibility is attained by the original linear pencil, with its
original angular inclusion, inside any prescribed neighborhood. -/
theorem exists_bijective_original_pencil_near
    {X P V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : X →L[ℝ] (V →L[ℝ] W)) (ξ : X) (L : P →L[ℝ] X)
    (hsquare : finrank ℝ V = finrank ℝ W)
    (hn : Function.Surjective ((rankQNormalBlock (A ξ)).comp (A.comp L)))
    (G : Set X) (hG : G ∈ 𝓝 ξ) :
    ∃ p : P, ξ + L p ∈ G ∧ Function.Bijective (A (ξ + L p)) := by
  let shift : P → X := fun p => ξ + L p
  have hs : ContinuousAt shift 0 := continuousAt_const.add L.continuous.continuousAt
  have hzero : shift 0 = ξ := by simp only [shift,map_zero,add_zero]
  have hg : shift ⁻¹' G ∈ 𝓝 (0 : P) := hs.preimage_mem_nhds (hzero.symm ▸ hG)
  obtain ⟨p,hp,hbij⟩ := exists_bijective_affine_pencil_near (A ξ) hsquare (A.comp L) hn
    (shift ⁻¹' G) hg
  refine ⟨p,hp,?_⟩
  rw [map_add]
  exact hbij

/-- The sheet construction for an arbitrary linear operator pencil and
continuous scalar sign reading. All calculations stay in fixed spaces. -/
theorem affine_pencil_exact_corank_local_sheet
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {r : ℕ} (A : V →L[ℝ] (V →L[ℝ] W)) (ξ : V) (P : Submodule ℝ V)
    (value : V → ℝ) (hvalue : Continuous value)
    (hsquare : finrank ℝ V = finrank ℝ W)
    (hsign : 0 < value ξ) (hker : finrank ℝ (A ξ).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (A ξ)).comp (A.comp P.subtypeL))) :
    ∃ d : ℕ, d + r*r = finrank ℝ P ∧
      ∃ (φ : (Fin d → ℝ) → P) (read : P →L[ℝ] (Fin d → ℝ))
        (U : Set (Fin d → ℝ)) (O : Set P),
        IsOpen U ∧ 0 ∈ U ∧ IsOpen O ∧ 0 ∈ O ∧ φ 0 = 0 ∧ AnalyticOnNhd ℝ φ U ∧
        BijOn φ U (O ∩ {p : P | finrank ℝ (A (ξ + p)).ker = r}) ∧
        (∀ y ∈ U, read (φ y) = y) ∧
        (∀ p ∈ O, finrank ℝ (A (ξ + p)).ker = r → φ (read p) = p) ∧
        ∀ p ∈ O, 0 < value (ξ + p) ∧
          Function.Surjective ((rankQNormalBlock (A (ξ + p))).comp (A.comp P.subtypeL)) := by
  let B := A ξ
  let D := A.comp P.subtypeL
  let shift : P → V := fun p => ξ + (p : V)
  have heq (p : P) : A (shift p) = B + D p := map_add A ξ (p : V)
  let G := {p : P | 0 < value (shift p) ∧
    Function.Surjective ((rankQNormalBlock (A (shift p))).comp D)}
  have hshift : Continuous shift := continuous_const.add P.subtypeL.continuous
  have hGopen : IsOpen G := (isOpen_Ioi.preimage (hvalue.comp hshift)).inter
    ((isOpen_surjective_angular_normal D).preimage (A.continuous.comp hshift))
  have hbase : shift 0 = ξ := by simp only [shift,Submodule.coe_zero,add_zero]
  have hG0 : (0 : P) ∈ G := by
    change 0 < value (shift 0) ∧ Function.Surjective ((rankQNormalBlock (A (shift 0))).comp D)
    rw [hbase]
    exact ⟨hsign,hn⟩
  obtain ⟨d,hdim,φ,read,U,O,hU,hUzero,hO,hOzero,hguard,hφ,han,hbij,hread,hback⟩ :=
    exists_exact_corank_sheet_coordinates B hsquare hker D hn G (hGopen.mem_nhds hG0)
  have hlocus : {p : P | finrank ℝ (B + D p).ker = r} =
      {p : P | finrank ℝ (A (ξ + p)).ker = r} := by
    ext p
    change finrank ℝ (B + D p).ker = r ↔ finrank ℝ (A (ξ + p)).ker = r
    rw [← heq p]
  refine ⟨d,hdim,φ,read,U,O,hU,hUzero,hO,hOzero,hφ,han,?_,hread,?_,?_⟩
  · rw [← hlocus]
    exact hbij
  · intro p hp hr
    apply hback p hp
    rw [← heq p]
    exact hr
  · intro p hp
    exact hguard hp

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
  have hk : finrank ℝ (mixedStressRieszPencil j C ξ).ker = r := by
    rw [mixedStressRieszPencil_ker]
    exact hker
  let value : StrongDual ℝ X → ℝ := fun v => s * mixedStressPencil j C v v τ
  have hvalue : Continuous value :=
    continuous_const.mul (((mixedStressAngularPencil j C).continuous.clm_apply
      continuous_id).clm_apply continuous_const)
  obtain ⟨d,hdim,φ,read,U,O,hU,hUzero,hO,hOzero,hφ,han,hbij,hread,hback,hguard⟩ :=
    affine_pencil_exact_corank_local_sheet (V := StrongDual ℝ X) (W := C.ker)
      (mixedStressRieszPencil j C) ξ P value hvalue hsquare hsign hk hn
  have hnull (p : P) : finrank ℝ (mixedStressRieszPencil j C (ξ+p)).ker =
      finrank ℝ (mixedStressPencil j C (ξ+p)).ker :=
    congrArg (fun K : Submodule ℝ (StrongDual ℝ X) => finrank ℝ K)
      (mixedStressRieszPencil_ker j C (ξ+p))
  have hlocus : {p : P | finrank ℝ (mixedStressRieszPencil j C (ξ+p)).ker = r} =
      {p : P | finrank ℝ (mixedStressPencil j C (ξ+p)).ker = r} := by
    ext p
    change finrank ℝ (mixedStressRieszPencil j C (ξ+p)).ker = r ↔
      finrank ℝ (mixedStressPencil j C (ξ+p)).ker = r
    rw [hnull p]
  refine ⟨d,hdim,φ,read,U,O,hU,hUzero,hO,hOzero,hφ,han,?_,hread,?_,hguard⟩
  · rw [← hlocus]
    exact hbij
  · intro p hp hr
    exact hback p hp ((hnull p).trans hr)

private theorem dual_dimension_eq_kernel
    {X S E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : S →L[ℝ] E) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X) :
    finrank ℝ (StrongDual ℝ X) = finrank ℝ C.ker := by
  have hc : finrank ℝ C.range = finrank ℝ E := by
    rw [show C.range = ⊤ from LinearMap.range_eq_top.mpr hC,finrank_top]
  have hnull : finrank ℝ C.range + finrank ℝ C.ker = finrank ℝ S :=
    C.toLinearMap.finrank_range_add_finrank_ker
  let dualEquiv : Module.Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X := LinearMap.toContinuousLinearMap
  have hdual : finrank ℝ (StrongDual ℝ X) = finrank ℝ X :=
    dualEquiv.symm.finrank_eq.trans Subspace.dual_finrank_eq
  omega

/-- A rank function and an open-point predicate specify the local sheet.
The operator data can therefore be changed through an equality of the
rank functions before the sheet coordinates are opened. -/
private def arcSheetAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : Submodule ℝ V) (r : ℕ) (rank : V → ℕ) (guard : V → Prop) (ξ : V) : Prop :=
  ∃ d : ℕ, d + r*r = finrank ℝ P ∧
    ∃ (φ : (Fin d → ℝ) → P) (read : P →L[ℝ] (Fin d → ℝ))
      (U : Set (Fin d → ℝ)) (O : Set P),
      IsOpen U ∧ 0∈U ∧ IsOpen O ∧ 0∈O ∧ φ 0=0 ∧ AnalyticOnNhd ℝ φ U ∧
      BijOn φ U (O ∩ {p : P | rank (ξ+p)=r}) ∧
      (∀ y∈U, read (φ y)=y) ∧ (∀ p∈O, rank (ξ+p)=r → φ (read p)=p) ∧
      ∀ p∈O, guard (ξ+p)

/-- The arc is built and all its sheets are opened in one fixed pair
of operator spaces, before substituting the physical dual and kernel. -/
private theorem affine_pencil_arc_of_local_sheets
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {k r : ℕ} (hr : r≤k) (A : V →L[ℝ] (V →L[ℝ] W)) (ξ₀ : V)
    (P : Submodule ℝ V) (value : V → ℝ) (hv : Continuous value)
    (hsq : finrank ℝ V=finrank ℝ W) (hk : finrank ℝ (A ξ₀).ker=k)
    (hs : 0<value ξ₀)
    (hn : Function.Surjective ((rankQNormalBlock (A ξ₀)).comp (A.comp P.subtypeL))) :
    let rank := fun ξ : V => finrank ℝ (A ξ).ker
    let guard := fun ξ : V => 0<value ξ ∧
      Function.Surjective ((rankQNormalBlock (A ξ)).comp (A.comp P.subtypeL))
    ∃ γ : ℝ → P, γ 0=0 ∧ AnalyticAt ℝ γ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), arcSheetAt P r rank guard (ξ₀+(γ t : V)) := by
  intro rank guard
  let D := A.comp P.subtypeL
  let shift : P → V := fun p => ξ₀+(p : V)
  let G := {p : P | 0<value (shift p)}
  have hsh : Continuous shift := continuous_const.add P.subtypeL.continuous
  have ho : IsOpen G := isOpen_Ioi.preimage (hv.comp hsh)
  have hG : (0 : P)∈G := by
    change 0<value (ξ₀+((0 : P) : V))
    simpa only [Submodule.coe_zero,add_zero] using hs
  have he (p : P) : A (shift p)=A ξ₀+D p := map_add A ξ₀ (p : V)
  obtain ⟨γ,hγ₀,hγ,near⟩ := guarded_transverse_exact_corank_arc hr (A ξ₀) hsq hk D hn G (ho.mem_nhds hG)
  refine ⟨γ,hγ₀,hγ,?_⟩
  apply near.mono
  intro t ht
  have hrt : finrank ℝ (A (shift (γ t))).ker=r := by
    rw [he]
    exact ht.1
  have hnt : Function.Surjective ((rankQNormalBlock (A (shift (γ t)))).comp D) := by
    rw [he]
    exact ht.2.2
  exact affine_pencil_exact_corank_local_sheet A (shift (γ t)) P value hv hsq ht.2.1 hrt hnt

/-- The Riesz and angular readings have the same rank function at
every covector. This avoids transport of each dependent normal target. -/
private theorem physical_sheet_rank_function
    {X S E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E) :
    (fun ξ : StrongDual ℝ X => finrank ℝ (mixedStressRieszPencil j C ξ).ker)=
      (fun ξ : StrongDual ℝ X => finrank ℝ (mixedStressPencil j C ξ).ker) := by
  funext ξ
  exact congrArg (fun K : Submodule ℝ (StrongDual ℝ X) => finrank ℝ K)
    (mixedStressRieszPencil_ker j C ξ)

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
  let A : StrongDual ℝ X →L[ℝ] (StrongDual ℝ X →L[ℝ] C.ker) := mixedStressRieszPencil j C
  let rank := fun ξ : StrongDual ℝ X => finrank ℝ (mixedStressPencil j C ξ).ker
  let value := fun ξ : StrongDual ℝ X => s * mixedStressPencil j C ξ ξ τ
  let guard := fun ξ : StrongDual ℝ X => 0<value ξ ∧
    Function.Surjective ((rankQNormalBlock (A ξ)).comp (A.comp P.subtypeL))
  change ∃ γ : ℝ → P, γ 0=0 ∧ AnalyticAt ℝ γ 0 ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), arcSheetAt P r rank guard (ξ₀+(γ t : StrongDual ℝ X))
  have hv : Continuous value := continuous_const.mul
    (((mixedStressAngularPencil j C).continuous.clm_apply continuous_id).clm_apply continuous_const)
  have hsq : finrank ℝ (StrongDual ℝ X)=finrank ℝ C.ker := dual_dimension_eq_kernel (X := X) C hC hdim
  have he : (fun ξ : StrongDual ℝ X => finrank ℝ (A ξ).ker)=rank := physical_sheet_rank_function j C
  have hk : finrank ℝ (A ξ₀).ker=k := (congrFun he ξ₀).trans hhigh
  rw [← he]
  exact affine_pencil_arc_of_local_sheets (V := StrongDual ℝ X) (W := C.ker)
    (k := k) (r := r) hr A ξ₀ P value hv hsq hk hsign hn

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.exists_exact_corank_sheet_coordinates
#print axioms CriticalEmbedding.SignedPencils.P03.physical_signed_exact_corank_sheet_coordinates

#print axioms CriticalEmbedding.SignedPencils.P03.exists_bijective_original_pencil_near
