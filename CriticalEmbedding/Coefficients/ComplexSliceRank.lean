import CriticalEmbedding.Coefficients.SparseComplementLoss
import CriticalEmbedding.Coefficients.CanonicalPrimeUniformBounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex normal ranks on the real parameter slice

At a complex marked point the derivative in the complexified raw
variables can have full complex rank. Restricting these variables to
actual real scalar perturbations retains **at least** that numerical
rank over the reals. The complex marking coordinates are paid in full
real dimension. For sparse ranks 17 through 10000 the original
isotropic rank fee has enough margin for this larger bill.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Module Continuation
open scoped BigOperators Classical ContDiff Topology

section Rank

variable {V F : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup F] [Module ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]

/-- The complex dimension spanned by real variations is a lower bound
for the actual real rank, even when the real image is not a complex
subspace. -/
theorem complexSpan_le_realRank (L : V →ₗ[ℝ] F) :
    Module.finrank ℂ (Submodule.span ℂ (LinearMap.range L : Set F)) ≤
      Module.finrank ℝ (LinearMap.range L) := by
  classical
  let S : Set F := LinearMap.range L
  obtain ⟨g,hg,_,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  let f := fun i => (⟨g i,hg i⟩ : LinearMap.range L)
  have hreal : LinearIndependent ℝ g := hli.restrict_scalars' ℝ
  have hs : LinearIndependent ℝ f :=
    LinearIndependent.of_comp (LinearMap.range L).subtype hreal
  simpa [S] using hs.fintype_card_le_finrank

end Rank

section Slice

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]

/-- The original real first derivatives included coordinatewise in
their complexification. -/
def realCoefficientSlice (d : ℕ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

theorem realCoefficientSlice_basis (j : Fin d) :
    realCoefficientSlice d (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℂ) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [realCoefficientSlice]
  · simp [realCoefficientSlice,Pi.single_apply,h,Ne.symm h]

/-- The complex image of a linearized normal is exactly the complex
span of its images on real perturbations. -/
theorem complexRange_eq_span_realSlice (D : (Fin d → ℂ) →L[ℂ] F) :
    LinearMap.range D.toLinearMap =
      Submodule.span ℂ (LinearMap.range ((D.restrictScalars ℝ).comp (realCoefficientSlice d)).toLinearMap : Set F) := by
  classical
  let L := ((D.restrictScalars ℝ).comp (realCoefficientSlice d)).toLinearMap
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have hx : (∑ j : Fin d, x j • Pi.single j (1 : ℂ)) = x := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    change D x ∈ Submodule.span ℂ (LinearMap.range L : Set F)
    rw [← hx, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨Pi.single j (1 : ℝ),?_⟩
    change D (realCoefficientSlice d (Pi.single j (1 : ℝ))) = D (Pi.single j (1 : ℂ))
    rw [realCoefficientSlice_basis]
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact ⟨realCoefficientSlice d v,rfl⟩

theorem complexNormalRank_le_realSlice (D : (Fin d → ℂ) →L[ℂ] F) :
    Module.finrank ℂ (LinearMap.range D.toLinearMap) ≤
      Module.finrank ℝ (LinearMap.range ((D.restrictScalars ℝ).comp (realCoefficientSlice d)).toLinearMap) := by
  rw [complexRange_eq_span_realSlice]
  exact complexSpan_le_realRank _

/-- At a nonreal marked plane, the value of the normal need not be real.
Its holomorphic derivative still controls the rank on the actual real
raw slice. A surjective real reader can be prepended in the original
parameters. -/
theorem holomorphicNormal_realRaw_rank {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] (raw : T → Fin d → ℝ) (t : T) (hr : DifferentiableAt ℝ raw t)
    (honto : Function.Surjective (fderiv ℝ raw t)) (G : (Fin d → ℂ) → F)
    (hG : DifferentiableAt ℂ G (realCoefficientSlice d (raw t))) :
    Module.finrank ℂ (LinearMap.range (fderiv ℂ G (realCoefficientSlice d (raw t))).toLinearMap) ≤
      Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun q => G (realCoefficientSlice d (raw q))) t).toLinearMap) := by
  let D := fderiv ℂ G (realCoefficientSlice d (raw t))
  let L := (D.restrictScalars ℝ).comp (realCoefficientSlice d)
  have hder : HasFDerivAt (fun q => G (realCoefficientSlice d (raw q)))
      (L.comp (fderiv ℝ raw t)) t :=
    ((hG.hasFDerivAt.restrictScalars ℝ).comp (raw t) (realCoefficientSlice d).hasFDerivAt).comp t hr.hasFDerivAt
  rw [hder.fderiv]
  have hrange : LinearMap.range (L.comp (fderiv ℝ raw t)).toLinearMap = LinearMap.range L.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact ⟨fderiv ℝ raw t v,rfl⟩
    · rintro _ ⟨v,rfl⟩
      obtain ⟨w,hw⟩ := honto v
      exact ⟨w,congrArg L hw⟩
  rw [hrange]
  exact complexNormalRank_le_realSlice D

end Slice

section Projection

variable {p d : ℕ} {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]

/-- Project the real parameters admitting a complex-marked zero. The
complex differentiation is only in the universal input coordinates.
The material and witness host is charged with its real dimension. -/
theorem complexMarked_realParameter_projection_null
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (raw : (Fin p → ℝ) × X → Fin d → ℝ) (hraw : ContDiffOn ℝ ∞ raw U)
    (G : X → (Fin d → ℂ) → F)
    (hsmooth : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × X => G z.2 (realCoefficientSlice d (raw z))) U)
    (R : Set ((Fin p → ℝ) × X))
    (hR : ∀ z ∈ R, z ∈ U ∧ G z.2 (realCoefficientSlice d (raw z)) = 0)
    (hsub : ∀ z ∈ R, Function.Surjective (fderiv ℝ (fun t => raw (t,z.2)) z.1))
    (hhol : ∀ z ∈ R, DifferentiableAt ℂ (G z.2) (realCoefficientSlice d (raw z)))
    (hdim : ∀ z ∈ R, Module.finrank ℝ X <
      Module.finrank ℂ (LinearMap.range (fderiv ℂ (G z.2) (realCoefficientSlice d (raw z))).toLinearMap)) :
    volume (Prod.fst '' R) = 0 := by
  let H := fun z : (Fin p → ℝ) × X => G z.2 (realCoefficientSlice d (raw z))
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro z hz
  have h := hR z hz
  have hf := (hsmooth.contDiffAt (hU.mem_nhds h.1)).differentiableAt (by simp)
  have hr := (hraw.contDiffAt (hU.mem_nhds h.1)).differentiableAt (by simp)
  have fix := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
  have hs := holomorphicNormal_realRaw_rank (fun t => raw (t,z.2)) z.1
    (hr.comp z.1 fix.differentiableAt) (hsub z hz) (G z.2) (hhol z hz)
  have hchain := (hf.hasFDerivAt.comp z.1 fix).fderiv
  have hle : LinearMap.range (fderiv ℝ (fun t => H (t,z.2)) z.1).toLinearMap ≤
      LinearMap.range (fderiv ℝ H z).toLinearMap := by
    rintro _ ⟨t,rfl⟩
    exact ⟨(t,0),(DFunLike.congr_fun hchain t).symm⟩
  have hcost := (hdim z hz).trans_le (hs.trans (Submodule.finrank_mono hle))
  have hbudget : Module.finrank ℝ ((Fin p → ℝ) × X) <
      p + Module.finrank ℝ (LinearMap.range (fderiv ℝ H z).toLinearMap) := by
    rw [Module.finrank_prod,Module.finrank_fin_fun]
    exact Nat.add_lt_add_left hcost p
  obtain ⟨W,hW,hzW,_,hnull⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
    hU hsmooth contDiff_fst.contDiffOn h.1 h.2 hbudget
  refine ⟨W,hW,hzW,measure_mono_null ?_ hnull⟩
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,⟨hw.2,(hR w hw.1).2⟩,rfl⟩

end Projection

/-- The *undoubled* complex normal rank pays for both real components
of every moving plane and witness coordinate. Near formal rank 17 the
exact rectangular term is at least 9(a-5000), which supplies the margin
lost by the coarser quarter-ar estimate. -/
theorem absoluteComplexSmallRankRealBill (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a ≤ n, n-2 ≤ a →
      ∀ Δ ≤ C*(Nat.sqrt n+1), ∀ r, 17 ≤ r → r ≤ 10000 →
      ∀ c ≤ a, 2*c ≤ r →
      n + n/20 + C*(Nat.sqrt n+1) + 2*(a*(n-a)) + 2*(r*(Δ+1)-1) <
        (a-c)*(r-c) := by
  let B := 30000*(C+1)
  obtain ⟨n₁,h₁⟩ := inertiaSquareRootReserve B
  refine ⟨max 100000 n₁,?_⟩
  intro n hn a ha ha' Δ hΔ r hr hr' c hc hcr
  have hbig : 100000 ≤ n := (le_max_left _ _).trans hn
  have hs := h₁ n ((le_max_right _ _).trans hn) (B*(Nat.sqrt n+1)) le_rfl
  have h₀ : Δ+1 ≤ (C+1)*(Nat.sqrt n+1) := by nlinarith
  have hrow := Nat.mul_le_mul hr' h₀
  have hsum : 2*(r*(Δ+1)) + C*(Nat.sqrt n+1) ≤ B*(Nat.sqrt n+1) := by
    dsimp [B]
    nlinarith
  have hgrass := Nat.mul_le_mul ha (by omega : n-a ≤ 2)
  have hcod := Nat.mul_le_mul (by omega : n-5002 ≤ a-c) (by omega : 9 ≤ r-c)
  omega

section Plane

variable {K : Type*} [Field K] {n a d : ℕ}

/-- A material plane in graph coordinates, expressed in the original
ambient coordinate order. -/
def materialGraphPlane (e : (Fin a ⊕ Fin d) ≃ Fin n)
    (T : Matrix (Fin a) (Fin d) K) : Matrix (Fin a) (Fin n) K :=
  (Matrix.fromCols (1 : Matrix (Fin a) (Fin a) K) T).submatrix id e.symm

theorem materialGraphPlane_rightInverse (e : (Fin a ⊕ Fin d) ≃ Fin n)
    (T : Matrix (Fin a) (Fin d) K) :
    ∃ R : Matrix (Fin n) (Fin a) K, materialGraphPlane e T * R = 1 := by
  let R := Matrix.fromRows (1 : Matrix (Fin a) (Fin a) K) (0 : Matrix (Fin d) (Fin a) K)
  refine ⟨R.submatrix e.symm id,?_⟩
  rw [materialGraphPlane, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  change Matrix.fromCols (1 : Matrix (Fin a) (Fin a) K) T * Matrix.fromRows 1 0 = 1
  simp [Matrix.fromCols_mul_fromRows]

/-- Every full-row-rank material plane frame is an invertible change of
basis times one of the finitely many coordinate graph charts. No plane
is selected in advance. -/
theorem exists_materialGraphPlane (A : Matrix (Fin a) (Fin n) K) (hr : A.rank = a) :
    ∃ (j : Fin a ↪ Fin n) (T : Matrix (Fin a) (Fin (n-a)) K),
      let B := A.submatrix id j
      B.det ≠ 0 ∧ A = B * materialGraphPlane (completeFirstPivot j).choose T := by
  classical
  have pivot (k : ℕ) (h : A.rank = k) :
      ∃ (i : Fin k ↪ Fin a) (j : Fin k ↪ Fin n), (A.submatrix i j).det ≠ 0 := by
    subst k
    exact existsInvertibleRectangularPivot A
  obtain ⟨i,j,hp⟩ := pivot a hr
  let B := A.submatrix id j
  let e := (completeFirstPivot j).choose
  let C := A.submatrix id (e ∘ Sum.inr)
  have hfull : B.rank = a := by
    refine le_antisymm B.rank_le_width ?_
    have hminor : (A.submatrix i j).rank = a := by simpa using Matrix.rank_of_det_ne_zero hp
    exact hminor.symm.le.trans (B.rank_submatrix_le i id)
  have hunit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hfull)))
  refine ⟨j,B⁻¹*C,hunit.ne_zero,?_⟩
  have hrec : B * Matrix.fromCols (1 : Matrix (Fin a) (Fin a) K) (B⁻¹*C) = A.submatrix id e := by
    rw [Matrix.mul_fromCols,Matrix.mul_one,Matrix.mul_nonsing_inv_cancel_left B C hunit]
    ext s t
    cases t with
    | inl t =>
      change A s (j t) = A s (e (.inl t))
      rw [(completeFirstPivot j).choose_spec]
    | inr t => rfl
  calc
    A = (A.submatrix id e).submatrix id e.symm := by
      ext s t
      change A s t = A s (e (e.symm t))
      rw [e.apply_symm_apply]
    _ = (B * Matrix.fromCols (1 : Matrix (Fin a) (Fin a) K) (B⁻¹*C)).submatrix id e.symm :=
      congrArg (fun M => M.submatrix id e.symm) hrec.symm
    _ = B * materialGraphPlane e (B⁻¹*C) :=
      (Matrix.submatrix_mul_equiv B (Matrix.fromCols 1 (B⁻¹*C)) id (Equiv.refl _) e.symm).symm

/-- Each full row basis and its graph coordinates test exactly the same
vanishing symmetric tensor, over ℝ or ℂ. -/
theorem replaceMaterialPlaneInGram {v : ℕ} (B : Matrix (Fin a) (Fin a) K) (hb : B.det ≠ 0)
    (G : Matrix (Fin a) (Fin n) K) (P : Matrix (Fin n) (Fin v) K) (D : Matrix (Fin v) (Fin v) K) :
    ((B*G)*P)*D*((B*G)*P).transpose = 0 ↔ (G*P)*D*(G*P).transpose = 0 := by
  let H := (G*P)*D*(G*P).transpose
  have he : ((B*G)*P)*D*((B*G)*P).transpose = B*H*B.transpose := by
    simp only [H, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [he]
  refine ⟨fun h => ?_, fun h => by change H = 0 at h; rw [h, Matrix.mul_zero, Matrix.zero_mul]⟩
  have hi : IsUnit B.det := isUnit_iff_ne_zero.mpr hb
  calc
    H = B⁻¹ * (B * H * B.transpose) * B.transpose⁻¹ := by
      rw [← Matrix.mul_assoc B⁻¹ (B*H) B.transpose, Matrix.nonsing_inv_mul_cancel_left B H hi]
      exact (Matrix.mul_nonsing_inv_cancel_right B.transpose H (by simpa using hi)).symm
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- Complex graph and projective sparse witness variables both carry
their full real dimensions. -/
theorem complexPlaneWitness_realDimension {v r : ℕ}
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (Δ : ℕ) (hdegree : ∀ j, (star j).card ≤ Δ+1) :
    Module.finrank ℝ ((Fin a → Fin d → ℂ) × SparseWitnessCoordinates ℂ star i z) ≤
      2*(a*d) + 2*(r*(Δ+1)-1) := by
  have h := sparseWitnessCoordinateBudget (K := ℂ) star i z Δ hdegree
  rw [Module.finrank_prod,finrank_real_of_complex (Fin a → Fin d → ℂ),
    finrank_real_of_complex (SparseWitnessCoordinates ℂ star i z)]
  have hM : Module.finrank ℂ (Fin a → Fin d → ℂ) = a*d := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun]
  rw [hM]
  omega

end Plane

/-- Real marking costs for complex regular and radical branches. Each
complex radical witness uses twice its projective complex dimension.
A quarter-root prefix pencil preserves enough rank in every branch. -/
theorem complexStalls_realDimensionBill {m S : ℕ} (rank : Fin m → ℕ) (singular : Finset (Fin m))
    (hreg : ∀ i, i ∉ singular → S/4 ≤ rank i)
    (hsing : ∀ i ∈ singular, S+3 ≤ rank i) :
    m*(S/4) + singular.card*(2*(S/4-1)) ≤ ∑ i, rank i := by
  have hpoint (i : Fin m) : S/4 + (if i ∈ singular then 2*(S/4-1) else 0) ≤ rank i := by
    by_cases h : i ∈ singular
    · have hh := hsing i h
      simp only [if_pos h]
      omega
    · simpa only [if_neg h,add_zero] using hreg i h
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  have hs : (∑ i : Fin m, if i ∈ singular then 2*(S/4-1) else 0) = singular.card*(2*(S/4-1)) := by
    simp
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,hs] using hsum

/-- The repaired stall threshold pays the n-dimensional material space,
at most four n real plane coordinates, the torus bill and any fixed
square-root overhead. It applies with the original reserve threshold. -/
theorem absoluteComplexStallRealFee (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : ℕ, n ≤ S^2 → S ≤ Nat.sqrt n+1 →
      5*n + n/20 + C*S < (32*S)*(S/4) := by
  obtain ⟨n₁,h₁⟩ := inertiaSquareRootReserve (C+24)
  refine ⟨max 100 n₁,?_⟩
  intro n hn S hs hS
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hn
  have hsmall := h₁ n ((le_max_right _ _).trans hn) ((C+24)*S) (Nat.mul_le_mul_left _ hS)
  have hround : S ≤ 4*(S/4)+3 := by omega
  have hprod := Nat.mul_le_mul_left (8*S) hround
  have hdiv := Nat.mul_div_le n 20
  nlinarith

/-- Deterministic exit of the complex-real stall argument at the
repaired thresholds. The dimension bound is uniform in the material
plane and retains the original linear leading term on a hyperplane. -/
theorem realSlice_oneTwoDirectionAbsoluteBound {v m d Δ S dropped extra Cdegree Comitted : ℕ}
    (B : Matrix (Fin m) (Fin d) ℂ)
    (F : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ)
    (hF : Function.Injective F) (star : Fin v → Finset (Fin v))
    (hdegree : ∀ i, (star i).card ≤ Δ+1)
    (hformal : ∀ c ∈ B.transpose.mulVecLin.ker,
      (F c).IsSymm ∧ (F c).rank ≤ 16 ∧ ∀ i j, j ∉ star i → F c i j = 0)
    (scores : List ((Fin d → ℂ) →ₗ[ℂ] ℂ))
    (hinventory : d ≤ m + scores.length + dropped + extra)
    (hΔ : Δ+1 ≤ Cdegree*S) (hdrop : dropped ≤ Comitted*S)
    (hstalls : largePrefixStalls (S/4) B.mulVecLin.ker scores ≤ 32*S) :
    Module.finrank ℂ (appendedKernel B.mulVecLin.ker scores) ≤
      extra + (Comitted+16*Cdegree+32)*S := by
  obtain hsmall | hlarge := restrictedHeldCount B scores (S/4)
  · simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  · have hrel := sparseHeldRelationBound B F hF star hdegree hformal
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega

section RegisteredComplex

/-- Full row rank of a real numerical table survives extension of its
coefficients to ℂ, including for the restricted numerical sublists. -/
theorem complexifyFullRowRank {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ)
    (hA : A.rank = Fintype.card I) : (A.map (algebraMap ℝ ℂ)).rank = Fintype.card I := by
  classical
  have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hA
  choose B hB using fun j : I => hs ((1 : Matrix I I ℝ).col j)
  let R : Matrix J I ℝ := fun i j => B j i
  have hR : A*R=1 := by
    ext i j
    exact congrFun (hB j) i
  have hmap : A.map (algebraMap ℝ ℂ) * R.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul,hR,Matrix.map_one _ (map_zero _) (map_one _)]
  have hle := Matrix.rank_mul_le_left (A.map (algebraMap ℝ ℂ)) (R.map (algebraMap ℝ ℂ))
  rw [hmap,Matrix.rank_one] at hle
  exact le_antisymm (A.map (algebraMap ℝ ℂ)).rank_le_card_height hle

variable {v r a n d : ℕ} {O A B L R U J : Type*} [Fintype O] [Fintype A] [Fintype B]
  [Fintype L] [Fintype R] [Fintype U] [Fintype J]

/-- On every complex material graph, complexifying the true register
variations supplies the entire effective Gram sample for the given
sparse pivot. Only the *original real* elected minor ranks occur in the
input. This is the complex variation used before taking the real slice. -/
theorem registeredComplexGraphEffective_surjective
    (plane : (Fin a ⊕ Fin d) ≃ Fin n) (graph : Matrix (Fin a) (Fin d) ℂ)
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (u : SparseWitnessCoordinates ℂ star i z) (ord : Fin v ≃ RegisteredNames O A B J)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (oU : Matrix O U ℝ)
    (left : Matrix A L ℝ) (right : Matrix B R ℝ)
    (hp : ((sparseWitnessRows star i z u).submatrix id i).det ≠ 0)
    (ho : let S := (Finset.univ.biUnion fun q => star (i q)).map ord.toEmbedding
          (oU.submatrix (fun j : {j : O // Sum.inl j ∈ S} => j.val) id).rank =
            Fintype.card {j : O // Sum.inl j ∈ S})
    (hl : let S := (Finset.univ.biUnion fun q => star (i q)).map ord.toEmbedding
          (left.submatrix (fun j : {j : A // Sum.inr (Sum.inl j) ∈ S} => j.val) id).rank =
            Fintype.card {j : A // Sum.inr (Sum.inl j) ∈ S})
    (hr : let S := (Finset.univ.biUnion fun q => star (i q)).map ord.toEmbedding
          (right.submatrix (fun j : {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S} => j.val) id).rank =
            Fintype.card {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S}) :
    let f := algebraMap ℝ ℂ
    let samples := registerSynthesis (oL.map f) (oR.map f) (oU.map f) (left.map f) (right.map f)
    Function.Surjective (fun raw : RegisteredInputs L R U J → Fin n → ℂ =>
      materialGraphPlane plane graph * (Matrix.of fun b j => samples raw (ord j) b) *
        (sparseWitnessRows star i z u).transpose) := by
  classical
  let G := materialGraphPlane plane graph
  let D := sparseWitnessRows star i z u
  let S := (Finset.univ.biUnion fun q => star (i q)).map ord.toEmbedding
  let f := algebraMap ℝ ℂ
  let samples := registerSynthesis (J := J) (d := n) (oL.map f) (oR.map f) (oU.map f) (left.map f) (right.map f)
  change Function.Surjective (fun raw : RegisteredInputs L R U J → Fin n → ℂ =>
    G * (Matrix.of fun b j => samples raw (ord j) b) * D.transpose)
  intro Y
  obtain ⟨V,hV⟩ := materialGraphPlane_rightInverse plane graph
  obtain ⟨Z,hZ,_⟩ := sparseSampleLiftOnPivot i D hp (V*Y)
  let target : RegisteredNames O A B J → Fin n → ℂ := fun j b => Z b (ord.symm j)
  obtain ⟨raw,hraw⟩ := registerSynthesis_freeOn (oL.map f) (oR.map f) (oU.map f)
    (left.map f) (right.map f) S (complexifyFullRowRank _ ho)
    (complexifyFullRowRank _ hl) (complexifyFullRowRank _ hr) target
  let P := Matrix.of (fun b j => samples raw (ord j) b)
  have he : P * D.transpose = Z * D.transpose := by
    ext b q
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ star (i q)
    · have hmem : ord j ∈ S :=
        Finset.mem_map.mpr ⟨j,Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,hj⟩,rfl⟩
      have hentry : P b j = Z b j := by
        change samples raw (ord j) b = Z b j
        calc
          _ = target (ord j) b := congrFun (hraw (ord j) hmem) b
          _ = Z b j := congrArg (Z b) (ord.symm_apply_apply j)
      rw [hentry]
    · simp [D,sparseWitnessRows,hj]
  refine ⟨raw,?_⟩
  change G*P*D.transpose = Y
  rw [Matrix.mul_assoc,he,hZ,← Matrix.mul_assoc,hV,Matrix.one_mul]

end RegisteredComplex

end CriticalEmbedding.Coefficients
