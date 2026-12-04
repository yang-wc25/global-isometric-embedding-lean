import CriticalEmbedding.Incidence.SparseNull
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The short first-kernel reduction

The matrix P is fixed throughout each result. The dimension hypotheses on
its supported kernels are the local conclusions required from the separate
jet tests in manuscript lines 361–365.
-/

namespace CriticalEmbedding.Incidence.Funded

open Matrix

variable {ι κ : Type*} [Fintype ι]

/-- The actual first kernel cut out on a given set of elementary coordinates. -/
def supportedFirstKernel (P : Matrix κ ι ℝ) (S : Set ι) : Submodule ℝ (ι → ℝ) where
  carrier := {x | P.mulVec x = 0 ∧ ∀ i ∉ S, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hsx⟩ ⟨hy, hsy⟩
    exact ⟨by rw [Matrix.mulVec_add, hx, hy, add_zero],
      fun i hi => by simp [hsx i hi, hsy i hi]⟩
  smul_mem' := by
    rintro c x ⟨hx, hsx⟩
    exact ⟨by rw [Matrix.mulVec_smul, hx, smul_zero],
      fun i hi => by simp [hsx i hi]⟩

omit [Fintype ι] in
private theorem isSymm_of_semidefinite (D : Matrix ι ι ℝ)
    (hD : D.PosSemidef ∨ (-D).PosSemidef) : D.IsSymm := by
  rcases hD with hp | hn
  · exact Matrix.isHermitian_iff_isSymm.mp hp.isHermitian
  · have h := Matrix.isHermitian_iff_isSymm.mp hn.isHermitian
    apply Matrix.ext
    intro i j
    simpa using h.apply i j

/-- The full column image of a semidefinite null lies in the supported
first kernel. The support bound refers to D before material substitution. -/
theorem range_le_supportedFirstKernel_of_semidefinite_null
    (P : Matrix κ ι ℝ) (D : Matrix ι ι ℝ) (S : Set ι)
    (hD : D.PosSemidef ∨ (-D).PosSemidef)
    (hzero : P * D * P.transpose = 0)
    (hcols : ∀ j ∉ S, ∀ i, D i j = 0) :
    LinearMap.range D.mulVecLin ≤ supportedFirstKernel P S := by
  have hsym := isSymm_of_semidefinite D hD
  have hPD := (semidefinite_congruence_zero_iff P D hD).mp hzero
  rintro _ ⟨x, rfl⟩
  constructor
  · change P.mulVec (D.mulVec x) = 0
    rw [Matrix.mulVec_mulVec, hPD, Matrix.zero_mulVec]
  · intro j hj
    change D.mulVec x j = 0
    have hz (i : ι) : D j i = 0 := (hsym.apply i j).trans (hcols j hj i)
    simp [Matrix.mulVec, dotProduct, hz]

/-- A genuine one-dimensional bound on the indicated first kernel bounds
the formal rank in the semidefinite case. -/
theorem rank_le_one_of_semidefinite_short_null
    (P : Matrix κ ι ℝ) (D : Matrix ι ι ℝ) (S : Set ι)
    (hD : D.PosSemidef ∨ (-D).PosSemidef) (hzero : P * D * P.transpose = 0)
    (hcols : ∀ j ∉ S, ∀ i, D i j = 0)
    (hdim : Module.finrank ℝ (supportedFirstKernel P S) ≤ 1) : D.rank ≤ 1 :=
  (Submodule.finrank_mono
    (range_le_supportedFirstKernel_of_semidefinite_null P D S hD hzero hcols)).trans hdim

/-- A real symmetric matrix of rank at most one is a symmetric product,
with one factor in its genuine column range. Includes the zero matrix. -/
theorem exists_symProduct_of_rank_le_one (D : Matrix ι ι ℝ)
    (hsym : D.IsSymm) (hr : D.rank ≤ 1) :
    ∃ u v : ι → ℝ, u ∈ LinearMap.range D.mulVecLin ∧ D = symProduct u v := by
  classical
  let L := LinearMap.range D.mulVecLin
  have hdim : Module.finrank ℝ L ≤ 1 := hr
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp hdim
  have hc (j : ι) : D.col j ∈ L := by
    change D.col j ∈ LinearMap.range D.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose v hv using fun j => hw (⟨D.col j, hc j⟩ : L)
  have hentry (i j : ι) : D i j = v j * (w : ι → ℝ) i :=
    (congrArg (fun z : L => (z : ι → ℝ) i) (hv j)).symm
  refine ⟨w, v, w.property, ?_⟩
  ext i j
  change D i j = ((w : ι → ℝ) i * v j + v i * (w : ι → ℝ) j) / 2
  calc
    D i j = (D i j + D j i) / 2 := by rw [hsym.apply i j]; ring
    _ = _ := by rw [hentry i j, hentry j i]; ring

/-- The semidefinite branch gives a genuine nonzero first factor, supported
in S, together with a second factor supported on that same set. -/
theorem exists_short_factor_of_semidefinite_null
    (P : Matrix κ ι ℝ) (D : Matrix ι ι ℝ) (S : Set ι) (hne : D ≠ 0)
    (hD : D.PosSemidef ∨ (-D).PosSemidef) (hzero : P * D * P.transpose = 0)
    (hcols : ∀ j ∉ S, ∀ i, D i j = 0)
    (hdim : Module.finrank ℝ (supportedFirstKernel P S) ≤ 1) :
    D.rank ≤ 1 ∧ ∃ u v : ι → ℝ, D = symProduct u v ∧ u ≠ 0 ∧ v ≠ 0 ∧
      u ∈ supportedFirstKernel P S ∧ ∀ j ∉ S, v j = 0 := by
  have hr := rank_le_one_of_semidefinite_short_null P D S hD hzero hcols hdim
  obtain ⟨u, v, huRange, heq⟩ := exists_symProduct_of_rank_le_one D (isSymm_of_semidefinite D hD) hr
  have hprod : symProduct u v ≠ 0 := fun h => hne (heq.trans h)
  have hu := fun hz => hprod ((symProduct_eq_zero_iff u v).mpr (Or.inl hz))
  have hv := fun hz => hprod ((symProduct_eq_zero_iff u v).mpr (Or.inr hz))
  refine ⟨hr, u, v, heq, hu, hv,
    range_le_supportedFirstKernel_of_semidefinite_null P D S hD hzero hcols huRange, ?_⟩
  intro j hj
  exact ((symProduct_zero_column_iff u v hu hv j).mp (heq ▸ hcols j hj)).2

/-- Uniform fixed-P reduction for a nonzero real symmetric matrix. The rank
bound and the supported-kernel test are the two independent pointwise inputs. -/
theorem exists_short_factor_of_null
    (P : Matrix κ ι ℝ) (D : Matrix ι ι ℝ) (S : Set ι)
    (hsym : D.IsSymm) (hr : D.rank ≤ 2) (hne : D ≠ 0)
    (hzero : P * D * P.transpose = 0) (hcols : ∀ j ∉ S, ∀ i, D i j = 0)
    (hdim : Module.finrank ℝ (supportedFirstKernel P S) ≤ 1) :
    ∃ u v : ι → ℝ, D = symProduct u v ∧ u ≠ 0 ∧ v ≠ 0 ∧
      u ∈ supportedFirstKernel P S ∧ ∀ j ∉ S, v j = 0 := by
  by_cases hsign : D.PosSemidef ∨ (-D).PosSemidef
  · exact (exists_short_factor_of_semidefinite_null P D S hne hsign hzero hcols hdim).2
  obtain ⟨u, v, hu, hv, heq, hPu, hsupport⟩ :=
    exists_kernel_factor_of_indefinite_null P D hsym hr
      (fun h => hsign (Or.inl h)) (fun h => hsign (Or.inr h)) hzero
  exact ⟨u, v, heq, hu, hv, ⟨hPu, fun j hj => ((hsupport j).mp (hcols j hj)).1⟩,
    fun j hj => ((hsupport j).mp (hcols j hj)).2⟩

theorem supportedFirstKernel_mono (P : Matrix κ ι ℝ) {S T : Set ι} (h : S ⊆ T) :
    supportedFirstKernel P S ≤ supportedFirstKernel P T := by
  rintro x ⟨hx, hs⟩
  exact ⟨hx, fun i hi => hs i (fun hS => hi (h hS))⟩

/-- Two short first nulls for the same P have the same projective class
when the actual first kernel on the union of the supports has dimension at
most one. No comparison of unrelated pointwise elections occurs. -/
theorem proportional_of_supported_kernel_union
    (P : Matrix κ ι ℝ) (S T : Set ι) (u v : ι → ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (huS : u ∈ supportedFirstKernel P S) (hvT : v ∈ supportedFirstKernel P T)
    (hdim : Module.finrank ℝ (supportedFirstKernel P (S ∪ T)) ≤ 1) :
    ∃ c : ℝ, c ≠ 0 ∧ v = c • u := by
  let L := supportedFirstKernel P (S ∪ T)
  let U : L := ⟨u, supportedFirstKernel_mono P Set.subset_union_left huS⟩
  let V : L := ⟨v, supportedFirstKernel_mono P Set.subset_union_right hvT⟩
  have hU : U ≠ 0 := fun he => hu (congrArg Subtype.val he)
  let : Nontrivial L := ⟨⟨U, 0, hU⟩⟩
  have hdim' : Module.finrank ℝ L = 1 := Nat.le_antisymm hdim (Module.finrank_pos (R := ℝ) (M := L))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim' hU V
  have he : c • u = v := congrArg Subtype.val hc
  refine ⟨c, ?_, he.symm⟩
  rintro rfl
  exact hv (by simpa using he.symm)

/-- Two actual low-rank null matrices at the same material point share
one fixed, nonzero first factor. Only one dimension bound is charged, on
the union of their genuine column supports. -/
theorem exists_shared_factor_of_two_nulls
    (P : Matrix κ ι ℝ) (D E : Matrix ι ι ℝ) (S T : Set ι)
    (hsD : D.IsSymm) (hrD : D.rank ≤ 2) (hnD : D ≠ 0)
    (hsE : E.IsSymm) (hrE : E.rank ≤ 2) (hnE : E ≠ 0)
    (hPD : P * D * P.transpose = 0) (hPE : P * E * P.transpose = 0)
    (hcolD : ∀ j ∉ S, ∀ i, D i j = 0) (hcolE : ∀ j ∉ T, ∀ i, E i j = 0)
    (hdim : Module.finrank ℝ (supportedFirstKernel P (S ∪ T)) ≤ 1) :
    ∃ u v w : ι → ℝ, u ≠ 0 ∧ P.mulVec u = 0 ∧
      D = symProduct u v ∧ E = symProduct u w := by
  have hS : Module.finrank ℝ (supportedFirstKernel P S) ≤ 1 :=
    (Submodule.finrank_mono (supportedFirstKernel_mono P Set.subset_union_left)).trans hdim
  have hT : Module.finrank ℝ (supportedFirstKernel P T) ≤ 1 :=
    (Submodule.finrank_mono (supportedFirstKernel_mono P Set.subset_union_right)).trans hdim
  obtain ⟨u, v, hD, hu, _, huS, _⟩ :=
    exists_short_factor_of_null P D S hsD hrD hnD hPD hcolD hS
  obtain ⟨u', w, hE, hu', _, hu'T, _⟩ :=
    exists_short_factor_of_null P E T hsE hrE hnE hPE hcolE hT
  obtain ⟨c, _, hc⟩ := proportional_of_supported_kernel_union P S T u u' hu hu' huS hu'T hdim
  refine ⟨u, v, c • w, hu, huS.1, hD, ?_⟩
  rw [hE, hc]
  ext i j
  change ((c * u i) * w j + w i * (c * u j)) / 2 =
    (u i * (c * w j) + (c * w i) * u j) / 2
  ring

/-- Choose the first factor once from one nonzero relation at the point.
That factor represents every relation in the family, including the zero
ones. For each comparison the union test uses the same anchored support. -/
theorem exists_shared_factor_for_null_family {J : Type*}
    (P : Matrix κ ι ℝ) (D : J → Matrix ι ι ℝ) (S : J → Set ι)
    (anchor : J) (hanchor : D anchor ≠ 0)
    (hsym : ∀ j, (D j).IsSymm) (hrank : ∀ j, (D j).rank ≤ 2)
    (hzero : ∀ j, P * D j * P.transpose = 0)
    (hcols : ∀ j k, k ∉ S j → ∀ i, D j i k = 0)
    (hunion : ∀ j, D j ≠ 0 →
      Module.finrank ℝ (supportedFirstKernel P (S anchor ∪ S j)) ≤ 1) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ u ∈ supportedFirstKernel P (S anchor) ∧
      ∀ j, ∃ v : ι → ℝ, D j = symProduct u v := by
  have hanchorDim : Module.finrank ℝ (supportedFirstKernel P (S anchor)) ≤ 1 :=
    (Submodule.finrank_mono (supportedFirstKernel_mono P Set.subset_union_left)).trans
      (hunion anchor hanchor)
  obtain ⟨u, _, _, hu, _, huS, _⟩ := exists_short_factor_of_null P (D anchor) (S anchor)
    (hsym anchor) (hrank anchor) hanchor (hzero anchor) (hcols anchor) hanchorDim
  refine ⟨u, hu, huS, ?_⟩
  intro j
  by_cases hj : D j = 0
  · exact ⟨0, hj.trans ((symProduct_eq_zero_iff _ _).mpr (Or.inr rfl)).symm⟩
  have hjDim : Module.finrank ℝ (supportedFirstKernel P (S j)) ≤ 1 :=
    (Submodule.finrank_mono (supportedFirstKernel_mono P Set.subset_union_right)).trans (hunion j hj)
  obtain ⟨u', v, hD, hu', _, hu'S, _⟩ := exists_short_factor_of_null P (D j) (S j)
    (hsym j) (hrank j) hj (hzero j) (hcols j) hjDim
  obtain ⟨c, _, hc⟩ := proportional_of_supported_kernel_union P (S anchor) (S j) u u'
    hu hu' huS hu'S (hunion j hj)
  refine ⟨c • v, ?_⟩
  rw [hD, hc]
  ext i k
  change ((c * u i) * v k + v i * (c * u k)) / 2 =
    (u i * (c * v k) + (c * v i) * u k) / 2
  ring

end CriticalEmbedding.Incidence.Funded
