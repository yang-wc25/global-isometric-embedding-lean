import CriticalEmbedding.SignedPencils.P03.HighCorankSignedDescent
import CriticalEmbedding.Stress.KernelSurjectivityPersistence

/-!
# Preserving the actual Schur normal derivative across a rank change

The output spaces of the normal blocks vary with the kernel and cokernel.
Adjoining the two row and column change directions gives a map into the
fixed full operator space. Its surjectivity is equivalent to that of the
given angular directions on the true normal block at each point. Applying
openness in the fixed spaces makes the exact-corank descent transverse
at the new points, using the same allowed real slice.
-/

noncomputable section
open Module Set Filter Topology GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01

namespace CriticalEmbedding.SignedPencils.P03

variable {V W P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem split_zero_normal_block (B F : V →L[ℝ] W) (hF : rankQNormalBlock B F = 0) :
    ∃ U : W →L[ℝ] W, ∃ A : V →L[ℝ] V, F = U.comp B + B.comp A := by
  have hker (k : B.ker) : F (k : V) ∈ B.range := by
    have h : B.rangeᗮ.orthogonalProjectionOnto (F (k : V)) = 0 :=
      DFunLike.congr_fun hF k
    have hn : B.rangeᗮ.starProjection (F (k : V)) = 0 := congrArg Subtype.val h
    have hs := B.range.starProjection_add_starProjection_orthogonal (F (k : V))
    rw [hn, add_zero] at hs
    rw [← hs]
    exact (B.range.orthogonalProjectionOnto (F (k : V))).property
  let U := (F.comp (rankQRangeSection B)).comp B.range.orthogonalProjectionOnto
  have hU (v : V) : U (B v) = F (rankQRangeSection B (B.rangeRestrict v)) := by
    have h := B.range.orthogonalProjectionOnto_mem_subspace_eq_self (B.rangeRestrict v)
    change F (rankQRangeSection B (B.range.orthogonalProjectionOnto (B v))) = _
    exact congrArg (fun z : B.range => F (rankQRangeSection B z)) h
  let M := F - U.comp B
  have hM (v : V) : M v ∈ B.range := by
    change F v - U (B v) ∈ B.range
    rw [hU, ← map_sub]
    exact hker (rankQKernelProjection B v)
  let A := (rankQRangeSection B).comp (M.codRestrict B.range hM)
  have hBA : B.comp A = M := by
    apply ContinuousLinearMap.ext
    intro v
    exact rankQRangeSection_apply B ((M.codRestrict B.range hM) v)
  refine ⟨U, A, ?_⟩
  rw [hBA]
  dsimp only [M]
  abel

private def orbitPacket (B : V →L[ℝ] W) (D : P →L[ℝ] (V →L[ℝ] W)) :
    (P × ((W →L[ℝ] W) × (V →L[ℝ] V))) →L[ℝ] (V →L[ℝ] W) :=
  let proj := ContinuousLinearMap.snd ℝ P ((W →L[ℝ] W) × (V →L[ℝ] V))
  let left := (ContinuousLinearMap.fst ℝ (W →L[ℝ] W) (V →L[ℝ] V)).comp proj
  let right := (ContinuousLinearMap.snd ℝ (W →L[ℝ] W) (V →L[ℝ] V)).comp proj
  D.comp (ContinuousLinearMap.fst ℝ P _) +
    ((ContinuousLinearMap.compL ℝ V W W).flip B).comp left +
    ((ContinuousLinearMap.compL ℝ V V W) B).comp right

private theorem normal_surjective_iff_orbitPacket (B : V →L[ℝ] W) (D : P →L[ℝ] (V →L[ℝ] W)) :
    Function.Surjective ((rankQNormalBlock B).comp D) ↔ Function.Surjective (orbitPacket B D) := by
  constructor
  · intro h F
    obtain ⟨p, hp⟩ := h (rankQNormalBlock B F)
    have hn : rankQNormalBlock B (F - D p) = 0 := by
      change rankQNormalBlock B (D p) = rankQNormalBlock B F at hp
      rw [map_sub, hp, sub_self]
    obtain ⟨U, A, hsplit⟩ := split_zero_normal_block B (F - D p) hn
    refine ⟨(p,U,A), ?_⟩
    change D p + U.comp B + B.comp A = F
    rw [add_assoc, ← hsplit]
    abel
  · intro h M
    obtain ⟨F, hF⟩ := rankQNormalBlock_surjective B M
    obtain ⟨⟨p, U, A⟩, hp⟩ := h F
    have hleft : rankQNormalBlock B (U.comp B) = 0 := by
      apply ContinuousLinearMap.ext
      intro k
      change B.rangeᗮ.orthogonalProjectionOnto (U (B (k : V))) = 0
      rw [show B (k : V) = 0 from k.property, map_zero, map_zero]
    have hright : rankQNormalBlock B (B.comp A) = 0 := by
      apply ContinuousLinearMap.ext
      intro k
      change B.rangeᗮ.orthogonalProjectionOnto (B (A (k : V))) = 0
      exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        (B.range.le_orthogonal_orthogonal ⟨A (k : V), rfl⟩)
    have he := congrArg (rankQNormalBlock B) hp
    change rankQNormalBlock B (D p + U.comp B + B.comp A) = rankQNormalBlock B F at he
    rw [map_add, map_add, hleft, hright, add_zero, add_zero, hF] at he
    exact ⟨p, he⟩

/-- The surjective angular normal condition is open in the actual operator.
No local constancy of its kernel or cokernel dimension is required. -/
theorem isOpen_surjective_angular_normal (D : P →L[ℝ] (V →L[ℝ] W)) :
    IsOpen {B : V →L[ℝ] W | Function.Surjective ((rankQNormalBlock B).comp D)} := by
  have hc : Continuous (fun B : V →L[ℝ] W => orbitPacket B D) :=
    (continuous_const.add ((ContinuousLinearMap.compL ℝ V W W).flip.continuous.clm_comp
      continuous_const)).add ((ContinuousLinearMap.compL ℝ V V W).continuous.clm_comp continuous_const)
  have heq : {B : V →L[ℝ] W | Function.Surjective ((rankQNormalBlock B).comp D)} =
      (fun B => orbitPacket B D) ⁻¹' {F | Function.Surjective F} :=
    Set.ext fun B => normal_surjective_iff_orbitPacket B D
  rw [heq]
  exact CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage hc

/-- The decomposition is invariant under a general change of target
coordinates; its operator expression avoids choosing cokernel frames. -/
theorem angular_normal_surjective_iff_decomposition (B : V →L[ℝ] W)
    (D : P →L[ℝ] (V →L[ℝ] W)) :
    Function.Surjective ((rankQNormalBlock B).comp D) ↔
      ∀ F : V →L[ℝ] W, ∃ p : P, ∃ U : W →L[ℝ] W, ∃ A : V →L[ℝ] V,
        D p + U.comp B + B.comp A = F := by
  rw [normal_surjective_iff_orbitPacket]
  constructor
  · intro h F
    obtain ⟨⟨p,U,A⟩,hp⟩ := h F
    exact ⟨p,U,A,hp⟩
  · intro h F
    obtain ⟨p,U,A,hp⟩ := h F
    exact ⟨(p,U,A),hp⟩

/-- The operator and its entire angular derivative family may vary
simultaneously, including across changes of kernel dimension. -/
theorem isOpen_surjective_angular_normal_pair :
    IsOpen {z : (V →L[ℝ] W) × (P →L[ℝ] (V →L[ℝ] W)) |
      Function.Surjective ((rankQNormalBlock z.1).comp z.2)} := by
  have hc : Continuous (fun z : (V →L[ℝ] W) × (P →L[ℝ] (V →L[ℝ] W)) =>
      orbitPacket z.1 z.2) :=
    ((continuous_snd.clm_comp continuous_const).add
      (((ContinuousLinearMap.compL ℝ V W W).flip.continuous.comp continuous_fst).clm_comp continuous_const)).add
      (((ContinuousLinearMap.compL ℝ V V W).continuous.comp continuous_fst).clm_comp continuous_const)
  have hset : {z : (V →L[ℝ] W) × (P →L[ℝ] (V →L[ℝ] W)) |
      Function.Surjective ((rankQNormalBlock z.1).comp z.2)} =
      (fun z => orbitPacket z.1 z.2) ⁻¹' {F | Function.Surjective F} :=
    Set.ext fun z => normal_surjective_iff_orbitPacket z.1 z.2
  rw [hset]
  exact CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage hc

variable {X S E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ P]

/-- Each point of the opened real arc uses its own true kernel and cokernel
for the Schur normal, while the permitted angular variation L is fixed. -/
theorem physical_signed_transverse_exact_corank_arc
    {k r : ℕ} (hr : r ≤ k) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (C : S →L[ℝ] E) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X)
    (ξ₀ : StrongDual ℝ X) (L : P →L[ℝ] StrongDual ℝ X) (τ : C.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C ξ₀ ξ₀ τ)
    (hhigh : finrank ℝ (mixedStressPencil j C ξ₀).ker = k)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C ξ₀)).comp
      ((mixedStressRieszPencil j C).comp L))) :
    ∃ γ : ℝ → P, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      let ξ := ξ₀ + L (γ t)
      finrank ℝ (mixedStressPencil j C ξ).ker = r ∧
        0 < s * mixedStressPencil j C ξ ξ τ ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C ξ)).comp
          ((mixedStressRieszPencil j C).comp L)) := by
  obtain ⟨γ, hγ₀, hγ, hbase⟩ := physical_signed_exact_corank_arc hr j C hC hdim ξ₀ L τ s
    hsign hhigh hn
  let D := (mixedStressRieszPencil j C).comp L
  let ξ := fun t : ℝ => ξ₀ + L (γ t)
  have hξ : ContinuousAt ξ 0 := continuousAt_const.add (L.continuous.continuousAt.comp hγ.continuousAt)
  have hξ₀ : ξ 0 = ξ₀ := by simp [ξ, hγ₀]
  have hcont : ContinuousAt (fun t => mixedStressRieszPencil j C (ξ t)) 0 :=
    (mixedStressRieszPencil j C).continuous.continuousAt.comp hξ
  have ho : ∀ᶠ t : ℝ in 𝓝 0, Function.Surjective
      ((rankQNormalBlock (mixedStressRieszPencil j C (ξ t))).comp D) :=
    hcont.eventually ((isOpen_surjective_angular_normal D).mem_nhds (by
      change Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (ξ 0))).comp D)
      rw [hξ₀]
      exact hn))
  refine ⟨γ, hγ₀, hγ, ?_⟩
  filter_upwards [hbase, ho.filter_mono nhdsWithin_le_nhds] with t ht hnormal
  exact ⟨ht.1, ht.2, hnormal⟩

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.isOpen_surjective_angular_normal
#print axioms CriticalEmbedding.SignedPencils.P03.physical_signed_transverse_exact_corank_arc
