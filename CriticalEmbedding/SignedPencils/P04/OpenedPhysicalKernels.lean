import CriticalEmbedding.SignedPencils.P03.TransverseSignedDescent
import CriticalEmbedding.SignedPencils.P04.SchurFamilyLift
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Transport of the elected kernel and cokernel planes to actual Schur nodes

The Schur kernel graph lifts the right directions. Its row counterpart uses
the same pivot elimination followed by the actual Riesz isomorphism on the
stress space. The common opening has arbitrary nominated kernel and cokernel,
so the two rows used by the phase may be chosen before opening.
-/

noncomputable section
open Module Filter Set Topology GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Phase1
open scoped InnerProductSpace ContDiff

namespace CriticalEmbedding.SignedPencils.P04

variable {V H P : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The residual covector of the actual upper pivot, on the whole codomain. -/
def schurCokernelProjection (B C : V →L[ℝ] H) : H →L[ℝ] B.rangeᗮ :=
  B.rangeᗮ.orthogonalProjectionOnto - (rankQBlockM B C).comp
    ((rankQBlockA B C).inverse.comp B.range.orthogonalProjectionOnto)

@[simp] theorem schurCokernelProjection_self (B : V →L[ℝ] H) :
    schurCokernelProjection B B = B.rangeᗮ.orthogonalProjectionOnto := by
  simp [schurCokernelProjection]

/-- The same pivot used by the right graph eliminates the original range
variables on all columns, before restricting to a kernel. -/
theorem schurCokernelProjection_apply_pencil (B C : V →L[ℝ] H)
    (hA : (rankQBlockA B C).IsInvertible) (z : V) :
    schurCokernelProjection B C (C z) = rankQSchur B C (rankQKernelProjection B z) := by
  let k := rankQKernelProjection B z
  let r := B.rangeRestrict z
  have hsplit : rankQRangeSection B r + (k : V) = z := by simp [k,r]
  have htop : B.range.orthogonalProjectionOnto (C z) = rankQBlockA B C r + rankQBlockN B C k := by
    conv_lhs => rw [← hsplit, map_add, map_add]
    rfl
  have hbot : B.rangeᗮ.orthogonalProjectionOnto (C z) = rankQBlockM B C r + rankQBlockD B C k := by
    conv_lhs => rw [← hsplit, map_add, map_add]
    rfl
  change B.rangeᗮ.orthogonalProjectionOnto (C z) -
    rankQBlockM B C ((rankQBlockA B C).inverse (B.range.orthogonalProjectionOnto (C z))) =
    rankQBlockD B C k - rankQBlockM B C ((rankQBlockA B C).inverse (rankQBlockN B C k))
  rw [htop,hbot,map_add,hA.inverse_apply_self,map_add]
  abel

/-- Actual left vectors in the ambient stress space obtained by the row
operation, with the physical fiber inner product. -/
def schurCokernelGraph (B C : V →L[ℝ] H) (a : B.rangeᗮ) : H :=
  (InnerProductSpace.toDual ℝ H).symm ((innerSL ℝ a).comp (schurCokernelProjection B C))

theorem schurCokernelGraph_inner (B C : V →L[ℝ] H) (a : B.rangeᗮ) (y : H) :
    ⟪schurCokernelGraph B C a,y⟫_ℝ = ⟪a, schurCokernelProjection B C y⟫_ℝ :=
  InnerProductSpace.toDual_symm_apply

@[simp] theorem schurCokernelGraph_self (B : V →L[ℝ] H) (a : B.rangeᗮ) :
    schurCokernelGraph B B a = (a : H) := by
  apply (InnerProductSpace.toDual ℝ H).injective
  ext y
  change ⟪schurCokernelGraph B B a,y⟫_ℝ = ⟪(a : H),y⟫_ℝ
  rw [schurCokernelGraph_inner, schurCokernelProjection_self]
  exact B.rangeᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left a y

@[simp] theorem openedKernelGraph_self (B : V →L[ℝ] H) (b : B.ker) :
    rankQKernelGraph B B b = (b : V) := by simp [rankQKernelGraph]

theorem schur_graphs_smooth_at_pivot (B C : V →L[ℝ] H) (hA : (rankQBlockA B C).IsInvertible) :
    ContDiffAt ℝ ∞ (rankQKernelGraph B) C ∧
      ContDiffAt ℝ ∞ (schurCokernelProjection B) C := by
  have hi := hA.contDiffAt_map_inverse.comp C (rankQBlockA_contDiff B).contDiffAt
  exact ⟨contDiffAt_const.sub (contDiffAt_const.clm_comp (hi.clm_comp (rankQBlockN_contDiff B).contDiffAt)),
    contDiffAt_const.sub ((rankQBlockM_contDiff B).contDiffAt.clm_comp (hi.clm_comp contDiffAt_const))⟩

/-- Both actual lifted direction fields are jointly smooth in the current
pencil and their original vectors. -/
theorem schur_lifted_pair_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (B : V →L[ℝ] H) (C : D → V →L[ℝ] H) (a : D → B.rangeᗮ) (b : D → B.ker) (x : D)
    (hC : ContDiffAt ℝ ∞ C x) (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hA : (rankQBlockA B (C x)).IsInvertible) :
    ContDiffAt ℝ ∞ (fun z => rankQKernelGraph B (C z) (b z)) x ∧
      ContDiffAt ℝ ∞ (fun z => schurCokernelGraph B (C z) (a z)) x := by
  obtain ⟨hR,hL⟩ := schur_graphs_smooth_at_pivot B (C x) hA
  let D' := (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨(hR.comp x hC).clm_apply hb, ?_⟩
  change ContDiffAt ℝ ∞ (fun z => D' ((innerSL ℝ (a z)).comp (schurCokernelProjection B (C z)))) x
  exact D'.contDiff.contDiffAt.comp x (((innerSL ℝ).contDiff.contDiffAt.comp x ha).clm_comp (hL.comp x hC))

/-- Prescribe both defect planes. The rank block is the quotient by the
right plane followed by an isomorphism onto the perpendicular of the
specified left plane. -/
theorem exists_schur_block_with_planes (B : V →L[ℝ] H)
    (heq : finrank ℝ B.ker = finrank ℝ B.rangeᗮ)
    (K : Submodule ℝ B.ker) (L : Submodule ℝ B.rangeᗮ) (hd : finrank ℝ K = finrank ℝ L) :
    ∃ Z : B.ker →L[ℝ] B.rangeᗮ, Z.ker = K ∧ Z.range = Lᗮ := by
  have hq := K.finrank_quotient_add_finrank
  have ho := L.finrank_add_finrank_orthogonal
  let e : (B.ker ⧸ K) ≃ₗ[ℝ] Lᗮ := LinearEquiv.ofFinrankEq _ _ (by omega)
  let J := Lᗮ.subtype.comp (e.toLinearMap.comp K.mkQ)
  refine ⟨J.toContinuousLinearMap,?_,?_⟩
  · ext x
    change ((e (K.mkQ x) : B.rangeᗮ) = 0) ↔ x ∈ K
    change (Lᗮ.subtype (e (K.mkQ x)) = 0) ↔ x ∈ K
    rw [map_eq_zero_iff _ Lᗮ.subtype_injective, map_eq_zero_iff _ e.injective]
    exact Submodule.Quotient.mk_eq_zero K
  · change J.range = Lᗮ
    apply le_antisymm
    · rintro _ ⟨k,rfl⟩
      exact (e (K.mkQ k)).property
    · intro y hy
      obtain ⟨q,hq'⟩ := e.surjective (⟨y,hy⟩ : Lᗮ)
      obtain ⟨k,hk⟩ := K.mkQ_surjective q
      exact ⟨k,by change (e (K.mkQ k) : B.rangeᗮ) = y; rw [hk,hq']⟩

open scoped Matrix.Norms.Frobenius in
/-- In the actual allowed pencil, any named right/left pair of equally
dimensional planes occurs along a smooth opening. The lifted vectors
annihilate the full opened operator on their respective sides, and the
true normal is still onto. At zero the two lifts return their original
physical vectors. -/
theorem open_prescribed_physical_planes (B : V →L[ℝ] H)
    (D : P →L[ℝ] (V →L[ℝ] H)) (honto : Function.Surjective ((rankQNormalBlock B).comp D))
    (heq : finrank ℝ B.ker = finrank ℝ B.rangeᗮ)
    (K : Submodule ℝ B.ker) (L : Submodule ℝ B.rangeᗮ) (hd : finrank ℝ K = finrank ℝ L) :
    ∃ γ : ℝ → P, γ 0 = 0 ∧ ContDiffAt ℝ ∞ γ 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), let C := B + D (γ s)
        finrank ℝ C.ker = finrank ℝ K ∧ Function.Surjective ((rankQNormalBlock C).comp D) ∧
        (∀ k ∈ K, C (rankQKernelGraph B C k) = 0) ∧
        (∀ a ∈ L, ∀ z, ⟪schurCokernelGraph B C a,C z⟫_ℝ = 0) ∧
        (∀ k, ContDiffAt ℝ ∞ (fun t => rankQKernelGraph B (B + D (γ t)) k) s) ∧
        (∀ a, ContDiffAt ℝ ∞ (fun t => schurCokernelGraph B (B + D (γ t)) a) s) := by
  obtain ⟨Z,hK,hL⟩ := exists_schur_block_with_planes B heq K L hd
  let S := fun x : P => rankQSchur B (B + D x)
  have hA : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let k := finrank ℝ B.ker
  let b := finBasis ℝ B.ker
  let c := finBasisOfFinrankEq ℝ B.rangeᗮ heq.symm
  let e := schurOperatorCoordinates B b c
  let T := e.toContinuousLinearMap.comp ((rankQNormalBlock B).comp D)
  let coord := fun x : P => e (S x)
  obtain ⟨h0,ha,hd'⟩ := actual_pencil_schur_data B b c D
  obtain ⟨_,φ,ε,hε,_,hφ₀,_,hφan,hright,_⟩ :=
    exists_analytic_submersion_chart coord T h0 ha hd' (e.surjective.comp honto)
  let line : ℝ →L[ℝ] Matrix (Fin k) (Fin k) ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (e Z)
  let z : ℝ →L[ℝ] Matrix (Fin k) (Fin k) ℝ × (Fin (finrank ℝ T.ker) → ℝ) := line.prod 0
  let γ := φ ∘ z
  have hγ₀ : γ 0 = 0 := by simp [γ,hφ₀]
  have hball : ∀ᶠ s in 𝓝 (0:ℝ), z s ∈ Metric.ball 0 ε :=
    z.continuous.continuousAt.eventually (by rw [map_zero]; exact Metric.ball_mem_nhds 0 hε)
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ γ s ∧ S (γ s) = s • Z := by
    filter_upwards [hball] with s hs
    refine ⟨((hφan (z s) hs).comp (z.analyticAt s)).contDiffAt,?_⟩
    apply e.injective
    rw [map_smul]
    exact congrArg Prod.fst (hright (z s) hs)
  have hγ := hnear.self_of_nhds.1
  let C := fun s => B + D (γ s)
  have hc₀ : C 0 = B := by simp [C,hγ₀]
  have hc : ContinuousAt C 0 := continuousAt_const.add (D.continuous.continuousAt.comp hγ.continuousAt)
  have htC : Tendsto C (𝓝 0) (𝓝 B) := by simpa only [hc₀] using hc.tendsto
  have hinv : ∀ᶠ s in 𝓝 (0:ℝ), (rankQBlockA B (C s)).IsInvertible :=
    (((rankQBlockA_contDiff B).continuous.continuousAt (x := B)).tendsto.comp htC).eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hA)
  have hn : ∀ᶠ s in 𝓝 (0:ℝ), Function.Surjective ((rankQNormalBlock (C s)).comp D) :=
    htC.eventually ((isOpen_surjective_angular_normal D).mem_nhds honto)
  refine ⟨γ,hγ₀,hγ,?_⟩
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hinv.filter_mono nhdsWithin_le_nhds,
    hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hpiv hn hs₀
  have hs' : s ≠ 0 := hs₀
  have hSch : rankQSchur B (C s) = s • Z := hs.2
  have hk' : (rankQSchur B (C s)).ker = K := by
    rw [hSch,← hK]
    ext k
    change s • Z k = 0 ↔ Z k = 0
    simp [hs']
  have hsm : ContDiffAt ℝ ∞ C s := contDiffAt_const.add (D.contDiff.contDiffAt.comp s hs.1)
  refine ⟨(rankQSchurKernelEquiv B (C s) hpiv).finrank_eq.symm.trans (congrArg (fun W : Submodule ℝ B.ker => finrank ℝ W) hk'),
    hn,fun k hk => (rankQKernelGraph_mem_ker_iff B (C s) hpiv k).mpr (show k ∈ (rankQSchur B (C s)).ker by rwa [hk']),?_,?_,?_⟩
  · intro a ha z
    rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil _ _ hpiv,hSch]
    have hz : Z (rankQKernelProjection B z) ∈ Lᗮ := hL ▸ ⟨_,rfl⟩
    change ⟪a,s • Z (rankQKernelProjection B z)⟫_ℝ = 0
    have hz₀ : ⟪a,Z (rankQKernelProjection B z)⟫_ℝ = 0 := (L.mem_orthogonal _).mp hz a ha
    rw [real_inner_smul_right,hz₀,mul_zero]
  · intro k
    exact (schur_lifted_pair_smooth B C (fun _ => (0 : B.rangeᗮ)) (fun _ => k) s hsm
      contDiffAt_const contDiffAt_const hpiv).1
  · intro a
    exact (schur_lifted_pair_smooth B C (fun _ => a) (fun _ => (0 : B.ker)) s hsm
      contDiffAt_const contDiffAt_const hpiv).2

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.open_prescribed_physical_planes
#print axioms CriticalEmbedding.SignedPencils.P04.schurCokernelProjection_apply_pencil
