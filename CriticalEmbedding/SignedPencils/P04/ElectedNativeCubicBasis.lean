import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling
import CriticalEmbedding.SignedPencils.P04.GlobalInstalledMarkElection
import CriticalEmbedding.SignedPencils.P04.InstalledVelocityPhase

/-! # The elected cubic rows in the native spectral source

The 96 elected stresses already form a basis of the entire physical left
kernel. Taking the reciprocal basis makes the spectral source read exactly
these stresses, including their order and normalization.
-/

noncomputable section
open Set Filter Topology Module Submodule Matrix GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Elementwise ContDiff InnerProductSpace

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] [Fintype ι] [DecidableEq ι]

local notation "Cov" => StrongDual ℝ V

theorem exists_native_target_reading_elected_stresses {r : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C : S →L[ℝ] N) (hon : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (u : Cov) (hr : finrank ℝ (mixedStressPencil j C u).ker = r) (Q : Fin r → S)
    (hQ : ∀ k, Q k ∈ C.ker ∧ ∀ v, mixedStressCovector j u v (Q k) = 0) (hi : LinearIndependent ℝ Q) :
    ∃ target : Basis (Fin r) ℝ (mixedStressRieszPencil j C u).rangeᗮ, ∀ k,
      (((InnerProductSpace.toDual ℝ C.ker).symm
        (((target.coord k).toContinuousLinearMap).comp (mixedStressRieszPencil j C u).rangeᗮ.orthogonalProjectionOnto)) : S) = Q k := by
  classical
  let B := mixedStressRieszPencil j C u
  let A := B.rangeᗮ
  let v : Fin r → A := fun k => ⟨⟨Q k,(hQ k).1⟩,(B.range.mem_orthogonal _).mpr (by
    rintro _ ⟨w,rfl⟩
    exact (show ⟪B w,(⟨Q k,(hQ k).1⟩ : C.ker)⟫_ℝ = mixedStressCovector j u w (Q k) from
      InnerProductSpace.toDual_symm_apply).trans ((hQ k).2 w))⟩
  let F := Fintype.linearCombination ℝ v
  have hvi : LinearIndependent ℝ v := LinearIndependent.of_comp (C.ker.subtype.comp A.subtype) hi
  have hin : Function.Injective F := linearIndependent_iff_injective_fintypeLinearCombination.mp hvi
  have hd : finrank ℝ (Fin r → ℝ) = finrank ℝ A := by
    rw [show finrank ℝ A = r from (mixedStress_right_left_finrank j C hon hdim u).symm.trans hr]
    simp
  let eqv := LinearEquiv.ofBijective F ⟨hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F) hd).mp hin⟩
  let L := (Pi.basisFun ℝ (Fin r)).map eqv
  have hL (k : Fin r) : L k = v k := by
    change Fintype.linearCombination ℝ v ((Pi.basisFun ℝ (Fin r)) k) = v k
    rw [Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul]
  refine ⟨reciprocalStressBasis L,?_⟩
  intro k
  rewrite [reciprocalStressBasis_row,hL]
  rfl

set_option maxHeartbeats 1200000 in
private theorem native_center_at_actual_rows
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ V)
    (C : S →L[ℝ] N) (D : V →L[ℝ] S →L[ℝ] N) (hon : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (σ : C.ker) (sg : ℝ)
    (u : Cov) (l : StrongDual ℝ Cov) (chart : (ℝ × l.ker) ≃L[ℝ] Cov) (hu : chart (1,0) = u)
    (slice : l.ker →L[ℝ] l.ker) (b : Fin 2 → Cov) (Q : Fin 96 → S)
    (hr : finrank ℝ (mixedStressPencil j C u).ker = 96) (hsg : 0 < sg * mixedStressCovector j u u σ)
    (hb : ∀ i, mixedStressPencil j C u (b i) = 0)
    (hQ : ∀ k, Q k ∈ C.ker ∧ ∀ y, mixedStressCovector j u y (Q k) = 0) (hi : LinearIndependent ℝ Q)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
      ((mixedStressRieszPencil j C).comp (affineAngularSlice chart slice : l.ker →L[ℝ] Cov))))
    (hg :
      let T := fun i => fullShapeJetTableFor j metric e (C,D) u (b i) Q
      let X := columnsOfRealImag (T 0).1 (T 1).1
      let F := columnsOfRealImag (T 0).2 (T 1).2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧ ∃ a : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i a)) :
    ∃ s : NativeCubicCenter 96 j metric e C D l.ker l.ker (Fin 96),
      s.stress = σ ∧ s.sign = sg ∧ s.chart = chart ∧ s.slice = slice := by
  subst u
  let u := chart (1,0)
  let B := mixedStressRieszPencil j C u
  let right : Fin 2 → B.ker := fun i => ⟨b i,by rw [mixedStressRieszPencil_ker]; exact hb i⟩
  obtain ⟨target,he⟩ := exists_native_target_reading_elected_stresses j C hon hdim u hr Q hQ hi
  let rows := fun k => ((target.coord k).toContinuousLinearMap).comp B.rangeᗮ.orthogonalProjectionOnto
  have htab (i : Fin 2) : materialShapeTables j metric C D e u (right i) rows =
      fullShapeJetTableFor j metric e (C,D) u (b i) Q := by
    have hvals : (fun k => ((InnerProductSpace.toDual ℝ C.ker).symm (rows k) : S)) = Q := funext he
    exact congrArg (fullShapeJetTableFor j metric e (C,D) u (b i)) hvals
  let s : NativeCubicCenter 96 j metric e C D l.ker l.ker (Fin 96) :=
    { chart := chart, slice := slice, stress := σ, sign := sg, onto := hon, positive := hsg, corank := hr,
      normal := hn, right := right, target := target, readings := by
        dsimp only at hg ⊢
        simpa only [htab] using hg }
  exact ⟨s,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1200000 in
/-- The ambient Schur normal remains onto after the radial coordinate is
removed. At the same elected covector the native input uses the selected
two right vectors and the reciprocal coordinates of the complete elected
left basis. -/
theorem InstalledCubicSuccess.exists_native_cubic_center
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ V)
    (C : S →L[ℝ] N) (D : V →L[ℝ] S →L[ℝ] N) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (σ : C.ker) (sg : ℝ) (h : InstalledCubicSuccess j metric e C D σ sg) :
    ∃ l : StrongDual ℝ Cov, ∃ s : NativeCubicCenter 96 j metric e C D l.ker l.ker (Fin 96),
      s.stress = σ ∧ s.sign = sg ∧ s.slice = ContinuousLinearMap.id ℝ l.ker ∧ l (s.chart (1,0)) = 1 := by
  obtain ⟨u,b,Q,hon,hr,hs,hb,hQ,_,hi,hn,hg⟩ := h
  have hne : u ≠ 0 := by
    intro hzero
    have hangle : (ambientMixedAngularPencil j) u = 0 := by rw [hzero,map_zero]
    change 0 < sg * ambientMixedAngularPencil j u u (σ : S) at hs
    rw [hangle] at hs
    simpa only [ContinuousLinearMap.zero_apply,mul_zero,lt_self_iff_false] using hs
  obtain ⟨l₀,_,h₀⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.mpr hne)
  let l := ‖u‖⁻¹ • l₀
  have hl : l u = 1 := by simp [l,h₀,norm_ne_zero_iff.mpr hne]
  let chart := installedAngularCoordinates l u hl
  let slice := ContinuousLinearMap.id ℝ l.ker
  have hc : chart (1,0) = u := by change (1:ℝ) • u + 0 = u; simp
  have hslice : affineAngularSlice chart slice = l.ker.subtypeL := by
    apply ContinuousLinearMap.ext
    intro p
    change (0:ℝ) • u + (p : Cov) = p
    simp
  let F := (rankQNormalBlock (mixedStressRieszPencil j C u)).comp (mixedStressRieszPencil j C)
  have hz : F u = 0 := rankQBlockD_self _
  have hnormal : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
      ((mixedStressRieszPencil j C).comp (affineAngularSlice chart slice))) := by
    rw [hslice]
    intro y
    obtain ⟨w,hw⟩ := hn y
    refine ⟨⟨w - l w • u,by change l (w-l w • u) = 0; simp [hl]⟩,?_⟩
    change F (w-l w • u) = y
    have forget_radial {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
        (L : U →ₗ[ℝ] W) (p q : U) (c : ℝ) (hq : L q = 0) : L (p - c • q) = L p := by
      simp only [map_sub,map_smul,hq,smul_zero,sub_zero]
    exact (forget_radial F.toLinearMap w u (l w) hz).trans hw
  obtain ⟨s,he₁,he₂,he₃,he₄⟩ := native_center_at_actual_rows j metric e C D hon hdim σ sg u l chart hc slice
    b Q hr hs hb hQ hi hnormal hg
  refine ⟨l,s,he₁,he₂,he₄,?_⟩
  rw [he₃,hc]
  exact hl

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_native_target_reading_elected_stresses
#print axioms CriticalEmbedding.SignedPencils.P04.InstalledCubicSuccess.exists_native_cubic_center
