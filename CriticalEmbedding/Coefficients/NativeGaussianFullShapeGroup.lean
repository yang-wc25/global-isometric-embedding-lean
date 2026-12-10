import CriticalEmbedding.Coefficients.NativeSchurCompressionTransfer
import CriticalEmbedding.SignedPencils.P04.ElectedNativeCubicBasis
import CriticalEmbedding.SignedPencils.P04.GlobalInstalledMarkElection

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open CriticalEmbedding.SignedPencils.P04
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology Matrix.Norms.Elementwise
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- The installed high equations with the angle and all right and left vectors named. -/
def InstalledCubicRowsAt {V «S» N I : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup «S»] [InnerProductSpace ℝ «S»] [FiniteDimensional ℝ «S»]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype I] [DecidableEq I]
    (j : «S» ≃ₗ[ℝ] SymmetricSquare V) (metric : «S» ≃L[ℝ] StrongDual ℝ «S»)
    (e : Basis I ℝ V) (shape : «S»→L[ℝ] N) (jet : V→L[ℝ] «S»→L[ℝ] N)
    (stress : «S») (sign : ℝ) (u : StrongDual ℝ V) (b : Fin 2→StrongDual ℝ V)
    (Q : Fin 96→«S») : Prop :=
    let tab := fun i => fullShapeJetTableFor j metric e (shape,jet) u (b i) Q
    let U := columnsOfRealImag (tab 0).1 (tab 1).1
    let «D» := columnsOfRealImag (tab 0).2 (tab 1).2
    Function.Surjective shape ∧ finrank ℝ (mixedStressPencil j shape u).ker = 96 ∧
      0 < sign * mixedStressCovector j u u stress ∧ (∀ i, mixedStressPencil j shape u (b i) = 0) ∧
      (∀ k, Q k ∈ shape.ker ∧ ∀ v, mixedStressCovector j u v (Q k) = 0) ∧
      LinearIndependent ℝ b ∧ LinearIndependent ℝ Q ∧
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j shape u)).comp (mixedStressRieszPencil j shape)) ∧
      9 ≤ ((phaseRowGram U «D»).map Complex.re).rank ∧
      ∃ a : Fin 96 → ℝ, LinearIndependent ℝ (fun k => physicalReadingForms U «D» k a)


/-- The whole high crossing survives a change of full output coordinates
with its original angle, two right vectors and all 96 left tensors. -/
theorem InstalledCubicRowsAt.output_change
    {V H N I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] [Fintype I] [DecidableEq I]
    {j : H≃ₗ[ℝ] SymmetricSquare V} {metric : H≃L[ℝ] StrongDual ℝ H} {e : Basis I ℝ V}
    {C₁ : H→L[ℝ] N} {jet : V→L[ℝ] H→L[ℝ] N} {σ : H} {sign : ℝ}
    {u : StrongDual ℝ V} {v : Fin 2 → StrongDual ℝ V} {Q : Fin 96→H}
    (rows : InstalledCubicRowsAt j metric e C₁ jet σ sign u v Q)
    (positive : ∀ x:H,x≠0→0<metric x x) (T : N≃L[ℝ] N) :
    InstalledCubicRowsAt j metric e (T.toContinuousLinearMap.comp C₁)
      (outputChangedJet T.toContinuousLinearMap jet) σ sign u v Q := by
  obtain ⟨onto,corank,pos,right,left,vi,qi,normal,rank,a,forms⟩ := rows
  let C' := T.toContinuousLinearMap.comp C₁
  have K : C'.ker=C₁.ker := reindexed_shape_kernel C₁ T
  have k := same_shape_kernel_right j C₁ C' K u
  have tab (i : Fin 2) := fullShapeJetTableFor_output_change j metric positive e C₁ onto jet T u (v i) (right i) Q
  refine ⟨T.surjective.comp onto,?_,pos,?_,?_,vi,qi,same_shape_kernel_normal j C₁ C' K u normal,?_,a,?_⟩
  · change finrank ℝ (mixedStressPencil j C' u).ker=96
    rw [k,corank]
  · intro i
    change v i ∈ (mixedStressPencil j C' u).ker
    rw [k]
    exact right i
  · intro i
    exact ⟨K.ge (left i).1,(left i).2⟩
  · simpa only [tab 0,tab 1] using rank
  · simpa only [tab 0,tab 1] using forms

section NativeNamedCenter

variable {V «S» N ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup «S»] [InnerProductSpace ℝ «S»] [FiniteDimensional ℝ «S»]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] [Fintype ι] [DecidableEq ι]

local notation "Cov" => StrongDual ℝ V

private theorem elected_center_with_both_rights
    (j : «S» ≃ₗ[ℝ] SymmetricSquare V) (metric : «S» ≃L[ℝ] StrongDual ℝ «S») (e : Basis ι ℝ V)
    (C : «S» →L[ℝ] N) (D : V →L[ℝ] «S» →L[ℝ] N) (hon : Function.Surjective C)
    (hdim : finrank ℝ «S» = finrank ℝ N + finrank ℝ V) (σ : C.ker) (sg : ℝ)
    (u : Cov) (l : StrongDual ℝ Cov) (chart : (ℝ × l.ker) ≃L[ℝ] Cov) (hu : chart (1,0) = u)
    (slice : l.ker →L[ℝ] l.ker) (b : Fin 2 → Cov) (Q : Fin 96 → «S»)
    (hr : finrank ℝ (mixedStressPencil j C u).ker = 96) (hsg : 0 < sg * mixedStressCovector j u u σ)
    (hb : ∀ i, mixedStressPencil j C u (b i) = 0)
    (hQ : ∀ k, Q k ∈ C.ker ∧ ∀ y, mixedStressCovector j u y (Q k) = 0) (hi : LinearIndependent ℝ Q)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
      ((mixedStressRieszPencil j C).comp (affineAngularSlice (V := V) (P := l.ker) (K := l.ker) chart slice))))
    (hg :
      let T := fun i => fullShapeJetTableFor j metric e (C,D) u (b i) Q
      let X := columnsOfRealImag (T 0).1 (T 1).1
      let F := columnsOfRealImag (T 0).2 (T 1).2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧ ∃ a : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i a)) :
    ∃ s : NativeCubicCenter 96 j metric e C D l.ker l.ker (Fin 96),
      s.stress = σ ∧ s.sign = sg ∧ s.chart = chart ∧ s.slice = slice ∧ ∀ i, (s.right i).val = b i := by
  subst u
  let u := chart (1,0)
  let B := mixedStressRieszPencil j C u
  let right : Fin 2 → B.ker := fun i => ⟨b i,by rw [mixedStressRieszPencil_ker]; exact hb i⟩
  obtain ⟨target,he⟩ := exists_native_target_reading_elected_stresses j C hon hdim u hr Q hQ hi
  let rows := fun k => ((target.coord k).toContinuousLinearMap).comp B.rangeᗮ.orthogonalProjectionOnto
  have htab (i : Fin 2) : materialShapeTables j metric C D e (chart (1,0)) (right i : Cov)
      (fun k => ((target.coord k).toContinuousLinearMap).comp B.rangeᗮ.orthogonalProjectionOnto) =
      fullShapeJetTableFor j metric e (C,D) (chart (1,0)) (b i) Q := by
    have hvals : (fun k => ((InnerProductSpace.toDual ℝ C.ker).symm (rows k) : «S»)) = Q := funext he
    exact congrArg (fullShapeJetTableFor j metric e (C,D) (chart (1,0)) (b i)) hvals
  let s : NativeCubicCenter 96 j metric e C D l.ker l.ker (Fin 96) :=
    { chart := chart, slice := slice, stress := σ, sign := sg, onto := hon, positive := hsg, corank := hr,
      normal := hn, right := right, target := target, readings := by
        dsimp only at hg ⊢
        rw [htab 0,htab 1]
        exact hg }
  exact ⟨s,rfl,rfl,rfl,rfl,fun _ => rfl⟩

end NativeNamedCenter

/-- Choosing the reciprocal target basis fixes both appointed right
vectors of the high crossing. In particular any joint assertion on
their two output covectors survives this first choice of center. -/
theorem InstalledCubicRowsAt.native_center
    {V «S» N I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup «S»] [InnerProductSpace ℝ «S»] [FiniteDimensional ℝ «S»]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] [Fintype I] [DecidableEq I]
    {j : «S»≃ₗ[ℝ] SymmetricSquare V} {metric : «S»≃L[ℝ] StrongDual ℝ «S»} {e : Basis I ℝ V}
    {C₁ : «S»→L[ℝ] N} {jet : V→L[ℝ] «S»→L[ℝ] N} {σ : C₁.ker} {sign : ℝ}
    {u : StrongDual ℝ V} {b : Fin 2 → StrongDual ℝ V} {Q : Fin 96→«S»}
    (rows : InstalledCubicRowsAt j metric e C₁ jet σ sign u b Q)
    (dim : finrank ℝ «S»=finrank ℝ N+finrank ℝ V) :
    ∃ functional : StrongDual ℝ (StrongDual ℝ V),
      ∃ s : NativeCubicCenter 96 j metric e C₁ jet functional.ker functional.ker (Fin 96),
      s.stress=σ ∧ s.sign=sign ∧ s.slice=ContinuousLinearMap.id ℝ functional.ker ∧
      functional (s.chart (1,0))=1 ∧ s.chart (1,0)=u ∧ ∀ i,(s.right i).val=b i := by
  classical
  obtain ⟨hon,rank,signed,rb,kl,_,ind,normal,good⟩ := rows
  have un : u≠0 := by
    intro zero
    change 0<sign*ambientMixedAngularPencil j u u (σ:«S») at signed
    have vanished : ambientMixedAngularPencil j u = 0 := by rw [zero,map_zero]
    rw [vanished] at signed
    simpa only [ContinuousLinearMap.zero_apply,mul_zero,lt_self_iff_false] using signed
  obtain ⟨l₀,_,hl₀⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.mpr un)
  let l := ‖u‖⁻¹ • l₀
  have hl : l u=1 := by simp [l,hl₀,norm_ne_zero_iff.mpr un]
  let angular := installedAngularCoordinates l u hl
  let slice := ContinuousLinearMap.id ℝ l.ker
  have hc : angular (1,0)=u := by change (1:ℝ) • u+0=u; simp
  have cut : affineAngularSlice angular slice=l.ker.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    change (0:ℝ) • u+(x : StrongDual ℝ V)=x
    simp
  let B := mixedStressRieszPencil j C₁ u
  let F₀ := (rankQNormalBlock B).comp (mixedStressRieszPencil j C₁)
  have radial : F₀ u=0 := rankQBlockD_self _
  have normOn : Surjective ((rankQNormalBlock B).comp
      ((mixedStressRieszPencil j C₁).comp (affineAngularSlice angular slice))) := by
    rw [cut]
    intro y
    obtain ⟨w,hw⟩ := normal y
    refine ⟨⟨w-l w • u,by change l (w-l w • u)=0; simp [hl]⟩,?_⟩
    change F₀ (w-l w • u)=y
    rw [map_sub,map_smul,radial]
    ext v
    rw [← hw]
    simp
    rfl
  obtain ⟨s,hs,hsg,hch,hsl,hr⟩ := elected_center_with_both_rights j metric e C₁ jet hon dim
    σ sign u l angular hc slice b Q rank signed rb kl ind normOn good
  refine ⟨l,s,hs,hsg,hsl,?_,?_,hr⟩
  · rw [hch,hc,hl]
  · rw [hch,hc]

/-- Restriction of a complete output covector to the actual weak slots,
in their named order. -/
def nativeWeakOutputRead {h p r : ℕ} (names : Fin h≃Fin p⊕(Unit⊕Fin r)) :
    StrongDual ℝ (CriticalEmbedding.E h) →L[ℝ] (Fin r→ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ
    ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i))))

/-- Installed high data whose two appointed rights have independent
weak components in the named output coordinates. -/
def InstalledWeakCubicSuccess {V H I : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype I] [DecidableEq I]
    {h p r : ℕ} (names : Fin h≃Fin p⊕(Unit⊕Fin r))
    (j : H≃ₗ[ℝ] SymmetricSquare V) (metric : H≃L[ℝ] StrongDual ℝ H) (e : Basis I ℝ V)
    (C₁ : H→L[ℝ] CriticalEmbedding.E h) (jet : V→L[ℝ] H→L[ℝ] CriticalEmbedding.E h)
    (σ : H) (sg : ℝ) : Prop :=
  ∃ u : StrongDual ℝ V,∃ v : Fin 2→StrongDual ℝ V,∃ Q : Fin 96→H,
    InstalledCubicRowsAt j metric e C₁ jet σ sg u v Q ∧ LinearIndependent ℝ (fun i : Fin 2 =>
      nativeWeakOutputRead names (metricRowCoefficient metric C₁ (mixedStressCovector j u (v i))))

section WeakInstalled

variable {V H I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype I] [DecidableEq I]
    {h p r : ℕ} {names : Fin h≃Fin p⊕(Unit⊕Fin r)}
    {j : H≃ₗ[ℝ] SymmetricSquare V} {metric : H≃L[ℝ] StrongDual ℝ H} {e : Basis I ℝ V}
    {C₁ : H→L[ℝ] CriticalEmbedding.E h} {jet : V→L[ℝ] H→L[ℝ] CriticalEmbedding.E h} {σ : H} {sg : ℝ}

theorem InstalledWeakCubicSuccess.forget (buy : InstalledWeakCubicSuccess names j metric e C₁ jet σ sg) :
    InstalledCubicSuccess j metric e C₁ jet σ sg := by
  obtain ⟨u,v,Q,rows,_⟩ := buy
  exact ⟨u,v,Q,rows⟩

theorem InstalledWeakCubicSuccess.native_center
    (buy : InstalledWeakCubicSuccess names j metric e C₁ jet σ sg) (ker : C₁ σ=0)
    (dim : finrank ℝ H=finrank ℝ (CriticalEmbedding.E h)+finrank ℝ V) :
    ∃ l : StrongDual ℝ (StrongDual ℝ V),
      ∃ s : NativeCubicCenter 96 j metric e C₁ jet l.ker l.ker (Fin 96),
      (s.stress:H)=σ ∧ s.sign=sg ∧ s.slice=ContinuousLinearMap.id ℝ l.ker ∧ l (s.chart (1,0))=1 ∧
        LinearIndependent ℝ (fun i : Fin 2 => nativeWeakOutputRead names
          (metricRowCoefficient metric C₁ (mixedStressCovector j (s.chart (1,0)) (s.right i).val))) := by
  obtain ⟨u,v,Q,rows,weak⟩ := buy
  obtain ⟨l,s,stress,sign,slice,equal,angle,rights⟩ :=
    InstalledCubicRowsAt.native_center (σ:=(⟨σ,ker⟩:C₁.ker)) rows dim
  exact ⟨l,s,congrArg Subtype.val stress,sign,slice,equal,by simpa only [angle,rights] using weak⟩

/-- At every output isometry (indeed every invertible full output change),
the first native center can be chosen with independent original weak
restrictions of its two actual right rows. -/
theorem InstalledWeakCubicSuccess.output_center
    (buy : InstalledWeakCubicSuccess names j metric e C₁ jet σ sg)
    (positive : ∀ x:H,x≠0→0<metric x x) (ker : C₁ σ=0)
    (dim : finrank ℝ H=finrank ℝ (CriticalEmbedding.E h)+finrank ℝ V)
    (T : CriticalEmbedding.E h ≃L[ℝ] CriticalEmbedding.E h) :
    let C' := T.toContinuousLinearMap.comp C₁
    let jet' := outputChangedJet T.toContinuousLinearMap jet
    ∃ l : StrongDual ℝ (StrongDual ℝ V),∃ s : NativeCubicCenter 96 j metric e C' jet' l.ker l.ker (Fin 96),
      (s.stress:H)=σ ∧ s.sign=sg ∧ s.slice=ContinuousLinearMap.id ℝ l.ker ∧ l (s.chart (1,0))=1 ∧
        LinearIndependent ℝ (fun i : Fin 2 => nativeWeakOutputRead names
          ((metricRowCoefficient metric C' (mixedStressCovector j (s.chart (1,0)) (s.right i).val)).comp
            T.toContinuousLinearMap)) := by
  intro C' jet'
  obtain ⟨u,v,Q,rows,weak⟩ := buy
  have k : C' σ=0 := by change T (C₁ σ)=0; rw [ker,map_zero]
  have rows' := rows.output_change positive T
  obtain ⟨l,s,stress,sign,slice,unit,angle,rights⟩ :=
    InstalledCubicRowsAt.native_center (σ:=(⟨σ,k⟩:C'.ker)) rows' dim
  have pair (i : Fin 2) :
      (metricRowCoefficient metric C' (mixedStressCovector j u (v i))).comp T.toContinuousLinearMap =
        metricRowCoefficient metric C₁ (mixedStressCovector j u (v i)) := by
    dsimp only [C']
    rw [metricRowCoefficient_output_change j metric positive C₁ rows.1 T u (v i) (rows.2.2.2.1 i)]
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (metricRowCoefficient metric C₁ (mixedStressCovector j u (v i))) (T.symm_apply_apply x)
  exact ⟨l,s,congrArg Subtype.val stress,sign,slice,unit,by simpa only [angle,rights,pair] using weak⟩

end WeakInstalled

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
