import CriticalEmbedding.Coefficients.NativeGaussianFullPencil
import CriticalEmbedding.Coefficients.NativeSchurCompressionTransfer
import CriticalEmbedding.SignedPencils.P04.GlobalInstalledMarkElection

/-! Transport of installed cubic rows and weak output readings. -/

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6144
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle
open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise
/-- The installed high equations with the angle and all right and left vectors named. -/
def InstalledCubicRowsAt {V S N I : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [Fintype I] [DecidableEq I]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis I ℝ V) (shape : S→L[ℝ] N) (jet : V→L[ℝ] S→L[ℝ] N)
    (stress : S) (sign : ℝ) (u : StrongDual ℝ V) (b : Fin 2→StrongDual ℝ V)
    (Q : Fin 96→S) : Prop :=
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

/-- Choosing the reciprocal target basis fixes both appointed right
vectors of the high crossing. In particular any joint assertion on
their two output covectors survives this first choice of center. -/
theorem InstalledCubicRowsAt.native_center
    {V S N I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] [Fintype I] [DecidableEq I]
    {j : S≃ₗ[ℝ] SymmetricSquare V} {metric : S≃L[ℝ] StrongDual ℝ S} {e : Basis I ℝ V}
    {C₁ : S→L[ℝ] N} {jet : V→L[ℝ] S→L[ℝ] N} {σ : C₁.ker} {sign : ℝ}
    {u : StrongDual ℝ V} {b : Fin 2 → StrongDual ℝ V} {Q : Fin 96→S}
    (rows : InstalledCubicRowsAt j metric e C₁ jet σ sign u b Q)
    (dim : finrank ℝ S=finrank ℝ N+finrank ℝ V) :
    ∃ functional : StrongDual ℝ (StrongDual ℝ V),
      ∃ s : NativeCubicCenter 96 j metric e C₁ jet functional.ker functional.ker (Fin 96),
      s.stress=σ ∧ s.sign=sign ∧ s.slice=ContinuousLinearMap.id ℝ functional.ker ∧
      functional (s.chart (1,0))=1 ∧ s.chart (1,0)=u ∧ ∀ i,(s.right i).val=b i := by
  classical
  obtain ⟨hon,rank,signed,rb,kl,_,ind,normal,good⟩ := rows
  have un : u≠0 := by
    intro zero
    change 0<sign*ambientMixedAngularPencil j u u (σ:S) at signed
    simpa only [zero,map_zero,ContinuousLinearMap.zero_apply,mul_zero,lt_self_iff_false] using signed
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
    have zero : F₀ (l w • u) = 0 := by
      rw [map_smul,radial]
      apply ContinuousLinearMap.ext
      intro v
      rw [_root_.smul_apply,_root_.zero_apply,smul_zero]
    rw [map_sub,zero,sub_zero]
    exact hw
  let rr : Fin 2 → (mixedStressRieszPencil j C₁ (angular (1,0))).ker :=
    fun i => ⟨b i,by rw [hc,mixedStressRieszPencil_ker]; exact rb i⟩
  have rank' : finrank ℝ (mixedStressPencil j C₁ (angular (1,0))).ker=96 := hc.symm ▸ rank
  have kl' (k) : Q k∈C₁.ker ∧ ∀ v,mixedStressCovector j (angular (1,0)) v (Q k)=0 :=
    hc.symm ▸ kl k
  obtain ⟨target,hread⟩ := exists_native_target_reading_elected_stresses j C₁ hon dim
    (angular (1,0)) rank' Q kl' ind
  let cov := fun k => (target.coord k).toContinuousLinearMap.comp
    (mixedStressRieszPencil j C₁ (angular (1,0))).rangeᗮ.orthogonalProjectionOnto
  have table (i : Fin 2) : materialShapeTables j metric C₁ jet e (angular (1,0)) (rr i) cov=
      fullShapeJetTableFor j metric e (C₁,jet) u (b i) Q := by
    have same : (fun k => ((InnerProductSpace.toDual ℝ C₁.ker).symm (cov k):S))=Q := funext hread
    exact (congrArg (fullShapeJetTableFor j metric e (C₁,jet) (angular (1,0)) (b i)) same).trans
      (congrArg (fun angle => fullShapeJetTableFor j metric e (C₁,jet) angle (b i) Q) hc)
  let s : NativeCubicCenter 96 j metric e C₁ jet l.ker l.ker (Fin 96) :=
    { chart := angular, slice := slice, stress := σ, sign := sign, onto := hon,
      positive := by rw [hc]; exact signed,
      corank := rank', normal := by rw [hc]; exact normOn,
      right := rr, target := target, readings := by
        let T := fun i => materialShapeTables j metric C₁ jet e (angular (1,0)) (rr i) cov
        have expr : T = fun i => fullShapeJetTableFor j metric e (C₁,jet) u (b i) Q := funext table
        change (let X := columnsOfRealImag (T 0).1 (T 1).1
                let F := columnsOfRealImag (T 0).2 (T 1).2
                9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧ ∃ a : Fin 96 → ℝ,
                  LinearIndependent ℝ (fun i => physicalReadingForms X F i a))
        rw [expr]
        exact good }
  exact ⟨l,s,rfl,rfl,rfl,by change l (angular (1,0))=1; rw [hc,hl],hc,fun _ => rfl⟩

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


#print axioms InstalledCubicRowsAt
#print axioms InstalledCubicRowsAt.output_change
#print axioms InstalledCubicRowsAt.native_center
#print axioms nativeWeakOutputRead
#print axioms InstalledWeakCubicSuccess
#print axioms InstalledWeakCubicSuccess.forget
#print axioms InstalledWeakCubicSuccess.native_center
#print axioms InstalledWeakCubicSuccess.output_center
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
