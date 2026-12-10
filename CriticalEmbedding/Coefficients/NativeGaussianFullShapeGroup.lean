import CriticalEmbedding.SignedPencils.P04.ElectedNativeCubicBasis
import CriticalEmbedding.Coefficients.NativeGaussianFullPencil
import CriticalEmbedding.Coefficients.NativeSchurCompressionTransfer
import CriticalEmbedding.Coefficients.NativeOriginalOrdinaryOpening
import CriticalEmbedding.Coefficients.NativeGaussianBufferedRooms
import CriticalEmbedding.SignedPencils.P04.GlobalInstalledMarkElection

/-! A winning physical group in its elected room gives the true P04
shape, both right covectors, all left tensors, the full mixed normal
epimorphism and the prescribed stress sign in the terminal chart. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section NamedCubicRows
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

end NamedCubicRows


open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)


open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Moving" radius B => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "UnitAt" radius B => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation "PacketSite" patch:arg p:arg a:arg => (a,Prod.snd (MaterialKernelPatch.rawRead (P := patch) (p,a)))
local notation "Cmp" patch:arg p:arg a:arg ha:arg imm:arg =>
  MaterialKernelPatch.cubicCompression (b := b) (P := patch) p (PacketSite patch p a)
    (MaterialKernelPatch.within_support patch (materialRawDecode (n := n) p,a) ha) imm
local notation "Register" patch:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta (P := patch) s))
local notation "Forms" patch:arg s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := patch) s)
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" imm μ => (fun x => originalGaussianBasis (f := f) imm (Prod.fst (Prod.fst (μ x))))
local notation "TC" μ => (fun x => originalGaussianTangent b (Prod.fst (Prod.fst (μ x))))


section Program
variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × (Fin (n/20) → Real.Angle))} {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
  {q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)} {onto : Surjective (MaterialKernelPatch.cubicCompression (b := b) (P := P) q (a,Prod.snd (MaterialKernelPatch.rawRead (P := P) (q,a)))
      (MaterialKernelPatch.within_support P (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (MaterialKernelPatch.cubicCompression (b := b) (P := P) q (a,Prod.snd (MaterialKernelPatch.rawRead (P := P) (q,a)))
      (MaterialKernelPatch.within_support P (materialRawDecode (n := n) q,a) ha) imm).ker} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) (a,Prod.snd (MaterialKernelPatch.rawRead (P := P) (q,a))))) (MaterialKernelPatch.cubicCompression (b := b) (P := P) q (a,Prod.snd (MaterialKernelPatch.rawRead (P := P) (q,a)))
      (MaterialKernelPatch.within_support P (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane (Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta (P := P) (a,Prod.snd (MaterialKernelPatch.rawRead (P := P) (q,a))))))
    (originalMaterialPivot pivot) (P.cubicBeta (a,Prod.snd (MaterialKernelPatch.rawRead (P := P) (q,a)))) (P.cubicMask (a,Prod.snd (MaterialKernelPatch.rawRead (P := P) (q,a)))) n}
local notation "Groups" => Fin (n/(17*96))
local notation "Mark" w:arg => sprayMark ord (μ (Prod.snd (Prod.fst w)))
local notation "At" w:arg => PacketSite P (Prod.fst (Prod.fst w)) (Prod.snd (Prod.fst w))
local notation "CmpAt" w:arg hx:arg => Cmp P (Prod.fst (Prod.fst w)) (Prod.snd (Prod.fst w)) hx imm


variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

variable {b} in
/-- The actual P04 structured rows of a complete chart jet, retaining
the previously elected pair and the normalization of every left tensor. -/
def MaterialKernelPatch.RawSignedProgram.terminalGroupTarget
    (L : P.RawSignedProgram b q a ha imm F) (w : ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)) (hw : w.1∈P.rawSource)
    (group : Groups) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h) : CubicStructuredTarget :=
  let p := w.1.1
  let x := w.1.2
  let hs := P.within_support (materialRawDecode (n := n) p,x) hw
  let change := (P.cotangentReindex (At w) hs).trans (originalChartCotangentEquiv chart)
  let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names frame p
  let shape := chartNamedShape j chart packet.toLinearMap
  let left := fun i => originalChartTensorEquiv j chart (P.gaussianLeftTensor b q a ha imm p x hw (L.left group w i))
  let table := fun i => fullShapeJetTableFor j metric coords (shape,jet) (change (L.u group w))
    (change (L.right group w i)) left
  physicalCubicTarget (columnsOfRealImag (table 0).1 (table 1).1)
    (columnsOfRealImag (table 0).2 (table 1).2)

variable {b} in
/-- Keep the elected angle, both right vectors, and the complete left basis in the installed equations. -/
theorem MaterialKernelPatch.RawSignedProgram.installed_rows_at_core_of_jet_distance
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (group : Groups) (v : Fin 96 → ℝ) (K : Set ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)) (κ : ℝ) (core : L.gaussianCoreReadings g group v K κ)
    (sub : K⊆L.region) (w : ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)) (within : w∈K) (hw : w.1∈P.rawSource)
    (gonto : Surjective (Hold (Mark w)))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h)
    (distance : dist (L.terminalGroupTarget w hw group names frame j metric coords chart jet) (P.continuedGaussianTarget b q a ha imm
      (completeOutputOrder «D».beforePulse (n-1)) (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
      (fun x => originalGaussianTangent b (μ x).1.1) L.u L.right L.left w group)≤κ) :
    let p := w.1.1
    let x := w.1.2
    let e := P.varyingStressEquiv b q a ha p x hw imm
    let nat := P.nativeStressAtMark b p x hw imm
    let τ₁ := e ((cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker).symm w.2)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names frame p
    let change := (P.cotangentReindex (At w) (P.within_support (materialRawDecode (n := n) p,x) hw)).trans (originalChartCotangentEquiv chart)
    let actual := fun i => originalChartTensorEquiv j chart (P.gaussianLeftTensor b q a ha imm p x hw (L.left group w i))
    InstalledCubicRowsAt j metric coords (chartNamedShape j chart packet.toLinearMap) jet
      (originalChartTensorEquiv j chart (nat τ₁).val) sign (change (L.u group w)) (fun i => change (L.right group w i)) actual := by
  intro p x e nat τ₁ packet change₁ actual
  let C₁ := CmpAt w hw
  let W₁ := Forms P (At w)
  let hs := P.within_support (materialRawDecode (n := n) p,x) hw
  let cot := P.cotangentReindex (At w) hs
  let change := cot.trans (originalChartCotangentEquiv chart)
  let shape := chartNamedShape j chart packet.toLinearMap
  let u := L.u group w
  let right := L.right group w
  let enc := cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker
  let left (i : Fin 96) : C₁.ker := e (enc.symm (L.left group w i))
  let hreg := sub within
  obtain ⟨_,price,normal,_,_,_,onto₁,_,_⟩ := core w within
  have material := (L.physical w hreg).choose_spec.1
  obtain ⟨_,_,positive,rank,right_in,basis,basis_at⟩ := material.2.2 group
  have square₀ := RegularSignedGroupFamily.square_at_group (W := Forms P (PacketSite P q a))
    (C := Cmp P q a ha imm) F group
  have square : finrank ℝ C₁.ker=finrank ℝ Cov := e.finrank_eq.symm.trans square₀
  obtain ⟨surj,move,carried,pair⟩ :=
    P.gaussian_full_shape_pencil b width spray p x hw imm onto₁ gonto names frame j chart
  have rep (Q : C₁.ker) : (nat Q).val=P.heldTensor b (At w) hs Q.val := by
    apply original_polar_ext j chart
    intro v'
    obtain ⟨a',rfl⟩ := cot.surjective v'
    exact (material.2.1 Q a' a').symm.trans (P.heldTensor_read b (At w) hs Q.val a' a')
  have same : (move τ₁).val=originalChartTensorEquiv j chart (nat τ₁).val :=
    (carried τ₁).trans (congrArg (originalChartTensorEquiv j chart) (rep τ₁).symm)
  have signed : 0<sign*kernelForm W₁ C₁ τ₁ u u := by
    change 0<sign*pencilAt W₁ C₁ u u τ₁
    rw [material.2.1 τ₁ u u,HeldPencil.bilinear_diagonal]
    exact positive
  have li_left : LinearIndependent ℝ left := by
    have eqn : left=(leftAt W₁ C₁ u).subtype ∘ basis :=
      funext fun i => (basis_at i).symm
    rw [eqn]
    exact basis.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (leftAt W₁ C₁ u).subtype_injective)
  have left_in (i) : left i∈leftAt W₁ C₁ u := (basis_at i) ▸ (basis i).property
  let T := plane⊓(originalMaterialPivot pivot).read.ker
  have rightIff (v : Cov) :
      change v ∈ (CriticalEmbedding.Phase1.mixedStressPencil j shape (change u)).ker ↔
        v ∈ SignedPencilScratch.rightAt W₁ C₁ u := by
    constructor
    · intro member
      change SignedPencilScratch.pencilAt W₁ C₁ u v = 0
      apply LinearMap.ext
      intro Q
      have vanishes := DFunLike.congr_fun
        (show CriticalEmbedding.Phase1.mixedStressPencil j shape (change u) (change v) = 0 from member) (move Q)
      change CriticalEmbedding.Phase1.mixedStressCovector j (change u) (change v) (move Q).val = 0 at vanishes
      exact (pair Q u v).trans vanishes
    · intro member
      change CriticalEmbedding.Phase1.mixedStressPencil j shape (change u) (change v) = 0
      apply ContinuousLinearMap.ext
      intro Q
      obtain ⟨Q, rfl⟩ := move.surjective Q
      change CriticalEmbedding.Phase1.mixedStressCovector j (change u) (change v) (move Q).val = 0
      rw [← pair Q u v]
      exact DFunLike.congr_fun (show SignedPencilScratch.pencilAt W₁ C₁ u v = 0 from member) Q
  let rightEquiv : SignedPencilScratch.rightAt W₁ C₁ u ≃ₗ[ℝ]
      (CriticalEmbedding.Phase1.mixedStressPencil j shape (change u)).ker :=
    { toFun := fun v => ⟨change v, (rightIff v).mpr v.property⟩
      invFun := fun v => ⟨change.symm v, (rightIff (change.symm v)).mp
        (by simpa only [change.apply_symm_apply] using v.property)⟩
      left_inv := fun v => Subtype.ext (change.symm_apply_apply v)
      right_inv := fun v => Subtype.ext (change.apply_symm_apply v)
      map_add' := fun v w => Subtype.ext (change.map_add v w)
      map_smul' := fun t v => Subtype.ext (change.map_smul t v) }
  have dim := rightEquiv.symm.finrank_eq.trans rank
  have sgn : 0 < sign * CriticalEmbedding.Phase1.mixedStressCovector j (change u) (change u) (move τ₁).val := by
    rw [← pair τ₁ u u]
    exact signed
  have right_null (i : Fin 2) :
      CriticalEmbedding.Phase1.mixedStressPencil j shape (change u) (change (right i)) = 0 :=
    (rightIff (right i)).mpr (right_in i)
  have left_null (i : Fin 96) : (move (left i)).val ∈ shape.ker ∧
      ∀ v, CriticalEmbedding.Phase1.mixedStressCovector j (change u) v (move (left i)).val = 0 := by
    refine ⟨(move (left i)).property, ?_⟩
    intro v
    obtain ⟨v, rfl⟩ := change.surjective v
    rw [← pair (left i) u v]
    exact DFunLike.congr_fun
      (show (SignedPencilScratch.kernelForm W₁ C₁).flip u (left i) = 0 from left_in i) v
  have ind_r : LinearIndependent ℝ (fun i => change (right i)) :=
    (L.rightPair_independent w hreg group).map' change.toLinearMap (LinearMap.ker_eq_bot.mpr change.injective)
  let ambientLeft := shape.ker.subtype.comp move.toLinearMap
  have ind_l : LinearIndependent ℝ (fun i => (move (left i)).val) :=
    li_left.map' ambientLeft (LinearMap.ker_eq_bot.mpr (shape.ker.subtype_injective.comp move.injective))
  let oldOp := originalDirectionOperator W₁ C₁
  let mixedOp := CriticalEmbedding.NewBatch01.mixedStressRieszPencil j shape
  let changeC := change.toContinuousLinearEquiv
  let outEquiv := originalMixedOutputEquiv W₁ C₁ shape move
  have conjugate (a d' : Cov) :
      mixedOp (change a) (change d') = outEquiv (oldOp a d') := by
    apply (InnerProductSpace.toDual ℝ shape.ker).injective
    apply ContinuousLinearMap.ext
    intro Q
    calc
      (InnerProductSpace.toDual ℝ shape.ker) (mixedOp (change a) (change d')) Q =
          CriticalEmbedding.Phase1.mixedStressCovector j (change a) (change d') Q.val := by
        change (InnerProductSpace.toDual ℝ shape.ker)
          ((InnerProductSpace.toDual ℝ shape.ker).symm
            (CriticalEmbedding.Phase1.mixedStressPencil j shape (change a) (change d'))) Q = _
        rw [(InnerProductSpace.toDual ℝ shape.ker).apply_symm_apply] <;> rfl
      _ = SignedPencilScratch.pencilAt W₁ C₁ a d' (move.symm Q) := by
        simpa only [move.apply_symm_apply] using (pair (move.symm Q) a d').symm
      _ = (InnerProductSpace.toDual ℝ shape.ker) (outEquiv (oldOp a d')) Q := by
        dsimp only [outEquiv, oldOp]
        rw [originalMixedOutputEquiv_dual, originalDirectionOperator_apply]
        let encode := cubicKernelCoordinatesEquiv (Module.Dual ℝ C₁.ker)
        change SignedPencilScratch.pencilAt W₁ C₁ a d' (move.symm Q) =
          encode.symm (encode (SignedPencilScratch.pencilAt W₁ C₁ a d')) (move.symm Q)
        rw [encode.symm_apply_apply]
  have onT : Function.Surjective ((rankQNormalBlock (mixedOp (change u))).comp
      (mixedOp.comp (changeC.toContinuousLinearMap.comp T.subtypeL))) := by
    apply angular_normal_of_conjugacy (oldOp u) (mixedOp (change u)) (oldOp.comp T.subtypeL)
      (mixedOp.comp (changeC.toContinuousLinearMap.comp T.subtypeL)) changeC outEquiv
    · intro v
      exact conjugate u v
    · intro p v
      exact conjugate (p : Cov) v
    · exact (original_schur_normal_onto_iff W₁ C₁ square T u).mpr normal
  have norm : Function.Surjective ((rankQNormalBlock (mixedOp (change u))).comp mixedOp) := by
    intro Q
    obtain ⟨p, hp⟩ := onT Q
    exact ⟨change (p : Cov), hp⟩
  rw [same] at sgn
  let left₁ (i : Fin 96) := (move (left i)).val
  have tensor_eq (i : Fin 96) : left₁ i=originalChartTensorEquiv j chart
      (P.gaussianLeftTensor b q a ha imm p x hw (L.left group w i)) := carried (left i)
  let table := fun i => fullShapeJetTableFor j metric coords (shape,jet) (change u) (change (right i)) left₁
  let U := columnsOfRealImag (table 0).1 (table 1).1
  let A := columnsOfRealImag (table 0).2 (table 1).2
  have eqTarget : physicalCubicTarget U A = L.terminalGroupTarget w hw group names frame j metric coords chart jet := by
    have sameLeft := funext tensor_eq
    dsimp only [U,A,table]
    rw [sameLeft] <;> rfl
  have close : dist (physicalCubicTarget U A) (P.continuedGaussianTarget b q a ha imm
      (completeOutputOrder «D».beforePulse (n-1)) (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
      (fun x => originalGaussianTangent b (μ x).1.1) L.u L.right L.left w group)≤κ := by
    rw [eqTarget]
    exact distance
  have minor := (gaussianSuccessWindow_physical U A v).mp (price (Metric.mem_closedBall.mpr close))
  have concrete : InstalledCubicRowsAt j metric coords shape jet
      (originalChartTensorEquiv j chart (nat τ₁).val) sign (change u) (fun i => change (right i)) left₁ :=
    ⟨surj,dim,sgn,right_null,left_null,ind_r,ind_l,norm,minor.1,v,minor.2⟩
  exact (funext tensor_eq) ▸ concrete

private def weakDualOfCoefficients {r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] W) : (Fin r→ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
  ∑ i : Fin r,(LinearMap.proj i).smulRight
    (innerSL ℝ (frame ((EuclideanSpace.basisFun (Fin r) ℝ) i))).toLinearMap

theorem weakNormalCovector_from_native {h p r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin h≃Fin p⊕(Unit⊕Fin r)) (frame : CriticalEmbedding.E r≃ₗᵢ[ℝ] W)
    (row : StrongDual ℝ (CriticalEmbedding.E h)) :
    weakDualOfCoefficients frame (nativeWeakOutputRead names row)=weakNormalCovector names frame
      (fun i => row ((EuclideanSpace.basisFun (Fin h) ℝ) i)) := by
  simp only [weakDualOfCoefficients,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply] <;> rfl

/-- The mixed coefficient of a true right vector restricts on the named
weak block to its original physical covector. Both identifications use
the same full packet on every stress tensor. -/
theorem MaterialKernelPatch.gaussian_metric_weak_read
    (P : Patch ord radius B μ)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (sur : Surjective (Cmp P p x hx imm))
    (gonto : Surjective (Hold (sprayMark ord (μ x))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)

    (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ A : Fibre,A≠0 → 0<metric A A) {c : M} (chart : (μ x).1.1∈(extChartAt IM c).source)
    (u : Cov) (v : rightAt (Forms P (PacketSite P p x)) (Cmp P p x hx imm) u) :
    let hs := P.within_support (materialRawDecode (n := n) p,x) hx
    let change := (P.cotangentReindex (PacketSite P p x) hs).trans (originalChartCotangentEquiv chart)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord) radius B (μ x) names frame p
    let shape := chartNamedShape j chart packet.toLinearMap
    let e := fun i => metricRowCoefficient metric shape (mixedStressCovector j (change u) (change v.val))
      ((EuclideanSpace.basisFun (Fin h) ℝ) i)
    e=P.gaussianNormalRead p x hx names frame u v.val ∧
      weakNormalCovector names frame e=P.physicalWeakReading b p (PacketSite P p x) hs imm sur u v := by
  intro hs change packet shape e
  have tables := P.gaussian_full_shape_tables b width spray p x hx imm sur gonto names frame j metric positive
    chart u v.val v.property (fun _ => 0) b 0
  have named : e=P.gaussianNormalRead p x hx names frame u v.val := by
    funext i
    change metricRowCoefficient metric shape (mixedStressCovector j (change u) (change v.val))
      ((EuclideanSpace.basisFun (Fin _) ℝ) i)=_
    rw [tables.2.1]
    simp [chartOutputCovector_apply,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  obtain ⟨e',⟨rep,correct⟩,_⟩ := P.signed_weak_vector b width p (PacketSite P p x) hs imm sur gonto spray names frame u v
  have rep' (Q : Old (μ x).1.1) :
      ∑ i,e' i*(packet Q) i=originalPolarRow (μ x).1.1
        (P.cotangentReindex (PacketSite P p x) hs u) (P.cotangentReindex (PacketSite P p x) hs v.val) Q := by
    simpa only [packet,gaussianValuePacket,
      materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width radius B spray] using rep Q
  have equal := P.gaussianNormalRead_unique b width spray p x hx imm sur gonto names frame u v.val e' rep'
  exact ⟨named,(congrArg (weakNormalCovector names frame) (named.trans equal)).trans correct⟩

variable {b} in
/-- The high group keeps its appointed pair of independent weak duals
when represented by P04's metric row on the complete terminal output. -/
theorem MaterialKernelPatch.RawSignedProgram.high_named_weak_independent
    (L : P.RawSignedProgram b q a ha imm F) (w : ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)) (within : w∈L.region)
    (hp : w.1∈P.rawSource) (group : Groups)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (gonto : Surjective (Hold (Mark w))) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)

    (j : Fibre≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (positive : ∀ A : Fibre,A≠0 → 0<metric A A) {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source) :
    let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hp
    let change := (P.cotangentReindex (At w) hs).trans (originalChartCotangentEquiv chart)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord) radius B (μ w.1.2) names frame w.1.1
    let shape := chartNamedShape j chart packet.toLinearMap
    LinearIndependent ℝ (fun i : Fin 2 => nativeWeakOutputRead names
      (metricRowCoefficient metric shape (mixedStressCovector j (change (L.u group w)) (change (L.right group w i))))) := by
  intro hs change packet shape
  obtain ⟨_,_,_,_,_,sur,member,hi,_⟩ := L.physical w within
  let v := fun i : Fin 2 => (⟨L.right group w i,member group i⟩ : rightAt (Forms P (At w)) (CmpAt w hp) (L.u group w))
  let weak := fun i : Fin 2 => P.physicalWeakReading b w.1.1 (At w) hs imm sur (L.u group w) (v i)
  have independent : LinearIndependent ℝ weak :=
    hi.comp (fun i : Fin 2 => (group,i)) (fun _ _ h => congrArg Prod.snd h)
  have eq (i : Fin 2) := (P.gaussian_metric_weak_read b width spray w.1.1 w.1.2 hp imm sur gonto names frame j metric
    positive chart (L.u group w) (v i)).2
  let cov := fun i => metricRowCoefficient metric shape
    (mixedStressCovector j (change (L.u group w)) (change (L.right group w i)))
  have ident : (weakDualOfCoefficients frame) ∘ (fun i => nativeWeakOutputRead names (cov i))=weak := by
    funext i
    exact (weakNormalCovector_from_native names frame (cov i)).trans (eq i)
  apply LinearIndependent.of_comp (weakDualOfCoefficients frame)
  rwa [ident]


variable {b} in
/-- Membership in the previously purchased structured ball suffices on
the original room. The input distance is for the actual complete jet;
all the other clauses of installed success are derived here from the
one signed group, in its true metric and chart. -/
theorem MaterialKernelPatch.RawSignedProgram.installed_at_core_of_jet_distance
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (group : Groups) (v : Fin 96 → ℝ) (K : Set ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)) (κ : ℝ) (core : L.gaussianCoreReadings g group v K κ)
    (sub : K⊆L.region) (w : ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)) (within : w∈K) (hw : w.1∈P.rawSource)
    (gonto : Surjective (Hold (Mark w)))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h)
    (distance : dist (L.terminalGroupTarget w hw group names frame j metric coords chart jet) (P.continuedGaussianTarget b q a ha imm
      (completeOutputOrder «D».beforePulse (n-1)) (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
      (fun x => originalGaussianTangent b (μ x).1.1) L.u L.right L.left w group)≤κ) :
    let p := w.1.1
    let x := w.1.2
    let e := P.varyingStressEquiv b q a ha p x hw imm
    let nat := P.nativeStressAtMark b p x hw imm
    let τ₁ := e ((cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker).symm w.2)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names frame p
    InstalledCubicSuccess j metric coords (chartNamedShape j chart packet.toLinearMap) jet
      (originalChartTensorEquiv j chart (nat τ₁).val) sign := by
  intro p x e nat τ₁ packet
  exact ⟨_,_,_,L.installed_rows_at_core_of_jet_distance (g := g) width spray group v K κ core sub w within hw gonto
    names frame j metric coords chart jet distance⟩


end Program
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
