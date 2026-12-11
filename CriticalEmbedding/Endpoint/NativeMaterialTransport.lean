import CriticalEmbedding.Endpoint.NativeWhitenedTransport
import GlobalEmbedding.Paper.SmoothPositiveMatrixRoot

/-!
# One early material section for the actual native primary

An image section is chosen before the finite transport order. Its fixed
probes extend over an open constant-rank material window, and the same
section occurs in the physical coefficient list and its buffer-normalized
material functions. No equality between separately chosen right inverses
is used. The actual positive matrix root is the existing root, with its
material derivatives obtained from the positive symmetric cone.
-/

noncomputable section
open Set Filter MeasureTheory Manifold Bundle Matrix MvPolynomial
open scoped Topology ContDiff BigOperators ComplexOrder MatrixOrder ComplexConjugate Matrix Classical
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open GlobalEmbedding.Paper

variable {n : ℕ}
local notation "I₀" => Fin n
local notation "X₀" => E n
local notation "MatR" => Matrix I₀ I₀ ℝ
local notation "MatC" => Matrix I₀ I₀ ℂ

section SameSection
variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- The real whitening and full finite transport allow an explicit image
section. This is the section that will later be varied smoothly on the
material patch; neither the physical list nor its normalized list is
reselected after the recursion. -/
theorem actual_whitened_transport_factor_with_section (S : ℕ) (H : MatC) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (z : X₀)
    (car conn : X₀ → Matrix κ ν ℂ) (dir : I₀ → X₀ → Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ)
    (reg : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z)
    (rL : ∀ a i,conj (L a i)=L a i) (rC : ∀ a j,conj (car z a j)=car z a j)
    (rT : ∀ i a j,conj (spatialEntries car z i a j)=spatialEntries car z i a j)
    (rA : ∀ i a j,conj (dir i z a j)=dir i z a j)
    (R : Matrix ν κ ℂ)
    (sectionEq : ∀ y ∈ (Complex.I • car z).mulVecLin.range,
      (Complex.I • car z) *ᵥ (R *ᵥ y)=y) :
    let X := (L*symbolColumns (fun i => dir i z) B).transpose
    let F := -(L*symbolColumns (spatialEntries car z) B).transpose
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) X
    let M := Complex.I • car z
    H*X=F → (phaseRowGram X F).PosDef → car z *ᵥ B=0 → M.mulVecLin.range=L.mulVecLin.ker →
    (∀ u ≤ 3*S+n, ∀ v ≤ 3*S+n, ((u:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
      ((v:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z) ≠ 0) →
    let W := physicalCoframe H hs hp
    let H' := whitenedHessian H
    let U := realMatrixC (nativeRoot H)*X
    let P := stressOperators 1 H' (W z) (sourceCoordinates W car) (sourceCoordinates W conn)
      (directionCoordinates W (nativeRoot H) dir)
    let vs := transportCoefficients P M L B 1 U S R
    vs.length = S+1 ∧ GradedCoefficients vs ∧ CoefficientsVanish P vs ∧
      polyApply (constMatrix L) (coefficientRow P 1 vs)=0 ∧
      ∀ d b : {r:ℝ // 0<r},∀ w : ℝ,∀ y : X₀,∀ a,
        let f := fun (p : ν → MvPolynomial I₀ ℂ) =>
          let x := z+((d:ℝ)*(Real.sqrt 2)⁻¹) • W.symm y
          let v := fun j => eval (fun i => (y i:ℂ)) (p j)
          Complex.I*(car x *ᵥ v) a+
            (d:ℂ)*(∑ l,(dir l x *ᵥ (fun j => ∑ i,(nativeRoot H i l:ℂ)*
              eval (fun t => (y t:ℂ)) (envelopeRow 1 H' i (p j)))) a)+
            (d:ℂ)^2*(conn x *ᵥ v) a
        let tails := observedTail (d:ℂ) f (fun k p => eval (fun i => (y i:ℂ)) (P k p a))
        (w:ℂ)*waveValue (d:ℂ) f vs=((w:ℂ)*((d:ℂ)/(b:ℂ))^S)*
          ((b:ℂ)^S*(d:ℂ)*tailValue tails 1 vs) := by
  intro X F Z M interp hG null range reserve W H' U P vs
  let car' := sourceCoordinates W car
  let conn' := sourceCoordinates W conn
  let dir' := directionCoordinates W (nativeRoot H) dir
  have carrier : car' (W z)=car z := congrArg car (W.symm_apply_apply z)
  have directions : (fun i => dir' i (W z))=directionChange (nativeRoot H) (fun i => dir i z) := by
    funext i
    simp only [dir',directionCoordinates,W.symm_apply_apply]
  have spatial := spatialEntries_sourceCoordinates H hs hp car z reg
  change spatialEntries car' (W z)=directionChange (nativeBack H).transpose (spatialEntries car z) at spatial
  have Ueq : (L*symbolColumns (fun i => dir' i (W z)) B).transpose=U := by
    rw [directions,projected_directionChange]
  have phase : H'*(L*symbolColumns (fun i => dir' i (W z)) B).transpose =
      -(L*symbolColumns (spatialEntries car' (W z)) B).transpose := by
    rw [spatial,directions]
    exact whitened_projected_interpolation H hs hp _ _ L B interp
  have gramEq : twoColumnGram U=twoColumnGram Z := nativeRoot_gram H hs hp X
  have pos : (twoColumnGram U).PosDef := by
    rw [gramEq,show twoColumnGram Z=phaseRowGram X F from
      sqrtWeightedColumns_gram_eq_phaseRowGram H X F hs interp hp.posSemidef]
    exact hG
  have eqs := nativeRoot_spectrum H hs hp X
  have paid (u : ℕ) (hu : u≤3*S+Fintype.card I₀) (v : ℕ) (hv : v≤3*S+Fintype.card I₀) :
      ((u:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
        ((v:ℝ)+1)*spectralMinus (gramCross U) (gramDet U) ≠ 0 := by
    rw [show gramCross U=gramCross Z from eqs.1,show gramDet U=gramDet Z from eqs.2.1]
    exact reserve u (by simpa using hu) v (by simpa using hv)
  have solve := actual_stress_transport_coefficients S 1 zero_lt_one H' (W z) car' conn' dir' L B rL
    (fun i a j => by
      change conj (spatialEntries car' (W z) i a j) = spatialEntries car' (W z) i a j
      rw [spatial]
      exact directionChange_real (nativeBack H).transpose _ rT i a j)
    (fun i a j => by
      have eq := congrArg (fun d : I₀ → Matrix κ ν ℂ => d i a j) directions
      change conj (dir' i (W z) a j) = dir' i (W z) a j
      rw [eq]
      exact directionChange_real (nativeRoot H) _ rA i a j)
    (fun a j => by rw [carrier]; exact rC a j)
    (whitenedHessian_symm H hs) (whitenedHessian_imaginary H hs hp) phase
    (by rwa [carrier]) (by rwa [carrier]) (by rwa [Ueq]) (by rw [Ueq]; exact paid)
    R (by rw [carrier]; exact sectionEq) S le_rfl
  change
    (transportCoefficients P (Complex.I • car' (W z)) L B 1
      (L*symbolColumns (fun i => dir' i (W z)) B).transpose S R).length=S+1 ∧ _ at solve
  rw [carrier,Ueq] at solve
  refine ⟨solve.1,solve.2.1,solve.2.2.1,solve.2.2.2,?_⟩
  intro d b w y a
  have h := observedStress_factor S 1 d.property b.property w H' (W z) y car' conn' dir' vs
    solve.1 solve.2.2.1 a
  simpa only [car',conn',dir',whitened_observedStress,mul_one] using h

end SameSection

section NativeSection
open CriticalEmbedding.Phase1
variable {k : ℕ} {M S : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} («D» : NormalMeanChart S k F e σ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ

/-- The exact original native stress uses the section chosen before the
order and all physical widths. Rank and left-kernel completeness follow
from the original ordinary sample, as in the pointwise construction. -/
theorem ordinary_whitened_physical_trace_with_section (order : ℕ) (z : X₀) (hz : z∈«D».domain) (ξ : StrongDual ℝ X₀)
    (b : Fin 2 → StrongDual ℝ X₀) (l : Fin 2 → S) (H : Matrix I₀ I₀ ℂ)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l H)
    (frame : Module.Basis κ ℝ («D».row z).ker) (dim : Module.finrank ℝ («D».row z).ker=n)
    (ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row z) ξ).ker=2)
    (R : Matrix I₀ κ ℂ)
    (sectionEq : ∀ y ∈ (Complex.I • physicalKernelSymbol «D».stress (materialKernelRows «D» z frame) ξ z).mulVecLin.range,
      (Complex.I • physicalKernelSymbol «D».stress (materialKernelRows «D» z frame) ξ z) *ᵥ (R *ᵥ y)=y) :
    let pair := nativePhysicalPair «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
    (∀ u≤3*order+n,∀ v≤3*order+n, ((u:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
      ((v:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z) ≠ 0) →
    let rows := materialKernelRows «D» z frame
    let B := nativeRightColumn b
    let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row z) frame l (fun i => (sample.2.1 i).1) i a:ℂ)
    let G := F ∘ (e.symm : X₀ → M)
    let car := physicalKernelSymbol «D».stress rows ξ
    let con := physicalConnectionMatrix «D».stress G rows
    let dir := fun i => physicalKernelSymbol «D».stress rows (InnerProductSpace.toDual ℝ X₀ (e₀ i))
    let W := physicalCoframe H sample.2.2.1 sample.2.2.2.2.1
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    let P := stressOperators 1 H' (W z) (sourceCoordinates W car) (sourceCoordinates W con)
      (directionCoordinates W (nativeRoot H) dir)
    let vs := transportCoefficients P (Complex.I • car z) L B 1 (realMatrixC (nativeRoot H)*pair.1) order R
    vs.length=order+1 ∧ GradedCoefficients vs ∧ CoefficientsVanish P vs ∧
      (∃ tail : List (I₀ → MvPolynomial I₀ ℂ), vs = tail ++ [(fun i => C (B i) : I₀ → MvPolynomial I₀ ℂ)]) ∧
      ∀ d β : ℝ, 0<d → 0<β → ∀ x : X₀,∀ a,
        let Y := primaryNormalized 1 (W z) d (W x)
        let q := fun f => observedStress 1 d H' (W z) Y (sourceCoordinates W car) (sourceCoordinates W con)
          (directionCoordinates W (nativeRoot H) dir) f a
        let tails := observedTail (d:ℂ) q (fun i f => eval (fun t => (Y t:ℂ)) (P i f a))
        complexCovectorStress «D».stress G
          (fun y => finitePrimaryCovector 1 H' ξ' (W z) d vs (W y)) x (rows x a) =
          primaryCarrier H ξ z d x*((d:ℂ)^2*((d:ℂ)/(β:ℂ))^order)*
            ((β:ℂ)^order*(d:ℂ)*tailValue tails 1 vs) := by
  intro pair Z paid rows B L G car con dir W H' ξ' P vs
  have ⟨base,sm,within⟩ := materialKernelRows_spec «D» z hz frame
  have reg (a : κ) := ((sm a).contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp)
  have tables := native_physical_symbol_tables «D».stress («D».metric z) («D».positive z hz) «D».row z
    («D».onto z hz) ((«D».rowSmooth.contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp)) frame
    rows base reg within ξ b l sample.1 (fun i => (sample.2.1 i).1)
  have du : (L*symbolColumns (fun i => dir i z) B).transpose=pair.1 := tables.1
  have dt : -(L*symbolColumns (spatialEntries car z) B).transpose=pair.2 := tables.2.1
  have interp : H*pair.1=pair.2 := sample.2.2.2.1
  have gram : (phaseRowGram pair.1 pair.2).PosDef := sample.2.2.2.2.2.2.1
  have rang := marked_ordinary_cokernel «D» z hz ξ b l H sample frame dim ordinary
  have rc (a : κ) (i : I₀) := (mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ X₀ (e₀ i))).differentiableAt.comp z (reg a)
  have canceled := actual_whitened_transport_factor_with_section order H sample.2.2.1 sample.2.2.2.2.1 z car con dir L B
    (fun a i => Complex.ofRealCLM.differentiableAt.comp z (rc a i))
    (fun _ _ => Complex.conj_ofReal _) (fun _ _ => Complex.conj_ofReal _)
    (fun i a v => physicalKernelSymbol_fderiv_real «D».stress rows ξ z _ a v (rc a v))
    (fun _ _ _ => Complex.conj_ofReal _) R sectionEq (by rwa [du,dt]) (by rwa [du,dt]) tables.2.2 rang
    (by rw [du]; exact paid)
  rw [du] at canceled
  refine ⟨canceled.1,canceled.2.1,canceled.2.2.1,whitened_seed_retained P _ L b _ order _,?_⟩
  intro d β hd hβ x a
  exact finite_whitened_original_trace_factor «D».stress G rows H sample.2.2.1 sample.2.2.2.2.1 ξ z x d β hd hβ
    order vs canceled.1 canceled.2.2.1 a

end NativeSection

section EarlyPivot

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- The finite probes are chosen from the image of the actual matrix at
one material point. There is no transport order, width or derivative
order in this choice. The zero image is allowed. -/
theorem exists_fixed_image_pivot (M : Matrix κ ν ℂ) :
    ∃ (probe : Matrix (Fin (Module.finrank ℂ M.mulVecLin.range)) κ ℂ)
      (cols : Matrix ν (Fin (Module.finrank ℂ M.mulVecLin.range)) ℂ),
      probe*M*cols=1 := by
  classical
  let τ := Fin (Module.finrank ℂ M.mulVecLin.range)
  let basis := Module.finBasis ℂ M.mulVecLin.range
  let col : (τ → ℂ) →ₗ[ℂ] (ν → ℂ) :=
    (symbolSection M).comp basis.equivFun.symm.toLinearMap
  let read : (κ → ℂ) →ₗ[ℂ] (τ → ℂ) :=
    basis.equivFun.toLinearMap.comp M.mulVecLin.range.subtype.leftInverse
  refine ⟨read.toMatrix',col.toMatrix',?_⟩
  have values (v : τ → ℂ) : (read.toMatrix'*M*col.toMatrix') *ᵥ v=v := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    simp only [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply]
    change basis.equivFun (M.mulVecLin.range.subtype.leftInverse
      (M *ᵥ symbolSection M (basis.equivFun.symm v)))=v
    rw [symbolSection_spec]
    change basis.equivFun (M.mulVecLin.range.subtype.leftInverse
      (M.mulVecLin.range.subtype (basis.equivFun.symm v))) = v
    rw [LinearMap.leftInverse_apply_of_inj M.mulVecLin.range.ker_subtype, basis.equivFun.apply_symm_apply]
  ext i j
  have entry := congrFun (values (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one,Matrix.col_apply,Matrix.one_apply,Pi.single_apply,eq_comm] using entry

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A constant-rank source has a genuine open material window with a
single fixed pivot. The right inverse is valid on the whole image and
is smooth on that window, before choosing any finite Gaussian solve. -/
theorem exists_material_pivot_window (Ω : Set Z) (op : IsOpen Ω) (M : Z → Matrix κ ν ℂ)
    (smooth : ∀ a i,ContDiffOn ℝ ∞ (fun z => M z a i) Ω) (z₀ : Z) (here : z₀∈Ω)
    (rank : ∀ z∈Ω,Module.finrank ℂ (M z).mulVecLin.range≤Module.finrank ℂ (M z₀).mulVecLin.range) :
    ∃ (probe : Matrix (Fin (Module.finrank ℂ (M z₀).mulVecLin.range)) κ ℂ)
      (cols : Matrix ν (Fin (Module.finrank ℂ (M z₀).mulVecLin.range)) ℂ) (U : Set Z),
      IsOpen U ∧ z₀∈U ∧ U⊆Ω ∧
      (∀ z∈U,(probe*M z*cols).det≠0) ∧
      (∀ i a,ContDiffOn ℝ ∞ (fun z => pivotComplement probe cols (M z) i a) U) ∧
      ∀ z∈U,∀ y∈(M z).mulVecLin.range,M z *ᵥ (pivotComplement probe cols (M z) *ᵥ y)=y := by
  classical
  obtain ⟨probe,cols,base⟩ := exists_fixed_image_pivot (M z₀)
  let A := fun z => probe*M z*cols
  have entries (i j) : ContDiffOn ℝ ∞ (fun z => A z i j) Ω :=
    ContDiffOn.sum fun v _ => (ContDiffOn.sum fun a _ => contDiffOn_const.mul (smooth a v)).mul contDiffOn_const
  have det : ContDiffOn ℝ ∞ (fun z => (A z).det) Ω := by
    simp only [Matrix.det_apply']
    fun_prop
  let U := Ω ∩ (fun z => (A z).det) ⁻¹' {a : ℂ | a≠0}
  have openU : IsOpen U := det.continuousOn.isOpen_inter_preimage op
    (isOpen_ne_fun continuous_id continuous_const)
  have hit : z₀∈U := ⟨here,by change (probe*M z₀*cols).det≠0; rw [base,Matrix.det_one]; exact one_ne_zero⟩
  have sub : U⊆Ω := inter_subset_left
  have nonzero (z) (hz : z∈U) : (probe*M z*cols).det≠0 := hz.2
  refine ⟨probe,cols,U,openU,hit,sub,nonzero,?_,?_⟩
  · exact pivotComplement_smooth probe cols (fun a i => (smooth a i).mono sub) nonzero
  · intro z hz
    apply pivotComplement_spec probe cols (M z) (isUnit_iff_ne_zero.mpr (nonzero z hz))
    simpa only [Fintype.card_fin] using rank z (sub hz)

end EarlyPivot

section RootRegularity

open scoped Matrix.Norms.L2Operator
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Entrywise smooth data are assembled by a finite linear map into
the operator-norm matrix space used by the positive-root theorem. -/
private theorem native_damping_matrix_smooth (H : Z → MatC) (Ω : Set Z)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) Ω) :
    ContDiffOn ℝ ∞ (fun z => realDampingMatrix (H z)) Ω := by
  let pack : (I₀ × I₀ → ℝ) →ₗ[ℝ] MatR :=
    { toFun := fun v i j => v (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have all : ContDiffOn ℝ ∞ (fun z (p : I₀ × I₀) => (H z p.1 p.2).im) Ω :=
    contDiffOn_pi.mpr fun p => Complex.imCLM.contDiff.comp_contDiffOn (smooth p.1 p.2)
  exact pack.toContinuousLinearMap.contDiff.comp_contDiffOn all

/-- The literal real root and its inverse are smooth in the native
material parameters. No eigenbasis is chosen, and empty coordinate
types are included by the symmetric-cone theorem. -/
theorem nativeRoot_material_entries (H : Z → MatC) (Ω : Set Z)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) Ω)
    (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef) :
    (∀ i j,ContDiffOn ℝ ∞ (fun z => nativeRoot (H z) i j) Ω) ∧
      (∀ i j,ContDiffOn ℝ ∞ (fun z => nativeBack (H z) i j) Ω) := by
  let S := selfAdjoint.submodule ℝ MatR
  let proj : MatR →L[ℝ] S :=
    (((2 : ℝ)⁻¹) • (ContinuousLinearMap.id ℝ MatR+
      (starL' ℝ : MatR ≃L[ℝ] MatR).toContinuousLinearMap)).codRestrict S (by
        intro X
        change star ((2 : ℝ)⁻¹ • (X+star X))=(2 : ℝ)⁻¹ • (X+star X)
        simp only [star_smul,star_trivial,star_add,star_star]
        rw [add_comm])
  let A := fun z => proj (realDampingMatrix (H z))
  have hA : ContDiffOn ℝ ∞ A Ω := proj.contDiff.comp_contDiffOn (native_damping_matrix_smooth H Ω smooth)
  have same (z) (hz : z∈Ω) : (A z : MatR)=realDampingMatrix (H z) := by
    have adj := (realDampingMatrix_pos (H z) (symm z hz) (positive z hz)).posSemidef.isHermitian
    change (2 : ℝ)⁻¹ • (realDampingMatrix (H z)+star (realDampingMatrix (H z)))=realDampingMatrix (H z)
    rw [adj.star_eq,← two_smul ℝ _,smul_smul]
    norm_num
  have cone (z) (hz : z∈Ω) : (A z : MatR).PosDef := by
    rw [same z hz]
    exact realDampingMatrix_pos (H z) (symm z hz) (positive z hz)
  have roots : ContDiffOn ℝ ∞ (fun z => CFC.sqrt (A z : MatR)) Ω := by
    intro z hz
    exact ((smooth_positive_matrix_root (A z) (cone z hz)).2.2.2.1.comp_contDiffWithinAt z (hA z hz))
  have backs : ContDiffOn ℝ ∞ (fun z => (CFC.sqrt (A z : MatR))⁻¹) Ω := by
    intro z hz
    exact ((smooth_positive_matrix_root (A z) (cone z hz)).2.2.2.2.1.comp_contDiffWithinAt z (hA z hz))
  let ev (i j : I₀) : MatR →ₗ[ℝ] ℝ :=
    { toFun := fun T => T i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  constructor
  · intro i j
    apply ((ev i j).toContinuousLinearMap.contDiff.comp_contDiffOn roots).congr
    intro z hz
    change nativeRoot (H z) i j=CFC.sqrt (A z : MatR) i j
    rw [same z hz]
    rfl
  · intro i j
    apply ((ev i j).toContinuousLinearMap.contDiff.comp_contDiffOn backs).congr
    intro z hz
    change nativeBack (H z) i j=(CFC.sqrt (A z : MatR))⁻¹ i j
    rw [same z hz]
    rfl

end RootRegularity

section WhitenedEntries
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Both sides of the true Hessian congruence are differentiated in
the original material variable. All factors are the actual real inverse
root, so none of its derivatives is discarded. -/
theorem whitenedHessian_material_entries (H : Z → MatC) (Ω : Set Z)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) Ω)
    (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef) :
    ∀ i j,ContDiffOn ℝ ∞ (fun z => whitenedHessian (H z) i j) Ω := by
  have back := (nativeRoot_material_entries H Ω smooth symm positive).2
  intro i j
  simp only [whitenedHessian, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffOn.sum fun a _ => (ContDiffOn.sum fun b _ =>
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (back b i)).mul (smooth b a)).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (back a j))

end WhitenedEntries

section LiteralMaterials

variable {κ ν Z : Type*} [Fintype κ] [Fintype ν] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Poly" => MvPolynomial I₀ ℂ
local notation "ColN" => ν → Poly
local notation "ColK" => κ → Poly

/-- The true spatial Taylor coefficients of a jointly smooth physical
array remain smooth when its center is a material parameter. The
derivatives are in the observer variable only, before evaluation at
that same moving center. -/
theorem entryTaylor_material_smooth (Ω : Set Z) (f : Z × X₀ → ℂ)
    (smooth : ContDiff ℝ ∞ f) (center : Z → X₀) (hc : ContDiffOn ℝ ∞ center Ω) (k : ℕ) :
    SmoothCoefficientsOn Ω (fun z => entryTaylor (fun y => f (z,y)) (center z) k) := by
  have jets := (spatial_slice_jet_smooth f smooth k).comp_contDiffOn (contDiffOn_id.prodMk hc)
  let e := EuclideanSpace.basisFun I₀ ℝ
  have row (word : Fin k → I₀) : ContDiffOn ℝ ∞
      (fun z => iteratedFDeriv ℝ k (fun y => f (z,y)) (center z) (fun l => e (word l))) Ω :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => X₀) ℂ (fun l => e (word l))).contDiff.comp_contDiffOn jets
  unfold entryTaylor
  apply SmoothCoefficientsOn.mul (SmoothCoefficientsOn.const _)
  apply SmoothCoefficientsOn.sum
  intro word _
  simpa only [smul_eq_C_mul] using SmoothCoefficientsOn.scale (row word)
    (SmoothCoefficientsOn.const (∏ l : Fin k,X (word l) : Poly))

theorem matrixTaylor_material_smooth (Ω : Set Z) (m : ℝ)
    (q : Z → X₀ → Matrix κ ν ℂ)
    (smooth : ∀ a i,ContDiff ℝ ∞ (fun p : Z × X₀ => q p.1 p.2 a i))
    (center : Z → X₀) (hc : ContDiffOn ℝ ∞ center Ω) (k : ℕ) (a : κ) (i : ν) :
    SmoothCoefficientsOn Ω (fun z => matrixTaylor m (q z) (center z) k a i) :=
  SmoothCoefficientsOn.mul (SmoothCoefficientsOn.const _)
    (entryTaylor_material_smooth Ω _ (smooth a i) center hc k)

/-- All first entries are the genuine derivatives of the same carrier.
Their material derivatives include the displacement of its center. -/
theorem spatialEntries_material_smooth (Ω : Set Z) (q : Z → X₀ → Matrix κ ν ℂ)
    (smooth : ∀ a i,ContDiff ℝ ∞ (fun p : Z × X₀ => q p.1 p.2 a i))
    (center : Z → X₀) (hc : ContDiffOn ℝ ∞ center Ω) (l : I₀) (a : κ) (i : ν) :
    ContDiffOn ℝ ∞ (fun z => spatialEntries (q z) (center z) l a i) Ω := by
  have jets := (spatial_slice_jet_smooth _ (smooth a i) 1).comp_contDiffOn (contDiffOn_id.prodMk hc)
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => X₀) ℂ
    (fun _ => EuclideanSpace.basisFun I₀ ℝ l)
  have read := ev.contDiff.comp_contDiffOn jets
  change ContDiffOn ℝ ∞ (fun z => iteratedFDeriv ℝ 1 (fun y => q z y a i) (center z)
    (fun _ => EuclideanSpace.basisFun I₀ ℝ l)) Ω at read
  simpa only [spatialEntries,iteratedFDeriv_one_apply] using read

/-- The normalized operator is defined from the literal physical arrays.
The normalization of each higher Taylor row is its original power of b.
At order one the actual drift is unscaled. -/
def nativeMaterialOperator (m : ℝ) (H : MatC) (center : X₀)
    (car conn : X₀ → Matrix κ ν ℂ) (dir : I₀ → X₀ → Matrix κ ν ℂ) (b : ℂ) :
    ℕ → ColN → ColK :=
  materialStressOperator m H (drift (spatialEntries car center) (fun i => dir i center) H)
    (fun i => dir i center)
    (fun s => b^(s+1) • matrixTaylor m (fun y => Complex.I • car y) center (s+2))
    (fun s => b^(s+1) • matrixTaylor m conn center s)
    (fun s i => b^(s+1) • matrixTaylor m (dir i) center (s+1))

theorem nativeMaterialOperator_eq (m : ℝ) (H : MatC) (center : X₀)
    (car conn : X₀ → Matrix κ ν ℂ) (dir : I₀ → X₀ → Matrix κ ν ℂ) (b : ℂ)
    (k : ℕ) (hk : 0<k) :
    nativeMaterialOperator m H center car conn dir b k=
      normalizedOperator b (stressOperators m H center car conn dir) k := by
  funext f
  exact materialStressOperator_physical m H center car conn dir b k hk f

/-- The actual joint source, rather than a postulated action on smooth
polynomials, supplies the smooth normalized operator. A compact source
extension may be used here when its germ is the original physical field.
There is no restriction b≠0 in this statement. -/
theorem nativeMaterialOperator_smooth (Ω : Set Z) (m : ℝ) (H : Z → MatC)
    (center : Z → X₀) (car conn : Z → X₀ → Matrix κ ν ℂ)
    (dir : Z → I₀ → X₀ → Matrix κ ν ℂ) (b : Z → ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) Ω) (hc : ContDiffOn ℝ ∞ center Ω)
    (sc : ∀ a i,ContDiff ℝ ∞ (fun p : Z × X₀ => car p.1 p.2 a i))
    (sg : ∀ a i,ContDiff ℝ ∞ (fun p : Z × X₀ => conn p.1 p.2 a i))
    (sd : ∀ l a i,ContDiff ℝ ∞ (fun p : Z × X₀ => dir p.1 l p.2 a i))
    (hb : ContDiffOn ℝ ∞ b Ω) (k : ℕ) (f : Z → ColN) (hf : SmoothColumnOn Ω f) :
    SmoothColumnOn Ω (fun z => nativeMaterialOperator m (H z) (center z)
      (car z) (conn z) (dir z) (b z) k (f z)) := by
  let V := fun z i => dir z i (center z)
  have hV (i a j) : ContDiffOn ℝ ∞ (fun z => V z i a j) Ω :=
    (sd i a j).comp_contDiffOn (contDiffOn_id.prodMk hc)
  have hT (i a j) := spatialEntries_material_smooth Ω car sc center hc i a j
  have hD (i a j) : ContDiffOn ℝ ∞
      (fun z => drift (spatialEntries (car z) (center z)) (V z) (H z) i a j) Ω := by
    simp only [drift, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hT i a j).add (ContDiffOn.sum fun t _ => (hH t i).mul (hV t a j))
  have multiplied (a i) : ContDiff ℝ ∞ (fun p : Z × X₀ => (Complex.I • car p.1 p.2) a i) :=
    contDiff_const.mul (sc a i)
  apply materialStressOperator_smooth m H _ V _ _ _ k hH hD hV _ _ _ k le_rfl f hf
  · intro s _ a j
    simpa only [Matrix.smul_apply] using SmoothCoefficientsOn.scale (hb.pow (s+1))
      (matrixTaylor_material_smooth Ω m (fun z y => Complex.I • car z y) multiplied center hc (s+2) a j)
  · intro s _ a j
    simpa only [Matrix.smul_apply] using SmoothCoefficientsOn.scale (hb.pow (s+1))
      (matrixTaylor_material_smooth Ω m conn sg center hc s a j)
  · intro s _ i a j
    simpa only [Matrix.smul_apply] using SmoothCoefficientsOn.scale (hb.pow (s+1))
      (matrixTaylor_material_smooth Ω m (fun z => dir z i) (sd i) center hc (s+1) a j)

/-- Evaluating the material functions gives precisely the normalized
physical list, with the very same right inverse at every degree. This
identity is algebraic and remains true at b=0. -/
theorem materialCoefficients_same_physical_wave (m : ℝ) (H : Z → MatC) (center : Z → X₀)
    (car conn : Z → X₀ → Matrix κ ν ℂ) (dir : Z → I₀ → X₀ → Matrix κ ν ℂ)
    (R : Z → Matrix ν κ ℂ) (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ)
    (U : Z → Matrix I₀ (Fin 2) ℂ) (b : Z → ℂ) (s : ℕ) (z : Z) :
    let Q := fun p => nativeMaterialOperator m (H p) (center p) (car p) (conn p) (dir p) (b p)
    let P := stressOperators m (H z) (center z) (car z) (conn z) (dir z)
    (materialCoefficients Q R L B m U b s).map (fun f => f z)=
      normalizeHistory (b z) (transportCoefficients P (Complex.I • car z (center z))
        (L z) (B z) m (U z) s (R z)) := by
  intro Q P
  rw [materialCoefficients_eval]
  rw [normalizedCoefficients_congr (Q z) (normalizedOperator (b z) P) (R z) (L z) (B z) m (U z) (b z) s
    (fun k hk _ => nativeMaterialOperator_eq m (H z) (center z) (car z) (conn z) (dir z) (b z) k hk)]
  exact normalizedCoefficients_eq_raw P
    (fun k a f => stressOperators_scale m (H z) (center z) (car z) (conn z) (dir z) k a f)
    (R z) (Complex.I • car z (center z)) (L z) (B z) m (U z) (b z) s

/-- At a registered fixed pivot the genuine normalized physical
coefficients are smooth on the complete material window. The finite pole
reserve is needed only for the chosen order, while the same image section
is available independently of that order. -/
theorem native_material_coefficients_smooth {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Ω : Set Z) (s : ℕ) (m : ℝ) (hm : 0<m) (H : Z → MatC) (center : Z → X₀)
    (car conn : Z → X₀ → Matrix κ ν ℂ) (dir : Z → I₀ → X₀ → Matrix κ ν ℂ)
    (probe : Matrix τ κ ℂ) (cols : Matrix ν τ ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (U : Z → Matrix I₀ (Fin 2) ℂ) (b : Z → ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) Ω) (hc : ContDiffOn ℝ ∞ center Ω)
    (sc : ∀ a i,ContDiff ℝ ∞ (fun p : Z × X₀ => car p.1 p.2 a i))
    (sg : ∀ a i,ContDiff ℝ ∞ (fun p : Z × X₀ => conn p.1 p.2 a i))
    (sd : ∀ l a i,ContDiff ℝ ∞ (fun p : Z × X₀ => dir p.1 l p.2 a i))
    (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => L z a i) Ω)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) Ω)
    (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (unit : ∀ z∈Ω,(probe*(Complex.I • car z (center z))*cols).det≠0)
    (positive : ∀ z∈Ω,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z∈Ω,∀ u≤3*s+n,∀ v≤3*s+n,
      ((u:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z))≠0) :
    let Q := fun z => nativeMaterialOperator m (H z) (center z) (car z) (conn z) (dir z) (b z)
    let R := fun z => pivotComplement probe cols (Complex.I • car z (center z))
    ∀ j≤s,∀ f∈materialCoefficients Q R L B m U b j,SmoothColumnOn Ω f := by
  intro Q R
  have hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) Ω :=
    pivotComplement_smooth probe cols (fun a i => contDiffOn_const.mul
      ((sc a i).comp_contDiffOn (contDiffOn_id.prodMk hc))) unit
  exact materialCoefficients_smooth s Q R L B m hm U b
    (fun k _ _ f hf => nativeMaterialOperator_smooth Ω m H center car conn dir b hH hc sc sg sd hb k f hf)
    hR hL hB hU hb positive (by simpa only [Fintype.card_fin] using reserve)

end LiteralMaterials

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end
