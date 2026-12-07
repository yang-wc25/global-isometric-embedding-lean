import CriticalEmbedding.Coefficients.ElectedMaterialWindow
import CriticalEmbedding.Incidence.MaterialTableElection

/-! Exact passage from the actually named scalar firsts to the funded
matrix used for short-list detection. Both sides use the same material
tangent basis and the same global scalar functions. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Function Matrix Bundle Manifold Filter Incidence Incidence.JointDetector Incidence.OldRows
  Incidence.OldClassification Incidence.BaselineBlocks Incidence.MasterGroup Incidence.FundedBaseline Continuation
open scoped Classical BigOperators Topology ContDiff

section Rows

variable {J T : Type*} [Fintype J] [AddCommGroup T] [Module ℝ T] {n q : ℕ}

def linearMaterialFirst (a : J → ℝ) (α : J → T →ₗ[ℝ] ℝ) : T →ₗ[ℝ] ℝ := ∑ j, a j • α j

def basisFirstMatrix (b : Module.Basis (Fin n) ℝ T) (α : J → T →ₗ[ℝ] ℝ) : Matrix (Fin n) J ℝ :=
  fun i j => α j (b i)

theorem basisFirstMatrix_mulVec (b : Module.Basis (Fin n) ℝ T) (α : J → T →ₗ[ℝ] ℝ)
    (a : J → ℝ) (i : Fin n) : (basisFirstMatrix b α).mulVec a i = linearMaterialFirst a α (b i) := by
  simp only [Matrix.mulVec,dotProduct,basisFirstMatrix,linearMaterialFirst,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The relation among the actual finite rows is exactly the intrinsic
tensor relation, including off-diagonal terms. -/
theorem actualRows_kernel_iff_intrinsic (b : Module.Basis (Fin n) ℝ T) (α : J → T →ₗ[ℝ] ℝ)
    (r : Fin q → J → ℝ) (w : Fin q → ℝ) :
    combination (actualRows (basisFirstMatrix b α) (fun i => Funded.covectorSquare (r i))) w = 0 ↔
      (∑ i, w i • (linearMaterialFirst (r i) α).smulRight (linearMaterialFirst (r i) α)) = 0 := by
  let D := ∑ i, w i • (linearMaterialFirst (r i) α).smulRight (linearMaterialFirst (r i) α)
  let S := combination (actualRows (basisFirstMatrix b α) (fun i => Funded.covectorSquare (r i))) w
  have he (a t : Fin n) : S a t = D (b a) (b t) := by
    have row (i : Fin q) : evaluate (basisFirstMatrix b α) (Funded.covectorSquare (r i)) a t =
        linearMaterialFirst (r i) α (b a) * linearMaterialFirst (r i) α (b t) := by
      rw [LargeSupport.FundedMaterial.evaluate_square]
      change (basisFirstMatrix b α).mulVec (r i) a * (basisFirstMatrix b α).mulVec (r i) t = _
      rw [basisFirstMatrix_mulVec,basisFirstMatrix_mulVec]
    simp only [S,D,combination,actualRows,Matrix.sum_apply,Matrix.smul_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul,row]
  constructor
  · intro h
    change S = 0 at h
    apply b.ext
    intro a
    apply b.ext
    intro t
    exact (he a t).symm.trans (congrFun (congrFun h a) t)
  · intro h
    change D = 0 at h
    ext a t
    exact (he a t).trans (by rw [h]; rfl)

end Rows

section Scalars

variable {E H M J : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}

def linearMaterialPotential (a : J → ℝ) (G : J → M → ℝ) (x : M) : ℝ := ∑ j, a j * G j x

theorem linearMaterialPotential_smooth (a : J → ℝ) (G : J → M → ℝ)
    (hG : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G j)) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (linearMaterialPotential a G) :=
  contMDiff_finsetSum fun j _ => contMDiff_const.mul (hG j)

theorem linearMaterialPotential_first (a : J → ℝ) (G : J → M → ℝ)
    (hG : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G j)) (x : M) :
    intrinsicScalarFirst (I := I) (linearMaterialPotential a G) x =
      linearMaterialFirst a (fun j => intrinsicScalarFirst (I := I) (G j) x) := by
  let c := extChartAt I x
  have hx := mem_extChartAt_source (I := I) x
  let y := c x
  have hy : y ∈ c.target := c.map_source hx
  let g (j : J) := G j ∘ c.symm
  let D := ContinuousLinearMap.pi (fun j => fderiv ℝ (g j) y)
  let L : (J → ℝ) →L[ℝ] ℝ := ∑ j, a j • ContinuousLinearMap.proj j
  have hd (j : J) : DifferentiableAt ℝ (g j) y :=
    ((((hG j).comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target (I := I) x).mem_nhds hy)).differentiableAt (by simp)
  have hD : HasFDerivAt (fun z j => g j z) D y := hasFDerivAt_pi.mpr fun j => (hd j).hasFDerivAt
  have hL (u : J → ℝ) : L u = ∑ j, a j * u j := by simp [L,ContinuousLinearMap.sum_apply,smul_eq_mul]
  have hfun : linearMaterialPotential a G ∘ c.symm = (fun z => L (fun j => g j z)) :=
    funext fun z => (hL _).symm
  have hpair : fderiv ℝ (fun z => L (fun j => g j z)) y = L.comp D :=
    (L.hasFDerivAt.comp y hD).fderiv
  have htop := mvfderiv_eq_chart_first hx ((linearMaterialPotential_smooth a G hG).mdifferentiableAt (by simp))
  have hfirst (j : J) := mvfderiv_eq_chart_first hx ((hG j).mdifferentiableAt (by simp))
  ext u
  change mvfderiv I (linearMaterialPotential a G) x u = _
  rw [htop]
  change fderiv ℝ (linearMaterialPotential a G ∘ c.symm) y (mvfderiv I c x u) = _
  rw [hfun,hpair]
  change L (D (mvfderiv I c x u)) = _
  rw [hL]
  simp only [linearMaterialFirst,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    intrinsicScalarFirst,ContinuousLinearMap.coe_coe,hfirst]
  rfl

end Scalars

section FundedRows

variable {E H M I₀ Q T : Type*} [Fintype I₀] [Fintype Q] [Fintype T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {n q m v : ℕ}

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) := Fintype.ofFinite _

/-- The sharp short witness of the retained old and funded banks is
read on the actual scalar tuple. The formal exclusions come from the
prior rank, short-kernel, flagged-line and enabled-bank elections. -/
theorem intrinsic_funded_short_witness (hn : 0 < n) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ) (hc : ∀ j, c j ≠ 0)
    (name : Fin q ≃ FullName (Name (fun i p => p ∈ oldRetainedLines n hn i) I₀) Q T)
    (e : Fin v ≃ FullVertex (OldVertices (Fin (2*n) ⊕ Fin (2*n)) (RetainedPlanePoint n) I₀ Q T) (Fin (m+12)) Q T)
    (G : FullVertex (OldVertices (Fin (2*n) ⊕ Fin (2*n)) (RetainedPlanePoint n) I₀ Q T) (Fin (m+12)) Q T → M → ℝ)
    (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) :
    let F (i : Fin q) := linearMaterialPotential (tableFirst layout enabled (old c) (fallback c) (name i)) G
    let P := basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (G j) x)
    let r := inverseShifts (O := OldIsolates I₀ Q T) c
    let B := SharpBaseline.fundedSquares layout enabled c name
    let actual := actualRows P B
    let S := fun u => columnSet (combination B u)
    (∀ u, combination actual u = 0 → (combination B u).rank ≤ 2) →
    (∀ u t, combination actual u = 0 → combination actual t = 0 → u ≠ 0 → t ≠ 0 →
      Module.finrank ℝ (Funded.supportedFirstKernel P (S u ∪ S t)) ≤ 1) →
    (∀ j, Issued r j → flagReading r j (P.submatrix id Sum.inl) ≠ 0) →
    (∀ u, combination actual u = 0 → u ≠ 0 → ∀ a, enabled a →
      LinearIndependent ℝ (fun i : {i // i ∈ S u ∧ tag i = some a} => P.col i.val)) →
    Module.finrank ℝ (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker ≤ 1 ∧
    (∀ u : Fin q → ℝ, u ≠ 0 → (∑ i, u i • intrinsicScalarSquare (I := I) (F i) x) = 0 →
      ShortWitness (siteColorBound (2^retainedPlaneExponent n+1)) (fun a j => P a (e j))) := by
  intro F P r B act S hr hu hf hb
  let α j := intrinsicScalarFirst (I := I) (G j) x
  let form i := tableFirst layout enabled (old c) (fallback c) (name i)
  have hΦ (i : Fin q) : intrinsicScalarFirst (I := I) (F i) x = linearMaterialFirst (form i) α :=
    linearMaterialPotential_first (form i) G hG x
  have identity (u : Fin q → ℝ) : combination act u = 0 ↔ (∑ i, u i • intrinsicScalarSquare (I := I) (F i) x) = 0 := by
    have rows : act=actualRows (basisFirstMatrix b α) (fun i => Funded.covectorSquare (form i)) := rfl
    rw [rows]
    simp only [intrinsicScalarSquare,hΦ]
    exact actualRows_kernel_iff_intrinsic b α form u
  obtain ⟨hc₀,hshort⟩ := SharpBaseline.retained_baseline_exit hn layout enabled c hc name e P hr hu hf hb
  have hker : (combinationLinearMap act).ker =
      (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker := by
    ext u
    change combination act u=0 ↔ (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)) u=0
    rw [Fintype.linearCombination_apply]
    exact identity u
  refine ⟨?_,fun u hne h => hshort u hne ((identity u).mpr h)⟩
  rw [← hker]
  exact hc₀

end FundedRows

#print axioms actualRows_kernel_iff_intrinsic
#print axioms intrinsic_funded_short_witness

end CriticalEmbedding.Coefficients
