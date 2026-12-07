import CriticalEmbedding.Coefficients.PrescribedMetricStress
import CriticalEmbedding.Foundations.Target
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The original smooth Riemannian metric in the material affine election

The compared matrix is the pullback of the given metric by the inverse
of each actual extended chart. Differentiating the chart identity
identifies it with the metric on the same transported basis used for
all the held scalar rows. Contraction of the resulting symmetric matrix
is then a functional on the material covariant tensors themselves.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Function Filter Bundle Manifold MeasureTheory Incidence Continuation Matrix
open scoped Classical ContDiff Topology BigOperators AtlasParameterInstances

private local instance materialCoordinateMatrixNorm {J L : Type*} [Fintype J] [Fintype L] :
    NormedAddCommGroup (Matrix J L ℝ) := inferInstanceAs (NormedAddCommGroup (J → L → ℝ))

private local instance materialCoordinateMatrixSpace {J L : Type*} [Fintype J] [Fintype L] :
    NormedSpace ℝ (Matrix J L ℝ) := inferInstanceAs (NormedSpace ℝ (J → L → ℝ))

section Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ}

/-- Differential of the inverse chart applied to one fixed model vector. -/
def inverseMaterialVector (c : M) (y v : E) : TangentSpace I ((extChartAt I c).symm y) :=
  mfderiv 𝓘(ℝ,E) I (extChartAt I c).symm y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)

/-- The inverse chart really inverts the material differential on the
open target, including away from the center of the chart. -/
theorem chartFirst_inverseMaterialVector (c : M) (y : E) (hy : y ∈ (extChartAt I c).target) (v : E) :
    mvfderiv I (extChartAt I c) ((extChartAt I c).symm y) (inverseMaterialVector c y v) = v := by
  let e := extChartAt I c
  have hds : MDifferentiableAt 𝓘(ℝ,E) I e.symm y :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).contMDiffAt
      ((isOpen_extChartAt_target (I := I) c).mem_nhds hy)).mdifferentiableAt (by simp)
  have hde : MDifferentiableAt I 𝓘(ℝ,E) e (e.symm y) := by
    apply mdifferentiableAt_extChartAt
    simpa only [e,extChartAt_source] using e.map_target hy
  have hid : (e ∘ e.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_extChartAt_target (I := I) c).mem_nhds hy] with z hz
    exact e.right_inv hz
  have h := hid.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp y hde hds,mfderiv_id] at h
  exact DFunLike.congr_fun h ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)

theorem inverseMaterialVector_eq_basis (b : Module.Basis (Fin n) ℝ E) (c : M)
    (y : E) (hy : y ∈ (extChartAt I c).target) (i : Fin n) :
    inverseMaterialVector c y (b i) = materialChartBasis b ((extChartAt I c).map_target hy) i := by
  let hx := (extChartAt I c).map_target hy
  let T := (chart_tangent_equiv hx).choose
  apply T.injective
  change T (inverseMaterialVector c y (b i)) = T (T.symm (b i))
  rw [T.apply_symm_apply]
  change (T : TangentSpace I ((extChartAt I c).symm y) →L[ℝ] E) _ = _
  rw [(chart_tangent_equiv hx).choose_spec]
  exact chartFirst_inverseMaterialVector c y hy (b i)

/-- The inverse-chart tangent vector is a smooth section over the
inverse chart map on its target. -/
theorem inverseMaterialVector_smooth (c : M) (v : E) :
    ContMDiffOn 𝓘(ℝ,E) I.tangent ∞
      (fun y => TotalSpace.mk' E ((extChartAt I c).symm y) (inverseMaterialVector c y v)) (extChartAt I c).target := by
  let e := extChartAt I c
  let p : E → ModelProd E E := fun y => (y,v)
  have hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞ p := by
    unfold p
    convert ContMDiff.prodMk (contMDiff_id : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : E => x))
      (contMDiff_const : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun _ : E => v)) using 2
    all_goals first | rfl | exact chartedSpaceSelf_prod.symm
  let s := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E)).symm ∘ p
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞ s := contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hp
  intro y hy
  have he : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm y :=
    (contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target (I := I) c).mem_nhds hy)
  have h : ContMDiffAt 𝓘(ℝ,E).tangent I.tangent ∞ (tangentMap 𝓘(ℝ,E) I e.symm) (s y) :=
    he.contMDiffAt_tangentMap (by simp)
  exact (h.comp y hs.contMDiffAt).contMDiffWithinAt

/-- The entries used in the C01 nonhomogeneous equation. -/
def prescribedMaterialMetric (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin n) ℝ E) (c : M) (y : E) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g.inner ((extChartAt I c).symm y) (inverseMaterialVector c y (b i)) (inverseMaterialVector c y (b j))

theorem prescribedMaterialMetric_symm (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin n) ℝ E) (c : M) (y : E) : (prescribedMaterialMetric g b c y).IsSymm := by
  ext i j
  exact g.symm _ _ _

theorem prescribedMaterialMetric_smooth (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin n) ℝ E) (c : M) :
    ContDiffOn ℝ ∞ (prescribedMaterialMetric g b c) (extChartAt I c).target := by
  let e := extChartAt I c
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  have h : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun y => prescribedMaterialMetric g b c y i j) e.target := by
    intro y hy
    have he := contMDiffOn_extChartAt_symm (I := I) (n := ∞) c y hy
    have hV := inverseMaterialVector_smooth (I := I) c (b i) y hy
    have hW := inverseMaterialVector_smooth (I := I) c (b j) y hy
    have hpair : ContMDiffWithinAt 𝓘(ℝ,E) (I.prod 𝓘(ℝ,ℝ)) ∞
        (fun t => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (e.symm t) (prescribedMaterialMetric g b c t i j))
        e.target y := by
      apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
      · exact g.contMDiff.contMDiffAt.comp_contMDiffWithinAt y he
      · exact hV
      · exact hW
    simp only [contMDiffWithinAt_totalSpace] at hpair
    exact hpair.2
  exact h.contDiffOn

/-- Evaluation on a chart source agrees with the unmodified input metric. -/
theorem prescribedMaterialMetric_at (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin n) ℝ E) {c x : M} (hx : x ∈ (extChartAt I c).source) (i j : Fin n) :
    prescribedMaterialMetric g b c (extChartAt I c x) i j =
      g.inner x (materialChartBasis b hx i) (materialChartBasis b hx j) := by
  let e := extChartAt I c
  have h (y : E) (hy : y ∈ e.target) : prescribedMaterialMetric g b c y i j =
      g.inner (e.symm y) (materialChartBasis b (e.map_target hy) i) (materialChartBasis b (e.map_target hy) j) := by
    unfold prescribedMaterialMetric
    rw [inverseMaterialVector_eq_basis b c y hy i,inverseMaterialVector_eq_basis b c y hy j]
  have atPoint (y : E) (hy : y∈e.target) (x' : M) (hx' : x'∈e.source) (eq : e.symm y=x') :
      prescribedMaterialMetric g b c y i j =
        g.inner x' (materialChartBasis b hx' i) (materialChartBasis b hx' j) := by
    subst x'
    exact h y hy
  exact atPoint (e x) (e.map_source hx) x hx (e.left_inv hx)

private theorem metricGram_posDef {T : Type*} [AddCommGroup T] [Module ℝ T]
    (B : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (hs : ∀ v w, B v w = B w v) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (b : Module.Basis (Fin n) ℝ T) : (Matrix.of fun i j => B (b i) (b j)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    exact hs _ _
  · intro u hu
    have hn : b.equivFun.symm u ≠ 0 := by
      exact fun h => hu (b.equivFun.symm.injective (h.trans (map_zero b.equivFun.symm).symm))
    have h := hp _ hn
    rw [b.equivFun_symm_apply] at h
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at h
    simpa only [dotProduct,Matrix.mulVec,Matrix.of_apply,Pi.star_apply,star_trivial,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm,hs] using h

theorem prescribedMaterialMetric_posDef (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (b : Module.Basis (Fin n) ℝ E) (c : M) (y : E) (hy : y ∈ (extChartAt I c).target) :
    (prescribedMaterialMetric g b c y).PosDef := by
  let e := extChartAt I c
  let x := e.symm y
  let B := materialChartBasis b (e.map_target hy)
  have he : prescribedMaterialMetric g b c y = Matrix.of fun i j => g.inner x (B i) (B j) := by
    ext i j
    exact congrArg₂ (fun v w => g.inner x v w) (inverseMaterialVector_eq_basis b c y hy i) (inverseMaterialVector_eq_basis b c y hy j)
  rw [he]
  exact metricGram_posDef (g.inner x).toLinearMap₁₂ (g.symm x) (g.pos x) B

end Metric

section Contraction

variable {T : Type*} [AddCommGroup T] [Module ℝ T] {n q : ℕ}

/-- Entrywise contraction on genuine covariant tensors in a tangent
basis. This acts on the whole fiber, also on nonsymmetric arguments. -/
def materialTensorContraction (b : Module.Basis (Fin n) ℝ T) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (T →ₗ[ℝ] T →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun A := ∑ i, ∑ j, A (b i) (b j)*Q i j
  map_add' A B := by
    simp only [LinearMap.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' s A := by
    simp only [LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

theorem materialTensorContraction_flip (b : Module.Basis (Fin n) ℝ T)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hs : Q.IsSymm) (A : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) :
    materialTensorContraction b Q A.flip = materialTensorContraction b Q A := by
  change (∑ i, ∑ j, A (b j) (b i) * Q i j) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs.apply i j]

theorem materialTensorContraction_square (b : Module.Basis (Fin n) ℝ T)
    (Q : Matrix (Fin n) (Fin n) ℝ) (α : T →ₗ[ℝ] ℝ) :
    materialTensorContraction b Q (α.smulRight α) = realMetricPair
      (Funded.covectorSquare (fun i => α (b i))) Q := by
  rfl

/-- A separating stress acts nontrivially on the true prescribed tensor
and vanishes on the entire linear span of the true scalar squares. -/
theorem contractPrescribedRowSpan (b : Module.Basis (Fin n) ℝ T)
    (g : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (α : Fin q → T →ₗ[ℝ] ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hs : Q.IsSymm)
    (hg : realMetricPair (Matrix.of fun i j => g (b i) (b j)) Q = 1)
    (hz : ∀ i, realMetricPair (Funded.covectorSquare (fun j => α i (b j))) Q = 0) :
    let span := Submodule.span ℝ (range (fun i => (α i).smulRight (α i)))
    let L := materialTensorContraction b Q
    g ∉ span ∧ L ≠ 0 ∧ L g = 1 ∧ span ≤ L.ker ∧ ∀ A, L A.flip = L A := by
  intro span L
  have hu : L g = 1 := hg
  have hk : span ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (materialTensorContraction_square b Q (α i)).trans (hz i)
  refine ⟨?_,?_,hu,hk,materialTensorContraction_flip b Q hs⟩
  · intro hm
    have hh : L g = 0 := hk hm
    exact zero_ne_one (hh.symm.trans hu)
  · intro hzero
    rw [hzero] at hu
    exact zero_ne_one hu

end Contraction

namespace FlagStarRows

open Incidence.FundedBaseline Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.BaselineBlocks Incidence.FundedInventory Incidence.SharpBaseline Incidence.PhysicalRegister
  Incidence.FundedGraph

variable {I₀ U V K E H M : Type*} [Fintype I₀] [Fintype U] [Fintype V] [Countable K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {q n d v p : ℕ}

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- Intrinsic fiber condition. The stress acts on material covariant
tensors, is symmetric under interchange of their arguments, is one on
the original metric, and annihilates every true scalar-square combination. -/
def intrinsicPrescribedSeparation (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (F : Fin q → M → ℝ) (x : M) : Prop :=
  let B := (g.inner x).toLinearMap₁₂
  let W := Submodule.span ℝ (range (fun i => intrinsicScalarSquare (I := I) (F i) x))
  B ∉ W ∧ ∃ L : Module.Dual ℝ (TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ),
    L ≠ 0 ∧ L B = 1 ∧ W ≤ L.ker ∧ ∀ A, L A.flip = L A

theorem scalarMetricSeparation.intrinsic {pos : 0 < n} (name : Fin q ≃ FullPositions n pos I₀)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (b : Module.Basis (Fin n) ℝ E)
    (F : FullPositions n pos I₀ → M → ℝ) {c x : M} (hx : x ∈ (extChartAt I c).source)
    (h : scalarMetricSeparation (I := I) name F x (materialChartBasis b hx)
      (prescribedMaterialMetric g b c (extChartAt I c x))) :
    intrinsicPrescribedSeparation g (F ∘ name) x := by
  obtain ⟨_,Q,hQ,_,hu,hz⟩ := h
  let β := materialChartBasis b hx
  let A := (g.inner x).toLinearMap₁₂
  let α := fun i => intrinsicScalarFirst (I := I) (F (name i)) x
  have hg : realMetricPair (Matrix.of fun i j => A (β i) (β j)) Q = 1 := by
    have he : (Matrix.of fun i j => A (β i) (β j)) = prescribedMaterialMetric g b c (extChartAt I c x) := by
      ext i j
      exact (prescribedMaterialMetric_at g b hx i j).symm
    rwa [he]
  obtain ⟨hmem,hne,hunit,hkill,hsym⟩ := contractPrescribedRowSpan β A α Q hQ hg hz
  exact ⟨hmem,materialTensorContraction β Q,hne,hunit,hkill,hsym⟩

/-- The original positive smooth metric in the prescribed-metric theorem
is accepted directly. All positions, chart changes, integer candidates,
and admissible cutoff programs use this one metric. -/
theorem ae_originalMetricIntrinsicStress (pos : 0 < n) (hn : 2 ≤ n) (hq : q = (n-1).choose 2)
    (ord : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (input : Fin d ≃ Original n (I₀ ⊕ Edge (oldIncidence pos)) V U)
    (w : K → CharacterNumbers n U V (Bank n))
    (layout : K → Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : K → Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ : K → OldLine n → M → ℝ) (θ : K → Fin 2 → M → ℝ)
    (hρ : ∀ k i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ k i)) (hθ : ∀ k i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ k i))
    (hθ₀ : ∀ k a x, 0 ≤ θ k a x) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ k : K,
      let raw := affineGlobalField atlas f₀ (coords t)
      let G := characterPhysicalFields (w k) (fun i => raw (.inl i))
      let F := scalar (layout k) (c k) G (ρ k) (fun j => raw (.inr (.inl j))) (θ k)
        (fun a j => raw (.inr (.inr (a,j))))
      ∀ sf, MaterialFlagProgram (I := I) (pointShift (c k)) (originalFields G) (ρ k) sf →
        ∀ x : M, intrinsicPrescribedSeparation g (F ∘ name) x := by
  let metric := fun c : atlas.centers => prescribedMaterialMetric g b (c : M)
  have hall := ae_issuedPrescribedMetricStress pos hn hq ord input w layout c name ρ θ hρ hθ hθ₀
    atlas coords f₀ hf b metric (fun c => prescribedMaterialMetric_symm g b (c : M))
    (fun c => prescribedMaterialMetric_smooth g b (c : M))
    (fun c => prescribedMaterialMetric_posDef g b (c : M))
  filter_upwards [hall] with t ht
  intro k raw G F sf prog x
  obtain ⟨center,hx,_⟩ := atlas.covers x
  exact scalarMetricSeparation.intrinsic name g b F hx (ht k sf prog center x hx)

end FlagStarRows

end CriticalEmbedding.Coefficients
