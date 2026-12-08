import CriticalEmbedding.SignedPencils.P03.SignedHighNode
import CriticalEmbedding.SignedPencils.P03.DefiniteTestPlanes
import CriticalEmbedding.Coefficients.RealInertiaElection

/-!
# The two definite material planes of one nominated stress

The quadratic form here is the diagonal of the original tensor
contraction. Its two inertia bounds produce the two actual planes before
the square-pencil theorem is applied. The absolute threshold is a number
depending only on the fixed manuscript corank. At a transverse elected
plane the analytic opening also supplies an individual real exact-r point.
-/

noncomputable section

open Module Set Filter Topology GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1
open SignedPencilScratch (pencilTestDim)

namespace CriticalEmbedding.SignedPencils.P03

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {X S E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar bilinear reading of the very stress used by the residual
kernel, before taking its diagonal. -/
def physicalStressBilinear (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E) (τ : C.ker) :
    LinearMap.BilinForm ℝ (StrongDual ℝ X) where
  toFun u := ((ContinuousLinearMap.apply ℝ ℝ τ).comp (mixedStressAngularPencil j C u)).toLinearMap
  map_add' u v := by
    apply LinearMap.ext
    intro b
    change mixedStressAngularPencil j C (u+v) b τ =
      mixedStressAngularPencil j C u b τ + mixedStressAngularPencil j C v b τ
    rw [map_add] <;> rfl
  map_smul' a u := by
    apply LinearMap.ext
    intro b
    change mixedStressAngularPencil j C (a • u) b τ = a • mixedStressAngularPencil j C u b τ
    rw [map_smul] <;> rfl

def physicalStressQuadratic (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E) (τ : C.ker) :
    QuadraticForm ℝ (StrongDual ℝ X) := (physicalStressBilinear j C τ).toQuadraticMap

@[simp] theorem physicalStressQuadratic_apply (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (C : S →L[ℝ] E) (τ : C.ker) (u : StrongDual ℝ X) :
    physicalStressQuadratic j C τ u = mixedStressPencil j C u u τ := rfl

/-- Contract on all dual basis vectors and insert the corresponding vectors
back into Sym². The factor one half in the true contraction is cancelled by
the equality of the two transposed products in the symmetric quotient. -/
private theorem reconstruct_symmetric_stress (q : SymmetricSquare X) :
    let b := finBasis ℝ X
    ∑ i, symmetricSquareProduct X (b i) (contractionKernelQuotientMap (b.coord i) q) = q := by
  let b := finBasis ℝ X
  let R := ∑ i, (symmetricSquareProduct X (b i)).comp (contractionKernelQuotientMap (b.coord i))
  have hsum (x y : X) :
      ∑ i, b.coord i x • symmetricSquareProduct X (b i) y = symmetricSquareProduct X x y := by
    let L := (symmetricSquareProduct X).flip y
    have h := congrArg (fun z => L z) (b.sum_repr x)
    change (∑ i, (b.repr x) i • L (b i)) = L x
    simpa only [map_sum,map_smul] using h
  have hR : R = LinearMap.id := by
    apply (symmetricSquareRelations X).linearMap_qext
    apply TensorProduct.ext'
    intro v w
    change R (symmetricSquareProduct X v w) = symmetricSquareProduct X v w
    simp only [R,LinearMap.sum_apply,LinearMap.comp_apply,contractionKernelQuotientMap_product,
      map_smul,map_add,← Finset.smul_sum,Finset.sum_add_distrib,hsum]
    rw [symmetricSquareProduct_comm X w v]
    module
  simpa only [R,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.id_apply] using LinearMap.congr_fun hR q

/-- Nonzero stress is exactly what the inertia election asks for. The
quadratic diagonal determines all mixed readings by polarization and all
of the stress tensor by the genuine contraction identity. -/
theorem physicalStressQuadratic_ne_zero (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E)
    {τ : C.ker} (hτ : τ ≠ 0) : physicalStressQuadratic j C τ ≠ 0 := by
  intro hzero
  let B := physicalStressBilinear j C τ
  have hdiag (a : StrongDual ℝ X) : B a a = 0 :=
    congrArg (fun Q : QuadraticForm ℝ (StrongDual ℝ X) => Q a) hzero
  have hpair (a b : StrongDual ℝ X) : B a b = 0 := by
    have h := hdiag (a+b)
    have hsym : B b a = B a b := contractionKernelCovectorEval_symmetric (j τ.val) b a
    simp only [map_add,LinearMap.add_apply,hdiag,hsym] at h
    linarith
  have hcon (a : StrongDual ℝ X) : contractionKernelCovectorEval (j τ.val) a = 0 := by
    by_contra hz
    have hnorm := norm_pos_iff.mpr hz
    obtain ⟨w,_,hw⟩ := exists_dual_vector ℝ _ hnorm.ne'
    have hread : w (contractionKernelCovectorEval (j τ.val) a) = 0 := hpair w a
    rw [hread] at hw
    change (0 : ℝ) = ‖contractionKernelCovectorEval (j τ.val) a‖ at hw
    exact hnorm.ne' hw.symm
  have hre := reconstruct_symmetric_stress (j τ.val)
  let b := finBasis ℝ X
  have hz (i) : contractionKernelQuotientMap (b.coord i) (j τ.val) = 0 := hcon (b.coord i).toContinuousLinearMap
  change ∑ i, symmetricSquareProduct X (b i) (contractionKernelQuotientMap (b.coord i) (j τ.val)) = j τ.val at hre
  simp only [hz,map_zero,Finset.sum_const_zero] at hre
  exact hτ (Subtype.ext (j.injective (hre.symm.trans j.map_zero.symm)))

section NativeSignature

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem signedInertiaIndex_one_eq_sigPos (Q : QuadraticForm ℝ A) : signedInertiaIndex Q 1 = sigPos Q := by
  apply le_antisymm
  · obtain ⟨D,hd,hpos⟩ := exists_definite_testPlane_of_index Q 1 (le_refl (signedInertiaIndex Q 1))
    rw [← hd]
    apply le_sigPos_of_posDef Q (V := D)
    intro x hx
    change 0 < Q x.val
    simpa only [one_mul] using hpos x x.property (fun h => hx (Subtype.ext h))
  · obtain ⟨D,hd,hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    rw [← hd]
    apply definite_testPlane_finrank_le_index Q 1 D
    intro x hx hne
    have hp : 0 < Q x := hpos (⟨x,hx⟩ : D) (fun h => hne (congrArg Subtype.val h))
    simpa only [one_mul] using hp

theorem signedInertiaIndex_neg_one_eq_sigNeg (Q : QuadraticForm ℝ A) : signedInertiaIndex Q (-1) = sigNeg Q := by
  apply le_antisymm
  · obtain ⟨D,hd,hneg⟩ := exists_definite_testPlane_of_index Q (-1) (le_refl (signedInertiaIndex Q (-1)))
    rw [← hd]
    apply le_sigNeg_of_negDef Q (V := D)
    intro x hx
    change 0 < -Q x.val
    simpa only [neg_one_mul] using hneg x x.property (fun h => hx (Subtype.ext h))
  · obtain ⟨D,hd,hneg⟩ := exists_finrank_eq_sigNeg_and_negDef Q
    rw [← hd]
    apply definite_testPlane_finrank_le_index Q (-1) D
    intro x hx hne
    have h := hneg (⟨x,hx⟩ : D) (fun h => hne (congrArg Subtype.val h))
    change 0 < -Q x at h
    simpa only [neg_one_mul] using h

end NativeSignature

theorem exists_stressDefiniteOn_of_inertia (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E)
    (τ : C.ker) (s : ℝ) {k : ℕ} (hk : k ≤ signedInertiaIndex (physicalStressQuadratic j C τ) s) :
    ∃ D : Submodule ℝ (StrongDual ℝ X), finrank ℝ D = k ∧ StressDefiniteOn j C τ s D := by
  obtain ⟨D,hd,hstrict⟩ := exists_definite_testPlane_of_index (physicalStressQuadratic j C τ) s hk
  exact ⟨D,hd,hstrict⟩

/-- A single absolute threshold shared by every material vector space,
residual operator, nominated stress, and pair of definite planes. -/
def signedHighNodeThreshold96 : ℕ := Classical.choose P02.absolutePencilDimension96

theorem signedHighNodeThreshold96_spec {n : ℕ} (hn : signedHighNodeThreshold96 ≤ n) :
    96 ≤ n ∧ pencilTestDim 96 n + 1 ≤ n/9 := Classical.choose_spec P02.absolutePencilDimension96 n hn

/-- Every graph in one nonempty open Grassmann chart is definite, and
every full-size test subspace it contains yields a physical high node.
This lets the generic transversality election specialize both planes
while using the same nominated stress throughout. -/
theorem signed_highNodes_in_open_graph_family (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (C : S →L[ℝ] E) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X) (τ : C.ker) (s : ℝ)
    {k r : ℕ} (hk : k ≤ signedInertiaIndex (physicalStressQuadratic j C τ) s)
    (hr : 1 ≤ r) (hrn : r ≤ finrank ℝ X) (hbudget : pencilTestDim r (finrank ℝ X)+1 ≤ k) :
    ∃ D W : Submodule ℝ (StrongDual ℝ X), IsCompl D W ∧ finrank ℝ D = k ∧
      ∃ U : Set (D →L[ℝ] W), IsOpen U ∧ 0 ∈ U ∧ ∀ L ∈ U,
        let D' := testPlaneGraph D W L
        finrank ℝ D' = k ∧ StressDefiniteOn j C τ s D' ∧
        (∃ v : D', ‖v‖ = 1 ∧ 0 < s * mixedStressPencil j C v v τ ∧
          r ≤ finrank ℝ (mixedStressPencil j C v).ker) ∧
        ∀ T : Submodule ℝ (StrongDual ℝ X), T ≤ D' → pencilTestDim r (finrank ℝ X)+1 ≤ finrank ℝ T →
          ∃ u : T, ‖u‖ = 1 ∧ 0 < s * mixedStressPencil j C u u τ ∧
            r ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
            r ≤ finrank ℝ (mixedStressRieszPencil j C u).rangeᗮ := by
  obtain ⟨D,W,hcomp,hd,_,U,hU,hU0,hgraphs⟩ :=
    exists_definite_testPlane_graph_neighborhood (physicalStressQuadratic j C τ) s hk
  refine ⟨D,W,hcomp,hd,U,hU,hU0,?_⟩
  intro L hL
  let D' := testPlaneGraph D W L
  obtain ⟨hD',hstrict⟩ := hgraphs L hL
  have hs : StressDefiniteOn j C τ s D' := hstrict
  obtain ⟨v,hv,_,_,hsv,hrv,_⟩ := exists_signed_highNode_on_testPlane j C hC hdim
    hr hrn τ s D' D' le_rfl hs (hbudget.trans hD'.ge)
  refine ⟨hD',hs,⟨v,hv,hsv,hrv⟩,?_⟩
  intro T hTD hT
  obtain ⟨u,hu,_,_,hsu,hru,hlu⟩ :=
    exists_signed_highNode_on_testPlane j C hC hdim hr hrn τ s D' T hTD hs hT
  exact ⟨u,hu,hsu,hru,hru.trans hlu.le⟩

/-- The two real high directions and their material planes follow from
the positive and negative inertia of the same stress. -/
theorem exists_two_signed_highNodes_of_inertia (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (C : S →L[ℝ] E) (hC : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X)
    (hn : signedHighNodeThreshold96 ≤ finrank ℝ X) (τ : C.ker)
    (hpos : finrank ℝ X / 8 ≤ signedInertiaIndex (physicalStressQuadratic j C τ) 1)
    (hneg : finrank ℝ X / 8 ≤ signedInertiaIndex (physicalStressQuadratic j C τ) (-1)) :
    ∃ Dpos Dneg : Submodule ℝ (StrongDual ℝ X),
      finrank ℝ Dpos = finrank ℝ X / 9 ∧ finrank ℝ Dneg = finrank ℝ X / 9 ∧
      StressDefiniteOn j C τ 1 Dpos ∧ StressDefiniteOn j C τ (-1) Dneg ∧
      ∃ (u : Dpos) (v : Dneg), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        0 < mixedStressPencil j C u u τ ∧ mixedStressPencil j C v v τ < 0 ∧
        96 ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
        96 ≤ finrank ℝ (mixedStressPencil j C v).ker ∧
        96 ≤ finrank ℝ (mixedStressRieszPencil j C u).rangeᗮ ∧
        96 ≤ finrank ℝ (mixedStressRieszPencil j C v).rangeᗮ ∧
        (u : StrongDual ℝ X) ≠ (v : StrongDual ℝ X) := by
  obtain ⟨hc,hbudget⟩ := signedHighNodeThreshold96_spec hn
  have hdim' : finrank ℝ X / 9 ≤ finrank ℝ X / 8 := by omega
  obtain ⟨Dpos,hp,hspos⟩ := exists_stressDefiniteOn_of_inertia j C τ 1 (hdim'.trans hpos)
  obtain ⟨Dneg,hn',hsneg⟩ := exists_stressDefiniteOn_of_inertia j C τ (-1) (hdim'.trans hneg)
  obtain ⟨u,hu,_,_,hsu,hru,hlu⟩ := exists_signed_highNode_on_testPlane j C hC hdim
    (by norm_num : 1 ≤ 96) hc τ 1 Dpos Dpos le_rfl hspos (hbudget.trans hp.ge)
  obtain ⟨v,hv,_,_,hsv,hrv,hlv⟩ := exists_signed_highNode_on_testPlane j C hC hdim
    (by norm_num : 1 ≤ 96) hc τ (-1) Dneg Dneg le_rfl hsneg (hbudget.trans hn'.ge)
  have hsu' : 0 < mixedStressPencil j C u u τ := by simpa only [one_mul] using hsu
  have hsv' : mixedStressPencil j C v v τ < 0 := by simpa only [neg_one_mul,neg_pos] using hsv
  refine ⟨Dpos,Dneg,hp,hn',hspos,hsneg,u,v,hu,hv,hsu',hsv',hru,hrv,hru.trans hlu.le,hrv.trans hlv.le,?_⟩
  intro he
  rw [he] at hsu'
  exact lt_asymm hsu' hsv'

/-- Extract a real exact point from the analytic opening when the plane
has already been elected. The high node and both of its kernels are
produced from the pencil. The exact point retains the same stress and sign. -/
theorem exists_signed_exact_point_on_elected_plane (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (C : S →L[ℝ] E) (hC : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X)
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ finrank ℝ X)
    (τ : C.ker) (s : ℝ) (D T : Submodule ℝ (StrongDual ℝ X)) (hTD : T ≤ D)
    (hdef : StressDefiniteOn j C τ s D) (hT : pencilTestDim r (finrank ℝ X)+1 ≤ finrank ℝ T)
    (hgood : ∀ u : T, ‖u‖ = 1 → r ≤ finrank ℝ (mixedStressPencil j C u).ker →
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
        ((mixedStressRieszPencil j C).comp T.subtypeL))) :
    ∃ (u : T) (l : StrongDual ℝ (StrongDual ℝ X)) (v : StrongDual ℝ X),
      ‖u‖ = 1 ∧ ‖l‖ = 1 ∧ l u = 1 ∧ v ∈ D ∧ l v = 1 ∧ v ≠ 0 ∧
      r ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
      0 < s * mixedStressPencil j C u u τ ∧ 0 < s * mixedStressPencil j C v v τ ∧
      finrank ℝ (mixedStressPencil j C v).ker = r ∧ finrank ℝ (mixedStressRieszPencil j C v).rangeᗮ = r ∧
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C v)).comp
        ((mixedStressRieszPencil j C).comp (materialChartTangent D l).subtypeL)) := by
  obtain ⟨u,l,hu,hl,hlu,high,hsu,γ,_,_,hnear⟩ :=
    signed_exact_corank_arc_from_definite_plane j C hC hdim hr hrn τ s D T hTD hdef hT hgood
  obtain ⟨t,ht⟩ := hnear.exists
  obtain ⟨hvD,hlv,hv,hright,hleft,hsv,hnormal⟩ := ht
  exact ⟨u,l,u.val+(γ t : StrongDual ℝ X),hu,hl,hlu,hvD,hlv,hv,high,hsu,hsv,hright,hleft,hnormal⟩

section MaterialElection

open Manifold CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped ContDiff AtlasParameterInstances

/-- The pointwise auxiliary norm is obtained from the existing tangent
topology. It is used only to normalize a nonzero direction; it does not
replace the stress, the contraction, or the material quadratic form. -/
private abbrev materialTangentNorm {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    NormedAddCommGroup (TangentSpace I x) := by
  letI : SeminormedAddCommGroup (TangentSpace I x) :=
    IsNormableSpace.toSeminormedAddCommGroup ℝ (TangentSpace I x)
  refine NormedAddCommGroup.ofSeparation ?_
  intro v hv
  by_contra hne
  obtain ⟨i,hi⟩ := (IsNormableSpace.withSeminorms_seminorm ℝ (TangentSpace I x)).separating_of_T1 v hne
  exact hi hv

private abbrev materialTangentNormedSpace {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    letI : NormedAddCommGroup (TangentSpace I x) := materialTangentNorm I x
    NormedSpace ℝ (TangentSpace I x) := by
  letI : NormedAddCommGroup (TangentSpace I x) := materialTangentNorm I x
  exact IsNormableSpace.toNormedSpace ℝ (TangentSpace I x)

attribute [local instance 2200] materialTangentNorm materialTangentNormedSpace

/-- One material election supplies the high sign directions of every
nonzero surviving stress at every point. Its actual ordinary, singleton,
and same-color pair readings are exactly the hypotheses of the inertia
election. There is no independent signature assumption. -/
theorem elect_material_both_signed_highNodes (deletionBound : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {F H M Names Erasures : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
        [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
        [Fintype Names] [Countable Erasures],
      ∀ (atlas : FiniteJetAtlas I M) (f₀ : Names → M → ℝ)
        (_ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
        (b : Basis (Fin n) ℝ F) (_ : finrank ℝ F = n)
        (joint : Fin (2*(n/2)) ↪ Names) (color : Fin (2*(n/2)) → Bool)
        (count : Erasures → ℕ) (live : ∀ d, Fin (count d) ↪ Names)
        (erased : Erasures → Finset (Finset (Fin (2*(n/2))))),
        (∀ d, 49*n^2 ≤ 200*count d) → (∀ d, (erased d).card ≤ deletionBound*(Nat.sqrt n+1)) →
        (∀ d name, name ∈ erased d → name.card ≤ 2) →
        ∀ U : Set (FiniteJetParameters atlas Names), IsOpen U → U.Nonempty →
        ∃ t ∈ U, let g := affineGlobalField atlas f₀ t
          (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (g i)) ∧
          ∀ (x : M) (d : Erasures) {S' E' : Type*} [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
            [FiniteDimensional ℝ S'] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
            (j : S' ≃ₗ[ℝ] SymmetricSquare (TangentSpace I x)) (C : S' →L[ℝ] E'),
            Function.Surjective C → finrank ℝ S' = finrank ℝ E' + finrank ℝ (TangentSpace I x) →
            ∀ τ : C.ker, τ ≠ 0 →
            let Q := physicalStressQuadratic j C τ
            let first := fun i => mvfderiv I (g (joint i)) x
            (∀ i, Q (mvfderiv I (g (live d i)) x) = 0) →
            (∀ i, ({i} : Finset _) ∉ erased d → Q (first i) = 0) →
            (∀ i j, i ≠ j → color i = color j → ({i,j} : Finset _) ∉ erased d → Q (first i + first j) = 0) →
            ∃ Dpos Dneg : Submodule ℝ (StrongDual ℝ (TangentSpace I x)),
              finrank ℝ Dpos = n/9 ∧ finrank ℝ Dneg = n/9 ∧
              StressDefiniteOn j C τ 1 Dpos ∧ StressDefiniteOn j C τ (-1) Dneg ∧
              ∃ (u : Dpos) (v : Dneg), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
                0 < Q u ∧ Q v < 0 ∧ 96 ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
                96 ≤ finrank ℝ (mixedStressPencil j C v).ker ∧
                96 ≤ finrank ℝ (mixedStressRieszPencil j C u).rangeᗮ ∧
                96 ≤ finrank ℝ (mixedStressRieszPencil j C v).rangeᗮ ∧
                (u : StrongDual ℝ (TangentSpace I x)) ≠ (v : StrongDual ℝ (TangentSpace I x)) := by
  obtain ⟨n₁,h₁⟩ := electAbsoluteMaterialInertia deletionBound
  refine ⟨max n₁ signedHighNodeThreshold96,?_⟩
  intro n hn F H M Names Erasures _ _ _ _ I _ _ _ _ _ _ _ atlas f₀ hf b hdim joint color count live
    erased hinv hcard hsize U hU hne
  obtain ⟨t,ht,hsmooth,hreserve⟩ := h₁ n ((le_max_left _ _).trans hn)
    atlas f₀ hf b hdim joint color count live erased hinv hcard hsize U hU hne
  refine ⟨t,ht,hsmooth,?_⟩
  intro x d S' E' _ _ _ _ _ j C hC hdim' τ hτ
  dsimp only
  intro hord hsingle hpair
  obtain ⟨hp,hm⟩ := hreserve x d (physicalStressQuadratic j C τ)
    (physicalStressQuadratic_ne_zero j C hτ) hord hsingle hpair
  obtain ⟨chart,hchart,_⟩ := atlas.covers x
  obtain ⟨D,_⟩ := isInvertible_mfderiv_extChartAt hchart
  let L := D.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I (chart : M) x))
  let dual : Module.Dual ℝ (TangentSpace I x) ≃ₗ[ℝ] StrongDual ℝ (TangentSpace I x) :=
    LinearMap.toContinuousLinearMap
  have hx : finrank ℝ (TangentSpace I x) = n := calc
    _ = finrank ℝ (StrongDual ℝ (TangentSpace I x)) :=
      (dual.symm.finrank_eq.trans Subspace.dual_finrank_eq).symm
    _ = _ := (cotangentFrameCoordinates L b).finrank_eq.trans (by simp)
  have hlarge : signedHighNodeThreshold96 ≤ finrank ℝ (TangentSpace I x) := by
    rw [hx]
    exact (le_max_right _ _).trans hn
  have hpos : finrank ℝ (TangentSpace I x)/8 ≤ signedInertiaIndex (physicalStressQuadratic j C τ) 1 := by
    rwa [hx,signedInertiaIndex_one_eq_sigPos]
  have hneg : finrank ℝ (TangentSpace I x)/8 ≤ signedInertiaIndex (physicalStressQuadratic j C τ) (-1) := by
    rwa [hx,signedInertiaIndex_neg_one_eq_sigNeg]
  obtain ⟨Dpos,Dneg,hsp,hsn,hDp,hDn,p⟩ :=
    exists_two_signed_highNodes_of_inertia j C hC hdim' hlarge τ hpos hneg
  exact ⟨Dpos,Dneg,by simpa only [hx] using hsp,by simpa only [hx] using hsn,hDp,hDn,p⟩

end MaterialElection

#print axioms exists_two_signed_highNodes_of_inertia
#print axioms exists_signed_exact_point_on_elected_plane
#print axioms elect_material_both_signed_highNodes

end CriticalEmbedding.SignedPencils.P03

