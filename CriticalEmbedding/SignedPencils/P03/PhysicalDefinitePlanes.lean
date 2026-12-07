import CriticalEmbedding.SignedPencils.P03.SignedHighNode
import CriticalEmbedding.SignedPencils.P03.DefiniteTestPlanes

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

#print axioms exists_two_signed_highNodes_of_inertia
#print axioms exists_signed_exact_point_on_elected_plane

end CriticalEmbedding.SignedPencils.P03
