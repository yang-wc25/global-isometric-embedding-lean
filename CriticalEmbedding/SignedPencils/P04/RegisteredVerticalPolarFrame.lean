import CriticalEmbedding.SignedPencils.P04.RegisteredInitialGraphPlacement
import GlobalEmbedding.Paper.ImmersionNormalRank

/-! # The full named vertical polar on the original critical graph

The horizontal and graph normal ranks give injectivity of the physically
projected vertical block. The positive inverse Gram root yields its
orthonormal frame in the chosen order. Its orthogonal complement is
exactly the image of the original reference-normal isometry.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Matrix Bundle Manifold Module Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Stress CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FiniteInstallationFamily
open scoped BigOperators Classical InnerProductSpace ContDiff MatrixOrder

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Hdim" => 2*n-1
local notation "Vdim" => (n-2)*(n-1)/2

theorem initialGraphVerticalRead_injective (hn : 7≤n) (u fRef : M → Eu Hdim)
    (height : M → Eu (2*n+1)) (δ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu Hdim) ∞ u)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu Hdim) u x))
    (hb : MDifferentiable IM 𝓘(ℝ,Eu (2*n+1)) height)
    (hgap : ∀ x, ‖(normalSpace (I:=IM) u x).starProjection - (normalSpace (I:=IM) fRef x).starProjection‖ < 1)
    (x : M) : Function.Injective (initialGraphVerticalRead hn u height δ x) := by
  let F := initialCriticalGraph hn δ u height
  let N := normalSpace (I:=IM) F x
  let L := normalSpace (I:=IM) u x
  let V := initialGraphVerticalRead hn u height δ x
  let J := initialGraphReferencePlacement hn u fRef hgap x
  have hF : Function.Injective (mfderiv IM 𝓘(ℝ,Eu (criticalDim n)) F x) := by
    apply initialHeightGraph_mfderiv_injective
    · exact (hu x).mdifferentiableAt (by simp)
    · dsimp only [padHeight]
      exact (ContinuousLinearMap.differentiableAt _).mdifferentiableAt.comp x (hb x)
    · exact hi x
  have sizeN : finrank ℝ N = criticalDim n-n := by
    simpa only [finrank_euclideanSpace_fin] using immersion_normal_rank (I:=IM) F x hF
  have sizeL : finrank ℝ L = Hdim-n := by
    simpa only [finrank_euclideanSpace_fin] using immersion_normal_rank (I:=IM) u x (hi x)
  have sizeJ : finrank ℝ J.toLinearMap.range = Hdim-n :=
    (LinearMap.finrank_range_of_inj (f:=J.toLinearMap) J.injective).trans
      ((actualNormalPolarEquiv L (normalSpace (I:=IM) fRef x) (hgap x)).toLinearEquiv.finrank_eq.trans sizeL)
  have room : Hdim+Vdim = criticalDim n := by
    simpa only [finrank_euclideanSpace_fin] using (criticalGraphCoordinates n hn).toLinearEquiv.finrank_eq
  have sub : V.toLinearMap.range ≤ N := by
    rintro _ ⟨z,rfl⟩
    exact N.starProjection_apply_mem _
  have sum := Submodule.finrank_add_inf_finrank_orthogonal sub
  have rangeEq : J.toLinearMap.range = N ⊓ V.toLinearMap.rangeᗮ :=
    initialGraphReferencePlacement_range hn u fRef height δ hu hi hb hgap x
  rw [inf_comm,← rangeEq] at sum
  have nker := V.toLinearMap.finrank_range_add_finrank_ker
  simp only [finrank_euclideanSpace_fin] at nker
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega : finrank ℝ V.ker = 0))

private theorem polar_range {a b : ℕ} (V : Eu a →L[ℝ] Eu b) (inj : Function.Injective V) :
    Orthonormal ℝ (registeredVerticalPolarColumn V) ∧
    Submodule.span ℝ (Set.range (registeredVerticalPolarColumn V)) = V.toLinearMap.range := by
  let e := EuclideanSpace.basisFun (Fin a) ℝ
  let raw := fun h => V (e h)
  have independent : LinearIndependent ℝ raw :=
    e.orthonormal.linearIndependent.map' V.toLinearMap (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨on,span,_⟩ := positive_root_orthonormalization raw independent
  refine ⟨on,span.trans ?_⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  · rintro _ ⟨v,rfl⟩
    have hv := e.sum_repr v
    change V v ∈ Submodule.span ℝ (Set.range raw)
    rw [← hv,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

/-- The initial measuring recipe with the specified vertical order.
The weak bank used to build the last pulse is kept in full. -/
def namedInitialGraphColumns {m k : ℕ} (hn : 7≤n) (u : M → Eu Hdim) (height : M → Eu (2*n+1)) (δ : ℝ)
    (order : Option (Fin m) ≃ Fin Vdim) (weak : Fin k → M → Eu (criticalDim n)) :
    InitialColumns M (criticalDim n) m k where
  measured i x := registeredVerticalPolarColumn (initialGraphVerticalRead hn u height δ x) (order (some i))
  spare x := registeredVerticalPolarColumn (initialGraphVerticalRead hn u height δ x) (order none)
  weak := weak

/-- With the actual vertical names, the horizontal reference fiber maps
onto the full residual of the C51 recipe. The ambient map is the same
one used by the four-column reference spray. -/
theorem namedInitialGraphColumns_residual {m k : ℕ} (hn : 7≤n) (u fRef : M → Eu Hdim)
    (height : M → Eu (2*n+1)) (δ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu Hdim) ∞ u)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu Hdim) u x))
    (hb : MDifferentiable IM 𝓘(ℝ,Eu (2*n+1)) height)
    (hgap : ∀ x, ‖(normalSpace (I:=IM) u x).starProjection - (normalSpace (I:=IM) fRef x).starProjection‖ < 1)
    (order : Option (Fin m) ≃ Fin Vdim) (weak : Fin k → M → Eu (criticalDim n)) (x : M) :
    let cols := namedInitialGraphColumns hn u height δ order weak
    let F := initialCriticalGraph hn δ u height
    let J := initialGraphReferencePlacement hn u fRef hgap x
    Orthonormal ℝ (fun i => initialRegisteredAxis cols i x) ∧
      J.toLinearMap.range = initialRegisteredResidual (n:=n) F cols x := by
  intro cols F J
  let V := initialGraphVerticalRead hn u height δ x
  have named (h) : initialRegisteredAxis cols h x = registeredVerticalPolarColumn V (order h) := by
    cases h <;> rfl
  have range : Set.range (fun h => initialRegisteredAxis cols h x) = Set.range (registeredVerticalPolarColumn V) := by
    ext p
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨order h,(named h).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨order.symm i,(named _).trans (congrArg _ (order.apply_symm_apply i))⟩
  obtain ⟨hO,hV⟩ := polar_range V (initialGraphVerticalRead_injective hn u fRef height δ hu hi hb hgap x)
  constructor
  · have eqn : (fun h => initialRegisteredAxis cols h x) = (registeredVerticalPolarColumn V) ∘ order := funext named
    rw [eqn]
    exact hO.comp _ order.injective
  · change J.toLinearMap.range = normalSpace (I:=IM) F x ⊓ (Submodule.span ℝ (Set.range (fun h => initialRegisteredAxis cols h x)))ᗮ
    rw [range,hV]
    exact initialGraphReferencePlacement_range hn u fRef height δ hu hi hb hgap x

/-- Use as the native packet's weak placement after pullback to the
same material chart. It is onto the complete named residual and applies
the original horizontal polar to each coefficient vector. -/
def namedInitialGraphWeakEquiv {m k : ℕ} (hn : 7≤n) (u fRef : M → Eu Hdim)
    (height : M → Eu (2*n+1)) (δ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu Hdim) ∞ u)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu Hdim) u x))
    (hb : MDifferentiable IM 𝓘(ℝ,Eu (2*n+1)) height)
    (hgap : ∀ x, ‖(normalSpace (I:=IM) u x).starProjection - (normalSpace (I:=IM) fRef x).starProjection‖ < 1)
    (order : Option (Fin m) ≃ Fin Vdim) (weak : Fin k → M → Eu (criticalDim n)) (x : M) :
    normalSpace (I:=IM) fRef x ≃ₗᵢ[ℝ] initialRegisteredResidual (n:=n) (initialCriticalGraph hn δ u height)
      (namedInitialGraphColumns hn u height δ order weak) x := by
  let J := initialGraphReferencePlacement hn u fRef hgap x
  let cols := namedInitialGraphColumns hn u height δ order weak
  let emb := registeredInitialGraphWeakPlacement hn u fRef height δ hu hi hb hgap cols order x (fun i => by cases i <;> rfl)
  apply LinearIsometryEquiv.ofSurjective emb
  intro z
  have member : z.val ∈ J.toLinearMap.range := by
    rw [(namedInitialGraphColumns_residual hn u fRef height δ hu hi hb hgap order weak x).2]
    exact z.property
  obtain ⟨v,hv⟩ := member
  exact ⟨v,Subtype.ext hv⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.initialGraphVerticalRead_injective
#print axioms CriticalEmbedding.SignedPencils.P04.namedInitialGraphColumns_residual

#print axioms CriticalEmbedding.SignedPencils.P04.namedInitialGraphWeakEquiv
