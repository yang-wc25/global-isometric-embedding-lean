import CriticalEmbedding.Stress.ReferenceNormalSprayInitialGraph
import CriticalEmbedding.SignedPencils.P04.RegisteredRecipeFrame

/-! # The original horizontal stress-label coefficients in the initial critical graph

The actual nearby-plane polar on the initial graph maps the reference
normal onto the graph normal orthogonal to the projected vertical axes.
Registering these named axes restricts that same map to the residual
fiber expected by the complete finite frame.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Bundle Manifold Module Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Stress CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FiniteInstallationFamily
open scoped BigOperators Classical InnerProductSpace ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Hdim" => 2*n-1
local notation "Vdim" => (n-2)*(n-1)/2

private local instance (priority := high) {d : ℕ} (S : Submodule ℝ (Eu d)) :
    S.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Eu d) _ _ _ S (FiniteDimensional.complete ℝ S)

/-- The original horizontal injection followed by the original nearby
normal polar used by the reference spray, at the same material point. -/
def initialGraphReferencePlacement (hn : 7≤n) (u fRef : M → Eu Hdim)
    (hgap : ∀ x, ‖(normalSpace (I:=IM) u x).starProjection - (normalSpace (I:=IM) fRef x).starProjection‖ < 1)
    (x : M) : normalSpace (I:=IM) fRef x →ₗᵢ[ℝ] Eu (criticalDim n) :=
  ((criticalGraphCoordinates n hn).toLinearIsometry.comp (graphLeft Hdim Vdim)).comp
    ((normalSpace (I:=IM) u x).subtypeₗᵢ.comp
      (actualNormalPolarEquiv (normalSpace (I:=IM) u x) (normalSpace (I:=IM) fRef x) (hgap x)).toLinearIsometry)

def initialGraphVerticalRead (hn : 7≤n) (u : M → Eu Hdim) (height : M → Eu (2*n+1)) (δ : ℝ) (x : M) :
    Eu Vdim →L[ℝ] Eu (criticalDim n) :=
  (normalSpace (I:=IM) (initialCriticalGraph hn δ u height) x).starProjection.comp
    ((criticalGraphCoordinates n hn).toLinearIsometry.comp (graphRight Hdim Vdim)).toContinuousLinearMap

/-- The exact range on the initial graph follows here from the public
physical projector identity. This holds without choosing a local frame
of the reference normal or a terminal coefficient. -/
theorem initialGraphReferencePlacement_range (hn : 7≤n) (u fRef : M → Eu Hdim)
    (height : M → Eu (2*n+1)) (δ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu Hdim) ∞ u)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu Hdim) u x))
    (hb : MDifferentiable IM 𝓘(ℝ,Eu (2*n+1)) height)
    (hgap : ∀ x, ‖(normalSpace (I:=IM) u x).starProjection - (normalSpace (I:=IM) fRef x).starProjection‖ < 1)
    (x : M) :
    (initialGraphReferencePlacement hn u fRef hgap x).toLinearMap.range =
      normalSpace (I:=IM) (initialCriticalGraph hn δ u height) x ⊓
        (initialGraphVerticalRead hn u height δ x).toLinearMap.rangeᗮ := by
  let H := (criticalGraphCoordinates n hn).toLinearIsometry.comp (graphLeft Hdim Vdim)
  let L := normalSpace (I:=IM) u x
  let S := normalSpace (I:=IM) fRef x
  let W := normalSpace (I:=IM) (initialCriticalGraph hn δ u height) x ⊓
    (initialGraphVerticalRead hn u height δ x).toLinearMap.rangeᗮ
  let polar := actualNormalPolarEquiv L S (hgap x)
  have proj : W.starProjection =
      H.toContinuousLinearMap.comp (L.starProjection.comp H.toContinuousLinearMap.adjoint) :=
    (referenceNormalSpray_initialCriticalGraph_residualProjection hn u height δ hu hi hb).1 x
  have fix (v : Eu Hdim) : H.toContinuousLinearMap.adjoint (H v) = v :=
    congrArg (fun A : Eu Hdim →L[ℝ] Eu Hdim => A v) H.adjoint_comp_self
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨a,rfl⟩
    change H (polar a).val ∈ W
    apply W.starProjection_eq_self_iff.mp
    rw [proj]
    change H (L.starProjection (H.toContinuousLinearMap.adjoint (H (polar a).val))) = H (polar a).val
    rw [fix,L.starProjection_eq_self_iff.mpr (polar a).property]
  · intro hz
    have hp : W.starProjection z = z := W.starProjection_eq_self_iff.mpr hz
    let y : L := ⟨L.starProjection (H.toContinuousLinearMap.adjoint z),L.starProjection_apply_mem _⟩
    refine ⟨polar.symm y,?_⟩
    change H (polar (polar.symm y)).val = z
    rw [polar.apply_symm_apply]
    rw [proj] at hp
    exact hp

section PolarColumn
open scoped MatrixOrder

/-- The polar column is formed from the actual projected vertical
basis vectors. Membership of all its named columns requires no further
orthogonality assumption. -/
def registeredVerticalPolarColumn {a b : ℕ} (V : Eu a →L[ℝ] Eu b) (i : Fin a) : Eu b :=
  let raw := fun h => V (EuclideanSpace.basisFun (Fin a) ℝ h)
  let P := CFC.sqrt (Matrix.gram ℝ raw)
  ∑ h, P⁻¹ h i • raw h

theorem registeredVerticalPolarColumn_mem {a b : ℕ} (V : Eu a →L[ℝ] Eu b) (i : Fin a) :
    registeredVerticalPolarColumn V i ∈ V.toLinearMap.range := by
  apply Submodule.sum_mem
  intro h _
  exact V.toLinearMap.range.smul_mem _ ⟨_,rfl⟩

end PolarColumn

/-- Restrict the same published reference isometry to the actual C51
residual. The finite names identify only the initial measured and pulse
columns; no frame of the complementary bundle is prescribed. -/
def registeredInitialGraphWeakPlacement {m k : ℕ} (hn : 7≤n) (u fRef : M → Eu Hdim)
    (height : M → Eu (2*n+1)) (δ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu Hdim) ∞ u)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu Hdim) u x))
    (hb : MDifferentiable IM 𝓘(ℝ,Eu (2*n+1)) height)
    (hgap : ∀ x, ‖(normalSpace (I:=IM) u x).starProjection - (normalSpace (I:=IM) fRef x).starProjection‖ < 1)
    (cols : InitialColumns M (criticalDim n) m k) (order : Option (Fin m) → Fin Vdim) (x : M)
    (names : ∀ i, initialRegisteredAxis cols i x = registeredVerticalPolarColumn (initialGraphVerticalRead hn u height δ x) (order i)) :
    normalSpace (I:=IM) fRef x →ₗᵢ[ℝ] initialRegisteredResidual (n:=n) (initialCriticalGraph hn δ u height) cols x := by
  let J := initialGraphReferencePlacement hn u fRef hgap x
  let V := initialGraphVerticalRead hn u height δ x
  let F := initialCriticalGraph hn δ u height
  let N := normalSpace (I:=IM) F x
  have hr : J.toLinearMap.range = N ⊓ V.toLinearMap.rangeᗮ :=
    initialGraphReferencePlacement_range hn u fRef height δ hu hi hb hgap x
  have held : Submodule.span ℝ (Set.range (fun i => initialRegisteredAxis cols i x)) ≤ V.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [names i]
    exact registeredVerticalPolarColumn_mem V (order i)
  have mem (z) : J z ∈ initialRegisteredResidual (n:=n) F cols x := by
    have hz : J z ∈ N ⊓ V.toLinearMap.rangeᗮ := hr ▸ (show J z ∈ J.toLinearMap.range from ⟨z,rfl⟩)
    exact ⟨hz.1,Submodule.orthogonal_le held hz.2⟩
  exact { toLinearMap := J.toLinearMap.codRestrict _ mem, norm_map' := J.norm_map }

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.initialGraphReferencePlacement_range
#print axioms CriticalEmbedding.SignedPencils.P04.registeredInitialGraphWeakPlacement
