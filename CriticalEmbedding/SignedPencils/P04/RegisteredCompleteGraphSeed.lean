import CriticalEmbedding.SignedPencils.P04.RegisteredLocalWeakFrame

/-! # The complete C51 seed in the ordered initial graph splitting

The measured columns and the pulse column are the ordered vertical
polar columns. The additional coordinates use a local frame of the
reference normal, followed by its actual horizontal polar into the
initial graph. All three coordinate identities use the same seed.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Stress CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FiniteInstallationFamily
open scoped Classical InnerProductSpace ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M : Type*} {n p m k r q : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Hdim" => 2*n-1
local notation "Vdim" => (n-2)*(n-1)/2

private def splitNames {ι κ : Type*} : ι ⊕ (Unit ⊕ κ) ≃ Option ι ⊕ κ where
  toFun
    | .inl i => .inl (some i)
    | .inr (.inl _) => .inl none
    | .inr (.inr j) => .inr j
  invFun
    | .inl (some i) => .inl i
    | .inl none => .inr (.inl ())
    | .inr j => .inr (.inr j)
  left_inv := by rintro (i | (⟨⟩ | j)) <;> rfl
  right_inv := by
    intro i
    rcases i with h | j
    · cases h <;> rfl
    · rfl

private theorem isometry_of_columns {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : Fin q → V) (hg : Orthonormal ℝ g) :
    ∃ L : Eu q →ₗᵢ[ℝ] V, ∀ i, L (EuclideanSpace.basisFun (Fin q) ℝ i) = g i := by
  let b := Basis.span hg.linearIndependent
  have bO : Orthonormal ℝ b := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change inner ℝ ((b i).val) ((b j).val) = _
    simpa only [b,Basis.coe_span_apply] using orthonormal_iff_ite.mp hg i j
  let o := b.toOrthonormalBasis bO
  refine ⟨(Submodule.span ℝ (Set.range g)).subtypeₗᵢ.comp o.repr.symm.toLinearIsometry,?_⟩
  intro i
  change (o.repr.symm (EuclideanSpace.basisFun (Fin q) ℝ i)).val = g i
  rw [EuclideanSpace.basisFun_apply,o.repr_symm_single]
  change ((b.toOrthonormalBasis bO i).val) = g i
  rw [show (b.toOrthonormalBasis bO i) = b i from congrFun (b.coe_toOrthonormalBasis bO) i]
  exact Basis.coe_span_apply _ _

/-- Assemble the physical held axes and any orthonormal frame of their
actual complementary fiber. Each returned coordinate is evaluated in
the original output order of the recipe. -/
theorem exists_registered_split_seed (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (F : M → Eu p)
    (cols : InitialColumns M p m k)
    (axisNorm : ∀ x, Orthonormal ℝ (fun h => initialRegisteredAxis cols h x))
    (axisMem : ∀ x h, initialRegisteredAxis cols h x ∈ normalSpace (I:=IM) F x)
    (frame : ∀ x, Eu r →ₗᵢ[ℝ] initialRegisteredResidual (n:=n) F cols x) :
    ∃ seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x,
      (∀ x i, (seed x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inl i)))).val = cols.measured i x) ∧
      (∀ x, (seed x (EuclideanSpace.basisFun (Fin q) ℝ (recipePulseIndex names))).val = cols.spare x) ∧
      (∀ x j, (seed x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr j))))).val =
        (frame x (EuclideanSpace.basisFun (Fin r) ℝ j)).val) := by
  let N := fun x => normalSpace (I:=IM) F x
  let v := fun x (h : Option (Fin m)) => (⟨initialRegisteredAxis cols h x,axisMem x h⟩ : N x)
  let w := fun x (j : Fin r) => frame x (EuclideanSpace.basisFun (Fin r) ℝ j)
  let z := fun x j => (⟨(w x j).val,(w x j).property.1⟩ : N x)
  let e := names.trans (splitNames (ι:=Fin m) (κ:=Fin r))
  let g := fun x => (Sum.elim (v x) (z x)) ∘ e
  have ortho (x) : Orthonormal ℝ (g x) := by
    refine Orthonormal.comp (v:=Sum.elim (v x) (z x)) ?_ e e.injective
    have cross (h : Option (Fin m)) (j : Fin r) : inner ℝ (v x h) (z x j) = 0 := by
      exact (Submodule.mem_orthogonal _ _).mp (w x j).property.2 _
        (Submodule.subset_span (Set.mem_range_self h))
    apply orthonormal_iff_ite.mpr
    rintro (h | i) (k | j)
    · simpa only [Sum.elim_inl,Sum.inl.injEq] using orthonormal_iff_ite.mp (axisNorm x) h k
    · simpa using cross h j
    · simpa [real_inner_comm (z x i) (v x k)] using cross k i
    · change inner ℝ (w x i) (w x j) = _
      rw [(frame x).inner_map_map]
      simpa only [Sum.inr.injEq] using orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin r) ℝ).orthonormal i j
  choose seed hseed using fun x => isometry_of_columns (g x) (ortho x)
  refine ⟨seed,?_,?_,?_⟩
  · intro x i
    rw [hseed]
    simp [g,e,splitNames,v,initialRegisteredAxis]
  · intro x
    rw [hseed]
    simp [g,e,recipePulseIndex,splitNames,v,initialRegisteredAxis]
  · intro x j
    rw [hseed]
    simp [g,e,splitNames,z,w]

/-- On the retained normal-polar chart, the weak outputs of the same
complete initial seed are smooth sections of the original graph normal.
The field used at other material points is only pointwise. -/
theorem exists_registered_complete_graph_seed (hn : 7≤n) (u fRef : M → Eu Hdim)
    (height : M → Eu (2*n+1)) (δ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu Hdim) ∞ u)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu Hdim) u x))
    (hf : ContMDiff IM 𝓘(ℝ,Eu Hdim) ∞ fRef)
    (hif : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu Hdim) fRef x))
    (hb : MDifferentiable IM 𝓘(ℝ,Eu (2*n+1)) height)
    (hgap : ∀ x, ‖(normalSpace (I:=IM) u x).starProjection - (normalSpace (I:=IM) fRef x).starProjection‖ < 1)
    (order : Option (Fin m) ≃ Fin Vdim) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin (Hdim-n)))
    (weak : Fin k → M → Eu (criticalDim n)) (x₀ : M) :
    let F := initialCriticalGraph hn δ u height
    let S := fun x => normalSpace (I:=IM) fRef x
    let cols := namedInitialGraphColumns hn u height δ order weak
    let U := {x | ‖(S x).starProjection - (S x₀).starProjection‖ < 1}
    IsOpen U ∧ x₀ ∈ U ∧
      ∃ frame : ∀ x, Eu (Hdim-n) ≃ₗᵢ[ℝ] S x,
      ∃ seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x,
        recipeInitialColumns names F seed weak = cols ∧
        (∀ x j, (seed x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr j))))).val =
          initialGraphReferencePlacement hn u fRef hgap x (frame x (EuclideanSpace.basisFun (Fin (Hdim-n)) ℝ j))) ∧
        ∀ j, ContMDiffOn IM 𝓘(ℝ,Eu (criticalDim n)) ∞ (fun x =>
          (seed x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr j))))).val) U := by
  intro F S cols U
  obtain ⟨op,at₀,frame,A,hA,hfixed⟩ := exists_registered_local_weak_frame fRef hf hif x₀
  let J := fun x => namedInitialGraphWeakEquiv hn u fRef height δ hu hi hb hgap order weak x
  let Q := fun x => (frame x).trans (J x)
  have axes (x) : Orthonormal ℝ (fun h => initialRegisteredAxis cols h x) :=
    (namedInitialGraphColumns_residual hn u fRef height δ hu hi hb hgap order weak x).1
  have hmem (x h) : initialRegisteredAxis cols h x ∈ normalSpace (I:=IM) F x := by
    let V := initialGraphVerticalRead hn u height δ x
    have eqn : initialRegisteredAxis cols h x = registeredVerticalPolarColumn V (order h) := by
      cases h <;> rfl
    rw [eqn]
    obtain ⟨z,hz⟩ := registeredVerticalPolarColumn_mem V (order h)
    rw [← hz]
    exact (normalSpace (I:=IM) F x).starProjection_apply_mem _
  obtain ⟨seed,meas,pulse,rest⟩ := exists_registered_split_seed names F cols axes hmem (fun x => (Q x).toLinearIsometry)
  have colsEq : recipeInitialColumns names F seed weak = cols := by
    have measured : (recipeInitialColumns names F seed weak).measured = cols.measured := by
      funext i x
      exact meas x i
    have spare : (recipeInitialColumns names F seed weak).spare = cols.spare := funext pulse
    cases cols with
    | mk c a w =>
      cases measured
      cases spare
      rfl
  have real (x j) : (seed x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr j))))).val =
      initialGraphReferencePlacement hn u fRef hgap x (frame x (EuclideanSpace.basisFun (Fin (Hdim-n)) ℝ j)) := rest x j
  refine ⟨op,at₀,frame,seed,colsEq,real,?_⟩
  let L := fun x => normalSpace (I:=IM) u x
  let H := (criticalGraphCoordinates n hn).toLinearIsometry.comp (graphLeft Hdim Vdim)
  let B := fun x => H.toContinuousLinearMap.comp (actualPolarOperator (L x).starProjection (S x).starProjection)
  have bp : ContMDiffOn IM 𝓘(ℝ,Eu Hdim →L[ℝ] Eu Hdim) ∞
      (fun x => actualPolarOperator (L x).starProjection (S x).starProjection) U :=
    contMDiffOn_actualPolarOperator IM _ _ U (smooth_immersion_normal_projection (I:=IM) u hu hi).contMDiffOn
      (smooth_immersion_normal_projection (I:=IM) fRef hf hif).contMDiffOn (fun x _ => hgap x)
  have bsm : ContMDiffOn IM 𝓘(ℝ,Eu Hdim →L[ℝ] Eu (criticalDim n)) ∞ B U := contMDiffOn_const.clm_comp bp
  intro j
  let ej := EuclideanSpace.basisFun (Fin (Hdim-n)) ℝ j
  apply ((bsm.clm_comp hA).clm_apply (contMDiffOn_const (c:=ej))).congr
  intro x hx
  rw [real,hfixed x hx]
  change H (actualNormalPolarEquiv (L x) (S x) (hgap x) (frame x ej)).val =
    H (actualPolarOperator (L x).starProjection (S x).starProjection (frame x ej).val)
  rw [← actualNormalPolarEquiv_operator (L x) (S x) (hgap x)]
  simp [ContinuousLinearMap.comp_apply]

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_registered_split_seed

#print axioms CriticalEmbedding.SignedPencils.P04.exists_registered_complete_graph_seed
