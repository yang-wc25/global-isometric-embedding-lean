import CriticalEmbedding.SignedPencils.P03.DefiniteTestPlanes
import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes
import CriticalEmbedding.SignedPencils.P03.LeftRadicalElection
import CriticalEmbedding.SignedPencils.P02.RealPencilCorank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Definite test planes avoiding actual bad direction charts

In a Grassmann graph chart a nonzero point x belongs to graph L exactly
when its complementary projection equals L applied to its first
projection. At an incidence that first projection is nonzero. Varying L
therefore gives all complementary equations. The regular-level theorem
then proves nullity of the bad graph parameters, with the exact cost of
the direction chart and the dimension of the test plane.

The resulting definite plane is the input plane of the real pencil
theorem. Its high-corank witness and every nonzero scalar multiple avoid
the original bad direction representatives.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Filter Topology MeasureTheory
open GlobalEmbedding.Paper
open scoped ContDiff

attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private def planeProjection (D W : Submodule ℝ X) (h : IsCompl D W) : X →L[ℝ] D :=
  (D.projectionOnto W h).toContinuousLinearMap

/-- The equation is written in the actual complementary fiber of the
specified Grassmann chart. -/
theorem mem_testPlaneGraph_iff_projections (D W : Submodule ℝ X) (h : IsCompl D W)
    (L : D →L[ℝ] W) (x : X) :
    x ∈ testPlaneGraph D W L ↔ W.projectionOnto D h.symm x = L (D.projectionOnto W h x) := by
  constructor
  · rintro ⟨d,rfl⟩
    change W.projectionOnto D h.symm ((d:X)+(L d:X)) =
      L (D.projectionOnto W h ((d:X)+(L d:X)))
    simp only [map_add,Submodule.projectionOnto_apply_right,Submodule.projectionOnto_apply_left,
      add_zero,zero_add]
  · intro hx
    refine ⟨D.projectionOnto W h x,?_⟩
    change (D.projectionOnto W h x:X)+(L (D.projectionOnto W h x):X) = x
    rw [← hx]
    exact Submodule.projection_add_projection_eq_self h x

private theorem projection_ne_zero_at_graph_incidence (D W : Submodule ℝ X)
    (h : IsCompl D W) (L : D →L[ℝ] W) (x : X) (hx : x ≠ 0)
    (he : W.projectionOnto D h.symm x = L (D.projectionOnto W h x)) :
    D.projectionOnto W h x ≠ 0 := by
  intro hz
  have hw : W.projectionOnto D h.symm x = 0 := by rw [he,hz,map_zero]
  have hsum := Submodule.projection_add_projection_eq_self h x
  change (D.projectionOnto W h x:X)+(W.projectionOnto D h.symm x:X) = x at hsum
  rw [hz,hw] at hsum
  exact hx (by simpa using hsum.symm)

private theorem negative_evaluation_surjective {D W : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (d : D) (hd : d ≠ 0) :
    Function.Surjective (-(ContinuousLinearMap.apply ℝ W d)) := by
  obtain ⟨ell,hell⟩ := Module.Projective.exists_dual_eq_one ℝ hd
  intro w
  refine ⟨ell.toContinuousLinearMap.smulRight (-w),?_⟩
  change -(ell d • (-w)) = w
  simp [hell]

/-- In coordinates on the graph-parameter space, the parameters whose
planes meet one low-dimensional nonzero direction image have zero volume.
No dimension or nullity hypothesis on this incidence is supplied. -/
theorem testPlaneGraph_bad_image_null (D W : Submodule ℝ X) (h : IsCompl D W)
    {a : ℕ} (Z : Set (Fin a → ℝ)) (hZ : IsOpen Z) (γ : (Fin a → ℝ) → X)
    (hγ : ContDiffOn ℝ ∞ γ Z) (hdim : a + finrank ℝ D < finrank ℝ X) :
    let T := D →L[ℝ] W
    let e := (finBasis ℝ T).equivFun.toContinuousLinearEquiv
    volume (e '' {L : T | ∃ z ∈ Z, γ z ≠ 0 ∧ γ z ∈ testPlaneGraph D W L}) = 0 := by
  let T := D →L[ℝ] W
  let e := (finBasis ℝ T).equivFun.toContinuousLinearEquiv
  let π := planeProjection D W h
  let θ := planeProjection W D h.symm
  let f := fun p : T × (Fin a → ℝ) => θ (γ p.2) - p.1 (π (γ p.2))
  let α := fun p : T × (Fin a → ℝ) => e p.1
  let U : Set (T × (Fin a → ℝ)) := univ ×ˢ Z
  let bad := {p : T × (Fin a → ℝ) | p.2 ∈ Z ∧ γ p.2 ≠ 0 ∧ f p = 0}
  have hU : IsOpen U := isOpen_univ.prod hZ
  have hγ' : ContDiffOn ℝ ∞ (fun p : T × (Fin a → ℝ) => γ p.2) U :=
    hγ.comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
  have hf : ContDiffOn ℝ ∞ f U :=
    (θ.contDiff.comp_contDiffOn hγ').sub
      (contDiff_fst.contDiffOn.clm_apply (π.contDiff.comp_contDiffOn hγ'))
  have hα : ContDiff ℝ ∞ α := by
    let read : (T × (Fin a → ℝ)) →L[ℝ] (Fin (finrank ℝ T) → ℝ) :=
      e.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ T (Fin a → ℝ))
    change ContDiff ℝ ∞ read
    with_unfolding_all
      exact ContinuousLinearMap.contDiff
        (𝕜 := ℝ) (E := T × (Fin a → ℝ)) (F := Fin (finrank ℝ T) → ℝ) (n := ∞) read
  have hnull : volume (α '' bad) = 0 := by
    apply avoidance_image_null_of_locally_null volume bad α
    intro p hp
    have hpU : p ∈ U := ⟨mem_univ _,hp.1⟩
    have he : θ (γ p.2) = p.1 (π (γ p.2)) := sub_eq_zero.mp hp.2.2
    have hd : π (γ p.2) ≠ 0 := projection_ne_zero_at_graph_incidence D W h p.1
      (γ p.2) hp.2.1 he
    let inc : T →L[ℝ] T × (Fin a → ℝ) := ContinuousLinearMap.inl ℝ T (Fin a → ℝ)
    let eval : T →L[ℝ] W := -(ContinuousLinearMap.apply ℝ W (π (γ p.2)))
    have hcomp : (fderiv ℝ f p).comp inc = eval := by
      have hi : HasFDerivAt (fun L : T => (L,p.2)) inc p.1 :=
        hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := T) (F := Fin a → ℝ) p.1 p.2
      have derivative : HasFDerivAt f (fderiv ℝ f p) p :=
        ((hf.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
      have hd : HasFDerivAt (fun L : T => f (L,p.2)) ((fderiv ℝ f p).comp inc) p.1 := by
        with_unfolding_all
          exact HasFDerivAt.comp (𝕜 := ℝ) (E := T) (F := T × (Fin a → ℝ)) (G := W)
            (f := fun L : T => (L,p.2)) (f' := inc) (g := f) (g' := fderiv ℝ f p)
            p.1 derivative hi
      have heval : HasFDerivAt (fun L : T => θ (γ p.2)-L (π (γ p.2))) eval p.1 := by
        have linear : HasFDerivAt (fun L : T => L (π (γ p.2)))
            (ContinuousLinearMap.apply ℝ W (π (γ p.2))) p.1 :=
          ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := T) (F := W)
            (ContinuousLinearMap.apply ℝ W (π (γ p.2)))
        with_unfolding_all
          exact HasFDerivAt.const_sub (𝕜 := ℝ) (E := T) (F := W)
            (f := fun L : T => L (π (γ p.2)))
            (f' := ContinuousLinearMap.apply ℝ W (π (γ p.2))) (x := p.1)
            linear (θ (γ p.2))
      exact hd.unique heval
    have honto : Function.Surjective (fderiv ℝ f p) := by
      intro w
      obtain ⟨L,hL⟩ := negative_evaluation_surjective (π (γ p.2)) hd w
      exact ⟨inc L,(DFunLike.congr_fun hcomp L).trans hL⟩
    have hr : finrank ℝ (fderiv ℝ f p).range = finrank ℝ W := by
      rw [LinearMap.range_eq_top.mpr honto,finrank_top]
    have hc := Submodule.finrank_add_eq_of_isCompl h
    have ha : finrank ℝ (Fin a → ℝ) = a := by simp
    have hcost : finrank ℝ (T × (Fin a → ℝ)) <
        finrank ℝ T + finrank ℝ (fderiv ℝ f p).range := by
      rw [Module.finrank_prod,ha,hr]
      omega
    obtain ⟨V,hV,hpV,_,hn⟩ := avoidance_euclidean_local_projection_null hU hf hα.contDiffOn
      hpU hp.2.2 hcost
    refine ⟨V,hV,hpV,measure_mono_null ?_ hn⟩
    rintro y ⟨q,⟨hq,hqV⟩,rfl⟩
    exact ⟨q,⟨hqV,hq.2.2⟩,rfl⟩
  change volume (e '' {L : T | ∃ z ∈ Z, γ z ≠ 0 ∧ γ z ∈ testPlaneGraph D W L}) = 0
  apply measure_mono_null _ hnull
  rintro y ⟨L,⟨z,hz,hne,hmem⟩,rfl⟩
  refine ⟨(L,z),⟨hz,hne,?_⟩,rfl⟩
  exact sub_eq_zero.mpr ((mem_testPlaneGraph_iff_projections D W h L (γ z)).mp hmem)

/-- Every nonempty open set in a real Grassmann graph chart contains
a plane avoiding all the given nonzero direction images simultaneously. -/
theorem exists_graph_plane_avoiding_images {ι : Type*} [Countable ι]
    (D W : Submodule ℝ X) (h : IsCompl D W)
    (O : Set (D →L[ℝ] W)) (hO : IsOpen O) (hne : O.Nonempty)
    (a : ι → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + finrank ℝ D < finrank ℝ X) :
    ∃ L ∈ O, ∀ i z, z ∈ Z i → γ i z ≠ 0 → γ i z ∉ testPlaneGraph D W L := by
  let T := D →L[ℝ] W
  let e := (finBasis ℝ T).equivFun.toContinuousLinearEquiv
  let bad := fun i => e '' {L : T | ∃ z ∈ Z i, γ i z ≠ 0 ∧ γ i z ∈ testPlaneGraph D W L}
  have hb (i) : volume (bad i) = 0 := testPlaneGraph_bad_image_null D W h (Z i) (hZ i)
    (γ i) (hγ i) (hdim i)
  have hU : IsOpen (e '' O) := e.isOpenMap O hO
  obtain ⟨y,hy,havoid⟩ := Coefficients.Continuation.existsAvoidingCountableNull (e '' O)
    (hU.measure_pos volume (hne.image e)) bad hb
  obtain ⟨L,hL,rfl⟩ := hy
  refine ⟨L,hL,?_⟩
  intro i z hz hne hmem
  exact havoid i ⟨L,⟨z,hz,hne,hmem⟩,rfl⟩

/-- The inertia count supplies the initial definite plane. The preceding
incidence computation then elects one actual plane of the same dimension
and sign outside every bad direction chart. -/
theorem exists_definite_plane_avoiding_images {ι : Type*} [Countable ι]
    (Q : QuadraticForm ℝ X) (s : ℝ) {k : ℕ} (hk : k ≤ signedInertiaIndex Q s)
    (a : ι → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + k < finrank ℝ X) :
    ∃ D : Submodule ℝ X, finrank ℝ D = k ∧
      (∀ x ∈ D, x ≠ 0 → 0 < s * Q x) ∧
      ∀ i z, z ∈ Z i → γ i z ≠ 0 → γ i z ∉ D := by
  obtain ⟨D,W,hDW,hD,_,O,hO,hzero,hgood⟩ := exists_definite_testPlane_graph_neighborhood Q s hk
  obtain ⟨L,hL,havoid⟩ := exists_graph_plane_avoiding_images D W hDW O hO ⟨0,hzero⟩
    a Z hZ γ hγ (fun i => by simpa only [hD] using hdim i)
  exact ⟨testPlaneGraph D W L,(hgood L hL).1,(hgood L hL).2,havoid⟩

/-- Apply the unconditional real-pencil theorem to the elected definite
plane. The same nonzero witness has the required sign and corank, and
all of its nonzero scalar representatives avoid the prescribed images. -/
theorem exists_signed_highCorank_avoiding_images {ι : Type*} [Countable ι]
    {n c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n)
    (A : X →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (Q : QuadraticForm ℝ X) (s : ℝ)
    (hk : SignedPencilScratch.pencilTestDim c n + 1 ≤ signedInertiaIndex Q s)
    (a : ι → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + (SignedPencilScratch.pencilTestDim c n + 1) < finrank ℝ X) :
    ∃ u : X, u ≠ 0 ∧ 0 < s * Q u ∧ (A u).rank + c ≤ n ∧
      ∀ i z, z ∈ Z i → ∀ t : ℝ, t ≠ 0 → t • u ≠ γ i z := by
  obtain ⟨D,hD,hsign,havoid⟩ := exists_definite_plane_avoiding_images Q s hk a Z hZ γ hγ hdim
  obtain ⟨u,hu,hcor⟩ := P02.exists_highCorank_on_testPlane hc hcn A D hD
  have hu₀ : (u:X) ≠ 0 := fun hz => hu (Subtype.ext hz)
  refine ⟨u,hu₀,hsign u u.property hu₀,hcor,?_⟩
  intro i z hz t ht he
  have hne : γ i z ≠ 0 := he ▸ smul_ne_zero ht hu₀
  exact havoid i z hz hne (he ▸ D.smul_mem t u.property)

/-- A cover by nonzero projective representatives is sufficient: the
high-corank output avoids the original bad predicate itself. -/
theorem exists_signed_highCorank_outside_bad {ι : Type*} [Countable ι]
    {n c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n)
    (A : X →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (Q : QuadraticForm ℝ X) (s : ℝ)
    (hk : SignedPencilScratch.pencilTestDim c n + 1 ≤ signedInertiaIndex Q s)
    (a : ι → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → X) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hdim : ∀ i, a i + (SignedPencilScratch.pencilTestDim c n + 1) < finrank ℝ X)
    (bad : Set X) (hcover : ∀ u ∈ bad, u ≠ 0 → ∃ i z, z ∈ Z i ∧
      ∃ t : ℝ, t ≠ 0 ∧ t • u = γ i z) :
    ∃ u : X, u ≠ 0 ∧ 0 < s * Q u ∧ (A u).rank + c ≤ n ∧ u ∉ bad := by
  obtain ⟨u,hu,hs,hr,ha⟩ := exists_signed_highCorank_avoiding_images hc hcn A Q s hk
    a Z hZ γ hγ hdim
  refine ⟨u,hu,hs,hr,?_⟩
  intro hb
  obtain ⟨i,z,hz,t,ht,he⟩ := hcover u hb hu
  exact ha i z hz t ht he

section PhysicalStress

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1

variable {S E : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The elected test plane supplies a unit high node of the same physical
stress pencil. The sign and avoidance are retained during normalization,
and both actual kernels have the common high dimension. -/
theorem exists_unit_signed_mixedStress_highNode_avoiding_images {ι : Type*} [Countable ι]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X) (τ : C.ker) (s : ℝ)
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ finrank ℝ X)
    (hk : SignedPencilScratch.pencilTestDim r (finrank ℝ X)+1 ≤
      signedInertiaIndex (physicalStressQuadratic j C τ) s)
    (a : ι → ℕ) (Z : ∀ i, Set (Fin (a i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (a i) → ℝ) → StrongDual ℝ X)
    (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hbad : ∀ i, a i + (SignedPencilScratch.pencilTestDim r (finrank ℝ X)+1) <
      finrank ℝ (StrongDual ℝ X)) :
    ∃ u : StrongDual ℝ X, ‖u‖ = 1 ∧ 0 < s * mixedStressPencil j C u u τ ∧
      r ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
      finrank ℝ (mixedStressPencil j C u).ker = finrank ℝ (mixedStressRieszPencil j C u).rangeᗮ ∧
      ∀ i z, z ∈ Z i → ∀ t : ℝ, t ≠ 0 → t • u ≠ γ i z := by
  obtain ⟨D,hD,hsign,havoid⟩ := exists_definite_plane_avoiding_images
    (physicalStressQuadratic j C τ) s hk a Z hZ γ hγ hbad
  obtain ⟨u,hu,hcor⟩ := exists_unit_mixedStress_highNode j C hC hdim hr hrn D (by rw [hD])
  have hu₀ : (u : StrongDual ℝ X) ≠ 0 := by
    intro hz
    have hz' : u = 0 := Subtype.ext hz
    rw [hz',norm_zero] at hu
    exact zero_ne_one hu
  refine ⟨u,hu,hsign u u.property hu₀,hcor,mixedStress_right_left_finrank j C hC hdim u,?_⟩
  intro i z hz t ht he
  have hne : γ i z ≠ 0 := he ▸ smul_ne_zero ht hu₀
  exact havoid i z hz hne (he ▸ D.smul_mem t u.property)

end PhysicalStress

end CriticalEmbedding.SignedPencils.P03

