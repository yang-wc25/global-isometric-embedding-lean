import CriticalEmbedding.SignedPencils.P03.NormalizedCubicFailureCone

/-!
# Cubic failure equations for the actual measured material cone

The residual already defines a bilinear pencil into its stress dual.
Represent its target in a finite real Hilbert space. Both kernels,
the normal derivative and its allowed directions then have exact
interpretations on the original material. This representation is
made separately at each elected point and does not impose any
additional smoothness on the material bases.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Filter Topology MeasureTheory SignedPencilScratch GlobalEmbedding.Upgrade
open scoped InnerProductSpace ContDiff MeasureTheory

section Material

universe u

variable {X : Type u} {E J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (C : W →ₗ[ℝ] E)

local instance : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ

private def materialDualRiesz : Module.Dual ℝ C.ker ≃ₗ[ℝ] CubicKernelCoordinates C.ker :=
  ((cubicKernelCoordinatesEquiv C.ker).arrowCongr (LinearEquiv.refl ℝ ℝ)).trans readingRiesz

/-- The Hilbert representation of the very same material weak dual
pencil. Its source is the actual ambient direction space. -/
def materialKernelRieszPencil : X →L[ℝ] X →L[ℝ] CubicKernelCoordinates C.ker :=
  let F := (rightKernelFamily W C).compr₂ (materialDualRiesz W C).toLinearMap
  ((LinearMap.toContinuousLinearMap : (X →ₗ[ℝ] CubicKernelCoordinates C.ker) ≃ₗ[ℝ]
    (X →L[ℝ] CubicKernelCoordinates C.ker)).toLinearMap.comp F).toContinuousLinearMap

theorem materialKernelRieszPencil_inner (u v : X) (q : C.ker) :
    ⟪materialKernelRieszPencil W C u v,cubicKernelCoordinatesEquiv C.ker q⟫_ℝ =
      kernelForm W C q u v := by
  let e := cubicKernelCoordinatesEquiv C.ker
  let f := pencilAt W C u v
  change ⟪readingRiesz ((e.arrowCongr (LinearEquiv.refl ℝ ℝ)) f),e q⟫_ℝ=_
  rw [readingRiesz_inner]
  change f (e.symm (e q))=_
  rw [e.symm_apply_apply]
  rfl

theorem materialKernelRieszPencil_ker (u : X) : (materialKernelRieszPencil W C u).ker=rightAt W C u := by
  ext x
  change materialDualRiesz W C (pencilAt W C u x)=0 ↔ pencilAt W C u x=0
  exact (materialDualRiesz W C).map_eq_zero_iff

private theorem materialRiesz_left (u : X) (q : C.ker) :
    cubicKernelCoordinatesEquiv C.ker q ∈ (materialKernelRieszPencil W C u).rangeᗮ ↔ q ∈ leftAt W C u := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    exact (materialKernelRieszPencil_inner W C u v q).symm.trans (h _ ⟨v,rfl⟩)
  · rintro h _ ⟨v,rfl⟩
    exact (materialKernelRieszPencil_inner W C u v q).trans (DFunLike.congr_fun h v)

private def materialRiesz_leftEquiv (u : X) :
    leftAt W C u ≃ₗ[ℝ] (materialKernelRieszPencil W C u).rangeᗮ where
  toFun q := ⟨cubicKernelCoordinatesEquiv C.ker (q : C.ker),(materialRiesz_left W C u q).mpr q.property⟩
  invFun q := ⟨(cubicKernelCoordinatesEquiv C.ker).symm q,
    (materialRiesz_left W C u _).mp (by rw [LinearEquiv.apply_symm_apply]; exact q.property)⟩
  left_inv q := Subtype.ext ((cubicKernelCoordinatesEquiv C.ker).symm_apply_apply _)
  right_inv q := Subtype.ext ((cubicKernelCoordinatesEquiv C.ker).apply_symm_apply _)
  map_add' q v := Subtype.ext (map_add _ _ _)
  map_smul' t q := Subtype.ext (map_smul _ _ _)

private theorem surjective_iff_material_frame_readings {T V H Q Z ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [AddCommMonoid Q] [Module ℝ Q] [AddCommMonoid Z] [Module ℝ Z] [Fintype ι] [Fintype κ]
    (L : Basis ι ℝ Q) (R : Basis κ ℝ Z) (Lh : Basis ι ℝ H) (Rh : Basis κ ℝ V)
    (N : T → V →L[ℝ] H) (S : T → Q →ₗ[ℝ] Module.Dual ℝ Z)
    (h : ∀ p i t, ⟪N p (Rh t), Lh i⟫_ℝ = S p (L i) (R t)) :
    Function.Surjective N ↔ Function.Surjective S := by
  classical
  let e := normalFrameEntries Lh Rh
  let f : (Q →ₗ[ℝ] Module.Dual ℝ Z) ≃ₗ[ℝ] (ι → κ → ℝ) :=
    (L.constr ℝ).symm.trans (LinearEquiv.piCongrRight fun _ => (R.constr ℝ).symm)
  have he (p : T) : e (N p) = f (S p) := by
    funext i t
    exact (normalFrameEntries_apply Lh Rh (N p) i t).trans (h p i t)
  constructor
  · intro hs y
    obtain ⟨p,hp⟩ := hs (e.symm (f y))
    exact ⟨p,f.injective ((he p).symm.trans ((congrArg e hp).trans (e.apply_symm_apply _)))⟩
  · intro hs y
    obtain ⟨p,hp⟩ := hs (f.symm (e y))
    exact ⟨p,e.injective ((he p).trans ((congrArg f hp).trans (f.apply_symm_apply _)))⟩

/-- The normal in the Hilbert codomain restricts to precisely the
intrinsic bilinear Schur readings on the original test plane. -/
theorem materialKernelRieszPencil_normal (P : Submodule ℝ X) (u : X) :
    Function.Surjective ((rankQNormalBlock (materialKernelRieszPencil W C u)).comp
      ((materialKernelRieszPencil W C).comp P.subtypeL)) ↔ Function.Surjective (intrinsicTerminalSchur W P C u) := by
  classical
  let A := materialKernelRieszPencil W C
  let L := finBasis ℝ (leftAt W C u)
  let R := finBasis ℝ (rightAt W C u)
  let el := materialRiesz_leftEquiv W C u
  let er : rightAt W C u ≃ₗ[ℝ] (A u).ker := LinearEquiv.ofEq _ _ (materialKernelRieszPencil_ker W C u).symm
  let N : P → (A u).ker →L[ℝ] (A u).rangeᗮ := (rankQNormalBlock (A u)).comp (A.comp P.subtypeL)
  let S : P → leftAt W C u →ₗ[ℝ] Module.Dual ℝ (rightAt W C u) := intrinsicTerminalSchur W P C u
  refine surjective_iff_material_frame_readings (T := ↥P) (V := ↥((A u).ker)) (H := ↥((A u).rangeᗮ))
    (Q := ↥(leftAt W C u)) (Z := ↥(rightAt W C u)) L R (L.map el) (R.map er) N S ?_
  intro p i t
  change ⟪(A u).rangeᗮ.orthogonalProjectionOnto (A (p:X) (R t : X)),el (L i)⟫_ℝ=_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact materialKernelRieszPencil_inner W C (p:X) (R t : X) (L i : C.ker)

/-- Regular equations of the cubic failure cone in the original
material space. Their codimensions strictly exceed the Schur cost. -/
def MaterialCubicConicCharts (P : Submodule ℝ X) (β : J → X) (mask : J → ℝ) (r : ℕ) : Prop :=
  ∃ (I : Type u) (_ : Countable I) (c : I → ℕ) (O : I → Set X) (ρ : ∀ i, X → RealChartSpace (c i)),
    (∀ i, r*r < c i ∧ IsOpen (O i) ∧ ContDiffOn ℝ ∞ (ρ i) (O i) ∧
      (∀ y ∈ O i, Function.Surjective (fderiv ℝ (ρ i) y)) ∧
      (∀ t : ℝ, t ≠ 0 → ∀ y, t • y ∈ O i ↔ y ∈ O i) ∧
      ∀ t : ℝ, t ≠ 0 → ∀ y, ρ i (t • y)=ρ i y) ∧
    ∀ x, x ≠ 0 → finrank ℝ (rightAt W C x)=r →
      Function.Surjective (intrinsicTerminalSchur W P C x) → allPairsCubicFailure W C x β mask →
      ∃ i, x ∈ O i ∧ ρ i x=0

theorem material_conic_charts_of_patch_witness (P : Submodule ℝ X) (β : J → X) (mask : J → ℝ) {r : ℕ}
    (hC : finrank ℝ C.ker=finrank ℝ X)
    (hwitness : let d := finrank ℝ X-1-r*r
      ∀ (U : Set (RealChartSpace d)) (ψ : RealChartSpace d → X) (ell : StrongDual ℝ X),
        IsOpen U → U.Nonempty → ContDiffOn ℝ ∞ ψ U → (∀ z ∈ U, Function.Injective (fderiv ℝ ψ z)) →
        (∀ z ∈ U, ell (ψ z)=1) → (∀ z ∈ U, finrank ℝ (rightAt W C (ψ z))=r) →
        (∀ z ∈ U, Function.Surjective (intrinsicTerminalSchur W P C (ψ z))) →
        ∃ z ∈ U, ¬ allPairsCubicFailure W C (ψ z) β mask) : MaterialCubicConicCharts W C P β mask r := by
  let A := materialKernelRieszPencil W C
  have hs := (cubicKernelCoordinatesEquiv C.ker).finrank_eq
  have hdim : finrank ℝ X=finrank ℝ (CubicKernelCoordinates C.ker) := hC.symm.trans hs
  have hr (x : X) : finrank ℝ (rightAt W C x)=finrank ℝ (A x).ker :=
    congrArg (fun K : Submodule ℝ X => finrank ℝ K) (materialKernelRieszPencil_ker W C x).symm
  obtain ⟨I,hI,c,O,ρ,h,hh⟩ := cubic_failure_cone_finite_atlas A P W C β mask hdim hC hr
    (materialKernelRieszPencil_normal W C P) hwitness
  refine ⟨I,hI,c,O,ρ,h,?_⟩
  intro x hx hk hσ hb
  exact hh x hx ((hr x).symm.trans hk) ((materialKernelRieszPencil_normal W C P x).mpr hσ) hb

end Material

section OriginalParameter

variable {M V X Z K H E J : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J] {n k p : ℕ}
    (pick : Fin 2 ↪ Fin 96)
    (split : (K × H) ≃L[ℝ] Z) (coord : (FourCompletionSlots 96 k → ℝ) ≃L[ℝ] K)
    (T : M × V → MaterialCubicOperator Z X) (β : M × V → J → X) (mask : M × V → J → ℝ)

local instance (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

include pick in
/-- One original rotation supplies countably many regular homogeneous
systems for each of its material pencils, simultaneously at all
marks. No normalization, local rank chart or cubic witness appears
among the geometric inputs. -/
theorem ae_original_parameter_all_material_cubic_cones
    (hn : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hslots : 4*96+k=n) (hlarge : 100000≤n)
    (hmark : finrank ℝ M ≤ n+1+n/20) (hgraph : finrank ℝ (K →L[ℝ] H)=n*(n-1))
    (U : Set (M × V)) (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U)
    (hβ : ∀ j, ContDiffOn ℝ ∞ (fun s => β s j) U) (hm : ∀ j, ContDiffOn ℝ ∞ (fun s => mask s j) U)
    (Ω : Set (RealChartSpace p × M)) (hΩ : IsOpen Ω)
    (G : RealChartSpace p × M → (K →L[ℝ] H) × V) (hG : ContDiffOn ℝ ∞ G Ω)
    (hraw : ∀ z ∈ Ω, Function.Surjective (fderiv ℝ (fun q => G (q,z.2)) z.1))
    (b e l : ℕ) (hl : l ≤ n/20) :
    let d := n-1-96*96
    ∀ᵐ q : RealChartSpace p, ∀ a : M, (q,a) ∈ Ω →
      let s := (a,(G (q,a)).2)
      let W := materialCubicHeld (T s)
      s ∈ U → Function.Injective (materialCubicForm (T s)) →
      ∀ (C : W →ₗ[ℝ] E), (originalGrassmannSection split coord (G (q,a)).1).range.map (materialCubicRow (T s))=C.ker →
      ∀ (P : Submodule ℝ X) (v : J → P), (∀ j, (v j : X)=β s j) → finrank ℝ P ≤ l →
      (∀ L : Finset J, L.card=b → span ℝ (v '' (L : Set J))=⊤) →
      e+b ≤ (Finset.univ.filter (fun j => mask s j ≠ 0)).card+1 →
      (∀ L : Finset J, L.card=e → (∀ j ∈ L, mask s j ≠ 0) →
        span ℝ (heldCubicSquare W P v (mask s) '' (L : Set J))=⊤) →
      finrank ℝ C.ker=finrank ℝ X →
      (∀ q' : W, ∀ x y, (q' : LinearMap.BilinForm ℝ X) x y=(q' : LinearMap.BilinForm ℝ X) y x) →
      ∀ J₀ R : ℕ, (∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J₀) →
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J₀) →
      (∀ w : C.ker, w ≠ 0 → R ≤ finrank ℝ (kernelForm W C w).range) →
      96*4+finrank ℝ X < d+R → 96*4+J₀ < d →
      MaterialCubicConicCharts W C P (β s) (mask s) 96 := by
  have hall := ae_original_parameter_all_material_cubic_patches (E := E) pick split coord T β mask
    hn hZ hslots hlarge hmark hgraph U hU hT hβ hm Ω hΩ G hG hraw b e l hl
  filter_upwards [hall] with q hq
  intro a hΩ'
  dsimp only
  intro hs hM C hg P v hv hp hgen hbudget herase hsquare hsym J₀ R hsingle hdouble hrank hleft hright
  let s := (a,(G (q,a)).2)
  let W := materialCubicHeld (T s)
  apply material_conic_charts_of_patch_witness W C P (β s) (mask s) hsquare
  rw [hn]
  exact hq a hΩ' hs hM C hg P v hv hp hgen hbudget herase hsquare hsym J₀ R hsingle hdouble hrank hleft hright

end OriginalParameter

end CriticalEmbedding.SignedPencils.P03
