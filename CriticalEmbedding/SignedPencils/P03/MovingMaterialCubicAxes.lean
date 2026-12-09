import CriticalEmbedding.SignedPencils.P03.MovingMaterialCubicJacobian
import CriticalEmbedding.SignedPencils.P03.VariableCubicGrassmannCompletion

/-!
# Moving held readings in the original stress coordinate space

The common right readings and four unfrozen row restrictions are
computed by composing the actual moving material operator with the
direction and right-plane coordinates. On each equal-nullity locus the
resulting frames are frames of the original held spaces. The same
common matrix is stacked under the original fixed Grassmann projection
when the unmarked columns of its graph are recovered.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Topology Filter SignedPencilScratch
open scoped ContDiff

section Operators

variable {S X Z : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {r : ℕ} (piv : Fin 4 → CubicWitnessPivot X ℝ) (D : Fin 4 → Submodule ℝ X)
    (B : (i : Fin 4) → Basis (Fin r) ℝ (D i))
    (T : S → MaterialCubicOperator Z X) (axes : S → FourCubicAxes piv D)

local instance movingMaterialCubicOperatorsHeldFormsAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- The represented common matrix reads the original stress variable
against the four original direction/kernel pairs. -/
def materialCommonMatrix (s : S) : Z →L[ℝ] (FourCubicIndex r → ℝ) :=
  ((movingCommonReadings (materialCubicHeld (T s)) piv D B (axes s)).comp
    (materialCubicRow (T s))).toContinuousLinearMap

abbrev MaterialUnfrozenIndices (r : ℕ) (X : Type*) [AddCommGroup X] [Module ℝ X] :=
  FourCubicIndex r ⊕ Fin (finrank ℝ X)

def materialUnfrozenMatrix (s : S) (i : Fin 4) : Z →L[ℝ] (MaterialUnfrozenIndices r X → ℝ) :=
  ((movingUnfrozenConstraint (materialCubicHeld (T s)) piv D B (axes s) i).comp
    (materialCubicRow (T s))).toContinuousLinearMap

private theorem matrix_smooth_of_entries {I : Type*} [Fintype I]
    (O : Set S) (L : S → Z →L[ℝ] (I → ℝ))
    (hL : ∀ (z : Z) i, ContDiffOn ℝ ∞ (fun s => L s z i) O) :
    ContDiffOn ℝ ∞ L O := by
  let b := finBasis ℝ Z
  let e := ((b.constr (M' := I → ℝ) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  let cols := fun s j => L s (b j)
  have he : e ∘ cols = L := by
    funext s
    have h : b.constr ℝ (cols s) = (L s).toLinearMap := b.ext fun j => by simp [cols]
    exact congrArg (LinearMap.toContinuousLinearMap : (Z →ₗ[ℝ] (I → ℝ)) ≃ₗ[ℝ] (Z →L[ℝ] (I → ℝ))) h
  rw [← he]
  exact e.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr (hL (b j)))

private theorem represented_direction_smooth (U : Set S) (haxes : ContDiffOn ℝ ∞ axes U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun s => movingCubicDirection piv D (axes s) i) U := by
  have h := ((realRowCoordinates X).symm.toContinuousLinearEquiv.contDiff.comp
    (movingCubicDirection_smooth piv D i)).comp_contDiffOn haxes
  change ContDiffOn ℝ ∞ (fun s => (realRowCoordinates X).symm
    (realRowCoordinates X (movingCubicDirection piv D (axes s) i))) U at h
  simpa only [LinearEquiv.symm_apply_apply] using h

private theorem represented_right_smooth (U : Set S) (haxes : ContDiffOn ℝ ∞ axes U) (i : Fin 4) (j : Fin r) :
    ContDiffOn ℝ ∞ (fun s => movingCubicRight piv D B (axes s) i j) U := by
  have h := ((realRowCoordinates X).symm.toContinuousLinearEquiv.contDiff.comp
    (movingCubicRight_smooth piv D B i j)).comp_contDiffOn haxes
  change ContDiffOn ℝ ∞ (fun s => (realRowCoordinates X).symm
    (realRowCoordinates X (movingCubicRight piv D B (axes s) i j))) U at h
  simpa only [LinearEquiv.symm_apply_apply] using h

theorem materialCommonMatrix_smooth (U : Set S) (hT : ContDiffOn ℝ ∞ T U)
    (haxes : ContDiffOn ℝ ∞ axes U) :
    ContDiffOn ℝ ∞ (materialCommonMatrix piv D B T axes) U := by
  apply matrix_smooth_of_entries
  intro q k
  exact ((hT.clm_apply contDiffOn_const).clm_apply (represented_direction_smooth piv D axes U haxes k.1)).clm_apply
    (represented_right_smooth piv D B axes U haxes k.1 k.2)

theorem materialUnfrozenMatrix_smooth (U : Set S) (hT : ContDiffOn ℝ ∞ T U)
    (haxes : ContDiffOn ℝ ∞ axes U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun s => materialUnfrozenMatrix piv D B T axes s i) U := by
  apply matrix_smooth_of_entries
  intro q j
  cases j with
  | inl k =>
    exact ((hT.clm_apply contDiffOn_const).clm_apply (represented_direction_smooth piv D axes U haxes k.1)).clm_apply
      (represented_right_smooth piv D B axes U haxes k.1 k.2)
  | inr l =>
    exact ((hT.clm_apply contDiffOn_const).clm_apply (represented_direction_smooth piv D axes U haxes i)).clm_apply
      (contDiffOn_const (c := finBasis ℝ X l))

/-- Every actual represented held vector comes from the same source
stress coordinate. Injectivity is used only to read its coordinates
back in that original space. -/
theorem materialCubicRow_surjective (M : MaterialCubicOperator Z X) : Function.Surjective (materialCubicRow M) :=
  fun q => by
    obtain ⟨z,hz⟩ := q.property
    exact ⟨z,Subtype.ext hz⟩

def materialCubicRowEquiv (M : MaterialCubicOperator Z X) (hM : Function.Injective (materialCubicForm M)) :
    Z ≃ₗ[ℝ] materialCubicHeld M :=
  LinearEquiv.ofBijective (materialCubicRow M) ⟨fun _ _ h => hM (congrArg Subtype.val h),materialCubicRow_surjective M⟩

/-- On the pivot locus the kernel of the represented row matrix is the
entire actual unfrozen held space at this parameter, in source coordinates. -/
def materialUnfrozenEquiv (s : S) (i : Fin 4) (hM : Function.Injective (materialCubicForm (T s))) :
    (materialUnfrozenMatrix piv D B T axes s i).ker ≃ₗ[ℝ]
      (movingUnfrozenConstraint (materialCubicHeld (T s)) piv D B (axes s) i).ker := by
  let e := materialCubicRowEquiv (T s) hM
  let L := movingUnfrozenConstraint (materialCubicHeld (T s)) piv D B (axes s) i
  refine
    { toFun := fun q => ⟨e q,q.property⟩
      invFun := fun q => ⟨e.symm q,?_⟩
      left_inv := fun q => Subtype.ext (e.symm_apply_apply q)
      right_inv := fun q => Subtype.ext (e.apply_symm_apply q)
      map_add' := fun q w => Subtype.ext (e.map_add q w)
      map_smul' := fun c q => Subtype.ext (e.map_smul c q) }
  change L (e (e.symm (q : materialCubicHeld (T s)))) = 0
  rw [e.apply_symm_apply]
  exact q.property

theorem materialCommonMatrix_surjective (s : S)
    (hi : LinearIndependent ℝ (fun j : FourCubicIndex r =>
      ((materialCubicHeld (T s)).subtype.flip (movingCubicDirection piv D (axes s) j.1)).flip
        (movingCubicRight piv D B (axes s) j.1 j.2))) :
    Function.Surjective (materialCommonMatrix piv D B T axes s) := by
  let W := materialCubicHeld (T s)
  have h := span_flip_eq_top_iff_linearIndependent.mpr
    (hi.map' (LinearMap.ltoFun ℝ W ℝ ℝ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective))
  change span ℝ ((movingCommonReadings W piv D B (axes s)).range : Set (FourCubicIndex r → ℝ)) = ⊤ at h
  have hsur := LinearMap.range_eq_top.mp (show (movingCommonReadings W piv D B (axes s)).range = ⊤ by
    simpa only [Submodule.span_eq] using h)
  exact hsur.comp (materialCubicRow_surjective (T s))

end Operators

section Frames

variable {S Z I J : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Fintype I] [Fintype J]

/-- Evaluate the universal matrix kernel chart on a local moving matrix.
All equal-nullity samples give actual bases there. The external
matrix family only needs smoothness on its own open material chart. -/
theorem local_material_matrix_kernel_frame
    (L : S → Z →L[ℝ] (I → ℝ)) (U : Set S) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (s₀ : S) (hs : s₀ ∈ U) (b : Basis J ℝ (L s₀).ker) :
    ∃ (O : Set S) (f : S → J → Z), IsOpen O ∧ s₀ ∈ O ∧ O ⊆ U ∧
      (∀ j, ContDiffOn ℝ ∞ (fun s => f s j) O) ∧
      ∀ s ∈ O, finrank ℝ (L s).ker = finrank ℝ (L s₀).ker →
        ∃ B : Basis J ℝ (L s).ker, ∀ j, (B j : Z) = f s j := by
  let M := Z →L[ℝ] (I → ℝ)
  let A (L : M) := L.toLinearMap
  have hm (q : Z) (i : I) : ContDiff ℝ ∞ (fun L : M => A L q i) := by
    exact (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  obtain ⟨v,_,hd,hk⟩ := smooth_constraint_kernel_basis A hm (L s₀) b
  obtain ⟨V,hV,ho,hcenter⟩ := mem_nhds_iff.mp (hd.and hk)
  let O := U ∩ L ⁻¹' V
  let f := fun s j => (cubicKernelCoordinatesEquiv Z).symm (v (L s) j)
  have hO : IsOpen O := hL.continuousOn.isOpen_inter_preimage hU ho
  refine ⟨O,f,hO,⟨hs,hcenter⟩,inter_subset_left,?_,?_⟩
  · intro j s h
    exact ((cubicKernelCoordinatesEquiv Z).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp s
      (((hV h.2).1 j).comp s (hL.contDiffAt (hU.mem_nhds h.1)))).contDiffWithinAt
  · intro s hs₁ hdim
    exact (hV hs₁.2).2 hdim

end Frames

section Original

variable {S X Z E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [AddCommGroup E] [Module ℝ E]
    {r k : ℕ} (piv : Fin 4 → CubicWitnessPivot X ℝ) (D : Fin 4 → Submodule ℝ X)
    (R : (i : Fin 4) → Basis (Fin r) ℝ (D i))
    (T : S → MaterialCubicOperator Z X) (axes : S → FourCubicAxes piv D)

local instance movingMaterialCubicOriginalHeldFormsAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ
local instance movingMaterialCubicOriginalSubspaceAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (A : Submodule ℝ W) : AddCommGroup A :=
  Module.addCommMonoidToAddCommGroup ℝ

private theorem original_unfrozen_dimension (s : S) (hT : Function.Injective (materialCubicForm (T s)))
    (C : materialCubicHeld (T s) →ₗ[ℝ] E)
    (hR : ∀ i, span ℝ (range (movingCubicRight piv D R (axes s) i)) =
      rightAt (materialCubicHeld (T s)) C (movingCubicDirection piv D (axes s) i))
    (hi : LinearIndependent ℝ (fun j : FourCubicIndex r =>
      ((materialCubicHeld (T s)).subtype.flip (movingCubicDirection piv D (axes s) j.1)).flip
        (movingCubicRight piv D R (axes s) j.1 j.2)))
    {n h : ℕ} (hn : finrank ℝ X=n) (hZ : finrank ℝ Z=n+h) (i : Fin 4) :
    finrank ℝ (materialUnfrozenMatrix piv D R T axes s i).ker = h-3*r := by
  let W := materialCubicHeld (T s)
  have hW : finrank ℝ W = n+h := (materialCubicRowEquiv (T s) hT).finrank_eq.symm.trans hZ
  choose B hB using fun i => movingCubicRight_basis piv D R (axes s) i _ (hR i)
  have he := (materialUnfrozenEquiv piv D R T axes s i hT).finrank_eq
  rw [movingUnfrozenRows_actual W piv D R C (axes s) B hB] at he
  have hdual : LinearIndependent ℝ (fun j : FourCubicIndex r =>
      (W.subtype.flip (movingCubicDirection piv D (axes s) j.1)).flip (B j.1 j.2 : X)) := by
    simpa only [hB] using hi
  have hr := fourUnfrozenRows_exact_dimension W C (movingCubicDirection piv D (axes s)) B i hn hW hdual
  calc
    _ = finrank ℝ (fourUnfrozenRows W C (movingCubicDirection piv D (axes s)) B i) := he
    _ = h - 3*r := by rw [← hr, Nat.add_sub_cancel]

/-- All four unfrozen frames extend smoothly in the original material
space, with their exact size paid by the independent readings. At
every eligible nearby sample their evaluated vectors form bases of
the original held subspaces needed by the cubic Jacobian. -/
theorem moving_material_four_actual_frames
    (U : Set S) (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U) (haxes : ContDiffOn ℝ ∞ axes U)
    (s₀ : S) (h₀ : s₀ ∈ U) (hM₀ : Function.Injective (materialCubicForm (T s₀)))
    (C₀ : materialCubicHeld (T s₀) →ₗ[ℝ] E)
    (hR₀ : ∀ i, span ℝ (range (movingCubicRight piv D R (axes s₀) i)) =
      rightAt (materialCubicHeld (T s₀)) C₀ (movingCubicDirection piv D (axes s₀) i))
    (hi₀ : LinearIndependent ℝ (fun j : FourCubicIndex r =>
      ((materialCubicHeld (T s₀)).subtype.flip (movingCubicDirection piv D (axes s₀) j.1)).flip
        (movingCubicRight piv D R (axes s₀) j.1 j.2)))
    {n h : ℕ} (hn : finrank ℝ X=n) (hZ : finrank ℝ Z=n+h) :
    ∃ (O : Set S) (frame : Fin 4 → S → Fin (h-3*r) → Z), IsOpen O ∧ s₀ ∈ O ∧ O ⊆ U ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun s => frame i s j) O) ∧
      ∀ s ∈ O, ∀ (C : materialCubicHeld (T s) →ₗ[ℝ] E),
        Function.Injective (materialCubicForm (T s)) →
        (∀ i, span ℝ (range (movingCubicRight piv D R (axes s) i)) =
          rightAt (materialCubicHeld (T s)) C (movingCubicDirection piv D (axes s) i)) →
        LinearIndependent ℝ (fun j : FourCubicIndex r =>
          ((materialCubicHeld (T s)).subtype.flip (movingCubicDirection piv D (axes s) j.1)).flip
            (movingCubicRight piv D R (axes s) j.1 j.2)) →
        let W := materialCubicHeld (T s)
        let X₀ := (movingCommonReadings W piv D R (axes s)).ker
        ∃ B : (i : Fin 4) → Basis (Fin (h-3*r)) ℝ
          (X₀ ⊓ (W.subtype.flip (movingCubicDirection piv D (axes s) i)).ker : Submodule ℝ W),
          ∀ i j, (B i j : W) = materialCubicRow (T s) (frame i s j) := by
  classical
  let L := materialUnfrozenMatrix piv D R T axes
  have hd₀ := original_unfrozen_dimension piv D R T axes s₀ hM₀ C₀ hR₀ hi₀ hn hZ
  choose V f hV hf₀ hsub hf hrep using fun i => local_material_matrix_kernel_frame
    (fun s => L s i) U hU (materialUnfrozenMatrix_smooth piv D R T axes U hT haxes i) s₀ h₀
    (finBasisOfFinrankEq ℝ (L s₀ i).ker (hd₀ i))
  let O := ⋂ i, V i
  have hO : IsOpen O := isOpen_iInter_of_finite hV
  have hsub' (i : Fin 4) : O ⊆ V i := fun _ h => mem_iInter.mp h i
  refine ⟨O,f,hO,mem_iInter.mpr hf₀,(hsub' 0).trans (hsub 0),fun i j => (hf i j).mono (hsub' i),?_⟩
  intro s hs C hM hR hi
  have hd := original_unfrozen_dimension piv D R T axes s hM C hR hi hn hZ
  choose c hc using fun i => hrep i s (hsub' i hs) ((hd i).trans (hd₀ i).symm)
  let e := fun i => (materialUnfrozenEquiv piv D R T axes s i hM).trans
    (LinearEquiv.ofEq _ _ (movingUnfrozenConstraint_kernel (materialCubicHeld (T s)) piv D R (axes s) i))
  exact ⟨fun i => (c i).map (e i),fun i j => congrArg (materialCubicRow (T s)) (hc i j)⟩

private theorem original_section_common_zero (s : S)
    (C : materialCubicHeld (T s) →ₗ[ℝ] E) (G : (FourCompletionSlots r k → ℝ) →L[ℝ] Z)
    (hG : G.range.map (materialCubicRow (T s))=C.ker)
    (hR : ∀ i, span ℝ (range (movingCubicRight piv D R (axes s) i)) =
      rightAt (materialCubicHeld (T s)) C (movingCubicDirection piv D (axes s) i)) :
    ∀ q, materialCommonMatrix piv D R T axes s (G q) = 0 := by
  let W := materialCubicHeld (T s)
  choose B hB using fun i => movingCubicRight_basis piv D R (axes s) i _ (hR i)
  have hcommon := movingCommonReadings_actual W piv D R C (axes s) B hB
  intro q
  have hmem : materialCubicRow (T s) (G q) ∈ C.ker := by
    rw [← hG]
    exact ⟨G q,⟨q,rfl⟩,rfl⟩
  have h := fourRightAnnihilator_contains_kernel W C (movingCubicDirection piv D (axes s)) B hmem
  rwa [← hcommon] at h

/-- One chart completes every nearby original measured graph in the same
material coordinates. The universal completion is evaluated on the
local material matrix so that the material point is counted once and
no independent copy of the moving coefficient data is introduced. -/
theorem moving_material_original_graph_completion
    (U : Set S) (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U) (haxes : ContDiffOn ℝ ∞ axes U)
    (ρ : Z →L[ℝ] (FourCompletionSlots r k → ℝ))
    (s₀ : S) (h₀ : s₀ ∈ U) (C₀ : materialCubicHeld (T s₀) →ₗ[ℝ] E)
    (G₀ : (FourCompletionSlots r k → ℝ) →L[ℝ] Z) (hρ₀ : ∀ q, ρ (G₀ q)=q)
    (hG₀ : G₀.range.map (materialCubicRow (T s₀))=C₀.ker)
    (hR₀ : ∀ i, span ℝ (range (movingCubicRight piv D R (axes s₀) i)) =
      rightAt (materialCubicHeld (T s₀)) C₀ (movingCubicDirection piv D (axes s₀) i))
    (hi₀ : LinearIndependent ℝ (fun j : FourCubicIndex r =>
      ((materialCubicHeld (T s₀)).subtype.flip (movingCubicDirection piv D (axes s₀) j.1)).flip
        (movingCubicRight piv D R (axes s₀) j.1 j.2))) :
    let M := materialCommonMatrix piv D R T axes
    let N := (ρ.prod (M s₀)).ker
    let I := FourCompletionSlots r k
    ∃ (O : Set S) (c : (Fin k → I) → S × (Fin k → N) → Fin k → Z),
      IsOpen O ∧ s₀ ∈ O ∧ O ⊆ U ∧ (∀ l, ContDiffOn ℝ ∞ (c l) (O ×ˢ univ)) ∧
      finrank ℝ N+(4*r+k)+4*r=finrank ℝ Z ∧
      ∀ s ∈ O, ∀ (C : materialCubicHeld (T s) →ₗ[ℝ] E) (G : (I → ℝ) →L[ℝ] Z),
        (∀ q, ρ (G q)=q) → G.range.map (materialCubicRow (T s))=C.ker →
        (∀ i, span ℝ (range (movingCubicRight piv D R (axes s) i)) =
          rightAt (materialCubicHeld (T s)) C (movingCubicDirection piv D (axes s) i)) →
        ∀ v : FourCubicIndex r → Z, (∀ i,v i ∈ G.range) → LinearIndependent ℝ v → ∃ l w,
          let cols := Sum.elim v (c l (s,w))
          cols ∈ sharedGrassmannFrameOpen ρ ∧ sharedGrassmannSection ρ cols=G := by
  classical
  let M := materialCommonMatrix piv D R T axes
  let N := (ρ.prod (M s₀)).ker
  let I := FourCompletionSlots r k
  let H := Z →L[ℝ] (FourCubicIndex r → ℝ)
  have hM := materialCommonMatrix_smooth piv D R T axes U hT haxes
  have hzero := original_section_common_zero piv D R T axes s₀ C₀ G₀ hG₀ hR₀
  have honto := materialCommonMatrix_surjective piv D R T axes s₀ hi₀
  choose V f hV hV₀ hf hdim _ hrec using fun l : Fin k → I =>
    exists_smooth_common_completion ρ (fun A : H => A) contDiff_id (M s₀) G₀ hρ₀ hzero honto
      (fun j => Pi.basisFun ℝ I (l j))
  let O := U ∩ M ⁻¹' ⋂ l, V l
  let c := fun l (z : S × (Fin k → N)) => f l (M z.1,z.2)
  have hO : IsOpen O := hM.continuousOn.isOpen_inter_preimage hU (isOpen_iInter_of_finite hV)
  have hsub (l) : MapsTo (fun z : S × (Fin k → N) => (M z.1,z.2))
      (O ×ˢ univ) (V l ×ˢ univ) := fun _ hz => ⟨mem_iInter.mp hz.1.2 l,mem_univ _⟩
  have hc (l) : ContDiffOn ℝ ∞ (c l) (O ×ˢ univ) := (hf l).comp
    ((hM.comp contDiff_fst.contDiffOn (fun _ hz => hz.1.1)).prodMk contDiff_snd.contDiffOn) (hsub l)
  have hN : finrank ℝ N+(4*r+k)+4*r=finrank ℝ Z := by
    have hp := hdim (fun j => (Sum.inr j : I))
    change finrank ℝ N + finrank ℝ (I → ℝ) + finrank ℝ (FourCubicIndex r → ℝ) =
      finrank ℝ Z at hp
    simpa [I,FourCompletionSlots,FourCubicIndex,Module.finrank_pi] using hp
  refine ⟨O,c,hO,⟨h₀,mem_iInter.mpr hV₀⟩,inter_subset_left,hc,hN,?_⟩
  intro s hs C G hρ hG hR v hv hLI
  obtain ⟨l,hl⟩ := marked_graph_has_readout_pivot ρ G hρ v hv hLI
  let col := fun j => G (Pi.basisFun ℝ I (l j))
  have hker := original_section_common_zero piv D R T axes s C G hG hR
  obtain ⟨w,hw⟩ := hrec l (M s) (mem_iInter.mp hs.2 l) col (fun j => hρ _) (fun j => hker _)
  refine ⟨l,w,?_⟩
  change Sum.elim v (f l (M s,w)) ∈ sharedGrassmannFrameOpen ρ ∧ sharedGrassmannSection ρ (Sum.elim v (f l (M s,w)))=G
  rw [hw]
  refine ⟨hl,sharedGrassmannSection_recovers ρ _ G hρ ?_ hl⟩
  intro j
  cases j with
  | inl i => exact hv i
  | inr j => exact ⟨_,rfl⟩

end Original

end CriticalEmbedding.SignedPencils.P03
