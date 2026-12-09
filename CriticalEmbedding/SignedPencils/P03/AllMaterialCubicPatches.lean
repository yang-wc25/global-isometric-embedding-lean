import CriticalEmbedding.SignedPencils.P03.GlobalRawCubicIncidence
import CriticalEmbedding.SignedPencils.P03.FiniteCubicDirectionAtlas

/-!
# Cubic witnesses on the original family's immersed corank sheets

All four directions have a finite projective coordinate, chosen from
the same fixed basis. Matching their measured frames with the family
takes place before the material mark and the corank sheet are chosen.
The resulting original rotation therefore works for all of them.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set Filter Topology MeasureTheory SignedPencilScratch
open scoped ContDiff MeasureTheory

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

/-- A failing four-tuple on the measured material pencil lifts to an
original frame sample without changing its kernel graph, its mark or
any of its four projective directions. -/
theorem normalize_actual_material_bad_tuple
    (piv : Fin 4 → CubicWitnessPivot X ℝ) (s : M × V)
    (C : materialCubicHeld (T s) →ₗ[ℝ] E) (g : K →L[ℝ] H)
    (hM : Function.Injective (materialCubicForm (T s)))
    (hG : (originalGrassmannSection split coord g).range.map (materialCubicRow (T s))=C.ker)
    (P : Submodule ℝ X) (v : J → P) (hv : ∀ j, (v j : X)=β s j) (e b l : ℕ)
    (hl : finrank ℝ P ≤ l) (hgen : ∀ L : Finset J, L.card=b → span ℝ (v '' (L : Set J))=⊤)
    (hbudget : e+b ≤ (Finset.univ.filter (fun j => mask s j ≠ 0)).card+1)
    (herase : ∀ L : Finset J, L.card=e → (∀ j ∈ L, mask s j ≠ 0) →
      span ℝ (heldCubicSquare (materialCubicHeld (T s)) P v (mask s) '' (L : Set J))=⊤)
    (u : Fin 4 → X) (hp : ∀ i, (piv i).read (u i) ≠ 0)
    (hσ : ∀ i, Function.Surjective (intrinsicTerminalSchur (materialCubicHeld (T s)) P C (u i)))
    (hbad : qualifyingBadFourTuple (materialCubicHeld (T s)) C 96 (β s) (mask s) u) :
    ∃ z : AmbientRightFrameAxes piv 96, actualMaterialFrameCenter piv split coord T (s,z) C g ∧
      actualMaterialFrameFailure piv T β mask (s,z) C b e l ∧
      (fun i => realRowCoordinates X (originalRightFrameDirections piv z i))=normalizeCubicTuple piv u := by
  classical
  let W := materialCubicHeld (T s)
  let c := fun i => ((piv i).read (u i))⁻¹
  let w := fun i => (piv i).normalize (u i)
  have hc (i) : c i ≠ 0 := inv_ne_zero (hp i)
  have hnorm : qualifyingBadFourTuple W C 96 (β s) (mask s) w :=
    qualifyingBadFourTuple_smul W C _ _ u c hc hbad
  obtain ⟨⟨L,B,hL,hB⟩,hfail⟩ := hnorm
  choose t ht _ using fun i => (piv i).chart_unique (w i) ((piv i).normalize_read _ (hp i))
  let z : AmbientRightFrameAxes piv 96 := (fun i => realRowCoordinates _ (t i),fun i j => (B i j : X))
  have he (i) : originalRightFrameDirections piv z i = w i := by
    change (piv i).chart ((realRowCoordinates _).symm (realRowCoordinates _ (t i))) = _
    rw [LinearEquiv.symm_apply_apply,ht]
  have hdirs : originalRightFrameDirections piv z = w := funext he
  refine ⟨z,⟨hM,hG,?_,?_⟩,⟨?_,P,v,hv,hl,?_,hgen,hbudget,herase,?_⟩,?_⟩
  · rw [hdirs]
    exact ⟨B,fun _ _ => rfl⟩
  · simp only [Prod.snd,Prod.fst,he]
    exact hB
  · rw [hdirs]
    exact ⟨L,hL⟩
  · intro i
    change Function.Surjective (intrinsicTerminalSchur W P C (originalRightFrameDirections piv z i))
    rw [he]
    exact (intrinsicTerminalSchur_smul_onto W P C (u i) (hc i)).mpr (hσ i)
  · intro i
    simpa only [Prod.fst,Prod.snd,he] using hfail i
  · exact funext fun i => congrArg (realRowCoordinates X) (he i)

include pick in
/-- Almost every original parameter has a cubic-good point on every
full-dimensional immersed patch of every measured material pencil.
The actual material, residual, direction chart, test plane and affine
normalization may all be chosen after the original parameter. -/
theorem ae_original_parameter_all_material_cubic_patches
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
      ∀ (O : Set (RealChartSpace d)) (φ : RealChartSpace d → X) (ell : StrongDual ℝ X),
        IsOpen O → O.Nonempty → ContDiffOn ℝ ∞ φ O →
        (∀ z ∈ O, Function.Injective (fderiv ℝ φ z)) → (∀ z ∈ O, ell (φ z)=1) →
        (∀ z ∈ O, finrank ℝ (rightAt W C (φ z))=96) →
        (∀ z ∈ O, Function.Surjective (intrinsicTerminalSchur W P C (φ z))) →
        ∃ z ∈ O, ¬ allPairsCubicFailure W C (φ z) (β s) (mask s) := by
  classical
  let d := n-1-96*96
  let A := Fin 4 → Fin (finrank ℝ X)
  let pivot := fun (t : A) (i : Fin 4) => finiteCubicDirectionPivot (X := X) (t i)
  have hall := ae_all_iff.mpr fun t : A =>
    ae_all_marks_cubic_frame_incidence (E := E) (pivot t) pick split coord T β mask hn hZ hslots
      hlarge hmark hgraph U hU hT hβ hm Ω hΩ G hG hraw b e l hl
  filter_upwards [hall] with q hq
  intro a hΩ'
  dsimp only
  intro hs hM C hg P v hv hp hgen hbudget herase hsquare hsym J₀ R hsingle hdouble hrank hleft hright
    O φ ell ho hne hφ hi hel hlevel hσ
  let s := (a,(G (q,a)).2)
  let W := materialCubicHeld (T s)
  have hW : finrank ℝ W= n+(n-1) := (materialCubicRowEquiv (T s) hM).finrank_eq.symm.trans hZ
  have hw : finrank ℝ W=2*finrank ℝ X-1 := by omega
  obtain ⟨V',hV,⟨z,hz⟩,_,htuple⟩ := exists_open_independent_projective_direction_tuples W C hw
    hsquare hsym J₀ R hsingle hdouble hrank O ho hne φ hφ hi ell hel hlevel 4 hleft hright
  let F := fun y : Fin 4 → RealChartSpace d => fun i => φ (y i)
  have hf : ContDiffOn ℝ ∞ F V' := by
    apply contDiffOn_pi.mpr
    intro i
    exact hφ.comp (ContinuousLinearMap.proj i : (Fin 4 → RealChartSpace d) →L[ℝ] RealChartSpace d).contDiff.contDiffOn
      (fun y hy => (htuple y hy).1 i)
  have he (y : Fin 4 → RealChartSpace d) (hy : y ∈ V') (i) : ell (F y i)=1 := hel _ ((htuple y hy).1 i)
  have hneF (i) : F z i ≠ 0 := by
    intro h
    have h' := he z hz i
    rw [h,map_zero] at h'
    exact zero_ne_one h'
  choose t ht using fun i => exists_finiteCubicDirectionPivot (F z i) (hneF i)
  obtain ⟨V'',hv',hz',hsub,hpiv,hFn,hinj⟩ := normalizeCubicTuple_preserves_immersion V' hV F ell hf he
    (pivot t) z hz ht (htuple z hz).2.1
  obtain ⟨w,hw',havoid⟩ := hq t V'' (normalizeCubicTuple (pivot t) ∘ F) z hv' hz' hFn hinj
  have hwV := hsub hw'
  by_contra! hbad
  have hbad' : qualifyingBadFourTuple W C 96 (β s) (mask s) (F w) :=
    ⟨(htuple w hwV).2.2,fun i => hbad (w i) ((htuple w hwV).1 i)⟩
  obtain ⟨f,hc,hfail,heq⟩ := normalize_actual_material_bad_tuple split coord T β mask
    (pivot t) s C (G (q,a)).1 hM hg P v hv e b l hp hgen hbudget herase (F w) (hpiv w hw')
    (fun i => hσ (w i) ((htuple w hwV).1 i)) hbad'
  exact havoid (s,f) C hs hΩ' rfl hc hfail heq

end CriticalEmbedding.SignedPencils.P03
