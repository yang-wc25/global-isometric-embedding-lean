import CriticalEmbedding.SignedPencils.P03.MovingMaterialCubicAxes
import CriticalEmbedding.SignedPencils.P03.VariableCubicGrassmannAtlas

/-!
# Joint cubic incidence in an original moving material chart

The same material point supplies the represented held space, residual,
labels, square scores and mixed scores. The unmarked columns and the
four frames are reconstructed in the same measured graph. The resulting
images retain the material point, including its direction coordinates,
together with that original graph section.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter Topology SignedPencilScratch
open scoped ContDiff

section Collect

universe u v

variable {S : Type u} {Z : Type v} {X E J : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [Fintype J] {r k n h : ℕ}
    (piv : Fin 4 → CubicWitnessPivot X ℝ) (D : Fin 4 → Submodule ℝ X)
    (R : (i : Fin 4) → Basis (Fin r) ℝ (D i)) (pick : Fin 2 ↪ Fin r)
    (T : S → MaterialCubicOperator Z X) (axes : S → FourCubicAxes piv D)
    (β : S → J → X) (mask : S → J → ℝ)

local instance (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ
local instance (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (A : Submodule ℝ W) : AddCommGroup A :=
  Module.addCommMonoidToAddCommGroup ℝ

private abbrev Slots := FourCompletionSlots r k
private abbrev Rows (r h : ℕ) := FourFullLeftRowCoordinates r (fun _ => h-3*r)
private abbrev W (s : S) := materialCubicHeld (T s)
private abbrev dir (s : S) := movingCubicDirection piv D (axes s)
private abbrev right (s : S) := movingCubicRight piv D R (axes s)

private theorem original_row_combination {s : S}
    (hM : Function.Injective (materialCubicForm (T s))) (A : Fin 4 → Submodule ℝ (W T s))
    (B : (i : Fin 4) → Basis (Fin (h-3*r)) ℝ (A i)) (f : Fin 4 → S → Fin (h-3*r) → Z)
    (hB : ∀ i j, (B i j : W T s) = materialCubicRow (T s) (f i s j))
    (Q : Fin 4 → Fin r → W T s) (hQ : ∀ i l, Q i l ∈ A i) :
    ∃ x : Rows r h, ∀ i l, materialRowCombination f s x i l =
      (materialCubicRowEquiv (T s) hM).symm (Q i l) := by
  let q := fun i l => (⟨Q i l,hQ i l⟩ : A i)
  let x := fun i l => (B i).equivFun (q i l)
  refine ⟨x,?_⟩
  intro i l
  let e := materialCubicRowEquiv (T s) hM
  apply e.injective
  rw [e.apply_symm_apply]
  change materialCubicRow (T s) (∑ j, x i l j • f i s j) = (q i l : W T s)
  rw [map_sum]
  simp only [map_smul,← hB]
  have eq := congrArg (A i).subtype ((B i).sum_repr (q i l))
  simp only [map_sum,map_smul] at eq
  simpa only [x,Basis.equivFun_apply,Submodule.subtype_apply] using eq

private theorem row_combination_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : Fin 4 → A → Fin (h-3*r) → Z) (U : Set A)
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun s => f i s j) U) (i : Fin 4) (l : Fin r) :
    ContDiffOn ℝ ∞ (fun z : A × Rows r h => materialRowCombination f z.1 z.2 i l) (U ×ˢ univ) := by
  apply ContDiffOn.sum
  intro j _
  have hs : ContDiff ℝ ∞ (fun z : A × Rows r h => z.2 i l j) := by fun_prop
  exact hs.contDiffOn.smul ((hf i j).comp contDiff_fst.contDiffOn (fun _ hx => hx.1))

private theorem moving_rights_smooth (U : Set S) (haxes : ContDiffOn ℝ ∞ axes U) (i : Fin 4) (j : Fin r) :
    ContDiffOn ℝ ∞ (fun s => right piv D R axes s i j) U := by
  let e := (realRowCoordinates X).toContinuousLinearEquiv
  have hc := (e.symm.contDiff.comp (movingCubicRight_smooth piv D R i j)).comp_contDiffOn haxes
  convert hc using 1
  exact funext fun s => (e.symm_apply_apply _).symm

include pick in
/-- Every qualifying nearby residual in the same original measured
graph is covered, using its own moving held image and its true test
plane. The dimension bound charges the common slow and direction
variables only once. -/
theorem actual_moving_material_cubic_incidence
    (hn : finrank ℝ X=n) (hZ : finrank ℝ Z=n+h) (hslots : 4*r+k=n)
    (U : Set S) (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U) (haxes : ContDiffOn ℝ ∞ axes U)
    (hβ : ∀ j, ContDiffOn ℝ ∞ (fun s => β s j) U) (hm : ∀ j, ContDiffOn ℝ ∞ (fun s => mask s j) U)
    (ρ : Z →L[ℝ] (FourCompletionSlots r k → ℝ)) (s₀ : S) (h₀ : s₀ ∈ U)
    (C₀ : W T s₀ →ₗ[ℝ] E) (G₀ : (FourCompletionSlots r k → ℝ) →L[ℝ] Z)
    (hM₀ : Function.Injective (materialCubicForm (T s₀)))
    (hρ₀ : ∀ q, ρ (G₀ q)=q) (hG₀ : G₀.range.map (materialCubicRow (T s₀))=C₀.ker)
    (hR₀ : ∀ i, span ℝ (range (right piv D R axes s₀ i)) = rightAt (W T s₀) C₀ (dir piv D axes s₀ i))
    (hi₀ : LinearIndependent ℝ (fun j : FourCubicIndex r => ((W T s₀).subtype.flip (dir piv D axes s₀ j.1)).flip
      (right piv D R axes s₀ j.1 j.2))) (p e l : ℕ) :
    ∃ (V : Set S) (I : Type (max u v)) (_ : Countable I) (m : I → ℕ) (O : ∀ i, Set (RealChartSpace (m i)))
      (out : ∀ i, RealChartSpace (m i) → S × ((FourCompletionSlots r k → ℝ) →L[ℝ] Z)),
      IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧
      (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (out i) (O i) ∧
        m i+4*(h-(3*r+2*l))+4 ≤ finrank ℝ S+k*(h-4*r)+4*(r*(h-3*r))+4*(2*r*r)) ∧
      ∀ s ∈ V, ∀ (C : W T s →ₗ[ℝ] E) (G : (FourCompletionSlots r k → ℝ) →L[ℝ] Z),
        Function.Injective (materialCubicForm (T s)) → (∀ q, ρ (G q)=q) →
        G.range.map (materialCubicRow (T s))=C.ker →
        (∀ i, span ℝ (range (right piv D R axes s i))=rightAt (W T s) C (dir piv D axes s i)) →
        LinearIndependent ℝ (fun j : FourCubicIndex r => ((W T s).subtype.flip (dir piv D axes s j.1)).flip
          (right piv D R axes s j.1 j.2)) →
        ∀ L : (i : Fin 4) → Basis (Fin r) ℝ (leftAt (W T s) C (dir piv D axes s i)),
          LinearIndependent ℝ (fun j : FourCubicIndex r => (L j.1 j.2 : C.ker)) →
          ∀ (P : Submodule ℝ X) (v : J → P), (∀ j, (v j : X)=β s j) → finrank ℝ P ≤ l →
            (∀ i, Function.Surjective (intrinsicTerminalSchur (W T s) P C (dir piv D axes s i))) →
            (∀ A : Finset J, A.card=p → span ℝ (v '' (A : Set J))=⊤) →
            e+p ≤ (Finset.univ.filter (fun j => mask s j≠0)).card+1 →
            (∀ A : Finset J, A.card=e → (∀ j ∈ A, mask s j≠0) →
              span ℝ (heldCubicSquare (W T s) P v (mask s) '' (A : Set J))=⊤) →
            (∀ i, allPairsCubicFailure (W T s) C (dir piv D axes s i) (β s) (mask s)) →
            ∃ i, (s,G) ∈ out i '' O i := by
  classical
  let M := materialCommonMatrix piv D R T axes
  let N := (ρ.prod (M s₀)).ker
  let J₀ := FourCompletionSlots r k
  obtain ⟨U₁,f,h₁,hcenter₁,hsub₁,hf,hframe⟩ := moving_material_four_actual_frames piv D R T axes U hU hT haxes
    s₀ h₀ hM₀ C₀ hR₀ hi₀ hn hZ
  obtain ⟨U₂,comp,h₂,hcenter₂,hsub₂,hcomp,hN,hrec⟩ := moving_material_original_graph_completion piv D R T axes
    U hU hT haxes ρ s₀ h₀ C₀ G₀ hρ₀ hG₀ hR₀ hi₀
  let V := U₁ ∩ U₂
  let Base := S × (Fin k → N)
  let V' : Set Base := V ×ˢ univ
  let fee := 4*(h-(3*r+2*l))
  let F := fun i (z : Base) => f i z.1
  let T' := fun z : Base => T z.1
  let β' := fun z : Base => β z.1
  let mask' := fun z : Base => mask z.1
  let R' := fun z : Base => right piv D R axes z.1
  let project := fun (c : Fin k → J₀) (z : Base × Rows r h) =>
    (z.1.1,Sum.elim (fun j : FourCubicIndex r => materialRowCombination F z.1 z.2 j.1 j.2) (comp c z.1))
  have hV : IsOpen V := h₁.inter h₂
  have hsU : V ⊆ U := inter_subset_left.trans hsub₁
  have hmBase : MapsTo (Prod.fst : Base → S) V' U := fun _ hz => hsU hz.1
  have hT' : ContDiffOn ℝ ∞ T' V' := hT.comp contDiff_fst.contDiffOn hmBase
  have hβ' (j) : ContDiffOn ℝ ∞ (fun z : Base => β' z j) V' := (hβ j).comp contDiff_fst.contDiffOn hmBase
  have hm' (j) : ContDiffOn ℝ ∞ (fun z : Base => mask' z j) V' := (hm j).comp contDiff_fst.contDiffOn hmBase
  have hf' (i j) : ContDiffOn ℝ ∞ (fun z : Base => F i z j) V' :=
    (hf i j).comp contDiff_fst.contDiffOn (fun _ hz => hz.1.1)
  have hR' (i j) : ContDiffOn ℝ ∞ (fun z : Base => R' z i j) V' :=
    (moving_rights_smooth piv D R axes U haxes i j).comp contDiff_fst.contDiffOn hmBase
  have hp (c) : ContDiffOn ℝ ∞ (project c) (V' ×ˢ univ) := by
    apply contDiff_fst.fst.contDiffOn.prodMk
    apply contDiffOn_pi.mpr
    intro j
    cases j with
    | inl j => exact row_combination_smooth F V' hf' j.1 j.2
    | inr j => exact (contDiffOn_pi.mp (hcomp c) j).comp contDiff_fst.contDiffOn (fun _ hz => ⟨hz.1.1.2,mem_univ _⟩)
  choose I hI m O g hg hcov using fun c => moving_material_four_cubic_bad_row_charts
    T' β' mask' F R' pick V' (hV.prod isOpen_univ) hT' hβ' hm' hf' hR' fee p e (project c) (hp c)
  letI : ∀ c, Countable (I c) := hI
  let J' := (c : Fin k → J₀) × I c
  let O' := fun j : J' => O j.1 j.2 ∩ (fun t => (g j.1 j.2 t).2) ⁻¹' sharedGrassmannFrameOpen ρ
  let out := fun (j : J') t => ((g j.1 j.2 t).1,sharedGrassmannSection ρ (g j.1 j.2 t).2)
  have hdimN : finrank ℝ N=h-4*r := by
    change finrank ℝ N + (4*r+k) + 4*r = finrank ℝ Z at hN
    rw [hslots,hZ] at hN
    omega
  have hbase : finrank ℝ Base=finrank ℝ S+k*finrank ℝ N := by
    simp [Base,Module.finrank_prod,Module.finrank_pi_fintype]
  refine ⟨V,J',inferInstance,fun j => m j.1 j.2,O',out,hV,⟨hcenter₁,hcenter₂⟩,hsU,?_,?_⟩
  · intro j
    have hh := (hg j.1 j.2).2.1
    have hdim := (hg j.1 j.2).2.2
    have hO' : IsOpen (O' j) := hh.snd.continuousOn.isOpen_inter_preimage (hg j.1 j.2).1
      (sharedGrassmannFrameOpen_open ρ)
    refine ⟨hO',(hh.fst.mono inter_subset_left).prodMk ((sharedGrassmannSection_smooth ρ).comp
      (hh.snd.mono inter_subset_left) (fun _ h => h.2)),?_⟩
    simpa only [fee,hbase,hdimN,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_id] using hdim
  · intro s hs C G hM hρ hG hR hi L hL P v hv hpdim hσ hgen hbudget herase hbad
    let Wₛ := W T s
    let u := dir piv D axes s
    let b := right piv D R axes s
    let X₀ := (movingCommonReadings Wₛ piv D R (axes s)).ker
    let A := fun i => X₀ ⊓ (Wₛ.subtype.flip (u i)).ker
    let Q := fun (i : Fin 4) (l : Fin r) => ((L i l : C.ker) : Wₛ)
    let eZ := materialCubicRowEquiv (T s) hM
    obtain ⟨B,hB⟩ := hframe s hs.1 C hM hR hi
    obtain ⟨BR,hBR,hcommon,_,_⟩ := exists_variable_cubic_actual_spaces Wₛ P piv D R pick C (axes s) hR
    have hQ (i j) : Q i j ∈ A i := by
      refine ⟨?_,(L i j).property⟩
      change Q i j ∈ (movingCommonReadings Wₛ piv D R (axes s)).ker
      rw [hcommon]
      exact fourRightAnnihilator_contains_kernel Wₛ C u BR (L i j : C.ker).property
    obtain ⟨x,hx⟩ := original_row_combination T hM A B f hB Q hQ
    let w := fun j : FourCubicIndex r => eZ.symm (Q j.1 j.2)
    have hw (i) : w i ∈ G.range := by
      have hq : Q i.1 i.2 ∈ G.range.map (materialCubicRow (T s)) := by
        rw [hG]
        exact (L i.1 i.2 : C.ker).property
      obtain ⟨v,hv,he⟩ := hq
      have hval : v = w i := by apply eZ.injective; rw [eZ.apply_symm_apply]; exact he
      exact hval ▸ hv
    have hli : LinearIndependent ℝ w :=
      (hL.map' C.ker.subtype (LinearMap.ker_eq_bot.mpr C.ker.subtype_injective)).map'
        eZ.symm.toLinearMap (LinearMap.ker_eq_bot.mpr eZ.symm.injective)
    obtain ⟨c,y,hpiv,hread⟩ := hrec s hs.2 C G hρ hG hR w hw hli
    let z : Base × Rows r h := ((s,y),x)
    have hQ' (i a) : materialCubicRow (T s) (materialRowCombination f s x i a) = Q i a :=
      (congrArg eZ (hx i a)).trans (eZ.apply_symm_apply _)
    have hWₛ : finrank ℝ Wₛ=n+h := eZ.finrank_eq.symm.trans hZ
    have hfee : fee ≤ ∑ i, finrank ℝ (frozenCubicRows Wₛ P X₀ (u i) (b i ∘ pick)) := by
      have hr (i : Fin 4) : h-(3*r+2*l) ≤ finrank ℝ (frozenCubicRows Wₛ P X₀ (u i) (b i ∘ pick)) := by
        change _ ≤ finrank ℝ (frozenCubicRows Wₛ P (movingCommonReadings Wₛ piv D R (axes s)).ker (u i) (b i ∘ pick))
        rw [hcommon]
        have h₁ := fourPoint_frozen_dimension Wₛ C u BR P i (b i ∘ pick)
        omega
      simpa only [fee,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => hr i)
    have hel : eligibleMaterialCubicRows T' β' mask' F R' pick fee p e z := by
      refine ⟨P,v,X₀,u,B,hv,hB,?_,hgen,hbudget,herase,hfee⟩
      intro i
      have h₁ := restrictedCubicSchur_onto_of_intrinsic Wₛ P C (u i) (L i) (BR i) (hσ i)
      change Function.Surjective (restrictedCubicSchur Wₛ P
        (fun l => materialCubicRow (T s) (materialRowCombination f s x i l)) (b i))
      simpa only [hQ',hBR] using h₁
    have hfail (i) : span ℝ (range (movingMaterialCubicColumn T' β' mask' F R' pick z i)) ≠ ⊤ := by
      have heq : stressCubicColumn Wₛ P v (mask s) (fun j => (BR i (pick j) : X)) (Q i) =
          movingMaterialCubicColumn T' β' mask' F R' pick z i := by
        funext j l
        change mask s j * ((Q i l.2.1 : LinearMap.BilinForm ℝ X) (v j) (BR i (pick l.1)) *
          (Q i l.2.2 : LinearMap.BilinForm ℝ X) (v j) (v j)) = _
        rw [← hQ' i l.2.1,← hQ' i l.2.2,hBR,hv] <;> rfl
      rw [← heq]
      apply intrinsic_failure_implies_real_stressCubicColumn_bad Wₛ C (u i) P v (mask s) (L i) (fun j => BR i (pick j))
      simpa only [hv] using hbad i
    obtain ⟨j,t,ht,hout⟩ := hcov c z ⟨hs,mem_univ _⟩ hel hfail
    have cols : (project c z).2 = Sum.elim w (comp c (s,y)) := by
      funext i
      cases i with
      | inl j => exact hx j.1 j.2
      | inr j => rfl
    let idx : J' := ⟨c,j⟩
    refine ⟨idx,t,⟨ht,?_⟩,?_⟩
    · change (g c j t).2 ∈ sharedGrassmannFrameOpen ρ
      rwa [hout,cols]
    · change ((g c j t).1,sharedGrassmannSection ρ (g c j t).2)=(s,G)
      rw [hout,cols,hread] <;> rfl

end Collect

end CriticalEmbedding.SignedPencils.P03
