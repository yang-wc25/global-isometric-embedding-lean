import CriticalEmbedding.SignedPencils.P03.RawCubicDirectionFibers
import CriticalEmbedding.SignedPencils.P03.GlobalCubicFrameCover

/-!
# A common original rotation for every cubic frame and material point

Take the countable cover in a single ambient space of material points,
directions and original ordered right columns. Each chart still outputs
its own actual material mark and second reading. Only after collecting
all the chart sources do we match those outputs to the original
rotation and recover the direction fiber.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter Topology MeasureTheory SignedPencilScratch
open scoped ContDiff MeasureTheory

section Product

variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [TopologicalSpace A] {r : ℕ} (piv : Fin 4 → CubicWitnessPivot X ℝ)
    (D : Fin 4 → Submodule ℝ X) (b : (i : Fin 4) → Basis (Fin r) ℝ (D i))

/-- The local frame chart for the four planes also covers nearby moving
material points. All four base directions are represented exactly. -/
theorem material_four_right_frame_neighborhood (a : A)
    (t : (i : Fin 4) → RealRowCoordinates (piv i).read.ker)
    (N : Set (A × FourCubicAxes piv D)) (hN : IsOpen N) (h₀ : (a,t,0) ∈ N) :
    ∃ O : Set (A × AmbientRightFrameAxes piv r), IsOpen O ∧
      (a,t,fun i j => (b i j : X)) ∈ O ∧ ∀ z ∈ O, ∃ s : FourCubicAxes piv D, (z.1,s) ∈ N ∧
        (∀ i, movingCubicDirection piv D s i = originalRightFrameDirections piv z.2 i) ∧
        (∀ i, span ℝ (range (movingCubicRight piv D b s i)) = span ℝ (range (z.2.2 i))) := by
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp (hN.mem_nhds h₀)
  obtain ⟨U',hu,ho,ha⟩ := mem_nhds_iff.mp hU
  obtain ⟨V',hv,hv',ht⟩ := mem_nhds_iff.mp hV
  obtain ⟨O,hO,hc,hrep⟩ := lift_four_right_frame_neighborhood piv D b t V' hv' ht
  refine ⟨U' ×ˢ O,ho.prod hO,⟨ha,hc⟩,?_⟩
  intro z hz
  obtain ⟨s,hs,he,hb⟩ := hrep _ hz.2
  exact ⟨s,hsub ⟨hu hz.1,hv hs⟩,he,hb⟩

end Product

section Assemble

universe u v w uZ

variable {M : Type u} {V : Type v} {X : Type w} {Z : Type uZ} {K H E J : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup E] [Module ℝ E] [Fintype J] {n k p : ℕ}
    (piv : Fin 4 → CubicWitnessPivot X ℝ) (pick : Fin 2 ↪ Fin 96)
    (split : (K × H) ≃L[ℝ] Z) (coord : (FourCompletionSlots 96 k → ℝ) ≃L[ℝ] K)
    (T : M × V → MaterialCubicOperator Z X) (β : M × V → J → X) (mask : M × V → J → ℝ)

private local instance grciSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

abbrev AmbientMaterialCubicFrames (M V : Type*) := (M × V) × AmbientRightFrameAxes piv 96

/-- The actual source test uses bases of the right kernels of the
same residual as the measured graph. This describes centers without
selecting the complement for any other center. -/
def actualMaterialFrameCenter (z : AmbientMaterialCubicFrames piv M V)
    (C : materialCubicHeld (T z.1) →ₗ[ℝ] E) (g : K →L[ℝ] H) : Prop :=
  let W := materialCubicHeld (T z.1)
  let u := originalRightFrameDirections piv z.2
  Function.Injective (materialCubicForm (T z.1)) ∧
    (originalGrassmannSection split coord g).range.map (materialCubicRow (T z.1))=C.ker ∧
    (∃ B : (i : Fin 4) → Basis (Fin 96) ℝ (rightAt W C (u i)), ∀ i j, z.2.2 i j = (B i j : X)) ∧
    LinearIndependent ℝ (fun j : FourCubicIndex 96 => (W.subtype.flip (u j.1)).flip (z.2.2 j.1 j.2))

/-- The remaining cubic conditions use that same held space, residual,
test plane and labels. -/
def actualMaterialFrameFailure (z : AmbientMaterialCubicFrames piv M V)
    (C : materialCubicHeld (T z.1) →ₗ[ℝ] E) (p₀ e l : ℕ) : Prop :=
  let W := materialCubicHeld (T z.1)
  let u := originalRightFrameDirections piv z.2
  (∃ L : (i : Fin 4) → Basis (Fin 96) ℝ (leftAt W C (u i)),
      LinearIndependent ℝ (fun j : FourCubicIndex 96 => (L j.1 j.2 : C.ker))) ∧
    ∃ (P : Submodule ℝ X) (v : J → P), (∀ j, (v j : X)=β z.1 j) ∧ finrank ℝ P ≤ l ∧
      (∀ i, Function.Surjective (intrinsicTerminalSchur W P C (u i))) ∧
      (∀ A : Finset J, A.card=p₀ → span ℝ (v '' (A : Set J))=⊤) ∧
      e+p₀ ≤ (Finset.univ.filter (fun j => mask z.1 j ≠ 0)).card+1 ∧
      (∀ A : Finset J, A.card=e → (∀ j ∈ A, mask z.1 j ≠ 0) →
        span ℝ (heldCubicSquare W P v (mask z.1) '' (A : Set J))=⊤) ∧
      ∀ i, allPairsCubicFailure W C (u i) (β z.1) (mask z.1)

private theorem full_columns_span (R : Submodule ℝ X) (B : Basis (Fin 96) ℝ R) :
    span ℝ (range (fun j => (B j : X))) = R := by
  change span ℝ (range (R.subtype ∘ B))=R
  rw [range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top,Submodule.range_subtype]

private theorem absolute_chart_budget {m n k b v l : ℕ} (hn : 100000 ≤ n) (hslots : 4*96+k=n)
    (hmark : b ≤ n+1+n/20) (hp : l ≤ n/20)
    (h : m+4*((n-1)-(3*96+2*l))+4 ≤
      b+v+(4*(n-1)+4*96*(n-96))+k*((n-1)-4*96)+4*(96*((n-1)-3*96))+4*(2*96*96)) :
    m < n*(n-1)+v+4*(n-1-96*96) := by
  have hs : n-96=k+3*96 := by omega
  have ht : n-1-3*96=(n-1-4*96)+96 := by omega
  have ha : (n-1-4*96)+4*96=n-1 := by omega
  have he : 4*96*(n-96)+k*(n-1-4*96)+4*(96*(n-1-3*96))=n*(n-1) := by
    calc
      _ = (4*96+k)*((n-1-4*96)+4*96) := by rw [hs,ht]; ring
      _ = _ := by rw [hslots,ha]
  omega

include pick in
private theorem measured_frame_neighborhood_charts
    (hn : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hslots : 4*96+k=n) (hlarge : 100000≤n)
    (hmark : finrank ℝ M ≤ n+1+n/20) (hgraph : finrank ℝ (K →L[ℝ] H)=n*(n-1))
    (U : Set (M × V)) (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U)
    (hβ : ∀ j, ContDiffOn ℝ ∞ (fun s => β s j) U) (hm : ∀ j, ContDiffOn ℝ ∞ (fun s => mask s j) U)
    (p₀ e l : ℕ) (hl : l ≤ n/20) (z : AmbientMaterialCubicFrames piv M V) (hz : z.1 ∈ U)
    (C₀ : materialCubicHeld (T z.1) →ₗ[ℝ] E) (g₀ : K →L[ℝ] H)
    (hcenter : actualMaterialFrameCenter piv split coord T z C₀ g₀) :
    ∃ (N : Set (AmbientMaterialCubicFrames piv M V)) (I : Type (max u v uZ)) (_ : Countable I) (m : I → ℕ)
      (O : ∀ i, Set (RealChartSpace (m i))) (mark : ∀ i, RealChartSpace (m i) → M)
      (read : ∀ i, RealChartSpace (m i) → (K →L[ℝ] H) × V)
      (dir : ∀ i, RealChartSpace (m i) → Fin 4 → RealRowCoordinates X),
      IsOpen N ∧ z ∈ N ∧ (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (mark i) (O i) ∧
          ContDiffOn ℝ ∞ (read i) (O i) ∧ ContDiffOn ℝ ∞ (dir i) (O i) ∧
          m i < finrank ℝ ((K →L[ℝ] H) × V)+4*(n-1-96*96)) ∧
      ∀ y ∈ N, ∀ (C : materialCubicHeld (T y.1) →ₗ[ℝ] E) (g : K →L[ℝ] H),
        actualMaterialFrameCenter piv split coord T y C g →
        actualMaterialFrameFailure piv T β mask y C p₀ e l →
        ∃ i t, t ∈ O i ∧ mark i t=y.1.1 ∧ read i t=(g,y.1.2) ∧
          dir i t=fun j => realRowCoordinates X (originalRightFrameDirections piv y.2 j) := by
  classical
  obtain ⟨hM,hG,⟨B,hB⟩,hi⟩ := hcenter
  let D := fun i => rightAt (materialCubicHeld (T z.1)) C₀ (originalRightFrameDirections piv z.2 i)
  let S := (M × V) × FourCubicAxes piv D
  let s₀ : S := (z.1,z.2.1,0)
  let T' := fun s : S => T s.1
  let β' := fun s : S => β s.1
  let msk := fun s : S => mask s.1
  have hx (i j) : movingCubicRight piv D B s₀.2 i j=z.2.2 i j := by
    rw [hB]
    exact movingCubicRight_zero piv D B i j
  have hright (i) : span ℝ (range (movingCubicRight piv D B s₀.2 i))=D i := by
    rw [funext (hx i),funext (hB i)]
    exact full_columns_span _ _
  have hread : LinearIndependent ℝ (fun j : FourCubicIndex 96 =>
      ((materialCubicHeld (T z.1)).subtype.flip (movingCubicDirection piv D s₀.2 j.1)).flip
      (movingCubicRight piv D B s₀.2 j.1 j.2)) := by
    have hu₀ (i : Fin 4) : movingCubicDirection piv D s₀.2 i = originalRightFrameDirections piv z.2 i := rfl
    simpa only [hu₀,hx] using hi
  have hf : MapsTo (Prod.fst : S → M × V) (U ×ˢ univ) U := fun _ h => h.1
  obtain ⟨N,I,hI,m,O,f,hN,hs,_,hd,hcov⟩ := actual_moving_material_cubic_incidence piv D B pick T' Prod.snd
    β' msk hn hZ hslots (U ×ˢ univ) (hU.prod isOpen_univ) (hT.comp contDiff_fst.contDiffOn hf)
    contDiff_snd.contDiffOn (fun j => (hβ j).comp contDiff_fst.contDiffOn hf)
    (fun j => (hm j).comp contDiff_fst.contDiffOn hf) (originalGrassmannProjection split coord)
    s₀ ⟨hz,mem_univ _⟩ C₀ (originalGrassmannSection split coord g₀) hM
    (originalGrassmannSection_projection split coord g₀) hG hright hread p₀ e l
  obtain ⟨V',hV',hz₀,hVcov⟩ := material_four_right_frame_neighborhood piv D B z.1 z.2.1 N hN hs
  let mark := fun i t => (f i t).1.1.1
  let read := fun i t => (originalGrassmannReadout split coord (f i t).2,(f i t).1.1.2)
  let dirs := fun i t j => realRowCoordinates X (movingCubicDirection piv D (f i t).1.2 j)
  have hdim : finrank ℝ S=finrank ℝ M+finrank ℝ V+(4*(n-1)+4*96*(n-96)) := by
    change finrank ℝ ((M × V) × FourCubicAxes piv D)=_
    rw [Module.finrank_prod,Module.finrank_prod,fourCubicAxes_dimension piv D B hn]
  refine ⟨V',I,hI,m,O,mark,read,dirs,hV',?_,?_,?_⟩
  · have he : (z.1,z.2.1,fun i j => (B i j : X))=z := by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · exact funext fun i => (funext (hB i)).symm
    exact he ▸ hz₀
  · intro i
    have h := (hd i).2.2
    rw [hdim] at h
    refine ⟨(hd i).1,(hd i).2.1.fst.fst.fst,
      ((originalGrassmannReadout_smooth split coord).comp_contDiffOn (hd i).2.1.snd).prodMk (hd i).2.1.fst.fst.snd,
      contDiffOn_pi.mpr (fun j => (movingCubicDirection_smooth piv D j).comp_contDiffOn (hd i).2.1.fst.snd),?_⟩
    rw [Module.finrank_prod,hgraph]
    exact absolute_chart_budget hlarge hslots hmark hl h
  · intro y hy C g hcen hfail
    obtain ⟨hM,hG,⟨B',hB'⟩,hi⟩ := hcen
    obtain ⟨hL,P,v,hv,hpdim,hσ,hgen,hbudget,herase,hbad⟩ := hfail
    obtain ⟨s,hs,hu,hb⟩ := hVcov y hy
    have hr (i) : span ℝ (range (movingCubicRight piv D B s i))=
        rightAt (materialCubicHeld (T y.1)) C (movingCubicDirection piv D s i) := by
      rw [hu,hb,funext (hB' i)]
      exact full_columns_span _ _
    have hi' := independent_readings_of_equal_spans
      (fun i => ((materialCubicHeld (T y.1)).subtype.flip (originalRightFrameDirections piv y.2 i)).flip)
      y.2.2 (movingCubicRight piv D B s) (fun i => (hb i).symm) hi
    have hdirs : movingCubicDirection piv D s = originalRightFrameDirections piv y.2 := funext hu
    let hasLeftBasis (u : Fin 4 → X) : Prop :=
      ∃ L : (i : Fin 4) → Basis (Fin 96) ℝ (leftAt (materialCubicHeld (T y.1)) C (u i)),
        LinearIndependent ℝ (fun j : FourCubicIndex 96 => (L j.1 j.2 : C.ker))
    have hleft : hasLeftBasis (movingCubicDirection piv D s) := (congrArg hasLeftBasis hdirs).mpr hL
    have hschur (i : Fin 4) : Function.Surjective
        (intrinsicTerminalSchur (materialCubicHeld (T y.1)) P C (movingCubicDirection piv D s i)) :=
      (congrArg (fun x : X => Function.Surjective (intrinsicTerminalSchur (materialCubicHeld (T y.1)) P C x))
        (hu i)).mpr (hσ i)
    obtain ⟨L,hL'⟩ := hleft
    obtain ⟨i,t,ht,he⟩ := hcov (y.1,s) hs C (originalGrassmannSection split coord g)
      hM (originalGrassmannSection_projection split coord g) hG hr (by simpa only [hu] using hi') L hL'
      P v hv hpdim hschur hgen hbudget herase (by simpa only [hu] using hbad)
    exact ⟨i,t,ht,congrArg (fun t => t.1.1.1) he,
      by simp only [read,he,originalGrassmannSection_readout],
      by simp only [dirs,he,hu]⟩

include pick in
/-- A common original rotation avoids all qualifying four-point
failures on every immersed direction patch, for every measured
material mark. The countable choice of neighborhoods is independent
of the rotation, the residual, and the patch. -/
theorem ae_all_marks_cubic_frame_incidence
    (hn : finrank ℝ X=n) (hZ : finrank ℝ Z=n+(n-1)) (hslots : 4*96+k=n) (hlarge : 100000≤n)
    (hmark : finrank ℝ M ≤ n+1+n/20) (hgraph : finrank ℝ (K →L[ℝ] H)=n*(n-1))
    (U : Set (M × V)) (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U)
    (hβ : ∀ j, ContDiffOn ℝ ∞ (fun s => β s j) U) (hm : ∀ j, ContDiffOn ℝ ∞ (fun s => mask s j) U)
    (Ω : Set (RealChartSpace p × M)) (hΩ : IsOpen Ω)
    (F : RealChartSpace p × M → (K →L[ℝ] H) × V) (hF : ContDiffOn ℝ ∞ F Ω)
    (hraw : ∀ z ∈ Ω, Function.Surjective (fderiv ℝ (fun q => F (q,z.2)) z.1))
    (p₀ e l : ℕ) (hl : l ≤ n/20) :
    let d := n-1-96*96
    ∀ᵐ q : RealChartSpace p, ∀ (O : Set (Fin 4 → RealChartSpace d))
      (φ : (Fin 4 → RealChartSpace d) → Fin 4 → RealRowCoordinates X) (z : Fin 4 → RealChartSpace d),
      IsOpen O → z ∈ O → ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
      ∃ w ∈ O, ∀ (y : AmbientMaterialCubicFrames piv M V) (C : materialCubicHeld (T y.1) →ₗ[ℝ] E),
        y.1 ∈ U → (q,y.1.1) ∈ Ω → (F (q,y.1.1)).2=y.1.2 →
        actualMaterialFrameCenter piv split coord T y C (F (q,y.1.1)).1 →
        actualMaterialFrameFailure piv T β mask y C p₀ e l →
          (fun j => realRowCoordinates X (originalRightFrameDirections piv y.2 j)) ≠ φ w := by
  classical
  let A : Set (AmbientMaterialCubicFrames piv M V) := {z | z.1 ∈ U ∧
    ∃ (C : materialCubicHeld (T z.1) →ₗ[ℝ] E) (g : K →L[ℝ] H), actualMaterialFrameCenter piv split coord T z C g}
  choose C g hs using fun a : A => a.property.2
  choose N I hI m O mark read dir hN h₀ hd hcov using fun a : A =>
    measured_frame_neighborhood_charts piv pick split coord T β mask hn hZ hslots hlarge hmark hgraph U hU
      hT hβ hm p₀ e l hl a.val a.property.1 (C a) (g a) (hs a)
  obtain ⟨S,hS,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable N hN
  letI : Countable S := hS.to_subtype
  letI : ∀ a : A, Countable (I a) := hI
  let I' : Type (max u v w uZ) := (a : S) × I a.val
  let m' := fun q : I' => m q.1.val q.2
  let O' := fun q : I' => O q.1.val q.2
  let mark' := fun q : I' => mark q.1.val q.2
  let read' := fun q : I' => read q.1.val q.2
  let dir' := fun q : I' => dir q.1.val q.2
  have h := ae_raw_cubic_fibers_same_mark Ω hΩ F hF hraw m' O' mark' read' dir'
    (fun q => (hd q.1.val q.2).2.2.2.2) (fun q => (hd q.1.val q.2).1)
    (fun q => (hd q.1.val q.2).2.1) (fun q => (hd q.1.val q.2).2.2.1)
    (fun q => (hd q.1.val q.2).2.2.2.1)
  filter_upwards [h] with q hq
  intro O₁ φ z hO hz hφ hi
  obtain ⟨w,hw,hmiss⟩ := hq O₁ φ z hO hz hφ hi
  refine ⟨w,hw,?_⟩
  intro y C' hy hΩ' hsecond hcenter hfail
  let a : A := ⟨y,hy,C',(F (q,y.1.1)).1,hcenter⟩
  have hyN : y ∈ ⋃ a ∈ S, N a := by
    rw [hunion]
    exact mem_iUnion.mpr ⟨a,h₀ a⟩
  obtain ⟨a',ha'⟩ := mem_iUnion.mp hyN
  obtain ⟨ha,hy'⟩ := mem_iUnion.mp ha'
  obtain ⟨i,t,ht,hmark',hread,hdir⟩ := hcov a' y hy' C' (F (q,y.1.1)).1 hcenter hfail
  let j : I' := ⟨⟨a',ha⟩,i⟩
  intro heq
  apply hmiss j t ht
  · change (q,mark a' i t) ∈ Ω
    rwa [hmark']
  · change F (q,mark a' i t)=read a' i t
    rw [hmark',hread]
    exact Prod.ext rfl hsecond
  · exact hdir.trans heq

end Assemble

end CriticalEmbedding.SignedPencils.P03
