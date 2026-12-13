import CriticalEmbedding.Coefficients.NativeCubicGroupPersistence

/-! Persistence of columns on constant-rank neighborhoods and their common open window. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

section Right
variable {X H T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A complete frame for the moving right kernel is obtained by applying
the rank-chart graph to a basis at the given center. -/
private theorem continue_right_kernel_frame (A : T → X →L[ℝ] H) (U : Set T) (opened : IsOpen U)
    (z : T) (hz : z∈U) (sm : ContDiffOn ℝ ∞ A U) (rank : ∀ w∈U,finrank ℝ (A w).ker=finrank ℝ (A z).ker) :
    let κ := Fin (finrank ℝ (A z).ker)
    ∃ (V : Set T) (v : T → κ → X),IsOpen V ∧ z∈V ∧ V⊆U ∧
      (∀ i,ContDiffOn ℝ ∞ (fun w => v w i) V) ∧
      ∀ w∈V,∃ frame : Module.Basis κ ℝ (A w).ker,∀ i,(frame i : X)=v w i := by
  classical
  intro κ
  let B := A z
  let b := finBasis ℝ B.ker
  let v (w : T) (i : κ) := rankQKernelGraph B (A w) (b i)
  have piv : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let O := U∩{w | (rankQBlockA B (A w)).IsInvertible}
  have oO : IsOpen O := sm.continuousOn.isOpen_inter_preimage opened
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (rankQBlockA_contDiff B).continuous)
  have hO : z∈O := ⟨hz,piv⟩
  have sv (i : κ) : ContDiffOn ℝ ∞ (fun w => v w i) O := by
    intro w hw
    have pivot : (rankQBlockA B (A w)).IsInvertible := hw.2
    have hi := pivot.contDiffAt_map_inverse.comp (A w) (rankQBlockA_contDiff B).contDiffAt
    have hg : ContDiffAt ℝ ∞ (rankQKernelGraph B) (A w) :=
      contDiffAt_const.sub (contDiffAt_const.clm_comp
        (hi.clm_comp (rankQBlockN_contDiff B).contDiffAt))
    exact ((hg.clm_apply (contDiffAt_const (c:=b i))).comp w
      (sm.contDiffAt (opened.mem_nhds hw.1))).contDiffWithinAt
  have initial : v z=(fun i => (b i : X)) :=
    funext (fun i => (kernelGraph_continues_on_equal_rank B (b i)).1)
  have start : LinearIndependent ℝ (v z) := by
    rw [initial]
    exact b.linearIndependent.map' B.ker.subtype (LinearMap.ker_eq_bot.mpr B.ker.subtype_injective)
  have cont : ContinuousOn v O := continuousOn_pi.mpr (fun i => (sv i).continuousOn)
  let V := O∩v ⁻¹' {v' | LinearIndependent ℝ v'}
  refine ⟨V,v,cont.isOpen_inter_preimage oO isOpen_setOfPred_linearIndependent,⟨hO,start⟩,
    (fun _ h => h.1.1),fun i => (sv i).mono inter_subset_left,?_⟩
  intro w hw
  have same := rank w hw.1.1
  have zero := schur_zero_of_same_kernel_finrank B (A w) hw.1.2 same
  have mem (i : κ) : v w i∈(A w).ker := by
    apply (rankQKernelGraph_mem_ker_iff B (A w) hw.1.2 (b i)).mpr
    simp only [zero,ContinuousLinearMap.zero_apply]
  let columns (i : κ) : (A w).ker := ⟨v w i,mem i⟩
  have li : LinearIndependent ℝ columns := LinearIndependent.of_comp (A w).ker.subtype hw.2
  have dim : Fintype.card κ=finrank ℝ (A w).ker := (Fintype.card_fin _).trans same.symm
  let frame := Module.Basis.mk li (li.span_eq_top_of_card_eq_finrank' dim).ge
  exact ⟨frame,fun i => by simp [frame,columns]⟩

end Right

section ColumnFrames

/-- Persist a spanning table while continuing a basis of the actual right kernel. -/
theorem schur_columns_near
    {Z X H K «ι» J : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [Fintype «ι»]
    (op : Z → X →L[ℝ] H) (U : Set Z) (oU : IsOpen U) (z : Z) (hz : z∈U)
    (sop : ContDiffOn ℝ ∞ op U) (rank : ∀ w∈U,finrank ℝ (op w).ker=finrank ℝ (op z).ker)
    (axisOp : Z → J → X →L[ℝ] H) (sa : ∀ h,ContDiffOn ℝ ∞ (fun w => axisOp w h) U)
    (left : Z → «ι» → K) (sl : ∀ i,ContDiffOn ℝ ∞ (fun w => left w i) U)
    (pairing : H →L[ℝ] K →L[ℝ] ℝ)
    (central : ∀ r : Module.Basis (Fin (finrank ℝ (op z).ker)) ℝ (op z).ker,
      Submodule.span ℝ (Set.range (fun h i k => pairing (axisOp z h (r k : X)) (left z i)))=⊤) :
    ∃ O : Set Z,IsOpen O ∧ z∈O ∧ O⊆U ∧
      ∀ w∈O,∃ r : Module.Basis (Fin (finrank ℝ (op z).ker)) ℝ (op w).ker,
        Submodule.span ℝ (Set.range (fun h i k => pairing (axisOp w h (r k : X)) (left w i)))=⊤ := by
  let κ := Fin (finrank ℝ (op z).ker)
  obtain ⟨V,v,oV,here,sub,sv,bases⟩ := continue_right_kernel_frame op U oU z hz sop rank
  let table (w : Z) (h : J) (i : «ι») (k : κ) := pairing (axisOp w h (v w k)) (left w i)
  have ct (h : J) : ContinuousOn (fun w => table w h) V := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro k
    exact ((pairing.contDiff.comp_contDiffOn (((sa h).mono sub).clm_apply (sv k))).clm_apply
      ((sl i).mono sub)).continuousOn
  have actual (w : Z) (hw : w∈V) :
      ∃ r : Module.Basis κ ℝ (op w).ker,
        table w=(fun h i k => pairing (axisOp w h (r k : X)) (left w i)) := by
    obtain ⟨r,hr⟩ := bases w hw
    refine ⟨r,?_⟩
    funext h i k
    exact congrArg (fun x => pairing (axisOp w h x) (left w i)) (hr k).symm
  have full : Submodule.span ℝ (Set.range (table z))=⊤ := by
    obtain ⟨r,eq⟩ := actual z here
    rw [eq]
    exact central r
  obtain ⟨O,oO,mem,inside,persists⟩ := spanning_columns_neighborhood z V oV here table ct full
  refine ⟨O,oO,mem,inside.trans sub,?_⟩
  intro w hw
  obtain ⟨r,eq⟩ := actual w (inside hw)
  refine ⟨r,?_⟩
  rw [← eq]
  exact persists w hw

end ColumnFrames

/-- Intersect the projective and registered windows for all groups,
using the common source proof at the chosen point. -/
theorem simultaneous_schur_windows {Z J : Type*} [TopologicalSpace Z] [Finite J]
    (U : Set Z) (op : IsOpen U) (c : Z) (hc : c ∈ U)
    (source : Z → Prop) (admitted : ∀ w ∈ U, source w)
    (A B : ∀ w, source w → J → Prop)
    (first : ∀ j, ∃ V : Set Z, IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ ∀ w ∈ V, ∃ h : source w, A w h j)
    (second : ∀ j, ∃ V : Set Z, IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ ∀ w ∈ V, ∃ h : source w, B w h j) :
    ∃ O : Set Z, IsOpen O ∧ c ∈ O ∧ O ⊆ U ∧ ∀ w ∈ O, ∃ h : source w, ∀ j, A w h j ∧ B w h j := by
  choose V oV cV _subV epiV using first
  choose W oW cW _subW epiW using second
  let O := U ∩ ⋂ j, V j ∩ W j
  refine ⟨O,op.inter (isOpen_iInter_of_finite (fun j => (oV j).inter (oW j))),
    ⟨hc,mem_iInter.mpr (fun j => ⟨cV j,cW j⟩)⟩,inter_subset_left,?_⟩
  intro w hw
  refine ⟨admitted w hw.1,?_⟩
  intro j
  obtain ⟨hv,hw'⟩ := mem_iInter.mp hw.2 j
  exact ⟨(epiV j w hv).choose_spec,(epiW j w hw').choose_spec⟩

-- Move a single matrix entry before specializing to the material chart.
/-- Transport the open window without unfolding its pointwise witnesses. -/
theorem schurWindow_map {Z : Type*} [TopologicalSpace Z] {z : Z} {U : Set Z}
    {Witness : Z → Type*} {Admits : ∀ w,Witness w → Prop}
    (window : ∃ O : Set Z,IsOpen O ∧ z∈O ∧ O⊆U ∧ ∀ w∈O,∃ r : Witness w,Admits w r)
    (outcome : Z → Prop) (pass : ∀ w∈U,∀ r : Witness w,Admits w r → outcome w) :
    ∃ O : Set Z,IsOpen O ∧ z∈O ∧ O⊆U ∧ ∀ w∈O,outcome w := by
  obtain ⟨O,oO,here,sub,persist⟩ := window
  refine ⟨O,oO,here,sub,?_⟩
  intro w hw
  obtain ⟨r,hr⟩ := persist w hw
  exact pass w (sub hw) r hr

theorem schurAxisSmooth {Z₁ Z₂ X Y K : Type*}
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {O : Set (Z₁ × Z₂)} (A : (Z₁ × Z₂) → X →L[ℝ] X →L[ℝ] Y) (sm : ContDiffOn ℝ ∞ A O)
    {U : Set ((Z₁ × Z₂) × K)} (inside : ∀ w ∈ U, (w.1.1,w.1.2) ∈ O)
    {u : (Z₁ × Z₂) × K → X} (su : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (fun w => A (w.1.1,w.1.2) (u w)) U :=
  (sm.comp contDiffOn_fst inside).clm_apply su

#print axioms schur_columns_near
#print axioms simultaneous_schur_windows
#print axioms schurWindow_map
#print axioms schurAxisSmooth

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
