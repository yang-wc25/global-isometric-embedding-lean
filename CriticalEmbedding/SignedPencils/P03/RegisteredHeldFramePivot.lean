import CriticalEmbedding.SignedPencils.P03.OriginalEnergyMaterialAtlas
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth continuation of the registered held frame

A fixed left coordinate for the center frame augments the held matrix to
an invertible square operator. Inverting this operator gives a frame for
the full measured kernel. The construction agrees exactly with the
reference frame wherever its columns already lie in the measured kernel.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule
open scoped ContDiff

section Pivot

set_option backward.isDefEq.respectTransparency false

variable {S Z F X : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The two invertibilities distinguish the complete held kernel and the
chosen reference frame inside that kernel. -/
def heldFramePivot (L : S →L[ℝ] Z) (B : S →L[ℝ] F) (J : Z →L[ℝ] S) : Prop :=
  (L.prod B).IsInvertible ∧ (L.comp J).IsInvertible

def registeredHeldFrame (L : S →L[ℝ] Z) (B : S →L[ℝ] F) (J : Z →L[ℝ] S) : Z →L[ℝ] S :=
  (L.prod B).inverse.comp ((ContinuousLinearMap.inl ℝ Z F).comp (L.comp J))

private theorem heldFramePivot_coordinates (L : S →L[ℝ] Z) (B : S →L[ℝ] F)
    (J : Z →L[ℝ] S) (h : heldFramePivot L B J) (v : Z) :
    (L.prod B) (registeredHeldFrame L B J v) = (L (J v),0) := by
  exact h.1.self_apply_inverse (L (J v),0)

theorem registeredHeldFrame_range_inj (L : S →L[ℝ] Z) (B : S →L[ℝ] F) (J : Z →L[ℝ] S)
    (h : heldFramePivot L B J) :
    (registeredHeldFrame L B J).range=B.ker ∧ Function.Injective (registeredHeldFrame L B J) := by
  obtain ⟨e,he⟩ := h.1
  obtain ⟨g,hg⟩ := h.2
  have hA : Function.Injective (L.prod B) := by rw [← he]; exact e.injective
  have hG : Function.Bijective (L.comp J) := by rw [← hg]; exact g.bijective
  have hc := heldFramePivot_coordinates L B J h
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    exact congrArg Prod.snd (hc v)
  · intro w hw
    obtain ⟨v,hv⟩ := hG.2 (L w)
    refine ⟨v,hA ?_⟩
    have hw₀ : B w = 0 := hw
    exact (hc v).trans (Prod.ext hv hw₀.symm)
  · intro v w hvw
    apply hG.1
    exact congrArg Prod.fst ((hc v).symm.trans ((congrArg (L.prod B) hvw).trans (hc w)))

theorem registeredHeldFrame_eq_reference (L : S →L[ℝ] Z) (B : S →L[ℝ] F) (J : Z →L[ℝ] S)
    (h : heldFramePivot L B J) (hJ : J.range≤B.ker) : registeredHeldFrame L B J=J := by
  obtain ⟨e,he⟩ := h.1
  have hA : Function.Injective (L.prod B) := by rw [← he]; exact e.injective
  ext v : 1
  apply hA
  rw [heldFramePivot_coordinates L B J h v]
  have hv : B (J v) = 0 := hJ ⟨v,rfl⟩
  exact Prod.ext rfl hv.symm

/-- Every onto held operator and genuine center frame determine a fixed
left coordinate of the required kind. -/
theorem exists_registered_held_frame_pivot (B : S →L[ℝ] F) (J : Z →L[ℝ] S)
    (hB : Function.Surjective B) (hJ : J.range=B.ker) (hi : Function.Injective J) :
    ∃ L : S →L[ℝ] Z, heldFramePivot L B J := by
  obtain ⟨l,hl⟩ := J.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L := l.toContinuousLinearMap
  have hL (v : Z) : L (J v)=v := DFunLike.congr_fun hl v
  have hBJ (v : Z) : B (J v)=0 := hJ.le ⟨v,rfl⟩
  have hA : Function.Bijective (L.prod B) := by
    constructor
    · intro x y hxy
      have hb : B (x-y)=0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd hxy)
      obtain ⟨v,hv⟩ := hJ.ge (show x-y ∈ B.ker from hb)
      change J v = x - y at hv
      have hv₀ : v=0 := by
        rw [← hL v,hv,map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
      exact sub_eq_zero.mp (hv.symm.trans (by rw [hv₀,map_zero]))
    · rintro ⟨z,w⟩
      obtain ⟨x,hx⟩ := hB w
      refine ⟨x+J (z-L x),Prod.ext ?_ ?_⟩
      · change L (x+J (z-L x))=z
        rw [map_add,hL]; abel
      · change B (x+J (z-L x))=w
        rw [map_add,hBJ,add_zero,hx]
  refine ⟨L,⟨(LinearEquiv.ofBijective (L.prod B).toLinearMap hA).toContinuousLinearEquiv,rfl⟩,?_⟩
  exact ⟨ContinuousLinearEquiv.refl ℝ Z,ContinuousLinearMap.ext (fun v => (hL v).symm)⟩

/-- The same readout works throughout a genuine open neighborhood of a
parameter value. Both the held operator and the reference columns can
vary smoothly with all the parameters. -/
theorem local_registered_held_frame (B : X → S →L[ℝ] F) (J : X → Z →L[ℝ] S)
    (O : Set X) (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O) (hJ : ContDiffOn ℝ ∞ J O)
    (x₀ : X) (hx : x₀∈O) (hb : Function.Surjective (B x₀))
    (hr : (J x₀).range=(B x₀).ker) (hi : Function.Injective (J x₀)) :
    ∃ (U : Set X) (L : S →L[ℝ] Z), IsOpen U ∧ x₀∈U ∧ U⊆O ∧
      ContDiffOn ℝ ∞ (fun x => registeredHeldFrame L (B x) (J x)) U ∧
      ∀ x∈U, (registeredHeldFrame L (B x) (J x)).range=(B x).ker ∧
        Function.Injective (registeredHeldFrame L (B x) (J x)) ∧
        ((J x).range≤(B x).ker → registeredHeldFrame L (B x) (J x)=J x) := by
  obtain ⟨L,hbase⟩ := exists_registered_held_frame_pivot (B x₀) (J x₀) hb hr hi
  letI : CompleteSpace S := FiniteDimensional.complete ℝ S
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let T := fun x => L.prod (B x)
  let R := fun x => L.comp (J x)
  let pair : ((S →L[ℝ] Z) × (S →L[ℝ] F)) ≃L[ℝ] (S →L[ℝ] Z × F) :=
    ContinuousLinearMap.prodL (𝕜 := ℝ) ℝ
  have hT : ContDiffOn ℝ ∞ T O :=
    pair.contDiff.comp_contDiffOn ((contDiffOn_const (c := L)).prodMk hB)
  have hR : ContDiffOn ℝ ∞ R O := contDiffOn_const.clm_comp hJ
  let U := O∩{x | heldFramePivot L (B x) (J x)}
  have ho : IsOpen U := by
    have hT' := hT.continuousOn.isOpen_inter_preimage hO ContinuousLinearMap.isOpen_setOfPred_isInvertible
    have hR' := hR.continuousOn.isOpen_inter_preimage hO ContinuousLinearMap.isOpen_setOfPred_isInvertible
    have eq : U = (O ∩ T ⁻¹' {A : S →L[ℝ] Z × F | A.IsInvertible}) ∩
        (O ∩ R ⁻¹' {A : Z →L[ℝ] Z | A.IsInvertible}) := by
      ext x
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
    rw [eq]
    exact hT'.inter hR'
  refine ⟨U,L,ho,⟨hx,hbase⟩,inter_subset_left,?_,?_⟩
  · intro x hx
    have hstack : (T x).IsInvertible := hx.2.1
    have hInv : ContDiffAt ℝ ∞ (fun y => (T y).inverse) x :=
      hstack.contDiffAt_map_inverse.comp x ((hT x hx.1).contDiffAt (hO.mem_nhds hx.1))
    have hIn : ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.inl ℝ Z F).comp (R y)) x :=
      contDiffAt_const.clm_comp ((hR x hx.1).contDiffAt (hO.mem_nhds hx.1))
    exact (hInv.clm_comp hIn).contDiffWithinAt
  · intro x hx
    have hf := registeredHeldFrame_range_inj L (B x) (J x) hx.2
    exact ⟨hf.1,hf.2,registeredHeldFrame_eq_reference L (B x) (J x) hx.2⟩

private theorem held_scale_cutoff (r : ℝ) (hr : 0<r) :
    ∃ (η : ℝ) (clock : ℝ → ℝ), 0<η ∧ ContDiff ℝ ∞ clock ∧
      (∀ t, |clock t|<r) ∧ ∀ t, |t|≤η → clock t=t := by
  let cutoff : ContDiffBump (0 : ℝ) := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨r/4,fun t => cutoff t*t,by positivity,cutoff.contDiff.mul contDiff_id,?_,?_⟩
  · intro t
    by_cases ht : |t|<r/2
    · rw [abs_mul,abs_of_nonneg cutoff.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) cutoff.le_one).trans_lt (ht.trans (half_lt_self hr))
    · have hz : cutoff t=0 := cutoff.zero_of_le_dist (by
        change r/2≤dist t 0
        simpa only [Real.dist_eq,sub_zero] using le_of_not_gt ht)
      simpa only [hz,zero_mul,abs_zero] using hr
  · intro t ht
    have h : cutoff t=1 := cutoff.one_of_mem_closedBall (by
      change dist t 0≤r/4
      simpa only [Real.dist_eq,sub_zero] using ht)
    change cutoff t * t = t
    rw [h,one_mul]

/-- The frame is smooth on the full cylinder used by the registered
election. Throughout a positive collar it spans exactly the physical
held kernel. On every zero-scale slice where the reference columns are
already held, the new frame returns those very columns. -/
theorem registered_held_frame_scale_chart (B : ℝ × X → S →L[ℝ] F) (J : ℝ × X → Z →L[ℝ] S)
    (O : Set (ℝ × X)) (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O) (hJ : ContDiffOn ℝ ∞ J O)
    (x₀ : X) (hx : ((0 : ℝ),x₀)∈O) (hb : Function.Surjective (B (0,x₀)))
    (hr : (J (0,x₀)).range=(B (0,x₀)).ker) (hi : Function.Injective (J (0,x₀))) :
    ∃ (U : Set X) (η : ℝ) (frame : ℝ × X → Z →L[ℝ] S), IsOpen U ∧ x₀∈U ∧ 0<η ∧
      ContDiffOn ℝ ∞ frame ((univ : Set ℝ) ×ˢ U) ∧
      ∀ t : ℝ, |t|≤η → ∀ x∈U, (t,x)∈O ∧ (frame (t,x)).range=(B (t,x)).ker ∧
        Function.Injective (frame (t,x)) ∧ ((J (t,x)).range≤(B (t,x)).ker → frame (t,x)=J (t,x)) := by
  obtain ⟨«D»,L,hD,h₀,hDO,hF,hchart⟩ := local_registered_held_frame B J O hO hB hJ (0,x₀) hx hb hr hi
  obtain ⟨r,hr₀,hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds h₀)
  obtain ⟨η,clock,hη,hclock,hclockr,hid⟩ := held_scale_cutoff r hr₀
  let U := Metric.ball x₀ r
  let pull : ℝ × X → ℝ × X := fun w => (clock w.1,w.2)
  have hmem (w : ℝ × X) (hw : w.2∈U) : pull w∈«D» := by
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (by simpa only [pull,Real.dist_eq,sub_zero] using hclockr w.1) (Metric.mem_ball.mp hw)
  refine ⟨U,η,fun w => registeredHeldFrame L (B (pull w)) (J (pull w)),
    Metric.isOpen_ball,Metric.mem_ball_self hr₀,hη,?_,?_⟩
  · exact hF.comp (((hclock.comp contDiff_fst).prodMk contDiff_snd).contDiffOn) (fun w hw => hmem w hw.2)
  · intro t ht x hxU
    have hp : pull (t,x)=(t,x) := Prod.ext (hid t ht) rfl
    have hd : (t,x)∈«D» := by rw [← hp]; exact hmem (t,x) hxU
    simpa only [hp] using And.intro (hDO hd) (hchart (t,x) hd)

end Pivot

section UseRegistered

open MeasureTheory Manifold GlobalEmbedding.Paper CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Col" N:arg => Eu 4 →L[ℝ] Eu N

variable {«ι» E H M EY HY Y : Type*} [Fintype «ι»] {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [BoundarylessManifold IM M] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]

variable {n q m s v d p : ℕ} {S F V Reg Lab Donor Copy Z : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]


variable {f : M → Eu N} {π : Y → M} {R χ : «ι» → Y → ℝ} {A : «ι» → Y → Col N}
    {hnA : ∀ y i x, A i y x∈normalSpace (I := IM) f (π y)}
    {hΩ : ∀ q y i x, CriticalEmbedding.Stress.referenceNormalSprayGlobalFamily (I := IM) f π R χ A q y i x∈
      normalSpace (I := IM) f (π y)} {b e : ℕ}
    {Mark : Type*} [NormedAddCommGroup Mark] [NormedSpace ℝ Mark] [FiniteDimensional ℝ Mark]

/-- Evaluate the registered groups with the actual held operator at the
same mark and second reading. The invertible chart supplies the entire
kernel and frame injectivity; both follow from the defining frame formula. -/
theorem RegisteredEnergyMarkChart.apply_groups_of_held_frame
    («D» : RegisteredEnergyMarkChart Reg Lab Donor Copy S F V Z Mark n q m s v d p b e f π R χ A hnA hΩ)
    (J l : ℕ) (t : ℝ) (u : RealChartSpace (finrank ℝ («ι» → Col N))) (a : Mark)
    (hg : «D».groupsAt J l t u a) (L : PencilStressCoordinates n →L[ℝ] Z)
    (H : PencilStressCoordinates n →L[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (J₀ : Z →L[ℝ] PencilStressCoordinates n) :
    let w := (t,u,a)
    let z := (a,«D».vel w)
    «D».read t z=(terminalCovectorBasis («D».data w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
    H.toLinearMap=(«D».data w).held → «D».frame (t,z)=registeredHeldFrame L H J₀ → heldFramePivot L H J₀ →
    RegisteredMaterialGroupConclusion («D».data w) «D».tensor («D».β t z) («D».mask t z) J b e l := by
  intro w z hread hheld hframe hp
  obtain ⟨hr,hinj⟩ := registeredHeldFrame_range_inj L H J₀ hp
  apply hg hread
  · rw [hframe,← hheld]; exact hr
  · rw [hframe]; exact hinj

end UseRegistered

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.registered_held_frame_scale_chart
#print axioms CriticalEmbedding.SignedPencils.P03.RegisteredEnergyMarkChart.apply_groups_of_held_frame
