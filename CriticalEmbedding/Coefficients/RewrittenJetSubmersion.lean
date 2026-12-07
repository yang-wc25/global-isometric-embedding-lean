import CriticalEmbedding.Coefficients.MaterialFlagStarRows
import CriticalEmbedding.Coefficients.LargeSparseJointProjection

/-! The first-jet readout for simultaneous old-edge and paid rewrites.
At fixed material mark, the numerical variables and all original raw
jets remain free. Once they have been prescribed, each active scalar
has its own positive pivot in its supplementary first; its supplementary
value contributes the known cutoff differential. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Manifold Incidence Incidence.LargeSupport Continuation
open scoped Classical ContDiff BigOperators Topology AtlasParameterInstances

variable {W D S E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype D] [Fintype S]

abbrev FirstTuple (W D S E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  W × (D ⊕ S → E →L[ℝ] ℝ)

abbrev RawTuple (W D S E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  W × ScalarJets (D ⊕ S) E

/-- The affine linear combination of baseline scalar readings occupies
the active supplementary column only. An unused supplementary slot is
read as its own free first. This convention keeps a fixed ambient frame
through all finite patterns. -/
def rewriteRead (act : S → Prop) (base : W → ScalarJets D E → S → E →L[ℝ] ℝ)
    (ρ : S → ℝ) (dρ : S → E →L[ℝ] ℝ) (z : RawTuple W D S E) : FirstTuple W D S E :=
  (z.1, Sum.elim (fun i => (z.2 (.inl i)).2) (fun i =>
    if act i then base z.1 (fun j => z.2 (.inl j)) i +
      ρ i • (z.2 (.inr i)).2 + (z.2 (.inr i)).1 • dρ i else (z.2 (.inr i)).2))

/-- The explicit local section retains every scalar value of the given
tuple. It passes through that tuple and accounts for the change in the
baseline reading produced by the newly requested numerical data. -/
private def liftRead (act : S → Prop) (base : W → ScalarJets D E → S → E →L[ℝ] ℝ)
    (ρ : S → ℝ) (dρ : S → E →L[ℝ] ℝ) (z : RawTuple W D S E) (y : FirstTuple W D S E) :
    RawTuple W D S E :=
  let main i := ((z.2 (.inl i)).1, y.2 (.inl i))
  (y.1, Sum.elim main (fun i => ((z.2 (.inr i)).1,
    if act i then (ρ i)⁻¹ • (y.2 (.inr i) - base y.1 main i - (z.2 (.inr i)).1 • dρ i)
    else y.2 (.inr i))))

private theorem liftRead_at (act : S → Prop) (base : W → ScalarJets D E → S → E →L[ℝ] ℝ)
    (ρ : S → ℝ) (dρ : S → E →L[ℝ] ℝ) (hr : ∀ i, act i → ρ i ≠ 0) (z : RawTuple W D S E) :
    liftRead act base ρ dρ z (rewriteRead act base ρ dρ z) = z := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  rcases i with i | i
  · rfl
  · refine Prod.ext ?_ ?_
    · rfl
    by_cases hi : act i
    · simp [liftRead,rewriteRead,hi,hr i hi,smul_add,smul_sub,smul_smul] <;> abel
    · simp [liftRead,rewriteRead,hi]

private theorem rewriteRead_liftRead (act : S → Prop) (base : W → ScalarJets D E → S → E →L[ℝ] ℝ)
    (ρ : S → ℝ) (dρ : S → E →L[ℝ] ℝ) (hr : ∀ i, act i → ρ i ≠ 0) (z : RawTuple W D S E)
    (y : FirstTuple W D S E) : rewriteRead act base ρ dρ (liftRead act base ρ dρ z y) = y := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  rcases i with i | i
  · rfl
  · by_cases hi : act i
    · simp [liftRead,rewriteRead,hi,hr i hi,smul_smul] <;> abel
    · simp [liftRead,rewriteRead,hi]

private theorem contDiff_liftRead (act : S → Prop) (base : W → ScalarJets D E → S → E →L[ℝ] ℝ)
    (hb : ∀ i, ContDiff ℝ ∞ (fun z : W × ScalarJets D E => base z.1 z.2 i))
    (ρ : S → ℝ) (dρ : S → E →L[ℝ] ℝ) (z : RawTuple W D S E) :
    ContDiff ℝ ∞ (liftRead act base ρ dρ z) := by
  let main (y : FirstTuple W D S E) (i : D) := ((z.2 (.inl i)).1,y.2 (.inl i))
  have hm : ContDiff ℝ ∞ main := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_const.prodMk ((contDiff_apply ℝ _ _).comp contDiff_snd)
  apply contDiff_fst.prodMk
  apply contDiff_pi.mpr
  rintro (i | i)
  · exact (contDiff_pi.mp hm) i
  · apply contDiff_const.prodMk
    by_cases hi : act i
    · simp only [liftRead,Sum.elim_inr,if_pos hi]
      have hs : ContDiff ℝ ∞ (fun y : FirstTuple W D S E => y.2 (.inr i)) :=
        (contDiff_apply ℝ _ _).comp contDiff_snd
      exact ((hs.sub ((hb i).comp (contDiff_fst.prodMk hm))).sub contDiff_const).const_smul _
    · have hs : ContDiff ℝ ∞ (fun y : FirstTuple W D S E => y.2 (.inr i)) :=
        (contDiff_apply ℝ _ _).comp contDiff_snd
      simpa only [liftRead,Sum.elim_inr,if_neg hi] using hs

/-- Joint regularity, allowing the multiplier and its chart derivative to
vary over the mark domain. -/
theorem rewriteRead_regular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (act : S → Prop) (base : W → ScalarJets D E → S → E →L[ℝ] ℝ)
    (hb : ∀ i, ContDiff ℝ ∞ (fun z : W × ScalarJets D E => base z.1 z.2 i))
    (U : Set X) (ρ : X → S → ℝ) (dρ : X → S → E →L[ℝ] ℝ)
    (hr : ∀ i, ContDiffOn ℝ ∞ (fun x => ρ x i) U)
    (hd : ∀ i, ContDiffOn ℝ ∞ (fun x => dρ x i) U) :
    ContDiffOn ℝ ∞ (fun z : RawTuple W D S E × X => rewriteRead act base (ρ z.2) (dρ z.2) z.1)
      (univ ×ˢ U) := by
  let Y := RawTuple W D S E × X
  have hm (i : D ⊕ S) : ContDiff ℝ ∞ (fun z : Y => z.1.2 i) :=
    (contDiff_apply ℝ _ i).comp (contDiff_snd.comp contDiff_fst)
  have hh : ContDiff ℝ ∞ (fun z : Y => (z.1.1,fun i : D => z.1.2 (.inl i))) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.mpr (fun i => hm (.inl i)))
  apply (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
  apply contDiffOn_pi.mpr
  rintro (i | i)
  · exact (hm (.inl i)).snd.contDiffOn
  · by_cases ha : act i
    · simp only [rewriteRead,Sum.elim_inr,if_pos ha]
      exact (((hb i).comp hh).contDiffOn.add
        ((hr i).comp contDiff_snd.contDiffOn (fun _ h => h.2) |>.smul (hm (.inr i)).snd.contDiffOn)).add
        ((hm (.inr i)).fst.contDiffOn.smul ((hd i).comp contDiff_snd.contDiffOn (fun _ h => h.2)))
    · simpa only [rewriteRead,Sum.elim_inr,if_neg ha] using (hm (.inr i)).snd.contDiffOn

/-- Surjectivity at fixed mark in all jet and numerical coordinates.
The base term may vary nonlinearly with the numerical parameters. -/
theorem rewriteRead_submersive (act : S → Prop) (base : W → ScalarJets D E → S → E →L[ℝ] ℝ)
    (hb : ∀ i, ContDiff ℝ ∞ (fun z : W × ScalarJets D E => base z.1 z.2 i))
    (ρ : S → ℝ) (dρ : S → E →L[ℝ] ℝ) (hr : ∀ i, act i → ρ i ≠ 0) (z : RawTuple W D S E) :
    Surjective (fderiv ℝ (rewriteRead act base ρ dρ) z) := by
  let F := rewriteRead act base ρ dρ
  let R := liftRead act base ρ dρ z
  have hF₀ := rewriteRead_regular act base hb (Set.univ : Set ℝ) (fun _ => ρ) (fun _ => dρ)
    (fun _ => contDiffOn_const) (fun _ => contDiffOn_const)
  have hF : ContDiff ℝ ∞ F := by
    have h : ContDiff ℝ ∞ (fun y : RawTuple W D S E × ℝ => F y.1) := by
      simpa only [Set.univ_prod_univ,contDiffOn_univ] using hF₀
    have hzero : ContDiff ℝ ∞ (fun _ : RawTuple W D S E => (0:ℝ)) := contDiff_const
    exact h.comp (contDiff_id.prodMk hzero)
  have hR := contDiff_liftRead act base hb ρ dρ z
  have hcomp : F ∘ R = id := funext (rewriteRead_liftRead act base ρ dρ hr z)
  have hd := (hF.differentiable (by simp)).differentiableAt.hasFDerivAt.comp (F z)
    ((hR.differentiable (by simp)).differentiableAt.hasFDerivAt)
  rw [hcomp] at hd
  have hmap := hd.unique (hasFDerivAt_id (F z))
  have hfix : R (F z) = z := liftRead_at act base ρ dρ hr z
  intro u
  refine ⟨fderiv ℝ R (F z) u,?_⟩
  have hu := DFunLike.congr_fun hmap u
  change fderiv ℝ F (R (F z)) (fderiv ℝ R (F z) u)=u at hu
  rw [hfix] at hu
  exact hu

section Atlas

variable {H M : Type*} [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {p : ℕ}

def affineRewriteRaw (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] (W × FiniteJetParameters atlas (D ⊕ S)))
    (f₀ : D ⊕ S → M → ℝ) (center : M) (act : S → Prop)
    (base : W → ScalarJets D E → S → E →L[ℝ] ℝ) (ρ : S → M → ℝ) (z : (Fin p → ℝ) × E) :
    FirstTuple W D S E :=
  let e := extChartAt I center
  rewriteRead act base (fun i => ρ i (e.symm z.2)) (fun i => fderiv ℝ (ρ i ∘ e.symm) z.2)
    ((coords z.1).1,affineGlobalChartJets atlas f₀ e.symm ((coords z.1).2,z.2))

/-- On the open region where all selected multipliers are positive,
this very finite affine family supplies the fixed-mark lifts after the
numerical, baseline, and supplementary parameters have been combined. -/
theorem affineRewriteRaw_regular (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] (W × FiniteJetParameters atlas (D ⊕ S)))
    (f₀ : D ⊕ S → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (c : M) (act : S → Prop)
    (base : W → ScalarJets D E → S → E →L[ℝ] ℝ)
    (hb : ∀ i, ContDiff ℝ ∞ (fun z : W × ScalarJets D E => base z.1 z.2 i))
    (ρ : S → M → ℝ) (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) :
    let e := extChartAt I c
    let V := e.target ∩ ⋂ i : {i : S // act i}, {x | 0 < ρ i.val (e.symm x)}
    let F := affineRewriteRaw atlas coords f₀ c act base ρ
    IsOpen V ∧ ContDiffOn ℝ ∞ F (univ ×ˢ V) ∧ ∀ t y, y ∈ V → Surjective (fderiv ℝ (fun u => F (u,y)) t) := by
  intro e V F
  have ht := isOpen_extChartAt_target (I := I) c
  have hρc (i : S) : ContDiffOn ℝ ∞ (ρ i ∘ e.symm) e.target :=
    ((hρ i).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have hopen : IsOpen V := by
    have h : IsOpen (⋂ i : {i : S // act i}, e.target ∩ (ρ i.val ∘ e.symm) ⁻¹' Ioi 0) :=
      isOpen_iInter_of_finite (fun i => (hρc i.val).continuousOn.isOpen_inter_preimage ht isOpen_Ioi)
    convert ht.inter h using 1
    ext y
    constructor
    · rintro ⟨hy,hys⟩
      exact ⟨hy,mem_iInter.mpr (fun i => ⟨hy,mem_iInter.mp hys i⟩)⟩
    · rintro ⟨hy,hys⟩
      exact ⟨hy,mem_iInter.mpr (fun i => (mem_iInter.mp hys i).2)⟩
  let Par := FiniteJetParameters atlas (D ⊕ S)
  let J := affineGlobalChartJets atlas f₀ e.symm
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ e.target) :=
    contDiffOn_affineGlobalChartJets atlas f₀ hf e.symm e.target ht (contMDiffOn_extChartAt_symm c)
  let read (z : (Fin p → ℝ) × E) : RawTuple W D S E := ((coords z.1).1,J ((coords z.1).2,z.2))
  have hread : ContDiffOn ℝ ∞ read (univ ×ˢ V) := by
    have hnum : ContDiff ℝ ∞ (fun z : (Fin p → ℝ) × E => coords z.1) := coords.contDiff.comp contDiff_fst
    exact hnum.fst.contDiffOn.prodMk
      (hJ.comp (hnum.snd.prodMk contDiff_snd).contDiffOn (fun _ hz => ⟨mem_univ _,hz.2.1⟩))
  let F₀ (x : E) := rewriteRead act base (fun i => ρ i (e.symm x)) (fun i => fderiv ℝ (ρ i ∘ e.symm) x)
  have hF₀ : ContDiffOn ℝ ∞ (fun z : RawTuple W D S E × E => F₀ z.2 z.1) (univ ×ˢ e.target) :=
    rewriteRead_regular act base hb e.target _ _ hρc (fun i => (hρc i).fderiv_of_isOpen ht (by simp))
  refine ⟨hopen,hF₀.comp (hread.prodMk contDiff_snd.contDiffOn) (fun _ hz => ⟨mem_univ _,hz.2.1⟩),?_⟩
  intro t y hy
  let z := coords t
  let slice : Par → ScalarJets (D ⊕ S) E := fun u => J (u,y)
  have hJz := (hJ.contDiffAt ((isOpen_univ.prod ht).mem_nhds
    (show (z.2,y) ∈ univ ×ˢ e.target from ⟨mem_univ _,hy.1⟩))).differentiableAt (by simp)
  have ds : DifferentiableAt ℝ slice z.2 :=
    DifferentiableAt.comp (f := fun u : Par => (u,y)) (g := J) z.2 hJz (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.2 y).differentiableAt
  have sj := surjective_fderiv_affineGlobalChartJets atlas f₀ hf c (e.symm y) (e.map_target hy.1) z.2
  change Surjective (fderiv ℝ (fun a : Par => J (a,e (e.symm y))) z.2) at sj
  rw [e.right_inv hy.1] at sj
  let D₀ := (ContinuousLinearMap.fst ℝ W Par).prod ((fderiv ℝ slice z.2).comp (ContinuousLinearMap.snd ℝ W Par))
  have ds' : HasFDerivAt (fun u : W × Par => (u.1,slice u.2)) D₀ z :=
    (ContinuousLinearMap.fst ℝ W Par).hasFDerivAt.prodMk
      (ds.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ W Par).hasFDerivAt)
  have hs' : Surjective D₀ := by
    rintro ⟨w,j⟩
    obtain ⟨u,hu⟩ := sj j
    exact ⟨(w,u),Prod.ext rfl hu⟩
  have hFz := (hF₀.contDiffAt ((isOpen_univ.prod ht).mem_nhds
    (show (read (t,y),y) ∈ univ ×ˢ e.target from ⟨mem_univ _,hy.1⟩))).differentiableAt (by simp)
  have dF : DifferentiableAt ℝ (F₀ y) (read (t,y)) :=
    DifferentiableAt.comp (f := fun u : RawTuple W D S E => (u,y))
      (g := fun v : RawTuple W D S E × E => F₀ v.2 v.1) (read (t,y)) hFz
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (read (t,y)) y).differentiableAt
  have hc := ((dF.hasFDerivAt.comp z ds').comp t coords.toContinuousLinearMap.hasFDerivAt).fderiv
  have deriv : fderiv ℝ (fun s => F (s,y)) t =
      ((fderiv ℝ (F₀ y) (read (t,y))).comp D₀).comp coords.toContinuousLinearMap := hc
  change Surjective (fderiv ℝ (fun s => F (s,y)) t)
  rw [deriv]
  exact ((rewriteRead_submersive act base hb _ _ (fun i hi => (mem_iInter.mp hy.2 ⟨i,hi⟩).ne')
    (read (t,y))).comp hs').comp coords.surjective

end Atlas

section NamedFirsts

open Incidence.OldRows Incidence.MasterGroup Incidence.FundedBaseline Incidence.BaselineBlocks

variable {L A I₀ Q T : Type*} [Fintype L] [Fintype A] [Fintype I₀] [Fintype Q] [Fintype T]
  {inc : L → A → Prop} [Fintype (Edge inc)] {m n : ℕ}

/-- Numerical scalar coefficients of the original summand in each active
row. An old edge uses its shifted line minus point. A paid row reads its
original primary and private material registers through the layout. -/
def slotWeight (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (g : W → FundingVertex L A I₀ Q T m → D → ℝ) (w : W) : SupplyName inc Q T → D → ℝ
  | .inl e => fun j => g w (.inl (.inl e.val.1)) j - c e * g w (.inl (.inr (.inl e.val.2))) j
  | .inr (a,j) => fun d => ∑ v, paidFirst (layout a) j v * g w (.inr (a,v)) d

def slotBase (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (g : W → FundingVertex L A I₀ Q T m → D → ℝ) (w : W) (j : ScalarJets D E) (s : SupplyName inc Q T) :
    E →L[ℝ] ℝ := ∑ i, slotWeight layout c g w s i • (j i).2

theorem slotBase_smooth (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (g : W → FundingVertex L A I₀ Q T m → D → ℝ) (hg : ∀ a i, ContDiff ℝ ∞ (fun w => g w a i))
    (s : SupplyName inc Q T) : ContDiff ℝ ∞ (fun z : W × ScalarJets D E => slotBase layout c g z.1 z.2 s) := by
  have hs (d : D) : ContDiff ℝ ∞ (fun w => slotWeight layout c g w s d) := by
    rcases s with e | ⟨a,j⟩
    · exact (hg _ _).sub (contDiff_const.mul (hg _ _))
    · exact ContDiff.sum fun i _ => contDiff_const.mul (hg _ _)
  exact ContDiff.sum fun i _ => ((hs i).comp contDiff_fst).smul
    (((contDiff_apply ℝ _ i).comp contDiff_snd).snd)

variable {M H : Type*} [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem basePotential_eq (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (g : W → FundingVertex L A I₀ Q T m → D → ℝ) (w : W) (f : D → M → ℝ) (s : SupplyName inc Q T) :
    let G v := linearMaterialPotential (g w v) f
    linearMaterialPotential (slotWeight layout c g w s) f =
      Sum.elim (fun e => fundedOldPotential c G (.inr (.inl e))) (fun a => fundedPaidPotential layout G a.1 a.2) s := by
  intro G
  funext x
  rcases s with e | ⟨a,j⟩
  · simp [slotWeight,linearMaterialPotential,fundedOldPotential,G,sub_mul,Finset.sum_sub_distrib,
      mul_assoc,Finset.mul_sum,smul_eq_mul]
  · simp only [slotWeight,Sum.elim_inr,fundedPaidPotential,linearMaterialPotential,G,
      Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]

theorem chart_first_sum (a : D → ℝ) (f : D → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f i))
    (c : M) {y : E} (hy : y ∈ (extChartAt I c).target) :
    fderiv ℝ (linearMaterialPotential a f ∘ (extChartAt I c).symm) y =
      ∑ i, a i • fderiv ℝ (f i ∘ (extChartAt I c).symm) y := by
  let e := extChartAt I c
  have h (i : D) := ((hf i).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have hd (i : D) := ((h i).contDiffAt ((isOpen_extChartAt_target (I := I) c).mem_nhds hy)).differentiableAt (by simp)
  have hh : HasFDerivAt (fun z => ∑ i, a i * (f i ∘ e.symm) z)
      (∑ i, a i • fderiv ℝ (f i ∘ e.symm) y) y := by
    have each (i : D) : HasFDerivAt (fun z => a i * (f i ∘ e.symm) z)
        (a i • fderiv ℝ (f i ∘ e.symm) y) y := (hd i).hasFDerivAt.const_smul (a i)
    have all := HasFDerivAt.sum (u := Finset.univ) (fun i _ => each i)
    have eq : (∑ i, fun z => a i * (f i ∘ e.symm) z) =
        fun z => ∑ i, a i * (f i ∘ e.symm) z := by
      funext z
      simp only [Finset.sum_apply]
    rw [eq] at all
    exact all
  exact hh.fderiv

/-- On every activated slot, the abstract coordinate of the joint map
is the derivative of the literal globally rewritten edge or paid scalar.
This includes the value times the derivative of its nonconstant cutoff. -/
theorem affineRewriteRaw_active_first {p : ℕ} (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] (W × FiniteJetParameters atlas (D ⊕ SupplyName inc Q T)))
    (f₀ : D ⊕ SupplyName inc Q T → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (c : Edge inc → ℝ)
    (g : W → FundingVertex L A I₀ Q T m → D → ℝ) (ρ : L → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (act : SupplyName inc Q T → Prop) (s : SupplyName inc Q T) (hs : act s) (center : M)
    (t : Fin p → ℝ) (y : E) (hy : y ∈ (extChartAt I center).target) :
    let e := extChartAt I center
    let raw := affineGlobalField atlas f₀ (coords t).2
    let G v := linearMaterialPotential (g (coords t).1 v) (fun j => raw (.inl j))
    let cutoff : SupplyName inc Q T → M → ℝ := Sum.elim (fun e => ρ e.val.1) (fun z => θ z.1)
    let F := scalar layout c G ρ (fun e => raw (.inr (.inl e))) θ (fun a j => raw (.inr (.inr (a,j))))
    (affineRewriteRaw atlas coords f₀ center act (slotBase layout c g) cutoff (t,y)).2 (.inr s) =
      fderiv ℝ (F (supplyRow s) ∘ e.symm) y := by
  intro e raw G cutoff F
  let f := fun j : D => raw (.inl j)
  let H := linearMaterialPotential (slotWeight layout c g (coords t).1 s) f
  have he : F (supplyRow s) = H + cutoff s * raw (.inr s) := by
    dsimp only [H]
    rw [basePotential_eq]
    cases s <;> rfl
  have hr (j) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j) := (hf j).add (finiteJetField_contMDiff atlas (coords t).2 j)
  have hcut : ContMDiff I 𝓘(ℝ,ℝ) ∞ (cutoff s) := by rcases s with i | z <;> first | exact hρ _ | exact hθ _
  have diff (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ,ℝ) ∞ φ) : DifferentiableAt ℝ (φ ∘ e.symm) y :=
    (((hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm center)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target (I := I) center).mem_nhds hy)).differentiableAt (by simp)
  rw [he]
  change _ = fderiv ℝ (fun z => (H ∘ e.symm) z + (cutoff s ∘ e.symm) z * (raw (.inr s) ∘ e.symm) z) y
  have hH : DifferentiableAt ℝ (H ∘ e.symm) y :=
    diff H (linearMaterialPotential_smooth _ f (fun j => hr (.inl j)))
  have hd := hH.hasFDerivAt.add ((diff _ hcut).hasFDerivAt.mul (diff _ (hr (.inr s))).hasFDerivAt)
  have hsum : fderiv ℝ (fun z => (H ∘ e.symm) z + (cutoff s ∘ e.symm) z *
      (raw (.inr s) ∘ e.symm) z) y = _ := hd.fderiv
  rw [hsum]
  rw [show fderiv ℝ (H ∘ e.symm) y = _ from chart_first_sum _ f (fun j => hr (.inl j)) center hy]
  simp only [affineRewriteRaw,rewriteRead,Sum.elim_inr,if_pos hs,slotBase,affineGlobalChartJets]
  abel

end NamedFirsts

#print axioms affineRewriteRaw_regular
#print axioms affineRewriteRaw_active_first

end CriticalEmbedding.Coefficients.FlagStarRows
