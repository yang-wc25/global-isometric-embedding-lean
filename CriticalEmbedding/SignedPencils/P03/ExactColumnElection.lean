import CriticalEmbedding.SignedPencils.P03.NativeRegisteredNormalChart
import CriticalEmbedding.SignedPencils.P03.OriginalMeasuredSignedGroups

/-! # Election on the exact measured columns before physical restriction

An independent torus mark need only carry its actual coefficient and
held kernel. A registered window enters after restricting to a physical
mark, by equality of its measured table with the original columns.
-/

noncomputable section

set_option quotPrecheck false
namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress SignedPencilScratch
open scoped ContDiff InnerProductSpace MeasureTheory Classical BigOperators

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {Mark Z Y V : Type*} [NormedAddCommGroup Mark] [NormedSpace ℝ Mark] [FiniteDimensional ℝ Mark]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n p : ℕ} {«ι» : Type*} [Fintype «ι»]
local notation "Raw" => RealChartSpace p
local notation "Cov" => StrongDual ℝ (Eu n)
local notation "Held" => PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)

def exactColumnCompression (basis : Basis (Fin n) ℝ Cov)
    (frame : Mark → Z →L[ℝ] PencilStressCoordinates n) (β : Mark → «ι» → Cov) (mask : Mark → «ι» → ℝ)
    (G : Raw × Mark → «ι» → Y) (w : Raw × Mark) : Z →L[ℝ] Y :=
  ∑ i, (originalMaskedSquareRow basis (frame w.2) (β w.2) (mask w.2) i).smulRight (G w i)

def exactColumnResidual (basis : Basis (Fin n) ℝ Cov) (β : «ι» → Cov) (mask : «ι» → ℝ) (g : «ι» → Y) :
    PencilStressCoordinates n →L[ℝ] Y :=
  ∑ i, (mask i • measuredSquareRow basis (β i)).smulRight (g i)

theorem exactColumnResidual_single (basis : Basis (Fin n) ℝ Cov) (β : «ι» → Cov) (mask : «ι» → ℝ)
    (g : «ι» → Y) (h : Fin ((n+1).choose 2)) :
    exactColumnResidual basis β mask g (Pi.single h 1) =
      ∑ i, originalMaskedSquareEntry basis β mask i h • g i := by
  simp only [exactColumnResidual,originalMaskedSquareEntry,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem exactColumnResidual_on_held (basis : Basis (Fin n) ℝ Cov) (B : Held)
    (frame : Mark → Z →L[ℝ] PencilStressCoordinates n) (β : Mark → «ι» → Cov) (mask : Mark → «ι» → ℝ)
    (G : Raw × Mark → «ι» → Y) (w : Raw × Mark) (hf : (frame w.2).range=B.ker)
    (hi : Function.Injective (frame w.2)) :
    (exactColumnCompression basis frame β mask G w).toLinearMap.comp
      (measuredStressCoefficientFrame B (frame w.2) hf hi).symm.toLinearMap =
      (exactColumnResidual basis (β w.2) (mask w.2) (G w)).toLinearMap.domRestrict B.ker := by
  let E := measuredStressCoefficientFrame B (frame w.2) hf hi
  apply LinearMap.ext
  intro a
  obtain ⟨x,rfl⟩ := E.surjective a
  change exactColumnCompression basis frame β mask G w (E.symm (E x)) =
    exactColumnResidual basis (β w.2) (mask w.2) (G w) ((E x).val)
  rw [E.symm_apply_apply]
  simp only [exactColumnCompression,exactColumnResidual,originalMaskedSquareRow,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply] <;> rfl

theorem exactColumnCompression_smooth (basis : Basis (Fin n) ℝ Cov)
    (frame : Mark → Z →L[ℝ] PencilStressCoordinates n) (β : Mark → «ι» → Cov) (mask : Mark → «ι» → ℝ)
    (G : Raw × Mark → «ι» → Y) (U : Set Mark) (hJ : ContDiffOn ℝ ∞ frame U)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun a => β a i) U) (hm : ∀ i, ContDiffOn ℝ ∞ (fun a => mask a i) U)
    (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (exactColumnCompression basis frame β mask G) (univ ×ˢ U) := by
  let O : Set (Raw × Mark) := univ ×ˢ U
  let J := fun w : Raw × Mark => frame w.2
  have hs : ContDiffOn ℝ ∞ J O := hJ.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  let coef := fun (w : Raw × Mark) i h => originalMaskedSquareEntry basis (β w.2) (mask w.2) i h
  have hcoef (i : «ι») (h : Fin ((n+1).choose 2)) : ContDiffOn ℝ ∞ (fun w => coef w i h) O := by
    let L := basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
    let Q := measuredStressMaterialOperator (ContinuousLinearMap.id ℝ (PencilStressCoordinates n)) L (Pi.single h 1)
    have hb : ContDiffOn ℝ ∞ (fun w : Raw × Mark => β w.2 i) O :=
      (hβ i).comp contDiff_snd.contDiffOn (fun _ hw => hw.2)
    have hmask : ContDiffOn ℝ ∞ (fun w : Raw × Mark => mask w.2 i) O :=
      (hm i).comp contDiff_snd.contDiffOn (fun _ hw => hw.2)
    exact hmask.mul ((Q.contDiff.comp_contDiffOn hb).clm_apply hb)
  let col := fun (w : Raw × Mark) (h : Fin ((n+1).choose 2)) => ∑ i, coef w i h • G w i
  have hc (h) : ContDiffOn ℝ ∞ (fun w => col w h) O :=
    ContDiffOn.sum fun i _ => (hcoef i h).smul (contDiffOn_pi.mp hG i)
  have ht : ContDiffOn ℝ ∞ (fun w => registeredColumnCompression (J w) (col w)) O := by
    apply ContDiffOn.sum
    intro h _
    have hr : ContDiffOn ℝ ∞ (fun w => (ContinuousLinearMap.proj h :
        PencilStressCoordinates n →L[ℝ] ℝ).comp (J w)) O := contDiffOn_const.clm_comp hs
    exact ((ContinuousLinearMap.smulRightL ℝ Z Y).contDiff.comp_contDiffOn hr).clm_apply (hc h)
  exact ht.congr fun w _ => (measured_reference_columns basis (J w) (β w.2) (mask w.2) (G w)).symm

private theorem submersion_locus_open {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (W : Set (Raw × Mark)) (hW : IsOpen W)
    (G : Raw × Mark → F) (hG : ContDiffOn ℝ ∞ G W) :
    IsOpen {z : Raw × Mark | z ∈ W ∧ Function.Surjective (fderiv ℝ (fun q => G (q,z.2)) z.1)} := by
  let iQ := ContinuousLinearMap.inl ℝ Raw Mark
  let P := fun z : Raw × Mark => (fderiv ℝ G z).comp iQ
  have hP : ContinuousOn P W := (hG.continuousOn_fderiv_of_isOpen hW (by simp)).clm_comp continuousOn_const
  have hed (z : Raw × Mark) (hz : z ∈ W) : fderiv ℝ (fun q => G (q,z.2)) z.1 = P z := by
    have hi : HasFDerivAt (fun q : Raw => (q,z.2)) iQ z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    exact (((hG.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z.1 hi).fderiv
  have hs : {z : Raw × Mark | z ∈ W ∧ Function.Surjective (fderiv ℝ (fun q => G (q,z.2)) z.1)} =
      W ∩ P ⁻¹' {L | Function.Surjective L} := by
    ext z
    constructor
    · rintro ⟨hz,hq⟩
      exact ⟨hz,show Function.Surjective (P z) from (hed z hz) ▸ hq⟩
    · rintro ⟨hz,hq⟩
      exact ⟨hz,show Function.Surjective (fderiv ℝ (fun q => G (q,z.2)) z.1) from (hed z hz).symm ▸ hq⟩
  rw [hs]
  exact hP.isOpen_inter_preimage hW isOpen_surjective_finite_target

private theorem exact_column_submersion_open
    (B : Z →L[ℝ] Y) (hB : Function.Surjective B)
    (U : Set (Raw × Mark)) (hu : IsOpen U)
    (C : Raw × Mark → Z →L[ℝ] Y) (v : Raw × Mark → V)
    (hC : ContDiffOn ℝ ∞ C U) (hv : ContDiffOn ℝ ∞ v U) :
    let T := fun z => supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C z))
    let G := fun z => (supportedRankKernelGraph B hB (C z),v z)
    let Ω := {z : Raw × Mark | z∈U ∧ (T z).IsInvertible ∧
      Function.Surjective (fderiv ℝ (fun q => G (q,z.2)) z.1)}
    IsOpen Ω ∧ ContDiffOn ℝ ∞ G Ω := by
  intro T G Ω
  let W := U∩{z | (T z).IsInvertible}
  let L := supportedKernelRightBlock.comp (supportedRankKernelChartOperator B hB)
  have hW : IsOpen W := (L.continuous.comp_continuousOn hC.continuousOn).isOpen_inter_preimage
    hu ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hg : ContDiffOn ℝ ∞ (fun z => supportedRankKernelGraph B hB (C z)) W := by
    intro z hz
    obtain ⟨e,he⟩ := hz.2
    exact ((supportedKernelGraph_contDiffAt_of_rightBlock B hB (C z) e he.symm).comp z
      (hC.contDiffAt (hu.mem_nhds hz.1))).contDiffWithinAt
  have hG : ContDiffOn ℝ ∞ G W := hg.prodMk (hv.mono inter_subset_left)
  have hΩeq : Ω = {z : Raw × Mark | z ∈ W ∧ Function.Surjective (fderiv ℝ (fun q => G (q,z.2)) z.1)} := by
    ext z; simp [Ω, W, and_assoc]
  rw [hΩeq]
  exact ⟨submersion_locus_open W hW G hG, hG.mono fun _ hz => hz.1⟩

/-- The compact full-measure result for the native measured compression.
The pivot at each center is the true compression there. The open
admissible domain is constructed from its raw differential; no
transversal extension outside the compact set is required. -/
theorem ae_exact_columns_on_compact {J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J:ℝ)≤c*Real.sqrt (n:ℝ))
    (basis : Basis (Fin n) ℝ Cov) (K U : Set Mark) (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (held : Mark → Held) (frame : Mark → Z →L[ℝ] PencilStressCoordinates n)
    (β : Mark → «ι» → Cov) (mask : Mark → «ι» → ℝ)
    (hframe : ContDiffOn ℝ ∞ frame U) (hβ : ∀ i, ContDiffOn ℝ ∞ (fun a => β a i) U)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun a => mask a i) U)
    (hker : ∀ a∈K, (frame a).range=(held a).ker) (hi : ∀ a∈K, Function.Injective (frame a))
    (hZ : finrank ℝ Z=n+(n-1)) (hY : finrank ℝ Y=n-1) (hM : finrank ℝ Mark≤n+1+n/20) (hl : l≤n/20)
    (C : Raw × Mark → Z →L[ℝ] Y) (second : Raw × Mark → V)
    (hC : ContDiffOn ℝ ∞ C (univ ×ˢ U)) (hsecond : ContDiffOn ℝ ∞ second (univ ×ˢ U))
    (hseed : ∀ a∈K, Function.Surjective (C (0,a))) (ρ : ℝ) (hρ : 0<ρ)
    (hgraph : ∀ u∈Metric.closedBall (0:Raw) ρ, ∀ a∈K, ∀ (B : Z →L[ℝ] Y) (hB : Function.Surjective B),
      (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C (u,a)))).IsInvertible →
      Function.Surjective (fderiv ℝ (fun w => (supportedRankKernelGraph B hB (C (w,a)),second (w,a))) u)) :
    ∃ δ > (0 : ℝ), ∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) δ → ∀ a (ha : a∈K),
      let E := measuredStressCoefficientFrame (held a) (frame a) (hker a ha) (hi a ha)
      measuredSignedPatchConclusion (measuredHeldForms basis (held a)) (measuredHeldResidual basis (held a)
        ((C (u,a)).toLinearMap.comp E.symm.toLinearMap)) (β a) (mask a) n J b e l := by
  classical
  let «D» : Set (Raw × Mark) := univ ×ˢ U
  have hD : IsOpen «D» := isOpen_univ.prod hU
  obtain ⟨s,rad,r,hr,cover,_,hpiv⟩ := compact_reference_pivot_cover C (0:Raw) K hK
    (fun a ha => (hC.continuousOn (0,a) ⟨mem_univ _,hKU ha⟩).continuousAt (hD.mem_nhds ⟨mem_univ _,hKU ha⟩)) hseed
  let δ := min r ρ
  have hX : finrank ℝ Cov=n := installed_cotangent_finrank basis
  let F := fun z : Mark × V => frame z.1
  let read := fun _ : Mark × V => basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  let O : Set (Mark × V) := U ×ˢ univ
  let G := fun (x : K) (z : Raw × Mark) =>
    (supportedRankKernelGraph (C (0,x.val)) (hseed x x.property) (C z),second z)
  let Ω (x : K) := {z : Raw × Mark | z∈«D» ∧
    (supportedKernelRightBlock (supportedRankKernelChartOperator (C (0,x.val)) (hseed x x.property) (C z))).IsInvertible ∧
    Function.Surjective (fderiv ℝ (fun q => G x (q,z.2)) z.1)}
  have reg (x : K) : IsOpen (Ω x) ∧ ContDiffOn ℝ ∞ (G x) (Ω x) :=
    exact_column_submersion_open (C (0,x.val)) (hseed x x.property) «D» hD C second hC hsecond
  let good := fun (x : ↥s) (q : Raw) => ∀ a (ha : a∈K), (q,a)∈Ω x.val →
    let E := measuredStressCoefficientFrame (held a) (frame a) (hker a ha) (hi a ha)
    measuredSignedPatchConclusion (measuredHeldForms basis (held a)) (measuredHeldResidual basis (held a)
      ((C (q,a)).toLinearMap.comp E.symm.toLinearMap)) (β a) (mask a) n J b e l
  have hg (x : ↥s) : ∀ᵐ q : Raw, good x q := by
    obtain ⟨ho,hs⟩ := reg x.val
    have h := ae_original_measured_signed_group_patches (b := b) (e := e) c hc hn hJ (C (0,(x.val : Mark)))
      (hseed x.val x.val.property) F read (fun z : Mark × V => β z.1) (fun z : Mark × V => mask z.1)
      hX hZ hY hM O (hU.prod isOpen_univ)
      (hframe.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)) contDiffOn_const
      (fun i => (hβ i).comp contDiff_fst.contDiffOn (fun _ hz => hz.1))
      (fun i => (hmask i).comp contDiff_fst.contDiffOn (fun _ hz => hz.1))
      (Ω x.val) ho C second (fun _ hz => hz.2.1) hs (fun _ hz => hz.2.2) hl
    filter_upwards [h] with q hq
    intro a ha hz
    exact hq a hz ⟨hKU ha,mem_univ _⟩ basis (held a) rfl (hker a ha) (hi a ha)
  refine ⟨δ,lt_min hr hρ,?_⟩
  filter_upwards [ae_all_iff.mpr hg] with q hq
  intro hball a ha
  obtain ⟨x,hx,hpart⟩ := cover a ha
  have qr : q∈Metric.closedBall (0:Raw) r := Metric.mem_closedBall.mpr
    ((Metric.mem_closedBall.mp hball).trans (min_le_left _ _))
  have qρ : q∈Metric.closedBall (0:Raw) ρ := Metric.mem_closedBall.mpr
    ((Metric.mem_closedBall.mp hball).trans (min_le_right _ _))
  have hp := hpiv x hx q qr a hpart
  exact hq ⟨x,hx⟩ a ha ⟨⟨mem_univ _,hKU ha⟩,hp,hgraph q qρ a ha _ (hseed x x.property) hp⟩

end CriticalEmbedding.SignedPencils.P03
#print axioms CriticalEmbedding.SignedPencils.P03.ae_exact_columns_on_compact
