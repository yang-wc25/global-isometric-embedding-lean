import CriticalEmbedding.SignedPencils.P03.RegisteredMaterialGroupPatch
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A uniform raw-derivative margin on the registered material charts

Use all rotation directions in the original raw parameter space. A compact
set of raw parameters and slow marks gives a single interval of physical
scales, a single open neighborhood of the compact set and a positive
operator-norm margin for the raw partial derivative. The physical scale
is fixed before the measured election takes place.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress CriticalEmbedding.Endpoint
open CriticalEmbedding.SignedPencils.P04
open scoped ContDiff InnerProductSpace BigOperators

private local instance (priority := 2200) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2200) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace

private local instance (priority := 2200) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Dist (E →L[ℝ] F) :=
  (ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := F)).toDist

section CompactMargin

variable {Q M Y : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Restriction of a smooth family's derivative in `(scale,raw,mark)` to
its raw factor. The scale and the slow mark are held fixed. -/
private theorem raw_partial_derivative
    (G : ℝ × (Q × M) → Y) (w : ℝ × (Q × M)) (hg : DifferentiableAt ℝ G w) :
    fderiv ℝ (fun b => G (w.1,(b,w.2.2))) w.2.1 =
      (fderiv ℝ G w).comp ((ContinuousLinearMap.inr ℝ ℝ (Q × M)).comp (ContinuousLinearMap.inl ℝ Q M)) := by
  let L := (ContinuousLinearMap.inr ℝ ℝ (Q × M)).comp (ContinuousLinearMap.inl ℝ Q M)
  have hs : HasFDerivAt (fun b : Q => (w.1,(b,w.2.2))) L w.2.1 := by
    convert (hasFDerivAt_const (𝕜 := ℝ) w.1 w.2.1).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) w.2.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) w.2.2 w.2.1)) using 1
    apply ContinuousLinearMap.ext
    intro b
    rfl
  exact (hg.hasFDerivAt.comp w.2.1 hs).fderiv

/-- Positive uniform tolerances for both the scale and the raw derivative.
The target dimension and the slow parameters are those of the original
problem. The conclusion includes the open raw/mark domain used for a.e.
selection after the scale has been fixed. -/
theorem compact_raw_submersion_margin
    (K : Set (Q × M)) (hK : IsCompact K) (O : Set (ℝ × (Q × M))) (hO : IsOpen O)
    (hKO : ∀ z∈K, (0,z)∈O) (G : ℝ × (Q × M) → Y) (hG : ContDiffOn ℝ ∞ G O)
    (hsub : ∀ z∈K, Function.Surjective (fderiv ℝ (fun b => G (0,(b,z.2))) z.1)) :
    ∃ δ>0, ∃ η>0, ∃ U : Set (Q × M), IsOpen U ∧ K⊆U ∧
      ∀ t ∈ Metric.ball (0 : ℝ) δ, (∀ z∈U, (t,z)∈O) ∧ ContDiffOn ℝ ∞ (fun z => G (t,z)) U ∧
        ∀ z∈U, ∀ T : Q →L[ℝ] Y, dist T (fderiv ℝ (fun b => G (t,(b,z.2))) z.1) < η →
          Function.Surjective T := by
  let iQ := (ContinuousLinearMap.inr ℝ ℝ (Q × M)).comp (ContinuousLinearMap.inl ℝ Q M)
  let P := fun w : ℝ × (Q × M) => (fderiv ℝ G w).comp iQ
  have hP : ContinuousOn P O := (hG.continuousOn_fderiv_of_isOpen hO (by simp)).clm_comp continuousOn_const
  let K₀ := ({0} : Set ℝ) ×ˢ K
  have hK₀ : IsCompact K₀ := isCompact_singleton.prod hK
  have h0 : K₀ ⊆ O := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have ht0 : t=0 := ht
    subst t
    exact hKO z hz
  have hder (w : ℝ × (Q × M)) (hw : w∈O) :
      fderiv ℝ (fun b => G (w.1,(b,w.2.2))) w.2.1=P w :=
    raw_partial_derivative G w ((hG.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp))
  have honto : MapsTo P K₀ {T : Q →L[ℝ] Y | Function.Surjective T} := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have ht0 : t=0 := ht
    subst t
    change Function.Surjective (P (0,z))
    rw [← hder (0,z) (hKO z hz)]
    exact hsub z hz
  obtain ⟨η,hη,V,hV,hthick⟩ := hK₀.exists_thickening_image_subset
    isOpen_surjective_finite_target (fun w hw => hP.continuousAt (hO.mem_nhds (h0 hw))) honto
  obtain ⟨V₀,hV₀,hKV,hVV⟩ := mem_nhdsSet_iff_exists.mp hV
  have hinside : K₀ ⊆ O∩V₀ := fun w hw => ⟨h0 hw,hKV hw⟩
  obtain ⟨A,U,hA,hU,hA₀,hKU,hAU⟩ := generalized_tube_lemma isCompact_singleton hK (hO.inter hV₀) hinside
  obtain ⟨δ,hδ,hδA⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds (hA₀ (mem_singleton 0)))
  refine ⟨δ,hδ,η,hη,U,hU,hKU,?_⟩
  intro t ht
  have hc (z : Q × M) (hz : z∈U) : (t,z)∈O∩V₀ := hAU ⟨hδA ht,hz⟩
  refine ⟨fun z hz => (hc z hz).1,hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun z hz => (hc z hz).1),?_⟩
  intro z hz T hd
  apply hthick
  apply Metric.mem_thickening_iff.mpr
  exact ⟨P (t,z),⟨(t,z),hVV (hc z hz).2,rfl⟩,(hder (t,z) (hc z hz).1) ▸ hd⟩

end CompactMargin

section Graph

variable {Q M Z N V : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pass from the true zero-scale table to the perturbed graph and second
reading on a common open domain. The equality at zero scale is required
on the open slice and differentiated there, rather than only on K. -/
theorem compact_kernel_graph_second_margin
    (B : Z →L[ℝ] N) (hB : Function.Surjective B)
    (K : Set (Q × M)) (hK : IsCompact K) (O : Set (ℝ × (Q × M))) (hO : IsOpen O)
    (hKO : ∀ z∈K, (0,z)∈O)
    (C : ℝ × (Q × M) → Z →L[ℝ] N) (g : ℝ × (Q × M) → V)
    (hC : ContDiffOn ℝ ∞ C O) (hg : ContDiffOn ℝ ∞ g O)
    (model : Q × M → Z →L[ℝ] N) (second : Q × M → V)
    (hzero : ∀ z : Q × M, (0,z)∈O → C (0,z)=model z ∧ g (0,z)=second z)
    (hpiv : ∀ z∈K, (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (model z))).IsInvertible)
    (hsub : ∀ z∈K, Function.Surjective (fderiv ℝ
      (fun b => (supportedRankKernelGraph B hB (model (b,z.2)), second (b,z.2))) z.1)) :
    ∃ δ>0, ∃ η>0, ∃ U : Set (Q × M), IsOpen U ∧ K⊆U ∧ ∀ t∈Metric.ball (0 : ℝ) δ,
      (∀ z∈U, (t,z)∈O ∧ (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C (t,z)))).IsInvertible) ∧
      ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph B hB (C (t,z)),g (t,z))) U ∧
      ∀ z∈U, ∀ T : Q →L[ℝ] ((B.ker →L[ℝ] B.kerᗮ) × V),
        dist T (fderiv ℝ (fun b => (supportedRankKernelGraph B hB (C (t,(b,z.2))),g (t,(b,z.2)))) z.1) < η →
          Function.Surjective T := by
  let L : (Z →L[ℝ] N) →L[ℝ] (B.kerᗮ →L[ℝ] B.kerᗮ) :=
    supportedKernelRightBlock.comp (supportedRankKernelChartOperator B hB)
  let W := O ∩ (fun w => L (C w)) ⁻¹' {A | A.IsInvertible}
  have hW : IsOpen W := (L.continuous.comp_continuousOn hC.continuousOn).isOpen_inter_preimage
    hO ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hKW (z : Q × M) (hz : z∈K) : (0,z)∈W := by
    refine ⟨hKO z hz,?_⟩
    change (L (C (0,z))).IsInvertible
    rw [(hzero z (hKO z hz)).1]
    exact hpiv z hz
  let G := fun w : ℝ × (Q × M) => (supportedRankKernelGraph B hB (C w),g w)
  have hgraph : ContDiffOn ℝ ∞ (fun w => supportedRankKernelGraph B hB (C w)) W := by
    intro w hw
    obtain ⟨e,he⟩ := hw.2
    exact ((supportedKernelGraph_contDiffAt_of_rightBlock B hB (C w) e he.symm).comp w
      (hC.contDiffAt (hO.mem_nhds hw.1))).contDiffWithinAt
  have hG : ContDiffOn ℝ ∞ G W := hgraph.prodMk (hg.mono inter_subset_left)
  have hG₀ (z : Q × M) (hz : z∈K) : Function.Surjective (fderiv ℝ (fun b => G (0,(b,z.2))) z.1) := by
    have hnear : ∀ᶠ b in 𝓝 z.1, ((0 : ℝ),(b,z.2))∈O :=
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt.eventually (hO.mem_nhds (hKO z hz))
    have heq : (fun b => G (0,(b,z.2))) =ᶠ[𝓝 z.1]
        (fun b => (supportedRankKernelGraph B hB (model (b,z.2)),second (b,z.2))) := by
      filter_upwards [hnear] with b hb
      obtain ⟨hc,hs⟩ := hzero (b,z.2) hb
      simp only [G,hc,hs]
    rw [heq.fderiv_eq]
    exact hsub z hz
  exact compact_raw_submersion_margin K hK W hW hKW G hG hG₀

end Graph

section Columns

variable {n q m s v d p : ℕ} {F Y Reg Lab Donor Copy Z : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q m s v d p
local notation "Col" => Fin (Nat.choose (n + 1) 2)

/-- The residual coordinate of the original material/Fourier column. -/
def registeredPrimitiveResidual (A : Data) (h : Col) : Y :=
  (A.split (A.output (registeredMaterialColumn A.window A.old A.rows A.slots A.primal
    A.coefficients A.first A.point h))).2

theorem registeredPrimitiveResidual_single (A : Data) (h : Col) :
    A.residual (Pi.single h 1)=registeredPrimitiveResidual A h := by
  let c := registeredMaterialColumn A.window A.old A.rows A.slots A.primal A.coefficients A.first A.point
  have hs : registeredMaterialStack A.output c (Pi.single h 1) = A.output (c h) := by
    simp [registeredMaterialStack,LinearMap.sum_apply,Pi.single_apply]
  exact congrArg (fun x => (A.split x).2) hs

/-- The compression reconstructed from all primitive residual columns.
The coefficient frame may vary together with the columns. -/
def registeredColumnCompression {k : ℕ} (J : Z →L[ℝ] (Fin k → ℝ)) (col : Fin k → Y) : Z →L[ℝ] Y :=
  ∑ i, ((ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).comp J).smulRight (col i)

theorem registeredResidualCompression_eq_columns (A : Data) (J : Z →L[ℝ] PencilStressCoordinates n) :
    registeredResidualCompression A J = registeredColumnCompression J (registeredPrimitiveResidual A) := by
  apply ContinuousLinearMap.ext
  intro x
  have he : ∑ i : Col, (J x i) • Pi.single i (1 : ℝ) = J x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have hsum := congrArg A.residual he.symm
  change A.residual (J x)=_
  calc
    A.residual (J x) = ∑ i : Col, (J x i) • A.residual (Pi.single i 1) := by
      simpa only [map_sum,map_smul] using hsum
    _ = registeredColumnCompression J (registeredPrimitiveResidual A) x := by
      simp only [registeredColumnCompression,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,registeredPrimitiveResidual_single]

variable {Q M V : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A true zero-scale comparison only needs the finitely many registered
primitive columns in the common target coordinates. Smoothness is joint
in scale, original raw rotation and material mark. It gives the original
raw Schur-graph submersion for each fixed sufficiently small scale and
on a common open raw/mark domain containing the specified compact set. -/
theorem registered_primitive_kernel_graph_submersion
    (B : Z →L[ℝ] Y) (hB : Function.Surjective B)
    (K : Set (Q × M)) (hK : IsCompact K) (O : Set (ℝ × (Q × M))) (hO : IsOpen O)
    (hKO : ∀ z∈K, (0,z)∈O)
    (A : ℝ × (Q × M) → Data) (J : ℝ × (Q × M) → Z →L[ℝ] PencilStressCoordinates n)
    (vel : ℝ × (Q × M) → V) (hJ : ContDiffOn ℝ ∞ J O) (hv : ContDiffOn ℝ ∞ vel O)
    (hc : ∀ i : Col, ContDiffOn ℝ ∞ (fun w => registeredPrimitiveResidual (A w) i) O)
    (J₀ : Q × M → Z →L[ℝ] PencilStressCoordinates n) (col₀ : Q × M → Col → Y) (v₀ : Q × M → V)
    (hzero : ∀ z : Q × M, (0,z)∈O → J (0,z)=J₀ z ∧ vel (0,z)=v₀ z ∧
      ∀ i, registeredPrimitiveResidual (A (0,z)) i=col₀ z i)
    (hpiv : ∀ z∈K, (supportedKernelRightBlock (supportedRankKernelChartOperator B hB
      (registeredColumnCompression (J₀ z) (col₀ z)))).IsInvertible)
    (hsub : ∀ z∈K, Function.Surjective (fderiv ℝ (fun b => (supportedRankKernelGraph B hB
      (registeredColumnCompression (J₀ (b,z.2)) (col₀ (b,z.2))),v₀ (b,z.2))) z.1)) :
    let C := fun w => registeredResidualCompression (A w) (J w)
    ∃ δ>0, ∃ η>0, ∃ U : Set (Q × M), IsOpen U ∧ K⊆U ∧ ∀ t : ℝ, 0<t → t<δ →
      (∀ z∈U, (t,z)∈O ∧ (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C (t,z)))).IsInvertible) ∧
      ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph B hB (C (t,z)),vel (t,z))) U ∧
      ∀ z∈U,
        let T := fderiv ℝ (fun b => (supportedRankKernelGraph B hB (C (t,(b,z.2))),vel (t,(b,z.2)))) z.1
        Function.Surjective T ∧ ∀ T' : Q →L[ℝ] ((B.ker →L[ℝ] B.kerᗮ) × V), dist T' T<η → Function.Surjective T' := by
  intro C
  have hfull : ContDiffOn ℝ ∞ C O := by
    have he : C = fun w => registeredColumnCompression (J w) (registeredPrimitiveResidual (A w)) :=
      funext fun w => registeredResidualCompression_eq_columns (A w) (J w)
    rw [he]
    apply ContDiffOn.sum
    intro i _
    have hr : ContDiffOn ℝ ∞ (fun w => (ContinuousLinearMap.proj i : PencilStressCoordinates n →L[ℝ] ℝ).comp (J w)) O :=
      contDiffOn_const.clm_comp hJ
    exact ((ContinuousLinearMap.smulRightL ℝ Z Y).contDiff.comp_contDiffOn hr).clm_apply (hc i)
  have hbase (z : Q × M) (hz : (0,z)∈O) : C (0,z)=registeredColumnCompression (J₀ z) (col₀ z) ∧
      vel (0,z)=v₀ z := by
    obtain ⟨hj,hv₀,hc₀⟩ := hzero z hz
    refine ⟨?_,hv₀⟩
    change registeredResidualCompression (A (0,z)) (J (0,z))=_
    rw [registeredResidualCompression_eq_columns,hj,funext hc₀]
  obtain ⟨δ,hδ,η,hη,U,hU,hKU,hall⟩ := compact_kernel_graph_second_margin B hB K hK O hO hKO C vel
    hfull hv (fun z => registeredColumnCompression (J₀ z) (col₀ z)) v₀ hbase hpiv hsub
  refine ⟨δ,hδ,η,hη,U,hU,hKU,?_⟩
  intro t ht hlt
  have hball : t ∈ Metric.ball (0 : ℝ) δ := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht] using hlt
  obtain ⟨hdom,hsmooth,hnear⟩ := hall t hball
  refine ⟨hdom,hsmooth,?_⟩
  intro z hz T
  exact ⟨hnear z hz T (by simpa only [dist_self] using hη),hnear z hz⟩

end Columns

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.compact_raw_submersion_margin
#print axioms CriticalEmbedding.SignedPencils.P03.registeredResidualCompression_eq_columns
#print axioms CriticalEmbedding.SignedPencils.P03.registered_primitive_kernel_graph_submersion
