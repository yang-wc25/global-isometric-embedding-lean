import CriticalEmbedding.SignedPencils.P03.RegisteredSubmersionMargin

/-!
# Fixing the physical scale before electing the original rotation

The same compact raw ball and material marks are used for the primitive
column comparison and for the final election. Every sufficiently small
fixed positive scale allows an original rotation in any requested smaller
ball, retaining any earlier full-measure property of that rotation.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.SignedPencils.P04
open scoped ContDiff MeasureTheory InnerProductSpace

variable {n q m s v d p raw : ℕ} {S F Y Reg Lab Donor Copy Z V M I : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype Lab] [Fintype Donor] [Fintype Copy] [Fintype I]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q m s v d p
local notation "Col" => Fin (Nat.choose (n+1) 2)
local notation "Cov" => StrongDual ℝ (EuclideanSpace ℝ (Fin n))
local notation "Raw" => RealChartSpace raw

/-- Compact marks need only the reference zero-scale graph submersion and
its finite primitive-column comparison. The raw regularity of the actual
registered table is derived, and the signed election uses precisely the
same fixed scale, original mark, stress and terminal labels. -/
theorem registered_scale_elects_original_groups {J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n)
    (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ)) (j : S ≃ₗ[ℝ] SymmetricSquare (EuclideanSpace ℝ (Fin n)))
    (B : Z →L[ℝ] Y) (hB : Function.Surjective B)
    (q₀ : Raw) (radius : ℝ) (hRadius : 0<radius) (marks : Set M) (hmarks : IsCompact marks)
    (O : Set (ℝ × (Raw × M))) (hO : IsOpen O)
    (hcore : ∀ q'∈Metric.closedBall q₀ radius, ∀ a∈marks, ((0 : ℝ),(q',a))∈O)
    (A : ℝ × (Raw × M) → Data) (vel : ℝ × (Raw × M) → V) (hvel : ContDiffOn ℝ ∞ vel O)
    (J₀ : Raw × M → Z →L[ℝ] PencilStressCoordinates n) (col₀ : Raw × M → Col → Y) (v₀ : Raw × M → V)
    (frame : ℝ × (M × V) → Z →L[ℝ] PencilStressCoordinates n)
    (read : ℝ → M × V → Cov →L[ℝ] (Fin n → ℝ))
    (β : ℝ → M × V → I → Cov) (mask : ℝ → M × V → I → ℝ)
    (hZ : finrank ℝ Z=n+(n-1)) (hY : finrank ℝ Y=n-1) (hdm : finrank ℝ M≤n+1+n/20)
    (U : Set (M × V)) (hU : IsOpen U) (hl : l≤n/20)
    (himage : ∀ w∈O, (w.2.2,vel w)∈U) (hf : ContDiffOn ℝ ∞ frame ((univ : Set ℝ) ×ˢ U))
    (hr : ∀ t, ContDiffOn ℝ ∞ (read t) U)
    (hβ : ∀ t i, ContDiffOn ℝ ∞ (fun z => β t z i) U) (hmask : ∀ t i, ContDiffOn ℝ ∞ (fun z => mask t z i) U)
    (hcol : ∀ i : Col, ContDiffOn ℝ ∞ (fun w => registeredPrimitiveResidual (A w) i) O)
    (hzero : ∀ z : Raw × M, (0,z)∈O → frame (0,z.2,vel (0,z))=J₀ z ∧ vel (0,z)=v₀ z ∧
      ∀ i, registeredPrimitiveResidual (A (0,z)) i=col₀ z i)
    (hpiv : ∀ q'∈Metric.closedBall q₀ radius, ∀ a∈marks,
      (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (registeredColumnCompression (J₀ (q',a)) (col₀ (q',a))))).IsInvertible)
    (hsub : ∀ q'∈Metric.closedBall q₀ radius, ∀ a∈marks, Function.Surjective (fderiv ℝ
      (fun u => (supportedRankKernelGraph B hB (registeredColumnCompression (J₀ (u,a)) (col₀ (u,a))),v₀ (u,a))) q')) :
    ∃ δ>0, ∀ t : ℝ, 0<t → t<δ → ∀ r>0, ∀ prior : Raw → Prop, (∀ᵐ u, prior u) →
      ∃ u ∈ Metric.ball q₀ (min r radius), prior u ∧ ∀ a∈marks,
        let w := (t,u,a)
        let z := (a,vel w)
        read t z=(terminalCovectorBasis (A w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
        (frame (t,z)).range=(A w).held.ker → Function.Injective (frame (t,z)) →
        RegisteredMaterialGroupConclusion (A w) j (β t z) (mask t z) J b e l := by
  classical
  let K := Metric.closedBall q₀ radius ×ˢ marks
  have hK : IsCompact K := (isCompact_closedBall q₀ radius).prod hmarks
  let F := fun w : ℝ × (Raw × M) => frame (w.1,w.2.2,vel w)
  have hF : ContDiffOn ℝ ∞ F O := hf.comp
    (contDiff_fst.contDiffOn.prodMk ((contDiff_snd.comp contDiff_snd).contDiffOn.prodMk hvel))
    (fun w hw => ⟨mem_univ _,himage w hw⟩)
  have sliced (t : ℝ) : ContDiffOn ℝ ∞ (fun z => frame (t,z)) U :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨mem_univ _,hz⟩)
  obtain ⟨δ,hδ,η,hη,«D»,hD,hKD,hm⟩ := registered_primitive_kernel_graph_submersion B hB K hK O hO
    (fun z hz => hcore z.1 hz.1 z.2 hz.2) A F vel hF hvel hcol J₀ col₀ v₀ hzero
    (fun z hz => hpiv z.1 hz.1 z.2 hz.2) (fun z hz => hsub z.1 hz.1 z.2 hz.2)
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ r hradius prior hprior
  obtain ⟨hdom,hΨ,honto⟩ := hm t ht htδ
  have hall := ae_registered_material_group_patches (J := J) (b := b) (e := e) c hc hn hJ j B hB
    (fun z => A (t,z)) (fun z => frame (t,z)) (read t) (β t) (mask t) (fun z => vel (t,z))
    hZ hY hdm U hU (sliced t) (hr t) (hβ t) (hmask t) «D» hD hl (fun z hz => (hdom z hz).2)
    hΨ (fun z hz => (honto z hz).1)
  have hne : (Metric.ball q₀ (min r radius)).Nonempty := ⟨q₀,Metric.mem_ball_self (lt_min hradius hRadius)⟩
  obtain ⟨u,hu,huprior,huall⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.isOpen_ball.measure_pos volume hne).ne' (ae_restrict_of_ae (hprior.and hall))
  refine ⟨u,hu,huprior,?_⟩
  intro a ha
  have hball : u ∈ Metric.closedBall q₀ radius :=
    Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hu).le.trans (min_le_right _ _))
  have hza : (u,a)∈«D» := hKD ⟨hball,ha⟩
  exact huall a hza (himage _ (hdom (u,a) hza).1)

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.registered_scale_elects_original_groups
