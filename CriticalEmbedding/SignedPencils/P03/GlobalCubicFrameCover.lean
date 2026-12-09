import CriticalEmbedding.SignedPencils.P03.VariableCubicGrassmannAtlas

/-!
# A countable cover while all four right frames vary

The open samples live in one fixed ambient space of ordered columns.
The projection of those columns along the chosen complement gives the
change of basis into a local Grassmann chart. The formula applies to
every nearby original frame, even when it belongs to a different
residual or its vectors have a different normalization.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set Filter Topology SignedPencilScratch MeasureTheory
open scoped ContDiff MeasureTheory

section FrameOperators

variable {A K X H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem framePostcomp_smooth (p : X →L[ℝ] H) (col : A →L[ℝ] (K →L[ℝ] X)) :
    ContDiff ℝ ∞ (fun v => p.comp (col v)) :=
  (((ContinuousLinearMap.compL ℝ K X H) p).comp col).contDiff

private theorem frameSlopeField_smooth [FiniteDimensional ℝ K]
    (p : X →L[ℝ] K) (q : X →L[ℝ] H) (col : A →L[ℝ] (K →L[ℝ] X)) :
    ContDiffOn ℝ ∞ (fun v => (q.comp (col v)).comp (p.comp (col v)).inverse)
      {v | (p.comp (col v)).IsInvertible} := by
  let block (v : A) : K →L[ℝ] K := p.comp (col v)
  have hb : ContDiff ℝ ∞ block := framePostcomp_smooth p col
  intro v hv
  have hinv : (block v).IsInvertible := hv
  have outer : ContDiffAt ℝ ∞
      (ContinuousLinearMap.inverse : (K →L[ℝ] K) → (K →L[ℝ] K)) (block v) :=
    hinv.contDiffAt_map_inverse
  have inner : ContDiffAt ℝ ∞ (fun w => (block w).inverse) v := outer.comp v hb.contDiffAt
  exact ((framePostcomp_smooth q col).contDiffAt.clm_comp inner).contDiffWithinAt

end FrameOperators

section Plane

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} (D H : Submodule ℝ X) (h : IsCompl D H) (b : Basis (Fin r) ℝ D)

private def frameExpansion : (Fin r → X) ≃L[ℝ] (D →L[ℝ] X) :=
  ((b.constr (M' := X) ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private theorem frameExpansion_basis (v : Fin r → X) (i : Fin r) :
    frameExpansion D b v (b i) = v i := by
  change b.constr ℝ v (b i) = v i
  simp

private theorem frameExpansion_center :
    frameExpansion D b (fun j => (b j : X)) = D.subtypeL := by
  suffices he : (frameExpansion D b (fun j => (b j : X))).toLinearMap = D.subtype from
    ContinuousLinearMap.ext (fun x => DFunLike.congr_fun he x)
  exact b.ext fun j => frameExpansion_basis D b _ j

private def framePivotBlock (v : Fin r → X) : D →L[ℝ] D :=
  (D.projectionOnto H h).toContinuousLinearMap.comp (frameExpansion D b v)

private theorem framePivotBlock_smooth : ContDiff ℝ ∞ (framePivotBlock D H h b) := by
  unfold framePivotBlock
  exact framePostcomp_smooth (D.projectionOnto H h).toContinuousLinearMap
    (frameExpansion D b).toContinuousLinearMap

def rightFramePivotDomain : Set (Fin r → X) :=
  {v | (framePivotBlock D H h b v).IsInvertible}

theorem rightFramePivotDomain_open : IsOpen (rightFramePivotDomain D H h b) :=
  ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (framePivotBlock_smooth D H h b).continuous

private theorem framePivotBlock_center :
    framePivotBlock D H h b (fun j => (b j : X)) = ContinuousLinearMap.id ℝ D := by
  unfold framePivotBlock
  rw [frameExpansion_center]
  exact ContinuousLinearMap.ext (D.projectionOnto_apply_left h)

theorem rightFramePivotDomain_center : (fun j => (b j : X)) ∈ rightFramePivotDomain D H h b := by
  change (framePivotBlock D H h b _).IsInvertible
  rw [framePivotBlock_center]
  exact ⟨ContinuousLinearEquiv.refl ℝ D,rfl⟩

/-- The slope is obtained from the actual columns by taking the second
projection and dividing by the first. -/
def rightFramePivotSlope (v : Fin r → X) : D →L[ℝ] H :=
  ((H.projectionOnto D h.symm).toContinuousLinearMap.comp (frameExpansion D b v)).comp
    (framePivotBlock D H h b v).inverse

theorem rightFramePivotSlope_smooth :
    ContDiffOn ℝ ∞ (rightFramePivotSlope D H h b) (rightFramePivotDomain D H h b) := by
  unfold rightFramePivotSlope rightFramePivotDomain framePivotBlock
  exact frameSlopeField_smooth (D.projectionOnto H h).toContinuousLinearMap
    (H.projectionOnto D h.symm).toContinuousLinearMap (frameExpansion D b).toContinuousLinearMap

theorem rightFramePivotSlope_center : rightFramePivotSlope D H h b (fun j => (b j : X)) = 0 := by
  unfold rightFramePivotSlope
  rw [frameExpansion_center]
  apply ContinuousLinearMap.ext
  intro x
  exact Submodule.projectionOnto_apply_right h.symm _

/-- The original graph range equals the span of the original columns
throughout the pivot domain. No independence assumption on a different
set of vectors enters the identity. -/
theorem rightFramePivotSlope_span (v : Fin r → X) (hv : v ∈ rightFramePivotDomain D H h b) :
    (algebraicGraphLift D H (rightFramePivotSlope D H h b v).toLinearMap).range =
      span ℝ (range v) := by
  let T := frameExpansion D b v
  let A := framePivotBlock D H h b v
  let g := rightFramePivotSlope D H h b v
  have hA : A.IsInvertible := hv
  have he (z : D) : algebraicGraphLift D H g.toLinearMap (A z) = T z := by
    change (A z : X) + ((H.projectionOnto D h.symm (T (A.inverse (A z)))) : X) = T z
    rw [hA.inverse_apply_self]
    exact Submodule.projection_add_projection_eq_self h (T z)
  obtain ⟨e,heq⟩ := hA
  have hs : Function.Surjective A := by rw [← heq]; exact e.surjective
  have hR : (algebraicGraphLift D H g.toLinearMap).range = T.range := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨w,rfl⟩ := hs x
      exact ⟨w,(he w).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨A x,he x⟩
  rw [hR]
  have he' : v = T ∘ b := funext fun j => (frameExpansion_basis D b v j).symm
  rw [he']
  change T.toLinearMap.range = span ℝ (range (T.toLinearMap ∘ b))
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]

private def frameSlopeCoordinates :
    (D →L[ℝ] H) ≃L[ℝ] RealRowCoordinates (D →ₗ[ℝ] H) :=
  (LinearMap.toContinuousLinearMap.symm.trans (realRowCoordinates (D →ₗ[ℝ] H))).toContinuousLinearEquiv

end Plane

section Four

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} (piv : Fin 4 → CubicWitnessPivot X ℝ)
    (D : Fin 4 → Submodule ℝ X) (b : (i : Fin 4) → Basis (Fin r) ℝ (D i))

abbrev AmbientRightFrameAxes (r : ℕ) :=
  ((i : Fin 4) → RealRowCoordinates (piv i).read.ker) × (Fin 4 → Fin r → X)

def originalRightFrameDirections (z : AmbientRightFrameAxes piv r) (i : Fin 4) : X :=
  (piv i).chart ((realRowCoordinates (piv i).read.ker).symm (z.1 i))

private def frameAxesOpen : Set (AmbientRightFrameAxes piv r) :=
  ⋂ i, (fun z : AmbientRightFrameAxes piv r => z.2 i) ⁻¹'
    rightFramePivotDomain (D i) (fourRightPlaneComplement D i) (fourRightPlaneComplement_isCompl D i) (b i)

private def decodeFrameAxes (z : AmbientRightFrameAxes piv r) : FourCubicAxes piv D :=
  (z.1,fun i => frameSlopeCoordinates (D i) (fourRightPlaneComplement D i)
    (rightFramePivotSlope (D i) (fourRightPlaneComplement D i) (fourRightPlaneComplement_isCompl D i) (b i) (z.2 i)))

private theorem frameAxesOpen_open : IsOpen (frameAxesOpen piv D b) := by
  apply isOpen_iInter_of_finite
  intro i
  exact (rightFramePivotDomain_open _ _ _ _).preimage (by fun_prop)

private theorem frameAxesOpen_center (t : (i : Fin 4) → RealRowCoordinates (piv i).read.ker) :
    (t,fun i j => (b i j : X)) ∈ frameAxesOpen piv D b :=
  mem_iInter.mpr (fun i => rightFramePivotDomain_center _ _ _ _)

private theorem decodeFrameAxes_continuousOn :
    ContinuousOn (decodeFrameAxes piv D b) (frameAxesOpen piv D b) := by
  apply continuous_fst.continuousOn.prodMk
  apply continuousOn_pi.mpr
  intro i
  exact (frameSlopeCoordinates (D i) (fourRightPlaneComplement D i)).continuous.comp_continuousOn
    ((rightFramePivotSlope_smooth _ _ _ (b i)).continuousOn.comp (by fun_prop)
      (fun _ hz => mem_iInter.mp hz i))

private theorem decodeFrameAxes_center (t : (i : Fin 4) → RealRowCoordinates (piv i).read.ker) :
    decodeFrameAxes piv D b (t,fun i j => (b i j : X)) = (t,0) := by
  apply Prod.ext
  · rfl
  · funext i
    change frameSlopeCoordinates (D i) (fourRightPlaneComplement D i)
      (rightFramePivotSlope (D i) (fourRightPlaneComplement D i)
        (fourRightPlaneComplement_isCompl D i) (b i) (fun j => (b i j : X))) = 0
    rw [rightFramePivotSlope_center,map_zero]

/-- A nominated open set of direction/Grassmann axes around the
original frame center pulls back to an open neighborhood in the common
ambient space of ordered right frames. On it the recovered directions
are unchanged and all four recovered spans are exactly the originals. -/
theorem lift_four_right_frame_neighborhood
    (t : (i : Fin 4) → RealRowCoordinates (piv i).read.ker)
    (U : Set (FourCubicAxes piv D)) (hU : IsOpen U) (ht : (t,0) ∈ U) :
    ∃ O : Set (AmbientRightFrameAxes piv r), IsOpen O ∧
      (t,fun i j => (b i j : X)) ∈ O ∧ ∀ z ∈ O, ∃ s ∈ U,
        (∀ i, movingCubicDirection piv D s i = originalRightFrameDirections piv z i) ∧
        (∀ i, span ℝ (range (movingCubicRight piv D b s i)) = span ℝ (range (z.2 i))) := by
  let f := decodeFrameAxes piv D b
  let O := frameAxesOpen piv D b ∩ f ⁻¹' U
  have hopen : IsOpen O := (decodeFrameAxes_continuousOn piv D b).isOpen_inter_preimage
    (frameAxesOpen_open piv D b) hU
  refine ⟨O,hopen,⟨frameAxesOpen_center piv D b t,?_⟩,?_⟩
  · change decodeFrameAxes piv D b _ ∈ U
    rwa [decodeFrameAxes_center]
  · intro z hz
    refine ⟨f z,hz.2,fun _ => rfl,?_⟩
    intro i
    let H := fourRightPlaneComplement D i
    let g := rightFramePivotSlope (D i) H (fourRightPlaneComplement_isCompl D i) (b i) (z.2 i)
    let L := algebraicGraphLift (D i) H g.toLinearMap
    have he : movingCubicRight piv D b (f z) i = L ∘ b i := by
      funext j
      change algebraicGraphLift _ _ ((realRowCoordinates _).symm (realRowCoordinates _ g.toLinearMap)) _ = L _
      rw [LinearEquiv.symm_apply_apply]
    rw [he,Set.range_comp,← Submodule.map_span,(b i).span_eq,Submodule.map_top]
    exact rightFramePivotSlope_span _ _ _ _ _ (mem_iInter.mp hz.1 i)

end Four

section Span

variable {I α X Y : Type*} [Fintype I] [Fintype α]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

/-- Replacing every basis by another basis of its own plane preserves
independence of all the original direction readings taken together. -/
theorem independent_readings_of_equal_spans (T : I → X →ₗ[ℝ] Y)
    (b c : I → α → X) (hs : ∀ i, span ℝ (range (b i)) = span ℝ (range (c i)))
    (hb : LinearIndependent ℝ (fun j : I × α => T j.1 (b j.1 j.2))) :
    LinearIndependent ℝ (fun j : I × α => T j.1 (c j.1 j.2)) := by
  let V := span ℝ (range (fun j : I × α => T j.1 (b j.1 j.2)))
  let S := span ℝ (range (fun j : I × α => T j.1 (c j.1 j.2)))
  have hsub : V ≤ S := by
    apply span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    have ha : span ℝ (range (c i)) ≤ S.comap (T i) := by
      apply span_le.mpr
      rintro _ ⟨t,rfl⟩
      exact subset_span ⟨(i,t),rfl⟩
    apply ha
    rw [← hs i]
    exact subset_span ⟨j,rfl⟩
  apply linearIndependent_iff_card_le_finrank_span.mpr
  exact (finrank_span_eq_card hb).symm.le.trans (finrank_mono hsub)

end Span

section Global

universe u

variable {X : Type u} {E J K H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup E] [Module ℝ E] [Fintype J]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) {n k : ℕ}
    (piv : Fin 4 → CubicWitnessPivot X ℝ) (pick : Fin 2 ↪ Fin 96)

local instance globalCubicFrameHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (axes : (K × H) ≃L[ℝ] CubicKernelCoordinates W)
    (coord : (FourCompletionSlots 96 k → ℝ) ≃L[ℝ] K)

private abbrev Domain := AmbientRightFrameAxes piv 96
private abbrev Dirs := Fin 4 → RealRowCoordinates X

/-- A single actual kernel, its measured graph, and the four actual
right bases. The common projection is retained at all subsequent
centers. -/
def originalFourFrameSample (C : W →ₗ[ℝ] E) (g : K →L[ℝ] H) (z : Domain piv) : Prop :=
  (originalGrassmannSection axes coord g).range = C.ker.map (cubicKernelCoordinatesEquiv W).toLinearMap ∧
    (∃ b : (i : Fin 4) → Basis (Fin 96) ℝ (rightAt W C (originalRightFrameDirections piv z i)),
      ∀ i j, z.2 i j = (b i j : X)) ∧
    LinearIndependent ℝ (fun j : FourCubicIndex 96 =>
      (W.subtype.flip (originalRightFrameDirections piv z j.1)).flip (z.2 j.1 j.2))

private theorem rightBasis_span (D : Submodule ℝ X) (b : Basis (Fin 96) ℝ D) :
    span ℝ (range (fun j => (b j : X))) = D := by
  change span ℝ (range (D.subtype ∘ b)) = D
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]

include pick in
private theorem local_original_frame_charts
    (hn : finrank ℝ X = n) (hW : finrank ℝ W = n+(n-1)) (hslots : 4*96+k=n)
    (hlarge : 100000 ≤ n) (hP : finrank ℝ P ≤ n/20)
    (e : (K →L[ℝ] H) ≃L[ℝ] RealChartSpace (n*(n-1)))
    (p b : ℕ) (hgen : ∀ T : Finset J, T.card=p → span ℝ (β '' (T : Set J))=⊤)
    (hbudget : b+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card=b → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J))=⊤)
    (z₀ : Domain piv) (C₀ : W →ₗ[ℝ] E) (g₀ : K →L[ℝ] H)
    (h₀ : originalFourFrameSample W piv axes coord C₀ g₀ z₀) :
    ∃ (N : Set (Domain piv)) (I : Type) (_ : Countable I) (m : I → ℕ)
      (O : ∀ i, Set (RealChartSpace (m i)))
      (par : ∀ i, RealChartSpace (m i) → RealChartSpace (n*(n-1)))
      (dir : ∀ i, RealChartSpace (m i) → Dirs (X := X)),
      IsOpen N ∧ z₀ ∈ N ∧ (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (par i) (O i) ∧
        ContDiffOn ℝ ∞ (dir i) (O i) ∧ m i+(n+1+n/20)<n*(n-1)+4*(n-1-96*96)) ∧
      ∀ z ∈ N, ∀ (C : W →ₗ[ℝ] E) (g : K →L[ℝ] H), originalFourFrameSample W piv axes coord C g z →
        (∃ L : (i : Fin 4) → Basis (Fin 96) ℝ (leftAt W C (originalRightFrameDirections piv z i)),
          LinearIndependent ℝ (fun j : FourCubicIndex 96 => (L j.1 j.2 : C.ker))) →
        (∀ i, Function.Surjective (intrinsicTerminalSchur W P C (originalRightFrameDirections piv z i))) →
        (∀ i, allPairsCubicFailure W C (originalRightFrameDirections piv z i) (fun j => (β j : X)) mask) →
          ∃ i t, t ∈ O i ∧ par i t = e g ∧ dir i t = fun j => realRowCoordinates X (originalRightFrameDirections piv z j) := by
  classical
  obtain ⟨hG,⟨B,hB⟩,hi⟩ := h₀
  let D := fun i => rightAt W C₀ (originalRightFrameDirections piv z₀ i)
  let s₀ : FourCubicAxes piv D := (z₀.1,0)
  have hu₀ (i) : movingCubicDirection piv D s₀ i = originalRightFrameDirections piv z₀ i := rfl
  have hv₀ (i j) : movingCubicRight piv D B s₀ i j = z₀.2 i j := by
    rw [hB]
    exact movingCubicRight_zero piv D B i j
  have hR (i : Fin 4) : span ℝ (range (movingCubicRight piv D B s₀ i)) =
      rightAt W C₀ (movingCubicDirection piv D s₀ i) := by
    rw [funext (hv₀ i),funext (hB i),hu₀]
    exact rightBasis_span _ _
  have hI₀ : LinearIndependent ℝ (fun j : FourCubicIndex 96 =>
      (W.subtype.flip (movingCubicDirection piv D s₀ j.1)).flip (movingCubicRight piv D B s₀ j.1 j.2)) := by
    simpa only [hu₀,hv₀] using hi
  obtain ⟨U,I,hI,m,O,par,dir,hU,hs,hd,_,hcov⟩ := actual_four_cubic_graph_fibers W P β mask piv D B pick
    hn hW hslots hlarge hP axes coord e s₀ C₀ g₀ hG hR hI₀ p b hgen hbudget herase
  obtain ⟨N,hN,hN₀,hread⟩ := lift_four_right_frame_neighborhood piv D B z₀.1 U hU hs
  refine ⟨N,I,hI,m,O,par,dir,hN,?_,hd,?_⟩
  · have he : (z₀.1,fun i j => (B i j : X)) = z₀ := Prod.ext rfl (funext fun i => (funext (hB i)).symm)
    rwa [he] at hN₀
  · intro z hz C g hsamp hL hσ hbad
    obtain ⟨hG,⟨B',hB'⟩,hLI⟩ := hsamp
    obtain ⟨s,hs,hu,hr⟩ := hread z hz
    have hright (i : Fin 4) : span ℝ (range (movingCubicRight piv D B s i)) =
        rightAt W C (movingCubicDirection piv D s i) := by
      rw [hr,funext (hB' i),hu]
      exact rightBasis_span _ _
    have hh := independent_readings_of_equal_spans
      (fun i => (W.subtype.flip (originalRightFrameDirections piv z i)).flip)
      z.2 (movingCubicRight piv D B s) (fun i => (hr i).symm) hLI
    have hdirs : movingCubicDirection piv D s = originalRightFrameDirections piv z := funext hu
    let hasLeftBasis (f : Fin 4 → X) : Prop :=
      ∃ L : (i : Fin 4) → Basis (Fin 96) ℝ (leftAt W C (f i)),
        LinearIndependent ℝ (fun j : FourCubicIndex 96 => (L j.1 j.2 : C.ker))
    have hleft : hasLeftBasis (movingCubicDirection piv D s) := (congrArg hasLeftBasis hdirs).mpr hL
    have hschur (i : Fin 4) : Function.Surjective (intrinsicTerminalSchur W P C (movingCubicDirection piv D s i)) :=
      (congrArg (fun x : X => Function.Surjective (intrinsicTerminalSchur W P C x)) (hu i)).mpr (hσ i)
    obtain ⟨L,hL⟩ := hleft
    obtain ⟨i,t,ht,hp,hd⟩ := hcov s hs C g hG hright (by simpa only [hu] using hh) L hL
      hschur (by simpa only [hu] using hbad)
    exact ⟨i,t,ht,hp,by simpa only [hu] using hd⟩

include pick in
/-- All original ordered right frames in this fixed affine direction
chart are covered at once. The countable centers are chosen before
taking the rotation fiber, so a single almost-everywhere set applies
to every eligible residual, frame and cubic failure in that chart. -/
theorem global_four_frame_graph_fibers
    (hn : finrank ℝ X = n) (hW : finrank ℝ W = n+(n-1)) (hslots : 4*96+k=n)
    (hlarge : 100000 ≤ n) (hP : finrank ℝ P ≤ n/20)
    (e : (K →L[ℝ] H) ≃L[ℝ] RealChartSpace (n*(n-1)))
    (p b : ℕ) (hgen : ∀ T : Finset J, T.card=p → span ℝ (β '' (T : Set J))=⊤)
    (hbudget : b+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card=b → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J))=⊤) :
    ∃ (I : Type u) (_ : Countable I) (m : I → ℕ) (O : ∀ i, Set (RealChartSpace (m i)))
      (par : ∀ i, RealChartSpace (m i) → RealChartSpace (n*(n-1)))
      (dir : ∀ i, RealChartSpace (m i) → Dirs (X := X)),
      (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (par i) (O i) ∧ ContDiffOn ℝ ∞ (dir i) (O i) ∧
        m i+(n+1+n/20)<n*(n-1)+4*(n-1-96*96)) ∧
      (∀ᵐ a : RealChartSpace (n*(n-1)), FourPointFiberRegular m O par dir (n-1-96*96) a) ∧
      ∀ z : Domain piv, ∀ (C : W →ₗ[ℝ] E) (g : K →L[ℝ] H), originalFourFrameSample W piv axes coord C g z →
        (∃ L : (i : Fin 4) → Basis (Fin 96) ℝ (leftAt W C (originalRightFrameDirections piv z i)),
          LinearIndependent ℝ (fun j : FourCubicIndex 96 => (L j.1 j.2 : C.ker))) →
        (∀ i, Function.Surjective (intrinsicTerminalSchur W P C (originalRightFrameDirections piv z i))) →
        (∀ i, allPairsCubicFailure W C (originalRightFrameDirections piv z i) (fun j => (β j : X)) mask) →
          ∃ i t, t ∈ O i ∧ par i t = e g ∧ dir i t = fun j => realRowCoordinates X (originalRightFrameDirections piv z j) := by
  classical
  let A : Set (Domain piv) := {z | ∃ (C : W →ₗ[ℝ] E) (g : K →L[ℝ] H), originalFourFrameSample W piv axes coord C g z}
  choose C g hs using fun a : A => a.property
  choose N I hI m O par dir hN h₀ hd hcov using fun a : A =>
    local_original_frame_charts W P β mask piv pick axes coord hn hW hslots hlarge hP e
      p b hgen hbudget herase a.val (C a) (g a) (hs a)
  obtain ⟨S,hS,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable N hN
  letI : Countable S := hS.to_subtype
  letI : ∀ a, Countable (I a) := hI
  let T := (a : S) × I a.val
  let m' := fun q : T => m q.1.val q.2
  let O' := fun q : T => O q.1.val q.2
  let par' := fun q : T => par q.1.val q.2
  let dir' := fun q : T => dir q.1.val q.2
  refine ⟨T,inferInstance,m',O',par',dir',fun t => hd t.1.val t.2,?_,?_⟩
  · apply ae_fourPointFiberRegular
    · intro t
      have h := (hd t.1.val t.2).2.2.2
      change m t.1.val t.2 < _
      omega
    · intro t
      exact (hd t.1.val t.2).2.1.differentiableOn (by simp)
    · intro t
      exact (hd t.1.val t.2).2.2.1.differentiableOn (by simp)
  · intro z C g hcg hL hσ hbad
    let a : A := ⟨z,C,g,hcg⟩
    have hz : z ∈ ⋃ a ∈ S, N a := by
      rw [hunion]
      exact mem_iUnion.mpr ⟨a,h₀ a⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp hz
    obtain ⟨hi,hz⟩ := mem_iUnion.mp ha
    obtain ⟨j,t,ht,hp,hu⟩ := hcov a z hz C g hcg hL hσ hbad
    exact ⟨⟨⟨a,hi⟩,j⟩,t,ht,hp,hu⟩

end Global

end CriticalEmbedding.SignedPencils.P03
