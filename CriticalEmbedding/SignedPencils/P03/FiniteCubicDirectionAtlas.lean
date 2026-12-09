import CriticalEmbedding.SignedPencils.P03.GlobalCubicFrameCover
import CriticalEmbedding.SignedPencils.P03.ProjectiveCubicChartTransport

/-!
# Finite projective direction coordinates for the actual cubic fibers

Normalize each of the four points by a nonzero coordinate from one
fixed dual basis. On an immersed physical sheet a different affine
functional already normalizes all its points. Renormalization by that
functional is a smooth local inverse on the sheet, so the full four
direction dimensions survive the finite projective chart change.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set Filter Topology MeasureTheory SignedPencilScratch
open scoped ContDiff MeasureTheory

section Dir

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

abbrev finiteCubicDirectionPivot (i : Fin (finrank ℝ X)) : CubicWitnessPivot X ℝ :=
  realCoordinatePivot i

theorem exists_finiteCubicDirectionPivot (x : X) (hx : x ≠ 0) :
    ∃ i : Fin (finrank ℝ X), (finiteCubicDirectionPivot i).read x ≠ 0 := by
  by_contra! h
  apply hx
  apply (finBasis ℝ X).equivFun.injective
  rw [map_zero]
  exact funext h

def normalizeCubicTuple (p : Fin 4 → CubicWitnessPivot X ℝ) (u : Fin 4 → X) :
    Fin 4 → RealRowCoordinates X := fun i => realRowCoordinates X ((p i).normalize (u i))

private def restoreCubicTuple (ell : StrongDual ℝ X) (v : Fin 4 → RealRowCoordinates X) : Fin 4 → X :=
  fun i => let w := (realRowCoordinates X).symm (v i)
    (ell w)⁻¹ • w

private theorem normalizeCubicTuple_smoothAt (p : Fin 4 → CubicWitnessPivot X ℝ) (u : Fin 4 → X)
    (hu : ∀ i, (p i).read (u i) ≠ 0) : ContDiffAt ℝ ∞ (normalizeCubicTuple p) u := by
  apply contDiffAt_pi.mpr
  intro i
  have hi : ContDiffAt ℝ ∞ (fun w : Fin 4 → X => w i) u :=
    (ContinuousLinearMap.proj i : (Fin 4 → X) →L[ℝ] X).contDiff.contDiffAt
  exact (realRowCoordinates X).toContinuousLinearEquiv.contDiff.contDiffAt.comp u
    ((((p i).read.toContinuousLinearMap.contDiff.contDiffAt.comp u hi).inv (hu i)).smul hi)

private theorem restoreCubicTuple_normalized (ell : StrongDual ℝ X) (p : Fin 4 → CubicWitnessPivot X ℝ)
    (u : Fin 4 → X) (he : ∀ i, ell (u i)=1) (hu : ∀ i, (p i).read (u i) ≠ 0) :
    restoreCubicTuple ell (normalizeCubicTuple p u) = u := by
  funext i
  simp only [restoreCubicTuple,normalizeCubicTuple,LinearEquiv.symm_apply_apply,CubicWitnessPivot.normalize,
    map_smul,he,smul_eq_mul,mul_one,inv_inv,smul_smul,mul_inv_cancel₀ (hu i),one_smul]

private theorem restoreCubicTuple_smoothAt (ell : StrongDual ℝ X) (v : Fin 4 → RealRowCoordinates X)
    (hv : ∀ i, ell ((realRowCoordinates X).symm (v i)) ≠ 0) : ContDiffAt ℝ ∞ (restoreCubicTuple ell) v := by
  apply contDiffAt_pi.mpr
  intro i
  have hi : ContDiffAt ℝ ∞ (fun w : Fin 4 → RealRowCoordinates X => (realRowCoordinates X).symm (w i)) v :=
    ((realRowCoordinates X).symm.toContinuousLinearEquiv.contDiff.comp
      (ContinuousLinearMap.proj i : (Fin 4 → RealRowCoordinates X) →L[ℝ] RealRowCoordinates X).contDiff).contDiffAt
  exact ((ell.contDiff.contDiffAt.comp v hi).inv (hv i)).smul hi

/-- An arbitrary affine normalization of the actual sheet immerses in
the same finite direction charts. The inverse comes from its actual
normalizing linear functional. -/
theorem normalizeCubicTuple_preserves_immersion {T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] (U : Set T) (hU : IsOpen U)
    (F : T → Fin 4 → X) (ell : StrongDual ℝ X) (hF : ContDiffOn ℝ ∞ F U)
    (he : ∀ z ∈ U, ∀ i, ell (F z i)=1) (p : Fin 4 → CubicWitnessPivot X ℝ)
    (z : T) (hz : z ∈ U) (hp : ∀ i, (p i).read (F z i) ≠ 0)
    (hi : Function.Injective (fderiv ℝ F z)) :
    ∃ V : Set T, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ (∀ t ∈ V, ∀ i, (p i).read (F t i) ≠ 0) ∧
      ContDiffAt ℝ ∞ (normalizeCubicTuple p ∘ F) z ∧
      Function.Injective (fderiv ℝ (normalizeCubicTuple p ∘ F) z) := by
  have hFz := hF.contDiffAt (hU.mem_nhds hz)
  have hn (i : Fin 4) : ∀ᶠ w in 𝓝 z, (p i).read (F w i) ≠ 0 :=
    ((p i).read.toContinuousLinearMap.continuous.continuousAt.comp
      ((continuous_apply i).continuousAt.comp hFz.continuousAt)).eventually_ne (hp i)
  have hnear : U ∩ {w : T | ∀ i, (p i).read (F w i) ≠ 0} ∈ 𝓝 z :=
    inter_mem (hU.mem_nhds hz) (Filter.eventually_all.mpr hn)
  obtain ⟨V',hsub,hopen,hcenter⟩ := mem_nhds_iff.mp hnear
  have hnorm := (normalizeCubicTuple_smoothAt p _ hp).comp z hFz
  let N := normalizeCubicTuple p ∘ F
  let R := restoreCubicTuple ell
  have hR : ContDiffAt ℝ ∞ R (N z) := by
    apply restoreCubicTuple_smoothAt
    intro i
    change ell ((realRowCoordinates X).symm (realRowCoordinates X ((p i).normalize (F z i)))) ≠ 0
    simp only [LinearEquiv.symm_apply_apply,CubicWitnessPivot.normalize,map_smul,he z hz,smul_eq_mul,mul_one]
    exact inv_ne_zero (hp i)
  have hcomp : F =ᶠ[𝓝 z] R ∘ N := by
    filter_upwards [hopen.mem_nhds hcenter] with y hy
    exact (restoreCubicTuple_normalized ell p (F y) (he y (hsub hy).1) (hsub hy).2).symm
  have hder : fderiv ℝ F z = (fderiv ℝ R (N z)).comp (fderiv ℝ N z) := by
    rw [hcomp.fderiv_eq]
    exact ((hR.differentiableAt (by simp)).hasFDerivAt.comp z
      (hnorm.differentiableAt (by simp)).hasFDerivAt).fderiv
  refine ⟨V',hopen,hcenter,fun y hy => (hsub hy).1,fun y hy => (hsub hy).2,hnorm,?_⟩
  intro a b hab
  apply hi
  rw [hder]
  exact congrArg (fderiv ℝ R (N z)) hab

end Dir

section ProjectiveActual

variable {X E J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (P : Submodule ℝ X) (C : W →ₗ[ℝ] E)

local instance finiteCubicProjectiveHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem scaleDirection_left (u : X) {c : ℝ} (hc : c ≠ 0) :
    leftAt W C (c • u) = leftAt W C u := by
  ext q
  change kernelForm W C q (c • u)=0 ↔ kernelForm W C q u=0
  simp [map_smul,hc]

private theorem scaleDirection_right (u : X) {c : ℝ} (hc : c ≠ 0) :
    rightAt W C (c • u) = rightAt W C u := by
  ext v
  change pencilAt W C (c • u) v = 0 ↔ pencilAt W C u v = 0
  have he : pencilAt W C (c • u) v = c • pencilAt W C u v := by
    ext q
    change kernelForm W C q (c • u) v = c • kernelForm W C q u v
    rw [map_smul] <;> rfl
  simp [he,hc]

/-- Restricted Schur surjectivity is independent of the nonzero
representative. Its bilinear evaluations, both kernel subspaces and
the test plane come from the same original pencil. -/
theorem intrinsicTerminalSchur_smul_onto (u : X) {c : ℝ} (hc : c ≠ 0) :
    Function.Surjective (intrinsicTerminalSchur W P C (c • u)) ↔
      Function.Surjective (intrinsicTerminalSchur W P C u) := by
  let F := fun (L : Submodule ℝ C.ker) (R : Submodule ℝ X) =>
    ∀ T : L →ₗ[ℝ] Module.Dual ℝ R, ∃ p : P, ∀ (q : L) (v : R),
      kernelForm W C (q : C.ker) (p : X) (v : X) = T q v
  have he (w : X) : Function.Surjective (intrinsicTerminalSchur W P C w) ↔ F (leftAt W C w) (rightAt W C w) := by
    constructor
    · intro h T
      obtain ⟨p,hp⟩ := h T
      exact ⟨p,fun q v => DFunLike.congr_fun (DFunLike.congr_fun hp q) v⟩
    · intro h T
      obtain ⟨p,hp⟩ := h T
      exact ⟨p,LinearMap.ext fun q => LinearMap.ext (hp q)⟩
  rw [he,he,scaleDirection_left W C u hc,scaleDirection_right W C u hc]

private theorem reading_smul (u v : X) (c : ℝ) :
    materialDirectionReading W (c • u) v = c • materialDirectionReading W u v := by
  ext q
  change (q : LinearMap.BilinForm ℝ X) (c • u) v = c • (q : LinearMap.BilinForm ℝ X) u v
  rw [map_smul] <;> rfl

/-- All four qualifying bases and all failed columns persist under
separate nonzero real scalings of the four original points. -/
theorem qualifyingBadFourTuple_smul {r : ℕ} (β : J → X) (mask : J → ℝ)
    (u : Fin 4 → X) (c : Fin 4 → ℝ) (hc : ∀ i, c i ≠ 0)
    (h : qualifyingBadFourTuple W C r β mask u) :
    qualifyingBadFourTuple W C r β mask (fun i => c i • u i) := by
  obtain ⟨⟨L,B,hL,hB⟩,hbad⟩ := h
  let hl := fun i => scaleDirection_left W C (u i) (hc i)
  let hr := fun i => scaleDirection_right W C (u i) (hc i)
  let L' := fun i => (L i).map (LinearEquiv.ofEq _ _ (hl i).symm)
  let B' := fun i => (B i).map (LinearEquiv.ofEq _ _ (hr i).symm)
  refine ⟨⟨L',B',hL,?_⟩,fun i => (allPairsCubicFailure_smul_iff W C (u i) β mask (hc i)).mpr (hbad i)⟩
  let s := fun j : Fin 4 × Fin r => Units.mk0 (c j.1) (hc j.1)
  have hs := hB.units_smul s
  change LinearIndependent ℝ (fun j : Fin 4 × Fin r =>
    materialDirectionReading W (c j.1 • u j.1) (B j.1 j.2 : X))
  simp only [reading_smul]
  exact hs

end ProjectiveActual

section AllDirections

variable {X E J K H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) {n k : ℕ} (pick : Fin 2 ↪ Fin 96)

local instance finiteCubicAtlasHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

variable (axes : (K × H) ≃L[ℝ] CubicKernelCoordinates W)
    (coord : (FourCompletionSlots 96 k → ℝ) ≃L[ℝ] K)

private theorem normalized_tuple_in_original_charts
    (piv : Fin 4 → CubicWitnessPivot X ℝ) (C : W →ₗ[ℝ] E) (g : K →L[ℝ] H)
    (hG : (originalGrassmannSection axes coord g).range = C.ker.map (cubicKernelCoordinatesEquiv W).toLinearMap)
    (u : Fin 4 → X) (hp : ∀ i, (piv i).read (u i) ≠ 0)
    (hσ : ∀ i, Function.Surjective (intrinsicTerminalSchur W P C (u i)))
    (hbad : qualifyingBadFourTuple W C 96 (fun j => (β j : X)) mask u) :
    ∃ z : AmbientRightFrameAxes piv 96, originalFourFrameSample W piv axes coord C g z ∧
      normalizeCubicTuple piv u = (fun j => realRowCoordinates X (originalRightFrameDirections piv z j)) ∧
      (∃ L : (i : Fin 4) → Basis (Fin 96) ℝ (leftAt W C (originalRightFrameDirections piv z i)),
        LinearIndependent ℝ (fun j : FourCubicIndex 96 => (L j.1 j.2 : C.ker))) ∧
      (∀ i, Function.Surjective (intrinsicTerminalSchur W P C (originalRightFrameDirections piv z i))) ∧
      ∀ i, allPairsCubicFailure W C (originalRightFrameDirections piv z i) (fun j => (β j : X)) mask := by
  let c := fun i => ((piv i).read (u i))⁻¹
  let v := fun i => (piv i).normalize (u i)
  have hc (i) : c i ≠ 0 := inv_ne_zero (hp i)
  have hgood : qualifyingBadFourTuple W C 96 (fun j => (β j : X)) mask v :=
    qualifyingBadFourTuple_smul W C _ _ u c hc hbad
  obtain ⟨⟨L,B,hL,hB⟩,hfail⟩ := hgood
  choose t ht _ using fun i => (piv i).chart_unique (v i) ((piv i).normalize_read _ (hp i))
  let z : AmbientRightFrameAxes piv 96 := (fun i => realRowCoordinates _ (t i),fun i j => (B i j : X))
  have he (i) : originalRightFrameDirections piv z i = v i := by
    change (piv i).chart ((realRowCoordinates _).symm (realRowCoordinates _ (t i))) = _
    rw [LinearEquiv.symm_apply_apply,ht]
  have hdirs : originalRightFrameDirections piv z = v := funext he
  have hr : originalFourFrameSample W piv axes coord C g z := by
    refine ⟨hG,?_,?_⟩
    · rw [hdirs]
      exact ⟨B,fun _ _ => rfl⟩
    · rw [hdirs]
      exact hB
  refine ⟨z,hr,funext fun i => congrArg (realRowCoordinates X) (he i).symm,?_,?_,?_⟩
  · rw [hdirs]
    exact ⟨L,hL⟩
  · intro i
    rw [he]
    exact (intrinsicTerminalSchur_smul_onto W P C (u i) (hc i)).mpr (hσ i)
  · intro i
    simpa only [he] using hfail i

include pick in
/-- At almost every measured graph value every full-dimensional
immersed constant-corank patch with surjective restricted Schur map
has a point admitting a complex pair with full masked cubic span.
The affine normal of the patch and the material residual may both
be chosen after the graph value. The proof pays the joint four-point
cost once in a finite atlas independent of both choices. -/
theorem ae_graph_every_immersed_patch_has_cubic_good
    (hn : finrank ℝ X = n) (hW : finrank ℝ W = n+(n-1)) (hslots : 4*96+k=n)
    (hlarge : 100000 ≤ n) (hP : finrank ℝ P ≤ n/20)
    (e : (K →L[ℝ] H) ≃L[ℝ] RealChartSpace (n*(n-1)))
    (p b : ℕ) (hgen : ∀ T : Finset J, T.card=p → span ℝ (β '' (T : Set J))=⊤)
    (hbudget : b+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card=b → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J))=⊤) :
    let d := n-1-96*96
    ∀ᵐ a : RealChartSpace (n*(n-1)), ∀ (C : W →ₗ[ℝ] E) (g : K →L[ℝ] H),
      e g = a → (originalGrassmannSection axes coord g).range =
        C.ker.map (cubicKernelCoordinatesEquiv W).toLinearMap →
      finrank ℝ C.ker = finrank ℝ X →
      (∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v) →
      ∀ J₀ R : ℕ, (∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J₀) →
      (∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J₀) →
      (∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range) →
      96*4+finrank ℝ X < d+R → 96*4+J₀ < d →
      ∀ (U : Set (RealChartSpace d)) (φ : RealChartSpace d → X) (ell : StrongDual ℝ X),
        IsOpen U → U.Nonempty → ContDiffOn ℝ ∞ φ U →
        (∀ z ∈ U, Function.Injective (fderiv ℝ φ z)) → (∀ z ∈ U, ell (φ z)=1) →
        (∀ z ∈ U, finrank ℝ (rightAt W C (φ z))=96) →
        (∀ z ∈ U, Function.Surjective (intrinsicTerminalSchur W P C (φ z))) →
        ∃ z ∈ U, ¬ allPairsCubicFailure W C (φ z) (fun j => (β j : X)) mask := by
  classical
  let d := n-1-96*96
  let A := Fin 4 → Fin (finrank ℝ X)
  let pivot := fun (q : A) (i : Fin 4) => finiteCubicDirectionPivot (X := X) (q i)
  choose I hI m O par dir hcharts hregular hcover using fun q : A =>
    global_four_frame_graph_fibers (E := E) W P β mask (pivot q) pick axes coord
      hn hW hslots hlarge hP e p b hgen hbudget herase
  have hcommon := ae_all_iff.mpr hregular
  filter_upwards [hcommon] with a ha
  intro C g hg hG hsquare hsym J₀ R hsingle hdouble hrank hleft hright U φ ell hU hne hφ hi hel hlevel hσ
  have hw : finrank ℝ W = 2*finrank ℝ X-1 := by omega
  obtain ⟨V,hV,⟨z,hz⟩,_,htuple⟩ := exists_open_independent_projective_direction_tuples W C hw
    hsquare hsym J₀ R hsingle hdouble hrank U hU hne φ hφ hi ell hel hlevel 4 hleft hright
  let F := fun y : Fin 4 → RealChartSpace d => fun i => φ (y i)
  have hf : ContDiffOn ℝ ∞ F V := by
    apply contDiffOn_pi.mpr
    intro i
    exact hφ.comp (ContinuousLinearMap.proj i : (Fin 4 → RealChartSpace d) →L[ℝ] RealChartSpace d).contDiff.contDiffOn
      (fun y hy => (htuple y hy).1 i)
  have he (y : Fin 4 → RealChartSpace d) (hy : y ∈ V) (i) : ell (F y i)=1 := hel _ ((htuple y hy).1 i)
  have hneF (i) : F z i ≠ 0 := by
    intro h
    have h' := he z hz i
    rw [h,map_zero] at h'
    exact zero_ne_one h'
  choose q hq using fun i => exists_finiteCubicDirectionPivot (F z i) (hneF i)
  obtain ⟨V',hV',hz',hsub,hpiv,hFn,hinj⟩ := normalizeCubicTuple_preserves_immersion V hV F ell hf he
    (pivot q) z hz hq (htuple z hz).2.1
  obtain ⟨w,hw',havoid⟩ := ha q V' (normalizeCubicTuple (pivot q) ∘ F) z hV' hz' hFn hinj
  have hwV := hsub hw'
  by_contra! hbad
  have hbad' : qualifyingBadFourTuple W C 96 (fun j => (β j : X)) mask (F w) :=
    ⟨(htuple w hwV).2.2,fun i => hbad (w i) ((htuple w hwV).1 i)⟩
  obtain ⟨v,hs,hDir,hL,hSch,hFail⟩ := normalized_tuple_in_original_charts W P β mask axes coord
    (pivot q) C g hG (F w) (hpiv w hw') (fun i => hσ (w i) ((htuple w hwV).1 i)) hbad'
  obtain ⟨j,t,ht,hpa,hdu⟩ := hcover q v C g hs hL hSch hFail
  exact havoid j t ht (hpa.trans hg) (hdu.trans hDir.symm)

end AllDirections

end CriticalEmbedding.SignedPencils.P03
