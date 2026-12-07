import CriticalEmbedding.NewBatch10.FirstJetRegularZeros
import CriticalEmbedding.NewBatch10.SectionZeroDerivative
import CriticalEmbedding.NewBatch10.EqualDimRegularZeros
import CriticalEmbedding.NewBatch10.LocalImmersionCoercivity
import CriticalEmbedding.NewBatch10.StabilizedNormalSections
import CriticalEmbedding.NewBatch10.SectionZeroNaturality
import CriticalEmbedding.Reference.NearbyPlanePolar
import GlobalEmbedding.Paper.ImmersionNormalRank
import GlobalEmbedding.Paper.SmoothImmersionNormalProjection
import CriticalEmbedding.Coefficients.Continuation.GlobalJetAtlasChartRank
import CriticalEmbedding.Incidence.JointJetFamily
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import CriticalEmbedding.NewBatch10.Atlas.SubmersionOfSurjectiveMFDeriv
import CriticalEmbedding.NewBatch10.Atlas.OneDimensional

/-! A relative homotopy with a single finite space of perturbation parameters. -/

open Set Manifold CriticalEmbedding.Incidence CriticalEmbedding.Coefficients.Continuation
open scoped Topology ContDiff CriticalEmbedding.Coefficients.Continuation.AtlasParameterInstances

namespace CriticalEmbedding.NewBatch10

/-- Read the global scalar slots as a single vector-valued spatial jet. -/
private theorem spatialAtlasJetAt
    {E H M Y N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype N]
    (A : FiniteJetAtlas I M) (V : Y ≃L[ℝ] (N → ℝ)) (c : M) (z : E)
    (hz : z ∈ (extChartAt I c).target) (p : FiniteJetParameters A N) :
    let W (b : FiniteJetParameters A N) (y : E) :=
      V.symm (fun i ↦ finiteJetField A b i ((extChartAt I c).symm y))
    let Q (b : FiniteJetParameters A N) := (W b z, fderiv ℝ (W b) z)
    (∀ b, DifferentiableAt ℝ (W b) z) ∧ DifferentiableAt ℝ Q p ∧
      Function.Surjective (fderiv ℝ Q p) := by
  classical
  let P := FiniteJetParameters A N
  let e := extChartAt I c
  let W (b : P) (y : E) := V.symm (fun i ↦ finiteJetField A b i (e.symm y))
  let Q (b : P) := (W b z, fderiv ℝ (W b) z)
  let SJet := N → ℝ × (E →L[ℝ] ℝ)
  let J (b : P) : SJet := globalAtlasChartJets A e.symm (b, z)
  let L := V.symm.toContinuousLinearMap
  let vals : SJet →L[ℝ] (N → ℝ) := ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.fst ℝ ℝ (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.proj i)
  let rows : SJet →L[ℝ] (N → (E →L[ℝ] ℝ)) := ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.snd ℝ ℝ (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.proj i)
  let pack := (ContinuousLinearMap.piEquivL ℝ E (fun _ : N ↦ ℝ)).toContinuousLinearMap
  let post : (E →L[ℝ] (N → ℝ)) →L[ℝ] (E →L[ℝ] Y) := ContinuousLinearMap.postcomp E L
  let B : SJet →L[ℝ] Y × (E →L[ℝ] Y) := (L.comp vals).prod (post.comp (pack.comp rows))
  have hB : Function.Surjective B := by
    rintro ⟨v, K⟩
    refine ⟨fun i ↦ ((V v) i, (ContinuousLinearMap.proj i).comp (V.toContinuousLinearMap.comp K)), ?_⟩
    apply Prod.ext
    · change V.symm (V v) = v
      exact V.symm_apply_apply _
    · apply ContinuousLinearMap.ext
      intro h
      change V.symm (V (K h)) = K h
      exact V.symm_apply_apply _
  have ho : IsOpen e.target := isOpen_extChartAt_target (I := I) c
  have hrow (b : P) (i : N) :
      DifferentiableAt ℝ (fun y : E ↦ finiteJetField A b i (e.symm y)) z :=
    ((((finiteJetField_contMDiff A b i).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
      ).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hW (b : P) : HasFDerivAt (W b) (B (J b)).2 z := by
    let g (i : N) (y : E) := finiteJetField A b i (e.symm y)
    have hπ : HasFDerivAt (fun y i ↦ g i y)
        (ContinuousLinearMap.pi fun i ↦ fderiv ℝ (g i) z) z :=
      hasFDerivAt_pi.2 (fun i ↦ (hrow b i).hasFDerivAt)
    exact L.hasFDerivAt.comp (f := fun y i ↦ g i y) z hπ
  have heq : Q = fun b ↦ B (J b) := by
    funext b
    exact Prod.ext rfl (hW b).fderiv
  have hJs := contDiffOn_globalAtlasChartJets (N := N) A e.symm e.target ho
    (contMDiffOn_extChartAt_symm c)
  have hJ : ContDiffAt ℝ ∞ (globalAtlasChartJets (N := N) A e.symm) (p, z) :=
    hJs.contDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ p, hz⟩)
  have hp : DifferentiableAt ℝ J p :=
    (hJ.differentiableAt (by simp)).comp (f := fun b : P ↦ (b, z)) p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p z).differentiableAt
  have hjOnto : Function.Surjective (fderiv ℝ J p) := by
    have h := surjective_fderiv_globalAtlasChartJets A c (e.symm z) (e.map_target hz) p
    change Function.Surjective (fderiv ℝ (fun b : P ↦ globalAtlasChartJets A e.symm
      (b, e (e.symm z))) p) at h
    rw [e.right_inv hz] at h
    exact h
  have hQ : HasFDerivAt Q (B.comp (fderiv ℝ J p)) p := by
    rw [heq]
    exact B.hasFDerivAt.comp (f := J) p hp.hasFDerivAt
  refine ⟨fun b ↦ (hW b).differentiableAt, hQ.differentiableAt, ?_⟩
  change Function.Surjective (fderiv ℝ Q p)
  rw [hQ.fderiv]
  exact hB.comp hjOnto

/-- Adding one time direction and multiplying by a nonzero weight preserve
surjectivity of the derivative with respect to the original parameter. -/
private theorem relativeChartJetAt
    {P B E Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : P ≃L[ℝ] B × Y) (a : P) (w : ℝ × E) (W : B → E → Y)
    (f₀ : ℝ × E → Y) (hf₀ : DifferentiableAt ℝ f₀ w)
    (η : ℝ → ℝ) (hη : DifferentiableAt ℝ η w.1) (hs : η w.1 ≠ 0)
    (hW : ∀ b, DifferentiableAt ℝ (W b) w.2)
    (hd : DifferentiableAt ℝ (fun b ↦ (W b w.2, fderiv ℝ (W b) w.2)) (e a).1)
    (ho : Function.Surjective
      (fderiv ℝ (fun b ↦ (W b w.2, fderiv ℝ (W b) w.2)) (e a).1)) :
    let f (b : P) (z : ℝ × E) := f₀ z + η z.1 • (W (e b).1 z.2 + z.1 • (e b).2)
    Function.Surjective (fderiv ℝ (fun b ↦ (f b w, fderiv ℝ (f b) w)) a) := by
  let f (b : P) (z : ℝ × E) := f₀ z + η z.1 • (W (e b).1 z.2 + z.1 • (e b).2)
  let Q (b : B) := (W b w.2, fderiv ℝ (W b) w.2)
  let b₁ := (ContinuousLinearMap.fst ℝ B Y).comp e.toContinuousLinearMap
  let b₂ := (ContinuousLinearMap.snd ℝ B Y).comp e.toContinuousLinearMap
  let scan (b : P) := (Q (b₁ b), b₂ b)
  let dscan := ((fderiv ℝ Q (b₁ a)).comp b₁).prod b₂
  have hscan : HasFDerivAt scan dscan a :=
    (hd.hasFDerivAt.comp (f := fun b ↦ b₁ b) a b₁.hasFDerivAt).prodMk b₂.hasFDerivAt
  have hscanOnto : Function.Surjective dscan := by
    rintro ⟨j, c⟩
    obtain ⟨b, hb⟩ := ho j
    refine ⟨e.symm (b, c), ?_⟩
    change (fderiv ℝ Q (e a).1 (e (e.symm (b, c))).1, (e (e.symm (b, c))).2) = (j, c)
    rw [e.apply_symm_apply]
    exact Prod.ext hb rfl
  let X := ℝ × E
  let J := Y × (E →L[ℝ] Y)
  let time := ContinuousLinearMap.fst ℝ ℝ E
  let space := ContinuousLinearMap.snd ℝ ℝ E
  let j₁ := ContinuousLinearMap.fst ℝ J Y
  let c₁ := ContinuousLinearMap.snd ℝ J Y
  let v₁ := (ContinuousLinearMap.fst ℝ Y (E →L[ℝ] Y)).comp j₁
  let D₁ := (ContinuousLinearMap.snd ℝ Y (E →L[ℝ] Y)).comp j₁
  let liftD : (E →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) := ContinuousLinearMap.precomp Y space
  let timeD := ContinuousLinearMap.smulRightL ℝ X Y time
  let raw : (J × Y) →L[ℝ] Y × (X →L[ℝ] Y) :=
    (v₁ + w.1 • c₁).prod (liftD.comp D₁ + timeD.comp c₁)
  have hraw : Function.Surjective raw := by
    rintro ⟨v, D⟩
    let c := D (1, 0)
    refine ⟨((v - w.1 • c, D.comp (ContinuousLinearMap.inr ℝ ℝ E)), c), ?_⟩
    apply Prod.ext
    · change v - w.1 • c + w.1 • c = v
      exact sub_add_cancel _ _
    · apply ContinuousLinearMap.ext
      rintro ⟨r, h⟩
      change D (0, h) + r • D (1, 0) = D (r, h)
      have hs₁ : r • ((1 : ℝ), (0 : E)) = (r, 0) := by
        apply Prod.ext
        · change r * 1 = r
          exact mul_one r
        · change r • (0 : E) = 0
          exact smul_zero r
      have hr : r • D (1, 0) = D (r, 0) := by
        exact (D.map_smul r ((1 : ℝ), (0 : E))).symm.trans (congrArg (fun z : X ↦ D z) hs₁)
      have hadd : ((0 : ℝ), h) + (r, (0 : E)) = (r, h) := by
        apply Prod.ext
        · change 0 + r = r
          exact zero_add r
        · change h + 0 = h
          exact add_zero h
      calc
        D (0, h) + r • D (1, 0) = D (0, h) + D (r, 0) :=
          congrArg (fun y : Y ↦ D (0, h) + y) hr
        _ = D (((0 : ℝ), h) + (r, (0 : E))) := (D.map_add _ _).symm
        _ = D (r, h) := congrArg (fun z : X ↦ D z) hadd
  let s : ℝˣ := Units.mk0 (η w.1) hs
  let ev : Y ≃L[ℝ] Y := s • ContinuousLinearEquiv.refl ℝ Y
  let ed : (X →L[ℝ] Y) ≃L[ℝ] (X →L[ℝ] Y) := s • ContinuousLinearEquiv.refl ℝ (X →L[ℝ] Y)
  let ell := (fderiv ℝ η w.1).comp time
  let weighted := ev.skewProd ed (ContinuousLinearMap.smulRightL ℝ X Y ell)
  let base := (f₀ w, fderiv ℝ f₀ w)
  have hread (b : P) : (f b w, fderiv ℝ (f b) w) = base + weighted (raw (scan b)) := by
    have htime : HasFDerivAt (Prod.fst : X → ℝ) time w := hasFDerivAt_fst
    have hspace : HasFDerivAt (Prod.snd : X → E) space w := hasFDerivAt_snd
    have hval := ((hW (e b).1).hasFDerivAt.comp (f := (Prod.snd : X → E)) w hspace).add
      (htime.smul_const (e b).2)
    have hweight := hη.hasFDerivAt.comp (f := (Prod.fst : X → ℝ)) w htime
    have hf := hf₀.hasFDerivAt.add (hweight.smul hval)
    apply Prod.ext
    · rfl
    · apply ContinuousLinearMap.ext
      intro h
      exact DFunLike.congr_fun hf.fderiv h
  have hjet : HasFDerivAt (fun b : P ↦ base + weighted (raw (scan b)))
      (weighted.toContinuousLinearMap.comp (raw.comp dscan)) a :=
    (weighted.toContinuousLinearMap.hasFDerivAt.comp (f := fun b ↦ raw (scan b)) a
      (raw.hasFDerivAt.comp (f := scan) a hscan)).const_add base
  change Function.Surjective (fderiv ℝ (fun b ↦ (f b w, fderiv ℝ (f b) w)) a)
  rw [funext hread, hjet.fderiv]
  exact weighted.surjective.comp (hraw.comp hscanOnto)

/-- One finite perturbation family for all charts and times. Its actual full
spacetime jet is submersive in the parameters wherever the cutoff is nonzero. -/
theorem exists_relative_submersive_spacetime_jet_family
    {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (F₀ : ℝ × M → Y) (h₀ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, Y) ∞ F₀)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) :
    ∃ (p : ℕ) (F : (Fin p → ℝ) → ℝ → M → Y),
      ContMDiff ((𝓘(ℝ, Fin p → ℝ)).prod ((𝓘(ℝ, ℝ)).prod I)) 𝓘(ℝ, Y) ∞
        (fun v : (Fin p → ℝ) × (ℝ × M) ↦ F v.1 v.2.1 v.2.2) ∧
      (∀ t x, F 0 t x = F₀ (t, x)) ∧
      (∀ a t, η t = 0 → ∀ x, F a t x = F₀ (t, x)) ∧
      ∀ c : M, let e := extChartAt I c
               let Fc (a : Fin p → ℝ) (w : ℝ × E) := F a w.1 (e.symm w.2)
               let J (v : (Fin p → ℝ) × (ℝ × E)) := (Fc v.1 v.2, fderiv ℝ (Fc v.1) v.2)
               ContDiffOn ℝ ∞ J (Set.univ ×ˢ ((Set.univ : Set ℝ) ×ˢ e.target)) ∧
                 ∀ (w : ℝ × E), w.2 ∈ e.target → η w.1 ≠ 0 → ∀ a,
                   Function.Surjective (fderiv ℝ (fun b : Fin p → ℝ ↦ J (b, w)) a) := by
  classical
  let N := Fin (Module.finrank ℝ Y)
  obtain ⟨A, _, _⟩ := existsGlobalSubmersiveJetAtlas (I := I) (N := N)
    (fun _ : M ↦ Set.univ) (fun _ ↦ Filter.univ_mem)
  let B := FiniteJetParameters A N
  let _ : FiniteDimensional ℝ B := finiteJetParameters_finite (ι := N) A
  let C := B × Y
  let p := Module.finrank ℝ C
  let P := Fin p → ℝ
  let V : Y ≃L[ℝ] (N → ℝ) := (Module.finBasis ℝ Y).equivFunL
  let enc : P ≃L[ℝ] C := (Module.finBasis ℝ C).equivFunL.symm
  let U (b : B) (x : M) := V.symm (fun i : N ↦ finiteJetField A b i x)
  let F (a : P) (t : ℝ) (x : M) := F₀ (t, x) + η t • (U (enc a).1 x + t • (enc a).2)
  let B₁ := (ContinuousLinearMap.fst ℝ B Y).comp enc.toContinuousLinearMap
  let B₂ := (ContinuousLinearMap.snd ℝ B Y).comp enc.toContinuousLinearMap
  let Im := (𝓘(ℝ, ℝ)).prod I
  let Ip := (𝓘(ℝ, P)).prod Im
  have hF : ContMDiff Ip 𝓘(ℝ, Y) ∞ (fun v : P × (ℝ × M) ↦ F v.1 v.2.1 v.2.2) := by
    have ht : ContMDiff Ip 𝓘(ℝ, ℝ) ∞ (fun v : P × (ℝ × M) ↦ v.2.1) :=
      contMDiff_fst.comp contMDiff_snd
    have hx : ContMDiff Ip I ∞ (fun v : P × (ℝ × M) ↦ v.2.2) :=
      contMDiff_snd.comp contMDiff_snd
    have hb : ContMDiff Ip 𝓘(ℝ, B) ∞ (fun v : P × (ℝ × M) ↦ B₁ v.1) :=
      B₁.contDiff.contMDiff.comp contMDiff_fst
    have hc : ContMDiff Ip 𝓘(ℝ, Y) ∞ (fun v : P × (ℝ × M) ↦ B₂ v.1) :=
      B₂.contDiff.contMDiff.comp contMDiff_fst
    have hslots : ContMDiff Ip 𝓘(ℝ, N → ℝ) ∞
        (fun v : P × (ℝ × M) ↦ fun i : N ↦ finiteJetField A (B₁ v.1) i v.2.2) := by
      apply contMDiff_pi_module_iff.mpr
      intro i
      exact (finiteJetField_joint_contMDiff A i).comp (hb.prodMk hx)
    have hu := V.symm.toContinuousLinearMap.contDiff.contMDiff.comp hslots
    exact (h₀.comp contMDiff_snd).add ((hη.contMDiff.comp ht).smul (hu.add (ht.smul hc)))
  refine ⟨p, F, hF, ?_, ?_, ?_⟩
  · intro t x
    have hz : (fun i : N ↦ finiteJetField A (0 : B) i x) = 0 := by
      funext i
      exact (finiteJetValueCLM (ι := N) A i x).map_zero
    have hu : U 0 x = 0 := (congrArg (fun q : N → ℝ ↦ V.symm q) hz).trans V.symm.map_zero
    change F₀ (t, x) + η t • (U (enc 0).1 x + t • (enc 0).2) = F₀ (t, x)
    rw [map_zero]
    change F₀ (t, x) + η t • (U 0 x + t • (0 : Y)) = F₀ (t, x)
    rw [hu, smul_zero, add_zero, smul_zero, add_zero]
  · intro a t ht x
    simp only [F, ht, zero_smul, add_zero]
  · intro c
    let e := extChartAt I c
    let W : Set (ℝ × E) := Set.univ ×ˢ e.target
    let S : Set (P × (ℝ × E)) := Set.univ ×ˢ W
    let pull (w : ℝ × E) : ℝ × M := (w.1, e.symm w.2)
    let Fc (a : P) (w : ℝ × E) := F a w.1 (e.symm w.2)
    let joint (v : P × (ℝ × E)) := Fc v.1 v.2
    have hw : IsOpen W := isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)
    have hS : IsOpen S := isOpen_univ.prod hw
    have hpull : ContMDiffOn 𝓘(ℝ, ℝ × E) Im ∞ pull W := by
      have ht : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × E → ℝ) W :=
        contDiff_fst.contMDiff.contMDiffOn
      have hx : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (Prod.snd : ℝ × E → E) W :=
        contDiff_snd.contMDiff.contMDiffOn
      exact ht.prodMk ((contMDiffOn_extChartAt_symm (I := I) c).comp hx (fun _ hz ↦ hz.2))
    have hj : ContDiffOn ℝ ∞ joint S := by
      have hp : ContMDiffOn 𝓘(ℝ, P × (ℝ × E)) 𝓘(ℝ, P) ∞ (Prod.fst : P × (ℝ × E) → P) S :=
        contDiff_fst.contMDiff.contMDiffOn
      have hm : ContMDiffOn 𝓘(ℝ, P × (ℝ × E)) 𝓘(ℝ, ℝ × E) ∞
          (Prod.snd : P × (ℝ × E) → ℝ × E) S := contDiff_snd.contMDiff.contMDiffOn
      exact (hF.comp_contMDiffOn (hp.prodMk (hpull.comp hm (fun _ hz ↦ hz.2)))).contDiffOn
    constructor
    · let i := ContinuousLinearMap.inr ℝ P (ℝ × E)
      let restrictD : ((P × (ℝ × E)) →L[ℝ] Y) →L[ℝ] ((ℝ × E) →L[ℝ] Y) :=
        ContinuousLinearMap.precomp Y i
      have hd : ContDiffOn ℝ ∞ (fderiv ℝ joint) S := hj.fderiv_of_isOpen hS (by simp)
      apply (hj.prodMk (restrictD.contDiff.comp_contDiffOn hd)).congr
      intro v hv
      have hvj := (hj.contDiffAt (hS.mem_nhds hv)).differentiableAt (by simp)
      have hm : HasFDerivAt (fun z : ℝ × E ↦ (v.1, z)) i v.2 :=
        hasFDerivAt_prodMk_right (𝕜 := ℝ) v.1 v.2
      exact Prod.ext rfl ((hvj.hasFDerivAt.comp (f := fun z : ℝ × E ↦ (v.1, z)) v.2 hm).fderiv)
    · intro w hwc heta a
      have hwW : w ∈ W := ⟨mem_univ _, hwc⟩
      have hbase : DifferentiableAt ℝ (F₀ ∘ pull) w :=
        (((h₀.comp_contMDiffOn hpull).contDiffOn).contDiffAt (hw.mem_nhds hwW)).differentiableAt (by simp)
      obtain ⟨hu, hd, hs⟩ := spatialAtlasJetAt A V c w.2 hwc (enc a).1
      exact relativeChartJetAt enc a w (fun b y ↦ U b (e.symm y)) (F₀ ∘ pull) hbase
        η (hη.differentiable (by simp) w.1) heta hu hd hs

open MeasureTheory in
/-- A single parameter gives transversality to every sheet in a countable family,
at every spacetime mark where the cutoff is active and the sheet is defined. -/
theorem exists_relative_transverse_spacetime_family
    {E H M Y Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Countable ι] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (F₀ : ℝ × M → Y) (h₀ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, Y) ∞ F₀)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (U : ι → Set Y) (hU : ∀ i, IsOpen (U i)) (ρ : ι → Y → Z)
    (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i))
    (hsub : ∀ i y, y ∈ U i → Function.Surjective (fderiv ℝ (ρ i) y)) :
    ∃ (p : ℕ) (F : (Fin p → ℝ) → ℝ → M → Y),
      ContMDiff ((𝓘(ℝ, Fin p → ℝ)).prod ((𝓘(ℝ, ℝ)).prod I)) 𝓘(ℝ, Y) ∞
        (fun v : (Fin p → ℝ) × (ℝ × M) ↦ F v.1 v.2.1 v.2.2) ∧
      (∀ t x, F 0 t x = F₀ (t, x)) ∧
      (∀ a t, η t = 0 → ∀ x, F a t x = F₀ (t, x)) ∧
      ∀ᵐ a : (Fin p → ℝ) ∂volume, ∀ (i : ι) (t : ℝ) (x : M), η t ≠ 0 →
        F a t x ∈ U i → ρ i (F a t x) = 0 →
        Function.Surjective (mvfderiv ((𝓘(ℝ, ℝ)).prod I)
          (fun q : ℝ × M ↦ ρ i (F a q.1 q.2)) (t, x)) := by
  classical
  obtain ⟨p, F, hF, hzero, hfixed, hjets⟩ :=
    exists_relative_submersive_spacetime_jet_family F₀ h₀ η hη
  refine ⟨p, F, hF, hzero, hfixed, ?_⟩
  let P := Fin p → ℝ
  let Im := (𝓘(ℝ, ℝ)).prod I
  let Good (i : ι) (c : M) (a : P) := ∀ (t : ℝ) (x : M), x ∈ (extChartAt I c).source →
    η t ≠ 0 → F a t x ∈ U i → ρ i (F a t x) = 0 →
    Function.Surjective (mvfderiv Im (fun q : ℝ × M ↦ ρ i (F a q.1 q.2)) (t, x))
  have hlocal (i : ι) (c : M) : ∀ᵐ a : P ∂volume, Good i c a := by
    let e := extChartAt I c
    let W : Set (ℝ × E) := Set.univ ×ˢ e.target
    let D : Set (P × (ℝ × E)) := Set.univ ×ˢ W
    let k (w : ℝ × E) : ℝ × M := (w.1, e.symm w.2)
    let Fc (a : P) (w : ℝ × E) := F a w.1 (e.symm w.2)
    let val (v : P × (ℝ × E)) := Fc v.1 v.2
    let J (v : P × (ℝ × E)) := (val v, fderiv ℝ (Fc v.1) v.2)
    have hJ : ContDiffOn ℝ ∞ J D := (hjets c).1
    have hW : IsOpen W := isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)
    have hD : IsOpen D := isOpen_univ.prod hW
    let active : Set (P × (ℝ × E)) := {v | η v.2.1 ≠ 0}
    let S := (D ∩ val ⁻¹' U i) ∩ active
    have hact : IsOpen active :=
      isOpen_ne_fun (hη.continuous.comp (continuous_fst.comp continuous_snd)) continuous_const
    have hS : IsOpen S := (hJ.fst.continuousOn.isOpen_inter_preimage hD (hU i)).inter hact
    have hreg := ae_surjective_fderiv_comp_at_zero_of_firstJet_submersion
      S hS (U i) (hU i) Fc (hJ.mono (fun {_} hv ↦ hv.1.1)) (ρ i) (hρ i)
      (fun _ hv ↦ hv.1.2) (hsub i)
      (fun a w hw _ _ ↦ (hjets c).2 w hw.1.1.2.2 hw.2 a)
    have hkOn : ContMDiffOn 𝓘(ℝ, ℝ × E) Im ∞ k W := by
      have ht : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × E → ℝ) W :=
        contDiff_fst.contMDiff.contMDiffOn
      have hx : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (Prod.snd : ℝ × E → E) W :=
        contDiff_snd.contMDiff.contMDiffOn
      exact ht.prodMk ((contMDiffOn_extChartAt_symm (I := I) c).comp hx (fun _ hw ↦ hw.2))
    filter_upwards [hreg] with a ha
    intro t x hx heta hmem hz
    let w : ℝ × E := (t, e x)
    have hw : w ∈ W := ⟨mem_univ _, e.map_source hx⟩
    have hkw : k w = (t, x) := Prod.ext rfl (e.left_inv hx)
    have hval : Fc a w = F a t x := congrArg (fun q : ℝ × M ↦ F a q.1 q.2) hkw
    have hmemw : Fc a w ∈ U i := by
      rw [hval]
      exact hmem
    have hs : (a, w) ∈ S := ⟨⟨⟨mem_univ _, hw⟩, hmemw⟩, heta⟩
    have hδ := ha w hs ((congrArg (ρ i) hval).trans hz)
    let Fa (q : ℝ × M) := F a q.1 q.2
    let G := ρ i ∘ Fa
    have hchart : Function.Surjective (fderiv ℝ (G ∘ k) w) := hδ
    have hFa : ContMDiff Im 𝓘(ℝ, Y) ∞ Fa := by
      have hslice : ContMDiff Im ((𝓘(ℝ, P)).prod Im) ∞ (fun q : ℝ × M ↦ (a, q)) :=
        contMDiff_const.prodMk contMDiff_id
      exact hF.comp hslice
    have hy : Fa (k w) ∈ U i := by
      change Fc a w ∈ U i
      exact hmemw
    have hr : MDifferentiableAt 𝓘(ℝ, Y) 𝓘(ℝ, Z) (ρ i) (Fa (k w)) :=
      (((hρ i).contDiffAt ((hU i).mem_nhds hy)).differentiableAt (by simp)).mdifferentiableAt
    have hG : MDifferentiableAt Im 𝓘(ℝ, Z) G (k w) :=
      hr.comp (k w) (hFa.mdifferentiableAt (by simp))
    have hk : MDifferentiableAt 𝓘(ℝ, ℝ × E) Im k w :=
      (hkOn.contMDiffAt (hW.mem_nhds hw)).mdifferentiableAt (by simp)
    have hcomp : Function.Surjective (mvfderiv 𝓘(ℝ, ℝ × E) (G ∘ k) w) := by
      rw [mvfderiv_eq_fderiv]
      exact hchart.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).surjective
    rw [mvfderiv_comp w hG hk] at hcomp
    have hm : Function.Surjective (mvfderiv Im G (k w)) := by
      intro z
      obtain ⟨v, hv⟩ := hcomp z
      exact ⟨mfderiv 𝓘(ℝ, ℝ × E) Im k w v, hv⟩
    rw [hkw] at hm
    exact hm
  obtain ⟨C, _, hcover⟩ := (isCompact_univ : IsCompact (Set.univ : Set M)).elim_nhds_subcover
    (fun c : M ↦ (extChartAt I c).source) (fun x _ ↦ extChartAt_source_mem_nhds (I := I) x)
  have hall : ∀ᵐ a : P ∂volume, ∀ j : ι × ↥C, Good j.1 (j.2 : M) a :=
    ae_all_iff.mpr (fun j ↦ hlocal j.1 j.2)
  filter_upwards [hall] with a ha
  intro i t x heta hmem hz
  obtain ⟨c, hc, hx⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
  exact ha (i, ⟨c, hc⟩) t x hx heta hmem hz

/-- Choose a single smooth homotopy. At times where the weight vanishes,
regularity of the background spatial slice suffices for spacetime transversality. -/
theorem exists_relative_transverse_spacetime_map
    {E H M Y Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Countable ι] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (F₀ : ℝ × M → Y) (h₀ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, Y) ∞ F₀)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (U : ι → Set Y) (hU : ∀ i, IsOpen (U i)) (ρ : ι → Y → Z)
    (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i))
    (hsub : ∀ i y, y ∈ U i → Function.Surjective (fderiv ℝ (ρ i) y))
    (T : Set ℝ)
    (hfixedreg : ∀ (i : ι) (t : ℝ) (x : M), t ∈ T → η t = 0 →
      F₀ (t, x) ∈ U i → ρ i (F₀ (t, x)) = 0 →
      Function.Surjective (mvfderiv I (fun y : M ↦ ρ i (F₀ (t, y))) x)) :
    ∃ G : ℝ × M → Y, ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, Y) ∞ G ∧
      (∀ t, η t = 0 → ∀ x, G (t, x) = F₀ (t, x)) ∧
      ∀ (i : ι) (t : ℝ) (x : M), t ∈ T → G (t, x) ∈ U i → ρ i (G (t, x)) = 0 →
        Function.Surjective (mvfderiv ((𝓘(ℝ, ℝ)).prod I) (fun q ↦ ρ i (G q)) (t, x)) := by
  classical
  obtain ⟨p, F, hF, _, hfixed, hAE⟩ :=
    exists_relative_transverse_spacetime_family F₀ h₀ η hη U hU ρ hρ hsub
  obtain ⟨a, ha⟩ := Filter.Eventually.exists hAE
  let Im := (𝓘(ℝ, ℝ)).prod I
  let G (q : ℝ × M) := F a q.1 q.2
  have hs : ContMDiff Im ((𝓘(ℝ, Fin p → ℝ)).prod Im) ∞ (fun q : ℝ × M ↦ (a, q)) :=
    contMDiff_const.prodMk contMDiff_id
  have hG : ContMDiff Im 𝓘(ℝ, Y) ∞ G := hF.comp hs
  refine ⟨G, hG, hfixed a, ?_⟩
  intro i t x ht hmem hz
  by_cases heta : η t = 0
  · let k (y : M) : ℝ × M := (t, y)
    have hk : ContMDiff I Im ∞ k := contMDiff_const.prodMk contMDiff_id
    have hval : G (t, x) = F₀ (t, x) := hfixed a t heta x
    have hbg := hfixedreg i t x ht heta (hval ▸ hmem) ((congrArg (ρ i) hval).symm.trans hz)
    have heq : (ρ i ∘ G) ∘ k = fun y : M ↦ ρ i (F₀ (t, y)) :=
      funext fun y ↦ congrArg (ρ i) (hfixed a t heta y)
    have hcomp : Function.Surjective (mvfderiv I ((ρ i ∘ G) ∘ k) x) := by
      rw [heq]
      exact hbg
    have hr : MDifferentiableAt 𝓘(ℝ, Y) 𝓘(ℝ, Z) (ρ i) (G (k x)) :=
      (((hρ i).contDiffAt ((hU i).mem_nhds hmem)).differentiableAt (by simp)).mdifferentiableAt
    have hread : MDifferentiableAt Im 𝓘(ℝ, Z) (ρ i ∘ G) (k x) :=
      hr.comp (k x) (hG.mdifferentiableAt (by simp))
    rw [mvfderiv_comp x hread (hk.mdifferentiableAt (by simp))] at hcomp
    intro z
    obtain ⟨v, hv⟩ := hcomp z
    exact ⟨mfderiv I Im k x v, hv⟩
  · exact ha i t x heta hmem hz

open MeasureTheory GlobalEmbedding.Paper in
/-- Perturb a normal homotopy within the normal spaces of the same immersion.
At each zero the spacetime derivative has image equal to the current normal space. -/
theorem exists_relative_transverse_normal_spacetime_map
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    {N : ℕ} (i : M → EuclideanSpace ℝ (Fin N))
    (hi : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) i x))
    (F₀ : ℝ × M → EuclideanSpace ℝ (Fin N))
    (h₀ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ F₀)
    (hν : ∀ t x, F₀ (t, x) ∈ normalSpace (I := I) i x)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (T : Set ℝ)
    (hfixreg : ∀ t x, t ∈ T → η t = 0 → F₀ (t, x) = 0 →
      normalSpace (I := I) i x ≤ (mvfderiv I (fun y : M ↦ F₀ (t, y)) x).toLinearMap.range) :
    ∃ G : ℝ × M → EuclideanSpace ℝ (Fin N),
      ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ G ∧
      (∀ t x, G (t, x) ∈ normalSpace (I := I) i x) ∧
      (∀ t, η t = 0 → ∀ x, G (t, x) = F₀ (t, x)) ∧
      ∀ t x, t ∈ T → G (t, x) = 0 →
        (mvfderiv ((𝓘(ℝ, ℝ)).prod I) G (t, x)).toLinearMap.range =
          normalSpace (I := I) i x := by
  classical
  let A := EuclideanSpace ℝ (Fin N)
  let ν (x : M) : Submodule ℝ A := normalSpace (I := I) i x
  let P (x : M) : A →L[ℝ] A := (ν x).starProjection
  have hP : ContMDiff I 𝓘(ℝ, A →L[ℝ] A) ∞ P := smooth_immersion_normal_projection i hi hinj
  obtain ⟨p, F, hF, _, hfixed, hjets⟩ :=
    exists_relative_submersive_spacetime_jet_family F₀ h₀ η hη
  let B := Fin p → ℝ
  let Im := (𝓘(ℝ, ℝ)).prod I
  let G (a : B) (q : ℝ × M) : A := P q.2 (F a q.1 q.2)
  have hfield : ContMDiff Im 𝓘(ℝ, A →L[ℝ] A) ∞ (fun q : ℝ × M ↦ P q.2) :=
    hP.comp contMDiff_snd
  have hG (a : B) : ContMDiff Im 𝓘(ℝ, A) ∞ (G a) := by
    have hs : ContMDiff Im ((𝓘(ℝ, B)).prod Im) ∞ (fun q : ℝ × M ↦ (a, q)) :=
      contMDiff_const.prodMk contMDiff_id
    exact hfield.clm_apply (hF.comp hs)
  have hGin (a : B) (q : ℝ × M) : G a q ∈ ν q.2 := (ν q.2).starProjection_apply_mem _
  have hGfixed (a : B) (t : ℝ) (ht : η t = 0) (x : M) : G a (t, x) = F₀ (t, x) := by
    change (ν x).starProjection (F a t x) = F₀ (t, x)
    rw [hfixed a t ht x]
    exact (ν x).starProjection_eq_self_iff.mpr (hν t x)
  have hupper (a : B) (q : ℝ × M) (hz : G a q = 0) :
      (mvfderiv Im (G a) q).toLinearMap.range ≤ ν q.2 := by
    have hproj := mvfderiv_projected_map_at_zero (I := Im) (fun u : ℝ × M ↦ P u.2) (G a)
      (x := q) (hfield.mdifferentiableAt (by simp)) ((hG a).mdifferentiableAt (by simp))
      (fun u ↦ (ν u.2).starProjection_eq_self_iff.mpr (hGin a u)) hz
    rintro _ ⟨v, rfl⟩
    exact (ν q.2).starProjection_eq_self_iff.mp (DFunLike.congr_fun hproj.symm v)
  let V (c : M) : Set M := (extChartAt I c).source ∩ P ⁻¹' Metric.ball (P c) 1
  have hV (c : M) : V c ∈ 𝓝 c :=
    Filter.inter_mem (extChartAt_source_mem_nhds (I := I) c)
      (hP.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one))
  let Good (c : M) (a : B) := ∀ (t : ℝ) (x : M), x ∈ V c → η t ≠ 0 → G a (t, x) = 0 →
    ν x ≤ (mvfderiv Im (G a) (t, x)).toLinearMap.range
  have hlocal (c : M) : ∀ᵐ a : B ∂volume, Good c a := by
    let e := extChartAt I c
    let O : Set (ℝ × E) := Set.univ ×ˢ e.target
    let k (w : ℝ × E) : ℝ × M := (w.1, e.symm w.2)
    let Pc (w : ℝ × E) : A →L[ℝ] A := P (e.symm w.2)
    let K := ν c
    let πc : A →L[ℝ] K := K.orthogonalProjectionOnto
    let W := O ∩ Pc ⁻¹' Metric.ball (P c) 1
    let U := W ×ˢ (Set.univ : Set A)
    let ρ (v : (ℝ × E) × A) : K := πc (Pc v.1 v.2)
    have hO : IsOpen O := isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)
    have hPc : ContDiffOn ℝ ∞ Pc O :=
      (fixed_chart_smooth_normal_projection i hi hinj c).comp
        (f := Prod.snd) contDiff_snd.contDiffOn (fun {_} hw ↦ hw.2)
    have hW : IsOpen W := hPc.continuousOn.isOpen_inter_preimage hO Metric.isOpen_ball
    have hU : IsOpen U := hW.prod isOpen_univ
    have hπP : ContDiffOn ℝ ∞ (fun v : (ℝ × E) × A ↦ Pc v.1) U :=
      (hPc.mono Set.inter_subset_left).comp (f := Prod.fst) contDiff_fst.contDiffOn
        (fun {_} hv ↦ hv.1)
    have hρ : ContDiffOn ℝ ∞ ρ U :=
      πc.contDiff.comp_contDiffOn (hπP.clm_apply contDiff_snd.contDiffOn)
    have hsub (v : (ℝ × E) × A) (hv : v ∈ U) :
        Function.Surjective ((fderiv ℝ ρ v).comp (ContinuousLinearMap.inr ℝ (ℝ × E) A)) := by
      have hd := (hρ.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)
      have hs := hd.hasFDerivAt.comp (f := fun y : A ↦ (v.1, y)) v.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) v.1 v.2)
      have heq : (fderiv ℝ ρ v).comp (ContinuousLinearMap.inr ℝ (ℝ × E) A) =
          πc.comp (Pc v.1) := hs.unique (πc.comp (Pc v.1)).hasFDerivAt
      rw [heq]
      have hgap : ‖(ν (e.symm v.1.2)).starProjection - K.starProjection‖ < 1 := by
        have hb : Pc v.1 ∈ Metric.ball (P c) 1 := hv.1.2
        change ‖Pc v.1 - P c‖ < 1
        exact (mem_ball_iff_norm (a := P c) (b := Pc v.1)).mp hb
      intro z
      obtain ⟨u, hu⟩ :=
        (CriticalEmbedding.Reference.nearby_planeProjection_bijective (ν (e.symm v.1.2)) K hgap).surjective z
      refine ⟨(u : A), ?_⟩
      change πc ((ν (e.symm v.1.2)).starProjection (u : A)) = z
      rw [Submodule.starProjection_mem_subspace_eq_self u]
      exact hu
    let Fc (a : B) (w : ℝ × E) := F a w.1 (e.symm w.2)
    let S := ((Set.univ : Set B) ×ˢ W) ∩ {v : B × (ℝ × E) | η v.2.1 ≠ 0}
    have hS : IsOpen S := (isOpen_univ.prod hW).inter
      (isOpen_ne_fun (hη.continuous.comp (continuous_fst.comp continuous_snd)) continuous_const)
    have hJF : ContDiffOn ℝ ∞ (fun v : B × (ℝ × E) ↦
        (Fc v.1 v.2, fderiv ℝ (Fc v.1) v.2)) (Set.univ ×ˢ O) := (hjets c).1
    have hreg := ae_surjective_fderiv_fiber_comp_at_zero_of_firstJet_submersion
      S hS U hU Fc (hJF.mono (fun {_} h ↦ ⟨h.1.1, h.1.2.1⟩)) ρ hρ
      (fun _ hv ↦ ⟨hv.1.2, mem_univ _⟩) hsub
      (fun a w hw _ _ ↦ (hjets c).2 w hw.1.2.1.2 hw.2 a)
    have hkOn : ContMDiffOn 𝓘(ℝ, ℝ × E) Im ∞ k O := by
      have ht : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × E → ℝ) O :=
        contDiff_fst.contMDiff.contMDiffOn
      have hx : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (Prod.snd : ℝ × E → E) O :=
        contDiff_snd.contMDiff.contMDiffOn
      exact ht.prodMk ((contMDiffOn_extChartAt_symm (I := I) c).comp hx (fun _ hw ↦ hw.2))
    filter_upwards [hreg] with a ha
    intro t x hx heta hz
    let w : ℝ × E := (t, e x)
    have hkw : k w = (t, x) := Prod.ext rfl (e.left_inv hx.1)
    have hw : w ∈ O := ⟨mem_univ _, e.map_source hx.1⟩
    have hPw : Pc w = P x := congrArg P (e.left_inv hx.1)
    have hball : Pc w ∈ Metric.ball (P c) 1 := by
      rw [hPw]
      exact hx.2
    have hwW : w ∈ W := ⟨hw, hball⟩
    have hs : (a, w) ∈ S := ⟨⟨mem_univ _, hwW⟩, heta⟩
    have hzero : ρ (w, Fc a w) = 0 := by
      change πc (G a (k w)) = 0
      rw [hkw, hz, map_zero]
    let g := πc ∘ G a
    have hchart : Function.Surjective (fderiv ℝ (g ∘ k) w) := ha w hs hzero
    have hg : ContMDiff Im 𝓘(ℝ, ↥K) ∞ g := πc.contDiff.contMDiff.comp (hG a)
    have hk := (hkOn.contMDiffAt (hO.mem_nhds hw)).mdifferentiableAt (by simp)
    have hm : Function.Surjective (mvfderiv 𝓘(ℝ, ℝ × E) (g ∘ k) w) := by
      rw [mvfderiv_eq_fderiv]
      exact hchart.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).surjective
    rw [mvfderiv_comp w (hg.mdifferentiableAt (by simp)) hk] at hm
    have hread : Function.Surjective (mvfderiv Im g (k w)) := by
      intro z
      obtain ⟨v, hv⟩ := hm z
      exact ⟨mfderiv 𝓘(ℝ, ℝ × E) Im k w v, hv⟩
    rw [hkw] at hread
    have hπDG (v : TangentSpace Im (t, x)) :
        mvfderiv Im g (t, x) v = πc (mvfderiv Im (G a) (t, x) v) := by
      change mvfderiv Im ((fun y : A ↦ πc y) ∘ G a) (t, x) v = _
      have hπ : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, ↥K) πc (G a (t, x)) :=
        πc.differentiableAt.mdifferentiableAt
      rw [mvfderiv_comp (t, x) hπ
        ((hG a).mdifferentiableAt (by simp)), mvfderiv_eq_fderiv, πc.fderiv] <;> rfl
    have hgap : ‖(ν x).starProjection - K.starProjection‖ < 1 := by
      have hb : P x ∈ Metric.ball (P c) 1 := hx.2
      change ‖P x - P c‖ < 1
      exact (mem_ball_iff_norm (a := P c) (b := P x)).mp hb
    intro z hzν
    obtain ⟨v, hv⟩ := hread (πc z)
    have hin : mvfderiv Im (G a) (t, x) v ∈ ν x := hupper a (t, x) hz ⟨v, rfl⟩
    have hsame : (⟨mvfderiv Im (G a) (t, x) v, hin⟩ : ν x) = ⟨z, hzν⟩ :=
      (CriticalEmbedding.Reference.nearby_planeProjection_bijective (ν x) K hgap).injective
        ((hπDG v).symm.trans hv)
    exact ⟨v, congrArg Subtype.val hsame⟩
  obtain ⟨C, _, hcover⟩ := (isCompact_univ : IsCompact (Set.univ : Set M)).elim_nhds_subcover
    V (fun x _ ↦ hV x)
  have hall : ∀ᵐ a : B ∂volume, ∀ c : ↥C, Good (c : M) a :=
    ae_all_iff.mpr (fun c ↦ hlocal c)
  obtain ⟨a, ha⟩ := Filter.Eventually.exists hall
  refine ⟨G a, hG a, fun t x ↦ hGin a (t, x), hGfixed a, ?_⟩
  intro t x ht hz
  refine le_antisymm (hupper a (t, x) hz) ?_
  by_cases heta : η t = 0
  · let k (y : M) : ℝ × M := (t, y)
    have hk : ContMDiff I Im ∞ k := contMDiff_const.prodMk contMDiff_id
    have heq : G a ∘ k = fun y : M ↦ F₀ (t, y) := funext fun y ↦ hGfixed a t heta y
    have hslice : ν x ≤ (mvfderiv I (G a ∘ k) x).toLinearMap.range := by
      rw [heq]
      exact hfixreg t x ht heta ((hGfixed a t heta x).symm.trans hz)
    intro z hzin
    obtain ⟨v, hv⟩ := hslice hzin
    change mvfderiv I (G a ∘ k) x v = z at hv
    rw [mvfderiv_comp x ((hG a).mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp))] at hv
    exact ⟨mfderiv I Im k x v, hv⟩
  · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
    exact ha ⟨c, hc⟩ t x hxc heta hz

open MeasureTheory GlobalEmbedding.Paper in
/-- A smooth immersion into twice the source dimension admits a normal section
transverse to zero with finitely many zeros. -/
theorem exists_transverse_normal_section_finite_zero_set
    {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E = n) (i : M → EuclideanSpace ℝ (Fin (2 * n)))
    (hi : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n))) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n))) i x)) :
    ∃ s : M → EuclideanSpace ℝ (Fin (2 * n)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * n))) ∞ s ∧
      (∀ x, s x ∈ normalSpace (I := I) i x) ∧
      (∀ x, s x = 0 →
        (mvfderiv I s x).toLinearMap.range = normalSpace (I := I) i x) ∧
      (s ⁻¹' {0}).Finite := by
  classical
  let A := EuclideanSpace ℝ (Fin (2 * n))
  let B := Fin 1 → ℝ
  let Im := (𝓘(ℝ, ℝ)).prod I
  let ν (x : M) : Submodule ℝ A := normalSpace (I := I) i x
  let P (x : M) : A →L[ℝ] A := (ν x).starProjection
  have hP : ContMDiff I 𝓘(ℝ, A →L[ℝ] A) ∞ P := smooth_immersion_normal_projection i hi hinj
  have hdimν (x : M) : Module.finrank ℝ (ν x) = n := by
    have h := immersion_normal_rank (I := I) i x (hinj x)
    change Module.finrank ℝ (ν x) = 2 * n - Module.finrank ℝ E at h
    omega
  obtain ⟨G, hG, hGin, _, hGrange⟩ := exists_relative_transverse_normal_spacetime_map
    i hi hinj (fun _ ↦ (0 : A)) contMDiff_const (fun _ x ↦ (ν x).zero_mem)
    (fun _ : ℝ ↦ (1 : ℝ)) contDiff_const Set.univ (fun _ _ _ h ↦ (one_ne_zero h).elim)
  let ev : B →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  let inc : ℝ →L[ℝ] B := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hinc (a : B) : inc (ev a) = a := by
    funext j
    exact congrArg a (Subsingleton.elim 0 j)
  let sect (a : B) (x : M) := G (ev a, x)
  have hsect (a : B) : ContMDiff I 𝓘(ℝ, A) ∞ (sect a) := hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hinsect (a : B) (x : M) : sect a x ∈ ν x := hGin (ev a) x
  have hupper (a : B) (x : M) (hz : sect a x = 0) :
      (mvfderiv I (sect a) x).toLinearMap.range ≤ ν x := by
    have hproj := mvfderiv_projected_map_at_zero (I := I) P (sect a) (x := x)
      (hP.mdifferentiableAt (by simp)) ((hsect a).mdifferentiableAt (by simp))
      (fun y ↦ (ν y).starProjection_eq_self_iff.mpr (hinsect a y)) hz
    rintro _ ⟨v, rfl⟩
    exact (ν x).starProjection_eq_self_iff.mp (DFunLike.congr_fun hproj.symm v)
  let V (c : M) : Set M := (extChartAt I c).source ∩ P ⁻¹' Metric.ball (P c) 1
  have hV (c : M) : V c ∈ 𝓝 c :=
    Filter.inter_mem (extChartAt_source_mem_nhds (I := I) c)
      (hP.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one))
  let Good (c : M) (a : B) := ∀ x ∈ V c, sect a x = 0 →
    ν x ≤ (mvfderiv I (sect a) x).toLinearMap.range
  have hlocal (c : M) : ∀ᵐ a : B ∂volume, Good c a := by
    let e := extChartAt I c
    let K := ν c
    let πc : A →L[ℝ] K := K.orthogonalProjectionOnto
    let r := πc ∘ G
    have hr : ContMDiff Im 𝓘(ℝ, ↥K) ∞ r := πc.contDiff.contMDiff.comp hG
    have hπG (q : ℝ × M) (u : TangentSpace Im q) :
        mvfderiv Im r q u = πc (mvfderiv Im G q u) := by
      change mvfderiv Im ((fun y : A ↦ πc y) ∘ G) q u = _
      have hπ : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, ↥K) πc (G q) := πc.differentiableAt.mdifferentiableAt
      rw [mvfderiv_comp q hπ
        (hG.mdifferentiableAt (by simp)), mvfderiv_eq_fderiv, πc.fderiv] <;> rfl
    let W := e.target ∩ (fun y : E ↦ P (e.symm y)) ⁻¹' Metric.ball (P c) 1
    let S := (Set.univ : Set B) ×ˢ W
    let k (v : B × E) : ℝ × M := (ev v.1, e.symm v.2)
    let f := r ∘ k
    have he : IsOpen e.target := isOpen_extChartAt_target (I := I) c
    have hW : IsOpen W := (fixed_chart_smooth_normal_projection i hi hinj c).continuousOn.isOpen_inter_preimage
      he Metric.isOpen_ball
    have hS : IsOpen S := isOpen_univ.prod hW
    have hk : ContMDiffOn 𝓘(ℝ, B × E) Im ∞ k S := by
      have h₁ : ContMDiffOn 𝓘(ℝ, B × E) 𝓘(ℝ, ℝ) ∞ (fun v : B × E ↦ ev v.1) S :=
        (ev.contDiff.comp contDiff_fst).contMDiff.contMDiffOn
      have h₂ : ContMDiffOn 𝓘(ℝ, B × E) 𝓘(ℝ, E) ∞ (Prod.snd : B × E → E) S :=
        contDiff_snd.contMDiff.contMDiffOn
      exact h₁.prodMk ((contMDiffOn_extChartAt_symm (I := I) c).comp h₂ (fun _ hv ↦ hv.2.1))
    have hf : ContDiffOn ℝ ∞ f S := (hr.comp_contMDiffOn hk).contDiffOn
    have htotal (v : B × E) (hv : v ∈ S) (hz : f v = 0) : Function.Surjective (fderiv ℝ f v) := by
      let x := e.symm v.2
      let q := k v
      have hx : x ∈ e.source := e.map_target hv.2.1
      have hb : P x ∈ Metric.ball (P c) 1 := hv.2.2
      have hgap : ‖(ν x).starProjection - K.starProjection‖ < 1 := by
        change ‖P x - P c‖ < 1
        exact (mem_ball_iff_norm (a := P c) (b := P x)).mp hb
      have hbij := CriticalEmbedding.Reference.nearby_planeProjection_bijective (ν x) K hgap
      have hsubzero : (⟨G q, hGin q.1 q.2⟩ : ν x) = 0 := by
        apply hbij.injective
        change f v = πc 0
        rw [map_zero]
        exact hz
      have hzG : G q = 0 := congrArg Subtype.val hsubzero
      have hGR : (mvfderiv Im G q).toLinearMap.range = ν x :=
        hGrange q.1 q.2 (mem_univ _) hzG
      have hrOnto : Function.Surjective (mvfderiv Im r q) := by
        intro z
        obtain ⟨b, hπb⟩ := hbij.surjective z
        have hbmem : (b : A) ∈ (mvfderiv Im G q).toLinearMap.range := by
          rw [hGR]
          exact b.property
        obtain ⟨u, hu⟩ := hbmem
        refine ⟨u, (hπG q u).trans ?_⟩
        exact (congrArg πc hu).trans hπb
      let ψ (u : ℝ × M) : B × E := (inc u.1, e u.2)
      have hψq : ψ q = v := Prod.ext (hinc v.1) (e.right_inv hv.2.1)
      have hψ : ContMDiffAt Im 𝓘(ℝ, B × E) ∞ ψ q := by
        have ht : ContMDiff Im 𝓘(ℝ, B) ∞ (fun u : ℝ × M ↦ inc u.1) :=
          inc.contDiff.contMDiff.comp contMDiff_fst
        have hqsrc : q.2 ∈ (extChartAt I c).source := hx
        rw [extChartAt_source I c] at hqsrc
        have heAt : ContMDiffAt I 𝓘(ℝ, E) ∞ e q.2 :=
          contMDiffAt_extChartAt' (I := I) (x := c) hqsrc
        exact ht.contMDiffAt.prodMk_space (heAt.comp q contMDiff_snd.contMDiffAt)
      have hnear : f ∘ ψ =ᶠ[𝓝 q] r := by
        have hsrc : e.source ∈ 𝓝 q.2 := (isOpen_extChartAt_source (I := I) c).mem_nhds hx
        filter_upwards [(continuous_snd : Continuous (Prod.snd : ℝ × M → M)).continuousAt.preimage_mem_nhds hsrc]
          with u hu
        change r (u.1, e.symm (e u.2)) = r u
        exact congrArg (fun y : M ↦ r (u.1, y)) (e.left_inv hu)
      have hD : mvfderiv Im (f ∘ ψ) q = mvfderiv Im r q := by
        apply ContinuousLinearMap.ext
        intro u
        exact DFunLike.congr_fun (hnear.mfderiv_eq (I := Im) (I' := 𝓘(ℝ, ↥K))) u
      have hfs : MDifferentiableAt 𝓘(ℝ, B × E) 𝓘(ℝ, ↥K) f (ψ q) := by
        rw [hψq]
        exact ((hf.contDiffAt (hS.mem_nhds hv)).differentiableAt (by simp)).mdifferentiableAt
      rw [← hD, mvfderiv_comp q hfs (hψ.mdifferentiableAt (by simp)), mvfderiv_eq_fderiv] at hrOnto
      have hsur : Function.Surjective (fderiv ℝ f (ψ q)) := by
        intro z
        obtain ⟨u, hu⟩ := hrOnto z
        exact ⟨NormedSpace.fromTangentSpace (𝕜 := ℝ) (ψ q) (mfderiv Im 𝓘(ℝ, B × E) ψ q u), hu⟩
      simpa only [hψq] using hsur
    have hAE := ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq
      (p := 1) (hdim.trans (hdimν c).symm) S hS f hf (fun v hv hz _ ↦ htotal v hv hz)
    filter_upwards [hAE] with a ha
    intro x hx hz
    have hxy : e.symm (e x) = x := e.left_inv hx.1
    have hw : e x ∈ W := by
      refine ⟨e.map_source hx.1, ?_⟩
      change P (e.symm (e x)) ∈ Metric.ball (P c) 1
      rw [hxy]
      exact hx.2
    have hfzero : f (a, e x) = 0 := by
      change πc (sect a (e.symm (e x))) = 0
      rw [hxy, hz, map_zero]
    let rr := πc ∘ sect a
    have hrr : ContMDiff I 𝓘(ℝ, ↥K) ∞ rr := πc.contDiff.contMDiff.comp (hsect a)
    have hchart : Function.Surjective (fderiv ℝ (rr ∘ e.symm) (e x)) :=
      ha (e x) ⟨mem_univ _, hw⟩ hfzero
    have hmc : Function.Surjective (mvfderiv 𝓘(ℝ, E) (rr ∘ e.symm) (e x)) := by
      rw [mvfderiv_eq_fderiv]
      exact hchart.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)).surjective
    have hes : MDifferentiableAt 𝓘(ℝ, E) I e.symm (e x) :=
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).contMDiffAt
        (he.mem_nhds hw.1)).mdifferentiableAt (by simp)
    rw [mvfderiv_comp (e x) (hrr.mdifferentiableAt (by simp)) hes] at hmc
    have hRead : Function.Surjective (mvfderiv I rr (e.symm (e x))) := by
      intro z
      obtain ⟨u, hu⟩ := hmc z
      exact ⟨mfderiv 𝓘(ℝ, E) I e.symm (e x) u, hu⟩
    rw [hxy] at hRead
    have hπs (u : TangentSpace I x) : mvfderiv I rr x u = πc (mvfderiv I (sect a) x u) := by
      change mvfderiv I ((fun y : A ↦ πc y) ∘ sect a) x u = _
      have hπ : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, ↥K) πc (sect a x) := πc.differentiableAt.mdifferentiableAt
      rw [mvfderiv_comp x hπ
        ((hsect a).mdifferentiableAt (by simp)), mvfderiv_eq_fderiv, πc.fderiv] <;> rfl
    have hb : P x ∈ Metric.ball (P c) 1 := hx.2
    have hgap : ‖(ν x).starProjection - K.starProjection‖ < 1 := by
      change ‖P x - P c‖ < 1
      exact (mem_ball_iff_norm (a := P c) (b := P x)).mp hb
    intro z hzν
    obtain ⟨u, hu⟩ := hRead (πc z)
    have hmem : mvfderiv I (sect a) x u ∈ ν x := hupper a x hz ⟨u, rfl⟩
    have hsame : (⟨mvfderiv I (sect a) x u, hmem⟩ : ν x) = ⟨z, hzν⟩ :=
      (CriticalEmbedding.Reference.nearby_planeProjection_bijective (ν x) K hgap).injective
        ((hπs u).symm.trans hu)
    exact ⟨u, congrArg Subtype.val hsame⟩
  obtain ⟨C, _, hcover⟩ := (isCompact_univ : IsCompact (Set.univ : Set M)).elim_nhds_subcover
    V (fun x _ ↦ hV x)
  have hall : ∀ᵐ a : B ∂volume, ∀ c : ↥C, Good (c : M) a :=
    ae_all_iff.mpr (fun c ↦ hlocal c)
  obtain ⟨a, ha⟩ := Filter.Eventually.exists hall
  have hRange (x : M) (hz : sect a x = 0) : (mvfderiv I (sect a) x).toLinearMap.range = ν x := by
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
    exact le_antisymm (hupper a x hz) (ha ⟨c, hc⟩ x hxc hz)
  refine ⟨sect a, hsect a, hinsect a, hRange, ?_⟩
  apply finite_zeroSet_of_injective_mvfderiv (I := I) (sect a) ((hsect a).of_le (by simp))
  intro x hz
  let L := (mvfderiv I (sect a) x).toLinearMap
  change Function.Injective L
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have h := L.finrank_range_add_finrank_ker
  have hd : Module.finrank ℝ (TangentSpace I x) = n := (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans hdim
  have hR : L.range = ν x := hRange x hz
  rw [hR, hdimν x, hd] at h
  omega

open GlobalEmbedding.Paper in
/-- Two transverse normal sections of the same immersion are joined by a
transverse normal homotopy which agrees with the end sections on closed time collars. -/
theorem exists_transverse_normal_homotopy
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    {N : ℕ} (i : M → EuclideanSpace ℝ (Fin N))
    (hi : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) i x))
    (s₀ s₁ : M → EuclideanSpace ℝ (Fin N))
    (hs₀ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ s₀)
    (hs₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ s₁)
    (hν₀ : ∀ x, s₀ x ∈ normalSpace (I := I) i x)
    (hν₁ : ∀ x, s₁ x ∈ normalSpace (I := I) i x)
    (hreg₀ : ∀ x, s₀ x = 0 → (mvfderiv I s₀ x).toLinearMap.range = normalSpace (I := I) i x)
    (hreg₁ : ∀ x, s₁ x = 0 → (mvfderiv I s₁ x).toLinearMap.range = normalSpace (I := I) i x) :
    ∃ G : ℝ × M → EuclideanSpace ℝ (Fin N),
      ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ G ∧
      (∀ t x, G (t, x) ∈ normalSpace (I := I) i x) ∧
      (∀ t, t ≤ (1/6 : ℝ) → ∀ x, G (t, x) = s₀ x) ∧
      (∀ t, (5/6 : ℝ) ≤ t → ∀ x, G (t, x) = s₁ x) ∧
      ∀ t x, G (t, x) = 0 → (mvfderiv ((𝓘(ℝ, ℝ)).prod I) G (t, x)).toLinearMap.range =
        normalSpace (I := I) i x := by
  let A := EuclideanSpace ℝ (Fin N)
  let Im := (𝓘(ℝ, ℝ)).prod I
  let σ (t : ℝ) := Real.smoothTransition (3 * t - 1)
  let η (t : ℝ) := Real.smoothTransition (6 * t - 1) * Real.smoothTransition (5 - 6 * t)
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hη : ContDiff ℝ ∞ η :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hdead (t : ℝ) : η t = 0 ↔ t ≤ (1/6 : ℝ) ∨ (5/6 : ℝ) ≤ t := by
    simp only [η, mul_eq_zero, Real.smoothTransition.zero_iff_nonpos]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  let F₀ (q : ℝ × M) : A := (1 - σ q.1) • s₀ q.2 + σ q.1 • s₁ q.2
  have hσt : ContMDiff Im 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M ↦ σ q.1) :=
    hσ.contMDiff.comp contMDiff_fst
  have hF₀ : ContMDiff Im 𝓘(ℝ, A) ∞ F₀ :=
    ((contMDiff_const.sub hσt).smul (hs₀.comp contMDiff_snd)).add (hσt.smul (hs₁.comp contMDiff_snd))
  have hFν (t : ℝ) (x : M) : F₀ (t, x) ∈ normalSpace (I := I) i x :=
    (normalSpace (I := I) i x).add_mem ((normalSpace (I := I) i x).smul_mem _ (hν₀ x))
      ((normalSpace (I := I) i x).smul_mem _ (hν₁ x))
  have hleft (t : ℝ) (ht : t ≤ (1/6 : ℝ)) : (fun x : M ↦ F₀ (t, x)) = s₀ := by
    have h : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith : 3 * t - 1 ≤ 0)
    funext x
    simp only [F₀, h, sub_zero, one_smul, zero_smul, add_zero]
  have hright (t : ℝ) (ht : (5/6 : ℝ) ≤ t) : (fun x : M ↦ F₀ (t, x)) = s₁ := by
    have h : σ t = 1 := Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * t - 1)
    funext x
    simp only [F₀, h, sub_self, zero_smul, one_smul, zero_add]
  have hfixreg (t : ℝ) (x : M) (_ht : t ∈ (Set.univ : Set ℝ)) (heta : η t = 0)
      (hz : F₀ (t, x) = 0) : normalSpace (I := I) i x ≤
      (mvfderiv I (fun y : M ↦ F₀ (t, y)) x).toLinearMap.range := by
    rcases (hdead t).mp heta with ht | ht
    · rw [hleft t ht]
      exact (hreg₀ x ((congrFun (hleft t ht) x).symm.trans hz)).ge
    · rw [hright t ht]
      exact (hreg₁ x ((congrFun (hright t ht) x).symm.trans hz)).ge
  obtain ⟨G, hG, hGν, hfixed, hreg⟩ :=
    exists_relative_transverse_normal_spacetime_map i hi hinj F₀ hF₀ hFν η hη Set.univ hfixreg
  exact ⟨G, hG, hGν,
    fun t ht x ↦ (hfixed t ((hdead t).mpr (Or.inl ht)) x).trans (congrFun (hleft t ht) x),
    fun t ht x ↦ (hfixed t ((hdead t).mpr (Or.inr ht)) x).trans (congrFun (hright t ht) x),
    fun t x hz ↦ hreg t x (Set.mem_univ _) hz⟩

open Bundle GlobalEmbedding.Paper in
/-- A section of the actual normal bundle has finitely many zeros and a bijective
vertical derivative at each zero in every bundle chart containing that point. -/
theorem exists_transverse_normal_bundle_section_finite_zero_set
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, E n) ∞ M] (i : M → E (2 * n))
    (hi : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n)) i x)) :
    let I := 𝓘(ℝ, E n)
    let K := Phase1.KernelAtlasModel (E (2 * n)) (StrongDual ℝ (E n))
    let ν := fun y : M ↦ ↥(normalSpace (I := I) i y)
    let p := Phase1.immersionNormalPrebundle (I := I) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ∃ s : (x : M) → ν x,
      ContMDiff I (I.prod 𝓘(ℝ, K)) ∞ (fun x ↦ TotalSpace.mk' K (E := ν) x (s x)) ∧
      ContMDiff I 𝓘(ℝ, E (2 * n)) ∞ (fun x ↦ (s x : E (2 * n))) ∧
      {x : M | s x = 0}.Finite ∧
      ∀ x, s x = 0 → ∀ (e : Trivialization K (TotalSpace.proj : TotalSpace K ν → M))
        [MemTrivializationAtlas e], x ∈ e.baseSet →
        Function.Bijective ((e.symmL ℝ x).comp
          (mvfderiv I (fun y ↦ (e (TotalSpace.mk' K (E := ν) y (s y))).2) x)) := by
  classical
  intro I K ν p
  let _ := p.totalSpaceTopology
  let _ := p.toFiberBundle
  let _ := p.toVectorBundle
  let _ : p.IsContMDiff I ∞ := Phase1.immersionNormalPrebundle_isContMDiff (I := I) i hi hinj
  let _ := p.contMDiffVectorBundle (n := ∞) I
  have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  obtain ⟨u, hu, hnormal, hRange, hfinite⟩ :=
    exists_transverse_normal_section_finite_zero_set (I := I) hdim i hi hinj
  let s (x : M) : ν x := ⟨u x, hnormal x⟩
  have hs : ContMDiff I (I.prod 𝓘(ℝ, K)) ∞ (fun x ↦ TotalSpace.mk' K (E := ν) x (s x)) :=
    contMDiff_normalLift_of_contMDiff (n := n) (J := I) i hi hinj id contMDiff_id u hu hnormal
  have hfin : {x : M | s x = 0}.Finite := by
    apply hfinite.subset
    intro x hx
    change u x = 0
    exact congrArg (fun z : ν x ↦ (z : E (2 * n))) (show s x = 0 from hx)
  refine ⟨s, hs, hu, hfin, ?_⟩
  intro x hzero e heAtlas he
  let D := (e.symmL ℝ x).comp
    (mvfderiv I (fun y ↦ (e (TotalSpace.mk' K (E := ν) y (s y))).2) x)
  have ht : ContMDiff (I.prod 𝓘(ℝ, K)) (I.prod 𝓘(ℝ, E (2 * n))) ∞
      (fun z : TotalSpace K ν ↦ TotalSpace.mk' (E (2 * n)) (E := Bundle.Trivial M (E (2 * n)))
        z.proj (z.2 : E (2 * n))) :=
    contMDiff_normalTotalInclusion (n := n) i hi hinj
  let z₀ : TotalSpace K ν := TotalSpace.mk' K x (0 : ν x)
  have hJ : MDifferentiableAt (I.prod 𝓘(ℝ, K)) 𝓘(ℝ, E (2 * n))
      (fun z : TotalSpace K ν ↦ (z.2 : E (2 * n))) z₀ :=
    (Bundle.contMDiffAt_totalSpace.mp (ht z₀)).2.mdifferentiableAt (by simp)
  have hD : mvfderiv I u x = (normalSpace (I := I) i x).subtypeL.comp D :=
    mvfderiv_bundleMap_apply_at_section_zero
      (I := I) (F := K) (E := ν) (Z := E (2 * n)) e (fun y ↦ (normalSpace (I := I) i y).subtypeL)
      s he hzero (hs.mdifferentiableAt (by simp)) hJ
  have hu0 : u x = 0 := congrArg (fun z : ν x ↦ (z : E (2 * n))) hzero
  have hsur : Function.Surjective D := by
    intro z
    have hz : (z : E (2 * n)) ∈ (mvfderiv I u x).toLinearMap.range := by
      rw [hRange x hu0]
      exact z.property
    obtain ⟨v, hv⟩ := hz
    refine ⟨v, Subtype.ext ?_⟩
    exact (DFunLike.congr_fun hD v).symm.trans hv
  have hdimT : Module.finrank ℝ (TangentSpace I x) = n :=
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans hdim
  have hdimν := immersion_normal_rank (I := I) i x (hinj x)
  change Module.finrank ℝ (ν x) = 2 * n - Module.finrank ℝ (E n) at hdimν
  have heqdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ (ν x) := by omega
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heqdim (f := D.toLinearMap)).mpr hsur,
    hsur⟩

open Bundle GlobalEmbedding.Paper in
/-- Two transverse sections of the normal bundle of the same immersion are joined by a
smooth normal homotopy, constant on closed end collars and transverse at its zeros. -/
theorem exists_transverse_normal_bundle_homotopy
    {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, E n) ∞ M] (i : M → E m)
    (hi : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) i x)) :
    let I := 𝓘(ℝ, E n)
    let Im := (𝓘(ℝ, ℝ)).prod I
    let K := Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n))
    let ν := fun y : M ↦ ↥(normalSpace (I := I) i y)
    let p := Phase1.immersionNormalPrebundle (I := I) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ∀ s₀ s₁ : (x : M) → ν x,
      ContMDiff I (I.prod 𝓘(ℝ, K)) ∞ (fun x ↦ TotalSpace.mk' K (E := ν) x (s₀ x)) →
      ContMDiff I (I.prod 𝓘(ℝ, K)) ∞ (fun x ↦ TotalSpace.mk' K (E := ν) x (s₁ x)) →
      (∀ x, s₀ x = 0 → ∀ (e : Trivialization K (TotalSpace.proj : TotalSpace K ν → M))
        [MemTrivializationAtlas e], x ∈ e.baseSet →
        Function.Surjective ((e.symmL ℝ x).comp
          (mvfderiv I (fun y ↦ (e (TotalSpace.mk' K (E := ν) y (s₀ y))).2) x))) →
      (∀ x, s₁ x = 0 → ∀ (e : Trivialization K (TotalSpace.proj : TotalSpace K ν → M))
        [MemTrivializationAtlas e], x ∈ e.baseSet →
        Function.Surjective ((e.symmL ℝ x).comp
          (mvfderiv I (fun y ↦ (e (TotalSpace.mk' K (E := ν) y (s₁ y))).2) x))) →
      ∃ S : ℝ → (x : M) → ν x,
        ContMDiff Im (I.prod 𝓘(ℝ, K)) ∞
          (fun q : ℝ × M ↦ TotalSpace.mk' K (E := ν) q.2 (S q.1 q.2)) ∧
        (∀ t, t ≤ (1/6 : ℝ) → S t = s₀) ∧ (∀ t, (5/6 : ℝ) ≤ t → S t = s₁) ∧
        ∀ t x, S t x = 0 → ∀ (e : Trivialization K (TotalSpace.proj : TotalSpace K ν → M))
          [MemTrivializationAtlas e], x ∈ e.baseSet →
          Function.Surjective ((e.symmL ℝ x).comp (mvfderiv Im
            (fun q : ℝ × M ↦ (e (TotalSpace.mk' K (E := ν) q.2 (S q.1 q.2))).2) (t, x))) := by
  classical
  intro I Im K ν p
  let _ := p.totalSpaceTopology
  let _ := p.toFiberBundle
  let _ := p.toVectorBundle
  let _ : p.IsContMDiff I ∞ := Phase1.immersionNormalPrebundle_isContMDiff (I := I) i hi hinj
  let _ := p.contMDiffVectorBundle (n := ∞) I
  intro s₀ s₁ hs₀ hs₁ hreg₀ hreg₁
  have ht : ContMDiff (I.prod 𝓘(ℝ, K)) (I.prod 𝓘(ℝ, E m)) ∞
      (fun z : TotalSpace K ν ↦ TotalSpace.mk' (E m) (E := Bundle.Trivial M (E m))
        z.proj (z.2 : E m)) :=
    contMDiff_normalTotalInclusion (n := n) i hi hinj
  have hinc : ContMDiff (I.prod 𝓘(ℝ, K)) 𝓘(ℝ, E m) ∞ (fun z : TotalSpace K ν ↦ (z.2 : E m)) :=
    fun z ↦ (Bundle.contMDiffAt_totalSpace.mp (ht z)).2
  have hrange (s : (x : M) → ν x)
      (hs : ContMDiff I (I.prod 𝓘(ℝ, K)) ∞ (fun x ↦ TotalSpace.mk' K (E := ν) x (s x)))
      (hr : ∀ x, s x = 0 → ∀ (e : Trivialization K (TotalSpace.proj : TotalSpace K ν → M))
        [MemTrivializationAtlas e], x ∈ e.baseSet → Function.Surjective ((e.symmL ℝ x).comp
          (mvfderiv I (fun y ↦ (e (TotalSpace.mk' K (E := ν) y (s y))).2) x)))
      (x : M) (hx : (s x : E m) = 0) :
      (mvfderiv I (fun y ↦ (s y : E m)) x).toLinearMap.range = normalSpace (I := I) i x := by
    let e := trivializationAt K ν x
    have he : x ∈ e.baseSet := mem_baseSet_trivializationAt K ν x
    have hz : s x = 0 := Subtype.ext hx
    let D := (e.symmL ℝ x).comp (mvfderiv I (fun y ↦ (e (TotalSpace.mk' K (E := ν) y (s y))).2) x)
    have hD : mvfderiv I (fun y ↦ (s y : E m)) x = (normalSpace (I := I) i x).subtypeL.comp D :=
      mvfderiv_bundleMap_apply_at_section_zero (I := I) (F := K) (E := ν) (Z := E m)
        e (fun y ↦ (normalSpace (I := I) i y).subtypeL) s he hz (hs.mdifferentiableAt (by simp))
        ((hinc (TotalSpace.mk' K x (0 : ν x))).mdifferentiableAt (by simp))
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change mvfderiv I (fun y ↦ (s y : E m)) x v ∈ normalSpace (I := I) i x
      rw [hD]
      exact (D v).property
    · intro z hzmem
      obtain ⟨v, hv⟩ := hr x hz e he ⟨z, hzmem⟩
      refine ⟨v, (DFunLike.congr_fun hD v).trans ?_⟩
      exact congrArg (fun u : ν x ↦ (u : E m)) hv
  obtain ⟨G, hG, hGν, hleft, hright, hreg⟩ := exists_transverse_normal_homotopy i hi hinj
    (fun x ↦ (s₀ x : E m)) (fun x ↦ (s₁ x : E m)) (hinc.comp hs₀) (hinc.comp hs₁)
    (fun x ↦ (s₀ x).property) (fun x ↦ (s₁ x).property) (hrange s₀ hs₀ hreg₀) (hrange s₁ hs₁ hreg₁)
  let S (t : ℝ) (x : M) : ν x := ⟨G (t, x), hGν t x⟩
  let σ (q : ℝ × M) : TotalSpace K ν := TotalSpace.mk' K q.2 (S q.1 q.2)
  have hσ : ContMDiff Im (I.prod 𝓘(ℝ, K)) ∞ σ :=
    contMDiff_normalLift_of_contMDiff (n := n) (J := Im) i hi hinj Prod.snd contMDiff_snd
      G hG (fun q ↦ hGν q.1 q.2)
  refine ⟨S, hσ, fun t ht' ↦ funext (fun x ↦ Subtype.ext (hleft t ht' x)),
    fun t ht' ↦ funext (fun x ↦ Subtype.ext (hright t ht' x)), ?_⟩
  intro t x hz e heAtlas he
  let D := (e.symmL ℝ x).comp (mvfderiv Im (fun q ↦ (e (σ q)).2) (t, x))
  have hD : mvfderiv Im G (t, x) = (normalSpace (I := I) i x).subtypeL.comp D :=
    mvfderiv_bundleMap_apply_at_param_zero (I := I) (IY := Im) (F := K) (E := ν) (Z := E m)
      (y := (t, x)) e (fun y ↦ (normalSpace (I := I) i y).subtypeL) σ he hz
      (hσ.mdifferentiableAt (by simp)) ((hinc (TotalSpace.mk' K x (0 : ν x))).mdifferentiableAt (by simp))
  have hzero : G (t, x) = 0 := congrArg (fun u : ν x ↦ (u : E m)) hz
  intro z
  have hmem : (z : E m) ∈ (mvfderiv Im G (t, x)).toLinearMap.range := by
    rw [hreg t x hzero]
    exact z.property
  obtain ⟨v, hv⟩ := hmem
  refine ⟨v, Subtype.ext ?_⟩
  exact (DFunLike.congr_fun hD v).symm.trans hv

open Bundle GlobalEmbedding.Paper in
/-- The full real-time zero set of a transverse normal homotopy is a smooth curve.
Its inclusion identifies its tangent at each zero with the kernel of the ambient derivative. -/
theorem exists_normal_homotopy_zero_set_manifold
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (i : M → E (2 * n))
    (hi : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n)) i x)) :
    let I := 𝓘(ℝ, E n)
    let Im := (𝓘(ℝ, ℝ)).prod I
    let K := Phase1.KernelAtlasModel (E (2 * n)) (StrongDual ℝ (E n))
    let ν := fun x : M ↦ ↥(normalSpace (I := I) i x)
    let p := Phase1.immersionNormalPrebundle (I := I) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ∀ S : ℝ → (x : M) → ν x,
      ContMDiff Im (I.prod 𝓘(ℝ, K)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' K (E := ν) q.2 (S q.1 q.2)) →
      (∀ t x, S t x = 0 → ∀ (e : Trivialization K (TotalSpace.proj : TotalSpace K ν → M))
        [MemTrivializationAtlas e], x ∈ e.baseSet →
        Function.Surjective ((e.symmL ℝ x).comp (mvfderiv Im
          (fun q : ℝ × M ↦ (e (TotalSpace.mk' K (E := ν) q.2 (S q.1 q.2))).2) (t, x)))) →
      let Z : Set (ℝ × M) := {q | S q.1 q.2 = 0}
      ∃ cs : ChartedSpace (E 1) ↥Z,
        letI := cs
        IsManifold 𝓘(ℝ, E 1) ∞ ↥Z ∧
        ContMDiff 𝓘(ℝ, E 1) Im ∞ (Subtype.val : ↥Z → ℝ × M) ∧
        ∀ z : ↥Z, Function.Injective (mfderiv 𝓘(ℝ, E 1) Im (Subtype.val : ↥Z → ℝ × M) z) ∧
          (mfderiv 𝓘(ℝ, E 1) Im (Subtype.val : ↥Z → ℝ × M) z).toLinearMap.range =
            (mvfderiv Im (fun q : ℝ × M ↦ (S q.1 q.2 : E (2 * n))) z.val).toLinearMap.ker := by
  classical
  intro I Im K ν p
  let _ := p.totalSpaceTopology
  let _ := p.toFiberBundle
  let _ := p.toVectorBundle
  let _ : p.IsContMDiff I ∞ := Phase1.immersionNormalPrebundle_isContMDiff (I := I) i hi hinj
  let _ := p.contMDiffVectorBundle (n := ∞) I
  intro S hσ hreg Z
  let σ (q : ℝ × M) : TotalSpace K ν := TotalSpace.mk' K q.2 (S q.1 q.2)
  let G (q : ℝ × M) : E (2 * n) := S q.1 q.2
  change ContMDiff Im (I.prod 𝓘(ℝ, K)) ∞ σ at hσ
  have hE : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hK : Module.finrank ℝ K = n := by
    let d : Module.Dual ℝ (E n) ≃ₗ[ℝ] StrongDual ℝ (E n) := LinearMap.toContinuousLinearMap
    have hd : Module.finrank ℝ (StrongDual ℝ (E n)) = n :=
      d.symm.finrank_eq.trans (Subspace.dual_finrank_eq.trans hE)
    change Module.finrank ℝ (Fin (Module.finrank ℝ (E (2 * n)) -
      Module.finrank ℝ (StrongDual ℝ (E n))) → ℝ) = n
    rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin, hd]
    omega
  have htime : Module.finrank ℝ (ℝ × E n) = 1 + n := by
    rw [Module.finrank_prod, Module.finrank_self, hE]
  have hone : Module.finrank ℝ (E 1) = 1 := finrank_euclideanSpace_fin
  have hdim : Module.finrank ℝ (ℝ × E n) = Module.finrank ℝ K + Module.finrank ℝ (E 1) := by
    rw [htime, hK, hone, Nat.add_comm]
  have hlocal (z : ↥Z) : ∃ U : Set (ℝ × M), ∃ φ : ℝ × M → K,
      IsOpen U ∧ z.val ∈ U ∧ ContMDiffOn Im 𝓘(ℝ, K) ∞ φ U ∧
      Function.Surjective (mvfderiv Im φ z.val) ∧ ∀ q ∈ U, q ∈ Z ↔ φ q = 0 := by
    let e := trivializationAt K ν z.val.2
    let φ (q : ℝ × M) := (e (σ q)).2
    have hb : z.val.2 ∈ e.baseSet := mem_baseSet_trivializationAt K ν _
    refine ⟨σ ⁻¹' e.source, φ, e.open_source.preimage hσ.continuous,
      e.mem_source.mpr hb, ?_, ?_, ?_⟩
    · exact ((Bundle.Trivialization.contMDiffOn_iff (e := e) (IB := I) (IM := Im)
        (n := ∞) (Set.mapsTo_preimage σ e.source)).mp hσ.contMDiffOn).2
    · let c := e.continuousLinearEquivAt ℝ z.val.2 hb
      have hsur : Function.Surjective ((e.symmL ℝ z.val.2).comp (mvfderiv Im φ z.val)) :=
        hreg z.val.1 z.val.2 z.property e hb
      rw [← e.symm_continuousLinearEquivAt_eq' (R := ℝ) hb] at hsur
      intro k
      obtain ⟨v, hv⟩ := hsur (c.symm k)
      exact ⟨v, c.symm.injective hv⟩
    · intro q hq
      change (σ q).2 = 0 ↔ (e (σ q)).2 = 0
      rw [← e.continuousLinearEquivAt_apply' (R := ℝ) (σ q) hq]
      exact (ContinuousLinearEquiv.map_eq_zero_iff _).symm
  obtain ⟨cs, hman, hval, hvalinj⟩ :=
    exists_chartedSpace_of_locally_regular_zero_set (I := Im) (F := K) (K := E 1) Z hdim hlocal
  letI : ChartedSpace (E 1) ↥Z := cs
  letI : IsManifold 𝓘(ℝ, E 1) ∞ ↥Z := hman
  have ht : ContMDiff (I.prod 𝓘(ℝ, K)) (I.prod 𝓘(ℝ, E (2 * n))) ∞
      (fun w : TotalSpace K ν ↦ TotalSpace.mk' (E (2 * n)) (E := Bundle.Trivial M (E (2 * n)))
        w.proj (w.2 : E (2 * n))) :=
    contMDiff_normalTotalInclusion (n := n) i hi hinj
  have hinc : ContMDiff (I.prod 𝓘(ℝ, K)) 𝓘(ℝ, E (2 * n)) ∞
      (fun w : TotalSpace K ν ↦ (w.2 : E (2 * n))) :=
    fun w ↦ (Bundle.contMDiffAt_totalSpace.mp (ht w)).2
  have hG : ContMDiff Im 𝓘(ℝ, E (2 * n)) ∞ G := hinc.comp hσ
  have hzero : G ∘ (Subtype.val : ↥Z → ℝ × M) = fun _ ↦ (0 : E (2 * n)) := by
    funext z
    exact congrArg (fun u : ν z.val.2 ↦ (u : E (2 * n))) z.property
  refine ⟨cs, hman, hval, ?_⟩
  intro z
  refine ⟨hvalinj z, ?_⟩
  let A := (mvfderiv Im G z.val).toLinearMap
  let B := (mfderiv 𝓘(ℝ, E 1) Im (Subtype.val : ↥Z → ℝ × M) z).toLinearMap
  change B.range = A.ker
  have hchain := mvfderiv_comp (f := (Subtype.val : ↥Z → ℝ × M)) (g := G) z
    ((hG z.val).mdifferentiableAt (by simp)) ((hval z).mdifferentiableAt (by simp))
  rw [hzero, mvfderiv_const] at hchain
  have hle : B.range ≤ A.ker := by
    rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hchain.symm v
  let x := z.val.2
  let e := trivializationAt K ν x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt K ν x
  let D := (e.symmL ℝ x).comp (mvfderiv Im (fun q ↦ (e (σ q)).2) z.val)
  have hsur : Function.Surjective D := hreg z.val.1 x z.property e he
  have hD : mvfderiv Im G z.val = (normalSpace (I := I) i x).subtypeL.comp D :=
    mvfderiv_bundleMap_apply_at_param_zero (I := I) (IY := Im) (F := K) (E := ν)
      (Z := E (2 * n)) (y := z.val) e (fun y ↦ (normalSpace (I := I) i y).subtypeL) σ
      he z.property ((hσ z.val).mdifferentiableAt (by simp))
      ((hinc (TotalSpace.mk' K x (0 : ν x))).mdifferentiableAt (by simp))
  have hRange : A.range = normalSpace (I := I) i x := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change mvfderiv Im G z.val v ∈ normalSpace (I := I) i x
      rw [hD]
      exact (D v).property
    · intro u hu
      obtain ⟨v, hv⟩ := hsur ⟨u, hu⟩
      refine ⟨v, (DFunLike.congr_fun hD v).trans ?_⟩
      exact congrArg (fun w : ν x ↦ (w : E (2 * n))) hv
  have hν := immersion_normal_rank (I := I) i x (hinj x)
  change Module.finrank ℝ (ν x) = 2 * n - Module.finrank ℝ (E n) at hν
  have hR : Module.finrank ℝ A.range = n := by
    rw [hRange]
    change Module.finrank ℝ (ν x) = n
    omega
  have hT : Module.finrank ℝ (TangentSpace Im z.val) = 1 + n :=
    (tangentSpaceCastModel Im z.val).toLinearEquiv.finrank_eq.trans htime
  have hZ : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E 1) z) = 1 :=
    (tangentSpaceCastModel 𝓘(ℝ, E 1) z).toLinearEquiv.finrank_eq.trans hone
  have hrank := A.finrank_range_add_finrank_ker
  rw [hR, hT] at hrank
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [LinearMap.finrank_range_of_inj (f := B) (hvalinj z), hZ]
  omega

open Bundle GlobalEmbedding.Paper in
/-- For a normal homotopy fixed on both end collars, time restricts to a smooth
function on its zero curve with bijective derivative at times zero and one. -/
theorem exists_normal_homotopy_zero_set_manifold_with_regular_time_ends
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (i : M → E (2 * n))
    (hi : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n)) i x)) :
    let I := 𝓘(ℝ, E n)
    let Im := (𝓘(ℝ, ℝ)).prod I
    let K := Phase1.KernelAtlasModel (E (2 * n)) (StrongDual ℝ (E n))
    let ν := fun x : M ↦ ↥(normalSpace (I := I) i x)
    let p := Phase1.immersionNormalPrebundle (I := I) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ∀ S : ℝ → (x : M) → ν x,
      ContMDiff Im (I.prod 𝓘(ℝ, K)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' K (E := ν) q.2 (S q.1 q.2)) →
      (∀ t x, S t x = 0 → ∀ (e : Trivialization K (TotalSpace.proj : TotalSpace K ν → M))
        [MemTrivializationAtlas e], x ∈ e.baseSet →
        Function.Surjective ((e.symmL ℝ x).comp (mvfderiv Im
          (fun q : ℝ × M ↦ (e (TotalSpace.mk' K (E := ν) q.2 (S q.1 q.2))).2) (t, x)))) →
      ∀ s₀ s₁ : (x : M) → ν x,
      (∀ t, t ≤ (1 / 6 : ℝ) → S t = s₀) → (∀ t, (5 / 6 : ℝ) ≤ t → S t = s₁) →
      let Z : Set (ℝ × M) := {q | S q.1 q.2 = 0}
      ∃ cs : ChartedSpace (E 1) ↥Z,
        letI := cs
        IsManifold 𝓘(ℝ, E 1) ∞ ↥Z ∧
        ContMDiff 𝓘(ℝ, E 1) Im ∞ (Subtype.val : ↥Z → ℝ × M) ∧
        (∀ z : ↥Z, Function.Injective (mfderiv 𝓘(ℝ, E 1) Im (Subtype.val : ↥Z → ℝ × M) z) ∧
          (mfderiv 𝓘(ℝ, E 1) Im (Subtype.val : ↥Z → ℝ × M) z).toLinearMap.range =
            (mvfderiv Im (fun q : ℝ × M ↦ (S q.1 q.2 : E (2 * n))) z.val).toLinearMap.ker) ∧
        ContMDiff 𝓘(ℝ, E 1) 𝓘(ℝ, ℝ) ∞ (fun z : ↥Z ↦ z.val.1) ∧
        ∀ z : ↥Z, z.val.1 = 0 ∨ z.val.1 = 1 →
          Function.Bijective (mvfderiv 𝓘(ℝ, E 1) (fun w : ↥Z ↦ w.val.1) z) := by
  classical
  intro I Im K ν p
  let _ := p.totalSpaceTopology
  let _ := p.toFiberBundle
  let _ := p.toVectorBundle
  let _ : p.IsContMDiff I ∞ := Phase1.immersionNormalPrebundle_isContMDiff (I := I) i hi hinj
  let _ := p.contMDiffVectorBundle (n := ∞) I
  intro S hσ hreg s₀ s₁ hleft hright Z
  obtain ⟨cs, hman, hj, hker⟩ := exists_normal_homotopy_zero_set_manifold i hi hinj S hσ hreg
  letI : ChartedSpace (E 1) ↥Z := cs
  letI : IsManifold 𝓘(ℝ, E 1) ∞ ↥Z := hman
  let j : ↥Z → ℝ × M := Subtype.val
  let timeProj : ℝ × M → ℝ := Prod.fst
  let G (q : ℝ × M) : E (2 * n) := S q.1 q.2
  have hproj : ContMDiff Im 𝓘(ℝ, ℝ) ∞ timeProj := contMDiff_fst
  have ht : ContMDiff (I.prod 𝓘(ℝ, K)) (I.prod 𝓘(ℝ, E (2 * n))) ∞
      (fun w : TotalSpace K ν ↦ TotalSpace.mk' (E (2 * n)) (E := Bundle.Trivial M (E (2 * n)))
        w.proj (w.2 : E (2 * n))) := contMDiff_normalTotalInclusion (n := n) i hi hinj
  have hinc : ContMDiff (I.prod 𝓘(ℝ, K)) 𝓘(ℝ, E (2 * n)) ∞
      (fun w : TotalSpace K ν ↦ (w.2 : E (2 * n))) :=
    fun w ↦ (Bundle.contMDiffAt_totalSpace.mp (ht w)).2
  have hG : ContMDiff Im 𝓘(ℝ, E (2 * n)) ∞ G := hinc.comp hσ
  refine ⟨cs, hman, hj, hker, hproj.comp hj, ?_⟩
  intro z hend
  let t := z.val.1
  let x := z.val.2
  let γ (s : ℝ) : ℝ × M := (s, x)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) Im ∞ γ := contMDiff_id.prodMk contMDiff_const
  have hnear : ∃ c : E (2 * n), G ∘ γ =ᶠ[𝓝 t] fun _ ↦ c := by
    rcases hend with hz | hz
    · have ht' : t < (1 / 6 : ℝ) := by change z.val.1 < _; rw [hz]; norm_num
      refine ⟨(s₀ x : E (2 * n)), ?_⟩
      filter_upwards [Iio_mem_nhds ht'] with u hu
      exact congrArg (fun v : ν x ↦ (v : E (2 * n))) (congrFun (hleft u (le_of_lt hu)) x)
    · have ht' : (5 / 6 : ℝ) < t := by change _ < z.val.1; rw [hz]; norm_num
      refine ⟨(s₁ x : E (2 * n)), ?_⟩
      filter_upwards [Ioi_mem_nhds ht'] with u hu
      exact congrArg (fun v : ν x ↦ (v : E (2 * n))) (congrFun (hright u (le_of_lt hu)) x)
  obtain ⟨c, hc⟩ := hnear
  have hflat : mvfderiv 𝓘(ℝ, ℝ) (G ∘ γ) t = 0 := by
    rw [mvfderiv_eq_fderiv, hc.fderiv_eq (𝕜 := ℝ), fderiv_const_apply] <;> simp
  have hkill := mvfderiv_comp (f := γ) (g := G) t
    ((hG (γ t)).mdifferentiableAt (by simp)) ((hγ t).mdifferentiableAt (by simp))
  rw [hflat] at hkill
  have htime : Function.Surjective (mvfderiv 𝓘(ℝ, ℝ) (timeProj ∘ γ) t) := by
    change Function.Surjective (mvfderiv 𝓘(ℝ, ℝ) (id : ℝ → ℝ) t)
    rw [mvfderiv_eq_fderiv, fderiv_id]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).surjective
  let D := mvfderiv 𝓘(ℝ, E 1) (timeProj ∘ j) z
  have hsur : Function.Surjective D := by
    intro b
    obtain ⟨v, hv⟩ := htime b
    let w := mfderiv 𝓘(ℝ, ℝ) Im γ t v
    have hw : w ∈ (mvfderiv Im G z.val).toLinearMap.ker := DFunLike.congr_fun hkill.symm v
    obtain ⟨u, hu⟩ := (hker z).2.ge hw
    refine ⟨u, ?_⟩
    calc
      D u = mvfderiv Im timeProj (j z) (mfderiv 𝓘(ℝ, E 1) Im j z u) :=
        mvfderiv_comp_apply (f := j) (g := timeProj) z
          ((hproj (j z)).mdifferentiableAt (by simp)) ((hj z).mdifferentiableAt (by simp)) u
      _ = mvfderiv Im timeProj (j z) w := congrArg (mvfderiv Im timeProj (j z)) hu
      _ = mvfderiv 𝓘(ℝ, ℝ) (timeProj ∘ γ) t v :=
        (mvfderiv_comp_apply (f := γ) (g := timeProj) t
          ((hproj (γ t)).mdifferentiableAt (by simp)) ((hγ t).mdifferentiableAt (by simp)) v).symm
      _ = b := hv
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E 1) z) = Module.finrank ℝ ℝ :=
    ((tangentSpaceCastModel 𝓘(ℝ, E 1) z).toLinearEquiv.finrank_eq.trans
      (show Module.finrank ℝ (E 1) = 1 from finrank_euclideanSpace_fin)).trans
        (Module.finrank_self ℝ).symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := D.toLinearMap)).mpr hsur, hsur⟩

/-- The two end sections of a regular homotopy between equal-dimensional source and
target have finite zero sets of the same parity. The homotopy is fixed on both end collars. -/
theorem finite_even_zero_sets_of_compact_regular_homotopy
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (G : ℝ × M → F)
    (hG : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, F) ∞ G)
    (hreg : ∀ q, G q = 0 → Function.Surjective (mvfderiv ((𝓘(ℝ, ℝ)).prod I) G q))
    (s₀ s₁ : M → F)
    (hleft : ∀ t, t ≤ (1/6 : ℝ) → ∀ x, G (t,x) = s₀ x)
    (hright : ∀ t, (5/6 : ℝ) ≤ t → ∀ x, G (t,x) = s₁ x) :
    {x : M | s₀ x = 0}.Finite ∧ {x : M | s₁ x = 0}.Finite ∧
      Even ({x : M | s₀ x = 0}.ncard + {x : M | s₁ x = 0}.ncard) := by
  classical
  let Im := (𝓘(ℝ, ℝ)).prod I
  let IZ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
  let Z : Set (ℝ × M) := {q | G q = 0}
  let j : ↥Z → ℝ × M := Subtype.val
  have hdimW : Module.finrank ℝ (ℝ × E) = 1 + Module.finrank ℝ F := by
    rw [Module.finrank_prod, Module.finrank_self, hdim]
  have hdimZ : Module.finrank ℝ (ℝ × E) =
      Module.finrank ℝ F + Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [hdimW, finrank_euclideanSpace_fin, Nat.add_comm]
  obtain ⟨cs, hm, hj, hji⟩ :=
    exists_chartedSpace_of_locally_regular_zero_set (I := Im) (F := F)
      (K := EuclideanSpace ℝ (Fin 1)) Z hdimZ (fun z ↦
        ⟨Set.univ, G, isOpen_univ, Set.mem_univ _, hG.contMDiffOn, hreg z.val z.property,
          fun _ _ ↦ Iff.rfl⟩)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ↥Z := cs
  letI : IsManifold IZ ∞ ↥Z := hm
  have hzero : G ∘ j = fun _ : ↥Z ↦ (0 : F) := funext fun z ↦ z.property
  have hker (z : ↥Z) : (mfderiv IZ Im j z).toLinearMap.range =
      (mvfderiv Im G (j z)).toLinearMap.ker := by
    let A := (mvfderiv Im G (j z)).toLinearMap
    let B := (mfderiv IZ Im j z).toLinearMap
    change B.range = A.ker
    have hc := mvfderiv_comp (f := j) (g := G) z
      ((hG (j z)).mdifferentiableAt (by simp)) ((hj z).mdifferentiableAt (by simp))
    rw [hzero, mvfderiv_const] at hc
    have hle : B.range ≤ A.ker := by
      rintro _ ⟨v, rfl⟩
      exact DFunLike.congr_fun hc.symm v
    have hr : A.range = ⊤ := LinearMap.range_eq_top.mpr (hreg z.val z.property)
    have hTW : Module.finrank ℝ (TangentSpace Im (j z)) = 1 + Module.finrank ℝ F :=
      (tangentSpaceCastModel Im (j z)).toLinearEquiv.finrank_eq.trans hdimW
    have hTZ : Module.finrank ℝ (TangentSpace IZ z) = 1 :=
      (tangentSpaceCastModel IZ z).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
    have hrank := A.finrank_range_add_finrank_ker
    rw [hr, finrank_top, hTW] at hrank
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [LinearMap.finrank_range_of_inj (f := B) (hji z), hTZ]
    omega
  let timeProj : ℝ × M → ℝ := Prod.fst
  let time : ↥Z → ℝ := timeProj ∘ j
  have hproj : ContMDiff Im 𝓘(ℝ, ℝ) ∞ timeProj := contMDiff_fst
  have htime : ContMDiff IZ 𝓘(ℝ, ℝ) ∞ time := hproj.comp hj
  have hregTime (z : ↥Z) (hend : time z = 0 ∨ time z = 1) : mvfderiv IZ time z ≠ 0 := by
    let t := z.val.1
    let x := z.val.2
    let γ (s : ℝ) : ℝ × M := (s, x)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) Im ∞ γ := contMDiff_id.prodMk contMDiff_const
    have hnear : ∃ v : F, G ∘ γ =ᶠ[𝓝 t] fun _ ↦ v := by
      rcases hend with ht | ht
      · have hl : t < (1/6 : ℝ) := by change time z < _; rw [ht]; norm_num
        refine ⟨s₀ x, ?_⟩
        filter_upwards [Iio_mem_nhds hl] with u hu
        exact hleft u (le_of_lt hu) x
      · have hr : (5/6 : ℝ) < t := by change _ < time z; rw [ht]; norm_num
        refine ⟨s₁ x, ?_⟩
        filter_upwards [Ioi_mem_nhds hr] with u hu
        exact hright u (le_of_lt hu) x
    obtain ⟨v, hv⟩ := hnear
    have hflat : mvfderiv 𝓘(ℝ, ℝ) (G ∘ γ) t = 0 := by
      rw [mvfderiv_eq_fderiv, hv.fderiv_eq (𝕜 := ℝ), fderiv_const_apply] <;> simp
    have hkill := mvfderiv_comp (f := γ) (g := G) t
      ((hG (γ t)).mdifferentiableAt (by simp)) ((hγ t).mdifferentiableAt (by simp))
    rw [hflat] at hkill
    have hsur : Function.Surjective (mvfderiv 𝓘(ℝ, ℝ) (timeProj ∘ γ) t) := by
      change Function.Surjective (mvfderiv 𝓘(ℝ, ℝ) (id : ℝ → ℝ) t)
      rw [mvfderiv_eq_fderiv, fderiv_id]
      exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).surjective
    obtain ⟨d, hd⟩ := hsur (1 : ℝ)
    let w := mfderiv 𝓘(ℝ, ℝ) Im γ t d
    have hw : w ∈ (mvfderiv Im G (j z)).toLinearMap.ker := DFunLike.congr_fun hkill.symm d
    obtain ⟨u, hu⟩ := (hker z).ge hw
    have hu1 : mvfderiv IZ time z u = 1 := calc
      mvfderiv IZ time z u = mvfderiv Im timeProj (j z) (mfderiv IZ Im j z u) :=
        mvfderiv_comp_apply (f := j) (g := timeProj) z
          ((hproj (j z)).mdifferentiableAt (by simp)) ((hj z).mdifferentiableAt (by simp)) u
      _ = mvfderiv Im timeProj (j z) w := congrArg (mvfderiv Im timeProj (j z)) hu
      _ = mvfderiv 𝓘(ℝ, ℝ) (timeProj ∘ γ) t d :=
        (mvfderiv_comp_apply (f := γ) (g := timeProj) t
          ((hproj (γ t)).mdifferentiableAt (by simp)) ((hγ t).mdifferentiableAt (by simp)) d).symm
      _ = 1 := hd
    intro h
    rw [h] at hu1
    change (0 : ℝ) = (1 : ℝ) at hu1
    exact (zero_ne_one : (0 : ℝ) ≠ (1 : ℝ)) hu1
  have hclosed : IsClosed Z := isClosed_eq hG.continuous continuous_const
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    isCompact_Icc.prod isCompact_univ
  have hcompact : IsCompact (time ⁻¹' Set.Icc (0 : ℝ) 1) := by
    have he : time ⁻¹' Set.Icc (0 : ℝ) 1 = j ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
      ext z
      change z.val.1 ∈ Set.Icc (0 : ℝ) 1 ↔ z.val.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.val.2 ∈ Set.univ
      exact ⟨fun h ↦ ⟨h, Set.mem_univ _⟩, And.left⟩
    rw [he]
    exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hbox
  obtain ⟨h₀, h₁, hpar⟩ := finite_even_endpoint_levels_of_compact_regular_interval
    time htime hregTime hcompact
  let endEquiv (t : ℝ) (s : M → F) (hs : ∀ x, G (t,x) = s x) :
      ↥(time ⁻¹' ({t} : Set ℝ)) ≃ ↥{x : M | s x = 0} := {
    toFun := fun ⟨⟨⟨r,x⟩, hx⟩, ht⟩ ↦ ⟨x, by
      change r = t at ht
      change G (r,x) = 0 at hx
      rw [ht] at hx
      exact (hs x).symm.trans hx⟩
    invFun := fun x ↦ ⟨⟨(t,x.1), (hs x.1).trans x.2⟩, rfl⟩
    left_inv := by
      rintro ⟨⟨⟨r,x⟩, hx⟩, ht⟩
      have h : r = t := ht
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext h.symm rfl
    right_inv := fun _ ↦ rfl }
  let e₀ := endEquiv 0 s₀ (hleft 0 (by norm_num))
  let e₁ := endEquiv 1 s₁ (hright 1 (by norm_num))
  have n₀ : (time ⁻¹' ({0} : Set ℝ)).ncard = {x : M | s₀ x = 0}.ncard := Nat.card_congr e₀
  have n₁ : (time ⁻¹' ({1} : Set ℝ)).ncard = {x : M | s₁ x = 0}.ncard := Nat.card_congr e₁
  exact ⟨e₀.set_finite_iff.mp h₀, e₁.set_finite_iff.mp h₁, by simpa only [n₀,n₁] using hpar⟩

end CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch10

/-- Two smooth maps transverse to zero on a compact boundaryless manifold of the
target dimension have finite zero sets whose cardinalities have the same parity. -/
theorem finite_even_zero_sets_of_compact_transverse_maps
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (s₀ s₁ : M → F)
    (hs₀ : ContMDiff I 𝓘(ℝ, F) ∞ s₀) (hs₁ : ContMDiff I 𝓘(ℝ, F) ∞ s₁)
    (hreg₀ : ∀ x, s₀ x = 0 → Function.Surjective (mvfderiv I s₀ x))
    (hreg₁ : ∀ x, s₁ x = 0 → Function.Surjective (mvfderiv I s₁ x)) :
    {x : M | s₀ x = 0}.Finite ∧ {x : M | s₁ x = 0}.Finite ∧
      Even ({x : M | s₀ x = 0}.ncard + {x : M | s₁ x = 0}.ncard) := by
  let Im := (𝓘(ℝ, ℝ)).prod I
  let χ (t : ℝ) := Real.smoothTransition (3 * t - 1)
  let η (t : ℝ) := Real.smoothTransition (6 * t - 1) * Real.smoothTransition (5 - 6 * t)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hη : ContDiff ℝ ∞ η :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hdead (t : ℝ) : η t = 0 ↔ t ≤ (1/6 : ℝ) ∨ (5/6 : ℝ) ≤ t := by
    simp only [η, mul_eq_zero, Real.smoothTransition.zero_iff_nonpos]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  let F₀ (q : ℝ × M) : F := (1 - χ q.1) • s₀ q.2 + χ q.1 • s₁ q.2
  have hχt : ContMDiff Im 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M ↦ χ q.1) :=
    hχ.contMDiff.comp contMDiff_fst
  have hF₀ : ContMDiff Im 𝓘(ℝ, F) ∞ F₀ :=
    ((contMDiff_const.sub hχt).smul (hs₀.comp contMDiff_snd)).add
      (hχt.smul (hs₁.comp contMDiff_snd))
  have hleft (t : ℝ) (ht : t ≤ (1/6 : ℝ)) : (fun x : M ↦ F₀ (t,x)) = s₀ := by
    have h : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith : 3*t - 1 ≤ 0)
    funext x
    simp only [F₀, h, sub_zero, one_smul, zero_smul, add_zero]
  have hright (t : ℝ) (ht : (5/6 : ℝ) ≤ t) : (fun x : M ↦ F₀ (t,x)) = s₁ := by
    have h : χ t = 1 := Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3*t - 1)
    funext x
    simp only [F₀, h, sub_self, zero_smul, one_smul, zero_add]
  let U (_ : Unit) := (Set.univ : Set F)
  let ρ (_ : Unit) := (id : F → F)
  have hsub (k : Unit) (y : F) (_hy : y ∈ U k) : Function.Surjective (fderiv ℝ (ρ k) y) := by
    change Function.Surjective (fderiv ℝ (id : F → F) y)
    rw [fderiv_id]
    exact fun v ↦ ⟨v, rfl⟩
  have hfixedreg (k : Unit) (t : ℝ) (x : M) (_ht : t ∈ (Set.univ : Set ℝ)) (heta : η t = 0)
      (_hy : F₀ (t,x) ∈ U k) (hz : ρ k (F₀ (t,x)) = 0) :
      Function.Surjective (mvfderiv I (fun y : M ↦ ρ k (F₀ (t,y))) x) := by
    change F₀ (t,x) = 0 at hz
    change Function.Surjective (mvfderiv I (fun y : M ↦ F₀ (t,y)) x)
    rcases (hdead t).mp heta with ht | ht
    · rw [hleft t ht]
      exact hreg₀ x ((congrFun (hleft t ht) x).symm.trans hz)
    · rw [hright t ht]
      exact hreg₁ x ((congrFun (hright t ht) x).symm.trans hz)
  obtain ⟨G, hG, hfixed, hreg⟩ :=
    exists_relative_transverse_spacetime_map (I := I) (Y := F) (Z := F) (ι := Unit)
      F₀ hF₀ η hη U (fun _ ↦ isOpen_univ) ρ (fun _ ↦ contDiff_id.contDiffOn) hsub
      Set.univ hfixedreg
  refine finite_even_zero_sets_of_compact_regular_homotopy (I := I) hdim G hG ?_ s₀ s₁ ?_ ?_
  · rintro ⟨t,x⟩ hz
    exact hreg () t x (Set.mem_univ _) (Set.mem_univ _) hz
  · exact fun t ht x ↦ (hfixed t ((hdead t).mpr (Or.inl ht)) x).trans (congrFun (hleft t ht) x)
  · exact fun t ht x ↦ (hfixed t ((hdead t).mpr (Or.inr ht)) x).trans (congrFun (hright t ht) x)

/-- For a positive-dimensional vector target, comparison with a nonzero constant map
shows that a transverse map has an even number of zeros. -/
theorem finite_even_zero_set_of_compact_transverse_map
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hF : 0 < Module.finrank ℝ F)
    (s : M → F) (hs : ContMDiff I 𝓘(ℝ, F) ∞ s)
    (hreg : ∀ x, s x = 0 → Function.Surjective (mvfderiv I s x)) :
    {x : M | s x = 0}.Finite ∧ Even ({x : M | s x = 0}.ncard) := by
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := F)).mp hF
  let c (_ : M) : F := v
  have hc : ContMDiff I 𝓘(ℝ, F) ∞ c := contMDiff_const
  have hrc (x : M) (hx : c x = 0) : Function.Surjective (mvfderiv I c x) := (hv hx).elim
  obtain ⟨hfinite, _, hpar⟩ :=
    finite_even_zero_sets_of_compact_transverse_maps (I := I) hdim s c hs hc hreg hrc
  have hempty : {x : M | c x = 0} = ∅ := by
    ext x
    simp [c, hv]
  exact ⟨hfinite, by simpa only [hempty, Set.ncard_empty, add_zero] using hpar⟩

end CriticalEmbedding.NewBatch10
