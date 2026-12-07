import CriticalEmbedding.NewBatch10.FirstJetRegularZeros
import CriticalEmbedding.Coefficients.Continuation.GlobalJetAtlasChartRank
import CriticalEmbedding.Incidence.JointJetFamily
import Mathlib.Analysis.Calculus.FDeriv.Mul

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
      have hr : r • D (1, 0) = D (r, 0) := by
        simpa only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero] using
          (D.map_smul r ((1 : ℝ), (0 : E))).symm
      rw [hr, ← map_add]
      simp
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
  have hjet := (weighted.toContinuousLinearMap.hasFDerivAt.comp (f := fun b ↦ raw (scan b)) a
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
      exact ht.prodMk ((contMDiffOn_extChartAt_symm (I := I) c).comp hx (fun _hz ↦ _hz.2))
    have hj : ContDiffOn ℝ ∞ joint S := by
      have hp : ContMDiffOn 𝓘(ℝ, P × (ℝ × E)) 𝓘(ℝ, P) ∞ (Prod.fst : P × (ℝ × E) → P) S :=
        contDiff_fst.contMDiff.contMDiffOn
      have hm : ContMDiffOn 𝓘(ℝ, P × (ℝ × E)) 𝓘(ℝ, ℝ × E) ∞
          (Prod.snd : P × (ℝ × E) → ℝ × E) S := contDiff_snd.contMDiff.contMDiffOn
      exact (hF.comp_contMDiffOn (hp.prodMk (hpull.comp hm (fun hz ↦ hz.2)))).contDiffOn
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
      exact ht.prodMk ((contMDiffOn_extChartAt_symm (I := I) c).comp hx (fun hw ↦ hw.2))
    filter_upwards [hreg] with a ha
    intro t x hx heta hmem hz
    let w : ℝ × E := (t, e x)
    have hw : w ∈ W := ⟨mem_univ _, e.map_source hx⟩
    have hkw : k w = (t, x) := Prod.ext rfl (e.left_inv hx)
    have hval : Fc a w = F a t x := congrArg (fun q : ℝ × M ↦ F a q.1 q.2) hkw
    have hs : (a, w) ∈ S := ⟨⟨⟨mem_univ _, hw⟩, hval.symm ▸ hmem⟩, heta⟩
    have hδ := ha w hs ((congrArg (ρ i) hval).trans hz)
    let Fa (q : ℝ × M) := F a q.1 q.2
    let G := ρ i ∘ Fa
    have hchart : Function.Surjective (fderiv ℝ (G ∘ k) w) := hδ
    have hFa : ContMDiff Im 𝓘(ℝ, Y) ∞ Fa := by
      have hslice : ContMDiff Im ((𝓘(ℝ, P)).prod Im) ∞ (fun q : ℝ × M ↦ (a, q)) :=
        contMDiff_const.prodMk contMDiff_id
      exact hF.comp hslice
    have hy : Fa (k w) ∈ U i := hval.symm ▸ hmem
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

end CriticalEmbedding.NewBatch10
