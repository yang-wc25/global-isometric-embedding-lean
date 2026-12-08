import CriticalEmbedding.SignedPencils.P04.JointShapeSchurOpening
import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow

/-! # One ordinary crossing and one spectral time for a varying full shape jet

The shape, its material derivative, the nonzero Schur opening and the time
vary in a single chart. A fixed opening and one ball of shape jets share
both spectral endpoints, the same strict time derivative, and the same
quadratic target. The finite Gaussian inverse uses the Hessian and columns
at the hitting time of that jet.
-/

noncomputable section
open Set Filter Module Topology GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Correction.Phase1
open scoped InnerProductSpace ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N P ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The same real-parameter branch carries the ordinary equations and
the open phase conditions throughout a compact time bracket. -/
def FullShapeSpectralWindow (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (u : StrongDual ℝ V)
    (D : P →L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (b : Fin 2 → StrongDual ℝ V) (δ : ℝ)
    (guard : Set (StrongDual ℝ V) := Set.univ) : Prop :=
  let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
  let Y := (J × ℝ) × ℝ
  ∃ p : Y → P, ∃ r : Y → Fin 2 → StrongDual ℝ V, ∃ Q : Y → Fin 2 → S,
    ∃ g : Y → ℂ, ∃ H : Y → Matrix ι ι ℂ, ∃ τ : J × ℝ → ℝ, ∃ q : ℚ,
    ∃ L R η ρ μ k : ℝ,
    let ξ := fun z => u + D (p z)
    let tab := fun z : Y => fun ν => fullShapeJetTable j metric e z.1.1 (ξ z) (r z ν) (Q z)
    let U := fun z => rightChartColumns (openedRightTable (fun ν => (tab z ν).1)) (g z)
    let T := fun z => rightChartColumns (openedRightTable (fun ν => (tab z ν).2)) (g z)
    let Z := fun z => sqrtWeightedColumns (phaseImaginaryWeight (H z)) (U z)
    let ratio := fun z => spectralRatio (gramCross (Z z)) (gramDet (Z z))
    (∀ t, ξ (((C₀,d₀),0),t) = u ∧ r (((C₀,d₀),0),t) = b) ∧
    0 < L ∧ L < R ∧ R < δ ∧ 0 < η ∧ 0 < ρ ∧ 0 < μ ∧ 0 < k ∧
    ∀ jet : J, dist jet (C₀,d₀) ≤ ρ → ∀ s : ℝ, 0 < s → s ≤ ρ →
      let y := (jet,s)
      let stress := rankQKernelGraph C₀ jet.1 σ
      Function.Surjective jet.1 ∧ (rankQKernelGraph C₀ jet.1).range = jet.1.ker ∧ stress ∈ jet.1.ker ∧
      ContDiffAt ℝ ∞ τ y ∧ ratio (y,L) + η < quadraticSurd q ∧ quadraticSurd q + η < ratio (y,R) ∧
      (∀ t ∈ Icc L R,
        let z := (y,t)
        let d : ℂ := ((-4 * (phaseRowGram (U z) (T z) 0 1).im : ℝ) : ℂ)
        ContDiffAt ℝ ∞ ξ z ∧ (∀ i, ContDiffAt ℝ ∞ (fun w => r w i) z) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun w => Q w i) z) ∧
        finrank ℝ (mixedStressPencil j jet.1 (ξ z)).ker = 2 ∧
        0 < sign * mixedStressCovector j (ξ z) (ξ z) stress ∧
        (∀ i, mixedStressPencil j jet.1 (ξ z) (r z i) = 0) ∧
        (∀ i, Q z i ∈ jet.1.ker ∧ ∀ β, mixedStressCovector j (ξ z) β (Q z i) = 0) ∧
        ContDiffAt ℝ ∞ g z ∧ ‖g z‖ < 1 ∧ phaseCompatibilityMatrix (U z) (T z) = 0 ∧
        HasDerivAt (physicalCompatibilityCurve (U z) (T z)) d 0 ∧ d ≠ 0 ∧
        ContDiffAt ℝ ∞ H z ∧ (H z).transpose = H z ∧ H z * U z = T z ∧
        (phaseImaginaryWeight (H z)).PosDef ∧ (phaseRowGram (U z) (T z)).PosDef ∧
        ContDiffAt ℝ ∞ ratio z ∧ μ < deriv (fun t => ratio (y,t)) t ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j jet.1 (ξ z))).comp
          ((mixedStressRieszPencil j jet.1).comp D)) ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j jet.1 (ξ z))).comp
          (mixedStressRieszPencil j jet.1)) ∧ ξ z ∈ guard) ∧
      τ y ∈ Ioo L R ∧ ratio (y,τ y) = quadraticSurd q ∧
      (∀ t ∈ Icc L R, ratio (y,t) = quadraticSurd q ↔ t = τ y) ∧
      (∀ t ∈ Icc L R, |t-τ y| ≤ |ratio (y,t)-quadraticSurd q| / μ) ∧
      (∀ n m : ℕ, k / ((n : ℝ)+1)^2 ≤ |((n : ℝ)+1) * spectralPlus (gramCross (Z (y,τ y))) (gramDet (Z (y,τ y))) +
        ((m : ℝ)+1) * spectralMinus (gramCross (Z (y,τ y))) (gramDet (Z (y,τ y)))|) ∧
      OpenedScalarCorrection e (ξ (y,τ y)) (H (y,τ y)) (U (y,τ y)) (T (y,τ y))

/-- The crossing on the complete reference jet generates the joint spectral
branch under changes of both entries of that jet. -/
theorem exists_full_shape_spectral_time_of_crossing_in (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (σ : C₀.ker) (sign : ℝ) (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (b : Fin 2 → (mixedStressRieszPencil j C₀ u).ker) (hb : LinearIndependent ℝ b)
    (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ) (a c₀ c₁ : κ → ℝ)
    (hcross :
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let ref := fun ν => materialShapeTables j metric C₀ d₀ e u (b ν) (fun k => (target.coord k).toContinuousLinearMap.comp red)
      let X := columnsOfRealImag (ref 0).1 (ref 1).1
      let F := columnsOfRealImag (ref 0).2 (ref 1).2
      0 < physicalRealForm X F a a ∧ 0 < physicalRealForm X F c₀ c₀ ∧ physicalRealForm X F a c₀ = 0 ∧
        ∀ t : ℝ, physicalCompatibilityRealForm X F a (c₀ + t • c₁) = 0 ∧
          physicalCompatibilityImagForm X F a (c₀ + t • c₁) = 0 ∧ physicalImagForm X F a (c₀ + t • c₁) = t)
    {δ : ℝ} (hδ : 0 < δ) (guard : Set (StrongDual ℝ V)) (hguard : guard ∈ 𝓝 u) :
    FullShapeSpectralWindow j metric e C₀ d₀ u D σ sign (fun i => (b i : StrongDual ℝ V)) δ guard := by
  classical
  let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
  let Y := (J × ℝ) × ℝ
  let o : J × ℝ := ((C₀,d₀),0)
  let G := ((S →L[ℝ] N) × ℝ) × ℝ
  let cut : Y → G := fun z => ((z.1.1.1,z.1.2),z.2)
  have hcut : ContDiff ℝ ∞ cut := (((contDiff_fst.comp contDiff_fst).comp contDiff_fst).prodMk
    (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
  let row := fun v : κ → ℝ => (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red
  let ref := fun ν => materialShapeTables j metric C₀ d₀ e u (b ν) (fun k => (target.coord k).toContinuousLinearMap.comp red)
  let X₀ := columnsOfRealImag (ref 0).1 (ref 1).1
  let F₀ := columnsOfRealImag (ref 0).2 (ref 1).2
  let S₀ := physicalRealForm X₀ F₀
  obtain ⟨ha,hc,hac,hread⟩ := hcross
  have hlin : LinearIndependent ℝ ![a,c₀] := by
    apply linearIndependent_fin2.mpr
    change c₀ ≠ 0 ∧ ∀ k : ℝ, k • c₀ ≠ a
    constructor
    · intro hz
      have h' : 0 < S₀ c₀ c₀ := hc
      simp [hz] at h'
    · intro k hk
      have he : S₀ (k • c₀) c₀ = 0 := by rw [hk]; exact hac
      have hk' : k = 0 := (mul_eq_zero.mp (by simpa using he : k * S₀ c₀ c₀ = 0)).resolve_right hc.ne'
      have h₀ : a = 0 := by simpa [hk'] using hk.symm
      have h' : 0 < S₀ a a := ha
      simp [h₀] at h'
  have opening := exists_full_shape_opening_geometry j C₀ hC hdim u D σ sign hsign hn
    b hb target a c₀ c₁ hlin
  let p : G → P := opening.choose
  have openingR := opening.choose_spec
  let r : G → Fin 2 → StrongDual ℝ V := openingR.choose
  have openingQ := openingR.choose_spec
  let Q : G → Fin 2 → S := openingQ.choose
  have openingData := openingQ.choose_spec
  have hcenter := openingData.1
  have hQcenter := openingData.2.1
  have hgeom := openingData.2.2
  let ξ := fun z : Y => u + D (p (cut z))
  let tab := fun z : Y => fun ν => fullShapeJetTable j metric e z.1.1 (ξ z) (r (cut z) ν) (Q (cut z))
  let X := fun z : Y => Fintype.linearCombination ℝ (fun ν => (tab z ν).1)
  let F := fun z : Y => Fintype.linearCombination ℝ (fun ν => (tab z ν).2)
  let b' (ν : Fin 2) : Fin 2 → ℝ := Pi.single ν 1
  have hx (z : Y) (ν : Fin 2) : X z (b' ν) = (tab z ν).1 :=
    (Fintype.linearCombination_apply_single ℝ _ ν 1).trans (one_smul ℝ _)
  have hf (z : Y) (ν : Fin 2) : F z (b' ν) = (tab z ν).2 :=
    (Fintype.linearCombination_apply_single ℝ _ ν 1).trans (one_smul ℝ _)
  have hg := (hcut.continuous.continuousAt (x := (o,0))).tendsto.eventually hgeom
  have hguard' : ∀ᶠ z in 𝓝 (o,0), ξ z ∈ guard := by
    have hcont : ContinuousAt ξ (o,0) :=
      (hg.self_of_nhds.2.1.comp (f:=cut) (g:=fun z : G => u+D (p z))
        (o,0) hcut.contDiffAt).continuousAt
    have hbase : ξ (o,0) = u := (hcenter 0).1
    have guardAt : guard ∈ 𝓝 (ξ (o,0)) := by rw [hbase]; exact hguard
    exact hcont.eventually guardAt
  obtain ⟨E,hE,hball⟩ := Metric.mem_nhds_iff.mp (hg.and hguard')
  have htab (ν : Fin 2) := hg.mono fun z hz => fullShapeJetTable_smooth j metric hm e
    (fun z : Y => z.1.1.1) (fun z : Y => z.1.1.2) ξ (fun z => r (cut z) ν) (Q ∘ cut) z hz.1
    ((contDiff_fst.comp contDiff_fst).comp contDiff_fst).contDiffAt
    ((contDiff_snd.comp contDiff_fst).comp contDiff_fst).contDiffAt
    (hz.2.1.comp z hcut.contDiffAt) ((hz.2.2.1 ν).comp z hcut.contDiffAt)
    (fun i => (hz.2.2.2.1 i).comp z hcut.contDiffAt)
  have hX (ν : Fin 2) : ∀ᶠ z in 𝓝 (o,0), ContDiffAt ℝ ∞ (fun y => X y (b' ν)) z := by
    rw [show (fun y => X y (b' ν)) = (fun y => (tab y ν).1) from funext fun y => hx y ν]
    exact (htab ν).mono fun _ hz => hz.1
  have hF (ν : Fin 2) : ∀ᶠ z in 𝓝 (o,0), ContDiffAt ℝ ∞ (fun y => F y (b' ν)) z := by
    rw [show (fun y => F y (b' ν)) = (fun y => (tab y ν).2) from funext fun y => hf y ν]
    exact (htab ν).mono fun _ hz => hz.2
  let left := fun t : ℝ => ![row a,row (c₀+t • c₁)]
  have hcentral := fixedMaterial_central_readings_eq_reference_pair j metric C₀ d₀ e target red u
    (fun ν => (b ν : StrongDual ℝ V)) a c₀ c₁ 0 (fun t => ξ (o,t)) (fun t => r (cut (o,t))) left
    (.of_forall fun t => ⟨(hcenter t).1,(hcenter t).2,rfl⟩)
  have hmatch : ∀ᶠ t : ℝ in 𝓝 0, physicalRightColumns (X (o,t)) b' = X₀ * realPairColumns a (c₀+t • c₁) ∧
      physicalRightColumns (F (o,t)) b' = F₀ * realPairColumns a (c₀+t • c₁) := by
    filter_upwards [hcentral] with t ht
    unfold physicalRightColumns
    rw [hx,hx,hf,hf]
    have hq : Q (cut (o,t)) = fun i => ((InnerProductSpace.toDual ℝ C₀.ker).symm (left t i) : S) :=
      funext (hQcenter t)
    simpa only [tab,fullShapeJetTable,fullShapeJetTableFor,hq,o,X₀,F₀,ref,materialShapeTables] using ht
  have inputs :=
    exists_spectral_inputs_of_physical_crossing X F b' o X₀ F₀ a c₀ c₁ (min δ E) (lt_min hδ hE)
      ha hc hac hread hX hF hmatch
  let q : ℚ := inputs.choose
  have inputsL := inputs.choose_spec
  let l : ℝ := inputsL.choose
  have inputsTime := inputsL.choose_spec
  let t₀ : ℝ := inputsTime.choose
  have inputsR := inputsTime.choose_spec
  let r₀ : ℝ := inputsR.choose
  have inputsMu := inputsR.choose_spec
  let μ : ℝ := inputsMu.choose
  have inputBounds := inputsMu.choose_spec
  have hl := inputBounds.1
  have hlt := inputBounds.2.1
  have htr := inputBounds.2.2.1
  have hr := inputBounds.2.2.2.1
  have hμ := inputBounds.2.2.2.2.1
  have inputReadings := inputBounds.2.2.2.2.2
  have hXt := inputReadings.1
  have hFt := inputReadings.2.1
  have hmt := inputReadings.2.2.1
  have hzero := inputReadings.2.2.2.1
  have hT₀ := inputReadings.2.2.2.2.1
  have him₀ := inputReadings.2.2.2.2.2.1
  have hfloor := inputReadings.2.2.2.2.2.2.1
  have hctr := inputReadings.2.2.2.2.2.2.2
  have reserve :=
    exists_uniform_physical_shifted_divisor_reserve X F b' o X₀ F₀ a c₀ c₁ q hlt htr hμ
      hXt hFt hmt hzero hT₀ him₀ hfloor hctr
  let g : Y → ℂ := reserve.choose
  have reserveH := reserve.choose_spec
  let H : Y → Matrix ι ι ℂ := reserveH.choose
  have reserveData := reserveH.choose_spec
  have hg₀ := reserveData.1
  have spectralData := reserveData.2.2
  have hvalue := spectralData.2.1
  have reserveL := spectralData.2.2
  let L₀ : ℝ := reserveL.choose
  have reserveR := reserveL.choose_spec
  let R₀ : ℝ := reserveR.choose
  have reserveEta := reserveR.choose_spec
  let η₀ : ℝ := reserveEta.choose
  have reserveLower := reserveEta.choose_spec
  let c : ℝ := reserveLower.choose
  have reserveUpper := reserveLower.choose_spec
  let M : ℝ := reserveUpper.choose
  have reserveRadius := reserveUpper.choose_spec
  let ρ₀ : ℝ := reserveRadius.choose
  have reserveEpsilon := reserveRadius.choose_spec
  let ε : ℝ := reserveEpsilon.choose
  have reserveTime := reserveEpsilon.choose_spec
  let τ : J × ℝ → ℝ := reserveTime.choose
  have reserveBounds := reserveTime.choose_spec
  have hlL := reserveBounds.1
  have hLt := reserveBounds.2.1
  have htR := reserveBounds.2.2.1
  have hRr := reserveBounds.2.2.2.1
  have reservePositive := reserveBounds.2.2.2.2
  have hcpos := reservePositive.2.1
  have hρ₀ := reservePositive.2.2.2.1
  have hε := reservePositive.2.2.2.2.1
  have hτ₀ := reservePositive.2.2.2.2.2.2.1
  have hwin := reservePositive.2.2.2.2.2.2.2
  let U := fun z => rightChartColumns (physicalRightColumns (X z) b') (g z)
  let T := fun z => rightChartColumns (physicalRightColumns (F z) b') (g z)
  let Z := fun z => sqrtWeightedColumns (phaseImaginaryWeight (H z)) (U z)
  let ratio := fun z => spectralRatio (gramCross (Z z)) (gramDet (Z z))
  have hbase := hwin o (by simpa using hρ₀.le)
  have hτs := hbase.1
  have hpoint₀ := hbase.2.2.2.1
  have hw₀ := (hpoint₀ t₀ ⟨hLt.le,htR.le⟩).1
  have hIm₀ : (phaseRowGram (U (o,t₀)) (T (o,t₀)) 0 1).im ≠ 0 := by
    simpa only [U,T,hg₀,rightChartColumns,zero_smul,add_zero,hmt.self_of_nhds.1,hmt.self_of_nhds.2] using him₀
  have hpair : Continuous (fun v : Matrix ι (Fin 2) ℂ × Matrix ι (Fin 2) ℂ =>
      (phaseRowGram v.1 v.2 0 1).im) := by
    simp only [phaseRowGram,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
    fun_prop
  have hops : ∀ᶠ z in 𝓝 (o,t₀), (phaseRowGram (U z) (T z) 0 1).im ≠ 0 :=
    (hpair.continuousAt.comp (hw₀.2.2.2.2.1.continuousAt.prodMk hw₀.2.2.2.2.2.1.continuousAt)).eventually_ne hIm₀
  rw [nhds_prod_eq] at hops
  obtain ⟨W,hW,I,hI,hrect⟩ := Filter.eventually_prod_iff.mp hops
  have hds : ∀ t ∈ Icc L₀ R₀, μ/2 ≤ deriv (fun t => ratio (o,t)) t :=
    fun t ht => (hpoint₀ t ht).1.1.le
  obtain ⟨L,R,η,hL₀,hLt',htR',hR₀,hη,hlo,hhi,hinside⟩ :=
    exists_inner_closed_bracket_at_same_center hLt htR (half_pos hμ) hds hI
  have hLR := hLt'.trans htR'
  have hsub {t : ℝ} (ht : t ∈ Icc L R) : t ∈ Icc L₀ R₀ :=
    ⟨hL₀.le.trans ht.1,ht.2.trans hR₀.le⟩
  have hLs := (hpoint₀ L (hsub (left_mem_Icc.mpr hLR.le))).1.2.1.continuousAt.comp
    (f := fun y : J × ℝ => (y,L)) (continuousAt_id.prodMk continuousAt_const)
  have hRs := (hpoint₀ R (hsub (right_mem_Icc.mpr hLR.le))).1.2.1.continuousAt.comp
    (f := fun y : J × ℝ => (y,R)) (continuousAt_id.prodMk continuousAt_const)
  have hleft : ∀ᶠ y in 𝓝 o, ratio (y,L)+η < quadraticSurd q :=
    (hLs.add continuousAt_const).eventually (Iio_mem_nhds (hlo.trans_eq hvalue))
  have hright : ∀ᶠ y in 𝓝 o, quadraticSurd q+η < ratio (y,R) := by
    have rightAtBase : quadraticSurd q+η < ratio (o,R) :=
      (congrArg (fun z : ℝ => z+η) hvalue).symm.trans_lt hhi
    have rightContinuous : ContinuousAt (fun y : J × ℝ => ratio (y,R)) o := hRs
    exact rightContinuous.eventually (Ioi_mem_nhds rightAtBase)
  have hτnear : ∀ᶠ y in 𝓝 o, τ y ∈ Ioo L R :=
    hτs.continuousAt.eventually (Ioo_mem_nhds (hτ₀.symm ▸ hLt') (hτ₀.symm ▸ htR'))
  let win : Set (J × ℝ) := {y | W y ∧ ratio (y,L)+η < quadraticSurd q ∧
    quadraticSurd q+η < ratio (y,R) ∧ τ y ∈ Ioo L R}
  have nwin : win ∈ 𝓝 o := hW.and (hleft.and (hright.and hτnear))
  obtain ⟨E',hE',hsmall⟩ := (Metric.mem_nhds_iff (α := J × ℝ) (x := o) (s := win)).mp nwin
  let ρ := min E (min ρ₀ E') / 2
  have hmin : 0 < min E (min ρ₀ E') := lt_min hE (lt_min hρ₀ hE')
  have hρ : 0 < ρ := half_pos hmin
  have hrE : ρ < E := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hr' : ρ < min ρ₀ E' := (half_lt_self hmin).trans_le (min_le_right _ _)
  refine ⟨p ∘ cut,r ∘ cut,Q ∘ cut,g,H,τ,q,L,R,η,ρ,μ/2,c*ε,hcenter,hl.trans (hlL.trans hL₀),
    hLR,(hR₀.trans (hRr.trans hr)).trans_le (min_le_left _ _),hη,hρ,half_pos hμ,mul_pos hcpos hε,?_⟩
  intro jet hjet s hs hsr
  let y := (jet,s)
  have hyd : dist y o ≤ ρ := by
    simpa only [y,o,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hs] using max_le hjet hsr
  have hYo := hsmall (Metric.mem_ball.mpr (hyd.trans_lt (hr'.trans_le (min_le_right _ _))))
  obtain ⟨hyW,hyl,hyr,hyτ⟩ := hYo
  obtain ⟨htsmooth,_,_,hpoint,_,hhit,huniq,hinv,hdiv⟩ := hwin y
    (hyd.trans (hr'.le.trans (min_le_left _ _)))
  have hgeo (t : ℝ) (ht : t ∈ Icc L R) := by
    have htpos : 0 < t := (hl.trans (hlL.trans hL₀)).trans_le ht.1
    have htE : t < E := (ht.2.trans_lt (hR₀.trans (hRr.trans hr))).trans_le (min_le_right _ _)
    have hz : (y,t) ∈ Metric.ball (o,0) E := by
      simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos htpos] using
        max_lt (hyd.trans_lt hrE) htE
    exact hball hz
  obtain ⟨hsur,_,_,_,hgraph,hstress,_,_,_,_⟩ := (hgeo L (left_mem_Icc.mpr hLR.le)).1
  refine ⟨hsur,hgraph,hstress,htsmooth,hyl,hyr,?_,hyτ,hhit,fun t ht => huniq t (hsub ht),
    fun t ht => hinv t (hsub ht),fun n m => (hdiv n m).1,?_⟩
  · intro t ht
    obtain ⟨_,hξ,hr,hQ,_,_,hsign,hrightK,hleftK,hcor,hrestricted,hfull⟩ := (hgeo t ht).1
    obtain ⟨hd,hsr,hg,hgsize,_,_,hΩ,hH,hHt,hX,hpos,_,hG,_⟩ := (hpoint t (hsub ht)).1
    obtain ⟨hroot,hrootne⟩ := simple_root_at_recentered_columns (U (y,t)) (T (y,t)) hΩ
      (hrect hyW (hinside t ht))
    exact ⟨hξ.comp (y,t) hcut.contDiffAt,fun i => (hr i).comp (y,t) hcut.contDiffAt,
      fun i => (hQ i).comp (y,t) hcut.contDiffAt,hcor hs.ne',hsign,hrightK,hleftK,
      hg,hgsize,hΩ,hroot,hrootne,hH,hHt,hX,hpos,hG,hsr,hd,hrestricted,hfull,(hgeo t ht).2⟩
  · let z := (y,τ y)
    obtain ⟨_,_,_,_,_,_,_,_,hsym,hXF,hpos,_,hT,hG,_⟩ := (hpoint (τ y) (hsub ⟨hyτ.1.le,hyτ.2.le⟩)).1
    have hzG : (twoColumnGram (Z z)).PosDef := hG.symm ▸ hT
    have hirr : Irrational (spectralPlus (gramCross (Z z)) (gramDet (Z z)) /
        |spectralMinus (gramCross (Z z)) (gramDet (Z z))|) := hhit.symm ▸ quadraticSurd_irrational q
    let grad := (ξ z).comp e.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
    obtain ⟨hsm,hgrad,hess,hdec,_⟩ := materialScalarPhase_jet_and_decay grad (H z) hsym hpos
    refine ⟨hsym,hXF,hpos,hsm,hgrad,hess,hdec,?_⟩
    intro n m hm g₁ g₂ hd
    exact (whitened_gaussian_curl_solution (Z z) hzG hirr n m hm g₁ g₂ hd).2

/-- The unrestricted angular neighborhood specialization. -/
theorem exists_full_shape_spectral_time_of_crossing (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (σ : C₀.ker) (sign : ℝ) (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (b : Fin 2 → (mixedStressRieszPencil j C₀ u).ker) (hb : LinearIndependent ℝ b)
    (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ) (a c₀ c₁ : κ → ℝ)
    (hcross :
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let ref := fun ν => materialShapeTables j metric C₀ d₀ e u (b ν) (fun k => (target.coord k).toContinuousLinearMap.comp red)
      let X := columnsOfRealImag (ref 0).1 (ref 1).1
      let F := columnsOfRealImag (ref 0).2 (ref 1).2
      0 < physicalRealForm X F a a ∧ 0 < physicalRealForm X F c₀ c₀ ∧ physicalRealForm X F a c₀ = 0 ∧
        ∀ t : ℝ, physicalCompatibilityRealForm X F a (c₀ + t • c₁) = 0 ∧
          physicalCompatibilityImagForm X F a (c₀ + t • c₁) = 0 ∧ physicalImagForm X F a (c₀ + t • c₁) = t)
    {δ : ℝ} (hδ : 0 < δ) :
    FullShapeSpectralWindow j metric e C₀ d₀ u D σ sign (fun i => (b i : StrongDual ℝ V)) δ := by
  exact exists_full_shape_spectral_time_of_crossing_in j metric hm e C₀ d₀ hC hdim u D σ sign hsign hn
    b hb target a c₀ c₁ hcross hδ Set.univ Filter.univ_mem

/-- Elect the reference crossing from its rank-nine minor and three actual
independent readings, then use the single full-jet spectral continuation. -/
theorem exists_full_shape_spectral_time_of_rank_and_readings_in (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (σ : C₀.ker) (sign : ℝ) (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (b₁ b₂ : (mixedStressRieszPencil j C₀ u).ker) (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ)
    (hgood :
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C₀ d₀ e u b₁ row
      let B := materialShapeTables j metric C₀ d₀ e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
        ∃ h : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i h))
    {δ : ℝ} (hδ : 0 < δ) (guard : Set (StrongDual ℝ V)) (hguard : guard ∈ 𝓝 u) :
    ∃ d : (mixedStressRieszPencil j C₀ u).ker, (d = b₂ ∨ d = -b₂) ∧
      FullShapeSpectralWindow j metric e C₀ d₀ u D σ sign ![(b₁ : StrongDual ℝ V),(d : StrongDual ℝ V)] δ guard := by
  let K := (mixedStressRieszPencil j C₀ u).ker
  let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
  let row := fun k => (target.coord k).toContinuousLinearMap.comp red
  let A := (materialShapeTableMap j metric C₀ d₀ e u row).comp K.subtype
  let read := fun b : K => materialShapeTables j metric C₀ d₀ e u b row
  obtain ⟨d,hd,hpair,a,c₀,c₁,hcross⟩ := materialShapeTables_crossing_certificate A read (fun _ => rfl) b₁ b₂ hgood
  have hp : (fun ν => (![b₁,d] ν : StrongDual ℝ V)) = ![(b₁ : StrongDual ℝ V),(d : StrongDual ℝ V)] := by
    funext ν
    fin_cases ν <;> rfl
  refine ⟨d,hd,?_⟩
  rw [← hp]
  exact exists_full_shape_spectral_time_of_crossing_in j metric hm e C₀ d₀ hC hdim u D σ sign hsign hn
    ![b₁,d] hpair target a c₀ c₁ hcross hδ guard hguard

/-- The unrestricted form of the elected window. -/
theorem exists_full_shape_spectral_time_of_rank_and_readings (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (σ : C₀.ker) (sign : ℝ) (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (b₁ b₂ : (mixedStressRieszPencil j C₀ u).ker) (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ)
    (hgood :
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C₀ d₀ e u b₁ row
      let B := materialShapeTables j metric C₀ d₀ e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
        ∃ h : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i h))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : (mixedStressRieszPencil j C₀ u).ker, (d = b₂ ∨ d = -b₂) ∧
      FullShapeSpectralWindow j metric e C₀ d₀ u D σ sign ![(b₁ : StrongDual ℝ V),(d : StrongDual ℝ V)] δ := by
  exact exists_full_shape_spectral_time_of_rank_and_readings_in j metric hm e C₀ d₀ hC hdim u D σ sign hsign hn
    b₁ b₂ target hgood hδ Set.univ Filter.univ_mem

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_full_shape_spectral_time_of_crossing
#print axioms CriticalEmbedding.SignedPencils.P04.exists_full_shape_spectral_time_of_rank_and_readings

