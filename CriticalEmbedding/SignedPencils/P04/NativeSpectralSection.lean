import CriticalEmbedding.SignedPencils.P04.PhysicalWindowCrossingTrace

/-! # Continue the marked spectral value in the native Haar coordinates

A positive native angular derivative gives a parameter-dependent section
of the actual ratio on the full source. At the continued quadratic
irrational the interpolating physical Hessian used in this ratio also
gives the material Gaussian correction.
-/

noncomputable section
open Set Filter Topology Module MeasureTheory Measure
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Correction.Phase1
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise ComplexOrder ENNReal

namespace CriticalEmbedding.SignedPencils.P04

variable {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The transverse native direction is divided by its own physical
slope. The partial derivative of the resulting scalar equation is the
identity, so the implicit function retains the original raw parameter. -/
theorem native_spectral_section [CompleteSpace A] (R : A × Z → ℝ) (p₀ : A) (z₀ d : Z)
    (hs : ∀ᶠ y in 𝓝 (p₀,z₀), ContDiffAt ℝ ∞ R y)
    (hd : 0 < fderiv ℝ R (p₀,z₀) (0,d)) :
    ∃ z : A → Z, z p₀ = z₀ ∧ ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ z p ∧ R (p,z p) = R (p₀,z₀) := by
  let o := (p₀,z₀)
  let L := fderiv ℝ R o
  let a := L (0,d)
  have ha : a ≠ 0 := hd.ne'
  let v := a⁻¹ • d
  let line : ℝ →L[ℝ] Z := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let insert := fun y : A × ℝ => (y.1,z₀ + line y.2)
  have hi : ContDiff ℝ ∞ insert := contDiff_fst.prodMk (contDiff_const.add (line.contDiff.comp contDiff_snd))
  have hi₀ : insert (p₀,0) = o := by simp [insert,o]
  let K := R ∘ insert
  let o' := (p₀,(0:ℝ))
  have hK : ∀ᶠ y in 𝓝 o', ContDiffAt ℝ ∞ K y := by
    have ht : Tendsto insert (𝓝 o') (𝓝 o) := by simpa only [o',hi₀] using (hi.continuous.continuousAt (x:=o')).tendsto
    exact (ht.eventually hs).mono fun y hy => hy.comp y hi.contDiffAt
  have hpart : HasFDerivAt (fun t : ℝ => K (p₀,t)) (ContinuousLinearMap.id ℝ ℝ) 0 := by
    have hmap : HasFDerivAt (fun t : ℝ => (p₀,z₀ + line t)) ((0 : ℝ →L[ℝ] A).prod line) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) p₀ (0:ℝ)).prodMk ((line.hasFDerivAt.const_add z₀))
    have hR : HasFDerivAt R L (p₀,z₀ + line 0) := by simpa only [map_zero,add_zero] using
      (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h := hR.comp 0 hmap
    have hL : L.comp ((0 : ℝ →L[ℝ] A).prod line) = ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro t
      have hvec : (0,line t) = (t * a⁻¹) • ((0:A),d) := Prod.ext (smul_zero _).symm (smul_smul _ _ _)
      change L (0,line t) = t
      rw [hvec,map_smul]
      change t*a⁻¹*a = t
      field_simp [ha]
    rw [hL] at h
    exact h
  have hin : HasFDerivAt (fun t : ℝ => (p₀,t)) (ContinuousLinearMap.inr ℝ A ℝ) 0 :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) p₀ (0 : ℝ)
  have hiv : (fderiv ℝ K o' ∘L ContinuousLinearMap.inr ℝ A ℝ).IsInvertible := by
    rw [((hK.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp 0 hin).unique hpart]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let f := hK.self_of_nhds.implicitFunction (by simp) hiv
  have hf₀ : f p₀ = 0 := hK.self_of_nhds.implicitFunction_apply_self (by simp) hiv
  have hfs : ContDiffAt ℝ ∞ f p₀ := hK.self_of_nhds.contDiffAt_implicitFunction (by simp) hiv
  have hf : ∀ᶠ p in 𝓝 p₀, K (p,f p) = K o' := hK.self_of_nhds.eventually_apply_implicitFunction (by simp) hiv
  let F := fun y => K y - K o'
  have hz : ∀ᶠ p in 𝓝 p₀, F (p,f p) = 0 := hf.mono fun p hp => sub_eq_zero.mpr hp
  have hreg : ∀ᶠ y in 𝓝 (p₀,f p₀), ContDiffAt ℝ ∞ F y := by
    rw [hf₀]
    exact hK.mono fun y hy => hy.sub contDiffAt_const
  have hiv' : (fderiv ℝ F (p₀,f p₀) ∘L ContinuousLinearMap.inr ℝ A ℝ).IsInvertible := by
    rw [hf₀]
    have hder := ((hK.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.sub_const (K o')).fderiv
    change fderiv ℝ F o' = fderiv ℝ K o' at hder
    rw [hder]
    exact hiv
  have hg := smoothNear_implicit_branch F f p₀ hreg hfs hiv' hz
  refine ⟨fun p => z₀ + line (f p),by simp [hf₀],?_⟩
  filter_upwards [hg,hf] with p hp he
  exact ⟨contDiffAt_const.add (line.contDiff.contDiffAt.comp p hp),by simpa only [K,Function.comp_apply,o',hi₀,o] using he⟩

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι]

/-- Irrationality of the actual spectral ratio gives the Gaussian curl
inverse at this same native-source sample. -/
theorem native_gaussian_correction_at_irrational
    (e : Basis ι ℝ V) (u : StrongDual ℝ V) (X F : Matrix ι (Fin 2) ℂ) (H : Matrix ι ι ℂ)
    (hs : H.transpose = H) (hF : H * X = F) (hp : (phaseImaginaryWeight H).PosDef)
    (hG : (phaseRowGram X F).PosDef)
    (hh : let Z := sqrtWeightedColumns (phaseImaginaryWeight H) X
      Irrational (spectralRatio (gramCross Z) (gramDet Z))) :
    OpenedScalarCorrection e u H X F := by
  let Z := sqrtWeightedColumns (phaseImaginaryWeight H) X
  have hirr : Irrational (spectralPlus (gramCross Z) (gramDet Z) / |spectralMinus (gramCross Z) (gramDet Z)|) := hh
  have hpos : (twoColumnGram Z).PosDef := by
    rw [show twoColumnGram Z = phaseRowGram X F from sqrtWeightedColumns_gram_eq_phaseRowGram H X F hs hF hp.posSemidef]
    exact hG
  let grad := u.comp e.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨hsm,hgrad,hess,hdec,_⟩ := materialScalarPhase_jet_and_decay grad H hs hp
  refine ⟨hs,hF,hp,hsm,hgrad,hess,hdec,?_⟩
  intro n m hm g₁ g₂ hd
  exact (whitened_gaussian_curl_solution Z hpos hirr n m hm g₁ g₂ hd).2

/-- At the distinguished source center the spectral ratio is the
quadratic irrational selected by the crossing. -/
theorem native_gaussian_correction_at_surd
    (e : Basis ι ℝ V) (u : StrongDual ℝ V) (X F : Matrix ι (Fin 2) ℂ) (H : Matrix ι ι ℂ)
    (hs : H.transpose = H) (hF : H * X = F) (hp : (phaseImaginaryWeight H).PosDef)
    (hG : (phaseRowGram X F).PosDef) (q : ℚ)
    (hh : let Z := sqrtWeightedColumns (phaseImaginaryWeight H) X
      spectralRatio (gramCross Z) (gramDet Z) = quadraticSurd q) :
    OpenedScalarCorrection e u H X F :=
  native_gaussian_correction_at_irrational e u X F H hs hF hp hG
    ((congrArg Irrational hh).mpr (quadraticSurd_irrational q))

variable {S N E : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every sample in this source reads the true two kernel frames of its
own shape and a positive Hessian interpolating its full material jet.
The same Hessian corrects every sample with irrational measured ratio. -/
def NativePhysicalSampleAt (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (C : S →L[ℝ] N) (D : V →L[ℝ] S →L[ℝ] N) (u : StrongDual ℝ V)
    (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (H : Matrix ι ι ℂ) : Prop :=
  let T := nativePhysicalPair j metric e C D u b Q
  (∀ i, mixedStressPencil j C u (b i) = 0) ∧ (∀ i, Q i ∈ C.ker ∧ ∀ v, mixedStressCovector j u v (Q i) = 0) ∧
    H.transpose = H ∧ H * T.1 = T.2 ∧ (phaseImaginaryWeight H).PosDef ∧
    phaseCompatibilityMatrix T.1 T.2 = 0 ∧ (phaseRowGram T.1 T.2).PosDef ∧
    (Irrational (nativePhysicalRatio j metric e C D u b Q H) → OpenedScalarCorrection e u H T.1 T.2)

private theorem haarSampling_of_positive_partial [FiniteDimensional ℝ Z] [MeasurableSpace Z]
    [BorelSpace Z] (m : Measure Z) [m.IsAddHaarMeasure] (rate : A × Z → ℝ)
    (p : A) (z d : Z) (U : Set (A × Z)) (hU : IsOpen U) (ho : (p,z) ∈ U)
    (hs : ContDiffAt ℝ ∞ rate (p,z)) (hd : 0 < fderiv ℝ rate (p,z) (0,d)) :
    ∀ K : Set Z, IsCompact K → NativeHaarSampling m rate p z U K := by
  intro K hK
  have hc : ContDiffAt ℝ 1 rate (p,z) := hs.of_le (by simp)
  exact CriticalEmbedding.Correction.SpectralSampling.exists_local_haar_sampling_window
    (P := A) (E := Z) (U := U) (K₀ := K) m rate p z d hU ho hc hd hK

/-- A single operator-norm reserve allows *both* components of the actual
jet to differ from their nominal values. All points in the reserve use
the same continued native chart, Hessian family and original source law.
The preceding crossing is needed only on the central physical fiber. -/
theorem smooth_full_jet_native_sampling_reserve [CompleteSpace A] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] (m : Measure Z) [m.IsAddHaarMeasure]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hon : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (p₀ : A) (Ψ : E → Z) (x : ℝ → E) (t₀ : ℝ) (hx : DifferentiableAt ℝ x t₀)
    (hΨ : DifferentiableAt ℝ Ψ (x t₀)) (q : ℚ) :
    let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
    let P := A × J
    let pstar : P := (p₀,(C₀,d₀))
    let z₀ := Ψ (x t₀)
    ∀ ξ : P × Z → StrongDual ℝ V,
    ∀ G : Set (P × Z), IsOpen G → (pstar,z₀) ∈ G →
    (∀ w ∈ G, ContDiffAt ℝ ∞ ξ w ∧ finrank ℝ (mixedStressPencil j w.1.2.1 (ξ w)).ker = 2) →
    ∀ (b : ℝ → Fin 2 → StrongDual ℝ V) (Q : ℝ → Fin 2 → S) (H : ℝ → Matrix ι ι ℂ),
    NativePhysicalCrossingTrace j metric e C₀ d₀ (fun t => ξ (pstar,Ψ (x t))) b Q H t₀ →
    nativePhysicalRatio j metric e C₀ d₀ (ξ (pstar,z₀)) (b t₀) (Q t₀) (H t₀) = quadraticSurd q →
    ∃ b' : P × Z → Fin 2 → StrongDual ℝ V, ∃ Q' : P × Z → Fin 2 → S, ∃ H' : P × Z → Matrix ι ι ℂ,
    ∃ z : P → Z, ∃ U : Set (P × Z), ∃ ρ : ℝ,
      let rate := fun w : P × Z => nativePhysicalRatio j metric e w.1.2.1 w.1.2.2 (ξ w) (b' w) (Q' w) (H' w)
      0 < ρ ∧ IsOpen U ∧ (pstar,z₀) ∈ U ∧ U ⊆ G ∧ z pstar = z₀ ∧ H' (pstar,z₀) = H t₀ ∧
      (∀ w ∈ U, NativePhysicalSampleAt j metric e w.1.2.1 w.1.2.2 (ξ w) (b' w) (Q' w) (H' w) ∧ ContDiffAt ℝ ∞ rate w) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun w => b' w i) U) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun w => Q' w i) U) ∧ ContDiffOn ℝ ∞ H' U ∧
      (∀ K : Set Z, IsCompact K → NativeHaarSampling m rate pstar z₀ U K) ∧
      ∀ p : A, dist p p₀ ≤ ρ → ∀ C : S →L[ℝ] N, ‖C - C₀‖ ≤ ρ →
      ∀ D : V →L[ℝ] S →L[ℝ] N, ‖D - d₀‖ ≤ ρ →
        let w : P × Z := ((p,(C,D)),z (p,(C,D)))
        let T := nativePhysicalPair j metric e C D (ξ w) (b' w) (Q' w)
        w ∈ U ∧ ContDiffAt ℝ ∞ z (p,(C,D)) ∧ rate w = quadraticSurd q ∧
          (∀ i, mixedStressPencil j C (ξ w) (b' w i) = 0) ∧
          (∀ i, Q' w i ∈ C.ker ∧ ∀ v, mixedStressCovector j (ξ w) v (Q' w i) = 0) ∧
          OpenedScalarCorrection e (ξ w) (H' w) T.1 T.2 := by
  intro J P pstar z₀ ξ G hG ho hgeom b Q H trace hit
  letI : CompleteSpace J := FiniteDimensional.complete ℝ J
  let C := fun p : P => p.2.1
  let D := fun p : P => p.2.2
  have hc : ContDiff ℝ ∞ (fun w : P × Z => C w.1) := (contDiff_fst.comp contDiff_snd).comp contDiff_fst
  have hd : ContDiff ℝ ∞ (fun w : P × Z => D w.1) := (contDiff_snd.comp contDiff_snd).comp contDiff_fst
  obtain ⟨b',Q',H',W,hW,hw,hb,hQ,hH,hws,hslope,_,hbSmooth,hQSmooth,hHSmooth⟩ :=
    smooth_joint_native_haar_of_physical_crossing j metric hm e C D pstar hon hdim m ξ Ψ x t₀ hx hΨ
      (by
        filter_upwards [hG.mem_nhds ho] with w hw
        exact ⟨hc.contDiffAt,hd.contDiffAt,(hgeom w hw).1,(hgeom w hw).2⟩) b Q H trace
  let rate := fun w : P × Z => nativePhysicalRatio j metric e (C w.1) (D w.1) (ξ w) (b' w) (Q' w) (H' w)
  let U := W ∩ G
  have hu : IsOpen U := hW.inter hG
  have hcenter : (pstar,z₀) ∈ U := ⟨hw,ho⟩
  have hs (w) (h : w ∈ U) : ContDiffAt ℝ ∞ rate w := (hws w h.1).2.2.2.2.2.2.2
  have h₀ : rate (pstar,z₀) = quadraticSurd q := by
    change nativePhysicalRatio j metric e C₀ d₀ (ξ (pstar,z₀)) (b' (pstar,z₀)) (Q' (pstar,z₀)) (H' (pstar,z₀)) = _
    rw [hb,hQ,hH]
    exact hit
  obtain ⟨z,hz,he⟩ := native_spectral_section rate pstar z₀ (fderiv ℝ Ψ (x t₀) (deriv x t₀))
    (by
      filter_upwards [hu.mem_nhds hcenter] with w hw
      exact hs w hw) hslope
  have hpath : Tendsto (fun p : P => (p,z p)) (𝓝 pstar) (𝓝 (pstar,z₀)) := by
    rw [← hz]
    exact (continuousAt_id.prodMk he.self_of_nhds.1.continuousAt).tendsto
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (he.and (hpath.eventually (hu.mem_nhds hcenter)))
  refine ⟨b',Q',H',z,U,η/2,half_pos hη,hu,hcenter,inter_subset_right,hz,hH,?_,?_,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨hb',hQ',hsym,hf,hp,hcomp,hgram,hsm⟩ := hws w hw.1
    exact ⟨⟨hb',hQ',hsym,hf,hp,hcomp,hgram,
      fun hi => native_gaussian_correction_at_irrational e (ξ w) _ _ (H' w) hsym hf hp hgram hi⟩,hsm⟩
  · intro i
    exact (hbSmooth i).mono inter_subset_left
  · intro i
    exact (hQSmooth i).mono inter_subset_left
  · exact hHSmooth.mono inter_subset_left
  · exact haarSampling_of_positive_partial m rate pstar z₀
      (fderiv ℝ Ψ (x t₀) (deriv x t₀)) U hu hcenter (hs (pstar,z₀) hcenter) hslope
  · intro p hp C' hC' d' hd'
    let v : P := (p,(C',d'))
    have hv : v ∈ Metric.ball pstar η := by
      apply Metric.mem_ball.mpr
      change max (dist p p₀) (max (dist C' C₀) (dist d' d₀)) < η
      have hCdist : dist C' C₀ ≤ η / 2 := by simpa only [dist_eq_norm] using hC'
      have hDdist : dist d' d₀ ≤ η / 2 := by
        with_unfolding_all
          calc
            dist d' d₀ = ‖d' - d₀‖ :=
              @dist_eq_norm (V →L[ℝ] S →L[ℝ] N) ContinuousLinearMap.toSeminormedAddCommGroup d' d₀
            _ ≤ η / 2 := hd'
      exact (max_le hp (max_le hCdist hDdist)).trans_lt (half_lt_self hη)
    obtain ⟨⟨hreg,hh⟩,hbelongs⟩ := hball hv
    obtain ⟨hr,hq,hsym,hmul,hpos,_,hgram,_⟩ := hws (v,z v) hbelongs.1
    have hsurd := hh.trans h₀
    exact ⟨hbelongs,hreg,hsurd,hr,hq,native_gaussian_correction_at_surd e (ξ (v,z v)) _ _ (H' (v,z v))
      hsym hmul hpos hgram q hsurd⟩
/-- Forget the additional frame regularity on the same source and retain
all original full-jet reserves. -/
theorem full_jet_native_sampling_reserve [CompleteSpace A] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] (m : Measure Z) [m.IsAddHaarMeasure]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hon : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (p₀ : A) (Ψ : E → Z) (x : ℝ → E) (t₀ : ℝ) (hx : DifferentiableAt ℝ x t₀)
    (hΨ : DifferentiableAt ℝ Ψ (x t₀)) (q : ℚ) :
    let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
    let P := A × J
    let pstar : P := (p₀,(C₀,d₀))
    let z₀ := Ψ (x t₀)
    ∀ ξ : P × Z → StrongDual ℝ V,
    ∀ G : Set (P × Z), IsOpen G → (pstar,z₀) ∈ G →
    (∀ w ∈ G, ContDiffAt ℝ ∞ ξ w ∧ finrank ℝ (mixedStressPencil j w.1.2.1 (ξ w)).ker = 2) →
    ∀ (b : ℝ → Fin 2 → StrongDual ℝ V) (Q : ℝ → Fin 2 → S) (H : ℝ → Matrix ι ι ℂ),
    NativePhysicalCrossingTrace j metric e C₀ d₀ (fun t => ξ (pstar,Ψ (x t))) b Q H t₀ →
    nativePhysicalRatio j metric e C₀ d₀ (ξ (pstar,z₀)) (b t₀) (Q t₀) (H t₀) = quadraticSurd q →
    ∃ b' : P × Z → Fin 2 → StrongDual ℝ V, ∃ Q' : P × Z → Fin 2 → S, ∃ H' : P × Z → Matrix ι ι ℂ,
    ∃ z : P → Z, ∃ U : Set (P × Z), ∃ ρ : ℝ,
      let rate := fun w : P × Z => nativePhysicalRatio j metric e w.1.2.1 w.1.2.2 (ξ w) (b' w) (Q' w) (H' w)
      0 < ρ ∧ IsOpen U ∧ (pstar,z₀) ∈ U ∧ U ⊆ G ∧ z pstar = z₀ ∧ H' (pstar,z₀) = H t₀ ∧
      (∀ w ∈ U, NativePhysicalSampleAt j metric e w.1.2.1 w.1.2.2 (ξ w) (b' w) (Q' w) (H' w) ∧ ContDiffAt ℝ ∞ rate w) ∧
      (∀ K : Set Z, IsCompact K → NativeHaarSampling m rate pstar z₀ U K) ∧
      ∀ p : A, dist p p₀ ≤ ρ → ∀ C : S →L[ℝ] N, ‖C - C₀‖ ≤ ρ →
      ∀ D : V →L[ℝ] S →L[ℝ] N, ‖D - d₀‖ ≤ ρ →
        let w : P × Z := ((p,(C,D)),z (p,(C,D)))
        let T := nativePhysicalPair j metric e C D (ξ w) (b' w) (Q' w)
        w ∈ U ∧ ContDiffAt ℝ ∞ z (p,(C,D)) ∧ rate w = quadraticSurd q ∧
          (∀ i, mixedStressPencil j C (ξ w) (b' w i) = 0) ∧
          (∀ i, Q' w i ∈ C.ker ∧ ∀ v, mixedStressCovector j (ξ w) v (Q' w i) = 0) ∧
          OpenedScalarCorrection e (ξ w) (H' w) T.1 T.2 := by
  intro J P pstar z₀ ξ G hG ho hgeom b Q H trace hit
  obtain ⟨b',Q',H',z,U,ρ,hρ,hU,ho,hsub,hz,hH,hphase,_,_,_,hhaar,hmarks⟩ :=
    smooth_full_jet_native_sampling_reserve m j metric hm e C₀ d₀ hon hdim p₀ Ψ x t₀
      hx hΨ q ξ G hG ho hgeom b Q H trace hit
  exact ⟨b',Q',H',z,U,ρ,hρ,hU,ho,hsub,hz,hH,hphase,hhaar,hmarks⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.native_spectral_section
#print axioms CriticalEmbedding.SignedPencils.P04.native_gaussian_correction_at_irrational
#print axioms CriticalEmbedding.SignedPencils.P04.native_gaussian_correction_at_surd

#print axioms CriticalEmbedding.SignedPencils.P04.full_jet_native_sampling_reserve

#print axioms CriticalEmbedding.SignedPencils.P04.smooth_full_jet_native_sampling_reserve
