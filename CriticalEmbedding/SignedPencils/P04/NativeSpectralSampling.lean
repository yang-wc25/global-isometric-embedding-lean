import CriticalEmbedding.SignedPencils.P04.NativeGaussianHost
import CriticalEmbedding.SignedPencils.P04.NativeShapeFrames
import CriticalEmbedding.SignedPencils.P04.AmbientSpectralDirection
import CriticalEmbedding.Correction.SpectralSampling

/-! # The actual angular spectral direction in the native Haar source

At a physical ordinary crossing the native inverse gives an ordinary
curve in source coordinates. Differentiating its true spectral ratio
supplies the direction required by the compactly supported Haar law.
-/

noncomputable section
open Set Filter Topology Module MeasureTheory Measure GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff ENNReal Matrix.Norms.Elementwise ComplexOrder

namespace CriticalEmbedding.SignedPencils.P04

variable {A E Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The angular derivative in chart coordinates is computed by composing
the true ambient curve with the native inverse. Only agreement of the
ratios along this central curve is used to calculate the partial
derivative of the joint family. -/
theorem native_spectral_partial_positive (R : A × Z → ℝ) (p₀ : A) (Ψ : E → Z) (x : ℝ → E) (t₀ : ℝ)
    (r : ℝ → ℝ) (hx : DifferentiableAt ℝ x t₀) (hi : DifferentiableAt ℝ Ψ (x t₀))
    (hR : DifferentiableAt ℝ R (p₀,Ψ (x t₀)))
    (hsame : (fun t => R (p₀,Ψ (x t))) =ᶠ[𝓝 t₀] r) (hr : 0 < deriv r t₀) :
    0 < fderiv ℝ R (p₀,Ψ (x t₀)) (0, fderiv ℝ Ψ (x t₀) (deriv x t₀)) := by
  let v := fderiv ℝ Ψ (x t₀) (deriv x t₀)
  have hloc : HasDerivAt (fun t => Ψ (x t)) v t₀ := hi.hasFDerivAt.comp_hasDerivAt t₀ hx.hasDerivAt
  have hpath := (hasDerivAt_const t₀ p₀).prodMk hloc
  have h := (hR.hasFDerivAt.comp_hasDerivAt t₀ hpath).deriv
  change deriv (fun t => R (p₀,Ψ (x t))) t₀ = fderiv ℝ R (p₀,Ψ (x t₀)) (0,v) at h
  rw [hsame.deriv_eq] at h
  exact h ▸ hr

/-- The entire compactly supported source measure, including arbitrary
bounded densities and variable centers, is estimated on one neighborhood.
The scale factor is the actual affine sampling scale. -/
def NativeHaarSampling [MeasurableSpace Z] (m : Measure Z) (R : A × Z → ℝ)
    (p₀ : A) (z₀ : Z) (U : Set (A × Z)) (support : Set Z) : Prop :=
  ∃ Op : Set A, ∃ W : Set Z, ∃ a₀ C : ℝ, ∃ N : ℕ,
    IsOpen Op ∧ p₀ ∈ Op ∧ IsOpen W ∧ z₀ ∈ W ∧ 0 < a₀ ∧ 0 < C ∧
    ∀ p ∈ Op, ∀ b ∈ W, ∀ a : ℝ, 0 < a → a ≤ a₀ →
      MapsTo (fun v : Z => (p,b + a • v)) support U ∧
      ∀ K : Set Z, MeasurableSet K → K ⊆ support → ∀ (w : Z → ℝ≥0∞) (D : NNReal),
        (w ≤ᵐ[m.restrict K] fun _ => (D : ℝ≥0∞)) →
        let μ := (m.restrict K).withDensity w
        let Φ := fun v : Z => R (p,b + a • v)
        AEMeasurable Φ μ ∧ μ.map Φ ≤ ((D : ℝ≥0∞) * ENNReal.ofReal (C/a)) • volume ∧
          ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
            μ {v | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ, |(j : ℝ) * Φ v - (i : ℝ)| < ε / (j : ℝ)^2} ≤
              (D : ℝ≥0∞) * ENNReal.ofReal (C/a) * ENNReal.ofReal (4*(2*(N:ℝ)+3)*ε)

theorem native_haar_sampling_of_physical_curve [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (m : Measure Z) [m.IsAddHaarMeasure] (R : A × Z → ℝ) (p₀ : A) (Ψ : E → Z) (x : ℝ → E) (t₀ : ℝ)
    (r : ℝ → ℝ) (hx : DifferentiableAt ℝ x t₀) (hi : DifferentiableAt ℝ Ψ (x t₀))
    (hR : ContDiffAt ℝ 1 R (p₀,Ψ (x t₀))) (hsame : (fun t => R (p₀,Ψ (x t))) =ᶠ[𝓝 t₀] r)
    (hr : 0 < deriv r t₀) {U : Set (A × Z)} (hU : IsOpen U) (hbase : (p₀,Ψ (x t₀)) ∈ U)
    {support : Set Z} (hK : IsCompact support) :
    NativeHaarSampling m R p₀ (Ψ (x t₀)) U support :=
  CriticalEmbedding.Correction.SpectralSampling.exists_local_haar_sampling_window m R p₀ (Ψ (x t₀))
    (fderiv ℝ Ψ (x t₀) (deriv x t₀)) hU hbase hR
    (native_spectral_partial_positive R p₀ Ψ x t₀ r hx hi (hR.differentiableAt (by simp)) hsame hr) hK

variable {V S N P K ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [Fintype ι] [DecidableEq ι]

/-- On the chosen material fiber this applies to its computed Gaussian
ratio. The only inequalities assumed are those of the elected physical
direction. The curve identity in the native source is proved by its
two-sided chart relation. -/
theorem ambient_spectral_direction_native_haar {r : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : C.ker) (s : ℝ) (path : ℝ → K) (t₀ : ℝ)
    (dir : AmbientSpectralDirectionOn r j metric C dC e chart slice σ s path t₀)
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] (m : Measure Z) [m.IsAddHaarMeasure]
    (Ψ : P → Z) (ψ : Z → P) (z₀ : Z) (W : Set Z) (X : Set P) (hW : IsOpen W) (hzW : z₀ ∈ W)
    (hX : IsOpen X) (hbase : slice (path t₀) ∈ X) (hmark : ψ z₀ = slice (path t₀))
    (hψ : ContDiffOn ℝ ∞ ψ W) (hΨ : AnalyticAt ℝ Ψ (slice (path t₀)))
    (hinv : ∀ z ∈ W, Ψ (ψ z) = z ∧ ∀ v ∈ X,
      (finrank ℝ (mixedStressPencil j C (chart (1,v))).ker = 2 ∧ Ψ v = z) ↔ ψ z = v) :
    ∃ b : P → Fin 2 → StrongDual ℝ V, ∃ Q : P → Fin 2 → S, ∃ g₀ : ℂ, ∃ g : P → ℂ,
    ∃ H : P → Matrix ι ι ℂ, ∃ q : ℚ, ∃ c : ℝ,
      let R := ambientFrameRatio j metric C dC e chart b Q g₀ g H
      AmbientOrdinaryPhaseAt r j metric C dC e chart σ s (slice (path t₀)) b Q g₀ g H q c ∧
      ∀ support : Set Z, IsCompact support →
        NativeHaarSampling m (fun v : ℝ × Z => R (ψ v.2)) 0 z₀ (univ ×ˢ W) support := by
  obtain ⟨b,Q,g₀,g,H,q,c,hphase,hx,hnode,hr,_⟩ := dir
  let x := fun t => slice (path t)
  let R := ambientFrameRatio j metric C dC e chart b Q g₀ g H
  have hmark' : ψ z₀ = x t₀ := hmark
  have heq : Ψ (x t₀) = z₀ := (congrArg Ψ hmark').symm.trans (hinv z₀ hzW).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hReg⟩ :=
    hphase.2.2.2.2.2.self_of_nhds hnode.self_of_nhds
  have hsR : ContDiffAt ℝ ∞ R (x t₀) := hReg
  have hγ : ContinuousAt (fun t => Ψ (x t)) t₀ :=
    ContinuousAt.comp (f := x) (g := Ψ) hΨ.continuousAt hx.continuousAt
  have hloc : ∀ᶠ t in 𝓝 t₀, ψ (Ψ (x t)) = x t := by
    filter_upwards [hnode,hx.continuousAt.eventually (hX.mem_nhds hbase),
      hγ.eventually (heq.symm ▸ hW.mem_nhds hzW)] with t hn ht hw
    exact ((hinv _ hw).2 _ ht).mp ⟨hn,rfl⟩
  have hRψ : ContDiffAt ℝ ∞ R (ψ z₀) := by
    rw [hmark']
    exact hsR
  have hC' : ContDiffAt ℝ ∞ (fun z : ℝ × Z => R (ψ z.2)) (0,z₀) :=
    ContDiffAt.comp (f := fun z : ℝ × Z => ψ z.2) (g := R) (0,z₀) hRψ
      (ContDiffAt.comp (f := Prod.snd) (g := ψ) (0,z₀) (hψ.contDiffAt (hW.mem_nhds hzW)) contDiffAt_snd)
  refine ⟨b,Q,g₀,g,H,q,c,hphase,?_⟩
  intro support hsupport
  rw [← heq]
  apply native_haar_sampling_of_physical_curve m _ 0 Ψ x t₀ (fun t => R (x t))
    (hx.differentiableAt (by simp)) hΨ.differentiableAt
  · exact heq.symm ▸ hC'.of_le (by simp)
  · exact hloc.mono fun t ht => congrArg R ht
  · exact hr
  · exact isOpen_univ.prod hW
  · exact ⟨mem_univ _,heq.symm ▸ hzW⟩
  · exact hsupport

/-- The fixed material trace of a real physical crossing. These are its
own table, Hessian, kernel equations and positive time derivative. -/
def NativePhysicalCrossingTrace (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (C : S →L[ℝ] N) (D : V →L[ℝ] S →L[ℝ] N)
    (ξ : ℝ → StrongDual ℝ V) (b : ℝ → Fin 2 → StrongDual ℝ V) (Q : ℝ → Fin 2 → S)
    (H : ℝ → Matrix ι ι ℂ) (t₀ : ℝ) : Prop :=
  let pair := fun t => nativePhysicalPair j metric e C D (ξ t) (b t) (Q t)
  let rate := fun t => nativePhysicalRatio j metric e C D (ξ t) (b t) (Q t) (H t)
  (∀ i, ContinuousAt (fun t => b t i) t₀ ∧ ContinuousAt (fun t => Q t i) t₀) ∧
    0 < deriv rate t₀ ∧ ∀ᶠ t in 𝓝 t₀,
      finrank ℝ (mixedStressPencil j C (ξ t)).ker = 2 ∧
      (∀ i, mixedStressPencil j C (ξ t) (b t i) = 0) ∧
      (∀ i, Q t i ∈ C.ker ∧ ∀ v, mixedStressCovector j (ξ t) v (Q t i) = 0) ∧
      phaseCompatibilityMatrix (pair t).1 (pair t).2 = 0 ∧ (phaseRowGram (pair t).1 (pair t).2 0 1).im ≠ 0 ∧
      (phaseRowGram (pair t).1 (pair t).2).PosDef ∧ (H t).transpose = H t ∧ H t * (pair t).1 = (pair t).2 ∧
      (phaseImaginaryWeight (H t)).PosDef

omit [FiniteDimensional ℝ P] in
/-- In a native source chart the complete shape is allowed to vary with
the raw parameter. A real crossing of its central fiber gives the full
Haar sampling estimate for the actual ratio of all nearby full shapes.
The comparison of the central time derivatives is proved using the
physical two-plane transition law. -/
theorem smooth_joint_native_haar_of_physical_crossing
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C : A → S →L[ℝ] N) (D : A → V →L[ℝ] S →L[ℝ] N) (p₀ : A)
    (hon : Function.Surjective (C p₀)) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] (m : Measure Z) [m.IsAddHaarMeasure]
    (ξ : A × Z → StrongDual ℝ V) (Ψ : P → Z) (x : ℝ → P) (t₀ : ℝ)
    (hx : DifferentiableAt ℝ x t₀) (hΨ : DifferentiableAt ℝ Ψ (x t₀))
    (hshape : ∀ᶠ y in 𝓝 (p₀,Ψ (x t₀)),
      ContDiffAt ℝ ∞ (fun y : A × Z => C y.1) y ∧ ContDiffAt ℝ ∞ (fun y : A × Z => D y.1) y ∧
      ContDiffAt ℝ ∞ ξ y ∧ finrank ℝ (mixedStressPencil j (C y.1) (ξ y)).ker = 2)
    (b : ℝ → Fin 2 → StrongDual ℝ V) (Q : ℝ → Fin 2 → S) (H : ℝ → Matrix ι ι ℂ)
    (trace : NativePhysicalCrossingTrace j metric e (C p₀) (D p₀) (fun t => ξ (p₀,Ψ (x t))) b Q H t₀) :
    ∃ b' : A × Z → Fin 2 → StrongDual ℝ V, ∃ Q' : A × Z → Fin 2 → S, ∃ H' : A × Z → Matrix ι ι ℂ,
    ∃ U : Set (A × Z),
      let o := (p₀,Ψ (x t₀))
      let rate := fun y : A × Z => nativePhysicalRatio j metric e (C y.1) (D y.1) (ξ y) (b' y) (Q' y) (H' y)
      IsOpen U ∧ o ∈ U ∧ b' o = b t₀ ∧ Q' o = Q t₀ ∧ H' o = H t₀ ∧
      (∀ y ∈ U, let cols := nativePhysicalPair j metric e (C y.1) (D y.1) (ξ y) (b' y) (Q' y)
        (∀ i, mixedStressPencil j (C y.1) (ξ y) (b' y i) = 0) ∧
        (∀ i, Q' y i ∈ (C y.1).ker ∧ ∀ v, mixedStressCovector j (ξ y) v (Q' y i) = 0) ∧
        (H' y).transpose = H' y ∧ H' y * cols.1 = cols.2 ∧ (phaseImaginaryWeight (H' y)).PosDef ∧
        phaseCompatibilityMatrix cols.1 cols.2 = 0 ∧ (phaseRowGram cols.1 cols.2).PosDef ∧ ContDiffAt ℝ ∞ rate y) ∧
      0 < fderiv ℝ rate o (0,fderiv ℝ Ψ (x t₀) (deriv x t₀)) ∧
      (∀ K : Set Z, IsCompact K → NativeHaarSampling m rate p₀ (Ψ (x t₀)) U K) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun y => b' y i) U) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun y => Q' y i) U) ∧ ContDiffOn ℝ ∞ H' U := by
  let c := fun t => (p₀,Ψ (x t))
  let o := c t₀
  have hco : ContinuousAt c t₀ := continuousAt_const.prodMk (hΨ.continuousAt.comp hx.continuousAt)
  obtain ⟨hcont,hpos,htrace⟩ := trace
  obtain ⟨_,hR₀,hQ₀,hseed⟩ := htrace.self_of_nhds
  obtain ⟨b',Q',H',hb',hQ',hH',k,hk,hgood⟩ := exists_smooth_anchored_native_shape_spectrum j metric hm e
    (fun y : A × Z => C y.1) (fun y : A × Z => D y.1) ξ o hon
    (hshape.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (hshape.mono fun _ h => h.2.2.2)
    (b t₀) (Q t₀) (H t₀) hR₀ hQ₀ hseed
  let rate := fun y : A × Z => nativePhysicalRatio j metric e (C y.1) (D y.1) (ξ y) (b' y) (Q' y) (H' y)
  have hcc (i : Fin 2) := (hgood.self_of_nhds.1 i)
  have ht := hco.tendsto.eventually hgood
  have hn := htrace.and ht
  have hcomp := actual_ordinary_curve_ratio_deriv_eq j metric (C p₀) (D p₀) e hon hdim
    (ξ ∘ c) b (b' ∘ c) Q (Q' ∘ c) H (H' ∘ c) t₀ hb' hQ'
    (fun i => ⟨(hcont i).1,
      ContinuousAt.comp (f := c) (g := fun y : A × Z => b' y i) (hcc i).1.continuousAt hco,
      (hcont i).2,
      ContinuousAt.comp (f := c) (g := fun y : A × Z => Q' y i) (hcc i).2.continuousAt hco⟩)
    (hn.mono fun t h => ⟨h.1.1,fun i => ⟨h.1.2.1 i,h.2.2.1 i⟩,h.1.2.2.1,h.2.2.2.1⟩)
    ⟨hseed.2.2.1,by
      filter_upwards [hn] with t h
      obtain ⟨_,_,_,hΩ,hi,_,hs,hF,hp⟩ := h.1
      obtain ⟨_,_,_,_,hs',hF',hp',hΩ',_⟩ := h.2
      exact ⟨hΩ,hi,hΩ',hs,hF,hp,hs',hF',hp'⟩⟩
  have hsame : (fun t => rate (c t)) =ᶠ[𝓝 t₀]
      (fun t => nativePhysicalRatio j metric e (C p₀) (D p₀) (ξ (c t)) (b t) (Q t) (H t)) := hcomp.1
  obtain ⟨U,hU,hopen,ho⟩ := mem_nhds_iff.mp hgood
  have hr (y : A × Z) (hy : y ∈ U) : ContDiffAt ℝ ∞ rate y :=
    (hU hy).2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨b',Q',H',U,hopen,ho,hb',hQ',hH',?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨_,hb,hQ,_,hs,hF,hp,hΩ,hG,_⟩ := hU hy
    exact ⟨hb,hQ,hs,hF,hp,hΩ,hG,hr y hy⟩
  · exact native_spectral_partial_positive rate p₀ Ψ x t₀ _ hx hΨ ((hr o ho).differentiableAt (by simp)) hsame hpos
  · intro K hK
    exact native_haar_sampling_of_physical_curve m rate p₀ Ψ x t₀ _ hx hΨ ((hr o ho).of_le (by simp)) hsame hpos hopen ho hK
  · intro i y hy
    exact ((hU hy).1 i).1.contDiffWithinAt
  · intro i y hy
    exact ((hU hy).1 i).2.contDiffWithinAt
  · intro y hy
    exact (hU hy).2.2.2.1.contDiffWithinAt

omit [FiniteDimensional ℝ P] in
/-- Retain the original public conclusion by forgetting only the extra
smoothness fields of these same selected families. -/
theorem joint_native_haar_of_physical_crossing
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C : A → S →L[ℝ] N) (D : A → V →L[ℝ] S →L[ℝ] N) (p₀ : A)
    (hon : Function.Surjective (C p₀)) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] (m : Measure Z) [m.IsAddHaarMeasure]
    (ξ : A × Z → StrongDual ℝ V) (Ψ : P → Z) (x : ℝ → P) (t₀ : ℝ)
    (hx : DifferentiableAt ℝ x t₀) (hΨ : DifferentiableAt ℝ Ψ (x t₀))
    (hshape : ∀ᶠ y in 𝓝 (p₀,Ψ (x t₀)),
      ContDiffAt ℝ ∞ (fun y : A × Z => C y.1) y ∧ ContDiffAt ℝ ∞ (fun y : A × Z => D y.1) y ∧
      ContDiffAt ℝ ∞ ξ y ∧ finrank ℝ (mixedStressPencil j (C y.1) (ξ y)).ker = 2)
    (b : ℝ → Fin 2 → StrongDual ℝ V) (Q : ℝ → Fin 2 → S) (H : ℝ → Matrix ι ι ℂ)
    (trace : NativePhysicalCrossingTrace j metric e (C p₀) (D p₀) (fun t => ξ (p₀,Ψ (x t))) b Q H t₀) :
    ∃ b' : A × Z → Fin 2 → StrongDual ℝ V, ∃ Q' : A × Z → Fin 2 → S, ∃ H' : A × Z → Matrix ι ι ℂ,
    ∃ U : Set (A × Z),
      let o := (p₀,Ψ (x t₀))
      let rate := fun y : A × Z => nativePhysicalRatio j metric e (C y.1) (D y.1) (ξ y) (b' y) (Q' y) (H' y)
      IsOpen U ∧ o ∈ U ∧ b' o = b t₀ ∧ Q' o = Q t₀ ∧ H' o = H t₀ ∧
      (∀ y ∈ U, let cols := nativePhysicalPair j metric e (C y.1) (D y.1) (ξ y) (b' y) (Q' y)
        (∀ i, mixedStressPencil j (C y.1) (ξ y) (b' y i) = 0) ∧
        (∀ i, Q' y i ∈ (C y.1).ker ∧ ∀ v, mixedStressCovector j (ξ y) v (Q' y i) = 0) ∧
        (H' y).transpose = H' y ∧ H' y * cols.1 = cols.2 ∧ (phaseImaginaryWeight (H' y)).PosDef ∧
        phaseCompatibilityMatrix cols.1 cols.2 = 0 ∧ (phaseRowGram cols.1 cols.2).PosDef ∧ ContDiffAt ℝ ∞ rate y) ∧
      0 < fderiv ℝ rate o (0,fderiv ℝ Ψ (x t₀) (deriv x t₀)) ∧
      ∀ K : Set Z, IsCompact K → NativeHaarSampling m rate p₀ (Ψ (x t₀)) U K := by
  obtain ⟨b',Q',H',U,hU,ho,hb,hQ,hH,hworks,hslope,hhaar,_,_,_⟩ :=
    smooth_joint_native_haar_of_physical_crossing j metric hm e C D p₀ hon hdim m
      ξ Ψ x t₀ hx hΨ hshape b Q H trace
  exact ⟨b',Q',H',U,hU,ho,hb,hQ,hH,hworks,hslope,hhaar⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.native_haar_sampling_of_physical_curve
#print axioms CriticalEmbedding.SignedPencils.P04.ambient_spectral_direction_native_haar

#print axioms CriticalEmbedding.SignedPencils.P04.joint_native_haar_of_physical_crossing

#print axioms CriticalEmbedding.SignedPencils.P04.smooth_joint_native_haar_of_physical_crossing
