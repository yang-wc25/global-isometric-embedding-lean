import CriticalEmbedding.Coefficients.NativeMovingTaylorCore

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section TranslatedGaussianRemainder

open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
  [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω] {Kθ : Set Ω}

/-- A material derivative along the translated center inserts exactly
the vector with width component one and center component minus y. -/
private theorem material_translated_line_price
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (read : (Ω × (ℝ × Model)) × Model → B) (smooth : ContDiff ℝ ∞ read)
    (θ : Ω) (z y : Model) (s : ℝ) (j : ℕ) :
    ‖iteratedDeriv j (fun d:ℝ=>read ((θ,(d,z-d•y)),y)) s‖ ≤
      ‖iteratedFDeriv ℝ j read ((θ,(s,z-s•y)),y)‖ * (1+‖y‖)^j := by
  let base : (Ω × (ℝ × Model)) × Model := ((θ,(0,z)),y)
  let vec : (Ω × (ℝ × Model)) × Model := ((0,(1,-y)),0)
  have eq (d : ℝ) : base+d•vec=((θ,(d,z-d•y)),y) := by
    simp [base,vec,Prod.smul_mk,sub_eq_add_neg]
  have line : (fun d:ℝ=>read ((θ,(d,z-d•y)),y)) = GlobalEmbedding.Offline.lineProfile read base vec := by
    funext d
    change _ = read (base+d•vec)
    rw [eq]
  have nv : ‖vec‖ ≤ 1+‖y‖ := by
    simp only [vec,Prod.norm_mk,norm_zero,norm_one,norm_neg]
    exact max_le (max_le (by positivity) (max_le (by linarith [norm_nonneg y]) (by linarith))) (by positivity)
  rw [line,GlobalEmbedding.Offline.lineProfile_iteratedDeriv smooth base vec j (by simp) s,eq]
  apply ((iteratedFDeriv ℝ j read ((θ,(s,z-s•y)),y)).le_opNorm (fun _=>vec)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nv _) (norm_nonneg _)

/-- One integrable Gaussian bounds the width derivatives of the
original angular integral, uniformly in the translated center. -/
theorem angular_translated_line_price_fixed
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (μ : Measure ↥Kθ) [IsFiniteMeasure μ] (compact : IsCompact Kθ)
    (read : (Ω × (ℝ × Model)) × Model → Y) (smooth : ContDiff ℝ ∞ read)
    (K : Set Model) {cap lam₀ B : ℝ} (hlam : 0<lam₀) (hB : 0<B) (order : ℕ)
    (price : ∀θ∈Kθ,∀s, |s|≤cap → ∀x∈K,∀y : Model,∀j≤order,
      ‖iteratedFDeriv ℝ j read ((θ,(s,x)),y)‖ ≤ B*Real.exp (-lam₀*‖y‖^2)) :
    let P:=(1+μ.real univ)*(B*((order.factorial:ℝ)*Real.exp (1+1/(2*lam₀))))
    0<P ∧ Integrable (fun y:Model=>P*Real.exp (-(lam₀/2)*‖y‖^2)) ∧
      ∀z y : Model,∀s:ℝ,|s|≤cap → z-s•y∈K → ∀ j≤order,
        ‖iteratedDeriv j (fun d:ℝ=>∫θ:Kθ, read ((θ.val,(d,z-d•y)),y) ∂μ) s‖ ≤
          P*Real.exp (-(lam₀/2)*‖y‖^2) := by
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp compact
  let H := (order.factorial:ℝ)*Real.exp (1+1/(2*lam₀))
  intro P
  have hH : 0<H := by dsimp [H]; positivity
  have pm : 0≤μ.real univ := ENNReal.toReal_nonneg
  have hP : 0<P := mul_pos (by linarith) (mul_pos hB hH)
  refine ⟨hP,(integrable_floor_gaussian n (half_pos hlam)).const_mul P,?_⟩
  intro z y s hs hx j hj
  let g := fun q : Ω × ℝ => read ((q.1,(q.2,z-q.2•y)),y)
  have sg : ContDiff ℝ ∞ g := smooth.comp (by fun_prop)
  rw [show (fun d:ℝ=>∫θ:Kθ,read ((θ.val,(d,z-d•y)),y) ∂μ)=
    (fun d:ℝ=>∫θ:Kθ,g (θ.val,d) ∂μ) from rfl,
    compactAngle_deriv μ ((↑):Kθ→Ω) continuous_subtype_val g sg]
  let maj := B*H*Real.exp (-(lam₀/2)*‖y‖^2)
  have point (θ : ↥Kθ) : ‖iteratedDeriv j (fun d:ℝ=>g (θ.val,d)) s‖≤maj := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ j read ((θ.val,(s,z-s•y)),y)‖*(1+‖y‖)^j :=
        material_translated_line_price read smooth θ.val z y s j
      _ ≤ (B*Real.exp (-lam₀*‖y‖^2))*(1+‖y‖)^order :=
        mul_le_mul (price θ.val θ.property s hs _ hx y j hj)
          (pow_le_pow_right₀ (by simp) hj) (by positivity) (by positivity)
      _ ≤ _ := by
        have q := mul_le_mul_of_nonneg_left (absorb_gaussian_power order hlam ‖y‖ (norm_nonneg _)) hB.le
        dsimp [maj,H]
        convert q using 1 <;> ring
  have bound : ‖∫ θ:Kθ,iteratedDeriv j (fun d:ℝ=>g (θ.val,d)) s ∂μ‖ ≤ maj*μ.real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ point)
  have hm : 0≤maj := mul_nonneg (mul_nonneg hB.le hH.le) (Real.exp_pos _).le
  calc
    _ ≤ _ := bound
    _ ≤ P*Real.exp (-(lam₀/2)*‖y‖^2) := by
      change maj*μ.real univ≤(1+μ.real univ)*(B*H)*Real.exp (-(lam₀/2)*‖y‖^2)
      dsimp only [maj] at *
      nlinarith only [hm]

private theorem angular_translated_line_price
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (μ : Measure ↥Kθ) [IsFiniteMeasure μ] (compact : IsCompact Kθ)
    (read : (Ω × (ℝ × Model)) × Model → Y) (smooth : ContDiff ℝ ∞ read)
    (K : Set Model) {cap lam₀ B : ℝ} (hlam : 0<lam₀) (hB : 0<B) (order : ℕ)
    (price : ∀θ∈Kθ,∀s, |s|≤cap → ∀x∈K,∀y : Model,∀j≤order,
      ‖iteratedFDeriv ℝ j read ((θ,(s,x)),y)‖ ≤ B*Real.exp (-lam₀*‖y‖^2)) :
    ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(lam₀/2)*‖y‖^2)) ∧
      ∀z y : Model,∀s:ℝ,|s|≤cap → z-s•y∈K → ∀ j≤order,
        ‖iteratedDeriv j (fun d:ℝ=>∫θ:Kθ, read ((θ.val,(d,z-d•y)),y) ∂μ) s‖ ≤
          P*Real.exp (-(lam₀/2)*‖y‖^2) := by
  exact ⟨_,angular_translated_line_price_fixed μ compact read smooth K hlam hB order price⟩

variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

/-- The actual integral in the original angular law before the offset
integration. All three readings retain the same signed density. -/
def movingAngularSlot (a : I) (E₁ : G.Coefficients a t) (slot : (Model × Model) ⊕ Option Model)
    (z y : Model) (d : ℝ) : ℝ :=
  ∫ θ:Kθ, translatedPacketSlot (originalPositionMenu G a E₁) slot ((θ.val,(d,z-d•y)),y) ∂G.law₀

/-- The same positive width works for all three kinds of slots and
every Taylor order. At offsets touched by the growing cutoff, the
Taylor error along the actual moving center has an integrable majorant
of order d^(q+1). The coefficient bound at width zero holds also on
the complement of the cutoff. -/
theorem power_spatial_taylor_on_cutoff (ν:ℝ) (small:ν<1) (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r L₀:ℝ} (hr:0<r) (hl:0<L₀)
    (inside:closedBall c r ⊆ N.domain) :
    ∃η>0, η≤1 ∧ (∀ d, |d|≤η → ∀ x∈closedBall c r, (d,x)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0‖ ≤ P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀ y:Model,‖d^ν • y‖≤L₀ →
        ‖movingAngularSlot G a E₁ slot z y d -
          materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖
          ≤ (P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  obtain ⟨cap,hcap,one,buffer,slots⟩ := positive_original_slot_price G a E₁ (closedBall c r)
    (isCompact_closedBall _ _) inside
  obtain ⟨v,hv,_,track⟩ := positive_power_offset_collar c hr hl ν small
  refine ⟨min cap v,lt_min hcap hv,(min_le_left _ _).trans one,
    fun d hd x hx=>buffer d (hd.trans (min_le_left _ _)) x hx,?_⟩
  intro test slot q
  let read := translatedPacketSlot (originalPositionMenu G a E₁) slot
  obtain ⟨smooth,B,hB,price⟩ := slots test slot (q+1)
  have hlam : 0<E₁.floor.choose/4 := div_pos E₁.floor.choose_spec.1 (by norm_num)
  obtain ⟨P,hP,hi,paid⟩ := angular_translated_line_price G.law₀ G.compactAngle read smooth
    (closedBall c r) hlam hB (q+1) price
  rw [show E₁.floor.choose/4/2=E₁.floor.choose/8 by ring] at hi paid
  refine ⟨P,hP,hi,?_,?_⟩
  · intro z hz y j hj
    apply paid z y 0 (by simpa using hcap.le) _ j hj
    simpa using (closedBall_subset_closedBall (show r/2≤r by linarith) hz)
  intro d hd z hz y hy
  have cts : ContDiff ℝ ∞ (movingAngularSlot G a E₁ slot z y) :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val read smooth).comp
      (show ContDiff ℝ ∞ (fun s:ℝ=>((s,z-s•y),y)) by fun_prop)
  apply materialTaylor_remainder _ hd.1 (fun s _=>cts.contDiffAt.of_le (by simp)) _ ⟨hd.1.le,le_rfl⟩
  intro s hs
  exact paid z y s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans (hd.2.trans (min_le_left _ _)))
    (track d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩ z hz y hy s hs) (q+1) le_rfl

theorem original_spatial_taylor_on_cutoff (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r L₀:ℝ} (hr:0<r) (hl:0<L₀)
    (inside:closedBall c r ⊆ N.domain) :
    ∃η>0, η≤1 ∧ (∀ d, |d|≤η → ∀ x∈closedBall c r, (d,x)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0‖ ≤ P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀ y:Model,‖Real.sqrt d • y‖≤L₀ →
        ‖movingAngularSlot G a E₁ slot z y d -
          materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖
          ≤ (P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  simpa only [Real.sqrt_eq_rpow] using
    power_spatial_taylor_on_cutoff G (1/2) (by norm_num) a E₁ c hr hl inside

end TranslatedGaussianRemainder

section GrowingCutoffSlots

open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def packetCutGram (menu : GrowingPrimaryMenu J P n) (u v : Model) (ρ : ℝ)
    (q : P × Model) : ℝ :=
  (menu.mark q.1).cutSlot menu.cutoff menu.coordinate menu.grade menu.powers ρ q.2 u v

private def packetOffsetDerivative (dir:Option Model) (H:P × Model → ℝ) (q:P × Model) : ℝ :=
  match dir with
  | none => H q
  | some w => fderiv ℝ H q (0,w)

/-- Read the original finite-radius cutoff, including the derivative
of the cutoff in the mixed position and velocity term. -/
def cutTranslatedPacketSlot (menu : GrowingPrimaryMenu J P n)
    (slot : (Model × Model) ⊕ Option Model) (ρ:ℝ) : P × Model → ℝ :=
  match slot with
  | .inl uv => packetCutGram menu uv.1 uv.2 ρ
  | .inr dir => packetOffsetDerivative dir (packetCutMass menu ρ)

theorem gram_cut_mass (menu:GrowingPrimaryMenu J P n) (test:Fin n) (ρ:ℝ) :
    let w:=nativeSlotBasis n test
    let ξ:=((nativeSlotBasis n).coord test).toContinuousLinearMap
    packetCutGram (positionMassMenu menu ξ) w w ρ = packetCutMass menu ρ := by
  intro w ξ
  have one : ξ w=1 := by simp [ξ,w,Module.Basis.coord_apply]
  funext q
  let m:=menu.mark q.1
  let c:=(positionMassMark m menu.grade ξ).chartAmplitude menu.cutoff menu.coordinate (fun _=>0) menu.powers true
  change m.weight*kernel ξ (c false ρ) (c true ρ) 0 q.2 w w=_
  rw [zero_width,one,←envelope_sq]
  simp only [mul_one,←mul_assoc]
  dsimp only [c]
  rw [positionMassMark_amplitude,positionMassMark_amplitude]
  unfold packetCutMass
  dsimp only [m]

theorem packetCutGram_regular (menu:GrowingPrimaryMenu J P n) (u v:Model) (ρ:ℝ) :
    ContDiff ℝ ∞ (packetCutGram menu u v ρ) :=
  PolynomialMark.cutSlot_joint menu.mark menu.smoothMark menu.cutoff menu.smoothCutoff
    menu.coordinate menu.grade menu.powers (fun _=>ρ) contDiff_const u v

theorem cutTranslatedPacketSlot_regular (menu:GrowingPrimaryMenu J P n)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (ρ:ℝ) :
    ContDiff ℝ ∞ (cutTranslatedPacketSlot menu slot ρ) := by
  cases slot with
  | inl uv => exact packetCutGram_regular menu uv.1 uv.2 ρ
  | inr dir =>
    have mass : ContDiff ℝ ∞ (packetCutMass menu ρ) := by
      rw [← gram_cut_mass menu test ρ]
      exact packetCutGram_regular _ _ _ _
    cases dir with
    | none => exact mass
    | some w => exact (mass.fderiv_right (by simp)).clm_apply contDiff_const

theorem packetCutMass_mixed (menu:GrowingPrimaryMenu J P n) (test:Fin n) (ρ:ℝ) (p:P) (y w:Model) :
    cutTranslatedPacketSlot menu (.inr (some w)) ρ (p,y)=
      let m:=menu.mark p
      let c:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
      m.weight*envelope y^2*(inner ℝ (c false ρ y) (envelopeRow (c false ρ) y w) +
        inner ℝ (c true ρ y) (envelopeRow (c true ρ) y w)) := by
  have sm : ContDiff ℝ ∞ (packetCutMass menu ρ) := by
    rw [←gram_cut_mass menu test ρ]
    exact packetCutGram_regular _ _ _ _
  let L:=ContinuousLinearMap.inr ℝ P Model
  have dh : HasFDerivAt (fun z:Model=>(p,z)) L y := by
    have affine : (fun z:Model=>(p,z))=fun z=>(p,0)+L z:=by funext z; simp [L]
    rw [affine]
    simpa only [zero_add] using L.hasFDerivAt.const_add (p,0)
  have deriv:=((sm.differentiable (by simp) (p,y)).hasFDerivAt.comp y dh).fderiv
  change fderiv ℝ (fun z:Model=>packetCutMass menu ρ (p,z)) y=(fderiv ℝ (packetCutMass menu ρ) (p,y)).comp L at deriv
  exact (congrArg (fun R:Model→L[ℝ]ℝ=>R w) deriv).symm.trans (packetCutMass_offset menu ρ p y w)

/-- For the true finite cutoff, assembling the three Taylor readers
recovers the Hermitian tensor of the amplitude-weighted physical wave.
The mixed reader differentiates both the Gaussian and its cutoff. -/
theorem cutTranslatedPacketSlot_masked (menu:GrowingPrimaryMenu J P n) (test:Fin n)
    (ρ:ℝ) (p:P) (y:Model) (α:ℝ) (dα:Model→L[ℝ]ℝ) (u v:Model) :
    let m:=menu.mark p
    let c:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
    let d:=m.width
    m.weight*spatialAmplitudeKernel m.frequency (c false ρ) (c true ρ) d y α dα u v=
      α^2*cutTranslatedPacketSlot menu (.inl (u,v)) ρ (p,y)+
      d^3*((1/2:ℝ)*α*(dα u*cutTranslatedPacketSlot menu (.inr (some v)) ρ (p,y)+
        dα v*cutTranslatedPacketSlot menu (.inr (some u)) ρ (p,y)))+
      d^4*(dα u*dα v*cutTranslatedPacketSlot menu (.inr none) ρ (p,y)) := by
  intro m c d
  rw [packetCutMass_mixed menu test ρ p y v,packetCutMass_mixed menu test ρ p y u]
  change m.weight*spatialAmplitudeKernel m.frequency (c false ρ) (c true ρ) d y α dα u v=
    α^2*(m.weight*kernel m.frequency (c false ρ) (c true ρ) d y u v)+_+_
  simp only [spatialAmplitudeKernel,cutTranslatedPacketSlot,packetOffsetDerivative,packetCutMass,
    real_inner_self_eq_norm_sq,m,c,d]
  ring

private theorem packetCutGram_off (menu:GrowingPrimaryMenu J P n) (u v:Model)
    {ρ:ℝ} {x:P × Model} (off:ρ•x.2∉tsupport menu.cutoff) :
    packetCutGram menu u v ρ =ᶠ[𝓝 x] (fun _=>0) := by
  have c : Continuous (fun q:P×Model=>ρ•q.2) := continuous_snd.const_smul ρ
  filter_upwards [c.continuousAt.preimage_mem_nhds ((isClosed_tsupport menu.cutoff).isOpen_compl.mem_nhds off)]
    with q hq
  let m:=menu.mark q.1
  let a:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
  have «near» : ∀ᶠ y in 𝓝 q.2, ρ•y∉tsupport menu.cutoff :=
    (continuous_id.const_smul ρ).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport menu.cutoff).isOpen_compl.mem_nhds hq)
  have vanish (b:Bool) : a b ρ =ᶠ[𝓝 q.2] fun _=>0 := by
    filter_upwards [«near»] with y hy
    simp [a,PolynomialMark.chartAmplitude,image_eq_zero_of_notMem_tsupport hy]
  change m.weight * kernel m.frequency (a false ρ) (a true ρ) m.width q.2 u v=0
  simp [kernel,realRow,imagRow,envelopeRow,(vanish false).fderiv_eq (𝕜:=ℝ),
    (vanish true).fderiv_eq (𝕜:=ℝ),(vanish false).eq_of_nhds,(vanish true).eq_of_nhds]

theorem cutTranslatedPacketSlot_off (menu:GrowingPrimaryMenu J P n)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) {ρ:ℝ} {x:P×Model}
    (off:ρ•x.2∉tsupport menu.cutoff) : cutTranslatedPacketSlot menu slot ρ x=0 := by
  cases slot with
  | inl uv => exact (packetCutGram_off menu uv.1 uv.2 off).eq_of_nhds
  | inr dir =>
    have vanish : packetCutMass menu ρ =ᶠ[𝓝 x] fun _=>0 := by
      rw [← gram_cut_mass menu test ρ]
      exact packetCutGram_off _ _ _ off
    cases dir with
    | none => exact vanish.eq_of_nhds
    | some w =>
      change fderiv ℝ (packetCutMass menu ρ) x (0,w)=0
      rw [vanish.fderiv_eq]
      simp

def gaussianEscapeOrder (ν:ℝ) (k:ℕ) : ℕ := ⌈(k:ℝ)/ν⌉₊

private theorem gaussianEscapeOrder_spec {ν:ℝ} (pos:0<ν) (k:ℕ) :
    (k:ℝ)≤(gaussianEscapeOrder ν k:ℝ)*ν :=
  (div_le_iff₀ pos).mp (Nat.le_ceil _)

theorem radius_power_gain {ν d:ℝ} (pos:0<ν) (hd:d∈Ioc (0:ℝ) 1) (k:ℕ) :
    d^((gaussianEscapeOrder ν k:ℝ)*ν)≤d^k := by
  rw [← Real.rpow_natCast d k]
  exact Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (gaussianEscapeOrder_spec pos k)

private theorem cutGram_power_tail_price (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀y:Model,‖y‖<1 → menu.cutoff y=1) (u v:Model) (dir:Option Model) (q:ℕ) :
    ∃C>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖packetOffsetDerivative dir (packetCutGram menu u v (d^ν)) (p,y) -
        packetOffsetDerivative dir (menu.fullSlot u v) (p,y)‖ ≤
      d^(q+1)*(C*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  let H:=fun w:(ℝ×P)×Model=>(menu.mark w.1.2).windowDifference menu.cutoff menu.coordinate
    menu.grade menu.powers u v w.1.1 w.2
  have diff (ρ:ℝ) : (fun x:P×Model=>H ((ρ,x.1),x.2))=packetCutGram menu u v ρ-menu.fullSlot u v := by
    funext x
    have hρ (b : Bool) : (menu.mark x.1).chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true b ρ =
        fun t => relativeFactor (fun t => ((menu.mark x.1).damping t) t) t •
          menu.cutoff (ρ • t) • (menu.mark x.1).chirped menu.coordinate menu.grade menu.powers b t := by
      funext t; rfl
    have h0 (b : Bool) : (menu.mark x.1).chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true b 0 =
        fun t => relativeFactor (fun t => ((menu.mark x.1).damping t) t) t •
          (menu.mark x.1).chirped menu.coordinate menu.grade menu.powers b t := by
      funext t
      simp [PolynomialMark.chartAmplitude, flat 0 (by simp)]
    simp only [H, PolynomialMark.windowDifference, GrowingPrimaryMenu.fullSlot, packetCutGram,
      PolynomialMark.cutSlot, Pi.sub_apply, hρ, h0, mul_sub]
  obtain ⟨B,hB,_,_,reg,bound⟩ := finite_polynomial_growing_tail menu.mark menu.smoothMark menu.cutoff
    menu.compactCutoff menu.smoothCutoff flat menu.coordinate menu.grade menu.powers u v menu.parameters
    menu.compactParameters menu.positive menu.coercive 1 (gaussianEscapeOrder ν (q+1))
  let factor:=1+‖dir.getD 0‖
  have hf : 0<factor := by dsimp [factor]; positivity
  refine ⟨factor*B,mul_pos hf hB,?_⟩
  intro d hd p hp y
  let ρ:=d^ν
  have cost (j:ℕ) (hj:j≤1) : ‖iteratedFDeriv ℝ j H ((ρ,p),y)‖ ≤
      d^(q+1)*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
    have h:=bound (h:=d) (ν:=ν) hd hν.le p hp y j hj
    change ‖iteratedFDeriv ℝ j H ((ρ,p),y)‖ ≤ d^((gaussianEscapeOrder ν (q+1):ℝ)*ν)*_ at h
    exact h.trans (mul_le_mul_of_nonneg_right (radius_power_gain hν hd _) (by positivity))
  have regH : DifferentiableAt ℝ H ((ρ,p),y) := (reg ρ p hp y).differentiableAt (by simp)
  cases dir with
  | none =>
    have e:=congrFun (diff ρ) (p,y)
    have b:=cost 0 (by omega)
    rw [norm_iteratedFDeriv_zero,e] at b
    simpa [factor,packetOffsetDerivative] using b
  | some w =>
    let V:=((0:P×Model→L[ℝ]ℝ).prod (ContinuousLinearMap.fst ℝ P Model)).prod
      (ContinuousLinearMap.snd ℝ P Model)
    have has : HasFDerivAt (fun z:P×Model=>((ρ,z.1),z.2)) V (p,y) :=
      ((hasFDerivAt_const ρ _).prodMk (ContinuousLinearMap.fst ℝ P Model).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ P Model).hasFDerivAt
    have hcomp := regH.hasFDerivAt.comp (p,y) has
    have dcut := ((packetCutGram_regular menu u v ρ).differentiable (by simp) (p,y)).hasFDerivAt
    have dfull := ((menu.fullSlot_smooth u v).differentiable (by simp) (p,y)).hasFDerivAt
    have df : fderiv ℝ (packetCutGram menu u v ρ-menu.fullSlot u v) (p,y) =
        (fderiv ℝ H ((ρ,p),y)).comp V := by
      rw [← diff ρ]
      exact hcomp.fderiv
    rw [(dcut.sub dfull).fderiv] at df
    have e:=congrArg (fun L:P×Model→L[ℝ]ℝ=>L (0,w)) df
    change fderiv ℝ (packetCutGram menu u v ρ) (p,y) (0,w)-fderiv ℝ (menu.fullSlot u v) (p,y) (0,w)=
      fderiv ℝ H ((ρ,p),y) ((0,0),w) at e
    change ‖fderiv ℝ (packetCutGram menu u v ρ) (p,y) (0,w)-fderiv ℝ (menu.fullSlot u v) (p,y) (0,w)‖≤_
    rw [e]
    have b:=cost 1 le_rfl
    rw [norm_iteratedFDeriv_one] at b
    have nv : ‖(((0:ℝ),(0:P)),w)‖ ≤ 1+‖w‖ := by simp [Prod.norm_def]
    apply ((fderiv ℝ H ((ρ,p),y)).le_opNorm (((0:ℝ),(0:P)),w)).trans
    have hd0 : 0 < d := hd.1
    have m:=mul_le_mul b nv (norm_nonneg _) (by positivity)
    dsimp [factor] at *
    convert m using 1 <;> ring

/-- The error of introducing the growing cutoff is super-algebraic
for each original row and for the actual offset derivative of the
position mass. Its Gaussian is uniform throughout the paid menu. -/
theorem powerCutTranslatedPacketSlot_tail (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀ y:Model,‖y‖<1 → menu.cutoff y=1) (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ) :
    ∃C>0, ∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖cutTranslatedPacketSlot menu slot (d^ν) (p,y)-translatedPacketSlot menu slot (p,y)‖ ≤
        d^(q+1)*(C*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  cases slot with
  | inl uv => exact cutGram_power_tail_price ν hν menu flat uv.1 uv.2 none q
  | inr dir =>
    let w:=nativeSlotBasis n test
    let ξ:=((nativeSlotBasis n).coord test).toContinuousLinearMap
    let B:=positionMassMenu menu ξ
    have one : ξ w=1 := by simp [ξ,w,Module.Basis.coord_apply]
    have mf : B.fullSlot w w=positionMassDensity menu := mass_slot menu ξ w one
    change ∃C>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖packetOffsetDerivative dir (packetCutMass menu (d^ν)) (p,y)-
        positionMassRead menu dir (p,y)‖≤_
    have eq : positionMassRead menu dir=packetOffsetDerivative dir (positionMassDensity menu) := by cases dir <;> rfl
    simp_rw [eq,← gram_cut_mass menu test,←mf]
    exact cutGram_power_tail_price ν hν B flat w w dir q

theorem cutTranslatedPacketSlot_tail (menu:GrowingPrimaryMenu J P n)
    (flat:∀ y:Model,‖y‖<1 → menu.cutoff y=1) (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ) :
    ∃C>0, ∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖cutTranslatedPacketSlot menu slot (Real.sqrt d) (p,y)-translatedPacketSlot menu slot (p,y)‖ ≤
        d^(q+1)*(C*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  simpa only [Real.sqrt_eq_rpow] using
    powerCutTranslatedPacketSlot_tail (1/2) (by norm_num) menu flat test slot q

end GrowingCutoffSlots

section FullOffsetRemainder

open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric
open scoped NNReal ENNReal

theorem escaping_power_gaussian (ν:ℝ) (pos:0<ν) (k:ℕ) {lam₀:ℝ} (hlam:0<lam₀)
    {d:ℝ} (hd:d∈Ioc (0:ℝ) 1) (y:Model) (outer:1≤‖d^ν • y‖) :
    Real.exp (-lam₀*‖y‖^2) ≤ d^k *
      (((gaussianEscapeOrder ν k).factorial:ℝ)*Real.exp (1+1/(2*lam₀))*Real.exp (-(lam₀/2)*‖y‖^2)) := by
  let m:=gaussianEscapeOrder ν k
  have hs : 1≤d^ν*‖y‖:=by
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hd.1 ν)] using outer
  have p:=one_le_pow₀ (n:=m) hs
  rw [mul_pow,←Real.rpow_natCast (d^ν) m,←Real.rpow_mul hd.1.le,mul_comm ν (m:ℝ)] at p
  have gain:=radius_power_gain pos hd k
  have hon : 1≤d^k*‖y‖^m:=p.trans (mul_le_mul_of_nonneg_right gain (by positivity))
  have hp : ‖y‖^m≤(1+‖y‖)^m:=pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  calc
    _ ≤ (d^k*‖y‖^m)*Real.exp (-lam₀*‖y‖^2):=le_mul_of_one_le_left (Real.exp_pos _).le hon
    _ ≤ d^k*((1+‖y‖)^m*Real.exp (-lam₀*‖y‖^2)):=by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (pow_nonneg hd.1.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (absorb_gaussian_power _ hlam _ (norm_nonneg _)) (pow_nonneg hd.1.le _)

theorem original_taylor_polynomial_bound {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f:ℝ→Y) (q:ℕ) {d B:ℝ} (hd:d∈Icc (0:ℝ) 1) (hb:0≤B)
    (coeff:∀ j≤q, ‖iteratedDeriv j f 0‖≤B) :
    ‖materialTaylorPolynomial q f d‖ ≤ (q+1:ℕ)*B := by
  unfold materialTaylorPolynomial
  have hd0 : 0 ≤ d := hd.1
  calc
    _ ≤ ∑ j∈Finset.range (q+1), ‖(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j f 0‖ := norm_sum_le _ _
    _ ≤ ∑ _j∈Finset.range (q+1), B := by
      apply Finset.sum_le_sum
      intro j hj
      have h1 : (1:ℝ)≤(j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
      have gain : d^j*(j.factorial:ℝ)⁻¹≤1 :=
        (mul_le_mul (pow_le_one₀ hd.1 hd.2) (inv_le_one_of_one_le₀ h1) (by positivity) zero_le_one).trans_eq (mul_one 1)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤d^j*(j.factorial:ℝ)⁻¹)]
      exact (mul_le_mul gain (coeff _ (by have := Finset.mem_range.mp hj; omega))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

variable {Ω L I : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [Fintype I] [Fintype L] {Kθ : Set Ω}
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M→CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

def movingCutAngularSlot (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (d ρ:ℝ) (z y:Model) : ℝ :=
  ∫θ:Kθ,cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ρ ((θ.val,(d,z-d•y)),y) ∂G.law₀

private theorem angular_power_cut_difference (ν:ℝ) (hν:0<ν) (a:I) (E₁:G.Coefficients a t) (K:Set Model)
    (compact:IsCompact K) (inside:K⊆N.domain) :
    ∃u>0,u≤1 ∧ ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
    ∃B>0,∀d∈Ioc (0:ℝ) u,∀z y:Model,z-d•y∈K →
      ‖movingCutAngularSlot G a E₁ slot d (d^ν) z y-movingAngularSlot G a E₁ slot z y d‖ ≤
      d^(q+1)*(B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2)) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  obtain ⟨u,hu,one,_,floor⟩ := positive_original_material_tube G a E₁ K compact inside
  let menu := GaussianSourcePlan.angularMenu (G.menu a) E₁.raw E₁.smooth E₁.density E₁.smoothDensity
    (Kθ ×ˢ (Icc (-u) u ×ˢ K)) (G.compactAngle.prod (isCompact_Icc.prod compact))
    (E₁.floor.choose/2) (half_pos E₁.floor.choose_spec.1) (by
      rintro ⟨θ,d,x⟩ ⟨hθ,hd,hx⟩ y
      exact floor θ hθ d (abs_le.mpr hd) x hx y)
  refine ⟨u,hu,one,?_⟩
  intro test slot q
  have old : translatedPacketSlot (originalPositionMenu G a E₁) slot=translatedPacketSlot menu slot := by
    cases slot <;> rfl
  have cut (ρ:ℝ) : cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ρ=cutTranslatedPacketSlot menu slot ρ := by
    cases slot <;> rfl
  obtain ⟨B,positive,bd⟩ := powerCutTranslatedPacketSlot_tail ν hν menu (G.menu a).plateau test slot q
  let mass:=G.law₀.real univ
  have hm : 0≤mass := ENNReal.toReal_nonneg
  refine ⟨(1+mass)*B,mul_pos (by linarith) positive,?_⟩
  intro d hd z y hx
  let x:=z-d•y
  let get:=fun θ:Kθ=>((θ.val,(d,x)),y)
  have getCont : Continuous get := (continuous_subtype_val.prodMk continuous_const).prodMk continuous_const
  have reg : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price menu (G.menu a).plateau test dir 0).1
  have h1 : Integrable (fun θ : Kθ => cutTranslatedPacketSlot menu slot (d^ν) (get θ)) G.law₀ :=
    Continuous.integrable_of_hasCompactSupport
      ((cutTranslatedPacketSlot_regular menu test slot (d^ν)).continuous.comp getCont)
      (isClosed_tsupport _).isCompact
  have h2 : Integrable (fun θ : Kθ => translatedPacketSlot menu slot (get θ)) G.law₀ :=
    Continuous.integrable_of_hasCompactSupport
      (reg.continuous.comp getCont) (isClosed_tsupport _).isCompact
  unfold movingCutAngularSlot movingAngularSlot
  rw [cut,old,← integral_sub h1 h2]
  have p (θ:Kθ) := bd d ⟨hd.1,hd.2.trans one⟩ (θ.val,(d,x))
    ⟨θ.property,⟨by linarith [hd.1],hd.2⟩,hx⟩ y
  have e : menu.dampingFloor/2=E₁.floor.choose/4 := by change E₁.floor.choose/2/2=_; ring
  have b := norm_integral_le_of_norm_le_const (μ:=G.law₀) (ae_of_all _ p)
  rw [e] at b
  apply b.trans
  change _*mass≤_
  have hd0 : 0 < d := hd.1
  have nonneg : 0≤ d^(q+1)*B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2) := by positivity
  nlinarith only [nonneg]

/-- On the full offset space, the moving finite-width physical reading
differs from its width-zero Taylor polynomial by a power times one
integrable Gaussian. Outside the true compact offset support the cut
reading vanishes. In particular no damping hypothesis is imposed on
the raw material at centers outside the collar. -/
theorem power_spatial_full_offset_remainder (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d, |d|≤η → ∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutAngularSlot G a E₁ slot d ((d^ν)) z y-
        materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) := by
  obtain ⟨L0,out⟩ := (G.menu a).compactCutoff.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  let L₀:=1+|L0|
  have hL : 1≤L₀ := by dsimp [L₀]; linarith [abs_nonneg L0]
  have hLp : 0<L₀ := zero_lt_one.trans_le hL
  obtain ⟨v,hv,one,buffer,priced⟩:=power_spatial_taylor_on_cutoff G ν small a E₁ c hr hLp inside
  obtain ⟨t₀,ht,_,track⟩:=positive_power_offset_collar c hr hLp ν small
  obtain ⟨u,hu,u1,cut⟩:=angular_power_cut_difference G ν hν a E₁ (closedBall c r) (isCompact_closedBall _ _) inside
  let η:=min v (min u t₀)
  have lowV : η≤v:=min_le_left _ _
  have lowU : η≤u:=(min_le_right _ _).trans (min_le_left _ _)
  have lowT : η≤t₀:=(min_le_right _ _).trans (min_le_right _ _)
  have ηone:=lowV.trans one
  refine ⟨η,lt_min hv (lt_min hu ht),ηone,fun d hd z hz=>buffer d (hd.trans lowV) z hz,?_⟩
  intro test slot q
  obtain ⟨P,hP,_,coeff,inner⟩:=priced test slot q
  obtain ⟨B,hB,cutPrice⟩:=cut test slot q
  let lam₀:=E₁.floor.choose/8
  have hlam : 0<lam₀:=div_pos E₁.floor.choose_spec.1 (by norm_num)
  let H:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*lam₀))
  have hH : 0<H:= by dsimp [H]; positivity
  let W:=((q+1:ℕ):ℝ)*P*H
  have hW : 0≤W:= by dsimp [W]; positivity
  let C:=B+P+W
  have hC : 0<C:=by dsimp [C]; linarith
  have half : E₁.floor.choose/16=lam₀/2 := by dsimp [lam₀]; ring
  refine ⟨C,hC,(integrable_floor_gaussian n (div_pos E₁.floor.choose_spec.1 (by norm_num : 0<(16:ℝ)))).const_mul C,?_⟩
  intro d hd z hz y
  let g:=Real.exp (-(lam₀/2)*‖y‖^2)
  have leG (b:ℝ) (hb:lam₀/2≤b) : Real.exp (-b*‖y‖^2)≤g := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _)
  have gpos : 0≤g := (Real.exp_pos _).le
  rw [half]
  by_cases hit : ‖(d^ν) • y‖≤L₀
  · have d1 : d∈Ioc (0:ℝ) v := ⟨hd.1,hd.2.trans lowV⟩
    have d2 : d∈Ioc (0:ℝ) u := ⟨hd.1,hd.2.trans lowU⟩
    have hx:=track d ⟨hd.1,hd.2.trans lowT⟩ z hz y hit d ⟨hd.1.le,le_rfl⟩
    have hcut:=cutPrice d d2 z y hx
    have hrec:=inner d d1 z hz y hit
    let pow:=d^(q+1)
    have hp : 0≤pow:=pow_nonneg hd.1.le _
    have cutFee : ‖movingCutAngularSlot G a E₁ slot d ((d^ν)) z y-movingAngularSlot G a E₁ slot z y d‖≤pow*(B*g) :=
      hcut.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (leG _ (by dsimp [lam₀]; linarith [E₁.floor.choose_spec.1])) hB.le) hp)
    have fpos : (1:ℝ)≤(q.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos q
    have innerFee : ‖movingAngularSlot G a E₁ slot z y d-materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖≤pow*(P*g) := by
      apply hrec.trans
      calc
        _ ≤ (P*Real.exp (-lam₀*‖y‖^2))*pow := div_le_self (by positivity) fpos
        _ ≤ (P*g)*pow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (leG lam₀ (by linarith)) hP.le) hp
        _ = _ := mul_comm _ _
    have triangle := dist_triangle (movingCutAngularSlot G a E₁ slot d ((d^ν)) z y)
      (movingAngularSlot G a E₁ slot z y d) (materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d)
    simp only [dist_eq_norm] at triangle
    apply triangle.trans
    apply (add_le_add cutFee innerFee).trans
    change pow*(B*g)+pow*(P*g)≤pow*(C*g)
    have fee : B+P≤C := by dsimp [C]; linarith
    calc
      _ = pow*((B+P)*g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee gpos) hp
  · have esc : L₀<‖(d^ν) • y‖:=lt_of_not_ge hit
    have off : (d^ν) • y∉tsupport (G.menu a).cutoff := by
      intro h
      have b:=out _ h
      change ‖(d^ν) • y‖≤L0 at b
      dsimp [L₀] at esc
      linarith [le_abs_self L0]
    have zero : movingCutAngularSlot G a E₁ slot d ((d^ν)) z y=0 := by
      unfold movingCutAngularSlot
      rw [show (fun θ:Kθ=>cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ((d^ν))
        ((θ.val,(d,z-d•y)),y))=fun _=>0 by funext θ; exact cutTranslatedPacketSlot_off _ test slot off]
      simp
    rw [zero,zero_sub,norm_neg]
    have poly:=original_taylor_polynomial_bound (movingAngularSlot G a E₁ slot z y) q
      ⟨hd.1.le,hd.2.trans ηone⟩ (mul_nonneg hP.le (Real.exp_pos _).le)
      (fun j hj=>coeff z hz y j (by omega))
    apply poly.trans
    have tail:=escaping_power_gaussian ν hν (q+1) hlam ⟨hd.1,hd.2.trans ηone⟩ y (hL.trans esc.le)
    have e:=mul_le_mul_of_nonneg_left tail (show 0≤((q+1:ℕ):ℝ)*P by positivity)
    change _ ≤ d^(q+1)*(C*g)
    calc
      _ ≤ d^(q+1)*(W*g) := by dsimp [W,H,g]; convert e using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show W≤C by dsimp [C]; linarith) gpos) (pow_nonneg hd.1.le _)

theorem original_spatial_full_offset_remainder (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d, |d|≤η → ∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutAngularSlot G a E₁ slot d (Real.sqrt d) z y-
        materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) := by
  simpa only [Real.sqrt_eq_rpow] using
    power_spatial_full_offset_remainder G (1/2) (by norm_num) (by norm_num) a E₁ c hr inside

private theorem movingAngularSlot_derivative_continuous (a:I) (E₁:G.Coefficients a t)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (z:Model) (j:ℕ) :
    Continuous (fun y:Model=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  have regular : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr v => exact (positionMassRead_price menu (G.menu a).plateau test v 0).1
  let H:=fun w:ℝ×Model=>movingAngularSlot G a E₁ slot z w.2 w.1
  have sf : ContDiff ℝ ∞ H :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _ regular).comp
      (show ContDiff ℝ ∞ (fun w:ℝ×Model=>((w.1,z-w.1•w.2),w.2)) by fun_prop)
  let v:ℝ×Model:=(1,0)
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin j=>ℝ×Model) ℝ (fun _=>v)
  have eq (y:Model) : iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0 = ev (iteratedFDeriv ℝ j H (0,y)) := by
    have path : movingAngularSlot G a E₁ slot z y=GlobalEmbedding.Offline.lineProfile H (0,y) v := by
      funext s
      change _=H ((0,y)+s•v)
      simp [H,v,Prod.smul_mk]
    rw [path,GlobalEmbedding.Offline.lineProfile_iteratedDeriv sf _ _ _ (by simp) 0]
    simp [ev]
  simp_rw [eq]
  exact ev.continuous.comp (((sf.iteratedFDeriv_right (m:=∞) (i:=j) (by simp)).continuous).comp
    (continuous_const.prodMk continuous_id))

/-- The positive-width continuum spatial integral and every signed
Taylor coefficient use the same original angle law and Lebesgue
offset measure. The single error price works throughout the material
half-ball and before choice of the positive width. -/
theorem power_integrated_spatial_remainder (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),
        Integrable (movingCutAngularSlot G a E₁ slot d ((d^ν)) z) ∧
        (∀j≤q,Integrable (fun y:Model=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)) ∧
        ‖(∫y:Model,movingCutAngularSlot G a E₁ slot d ((d^ν)) z y)-
          ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)‖ ≤ B*d^(q+1) := by
  classical
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  obtain ⟨η,hη,one,buffer,program⟩:=power_spatial_full_offset_remainder G ν hν small a E₁ c hr inside
  obtain ⟨_,_,_,_,baseJet⟩:=power_spatial_taylor_on_cutoff G ν small a E₁ c hr (by norm_num : 0<(1:ℝ)) inside
  refine ⟨η,hη,one,buffer,?_⟩
  intro test slot q
  obtain ⟨C,hC,intg,err⟩:=program test slot q
  obtain ⟨P,_,intp,jets,_⟩:=baseJet test slot q
  let g:=fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)
  let fee:=∫y:Model,g y
  have positive : 0≤fee:=integral_nonneg (fun y=>mul_nonneg hC.le (Real.exp_pos _).le)
  refine ⟨1+fee,by linarith,?_⟩
  intro d hd z hz
  let slotAt:=movingCutAngularSlot G a E₁ slot d ((d^ν)) z
  let coeff:=fun j (y:Model)=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0
  let poly:=fun y:Model=>materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d
  have coefInt (j) (hj:j≤q) : Integrable (coeff j) :=
    intp.mono' (movingAngularSlot_derivative_continuous G a E₁ test slot z j).aestronglyMeasurable
      (.of_forall fun y=>jets z hz y j (by omega))
  have terms (j) (hj:j∈Finset.range (q+1)) :
      Integrable (fun y=> (d^j*(j.factorial:ℝ)⁻¹) • coeff j y) :=
    (coefInt j (by have := Finset.mem_range.mp hj; omega)).smul (d^j*(j.factorial:ℝ)⁻¹)
  have ip : Integrable poly := integrable_finsetSum _ terms
  let cut:=cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ((d^ν))
  have cts : Continuous slotAt :=
    ((angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val cut
      (cutTranslatedPacketSlot_regular _ test slot _)).continuous).comp
      (show Continuous (fun y:Model=>((d,z-d•y),y)) by fun_prop)
  have errInt : Integrable (fun y=>slotAt y-poly y) :=
    (intg.const_mul (d^(q+1))).mono' (cts.aestronglyMeasurable.sub ip.aestronglyMeasurable)
      (.of_forall (err d hd z hz))
  have icut : Integrable slotAt := by
    convert errInt.add ip using 1
    funext y
    exact (sub_add_cancel (slotAt y) (poly y)).symm
  have integralPoly : (∫y,poly y)=∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*(∫y,coeff j y)) := by
    change (∫y,∑j∈Finset.range (q+1),(d^j*(j.factorial:ℝ)⁻¹) • coeff j y)=_
    rw [integral_finsetSum _ terms]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_smul, smul_eq_mul, mul_assoc]
  refine ⟨icut,coefInt,?_⟩
  change ‖(∫y,slotAt y)-_‖≤_
  rw [←integralPoly,←integral_sub icut ip]
  calc
    _ ≤ ∫y,‖slotAt y-poly y‖:=norm_integral_le_integral_norm _
    _ ≤ ∫y,d^(q+1)*g y:=integral_mono errInt.norm (intg.const_mul _) (err d hd z hz)
    _ = d^(q+1)*fee:=integral_const_mul _ _
    _ ≤ (1+fee)*d^(q+1):=by nlinarith only [pow_nonneg hd.1.le (q+1)]

theorem original_integrated_spatial_remainder (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),
        Integrable (movingCutAngularSlot G a E₁ slot d (Real.sqrt d) z) ∧
        (∀j≤q,Integrable (fun y:Model=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)) ∧
        ‖(∫y:Model,movingCutAngularSlot G a E₁ slot d (Real.sqrt d) z y)-
          ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)‖ ≤ B*d^(q+1) := by
  simpa only [Real.sqrt_eq_rpow] using
    power_integrated_spatial_remainder G (1/2) (by norm_num) (by norm_num) a E₁ c hr inside

end FullOffsetRemainder
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
