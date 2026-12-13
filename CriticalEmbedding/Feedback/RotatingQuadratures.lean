import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Endpoint.NativeOriginalCubature
import CriticalEmbedding.Endpoint.RegisteredReturnCovectors

/-! Rotate a pair of material quadratures at the actual integer frequency. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Row" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}
open Correction.IntegerCarriers
open scoped Classical
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 13000

open CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets

private abbrev registeredShapeAssemblyNorm (j : S ≃ₗ[ℝ] SymmetricSquare X) (q : ℕ) : ℝ :=
  @Norm.norm _ (ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ)
    (E := Fin q → X →L[ℝ] X →L[ℝ] ℝ) (F := S →L[ℝ] E q))
    (Coefficients.ReachedShape.assembleShapeRows q j)

def registeredHarmonicSynthesis (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (μ : ℝ) (G : X → Y)
    (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
    (C : X → X) (R : X → StrongDual ℝ S) (x : X) : Y :=
  let B := physicalMaterialShapeRow j μ G frame strength
  freeGramRightInverse (fderiv ℝ G x) (μ • C x) +
    frame x (strength x ((InnerProductSpace.toDual ℝ (E q)).symm
      ((R x).comp (metricRowRightInverse met (B x)))))

private theorem registeredEnvelopeNarrow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {N : ℕ} {b w : Pos} {Ω Z : Set X} {C : ℝ}
    (le : (w : ℝ) ≤ b) (jet : ForcingJet N b Ω Z f C) :
    ForcingJet N w Ω Z f C := by
  simpa only [max_eq_left ((div_le_one b.property).2 le),one_pow,one_mul] using
    jet.change_width (v := w) (le_refl N) (Subset.refl Ω) (Subset.refl Z)

private theorem registeredEnvelopeApply
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {N : ℕ} {w : Pos}
    {Ω Z : Set X} (op : IsOpen Ω) (sub : Z ⊆ Ω)
    {T : X → A →L[ℝ] B} {u : X → A} {p q : ℝ}
    (hT : ForcingJet N w Ω Z T p) (hu : ForcingJet N w Ω Z u q) :
    ForcingJet N w Ω Z (fun x ↦ T x (u x)) ((2:ℝ)^N*p*q) :=
  ForcingJet.bilinear op sub (ContinuousLinearMap.id ℝ (A →L[ℝ] B))
    ContinuousLinearMap.norm_id_le hT hu

private theorem registeredEnvelopeRestrict
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {N : ℕ} {w : Pos}
    {Ω Z : Set X} (op : IsOpen Ω) (sub : Z ⊆ Ω)
    {r : X → StrongDual ℝ A} {P : X → A →L[ℝ] A} {p q : ℝ}
    (hr : ForcingJet N w Ω Z r p) (hP : ForcingJet N w Ω Z P q) :
    ForcingJet N w Ω Z (fun x ↦ (r x).comp (P x)) ((2:ℝ)^N*p*q) :=
  ForcingJet.bilinear op sub (ContinuousLinearMap.compL ℝ A A ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ A A ℝ) hr hP

theorem exists_registered_harmonic_synthesis_price
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (g : ℕ) (cG G₀ B₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hB : 0 ≤ B₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧
    ∀ (μ : ℝ) (G : X → Y)
      (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
      (Ω Z : Set X) (b : Pos), (b:ℝ) ≤ 1 → IsOpen Ω → Z ⊆ Ω →
      PhysicalSourceRowGeometry j μ G frame strength Ω Z b b (g+1) cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ Z, ‖physicalMaterialShapeRow j μ G frame strength x‖ ≤ B₀) →
      ∀ (w : Pos) (L R : ℝ) (cut : X → X) (errVal : X → StrongDual ℝ S), (w:ℝ) ≤ b →
        ForcingJet (g+1) w Ω Z cut L → ForcingJet (g+1) w Ω Z errVal R →
        ForcingJet (g+1) w Ω Z (registeredHarmonicSynthesis j met μ G frame strength cut errVal)
          (A * (|μ| * L) + D₀ * R) := by
  let N := g+1
  let a := (2:ℝ)^N
  let tangent := a*G₀*slowInverseMajorant cG⁻¹ (a*G₀^2) N
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : 0 ≤ tangent := mul_nonneg (mul_nonneg ha hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (mul_nonneg ha (sq_nonneg _)) N)
  obtain ⟨s,hs,normal⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet
    (k := q) j N B₀ R₀ R_B F₀ E₀ hB hR hright hF hE
  let Mrow := B₀ + registeredShapeAssemblyNorm j q * R₀
  obtain ⟨p,hp,projection⟩ := exists_metricKernelProjection_field_jet_price
    (n := n) (W := E q) met positive R_B Mrow N
  let I := ContinuousLinearMap.id ℝ S
  refine ⟨a*tangent,a*s*(a*(‖I‖+p)),mul_nonneg ha ht,
    mul_nonneg (mul_nonneg ha hs) (mul_nonneg ha (add_nonneg (norm_nonneg _) hp)),?_⟩
  intro μ G frame strength Ω Z b hb op inside geo zero
  let B := physicalMaterialShapeRow j μ G frame strength
  let riesz := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let sectionR := fun x ↦ metricRowRightInverse riesz (B x)
  have right (x : X) (hx : x ∈ Ω) : RightInverse (sectionR x) (B x) :=
    metricRowRightInverse_rightInverse riesz (fun _ h ↦ real_inner_self_pos.mpr h) (B x) (geo.onto x hx)
  have row : ForcingJet N b Ω Z B Mrow := primary_material_row_jet j geo op inside hb hR hB zero
  have proj := projection b Ω Z B op inside geo.onto geo.rowSmooth
    (fun k _ hk ↦ row.budget.2.2 k hk)
    (fun x hx ↦ ⟨sectionR x,ContinuousLinearMap.ext (right x (inside hx)),geo.inverse x hx⟩)
  have complement := ForcingJet.sub op inside (ForcingJet.const I) proj
  obtain ⟨_,_,transfer⟩ := exists_metricRowRightInverse_transfer_price (W := E q) met positive
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := geo.smooth.fderiv_of_isOpen op (by simp)
  obtain ⟨sr,paid⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) Ω Z op inside reg geo.immersion N b cG G₀ b.property hcG hg geo.gram
    (fun k hk x hx ↦ by rw [norm_iteratedFDeriv_fderiv]; exact geo.position k hk x hx)
  have lift : ForcingJet N b Ω Z (fun x ↦ freeGramRightInverse (fderiv ℝ G x)) tangent :=
    ⟨sr,sr.of_le (by simp),ht,paid⟩
  have synth := normal b hb μ cG G₀ G frame strength Ω Z op inside geo zero
  intro w L R cut errVal narrow cov err
  let cost := a*tangent*(|μ| * L) + a*s*(a*(‖I‖+p))*R
  have tang := registeredEnvelopeApply op inside (registeredEnvelopeNarrow narrow lift)
    (ForcingJet.scale op inside μ cov)
  have reduced := registeredEnvelopeRestrict op inside err (registeredEnvelopeNarrow narrow complement)
  have corrected := registeredEnvelopeApply op inside (registeredEnvelopeNarrow narrow synth) reduced
  have total := ForcingJet.add op inside tang corrected
  have jet : ForcingJet N w Ω Z (registeredHarmonicSynthesis j met μ G frame strength cut errVal) cost := by
    have fee : a*tangent*(|μ| *L) + a*s*(a*R*(‖I‖+p)) ≤ cost := by
      dsimp only [cost]
      exact le_of_eq (by ring)
    apply ForcingJet.congr op inside (total.increase fee)
    intro x hx
    change freeGramRightInverse (fderiv ℝ G x) (μ • cut x) +
      frame x (strength x ((InnerProductSpace.toDual ℝ (E q)).symm
        ((errVal x).comp (metricRowRightInverse met (B x))))) = _
    rw [(transfer (B x) (sectionR x) (right x hx)).2.1] <;> rfl
  exact jet

private theorem registeredEnvelopeLog (m : Row) (φ : κ → X → ℝ) («λ₀» : κ → ℝ) (w : ℝ)
    (hw : 0 < w) (fast : ∀ l ∈ m.support, w ≤ «λ₀» l) (y : X)
    (reg : ∀ l ∈ m.support, ContDiffAt ℝ ∞ (φ l) y) :
    let a := materialIntegerPhase m φ «λ₀»
    DifferentiableAt ℝ a y ∧ ∀ u, (a y)⁻¹*fderiv ℝ a y u =
      Complex.I*((forcingWordFrequency m φ «λ₀» w y u:ℝ):ℂ)/(w:ℂ) := by
  intro a
  let angle := fun z ↦ ∑ l ∈ m.support, (m l : ℝ)*φ l z/«λ₀» l
  have same : a = fun z ↦ Complex.exp (Complex.I*(angle z:ℂ)) :=
    Correction.IntegerCarriers.integer_carrier_product_eq_exp m φ «λ₀»
  have ca : ContDiffAt ℝ ∞ angle y := by
    apply ContDiffAt.sum
    intro l hl
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.mul (reg l hl)).mul contDiffAt_const
  have da := ca.differentiableAt (by simp)
  have comp : DifferentiableAt ℝ (fun z ↦ (angle z:ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y da
  refine ⟨by rw [same]; exact ((differentiableAt_const Complex.I).mul comp).cexp,?_⟩
  intro u
  have cov := (Correction.IntegerCarriers.normalized_carrier_fderiv_and_jet_bound m φ «λ₀» hw fast 0 y
    (fun l hl ↦ (reg l hl).of_le (by simp))).1
  have read := congrArg (fun L : X →L[ℝ] ℂ ↦ L u) cov
  change (-Complex.I*(w:ℂ)*(Complex.exp (Complex.I*(angle y:ℂ)))⁻¹)*
      (fderiv ℝ (fun z ↦ Complex.exp (Complex.I*(angle z:ℂ))) y u) =
      ((forcingWordFrequency m φ «λ₀» w y u:ℝ):ℂ) at read
  have original : (-Complex.I*(w:ℂ)*(a y)⁻¹)*fderiv ℝ a y u =
      ((forcingWordFrequency m φ «λ₀» w y u:ℝ):ℂ) := by rw [same]; exact read
  apply (eq_div_iff (by exact_mod_cast hw.ne' : (w:ℂ) ≠ 0)).2
  calc
    _ = (Complex.I*(-Complex.I))*((w:ℂ)*(a y)⁻¹*fderiv ℝ a y u) := by
      rw [mul_neg,Complex.I_mul_I,neg_neg,one_mul]; ring
    _ = Complex.I*((-Complex.I*(w:ℂ)*(a y)⁻¹)*fderiv ℝ a y u) := by ring
    _ = _ := by rw [original]

private theorem registeredEnvelopeParts (m : Row) (φ : κ → X → ℝ) (wave : κ → ℝ) (w : ℝ)
    (hw : 0 < w) (fast : ∀ l ∈ m.support, w ≤ wave l) (x : X)
    (reg : ∀ l ∈ m.support, ContDiffAt ℝ ∞ (φ l) x) :
    let u := materialIntegerPhase m φ wave
    let ξ := w⁻¹ • forcingWordFrequency m φ wave w
    let a := fun z ↦ (u z).re
    let b := fun z ↦ (u z).im
    HasFDerivAt a ((-b x) • ξ x) x ∧ HasFDerivAt b (a x • ξ x) x := by
  intro u ξ a b
  obtain ⟨du,log⟩ := registeredEnvelopeLog m φ wave w hw fast x reg
  have nz : u x ≠ 0 := by
    have same : u = fun z ↦ Complex.exp (Complex.I *
        ((∑ l ∈ m.support, (m l:ℝ)*φ l z/wave l : ℝ):ℂ)) :=
      Correction.IntegerCarriers.integer_carrier_product_eq_exp m φ wave
    rw [same]
    exact Complex.exp_ne_zero _
  have read (v : X) : fderiv ℝ u x v = u x * (Complex.I * ((ξ x v : ℝ) : ℂ)) := by
    have eq := congrArg (fun t : ℂ ↦ u x * t) (log v)
    change u x * ((u x)⁻¹ * fderiv ℝ u x v) =
      u x * (Complex.I * ((forcingWordFrequency m φ wave w x v : ℝ) : ℂ) / (w:ℂ)) at eq
    rw [←mul_assoc,mul_inv_cancel₀ nz,one_mul] at eq
    rw [eq]
    simp only [ξ,Pi.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  constructor
  · have eq : Complex.reCLM.comp (fderiv ℝ u x) = (-b x) • ξ x := by
      apply ContinuousLinearMap.ext
      intro v
      simp [ContinuousLinearMap.comp_apply,read,b,Complex.mul_re,Complex.mul_im] <;> ring
    rw [← eq]
    exact Complex.reCLM.hasFDerivAt.comp x du.hasFDerivAt
  · have eq : Complex.imCLM.comp (fderiv ℝ u x) = a x • ξ x := by
      apply ContinuousLinearMap.ext
      intro v
      simp [ContinuousLinearMap.comp_apply,read,a,Complex.mul_re,Complex.mul_im] <;> ring
    rw [← eq]
    exact Complex.imCLM.hasFDerivAt.comp x du.hasFDerivAt

def registeredPhaseStress (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : X → StrongDual ℝ X) (C : X → X) (x : X) : StrongDual ℝ S :=
  mixedStressCovector j (ξ x) (InnerProductSpace.toDual ℝ X (C x))

/-- One quadrature, before any triangle inequality on the normal residual. -/
theorem registered_rotating_quadrature
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
    (C «D» : X → X) (T₁ T₂ : X → StrongDual ℝ S)
    (r s : X → ℝ) (ξ : X → StrongDual ℝ X) (x : X)
    (hr : HasFDerivAt r (s x • ξ x) x) (hs : HasFDerivAt s ((-r x) • ξ x) x)
    (hc : DifferentiableAt ℝ C x) (hd : DifferentiableAt ℝ «D» x) :
    let lift := registeredHarmonicSynthesis j met μ G frame strength
    let cut := fun z ↦ r z • C z + s z • «D» z
    let err := fun z ↦ homogeneousStress j G cut z - (1/2:ℝ) • (r z • T₁ z + s z • T₂ z)
    let R := fun z ↦ homogeneousStress j G C z - registeredPhaseStress j ξ «D» z - (1/2:ℝ) • T₁ z
    let I := fun z ↦ homogeneousStress j G «D» z + registeredPhaseStress j ξ C z - (1/2:ℝ) • T₂ z
    lift cut err x = r x • lift C R x + s x • lift «D» I x := by
  intro lift cut err R I
  have identity : err x = r x • R x + s x • I x := by
    dsimp only [err,cut,R,I]
    rw [homogeneousStress_add j G (fun y ↦ r y • C y) (fun y ↦ s y • «D» y) (hr.differentiableAt.smul hc) (hs.differentiableAt.smul hd),
      homogeneousStress_cutoff j G r C hr.differentiableAt hc,
      homogeneousStress_cutoff j G s «D» hs.differentiableAt hd,
      cutoffStress_eq_mixed,cutoffStress_eq_mixed,hr.fderiv,hs.fderiv]
    simp only [registeredPhaseStress,mixedStressCovector,ContinuousLinearMap.smul_comp]
    module
  dsimp only [lift,registeredHarmonicSynthesis]
  rw [identity]
  simp only [cut,ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,map_add,map_smul,smul_add]
  module

theorem registeredPhaseStress_jet (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {N : ℕ} {Ω Z : Set X} {v : Pos} (op : IsOpen Ω) (sub : Z ⊆ Ω)
    {C : X → X} {ξ : X → StrongDual ℝ X} {L P : ℝ}
    (phase : ForcingJet N v Ω Z ξ P) (cut : ForcingJet N v Ω Z C L) :
    let read := (contractionKernelCovectorOperator j.toLinearMap).comp
      (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
    ForcingJet N v Ω Z (registeredPhaseStress j ξ C) ((2:ℝ)^N * P * (‖read‖ * L)) := by
  intro read
  exact ForcingJet.bilinear op sub (ContinuousLinearMap.compL ℝ S X ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ S X ℝ) phase (ForcingJet.linear op sub read cut)

theorem registered_rotating_residual_price (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (C «D» : X → X) (T₁ T₂ : X → StrongDual ℝ S)
    (m : Row) (φ : κ → X → ℝ) (wave : κ → ℝ) (w : ℝ)
    {N : ℕ} {Ω Z : Set X} {v : Pos} (op : IsOpen Ω) (sub : Z ⊆ Ω)
    (L H T : ℝ) (p : κ → ℝ)
    (phase : ∀ l ∈ m.support, ForcingJet N v Ω Z (fderiv ℝ (φ l)) (p l))
    (c : ForcingJet N v Ω Z C L) (d : ForcingJet N v Ω Z «D» L)
    (hc : ForcingJet N v Ω Z (homogeneousStress j G C) H)
    (hd : ForcingJet N v Ω Z (homogeneousStress j G «D») H)
    (t₁ : ForcingJet N v Ω Z T₁ T) (t₂ : ForcingJet N v Ω Z T₂ T) :
    let ξ := w⁻¹ • forcingWordFrequency m φ wave w
    let read := (contractionKernelCovectorOperator j.toLinearMap).comp
      (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
    let P := |w⁻¹| * (∑ l ∈ m.support, |(m l : ℝ)*(w/wave l)| * p l)
    let cost := H + (2:ℝ)^N * P * (‖read‖ * L) + |(1/2:ℝ)| * T
    ForcingJet N v Ω Z
      (fun z ↦ homogeneousStress j G C z - registeredPhaseStress j ξ «D» z - (1/2:ℝ) • T₁ z) cost ∧
    ForcingJet N v Ω Z
      (fun z ↦ homogeneousStress j G «D» z + registeredPhaseStress j ξ C z - (1/2:ℝ) • T₂ z) cost := by
  intro ξ read P cost
  have field := ForcingJet.scale op sub w⁻¹
    (forcingWordFrequency_jet m φ wave w N v Ω Z op sub p phase)
  exact ⟨ForcingJet.sub op sub (ForcingJet.sub op sub hc (registeredPhaseStress_jet j op sub field d))
      (ForcingJet.scale op sub (1/2:ℝ) t₁),
    ForcingJet.sub op sub (ForcingJet.add op sub hd (registeredPhaseStress_jet j op sub field c))
      (ForcingJet.scale op sub (1/2:ℝ) t₂)⟩

/-- Reinsert the measured carrier before differentiating the two
fields. This cost is independent of the table used to read velocity. -/
def registeredRotationFee (g : ℕ) (carrier envelope : ℝ) : ℝ :=
  (2:ℝ)^(g+1) * ((‖Complex.reCLM‖+‖Complex.imCLM‖) * carrier) * envelope

private theorem registered_rotation_jets {Ω Z : Set X}
    (op : IsOpen Ω) (sub : Z ⊆ Ω) {g : ℕ} {d v : Pos}
    {A C : ℝ} {carrier : X → ℂ} {a b f h : X → Y}
    (left : ForcingJet (g+1) v Ω Z a C) (right : ForcingJet (g+1) v Ω Z b C)
    (narrow : (d:ℝ) ≤ v) (osc : ForcingJet (g+1) d Ω Z carrier A)
    (rotate : ∀ x ∈ Ω, f x = (carrier x).re • a x + (-(carrier x).im) • b x ∧
      h x = (carrier x).im • a x + (carrier x).re • b x) :
    ForcingJet (g+1) d Ω Z f (registeredRotationFee g A C) ∧
    ForcingJet (g+1) d Ω Z h (registeredRotationFee g A C) := by
  have u := registeredEnvelopeNarrow narrow left
  have w := registeredEnvelopeNarrow narrow right
  have re := ForcingJet.linear op sub Complex.reCLM osc
  have im := ForcingJet.linear op sub Complex.imCLM osc
  constructor
  · have choice := ForcingJet.add op sub (ForcingJet.product op sub re u)
      (ForcingJet.product op sub (ForcingJet.neg op sub im) w)
    refine ForcingJet.congr op sub (choice.increase ?_) (fun x hx => (rotate x hx).1)
    exact le_of_eq (by unfold registeredRotationFee; ring)
  · have choice := ForcingJet.add op sub (ForcingJet.product op sub im u)
      (ForcingJet.product op sub re w)
    refine ForcingJet.congr op sub (choice.increase ?_) (fun x hx => (rotate x hx).2)
    exact le_of_eq (by unfold registeredRotationFee; ring)

/-- The two real fields are placed once. The local strain and the velocity
row below are read from that same placement. The residual can be priced
after cancellation or by registered_rotating_residual_price. -/
theorem exists_registered_rotating_fields
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (g : ℕ) (cG G₀ B₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hB : 0 ≤ B₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧
    ∀ (F : M → Y) (_ : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
      (e : OpenPartialHomeomorph M X) (_ : e ∈ maximalAtlas IM ∞ M) (μ : ℝ) (_ : μ ≠ 0)
      (m : Row) (φ : κ → X → ℝ) (wave : κ → ℝ) (w : ℝ), 0 < w →
      (∀ l ∈ m.support, w ≤ wave l) →
      ∀ (χ : X → ℝ) (C «D» : X → X) (T₁ T₂ : X → StrongDual ℝ S)
      (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
      (Ω Z K : Set X) (b : Pos), (b:ℝ) ≤ 1 → IsOpen Ω → Z ⊆ Ω → Ω ⊆ e.target →
      IsCompact K → K ⊆ Ω → tsupport χ ⊆ K → (∀ x ∈ Ω, x ∉ K → T₁ x = 0 ∧ T₂ x = 0) →
      ContDiffOn ℝ ∞ χ Ω → ContDiffOn ℝ ∞ C Ω → ContDiffOn ℝ ∞ «D» Ω →
      (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
      ContDiffOn ℝ ∞ T₁ Ω → ContDiffOn ℝ ∞ T₂ Ω →
      let carrier := materialIntegerPhase m φ wave
      let r := fun z ↦ (carrier z).re
      let s := fun z ↦ (carrier z).im
      let ξ := w⁻¹ • forcingWordFrequency m φ wave w
      let G := F ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow j μ G frame strength
      let c := fun z ↦ χ z • C z
      let d := fun z ↦ χ z • «D» z
      let H₁ := homogeneousStress j G (fun z ↦ r z • c z + (-s z) • d z)
      let H₂ := homogeneousStress j G (fun z ↦ s z • c z + r z • d z)
      let R := fun z ↦ homogeneousStress j G c z - registeredPhaseStress j ξ d z - (1/2:ℝ) • T₁ z
      let I := fun z ↦ homogeneousStress j G d z + registeredPhaseStress j ξ c z - (1/2:ℝ) • T₂ z
      PhysicalSourceRowGeometry j μ G frame strength Ω Z b b (g+1) cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ Z, ‖B x‖ ≤ B₀) →
      ∃ P : QuarticModeField n M, ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
        tsupport P.realField ⊆ e.symm '' K ∧ tsupport P.imagField ⊆ e.symm '' K ∧
        CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.RegisteredSlotRepresentatives j met μ G frame strength e Ω χ
          (fun x => (r x • C x + (-s x) • «D» x,s x • C x + r x • «D» x))
          carrier T₁ T₂ P.realField P.imagField ∧
        (∀ x ∈ Ω, ∀ u v : X, let t := j.symm (symmetricSquareProduct X u v)
          let k := metricKernelProjection met (B x) t
          let strain := fun f ↦ quarticPacketComponent e u v (linearStrain (I := IM) μ F f) x
          (strain P.realField : ℂ) + Complex.I * (strain P.imagField : ℂ) =
            carrier x * (((T₁ x t - T₁ x k : ℝ) : ℂ) + Complex.I * ((T₂ x t - T₂ x k : ℝ) : ℂ)) +
              2 * ((H₁ x k : ℂ) + Complex.I * (H₂ x k : ℂ))) ∧
        ∀ (v : Pos) (L J : ℝ) (p : κ → ℝ), (v:ℝ) ≤ b →
          ForcingJet (g+1) v Ω Z c L → ForcingJet (g+1) v Ω Z d L →
          ForcingJet (g+1) v Ω Z R J → ForcingJet (g+1) v Ω Z I J →
          (∀ l ∈ m.support, ForcingJet g v Ω Z (fderiv ℝ (φ l)) (p l)) →
          let cost := A * (|μ| * L) + D₀ * J
          let fee := (v:ℝ)⁻¹*cost + (2:ℝ)^g*
            (∑ l ∈ m.support, |(m l:ℝ)*(w/wave l)| * p l)*(w⁻¹*cost)
          (∀ (d₀ : Pos) (E₀ : ℝ), (d₀:ℝ) ≤ v → ForcingJet (g+1) d₀ Ω Z carrier E₀ →
            ForcingJet (g+1) d₀ Ω Z (P.realField ∘ (e.symm : X → M)) (registeredRotationFee g E₀ cost) ∧
            ForcingJet (g+1) d₀ Ω Z (P.imagField ∘ (e.symm : X → M)) (registeredRotationFee g E₀ cost)) ∧
          ∀ {W : QuarticWeight n M} (tab : WeightCarrierTable W) (i : Fin W.count),
            W.realField i = P.realField → W.imagField i = P.imagField → tab.phase i = carrier →
            ForcingJet g v Ω Z (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).1) fee ∧
            ForcingJet g v Ω Z (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).2) fee := by
  obtain ⟨A,D₀,ha,hd,buy⟩ := exists_registered_harmonic_synthesis_price
    j met positive g cG G₀ B₀ R₀ R_B F₀ E₀ hcG hg hB hR hright hF hE
  refine ⟨A,D₀,ha,hd,?_⟩
  intro F smooth e chart μ nonzero m φ wave w hw fast χ C «D» T₁ T₂ frame strength Ω Z K b hb
    op inside target compact buffer cutoff off hχ hc hd' reg ht₁ ht₂ carrier r s ξ G B c d H₁ H₂ R I geo zero
  have osc : ContDiffOn ℝ ∞ carrier Ω := by
    have angle : carrier = fun z ↦ Complex.exp (Complex.I *
        ((∑ l ∈ m.support, (m l:ℝ)*φ l z/wave l : ℝ):ℂ)) :=
      Correction.IntegerCarriers.integer_carrier_product_eq_exp m φ wave
    have sc : ContDiffOn ℝ ∞ (fun z ↦ ∑ l ∈ m.support, (m l:ℝ)*φ l z/wave l) Ω := by
      apply ContDiffOn.sum
      intro l hl
      exact (contDiffOn_const.mul (reg l hl)).div_const _
    rw [angle]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn sc)).cexp
  have re : ContDiffOn ℝ ∞ r Ω := Complex.reCLM.contDiff.comp_contDiffOn osc
  have im : ContDiffOn ℝ ∞ s Ω := Complex.imCLM.contDiff.comp_contDiffOn osc
  let realRow := fun x ↦ r x • T₁ x + (-s x) • T₂ x
  let imagRow := fun x ↦ s x • T₁ x + r x • T₂ x
  let first := fun x ↦ r x • C x + (-s x) • «D» x
  let second := fun x ↦ s x • C x + r x • «D» x
  obtain ⟨U,su,ku,localU,ru⟩ := exists_placed_material_forcing_covector F smooth e chart j met
    positive nonzero χ first realRow frame strength op target compact buffer cutoff
    (fun x hx out ↦ by simp [realRow,(off x hx out).1,(off x hx out).2])
    hχ ((re.smul hc).add (im.neg.smul hd')) ((re.smul ht₁).add (im.neg.smul ht₂)) geo
  obtain ⟨V,sv,kv,localV,rv⟩ := exists_placed_material_forcing_covector F smooth e chart j met
    positive nonzero χ second imagRow frame strength op target compact buffer cutoff
    (fun x hx out ↦ by simp [imagRow,(off x hx out).1,(off x hx out).2])
    hχ ((im.smul hc).add (re.smul hd')) ((im.smul ht₁).add (re.smul ht₂)) geo
  have f : (fun x ↦ χ x • first x) = fun x ↦ r x • c x + (-s x) • d x := by
    funext x
    dsimp only [first,c,d]
    module
  have h : (fun x ↦ χ x • second x) = fun x ↦ s x • c x + r x • d x := by
    funext x
    dsimp only [second,c,d]
    module
  let lift := registeredHarmonicSynthesis j met μ G frame strength
  change ∀ x ∈ Ω, U ∘ (e.symm : X → M) =ᶠ[𝓝 x] lift (fun z ↦ χ z • first z)
    (fun z ↦ homogeneousStress j G (fun y ↦ χ y • first y) z - (1/2:ℝ) • realRow z) at localU
  change ∀ x ∈ Ω, V ∘ (e.symm : X → M) =ᶠ[𝓝 x] lift (fun z ↦ χ z • second z)
    (fun z ↦ homogeneousStress j G (fun y ↦ χ y • second y) z - (1/2:ℝ) • imagRow z) at localV
  have reps : CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.RegisteredSlotRepresentatives j met μ G frame strength e Ω χ
      (fun x => (first x,second x)) carrier T₁ T₂ U V := by
    constructor
    · intro x hx
      change U (e.symm x) = CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.registeredSlotVector j met μ G frame strength
        (fun z => χ z • first z) (fun z => r z • T₁ z - s z • T₂ z) x
      have eq : (fun z => r z • T₁ z - s z • T₂ z) = realRow := by
        funext z
        dsimp only [realRow]
        module
      rw [eq]
      exact (localU x hx).self_of_nhds
    · intro x hx
      exact (localV x hx).self_of_nhds
  rw [f] at ru localU
  rw [h] at rv localV
  refine ⟨⟨U,V,su⟩,sv,ku,kv,reps,?_,?_⟩
  · intro x hx u v t k strain
    dsimp only [strain]
    rw [ru x hx u v,rv x hx u v]
    apply Complex.ext <;> simp [realRow,imagRow,t,k,H₁,H₂,r,s,B,G,Complex.mul_re,Complex.mul_im] <;> ring
  intro v L J p narrow cut₁ cut₂ stress₁ stress₂ paid cost fee
  have price := buy μ G frame strength Ω Z b hb op inside geo zero v L J
  have left : ForcingJet (g+1) v Ω Z (lift c R) cost := price c R narrow cut₁ stress₁
  have right : ForcingJet (g+1) v Ω Z (lift d I) cost := price d I narrow cut₂ stress₂
  have rotate (x : X) (hx : x ∈ Ω) :
      U (e.symm x) = r x • lift c R x + (-s x) • lift d I x ∧
      V (e.symm x) = s x • lift c R x + r x • lift d I x := by
    have hu := (localU x hx).self_of_nhds
    have hv := (localV x hx).self_of_nhds
    obtain ⟨dr,ds⟩ := registeredEnvelopeParts m φ wave w hw fast x
      (fun l hl ↦ (reg l hl).contDiffAt (op.mem_nhds hx))
    have neg : HasFDerivAt (fun z ↦ -s z) ((-r x) • ξ x) x := by
      convert ds.neg using 1
      exact neg_smul (r x) (ξ x)
    have dc : DifferentiableAt ℝ c x :=
      ((hχ.smul hc).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    have dd : DifferentiableAt ℝ d x :=
      ((hχ.smul hd').contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    have ur : U (e.symm x) = r x • lift c R x + (-s x) • lift d I x :=
      hu.trans (registered_rotating_quadrature j met μ G frame strength c d T₁ T₂ r
        (fun z ↦ -s z) ξ x dr neg dc dd)
    have vi : V (e.symm x) = s x • lift c R x + r x • lift d I x :=
      hv.trans (registered_rotating_quadrature j met μ G frame strength c d T₁ T₂ s r ξ x ds dr dc dd)
    exact ⟨ur,vi⟩
  refine ⟨fun d₀ E₀ hv osc₀ =>
    registered_rotation_jets op inside left right hv osc₀ rotate,?_⟩
  intro W tab i wi wj same
  refine fullIntegerVelocityOperators_of_envelope_germ tab e chart i m φ wave w hw same fast
    g v Ω Z op inside target (lift c R) (lift d I) p _ _
    (ForcingEnvelopePrices.of_slow_jets op inside hw left right) reg paid ?_
  intro y hy t
  rw [wi,wj,same]
  filter_upwards [op.mem_nhds hy] with x hx
  obtain ⟨ur,vi⟩ := rotate x hx
  change (U (e.symm x) t:ℂ) + Complex.I*(V (e.symm x) t:ℂ) =
    carrier x * integerComplexEnvelope (lift c R) (lift d I) t x
  rw [ur,vi]
  apply Complex.ext <;> simp [integerComplexEnvelope,r,s,Complex.mul_re,Complex.mul_im,
    PiLp.smul_apply,smul_eq_mul] <;> ring

/-- Reading the selected native extension on its body costs the norm of
the original frequency at every order and at every positive width. -/
theorem FixedGaussianMaterial.registered_envelope_phase
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    (mat : FixedGaussianMaterial site) (l : κ) (h : ℤ) (φ : κ → X → ℝ)
    (registered : φ l = mat.extension.phase ∘ (mat.chart.symm : X → M))
    (N : ℕ) (v : Pos) {Ω : Set X} (op : IsOpen Ω) (inside : Ω ⊆ mat.chart.target) :
    ∀ k ∈ (Finsupp.single l h).support, ContDiffOn ℝ ∞ (φ k) Ω ∧
      ForcingJet N v Ω mat.body (fderiv ℝ (φ k)) ‖mat.frequency‖ := by
  intro k hk
  have kl : k = l := by
    by_contra ne
    exact (Finsupp.mem_support_iff.mp hk) (Finsupp.single_eq_of_ne ne)
  subst k
  rw [registered]
  let f := mat.extension.phase ∘ (mat.chart.symm : X → M)
  have reg : ContDiffOn ℝ ∞ f Ω :=
    (mat.extension.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas mat.localPhase.smoothChart)).contDiffOn.mono inside
  have sr : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := reg.fderiv_of_isOpen op (by simp)
  have paid : ForcingJet N v Ω mat.body (fun _ ↦ mat.frequency) ‖mat.frequency‖ :=
    ForcingJet.const mat.frequency
  refine ⟨reg,sr,sr.of_le (by simp),norm_nonneg _,?_⟩
  intro i hi z hz
  have localF : f =ᶠ[𝓝 z] fun x ↦ mat.frequency (x-mat.center) :=
    (mat.extension.body_germ hz).symm
  have «near» : fderiv ℝ f =ᶠ[𝓝 z] fun _ ↦ mat.frequency := by
    filter_upwards [localF.eventuallyEq_nhds] with y hy
    have affine : f =ᶠ[𝓝 y] fun x ↦ mat.frequency x - mat.frequency mat.center := by
      simpa only [map_sub] using hy
    exact affine.fderiv_eq.trans
      ((mat.frequency.hasFDerivAt.sub_const (mat.frequency mat.center)).fderiv)
  change (v:ℝ)^i * ‖iteratedFDeriv ℝ i (fderiv ℝ f) z‖ ≤ _
  rw [(«near».iteratedFDeriv ℝ i).eq_of_nhds]
  exact paid.budget.2.2 i hi z hz

/-- The exact profile used in harmonic_cut_profiles commutes with
rotation, including the term of degree two in the Gaussian width. -/
theorem registered_harmonic_profile_rotation (d : ℝ) (z A B : ℂ)
    (β : Fin 2 → StrongDual ℝ X) (a b : StrongDual ℝ X) :
    let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let profile := fun u : ℂ ↦
      (d • ((u*(A+B)).re • sharp (β 0) + (u*Complex.I*(A-B)).re • sharp (β 1)) +
          d^2 • sharp (u.re • a - u.im • b),
       d • ((u*(A+B)).im • sharp (β 0) + (u*Complex.I*(A-B)).im • sharp (β 1)) +
          d^2 • sharp (u.re • b + u.im • a))
    profile z = (z.re • (profile 1).1 + (-z.im) • (profile 1).2,
                 z.im • (profile 1).1 + z.re • (profile 1).2) := by
  intro sharp profile
  apply Prod.ext <;>
    simp only [profile,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,
      map_add,map_sub,map_smul] <;> module

open Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.NewBatch08

/-- The actual unmodulated ordinary profiles. The width of the jet is
allowed to be the Gaussian width, independently of the clock. -/
theorem registered_ordinary_profile_slow
    {N : ℕ} {Ω Z : Set X} {d w : Pos} (op : IsOpen Ω) (sub : Z ⊆ Ω)
    (le : (w:ℝ) ≤ d) (c : X) (β : Fin 2 → StrongDual ℝ X)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {χ : X → ℝ} {K : ℝ} (cut : ForcingJet N w Ω Z χ K) (carrier : X → ℂ) :
    let W := ‖(1:ℂ)‖
    let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let cov := ordinaryReturnCovectors c (d:ℝ) β (fun _ ↦ 1) A B a b
    let t := (2:ℝ)^N
    let p := schwartzPacketPrice 0 N A + schwartzPacketPrice 0 N B
    let q := fun (f : SchwartzMap X (StrongDual ℝ X)) ↦ schwartzPacketPrice 0 N f
    let leading := fun r : ℝ ↦ t*(r*(t*W*p))*‖sharp (β 0)‖ +
      t*(r*(t*(t*W*‖Complex.I‖)*p))*‖sharp (β 1)‖
    let correction := fun u v : ℝ ↦ ‖sharp‖ * (t*(‖Complex.reCLM‖*W)*u + t*(‖Complex.imCLM‖*W)*v)
    let cost := fun r u v : ℝ ↦ t*K*(|(d:ℝ)| *leading r + |(d:ℝ)^2| *correction u v)
    let L := max (cost ‖Complex.reCLM‖ (q a) (q b)) (cost ‖Complex.imCLM‖ (q b) (q a))
    ForcingJet N w Ω Z (fun x ↦ χ x • (cov x).1) L ∧
      ForcingJet N w Ω Z (fun x ↦ χ x • (cov x).2) L ∧
      ∀ x, ordinaryReturnCovectors c (d:ℝ) β carrier A B a b x =
        ((carrier x).re • (cov x).1 + (-(carrier x).im) • (cov x).2,
         (carrier x).im • (cov x).1 + (carrier x).re • (cov x).2) := by
  intro W sharp cov t p q leading correction cost L
  have both := ForcingJet.harmonic_cut_profiles op sub le c β A B a b cut (ForcingJet.const (1:ℂ))
  refine ⟨both.1,both.2,?_⟩
  intro x
  let y := (d:ℝ)⁻¹ • (x-c)
  exact registered_harmonic_profile_rotation (d:ℝ) (carrier x) (A y) (B y) β (a y) (b y)

/-- Literal restriction of the phase term to the original material kernel.
The two leading directions vanish there. The second-order correction
costs no inverse power of the profile width. -/
theorem registered_kernel_phase_cancel (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (B : S →L[ℝ] E q) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (kernel : ∀ i, mixedStressPencil j B ξ (β i) = 0) (d : ℝ) (hd : 0 < d)
    (χ u v : ℝ) (a : StrongDual ℝ X) :
    let sharp := (InnerProductSpace.toDual ℝ X).symm
    let cut := χ • (d • (u • sharp (β 0) + v • sharp (β 1)) + d^2 • sharp a)
    (mixedStressCovector j ((2/d^2) • ξ) (InnerProductSpace.toDual ℝ X cut)).comp B.ker.subtypeL =
      χ • ((2:ℝ) • mixedStressPencil j B ξ a) := by
  intro sharp cut
  have restrict (p : StrongDual ℝ X) :
      (mixedStressCovector j ξ p).comp B.ker.subtypeL = mixedStressPencil j B ξ p := by
    apply ContinuousLinearMap.ext
    intro t
    rfl
  have reduce (p : StrongDual ℝ X) :
      mixedStressCovector j ((2/d^2) • ξ) p = (2/d^2) • mixedStressCovector j ξ p := by
    apply ContinuousLinearMap.ext
    intro t
    rfl
  have right (p : StrongDual ℝ X) : InnerProductSpace.toDual ℝ X (sharp p) = p :=
    (InnerProductSpace.toDual ℝ X).apply_symm_apply p
  rw [reduce,ContinuousLinearMap.smul_comp,restrict]
  simp only [cut,map_smul,map_add,right,kernel,smul_zero,add_zero,zero_add]
  rw [smul_comm (2/d^2) χ,smul_smul (2/d^2) (d^2),div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')]

/-- Keep the exact price of the registered clock when using the slow row. -/
theorem registered_harmonic_clock_fee (l : κ) (h : ℤ) (hp : 0 < h) (wave : κ → ℝ)
    (pos : 0 < wave l) (N : ℕ) (p cost : ℝ) :
    let d := registeredHarmonicScale (wave l) h
    let m := Finsupp.single l h
    d⁻¹*cost + (2:ℝ)^N*(∑ k ∈ m.support, |(m k:ℝ)*(wave l/wave k)| * p)*((wave l)⁻¹*cost) =
      d⁻¹*cost + (2:ℝ)^N*(2/d^2)*p*cost := by
  intro d m
  have positive : (0:ℝ) < h := by exact_mod_cast hp
  have sq : d^2 = 2*wave l/(h:ℝ) := Real.sq_sqrt (by positivity)
  rw [sq]
  simp [m,Finsupp.support_single l hp.ne',hp.ne',div_self pos.ne',abs_of_pos positive,abs_of_pos hp]
    <;> field_simp [pos.ne',positive.ne'] <;> ring

/-- On the native body there is no Leibniz loss in the phase part.
The full stress still sees the leading directions, even when the
restriction to the center kernel vanishes. -/
theorem FixedGaussianMaterial.registered_phase_stress_price
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    (mat : FixedGaussianMaterial site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (l : κ) (h : ℤ) (hp : 0 < h) (φ : κ → X → ℝ) (wave : κ → ℝ) (pos : 0 < wave l)
    (registered : φ l = mat.extension.phase ∘ (mat.chart.symm : X → M))
    (N : ℕ) (v : Pos) {Ω : Set X} (op : IsOpen Ω) (inside : Ω ⊆ mat.chart.target)
    (sub : mat.body ⊆ Ω) {C : X → X} {L : ℝ} (cut : ForcingJet N v Ω mat.body C L) :
    let d := registeredHarmonicScale (wave l) h
    let m := Finsupp.single l h
    let ξ := (wave l)⁻¹ • forcingWordFrequency m φ wave (wave l)
    let read := (contractionKernelCovectorOperator j.toLinearMap).comp
      (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
    let axis := ((ContinuousLinearMap.compL ℝ S X ℝ) mat.frequency).comp read
    ForcingJet N v Ω mat.body (registeredPhaseStress j ξ C) (2/d^2 * (‖axis‖*L)) := by
  intro d m ξ read axis
  have positive : (0:ℝ) < h := by exact_mod_cast hp
  have sq : d^2 = 2*wave l/(h:ℝ) := Real.sq_sqrt (by positivity)
  have clock : (wave l)⁻¹ * (h:ℝ) = 2/d^2 := by
    rw [sq]
    field_simp [pos.ne',positive.ne'] <;> ring
  have reg := mat.registered_envelope_phase l h φ registered N v op inside
  have raw := forcingWordFrequency_jet m φ wave (wave l) N v Ω mat.body op sub
    (fun _ ↦ ‖mat.frequency‖) (fun k hk ↦ (reg k hk).2)
  have orig := registeredPhaseStress_jet j op sub (ForcingJet.scale op sub (wave l)⁻¹ raw) cut
  have paid := ForcingJet.scale op sub (2/d^2) (ForcingJet.linear op sub axis cut)
  rw [abs_of_nonneg (show 0 ≤ 2/d^2 by positivity)] at paid
  refine ⟨orig.smooth,orig.budget.1,paid.budget.2.1,?_⟩
  intro i hi z hz
  have localF : φ l =ᶠ[𝓝 z] fun x ↦ mat.frequency (x-mat.center) := by
    rw [registered]
    exact (mat.extension.body_germ hz).symm
  have «near» : registeredPhaseStress j ξ C =ᶠ[𝓝 z] (2/d^2) • (axis ∘ C) := by
    filter_upwards [localF.eventuallyEq_nhds] with y hy
    have affine : φ l =ᶠ[𝓝 y] fun x ↦ mat.frequency x - mat.frequency mat.center := by
      simpa only [map_sub] using hy
    have grad : fderiv ℝ (φ l) y = mat.frequency := affine.fderiv_eq.trans
      ((mat.frequency.hasFDerivAt.sub_const (mat.frequency mat.center)).fderiv)
    have scaled : ξ y = (2/d^2) • mat.frequency := by
      simp [ξ,forcingWordFrequency,m,Finsupp.support_single l hp.ne',hp.ne',pos.ne',grad,smul_smul,clock]
    unfold registeredPhaseStress
    rw [scaled]
    apply ContinuousLinearMap.ext
    intro t
    rfl
  change (v:ℝ)^i * ‖iteratedFDeriv ℝ i (registeredPhaseStress j ξ C) z‖ ≤ _
  rw [(«near».iteratedFDeriv ℝ i).eq_of_nhds]
  exact paid.budget.2.2 i hi z hz

theorem registered_gaussian_profile_phase_fee (d : ℝ) (hd : 0 < d) (axis K leading tail : ℝ) :
    2/d^2 * (axis * (K * (|d| * leading + |d^2| * tail))) =
      axis * K * ((2/d) * leading + 2 * tail) := by
  rw [abs_of_pos hd,abs_of_nonneg (sq_nonneg _)]
  field_simp [hd.ne'] <;> ring

#print axioms registered_ordinary_profile_slow
#print axioms registered_kernel_phase_cancel
#print axioms FixedGaussianMaterial.registered_phase_stress_price
#print axioms registered_rotating_residual_price
#print axioms exists_registered_rotating_fields
end CriticalEmbedding.Convergence
end
