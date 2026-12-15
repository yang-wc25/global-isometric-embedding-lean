import CriticalEmbedding.Convergence.PhysicalReachedFoldedEnvelope
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-! Pay both physical quadratures with the same moving kernel as the folded
reading. No value estimate on the divided Hessian or re-selection of a frame.
The support allowance Δ is not assumed to be the observation scale. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1 Smoothing
variable {n : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}
open Module Endpoint.PrimaryGaussianTransport NewBatch09

open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget GlobalEmbedding.Continuation
open scoped ComplexOrder
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
namespace ReachedNormal
private abbrev motionMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev motionMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev motionMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] motionMapNorm motionMapSeminorm motionMapSpace

private abbrev motionMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev motionMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := motionMapNorm A B
  infer_instance

attribute [local instance 2300] motionMapOpNorm motionMapTopology

private abbrev motionDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] motionDualSeminorm

private abbrev motionFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev motionFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] motionFormNorm motionFormSeminorm

private abbrev motionFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] motionFormSpace
open SignedPencils.P04 GlobalEmbedding.Upgrade NewBatch01 NewBatch06
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {q : ℕ}
local notation "Q" => E q

private theorem motionFixedPrice {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : U →L[ℝ] V) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {m : ℕ} {d : Pos} {O Z : Set X}, IsOpen O → Z ⊆ O →
      ∀ {f : X → U} {p : ℝ}, ForcingJet m d O Z f p → ForcingJet m d O Z (fun x => T (f x)) (c*p) := by
  refine ⟨‖T‖, norm_nonneg T, ?_⟩
  intro m d O Z op inside f p h
  exact ForcingJet.linear op inside T h

private theorem motionComposeJet
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {b : Pos} {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    {f : X → (V →L[ℝ] W)} {g : X → (U →L[ℝ] V)} {c d : ℝ}
    (hf : ForcingJet N b Ω Z f c) (hg : ForcingJet N b Ω Z g d) :
    ForcingJet N b Ω Z (fun x => (f x).comp (g x)) ((2 : ℝ)^N * c * d) :=
  ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ U V W)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) hf hg

theorem exists_scale_free_normal_lift
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (M R_B F₀ E₀ : ℝ)
    (hr : 0 ≤ M) (hi : 0 ≤ R_B) (hf : 0 ≤ F₀) (he : 0 ≤ E₀) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (b : Pos) (μ cG G₀ : ℝ) («G» : E n → Y)
      (frame : X → E q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (Ω Z : Set X),
      IsOpen Ω → Z ⊆ Ω → ∀ {Δ R₀ : ℝ},
      PhysicalSourceRowGeometry j μ «G» frame strength Ω Z b Δ N cG G₀ R₀ R_B F₀ E₀ →
      (∀ k, 1 ≤ k → k ≤ N → ∀ y ∈ Z,
        (b:ℝ)^k*‖iteratedFDeriv ℝ k (physicalMaterialShapeRow j μ «G» frame strength) y‖ ≤ M) →
      ForcingJet N b Ω Z (normalSynthesisMap j μ «G» frame strength) P := by

  obtain ⟨U,hU,buy⟩ := positive_section_on_samples (n:=n) (q:=q) (S:=S) N M R_B hr hi
  let sharp := (InnerProductSpace.toDual ℝ Q).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L : (Q →L[ℝ] S) →L[ℝ] (StrongDual ℝ S →L[ℝ] Q) :=
    ((ContinuousLinearMap.compL ℝ (StrongDual ℝ S) (StrongDual ℝ Q) Q) sharp).comp
      (ContinuousLinearMap.compL ℝ Q S ℝ).flip
  obtain ⟨cL,hcL,payL⟩ := motionFixedPrice (n := n)
    (U := Q →L[ℝ] S) (V := StrongDual ℝ S →L[ℝ] Q) L
  refine ⟨(2:ℝ)^N*F₀*((2:ℝ)^N*E₀*(cL*U)),mul_nonneg (mul_nonneg (by positivity) hf)
    (mul_nonneg (mul_nonneg (by positivity) he) (mul_nonneg hcL hU)),?_⟩
  intro b μ cG G₀ «G» frame strength Ω Z op inside Δ R₀ geo delta
  let B := physicalMaterialShapeRow j μ «G» frame strength
  have inverse := buy b Ω Z B op inside geo.onto geo.inverse geo.rowSmooth delta
  have raised := payL op inside inverse
  have frames : ForcingJet N b Ω Z frame F₀ :=
    ⟨geo.frameSmooth,geo.frameSmooth.of_le (by simp),hf,fun d hd x hx ↦ (geo.frameJets d hd x hx).1⟩
  have held : ForcingJet N b Ω Z strength E₀ :=
    ⟨geo.strengthSmooth,geo.strengthSmooth.of_le (by simp),he,fun d hd x hx ↦ (geo.frameJets d hd x hx).2⟩
  have packed := motionComposeJet op inside held raised
  exact motionComposeJet op inside frames packed

end ReachedNormal

namespace ReachedNormal
open Endpoint.GaussianPrimary Correction.IntegerCarriers
local notation "IM" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

private theorem motionNarrowJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {N : ℕ} {b w : Pos} {Ω Z : Set X} {C : ℝ}
    (le : (w : ℝ) ≤ b) (jet : ForcingJet N b Ω Z f C) :
    ForcingJet N w Ω Z f C := by
  simpa only [max_eq_left ((div_le_one b.property).2 le),one_pow,one_mul] using
    jet.change_width (v := w) (le_refl N) (Subset.refl Ω) (Subset.refl Z)

private theorem motionApplyJet {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {J : ℕ} {d : {r : ℝ // 0 < r}} {O Z : Set X}
    (ho : IsOpen O) (hz : Z ⊆ O) {F : X → V →L[ℝ] W} {g : X → V} {C D₀ : ℝ}
    (hF : ForcingJet J d O Z F C) (hg : ForcingJet J d O Z g D₀) :
    ForcingJet J d O Z (fun x ↦ F x (g x)) ((2:ℝ)^J*C*D₀) :=
  ForcingJet.bilinear ho hz (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
    ContinuousLinearMap.norm_id_le hF hg

private theorem motionNormalPart {q : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
    {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω) {w : Pos} {N : ℕ}
    {p s R : ℝ} {σ : X → StrongDual ℝ S} :
    let B := physicalMaterialShapeRow j μ G frame strength
    (∀ x ∈ Ω, Surjective (B x)) →
    ForcingJet N w Ω Z (fun x ↦ metricKernelProjection met (B x)) p →
    ForcingJet N w Ω Z (normalSynthesisMap j μ G frame strength) s →
    ForcingJet N w Ω Z σ R →
    ForcingJet N w Ω Z (fun x ↦ frame x (strength x ((InnerProductSpace.toDual ℝ (E q)).symm
      ((σ x).comp (metricRowRightInverse met (B x))))))
      ((2:ℝ)^N*s*(1+(2:ℝ)^N*p)*R) := by
  intro B onto proj synth err
  have priced := Coefficients.FlagStarRows.SmallPaths.normal_position_jet_from_synthesis
    j met μ G frame strength (fun x ↦ (-2:ℝ) • σ x) op inside onto proj synth
      (ForcingJet.scale op inside (-2:ℝ) err)
  rw [show |(-2:ℝ)|=2 by norm_num] at priced
  have fee : (2:ℝ)^N*s*(1/2*(2*R+(2:ℝ)^N*(2*R)*p)) ≤ (2:ℝ)^N*s*(1+(2:ℝ)^N*p)*R :=
    le_of_eq (by ring)
  apply ForcingJet.congr op inside (priced.increase fee)
  intro x _
  change frame x (strength x ((InnerProductSpace.toDual ℝ (E q)).symm
    ((σ x).comp (metricRowRightInverse met (B x))))) =
    frame x (strength x ((InnerProductSpace.toDual ℝ (E q)).symm
    ((-1/2:ℝ) • metricRowCoefficient met (B x) ((-2:ℝ) • σ x))))
  have same : (-1/2:ℝ) • metricRowCoefficient met (B x) ((-2:ℝ) • σ x) =
      (σ x).comp (metricRowRightInverse met (B x)) := by
    apply ContinuousLinearMap.ext
    intro v
    change (-1/2:ℝ)*((-2:ℝ)*σ x (metricRowRightInverse met (B x) v)) =
      σ x (metricRowRightInverse met (B x) v)
    ring
  rw [same]

set_option maxHeartbeats 4200000 in
/-- Place a real quadrature of a harmonic return and price that very field.
The geometry is purchased before choosing the cutoff, wavelength or input.
The normal price uses the difference of the covector stress and half the
forcing, so cancellations may be taken before any norm. The stress metric
need not be the Riesz metric used by the geometry budget. -/
theorem exists_positive_harmonic_quadrature [T2Space M]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (g : ℕ) (cG G₀ Mrow R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hm : 0 ≤ Mrow) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧
    ∀ (F : M → Y) (_ : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (e : OpenPartialHomeomorph M X)
      (_ : e ∈ maximalAtlas IM ∞ M) (μ : ℝ) (_ : μ ≠ 0)
      (χ : X → ℝ) (C : X → X) (T : X → StrongDual ℝ S)
      (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
      (Ω Z K : Set X) (b : Pos), (b:ℝ) ≤ 1 → IsOpen Ω → Z ⊆ Ω → Ω ⊆ e.target →
      IsCompact K → K ⊆ Ω → tsupport χ ⊆ K → (∀ x ∈ Ω, x ∉ K → T x = 0) →
      ContDiffOn ℝ ∞ χ Ω → ContDiffOn ℝ ∞ C Ω → ContDiffOn ℝ ∞ T Ω →
      let G := F ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow j μ G frame strength
      let cut := fun x ↦ χ x • C x
      let H := homogeneousStress j G cut
      ∀ {Δ R₀ : ℝ}, PhysicalSourceRowGeometry j μ G frame strength Ω Z b Δ (g+1) cG G₀ R₀ R_B F₀ E₀ →
      (∀ k, 1 ≤ k → k ≤ g+1 → ∀ x ∈ Z, (b:ℝ)^k*‖iteratedFDeriv ℝ k B x‖ ≤ Mrow) →
      ∃ U : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ U ∧ tsupport U ⊆ e.symm '' K ∧
        (∀ x ∈ Ω, ∀ u v : X, let t := j.symm (symmetricSquareProduct X u v)
          let P := metricKernelProjection met (B x)
          quarticPacketComponent e u v (linearStrain (I := IM) μ F U) x =
            T x t - T x (P t) + 2 * H x (P t)) ∧
        ∀ (w : Pos) (L R : ℝ), (w:ℝ) ≤ b →
          ForcingJet (g+1) w Ω Z cut L →
          ForcingJet (g+1) w Ω Z (fun x ↦ H x - (1/2 : ℝ) • T x) R →
          let cost := A * (|μ| * L) + D₀ * R
          ForcingJet (g+1) w Ω Z (U ∘ (e.symm : X → M)) cost ∧
            ∀ z ∈ Z, ∀ δ : ℝ, 0 ≤ δ →
              NativePacketBound e z g δ U ((max 1 (δ/(w:ℝ)))^g * (cost/(w:ℝ))) := by
  let N := g+1
  let a := (2:ℝ)^N
  let tangent := a*G₀*slowInverseMajorant cG⁻¹ (a*G₀^2) N
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : 0 ≤ tangent := mul_nonneg (mul_nonneg ha hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (mul_nonneg ha (sq_nonneg _)) N)
  obtain ⟨s,hs,normal⟩ := exists_scale_free_normal_lift (q := q) j N Mrow R_B F₀ E₀ hm hright hF hE
  obtain ⟨p,hp,projection⟩ := Endpoint.exists_physical_projection_positive_jet_price
    (n := n) (q := q) met positive Mrow R_B N
  refine ⟨a*tangent,a*s*(1+a*p),mul_nonneg ha ht,
    mul_nonneg (mul_nonneg ha hs) (add_nonneg zero_le_one (mul_nonneg ha hp)),?_⟩
  intro F smooth e chart μ nonzero χ C T frame strength Ω Z K b hb op inside target
    compact buffer cutoff off hχ hC hT G B cut H Δ R₀ geo derivatives
  obtain ⟨U,su,ku,localU,read⟩ := exists_placed_material_forcing_covector F smooth e chart j met
    positive nonzero χ C T frame strength op target compact buffer cutoff off hχ hC hT geo
  refine ⟨U,su,ku,read,?_⟩
  have proj := projection b Ω Z B op inside geo.onto geo.rowSmooth derivatives geo.inverse
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := geo.smooth.fderiv_of_isOpen op (by simp)
  obtain ⟨sr,paid⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) Ω Z op inside reg geo.immersion N b cG G₀ b.property hcG hg geo.gram
    (fun k hk x hx ↦ by rw [norm_iteratedFDeriv_fderiv]; exact geo.position k hk x hx)
  have lift : ForcingJet N b Ω Z (fun x ↦ freeGramRightInverse (fderiv ℝ G x)) tangent :=
    ⟨sr,sr.of_le (by simp),ht,paid⟩
  have synth := normal b μ cG G₀ G frame strength Ω Z op inside geo derivatives
  intro w L R narrow cov err cost
  have tang := motionApplyJet (V:=X) (W:=Y) op inside
    (motionNarrowJet narrow lift) (ForcingJet.scale op inside μ cov)
  have corrected := motionNormalPart j met μ G frame strength op inside
    geo.onto (motionNarrowJet narrow proj) (motionNarrowJet narrow synth) err
  have total := ForcingJet.add op inside tang corrected
  have jet : ForcingJet N w Ω Z (U ∘ (e.symm : X → M)) cost :=
    ForcingJet.congr op inside total (fun x hx ↦ (localU x hx).eq_of_nhds)
  exact ⟨jet,fun z hz δ hδ ↦ jet.harmonic_native_bound hz (target (inside hz)) (narrow.trans hb) hδ⟩


variable {κ ι₁ : Type*} [Fintype ι₁]

/-- Use the same carrier, folded rows and pair of cut covectors for the
complex strain and the observed velocity prices. Geometry constants precede
the site and profiles. Both quadratures use one velocity price, with zero
cost outside their respective supports. -/
theorem exists_positive_observed_pair [T2Space M]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (g : ℕ) (cG G₀ Mrow R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hm : 0 ≤ Mrow) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧
    ∀ (site : MixedPhysicalSite κ ι₁ n M) (i : ι₁)
      (F : M → Y) (_ : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (μ : ℝ) (_ : μ ≠ 0)
      (χ : X → ℝ) (C : X → X × X) (carrier : X → ℂ) (T₁ T₂ : X → StrongDual ℝ S)
      (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
      (Ω Z K : Set X) (b : Pos), (b:ℝ) ≤ 1 → IsOpen Ω → Z ⊆ Ω → Ω ⊆ (site.chart i).target →
      IsCompact K → K ⊆ Ω → tsupport χ ⊆ K → (∀ x ∈ Ω, x ∉ K → T₁ x = 0 ∧ T₂ x = 0) →
      ContDiffOn ℝ ∞ χ Ω → ContDiffOn ℝ ∞ (fun x ↦ (C x).1) Ω →
      ContDiffOn ℝ ∞ (fun x ↦ (C x).2) Ω → ContDiffOn ℝ ∞ carrier Ω →
      ContDiffOn ℝ ∞ T₁ Ω → ContDiffOn ℝ ∞ T₂ Ω →
      let e := site.chart i
      let G := F ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow j μ G frame strength
      let c₁ := fun x ↦ χ x • (C x).1
      let c₂ := fun x ↦ χ x • (C x).2
      let H₁ := homogeneousStress j G c₁
      let H₂ := homogeneousStress j G c₂
      ∀ {Δ R₀ : ℝ}, PhysicalSourceRowGeometry j μ G frame strength Ω Z b Δ (g+1) cG G₀ R₀ R_B F₀ E₀ →
      (∀ k, 1 ≤ k → k ≤ g+1 → ∀ x ∈ Z, (b:ℝ)^k*‖iteratedFDeriv ℝ k B x‖ ≤ Mrow) →
      ∃ P : QuarticModeField n M, ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
        tsupport P.realField ⊆ e.symm '' K ∧ tsupport P.imagField ⊆ e.symm '' K ∧
        (∀ x ∈ Ω, ∀ u v : X, let t := j.symm (symmetricSquareProduct X u v)
          let k := metricKernelProjection met (B x) t
          let strain := fun f ↦ quarticPacketComponent e u v (linearStrain (I := IM) μ F f) x
          (strain P.realField : ℂ) + Complex.I * (strain P.imagField : ℂ) =
            carrier x * (((T₁ x t - T₁ x k : ℝ) : ℂ) + Complex.I * ((T₂ x t - T₂ x k : ℝ) : ℂ)) +
              2 * ((H₁ x k : ℂ) + Complex.I * (H₂ x k : ℂ))) ∧
        ∀ (w : Pos) (L H R W : ℝ), (w:ℝ) ≤ b →
          ForcingJet (g+1) w Ω Z c₁ L → ForcingJet (g+1) w Ω Z c₂ L →
          ForcingJet (g+1) w Ω Z H₁ H → ForcingJet (g+1) w Ω Z H₂ H →
          ForcingJet (g+1) w Ω Z T₁ R → ForcingJet (g+1) w Ω Z T₂ R →
          ForcingJet (g+1) w Ω Z carrier W →
          e.symm '' K ⊆ site.window i →
          (∀ a z, z ∈ site.obs a → (site.chart a).symm z ∈ e.symm '' K →
            e ((site.chart a).symm z) ∈ Z) →
          let rotated := (2:ℝ)^(g+1)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W)*R
          let cost := A * (|μ| * L) + D₀ * (H + |(1/2:ℝ)| * rotated)
          let price := packetTransitionPrice (site.transition (g-2)) g *
            ((max 1 (site.δ/(w:ℝ)))^g * (cost/(w:ℝ)))
          ∀ a z, z ∈ site.obs a →
            NativePacketBound (site.chart a) z g site.δ P.realField
              (if (site.chart a).symm z ∈ tsupport P.realField then price else 0) ∧
            NativePacketBound (site.chart a) z g site.δ P.imagField
              (if (site.chart a).symm z ∈ tsupport P.imagField then price else 0) := by
  obtain ⟨A,D₀,ha,hd,buy⟩ := exists_positive_harmonic_quadrature (M := M) (q := q)
    j met positive g cG G₀ Mrow R_B F₀ E₀ hcG hg hm hright hF hE
  refine ⟨A,D₀,ha,hd,?_⟩
  intro site i F smooth μ nonzero χ C carrier T₁ T₂ frame strength Ω Z K b hb op inside target
    compact buffer cutoff off hχ hc₁ hc₂ wave ht₁ ht₂ e G B c₁ c₂ H₁ H₂ Δ R₀ geo derivatives
  have chart := nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  let realRow := fun x ↦ (carrier x).re • T₁ x - (carrier x).im • T₂ x
  let imagRow := fun x ↦ (carrier x).im • T₁ x + (carrier x).re • T₂ x
  have re := Complex.reCLM.contDiff.comp_contDiffOn wave
  have im := Complex.imCLM.contDiff.comp_contDiffOn wave
  obtain ⟨U,su,ku,ru,pu⟩ := buy F smooth e chart μ nonzero χ (fun x ↦ (C x).1) realRow
    frame strength Ω Z K b hb op inside target compact buffer cutoff
    (fun x hx out ↦ by simp [realRow,(off x hx out).1,(off x hx out).2])
    hχ hc₁ ((re.smul ht₁).sub (im.smul ht₂)) geo derivatives
  obtain ⟨V,sv,kv,rv,pv⟩ := buy F smooth e chart μ nonzero χ (fun x ↦ (C x).2) imagRow
    frame strength Ω Z K b hb op inside target compact buffer cutoff
    (fun x hx out ↦ by simp [imagRow,(off x hx out).1,(off x hx out).2])
    hχ hc₂ ((im.smul ht₁).add (re.smul ht₂)) geo derivatives
  refine ⟨⟨U,V,su⟩,sv,ku,kv,?_,?_⟩
  · intro x hx u v t k strain
    dsimp only [strain]
    rw [ru x hx u v,rv x hx u v]
    apply Complex.ext <;> simp [realRow,imagRow,t,k,H₁,H₂,c₁,c₂,B,G,Complex.mul_re,Complex.mul_im] <;> ring
  intro w L H R W narrow cut₁ cut₂ stress₁ stress₂ row₁ row₂ osc window sample rotated cost price a z hz
  have reJet := ForcingJet.linear op inside Complex.reCLM osc
  have imJet := ForcingJet.linear op inside Complex.imCLM osc
  have left : ForcingJet (g+1) w Ω Z realRow rotated := by
    apply (ForcingJet.sub op inside (ForcingJet.product op inside reJet row₁)
      (ForcingJet.product op inside imJet row₂)).increase
    exact le_of_eq (by dsimp only [rotated]; ring)
  have right : ForcingJet (g+1) w Ω Z imagRow rotated := by
    apply (ForcingJet.add op inside (ForcingJet.product op inside imJet row₁)
      (ForcingJet.product op inside reJet row₂)).increase
    exact le_of_eq (by dsimp only [rotated]; ring)
  have realJet := (pu w L _ narrow cut₁
    (ForcingJet.sub op inside stress₁ (ForcingJet.scale op inside (1/2:ℝ) left))).1
  have imagJet := (pv w L _ narrow cut₂
    (ForcingJet.sub op inside stress₂ (ForcingJet.scale op inside (1/2:ℝ) right))).1
  exact ⟨site.harmonic_observed_native i su (ku.trans window) (narrow.trans hb) realJet
    (fun d y hy hit ↦ sample d y hy (ku hit)) a z hz,
    site.harmonic_observed_native i sv (kv.trans window) (narrow.trans hb) imagJet
    (fun d y hy hit ↦ sample d y hy (kv hit)) a z hz⟩

#print axioms exists_scale_free_normal_lift
#print axioms exists_positive_observed_pair
end ReachedNormal
end CriticalEmbedding.Convergence
end
