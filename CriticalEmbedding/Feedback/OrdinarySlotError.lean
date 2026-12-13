import CriticalEmbedding.Feedback.OrdinarySlotSolver
import CriticalEmbedding.Feedback.OwnerChartRows
import CriticalEmbedding.Feedback.ReturnedFields
import CriticalEmbedding.Feedback.SampledPrimaryReturn

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

section RegisteredSourceError
open GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

/-- A jet bought in offsets at width d becomes a jet at width d² in the
source chart, with exactly the same constant. -/
theorem registered_slot_from_offsets {J : ℕ} {Ω : Set X}
    (c : X) (d : Pos) (f : X → ℝ) (C : ℝ) :
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' Ω
    ForcingJet J d O O (f ∘ x) C →
    ForcingJet J (⟨(d:ℝ)^2,pow_pos d.2 2⟩ : Pos) Ω Ω f C := by
  intro x O jet
  let y := fun z : X => (d:ℝ)⁻¹ • (z-c)
  have inverse (z : X) : x (y z) = z := by
    dsimp only [x,y]
    rw [smul_smul,mul_inv_cancel₀ d.2.ne',one_smul]
    abel
  have into : MapsTo y Ω O := fun z hz => by
    change x (y z) ∈ Ω
    rwa [inverse]
  have smooth : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have reg : ContDiffOn ℝ ∞ f Ω := by
    apply (jet.smooth.comp smooth.contDiffOn into).congr
    intro z _
    simp only [Function.comp_apply,inverse]
  refine ⟨reg,reg.of_le (by simp),jet.budget.2.1,?_⟩
  intro k hk z hz
  have h := jet.budget.2.2 k hk (y z) (into hz)
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    f c (inv_ne_zero d.2.ne') k (y z)
  simp only [inv_inv] at scale
  change (d:ℝ)^k * ‖iteratedFDeriv ℝ k (fun a => f (c+(d:ℝ) • a)) (y z)‖ ≤ C at h
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg d.2.le _),← mul_assoc,← mul_pow] at h
  change ((d:ℝ)*(d:ℝ))^k * ‖iteratedFDeriv ℝ k f (x (y z))‖ ≤ C at h
  rw [inverse] at h
  change ((d:ℝ)^2)^k * ‖iteratedFDeriv ℝ k f z‖ ≤ C
  rwa [pow_two]

/-- The two terms from the actual ordinary solve are priced before the
offset substitution. Only tests of the fixed central kernel are needed.
The same real tensor supplies all derivative orders of the slot. -/
theorem MaterialHaarRoom.registered_slot_error
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (d : {s : ℝ // 0 < s}) (A B : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {κ : Type*} [DecidableEq κ] (l : κ) (φ : κ → X → ℝ)
    (center : X) {J : ℕ} {Ω : Set X} (opened : IsOpen Ω) (domain : Ω ⊆ N₁.domain)
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (fee : I → ℝ) (C Δ G R H : ℝ)
    (U V : M → Y) (phase : X → ℂ) (forcing hom : X → S →L[ℝ] ℂ) :
    let field := P.original j
    let pt := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let x := fun y ↦ c+(d:ℝ) • y
    let O := x ⁻¹' Ω
    let met := fun y ↦ N₁.metric (x y)
    let row := fun y ↦ N₁.row (x y)
    let proj := fun y ↦ metricKernelProjection (met y) (row y)
    let p₀ := metricKernelProjection (N₁.metric c) (N₁.row c)
    let back := p₀.codRestrict (N₁.row c).ker
      (metricKernelProjection_mem (N₁.metric c) (N₁.positive c (P.inDomain hc))
        (N₁.row c) (N₁.onto c (P.inDomain hc)))
    let R₀ := metricRowRightInverse (N₁.metric c) (N₁.row c)
    let read := fun i ↦ Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    let price := ∑ i, (2:ℝ)^J * (‖read i‖ * (‖back‖ * C)) * fee i
    let drift := ((2:ℝ)^J*Δ)^2 * ((2:ℝ)^J*C)
    let slot := fun u w => N₁.stress.symm (symmetricSquareProduct X u w)
    let delta := fun z v =>
      let p := metricKernelProjection (N₁.metric z) (N₁.row z)
      (p-p₀) (R₀ ((N₁.row z-N₁.row c) (p v)))
    let rem := fun u w y => P.ordinaryDoubleKernelRemainder j c y t
      (back (proj y (slot u w))) d A B a b χ
    let src := fun u w z => forcing z (slot u w)
    let shift := fun u w z => forcing z (delta z (slot u w))
    let shiftHom := fun u w z => hom z (delta z (slot u w))
    let principal := fun z u w => (phase z * src u w z).re
    let bill := doubleReturnResidualFee J G price R H drift
    let total := ‖Complex.reCLM‖ * bill * ‖normalMeanStressReader N₁.stress‖
    let width : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
    (∀ y ∈ O, φ l =ᶠ[𝓝 (x y)] fun z ↦ ξ (z-center)) →
    (∀ i, ForcingJet J d O O
      (fun y ↦ P.ordinaryDoubleKernelRemainder j c y t (basis i) d A B a b χ) (fee i)) →
    ForcingJet J d O O proj C → ForcingJet J d O O (fun y ↦ proj y-p₀) Δ →
    ForcingJet J d O O (phase ∘ x) G →
    ForcingJet J d O O (forcing ∘ x) R → ForcingJet J d O O (hom ∘ x) H →
    (∀ y u w : X, x y ∈ Ω →
      let strain := fun f => quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ f) (x y)
      (strain U : ℂ)+Complex.I*(strain V : ℂ)-phase (x y)*src u w (x y) =
        2*phase (x y)*rem u w y + phase (x y)*shift u w (x y) - 2*shiftHom u w (x y)) →
    0 ≤ total ∧ ∃ err : X → ChartForm X,
      ContDiffOn ℝ ∞ err Ω ∧
      (∀ z ∈ Ω, ∀ u w, quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z -
        principal z u w = err z u w) ∧
      (∀ k ≤ J, ∀ u w : X, ForcingJet k width Ω Ω (fun z => err z u w) (total * ‖u‖ * ‖w‖)) ∧
      (∀ z ∈ Ω, ∀ u w : X, err z u w =
        (2*phase z*rem u w ((d:ℝ)⁻¹ • (z-c)) + (phase z*shift u w z - 2*shiftHom u w z)).re) ∧
      let kernelPart := fun u w z => 2*phase z*rem u w ((d:ℝ)⁻¹ • (z-c))
      let driftPart := fun u w z => phase z*shift u w z - 2*shiftHom u w z
      ContMDiff IM 𝓘(ℝ,Y) ∞ F₁ → ContMDiff IM 𝓘(ℝ,Y) ∞ U →
      chart ∈ maximalAtlas IM ∞ M → Ω ⊆ chart.target → tsupport U ⊆ chart.symm '' Ω →
      ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M → ∀ u w z : X, z ∈ ob.target →
        deriv (fun r : ℝ => quarticPacketComponent ob u w
          (inducedMetric (I:=IM) (fun p => F₁ p + r • U p)) z) 0 / σ₁ -
          (observedIntegerCarrier chart ob Ω phase z * observedIntegerPrincipal chart ob Ω src u w z).re =
          (observedIntegerPrincipal chart ob Ω kernelPart u w z +
            observedIntegerPrincipal chart ob Ω driftPart u w z).re := by
  intro field pt ξ x O met row proj p₀ back R₀ read price drift slot delta rem src shift shiftHom
    principal bill total width affine fixed projection variation carrier load stress actual
  have op : IsOpen O := opened.preimage
    (show Continuous x from continuous_const.add (continuous_const.smul continuous_id))
  have into : MapsTo x O N₁.domain := fun _ hy => domain hy
  obtain ⟨hp,hd,kernel,slide⟩ := P.registered_remainder_moving_tests std j c hc t d A B a b χ hχ
    l φ center op (Subset.refl O) basis fee C Δ fixed affine into projection variation
  have nn : 0 ≤ bill := by
    have hg := carrier.budget.2.1
    have hr := load.budget.2.1
    have hh := stress.budget.2.1
    change 0 ≤ price at hp
    change 0 ≤ drift at hd
    dsimp only [bill,doubleReturnResidualFee]
    positivity
  let err := fun z => chartTensorField chart (linearStrain (I:=IM) σ₁ F₁ U) z -
    normalMeanStressReader N₁.stress (Complex.reCLM.comp (phase z • forcing z))
  have reading (z u w : X) :
      quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ U) z - principal z u w =
        err z u w := by rfl
  have parts := registered_harmonic_offset_parts F₁ U V σ₁ chart Ω c d.2 phase src rem shift shiftHom actual
  have formula (z : X) (hz : z ∈ Ω) (u w : X) : err z u w =
      (2*phase z*rem u w ((d:ℝ)⁻¹ • (z-c)) + (phase z*shift u w z - 2*shiftHom u w z)).re := by
    rw [← reading]
    have real := congrArg Complex.re (parts z hz u w)
    simpa only [principal,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero] using real
  have all (u w : X) : ForcingJet J width Ω Ω (fun z => err z u w) (total * ‖u‖ * ‖w‖) := by
    let q := slot u w
    have p := double_return_residual_jet op (Subset.refl O) (phase ∘ x) (rem u w)
      (forcing ∘ x) (hom ∘ x) (fun y => delta (x y) q) G price R H drift ‖q‖
      carrier (kernel q) load stress (slide q)
    have test := ForcingJet.linear op (Subset.refl O) Complex.reCLM p
    have bound : ‖Complex.reCLM‖ * (bill * ‖q‖) ≤ total * ‖u‖ * ‖w‖ := by
      calc
        _ ≤ ‖Complex.reCLM‖ * (bill * (‖normalMeanStressReader N₁.stress‖ * ‖u‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Endpoint.charged_pivot_slot_bound N₁.stress u w) nn) (norm_nonneg _)
        _ = _ := by dsimp only [total]; ring
    apply registered_slot_from_offsets c d (fun z => err z u w) (total * ‖u‖ * ‖w‖)
    apply ForcingJet.congr op (Subset.refl O) (test.increase bound)
    intro y hy
    change err (x y) u w = (2*phase (x y)*rem u w y +
      phase (x y)*shift u w (x y) - 2*shiftHom u w (x y)).re
    have inv : (d:ℝ)⁻¹ • (x y-c) = y := by
      dsimp only [x]
      rw [add_comm c,add_sub_cancel,smul_smul,inv_mul_cancel₀ d.2.ne',one_smul]
    rw [formula (x y) hy,inv,add_sub_assoc]
  refine ⟨mul_nonneg (mul_nonneg (norm_nonneg _) nn) (norm_nonneg _),err,?_,
    fun z _ => reading z,?_,formula,?_⟩
  · let b₀ := nativeSlotBasis n
    let f := fun z (i : Fin n × Fin n) => err z (b₀ i.1) (b₀ i.2)
    apply (registeredHarmonicSlot_smooth f (fun i j => (all (b₀ i) (b₀ j)).smooth)).congr
    intro z _
    apply registeredHarmonicSlots_ext
    intro i j
    rw [registeredHarmonicSlot_read] <;> rfl
  · intro k hk u w
    have p := all u w
    exact ⟨p.smooth,p.smooth.of_le (by simp),p.budget.2.1,
      fun q hq z hz => p.budget.2.2 q (hq.trans hk) z hz⟩
  · intro kernelPart driftPart sF sU he inside placed ob ho u w z hz
    exact registered_observed_harmonic_parts F₁ U V sF sU σ₁ chart ob he ho Ω inside placed
      phase src kernelPart driftPart parts u w z hz

#print axioms registered_slot_from_offsets
#print axioms MaterialHaarRoom.registered_slot_error
end RegisteredSourceError

section RegisteredSlotVelocity
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 4096

/-- The two geometry constants are fixed before choosing any spatial
profile, chart center, frequency or source sample. -/
def RegisteredSlotTariff (q : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (N : ℕ)
    (cG G₀ B₀ R₀ R_B F₀ E₀ A D₀ : ℝ) : Prop :=
  ∀ (G : X → Y) (μ : ℝ) (cut : X → X) (T : X → StrongDual ℝ S)
    (frame : X → CriticalEmbedding.E q →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    (Ω Z : Set X) (b : Pos), (b:ℝ) ≤ 1 → IsOpen Ω → Z ⊆ Ω →
    let B := physicalMaterialShapeRow j μ G frame strength
    let H := homogeneousStress j G cut
    PhysicalSourceRowGeometry j μ G frame strength Ω Z b b N cG G₀ R₀ R_B F₀ E₀ →
    (∀ x ∈ Z, ‖B x‖ ≤ B₀) →
    ∀ (w : Pos) (L R : ℝ), (w:ℝ) ≤ b →
      ForcingJet N w Ω Z cut L →
      ForcingJet N w Ω Z (fun x ↦ H x - (1/2 : ℝ) • T x) R →
      let cost := A * (|μ| * L) + D₀ * R
      ForcingJet N w Ω Z (registeredSlotVector j met μ G frame strength cut T) cost

theorem registeredSlotNarrow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {N : ℕ} {b w : Pos} {Ω Z : Set X} {C : ℝ}
    (le : (w : ℝ) ≤ b) (jet : ForcingJet N b Ω Z f C) :
    ForcingJet N w Ω Z f C := by
  simpa only [max_eq_left ((div_le_one b.property).2 le),one_pow,one_mul] using
    jet.change_width (v := w) (le_refl N) (Subset.refl Ω) (Subset.refl Z)

theorem exists_registered_slot_tariff (q : ℕ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (N : ℕ) (cG G₀ B₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hB : 0 ≤ B₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧ RegisteredSlotTariff q j met N cG G₀ B₀ R₀ R_B F₀ E₀ A D₀ := by
  let a := (2:ℝ)^N
  let tangent := a*G₀*slowInverseMajorant cG⁻¹ (a*G₀^2) N
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : 0 ≤ tangent := mul_nonneg (mul_nonneg ha hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (mul_nonneg ha (sq_nonneg _)) N)
  obtain ⟨s,hs,normal⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet
    (k := q) j N B₀ R₀ R_B F₀ E₀ hB hR hright hF hE
  let Mrow := B₀ + ‖Coefficients.ReachedShape.assembleShapeRows q j‖ * R₀
  obtain ⟨p,hp,projection⟩ := exists_metricKernelProjection_field_jet_price
    (n := n) (W := CriticalEmbedding.E q) met positive R_B Mrow N
  let I := ContinuousLinearMap.id ℝ S
  refine ⟨a*tangent,a*s*(a*(‖I‖+p)),mul_nonneg ha ht,
    mul_nonneg (mul_nonneg ha hs) (mul_nonneg ha (add_nonneg (norm_nonneg _) hp)),?_⟩
  intro G μ cut T frame strength Ω Z b hb op inside B H geo zero
  let riesz := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let sectionR := fun x ↦ metricRowRightInverse riesz (B x)
  have right (x : X) (hx : x ∈ Ω) : RightInverse (sectionR x) (B x) :=
    metricRowRightInverse_rightInverse riesz (fun _ h ↦ real_inner_self_pos.mpr h) (B x) (geo.onto x hx)
  have row : ForcingJet N b Ω Z B Mrow := primary_material_row_jet j geo op inside hb hR hB zero
  have proj := projection b Ω Z B op inside geo.onto geo.rowSmooth
    (fun k _ hk ↦ row.budget.2.2 k hk)
    (fun x hx ↦ ⟨sectionR x,ContinuousLinearMap.ext (right x (inside hx)),geo.inverse x hx⟩)
  have complement := ForcingJet.sub op inside (ForcingJet.const I) proj
  obtain ⟨_,_,transfer⟩ := exists_metricRowRightInverse_transfer_price (W := CriticalEmbedding.E q) met positive
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := geo.smooth.fderiv_of_isOpen op (by simp)
  obtain ⟨sr,paid⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) Ω Z op inside reg geo.immersion N b cG G₀ b.property hcG hg geo.gram
    (fun k hk x hx ↦ by rw [norm_iteratedFDeriv_fderiv]; exact geo.position k hk x hx)
  have lift : ForcingJet N b Ω Z (fun x ↦ freeGramRightInverse (fderiv ℝ G x)) tangent :=
    ⟨sr,sr.of_le (by simp),ht,paid⟩
  have synth := normal b hb μ cG G₀ G frame strength Ω Z op inside geo zero
  intro w L R narrow cov err cost
  have tang := ForcingJet.bilinear op inside (ContinuousLinearMap.id ℝ (X →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le (registeredSlotNarrow narrow lift) (ForcingJet.scale op inside μ cov)
  have reduced := ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ S S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ S S ℝ) err (registeredSlotNarrow narrow complement)
  have corrected := ForcingJet.bilinear op inside (ContinuousLinearMap.id ℝ (StrongDual ℝ S →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le (registeredSlotNarrow narrow synth) reduced
  have total := ForcingJet.add op inside tang corrected
  have fee : a*tangent*(|μ| *L) + a*s*(a*R*(‖I‖+p)) ≤ cost := by
    dsimp only [cost]
    exact le_of_eq (by ring)
  apply ForcingJet.congr op inside (total.increase fee)
  intro x hx
  change freeGramRightInverse (fderiv ℝ G x) (μ • cut x) +
    frame x (strength x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
      ((H x - (1/2 : ℝ) • T x).comp (metricRowRightInverse met (B x))))) = _
  rw [(transfer (B x) (sectionR x) (right x hx)).2.1] <;> rfl

/-- Restrict to a covered source ball. A positive row derivative recovers
one full ratio w/ell even when the geometry was bought at a larger scale. -/
theorem registered_slot_geometry {q N J : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {G : X → Y} {μ : ℝ} {frame : X → CriticalEmbedding.E q →L[ℝ] Y}
    {strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q}
    {Ω Z O : Set X} {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (op : O ⊆ Ω) (sample : O ⊆ Z) (order : J ≤ N) (pos : 0 < ell) (w : Pos) :
    let p := (max 1 ((w:ℝ)/ell))^J
    PhysicalSourceRowGeometry j μ G frame strength O O w w J cG (p*|G₀|)
      (p*|R₀*Δ| / ell) |R_B| (p*|F₀|) (p*|E₀|) := by
  intro p
  have hn : 0 ≤ p := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have scale (k : ℕ) (hk : k ≤ J) : (w:ℝ)^k ≤ p * ell^k := by
    have bound : ((w:ℝ)/ell)^k ≤ p :=
      (pow_le_pow_left₀ (div_nonneg w.2.le pos.le) (le_max_right _ _) k).trans
        (pow_le_pow_right₀ (le_max_left _ _) hk)
    rw [div_pow] at bound
    exact (div_le_iff₀ (pow_pos pos _)).mp bound
  have pay (k : ℕ) (hk : k ≤ J) {r B : ℝ} (hr : 0 ≤ r) (bill : ell^k*r ≤ B) :
      (w:ℝ)^k*r ≤ p*|B| := by
    calc
      _ ≤ p*ell^k*r := mul_le_mul_of_nonneg_right (scale k hk) hr
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (bill.trans (le_abs_self _)) hn
  refine ⟨geo.smooth.mono op,fun x hx => geo.immersion x (op hx),fun x hx => geo.gram x (sample hx),
    fun k hk x hx => pay k hk (norm_nonneg _) (geo.position k (hk.trans order) x (sample hx)),
    geo.rowSmooth.mono op,fun x hx => geo.onto x (op hx),fun x hx => geo.reading x (op hx),
    fun x hx => geo.normal x (op hx),fun i => (geo.components i).mono op,?_,
    geo.frameSmooth.mono op,geo.strengthSmooth.mono op,
    fun x hx => (geo.inverse x (sample hx)).trans (le_abs_self _),?_⟩
  · intro k hk le x hx
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have old := geo.rows (l+1) hk (le.trans order) x (sample hx)
    rw [← Finset.mul_sum,pow_succ] at old ⊢
    have first := mul_le_mul_of_nonneg_right (scale l (by omega)) w.2.le
    refine (mul_le_mul_of_nonneg_right first (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).trans ?_
    have paid := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (old.trans (le_abs_self _)) hn) w.2.le
    apply le_of_mul_le_mul_right _ pos
    rw [mul_right_comm (p*|R₀*Δ| / ell) (w:ℝ) ell,div_mul_cancel₀ _ pos.ne']
    exact le_trans (le_of_eq (by ring)) paid
  · intro k hk x hx
    have old := geo.frameJets k (hk.trans order) x (sample hx)
    exact ⟨pay k hk (norm_nonneg _) old.1,pay k hk (norm_nonneg _) old.2⟩

def registeredSlotStressFee (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ)
    (w : Pos) (cG G₀ L : ℝ) : ℝ :=
  let axis := EuclideanSpace.basisFun (Fin n) ℝ
  let dual := fun i ↦ InnerProductSpace.toDual ℝ X (axis i)
  let read := fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (axis i) : StrongDual ℝ X →L[ℝ] ℝ)
  let slot := fun i ↦ ‖(EuclideanSpace.proj i : X →L[ℝ] ℝ)‖ * L
  let R := (2:ℝ)^N*G₀*slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
  let D₀ := ‖integerFeedbackStressRead j‖*((2:ℝ)^N*R*(G₀/(w:ℝ)))
  ∑ i, ((2:ℝ)^N*slot i*(D₀*‖axis i‖) + ∑ l, (2:ℝ)^N*(‖read l‖*(slot i/(w:ℝ)))*
    ‖mixedStressCovector j (dual l) (dual i)‖)

/-- The same two fields carry the price at the natural width and at the
profile width. The explicit change of scale is made only at the end. -/
theorem RegisteredSlotRepresentatives.paid
    {q ord m : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
    {G : X → Y} {μ : ℝ} {frame : X → CriticalEmbedding.E q →L[ℝ] Y}
    {strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q}
    {Ω O Z : Set X} {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    {e : OpenPartialHomeomorph M X} {χ : X → ℝ} {c : X} {d : Pos}
    {β : Fin 2 → StrongDual ℝ X} {carrier : X → ℂ}
    {A B : SchwartzMap X ℂ} {a b : SchwartzMap X (StrongDual ℝ X)}
    {T₁ T₂ : X → StrongDual ℝ S} {U V : M → Y}
    (fields : RegisteredSlotRepresentatives j met μ G frame strength e Ω χ
      (ordinaryReturnCovectors c d β carrier A B a b) carrier T₁ T₂ U V)
    (geo : PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ ord cG G₀ R₀ R_B F₀ E₀)
    (opened : IsOpen O) (inside : O ⊆ Ω) (sample : O ⊆ Z)
    (order : m+4 ≤ ord) (pos : 0 < ell) (hcG : 0 < cG)
    {B₀ K W R : ℝ} (zero : ∀ z ∈ O, ‖physicalMaterialShapeRow j μ G frame strength z‖ ≤ B₀)
    (w : Pos) (small : (w:ℝ) ≤ 1) (narrow : (w:ℝ) ≤ d)
    (mask : ForcingJet (m+4) w O O χ K) (osc : ForcingJet (m+4) w O O carrier W)
    (rows₁ : ForcingJet (m+3) w O O T₁ R) (rows₂ : ForcingJet (m+3) w O O T₂ R) :
    let p := (max 1 ((w:ℝ)/ell))^(m+4)
    let L := registeredSlotProfileFee (m+4) d β A B a b K W
    let H := registeredSlotStressFee j (m+3) w cG (p*|G₀|) L
    let rotated := (2:ℝ)^(m+3)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W)*R
    ∀ α γ, RegisteredSlotTariff q j met (m+3) cG (p*|G₀|) B₀
      (p*|R₀*Δ| / ell) |R_B| (p*|F₀|) (p*|E₀|) α γ →
    let fee := α*(|μ| * L) + γ*(H + |(1/2:ℝ)| * rotated)
    let atProfile := (max 1 ((d:ℝ)/(w:ℝ)))^(m+3)*fee
    ForcingJet (m+3) w O O (U ∘ (e.symm : X → M)) fee ∧
    ForcingJet (m+3) w O O (V ∘ (e.symm : X → M)) fee ∧
    ForcingJet (m+3) d O O (U ∘ (e.symm : X → M)) atProfile ∧
    ForcingJet (m+3) d O O (V ∘ (e.symm : X → M)) atProfile := by
  intro p L H rotated α γ tariff fee atProfile
  have geom := registered_slot_geometry geo inside sample order pos w
  have sub := Subset.refl O
  have hg : 0 ≤ p*|G₀| := mul_nonneg
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) (abs_nonneg _)
  let cov := ordinaryReturnCovectors c d β carrier A B a b
  let cut₁ := fun z ↦ χ z • (cov z).1
  let cut₂ := fun z ↦ χ z • (cov z).2
  have cuts : ForcingJet (m+4) w O O cut₁ L ∧ ForcingJet (m+4) w O O cut₂ L :=
    ForcingJet.harmonic_cut_profiles opened sub narrow c β A B a b mask osc
  have connection := PhysicalSourceRowGeometry.harmonic_connection (N:=m+3) (b:=w) (w:=w)
    geom opened sub hcG hg le_rfl
  have stress (f : X → X) (jet : ForcingJet (m+4) w O O f L) :
      ForcingJet (m+3) w O O (homogeneousStress j G f) H :=
    ForcingJet.harmonic_covector_stress j G opened sub jet
      (fun i => connection (EuclideanSpace.basisFun (Fin n) ℝ i))
  have wave : ForcingJet (m+3) w O O carrier W :=
    ⟨osc.smooth,osc.smooth.of_le (by simp),osc.budget.2.1,
      fun k hk => osc.budget.2.2 k (hk.trans (Nat.le_succ _))⟩
  let realRow := fun z ↦ (carrier z).re • T₁ z - (carrier z).im • T₂ z
  let imagRow := fun z ↦ (carrier z).im • T₁ z + (carrier z).re • T₂ z
  have reJet := ForcingJet.linear opened sub Complex.reCLM wave
  have imJet := ForcingJet.linear opened sub Complex.imCLM wave
  have left : ForcingJet (m+3) w O O realRow rotated := by
    apply (ForcingJet.sub opened sub (ForcingJet.product opened sub reJet rows₁)
      (ForcingJet.product opened sub imJet rows₂)).increase
    exact le_of_eq (by dsimp only [rotated]; ring)
  have right : ForcingJet (m+3) w O O imagRow rotated := by
    apply (ForcingJet.add opened sub (ForcingJet.product opened sub imJet rows₁)
      (ForcingJet.product opened sub reJet rows₂)).increase
    exact le_of_eq (by dsimp only [rotated]; ring)
  have pay (cut : X → X) (T : X → StrongDual ℝ S) (f : M → Y)
      (formula : EqOn (f ∘ (e.symm : X → M)) (registeredSlotVector j met μ G frame strength cut T) Ω)
      (jet : ForcingJet (m+4) w O O cut L) (row : ForcingJet (m+3) w O O T rotated) :
      ForcingJet (m+3) w O O (f ∘ (e.symm : X → M)) fee := by
    have low : ForcingJet (m+3) w O O cut L :=
      ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
        fun k hk => jet.budget.2.2 k (hk.trans (Nat.le_succ _))⟩
    exact ForcingJet.congr opened sub
      (tariff G μ cut T frame strength O O w small opened sub (geom.lower (Nat.le_succ _))
        zero w L _ le_rfl low (ForcingJet.sub opened sub (stress cut jet)
          (ForcingJet.scale opened sub (1/2:ℝ) row))) (formula.mono inside)
  have r := pay cut₁ realRow U fields.1 cuts.1 left
  have i := pay cut₂ imagRow V fields.2 cuts.2 right
  exact ⟨r,i,r.change_width (v:=d) (le_refl _) sub sub,i.change_width (v:=d) (le_refl _) sub sub⟩

#print axioms exists_registered_slot_tariff
#print axioms registered_slot_geometry
#print axioms RegisteredSlotRepresentatives.paid
end RegisteredSlotVelocity

section RegisteredPhysicalSlotSolve
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference SignedPencils.P04 Endpoint.InvoicePrimitives GlobalEmbedding.Upgrade
open SliceCoordinates Incidence.ActualCopies DirectedMasterFunding Matrix
open scoped AtlasParameterInstances
open scoped TensorProduct ComplexConjugate InnerProductSpace
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 4096
variable [DecidableEq L]

/-- A support certificate for the original fields. The auxiliary scalar is
identically one on the entire old cutoff support, so neither field changes. -/
theorem registered_solved_slot_cutoff (e : OpenPartialHomeomorph M X)
    (c : X) (r : ℝ) (χ : X → ℝ) (compact : HasCompactSupport χ)
    (sub : tsupport χ ⊆ ball c r) (seen : tsupport χ ⊆ e.target)
    (W : QuarticModeField n M) (real : tsupport W.realField ⊆ e.symm '' tsupport χ)
    (imag : tsupport W.imagField ⊆ e.symm '' tsupport χ) :
    RegisteredCutoffMode e c r W := by
  obtain ⟨θ,Z,_,_,held,_,_,core,one⟩ := Smoothing.exists_buffer_cutoff compact isOpen_ball sub
  have same (f : M → Y) (hf : tsupport f ⊆ e.symm '' tsupport χ) (y : X) (hy : y ∈ e.target) :
      f (e.symm y) = θ y • f (e.symm y) := by
    by_cases hit : e.symm y ∈ tsupport f
    · obtain ⟨z,hz,back⟩ := hf hit
      have eq : z = y := by
        simpa only [e.right_inv (seen hz),e.right_inv hy] using congrArg (e : M → X) back
      rw [← eq,show θ z = 1 from one (core hz),one_smul]
    rw [image_eq_zero_of_notMem_tsupport hit,smul_zero]
  refine ⟨θ,W.realField ∘ (e.symm : X → M),W.imagField ∘ (e.symm : X → M),held,
    fun y hy => ⟨same _ real y hy,same _ imag y hy⟩,?_⟩
  intro p hp
  have outside : p ∉ e.symm '' tsupport χ := by
    rintro ⟨z,hz,rfl⟩
    exact hp (e.map_target (seen hz))
  exact ⟨image_eq_zero_of_notMem_tsupport (fun h => outside (real h)),
    image_eq_zero_of_notMem_tsupport (fun h => outside (imag h))⟩

section RegisteredFoldedPrice

@[reducible] private local instance registeredPriceFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredPriceFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- The native grid mask is priced once per atlas and order. Both signs of the
same resonance are read in the source chart. Its self-transition is the identity
on the sampling ball, so the price has no chart-change factor. -/
theorem registered_physical_folded_source_price (site : Site) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (origins : L → X) (mesh : Pos) (o : L) (idx : Fin n → ℤ)
      (j : S ≃ₗ[ℝ] SymmetricSquare X)
      {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
      {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
      (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
      (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
      (label : κ →₀ ℤ) (grade : Fin 3) (d : Pos)
      (a : Option (Fin A₀.count) → ℝ) (b : Option (Fin B₀.count) → ℝ)
      (c : Option (Fin C₀.count) → ℝ),
    let chart := site.chart o
    let source := nativeGridMaskExtension site.atlas site.center site.scale origins mesh o idx
    let ball₀ := ball (nativeGridCenter (origins o) mesh idx) (materialGridRadius n mesh)
    let w : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
    let Q := quarticSourcePrice ka kb kc N a b c
    let grid := (max 1 ((w:ℝ)/(mesh:ℝ)))^N*C
    let rowFee := (2:ℝ)^N*grid*(‖integerFeedbackStressRead j‖*(Q label grade+Q (-label) grade))
    let rows := quarticFoldedSourceRows j ka kb kc chart chart label grade source
    (mesh:ℝ) ≤ 1 →
    (physicalGridSourceBody site.atlas site.center site.scale origins mesh o idx).Nonempty →
    2*materialGridRadius n mesh ≤ site.atlas.radius →
    FullVelocityJetTable pa chart N w ball₀ ball₀ a →
    (1 ≤ grade.val → FullVelocityJetTable pb chart N w ball₀ ball₀ b) →
    (2 ≤ grade.val → FullVelocityJetTable pc chart N w ball₀ ball₀ c) →
    ForcingJet N w ball₀ ball₀ rows.1 rowFee ∧ ForcingJet N w ball₀ ball₀ rows.2 rowFee := by
  obtain ⟨C,paid⟩ := exists_physicalGridMask_prices site.atlas N
  refine ⟨C,C.2,?_⟩
  intro origins mesh o idx j κ inst A₀ B₀ C₀ pa pb pc ka kb kc label grade d a b c
    chart source ball₀ w Q grid rowFee rows small live fits first second third
  have op : IsOpen ball₀ := isOpen_ball
  have obs : ball₀ ⊆ site.atlas.observationSet site.center site.scale o :=
    ball_subset_closedBall.trans (physicalGrid_closedBall_observed site origins mesh o idx live fits)
  have target : ball₀ ⊆ chart.target :=
    obs.trans (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _)
  have ext := nativeGridMaskExtension_spec site.atlas site.center site.scale origins mesh o idx site.smallScale
  have mask : ForcingJet N w ball₀ ball₀ source grid :=
    ForcingJet.congr op Subset.rfl
      (paid site.center site.scale site.smallScale origins mesh small w o idx ball₀ ball₀ op target Subset.rfl obs)
      (fun z hz => (ext.2.2 z (target hz)).eq_of_nhds)
  have binary := fun t => quarticIntegerBinary_jet ka kb kc chart N w ball₀ ball₀ op Subset.rfl
    a b c t grade first second third
  have left := ForcingJet.product op Subset.rfl mask (ForcingJet.linear op Subset.rfl
    (integerFeedbackStressRead j) (ForcingJet.add op Subset.rfl (binary label).1 (binary (-label)).1))
  have right := ForcingJet.product op Subset.rfl mask (ForcingJet.linear op Subset.rfl
    (integerFeedbackStressRead j) (ForcingJet.sub op Subset.rfl (binary (-label)).2 (binary label).2))
  rw [add_comm (quarticSourcePrice ka kb kc N a b c (-label) grade)
    (quarticSourcePrice ka kb kc N a b c label grade)] at right
  let H := fun t z => quarticIntegerBinary ka kb kc chart z t grade
  let path := (chart : M → X) ∘ (chart.symm : X → M)
  have same (z : X) (hz : z ∈ ball₀) :
      rows.1 z = source z • integerFeedbackStressRead j ((H label z).1 + (H (-label) z).1) ∧
      rows.2 z = source z • integerFeedbackStressRead j ((H (-label) z).2 - (H label z).2) := by
    have eq : path =ᶠ[𝓝 z] id := (chart.open_target.mem_nhds (target hz)).mono fun y hy => chart.right_inv hy
    have df : fderiv ℝ path z = ContinuousLinearMap.id ℝ X := eq.fderiv_eq.trans fderiv_id
    change source z • integerFeedbackStressRead j (((H label (path z)).1 + (H (-label) (path z)).1).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _ ∧
      source z • integerFeedbackStressRead j (((H (-label) (path z)).2 - (H label (path z)).2).bilinearComp
      (fderiv ℝ path z) (fderiv ℝ path z)) = _
    rw [df,eq.eq_of_nhds]
    exact ⟨rfl,rfl⟩
  exact ⟨ForcingJet.congr op Subset.rfl left (fun z hz => (same z hz).1),
    ForcingJet.congr op Subset.rfl right (fun z hz => (same z hz).2)⟩

/-- The two folded rows also pay for the complex source in the strain
estimate on the offset ball. The derivative and the offset weight each
supply one factor of d per order. -/
theorem registered_folded_offset_price {m N : ℕ} (le : m ≤ N) (c : X) (d : Pos)
    {B : Set X} (op : IsOpen B) {p q : X → StrongDual ℝ S} {C : ℝ} :
    let w : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' B
    let forcing := fun z => Complex.ofRealCLM.comp (p z) + Complex.I • (Complex.ofRealCLM.comp (q z))
    let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
    let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    ForcingJet N w B B p C → ForcingJet N w B B q C →
    ForcingJet m d O O (forcing ∘ x) (‖re‖*C+‖im‖*C) := by
  intro w x O forcing re im real imag
  have paid : ForcingJet N w B B forcing (‖re‖*C+‖im‖*C) :=
    ForcingJet.add op Subset.rfl (ForcingJet.linear op Subset.rfl re real)
      (ForcingJet.linear op Subset.rfl im imag)
  have affine : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul (d:ℝ))
  have smooth : ContDiffOn ℝ ∞ (forcing ∘ x) O :=
    paid.smooth.comp affine.contDiffOn (fun _ hz => hz)
  refine ⟨smooth,smooth.of_le (by simp),paid.budget.2.1,?_⟩
  intro k hk y hy
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    forcing c (inv_ne_zero d.2.ne') k y
  simp only [inv_inv] at scale
  change (d:ℝ)^k * ‖iteratedFDeriv ℝ k (fun z => forcing (c+(d:ℝ) • z)) y‖ ≤ _
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg d.2.le _),← mul_assoc,← mul_pow,← sq]
  exact paid.budget.2.2 k (hk.trans le) (x y) hy

#print axioms registered_physical_folded_source_price
#print axioms registered_folded_offset_price

end RegisteredFoldedPrice

section RegisteredKernelPrice

open scoped Classical

/-- Extend only the three coefficient functions. The Taylor derivative at
the centre and every sample in the source ball are the original readings. -/
structure RegisteredOffsetExtension (c : X) (U : Set X) (b : Pos) (J : ℕ) (K : ℝ)
    (raw : (X → ℂ) × (Fin n → X → ℂ) × (X → ℂ)) where
  sym : (X → ℂ) × (Fin n → X → ℂ) × (X → ℂ)
  principal : ContDiff ℝ ∞ sym.1
  direction : ∀ i, ContDiff ℝ ∞ (sym.2.1 i)
  connection : ContDiff ℝ ∞ sym.2.2
  paid : OrdinaryOffsetCoefficientPrice b J K sym.1 sym.2.1 sym.2.2
  center : sym.1 =ᶠ[𝓝 c] raw.1
  fixed : ∀ i, sym.2.1 i c = raw.2.1 i c
  samples : ∀ x ∈ U, sym.1 x = raw.1 x ∧ (∀ i, sym.2.1 i x = raw.2.1 i x) ∧ sym.2.2 x = raw.2.2 x

theorem RegisteredOffsetExtension.read {c : X} {U : Set X} {b : Pos} {J : ℕ} {K : ℝ}
    {r : (X → ℂ) × (Fin n → X → ℂ) × (X → ℂ)} (e : RegisteredOffsetExtension c U b J K r)
    (f : SchwartzMap X ℂ) (d : Pos) (y : X) (hy : c+(d:ℝ) • y ∈ U) :
    ordinaryOffsetRemainder d 2 c e.sym.1 e.sym.2.1 e.sym.2.2 f y =
      ordinaryOffsetRemainder d 2 c r.1 r.2.1 r.2.2 f y := by
  obtain ⟨a,p,g⟩ := e.samples _ hy
  simp only [ordinaryOffsetRemainder,materialFirstDifference,materialSecondDifference,
    a,p,g,e.center.eq_of_nhds,e.center.fderiv_eq,e.fixed]

theorem registeredKernelPull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {d : Pos} {U : Set X} {f : X → V} {C : ℝ} (c : X) (small : (d:ℝ) ≤ 1)
    (jet : ForcingJet J d U U f C) :
    let x := fun y : X => c+(d:ℝ) • y
    ForcingJet J d (x ⁻¹' U) (x ⁻¹' U) (f ∘ x) C := by
  intro x
  have sx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul (d:ℝ))
  have sm : ContDiffOn ℝ ∞ (f ∘ x) (x ⁻¹' U) := jet.smooth.comp sx.contDiffOn (fun _ h => h)
  refine ⟨sm,sm.of_le (by simp),jet.budget.2.1,?_⟩
  intro i hi y hy
  change (d:ℝ)^i*‖iteratedFDeriv ℝ i (fun z => f (c+(d:ℝ) • z)) y‖ ≤ C
  rw [registered_affine_jet_norm f c d i y]
  exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg d.2.le _) (norm_nonneg _))
    (pow_le_one₀ d.2.le small)).trans (jet.budget.2.2 i hi (x y) hy)

theorem registeredKernelUnit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {d : Pos} {U : Set X} {f : X → V} {C : ℝ} (c : X)
    (jet : ForcingJet J d U U f C) :
    let x := fun y : X => c+(d:ℝ) • y
    ForcingJet J ⟨1,zero_lt_one⟩ (x ⁻¹' U) (x ⁻¹' U) (f ∘ x) C := by
  intro x
  have sx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul (d:ℝ))
  have sm : ContDiffOn ℝ ∞ (f ∘ x) (x ⁻¹' U) := jet.smooth.comp sx.contDiffOn (fun _ h => h)
  refine ⟨sm,sm.of_le (by simp),jet.budget.2.1,?_⟩
  intro i hi y hy
  change (1:ℝ)^i*‖iteratedFDeriv ℝ i (fun z => f (c+(d:ℝ) • z)) y‖ ≤ C
  rw [one_pow,one_mul,registered_affine_jet_norm f c d i y]
  exact jet.budget.2.2 i hi (x y) hy

private theorem registeredKernelJet {J : ℕ} {d : Pos} {O : Set X} {f : X → ℂ} {R : ℝ}
    (small : (d:ℝ) ≤ 1) (smooth : ContDiffOn ℝ ∞ f O)
    (paid : ∀ l ≤ J, ∀ y ∈ O, ‖y‖^0 * ‖iteratedFDeriv ℝ l f y‖ ≤ R) :
    ForcingJet J d O O f (max 0 R) := by
  refine ⟨smooth,smooth.of_le (by simp),le_max_left _ _,?_⟩
  intro l hl y hy
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ d.2.le small)).trans
  exact le_max_of_le_right (by simpa only [pow_zero,one_mul] using paid l hl y hy)

theorem registeredKernelColumns
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Fin 2 → StrongDual ℝ X)
    (k : X → S) (χ : X → ℝ) (c : X) {J : ℕ} {U : Set X} {d b bχ : Pos} {C T K : ℝ}
    (op : IsOpen U) (fit : (d:ℝ) ≤ b) (small : (b:ℝ) ≤ 1) (hk : 0 ≤ K)
    (fits : (d:ℝ) ≤ bχ) (cut : ForcingJet (J+1) bχ U U χ C) (test : ForcingJet J d U U k T)
    (raw : ℝ → (X → ℂ) × (Fin n → X → ℂ) × (X → ℂ))
    (pos : RegisteredOffsetExtension c U b J K (raw 1))
    (neg : RegisteredOffsetExtension c U b J K (raw (-1)))
    (A B : SchwartzMap X ℂ) {price gap size : ℝ} (hp : 0 ≤ price) (hs : 0 ≤ size) (pg : 0 < gap)
    (priced : ordinarySchwartzRectangle n J A + ordinarySchwartzRectangle n J B ≤ price*(1+gap⁻¹)*size) :
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let rem := fun s => ordinaryOffsetRemainder d 2 c (raw s).1 (raw s).2.1 (raw s).2.2
    let read := fun s y => registeredCutRead j β k χ s (x y)
    let off := (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*
      (size*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K*price)*(2:ℝ)^J*((d:ℝ)/b*(1+gap⁻¹))))
    let grad := size*((2:ℝ)^J*registeredCutCost j β J C T*price*((d:ℝ)/bχ*(1+gap⁻¹)))
    ForcingJet J ⟨1,zero_lt_one⟩ O O (fun y => (χ (x y):ℂ)*(rem 1 A y+rem (-1) B y) +
      ((d:ℝ):ℂ)*(A y*read 1 y+B y*read (-1) y)) (max 0 off + max 0 grad) := by
  intro x O rem read off grad
  have tiny := fit.trans small
  have sx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul (d:ℝ))
  have oo : IsOpen O := op.preimage sx.continuous
  let plus := ordinaryOffsetRemainder d 2 c pos.sym.1 pos.sym.2.1 pos.sym.2.2 A
  let minus := ordinaryOffsetRemainder d 2 c neg.sym.1 neg.sym.2.1 neg.sym.2.2 B
  have sp : ContDiff ℝ ∞ plus := registered_offset_smooth d c _ _ _ A pos.principal pos.direction pos.connection
  have sn : ContDiff ℝ ∞ minus := registered_offset_smooth d c _ _ _ B neg.principal neg.direction neg.connection
  have scalar := registeredKernelPull c tiny (ForcingJet.linear op Subset.rfl Complex.ofRealCLM
    (registered_smaller_width fits (registered_lower_jet cut)))
  have first : ForcingJet J ⟨1,zero_lt_one⟩ O O (fun y => (χ (x y):ℂ)*(plus y+minus y)) (max 0 off) := by
    refine registeredKernelJet (d:=⟨1,zero_lt_one⟩) le_rfl (scalar.smooth.mul (sp.add sn).contDiffOn) ?_
    intro l hl y hy
    exact registered_cut_offset_rectangle J c d b bχ K fit small hk χ op Subset.rfl fits
      (registered_lower_jet cut) pos.sym neg.sym pos.principal pos.direction pos.connection
      neg.principal neg.direction neg.connection pos.paid neg.paid A B hp hs pg priced
      le_rfl 0 l (Nat.zero_le _) hl y hy
  let total := fun y => ((d:ℝ):ℂ)*(A y*read 1 y+B y*read (-1) y)
  have smooth : ContDiffOn ℝ ∞ total O := by
    have reg (s : ℝ) (hs : |s| = 1) :
        ContDiffOn ℝ ∞ (fun y => ((d:ℝ):ℂ)*read s y) O :=
      (registeredKernelPull c tiny (registered_cut_read_jet j β k χ s hs op Subset.rfl fits cut test)).smooth
    apply ((A.smooth'.contDiffOn.mul (reg 1 (by norm_num))).add
      (B.smooth'.contDiffOn.mul (reg (-1) (by norm_num)))).congr
    intro y _
    dsimp only [total]
    change ((d:ℝ):ℂ)*(A y*read 1 y+B y*read (-1) y) = A y*(((d:ℝ):ℂ)*read 1 y) + B y*(((d:ℝ):ℂ)*read (-1) y)
    ring
  have second : ForcingJet J ⟨1,zero_lt_one⟩ O O total (max 0 grad) := by
    refine registeredKernelJet (d:=⟨1,zero_lt_one⟩) le_rfl smooth ?_
    intro l hl y hy
    exact registered_cut_columns_rectangle j β k χ c op Subset.rfl fits cut test A B hp hs priced
      le_rfl 0 l (Nat.zero_le _) hl y hy
  apply ForcingJet.congr oo Subset.rfl (ForcingJet.add oo Subset.rfl first second)
  intro y hy
  change _ = (χ (x y):ℂ)*(plus y+minus y) + total y
  unfold plus minus
  rw [pos.read A d y hy,neg.read B d y hy]
  <;> rfl

local notation "axisK" => EuclideanSpace.basisFun (Fin n) ℝ

/-- The moving kernel contributes its difference from the central test.
The connection term carries an additional factor d after differentiation. -/
def registeredComplementFee (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X)
    (J : ℕ) (d : Pos) (C T shift : ℝ) (H : Fin n → ℝ) (A : ℝ) : ℝ :=
  let drift := ‖ξ‖*((2:ℝ)^J*(‖contractionKernelCovectorOperator j.toLinearMap‖*A)*shift)
  (2:ℝ)^J*‖Complex.I*2‖*(‖Complex.ofRealCLM‖*((2:ℝ)^J*C*drift)) +
    ‖Complex.ofRealCLM‖*(|(d:ℝ)| * (registeredDisplacementCost j J C T H*A))

theorem registeredKernelComplement (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y)
    (ξ : StrongDual ℝ X) (k : X → S) (q : S) (χ : X → ℝ) (c : X)
    {J : ℕ} {d : Pos} {U : Set X} {C T shift : ℝ} {H : Fin n → ℝ}
    (op : IsOpen U) (_small : (d:ℝ) ≤ 1)
    (test : ForcingJet J d U U k T) (moving : ForcingJet J d U U (fun z => k z-q) shift)
    (cut : ForcingJet (J+1) d U U χ C)
    (connection : ∀ i, ForcingJet J d U U
      (fun z => (d:ℝ)*homogeneousStress j G (fun _ => axisK i) z (k z)) (H i))
    (h : SchwartzMap X (StrongDual ℝ X)) {A : ℝ}
    (funded : (∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i h) ≤ A) :
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let e := fun u => (InnerProductSpace.toDual ℝ X).symm (h ((d:ℝ)⁻¹ • (u-c)))
    let comp := fun y => (χ (x y):ℂ)*(Complex.I*2)*(mixedStressCovector j ξ (h y) (k (x y)-q) : ℂ) +
      ((d:ℝ):ℂ)^2*((χ (x y):ℂ)*(homogeneousStress j G e (x y) (k (x y)) : ℂ) +
        (mixedStressCovector j (fderiv ℝ χ (x y)) (h y) (k (x y)) : ℂ))
    ForcingJet J ⟨1,zero_lt_one⟩ O O comp (registeredComplementFee j ξ J d C T shift H A) := by
  intro x O e comp
  let w := fun z : X => h ((d:ℝ)⁻¹ • (z-c))
  have profile : ForcingJet (J+1) d U U w A :=
    (registered_schwartz_slot_jet (J+1) U c d h).increase funded
  let ev := fun i : Fin n => ContinuousLinearMap.apply ℝ ℝ (axisK i)
  let a := fun i z => χ z*w z (axisK i)
  have slot (i : Fin n) : ForcingJet (J+1) d U U (a i) ((2:ℝ)^(J+1)*C*‖ev i‖*A) := by
    apply (ForcingJet.product op Subset.rfl cut (ForcingJet.linear op Subset.rfl (ev i) profile)).increase
    exact le_of_eq (by ring)
  have form := registered_coordinate_stress j G k op Subset.rfl test connection a slot
  have disp := ForcingJet.linear op Subset.rfl Complex.ofRealCLM
    (ForcingJet.scale op Subset.rfl (d:ℝ) form)
  have opJet := ForcingJet.linear op Subset.rfl (contractionKernelCovectorOperator j.toLinearMap)
    (registered_lower_jet profile)
  have value := ForcingJet.linear op Subset.rfl ξ (ForcingJet.bilinear op Subset.rfl
    (ContinuousLinearMap.id ℝ (S →L[ℝ] X)) ContinuousLinearMap.norm_id_le opJet moving)
  have drift := ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (ForcingJet.const (Complex.I*2))
    (ForcingJet.linear op Subset.rfl Complex.ofRealCLM
      (ForcingJet.product op Subset.rfl (registered_lower_jet cut) value))
  have sx : Continuous x := continuous_const.add (continuous_id.const_smul (d:ℝ))
  have oo : IsOpen O := op.preimage sx
  apply ForcingJet.congr oo Subset.rfl (registeredKernelUnit c
    (ForcingJet.add op Subset.rfl drift disp))
  intro y hy
  have sw := (profile.smooth.contDiffAt (op.mem_nhds (show x y ∈ U from hy))).differentiableAt (by simp)
  have sc := (cut.smooth.contDiffAt (op.mem_nhds (show x y ∈ U from hy))).differentiableAt (by simp)
  have eq := registered_cut_stress j G k w χ (x y) sw sc
  change homogeneousStress j G (primaryRealCovector (fun z i => a i z)) (x y) (k (x y)) =
    χ (x y)*homogeneousStress j G e (x y) (k (x y)) +
      mixedStressCovector j (fderiv ℝ χ (x y)) (w (x y)) (k (x y)) at eq
  have inv : w (x y) = h y := by simp [w,x,smul_smul,d.2.ne']
  change comp y = Complex.I*2*((χ (x y)*mixedStressCovector j ξ (w (x y)) (k (x y)-q):ℝ):ℂ) +
    (((d:ℝ)*((d:ℝ)*homogeneousStress j G (primaryRealCovector (fun z i => a i z)) (x y) (k (x y))):ℝ):ℂ)
  rw [eq,inv]
  simp only [comp,Complex.ofReal_mul,Complex.ofReal_add]
  ring

/-- Price of one fixed test. The two columns use the solver's original
rectangle, while the complementary profiles use orders 0 through J+1. -/
def registeredKernelFee (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d width gate : Pos) (K C T shift cG G₀ : ℝ)
    (sectionFee price gap size : ℝ) : ℝ :=
  let off := (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*
    (size*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K*price)*(2:ℝ)^J*((d:ℝ)/width*(1+gap⁻¹))))
  let grad := size*((2:ℝ)^J*registeredCutCost j β J C T*price*((d:ℝ)/gate*(1+gap⁻¹)))
  let H := registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T
  let comp := registeredComplementFee j ξ J d C T shift H
  max 0 off + max 0 grad + comp sectionFee + (2:ℝ)^J*‖Complex.I‖*comp sectionFee

/-- On the actual offset domain, the fixed-test bill follows from the
coefficient prices, the physical row geometry and the very same two-row
Schwartz receipt. No derivative of a remainder is part of the input. -/
theorem MaterialHaarRoom.registered_kernel_unit_jet
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)
    {J ord : ℕ} {d width gate : Pos} {U Ω Z : Set X}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ K C T shift : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U) (inside : U ⊆ Ω) (sample : U ⊆ Z) (order : J+1 ≤ ord)
    (ell : 0 < ℓ) (hc : 0 < cG) (fit : (d:ℝ) ≤ width) (small : (width:ℝ) ≤ 1)
    (fits : (d:ℝ) ≤ gate) (cut : ForcingJet (J+1) gate U U χ C)
    (hk : 0 ≤ K)
    (pos : RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t q 1))
    (neg : RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t q (-1)))
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
    (input : Fin 2 → SchwartzMap X ℂ)
    (er ei : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
    {invFee : ℝ}
    (sectionPaid : ∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er)
    {u v gap : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (pg : 0 < gap)
    (cost : ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) :
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let k := fun z => metricKernelProjection (N₁.metric z) (N₁.row z) q.val
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
    let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i ei) +
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i er)
    let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
    ForcingJet J d U U k T → ForcingJet J d U U (fun z => k z-q.val) shift →
    ForcingJet J ⟨1,zero_lt_one⟩ O O (fun y => P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ)
      (registeredKernelFee N₁.stress ξ β J d width gate K C T shift cG row sectionFee price gap size) := by
  intro field addr ξ β k x O out req size price sectionFee row test moving
  have hs : 0 ≤ size := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hb : 0 ≤ ∑ i ∈ out, fee i.1 i.2 := Finset.sum_nonneg fun i _ => hfee _ _
  have hp : 0 ≤ price := by unfold price; positivity
  have paid := registered_profile_rectangle J ids fee hfee input A B hu hv pg cost
  have columns := registeredKernelColumns N₁.stress β k χ c op fit small hk fits cut test
    (P.ordinaryOffsetSymbols j c t q) pos neg A B hp hs pg paid
  have localGeo := registered_slot_geometry geo inside sample order ell d
  have hr : 0 ≤ row := by unfold row; positivity
  have conn := registered_connection_from_geometry N₁.stress localGeo op Subset.rfl hc hr
    (le_refl (J+1)) (by linarith only [d.2] : (d:ℝ) ≤ 2*(d:ℝ)) k test
  have comp := registeredKernelComplement N₁.stress (F₁ ∘ (chart.symm : X → M)) ξ k q.val χ c
    op (fit.trans small) test moving (registered_smaller_width fits cut) conn
  have sx : Continuous x := continuous_const.add (continuous_id.const_smul (d:ℝ))
  have oo : IsOpen O := op.preimage sx
  have fund := registered_section_rectangle a b er ei (le_refl invFee) sectionPaid 0 J
  have nonneg (f : SchwartzMap X (StrongDual ℝ X)) :
      0 ≤ ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i f :=
    Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have real := comp a ((le_add_of_nonneg_right (nonneg b)).trans fund)
  have other := comp b ((le_add_of_nonneg_left (nonneg a)).trans fund)
  have imag := ForcingJet.bilinear oo Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (ForcingJet.const Complex.I) other
  exact ForcingJet.add oo Subset.rfl (ForcingJet.add oo Subset.rfl columns real) imag

theorem MaterialHaarRoom.registered_kernel_jet
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)
    {J ord : ℕ} {d width gate : Pos} {U Ω Z : Set X}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ K C T shift : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U) (inside : U ⊆ Ω) (sample : U ⊆ Z) (order : J+1 ≤ ord)
    (ell : 0 < ℓ) (hc : 0 < cG) (fit : (d:ℝ) ≤ width) (small : (width:ℝ) ≤ 1)
    (fits : (d:ℝ) ≤ gate) (cut : ForcingJet (J+1) gate U U χ C)
    (hk : 0 ≤ K)
    (pos : RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t q 1))
    (neg : RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t q (-1)))
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
    (input : Fin 2 → SchwartzMap X ℂ)
    (er ei : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
    {invFee : ℝ}
    (sectionPaid : ∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er)
    {u v gap : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (pg : 0 < gap)
    (cost : ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) :
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let k := fun z => metricKernelProjection (N₁.metric z) (N₁.row z) q.val
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
    let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i ei) +
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i er)
    let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
    ForcingJet J d U U k T → ForcingJet J d U U (fun z => k z-q.val) shift →
    ForcingJet J d O O (fun y => P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ)
      (registeredKernelFee N₁.stress ξ β J d width gate K C T shift cG row sectionFee price gap size) := by
  intro field addr ξ β k x O out req size price sectionFee row test moving
  exact registered_smaller_width (b:=⟨1,zero_lt_one⟩) (fit.trans small)
    (P.registered_kernel_unit_jet j c t q A B a b χ geo op inside sample order ell hc fit small
      fits cut hk pos neg ids fee hfee input er ei sectionPaid hu hv pg cost test moving)

#print axioms MaterialHaarRoom.registered_kernel_unit_jet
#print axioms registeredComplementFee
#print axioms registeredKernelFee
#print axioms MaterialHaarRoom.registered_kernel_jet

end RegisteredKernelPrice

section RegisteredKernelExtension

/-- One finite rectangle covers the three different derivative orders
in the Taylor estimate. Its price works for every width up to one. -/
private theorem registeredOffsetSingle {c : X} {Ω V : Set X} {θ : X → ℝ} (J : ℕ)
    (op : IsOpen Ω) (sub : V ⊆ Ω) (opened : IsOpen V) (center : c ∈ V)
    (smooth : ContDiff ℝ ∞ θ) (compact : HasCompactSupport θ)
    (inside : tsupport θ ⊆ Ω) (one : EqOn θ (fun _ => 1) V)
    (r : (X → ℂ) × (Fin n → X → ℂ) × (X → ℂ))
    (a : ContDiffOn ℝ ∞ r.1 Ω) (p : ∀ i, ContDiffOn ℝ ∞ (r.2.1 i) Ω)
    (g : ContDiffOn ℝ ∞ r.2.2 Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ K : ℝ, L ≤ K → ∀ b : Pos, (b:ℝ) ≤ 1 →
      Nonempty (RegisteredOffsetExtension c V b J K r) := by
  classical
  have extend (f : X → ℂ) (reg : ContDiffOn ℝ ∞ f Ω) :
      ∃ F : SchwartzMap X ℂ, EqOn (F : X → ℂ) f V := by
    let u := fun z => θ z • f z
    have su : ContDiffOn ℝ ∞ u Ω := smooth.contDiffOn.smul reg
    obtain ⟨F,eq,_,_⟩ := registered_weighted_extension op (show IsCompact (tsupport θ) from compact) inside u su
      (fun z _ hz => by simp only [u,image_eq_zero_of_notMem_tsupport hz,zero_smul])
    refine ⟨F,fun z hz => (eq (sub hz)).trans ?_⟩
    simp only [u,show θ z = 1 from one hz,one_smul]
  obtain ⟨A,ea⟩ := extend _ a
  choose D₁ ed using fun i => extend _ (p i)
  obtain ⟨G,eg⟩ := extend _ g
  let bill := fun f : SchwartzMap X ℂ => ∑ i ∈ Finset.range (J+3), SchwartzMap.seminorm ℝ 0 i f
  have nn (f : SchwartzMap X ℂ) : 0 ≤ bill f := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have nd : 0 ≤ ∑ i, bill (D₁ i) := Finset.sum_nonneg fun _ _ => nn _
  let L := bill A + (∑ i, bill (D₁ i)) + bill G
  have nl : 0 ≤ L := add_nonneg (add_nonneg (nn A) nd) (nn G)
  refine ⟨L,nl,?_⟩
  intro K big b small
  have paid (f : SchwartzMap X ℂ) (h : bill f ≤ L) (i k : ℕ) (hi : i ≤ J+2) (x : X) :
      (b:ℝ)^k * ‖iteratedFDeriv ℝ i (f : X → ℂ) x‖ ≤ K := by
    have pt : ‖iteratedFDeriv ℝ i (f : X → ℂ) x‖ ≤ SchwartzMap.seminorm ℝ 0 i f := by
      simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℝ 0 i f x
    have bound : SchwartzMap.seminorm ℝ 0 i f ≤ bill f :=
      Finset.single_le_sum (f := fun l => SchwartzMap.seminorm ℝ 0 l f)
        (fun _ _ => apply_nonneg _ _) (Finset.mem_range.mpr (by omega : i < J+3))
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ b.2.le small)).trans
      (pt.trans (bound.trans (h.trans big)))
  have scale : K ≤ K/(b:ℝ) := (le_div_iff₀ b.2).2 (mul_le_of_le_one_right (nl.trans big) small)
  have la : bill A ≤ L := (le_add_of_nonneg_right nd).trans (le_add_of_nonneg_right (nn G))
  have lg : bill G ≤ L := le_add_of_nonneg_left (add_nonneg (nn A) nd)
  have ld (i : Fin n) : bill (D₁ i) ≤ L := by
    have part : bill (D₁ i) ≤ ∑ u, bill (D₁ u) :=
      Finset.single_le_sum (f := fun u => bill (D₁ u)) (fun _ _ => nn _) (Finset.mem_univ i)
    exact part.trans ((le_add_of_nonneg_left (nn A)).trans (le_add_of_nonneg_right (nn G)))
  refine ⟨⟨((A : X → ℂ),(fun i => (D₁ i : X → ℂ)),(G : X → ℂ)),A.smooth',fun i => (D₁ i).smooth',
    G.smooth',?_,ea.eventuallyEq_of_mem (opened.mem_nhds center),fun i => ed i center,
    fun x hx => ⟨ea hx,fun i => ed i hx,eg hx⟩⟩⟩
  exact ⟨fun k hk x => (paid A la (k+2) k (by omega) x).trans scale,
    fun i k hk x => paid (D₁ i) (ld i) (k+1) k (by omega) x,
    fun k hk x => (paid G lg k k (by omega) x).trans scale⟩

/-- The projection and the connection are smooth on the original material
window. One buffer, chosen around the cutoff support and the centre, serves
the entire finite family of tests and both signs at all admissible widths. -/
theorem MaterialHaarRoom.registered_offset_extensions
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (tests : I → (N₁.row c).ker)
    (J : ℕ) (χ : X → ℝ) (compact : HasCompactSupport χ) (held : tsupport χ ⊆ P.window)
    {Z : Set X} {ord : ℕ} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀) :
    ∃ (V : Set X) (K : ℝ), IsOpen V ∧ c ∈ V ∧ tsupport χ ⊆ V ∧ V ⊆ P.window ∩ chart.target ∧
      0 ≤ K ∧ ∀ (i : I) (b : Pos), (b:ℝ) ≤ 1 →
        Nonempty (RegisteredOffsetExtension c V b J K (P.ordinaryOffsetSymbols j c t (tests i) 1)) ∧
        Nonempty (RegisteredOffsetExtension c V b J K (P.ordinaryOffsetSymbols j c t (tests i) (-1))) := by
  classical
  let Ω := P.window ∩ chart.target
  have op : IsOpen Ω := P.openWindow.inter chart.open_target
  have whole : P.window ⊆ Ω := fun _ hz => ⟨hz,N₁.inside (P.inDomain hz)⟩
  have supp : IsCompact (tsupport χ) := compact
  obtain ⟨θ,W,smooth,cs,inside,_,wo,core,one⟩ := Smoothing.exists_buffer_cutoff
    ((show IsCompact ({c} : Set X) from isCompact_singleton).union supp) op
    (union_subset (singleton_subset_iff.mpr (whole hc)) (held.trans whole))
  let V := W ∩ Ω
  have opened : IsOpen V := wo.inter op
  have center : c ∈ V := ⟨core (Or.inl rfl),whole hc⟩
  have cover : tsupport χ ⊆ V := fun _ hz => ⟨core (Or.inr hz),whole (held hz)⟩
  let field := P.original j
  let addr := (c,field.offset c+P.samplingRadius • t.val)
  let ξ := field.frequency addr
  let β := field.angular.right addr
  let G := F₁ ∘ (chart.symm : X → M)
  have projections := contDiffOn_metricKernelProjection N₁.metric N₁.row N₁.metricSmooth N₁.rowSmooth
    N₁.positive N₁.onto
  have dom : Ω ⊆ N₁.domain := fun _ hx => P.inDomain hx.1
  have per (i : I) (s : ℝ) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ K : ℝ, L ≤ K → ∀ b : Pos, (b:ℝ) ≤ 1 →
        Nonempty (RegisteredOffsetExtension c V b J K (P.ordinaryOffsetSymbols j c t (tests i) s)) := by
    let k := fun z => metricKernelProjection (N₁.metric z) (N₁.row z) (tests i).val
    have sk : ContDiffOn ℝ ∞ k Ω := (projections.mono dom).clm_apply contDiffOn_const
    let col := fun (ζ : StrongDual ℝ X) (a : Fin 2) z =>
      (mixedStressCovector N₁.stress ζ (β a) (k z) : ℂ)
    have read (ζ : StrongDual ℝ X) (a : Fin 2) : ContDiffOn ℝ ∞ (col ζ a) Ω :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((mixedStressCovector N₁.stress ζ (β a)).contDiff.comp_contDiffOn sk)
    have sum (ζ : StrongDual ℝ X) : ContDiffOn ℝ ∞
        (fun z => col ζ 0 z + Complex.I*(s:ℂ)*col ζ 1 z) Ω :=
      (read ζ 0).add (contDiffOn_const.mul (read ζ 1))
    let conn := fun (a : Fin 2) z => (homogeneousStress N₁.stress G
      (fun _ => (InnerProductSpace.toDual ℝ X).symm (β a)) z (k z) : ℂ)
    have reg (a : Fin 2) : ContDiffOn ℝ ∞ (conn a) Ω := by
      have hs := homogeneousStress_smooth N₁.stress G (fun _ => (InnerProductSpace.toDual ℝ X).symm (β a))
        op geo.smooth geo.immersion contDiffOn_const
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hs.clm_apply sk)
    exact registeredOffsetSingle J op inter_subset_right opened center smooth cs inside
      (fun _ hz => one hz.1) (P.ordinaryOffsetSymbols j c t (tests i) s) (sum ξ) (fun l => sum (EuclideanSpace.proj l))
      ((reg 0).add (contDiffOn_const.mul (reg 1)))
  choose L hL paid using per
  let K := ∑ i, (L i 1 + L i (-1))
  have nn (i : I) : 0 ≤ L i 1 + L i (-1) := add_nonneg (hL i 1) (hL i (-1))
  refine ⟨V,K,opened,center,cover,inter_subset_right,Finset.sum_nonneg (fun i _ => nn i),?_⟩
  intro i b small
  have both : L i 1 + L i (-1) ≤ K :=
    Finset.single_le_sum (f := fun u => L u 1 + L u (-1)) (fun u _ => nn u) (Finset.mem_univ i)
  exact ⟨paid i 1 K ((le_add_of_nonneg_right (hL i (-1))).trans both) b small,
    paid i (-1) K ((le_add_of_nonneg_left (hL i 1)).trans both) b small⟩

/-- Restriction changes only the set on which the symbols are sampled.
The centre can lie outside this smaller set. -/
def RegisteredOffsetExtension.restrict {c : X} {U V : Set X} {b : Pos} {J : ℕ} {K : ℝ}
    {r : (X → ℂ) × (Fin n → X → ℂ) × (X → ℂ)}
    (e : RegisteredOffsetExtension c V b J K r) (sub : U ⊆ V) :
    RegisteredOffsetExtension c U b J K r :=
  ⟨e.sym,e.principal,e.direction,e.connection,e.paid,e.center,e.fixed,fun x hx => e.samples x (sub hx)⟩

/-- Both extended first-order readings reproduce the action of the same
pair of Schwartz profiles. No new first derivative is purchased. -/
theorem MaterialHaarRoom.registered_extended_first
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c : X) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (q : (N₁.row c).ker) (A B : SchwartzMap X ℂ) (y : X)
    {V : Set X} {b : Pos} {J : ℕ} {K : ℝ}
    (pos : RegisteredOffsetExtension c V b J K (P.ordinaryOffsetSymbols j c t q 1))
    (neg : RegisteredOffsetExtension c V b J K (P.ordinaryOffsetSymbols j c t q (-1))) :
    P.ordinaryKernelAction j c t 2 A B y q =
      ordinaryOffsetFirst 2 c pos.sym.1 pos.sym.2.1 A y +
      ordinaryOffsetFirst 2 c neg.sym.1 neg.sym.2.1 B y ∧
    pos.sym.1 c = 0 ∧ neg.sym.1 c = 0 := by
  obtain ⟨act,hp,hn⟩ := P.ordinaryKernelAction_first std j c hc t 2 A B y q
  refine ⟨?_,pos.center.eq_of_nhds.trans hp,neg.center.eq_of_nhds.trans hn⟩
  simp only [ordinaryOffsetFirst,pos.center.fderiv_eq,neg.center.fderiv_eq,pos.fixed,neg.fixed]
  exact act

/-- No condition on the closure of the sampling ball is needed. Off the
support of the physical cutoff, the true remainder vanishes as a germ,
including all its derivatives. -/
theorem registeredKernelBuffer
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)
    {U V : Set X} {J : ℕ} {d w : Pos} {C : ℝ} (op : IsOpen V) (cover : tsupport χ ⊆ V) :
    let x := fun y : X => c+(d:ℝ) • y
    let f := fun y => P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ
    ForcingJet J w (x ⁻¹' V) (x ⁻¹' V) f C → ForcingJet J w (x ⁻¹' U) (x ⁻¹' U) f C := by
  intro x f paid
  have sx : Continuous x := continuous_const.add (continuous_id.const_smul (d:ℝ))
  have off (y : X) (hy : x y ∉ V) : f =ᶠ[𝓝 y] (fun _ : X => (0:ℂ)) := by
    have away : x y ∉ tsupport χ := fun h => hy (cover h)
    filter_upwards [(sx.continuousAt (x := y)).preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds (show x y ∈ (tsupport χ)ᶜ from away))] with z hz
    exact P.registered_remainder_off j c z t q d A B a b χ hz
  have reg : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : x y ∈ V
    · exact paid.smooth.contDiffAt ((op.preimage sx).mem_nhds hy)
    · exact contDiffAt_const.congr_of_eventuallyEq (off y hy)
  refine ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),paid.budget.2.1,?_⟩
  intro l hl y _
  by_cases hy : x y ∈ V
  · exact paid.budget.2.2 l hl y hy
  rw [((off y hy).iteratedFDeriv ℝ l).eq_of_nhds]
  cases l with
  | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero,mul_zero] using paid.budget.2.1
  | succ l =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:ℂ),Pi.zero_apply,norm_zero,mul_zero]
    exact paid.budget.2.1

theorem MaterialHaarRoom.registered_kernel_jet_of_buffer
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)
    {U V : Set X} {J : ℕ} {d : Pos} {C : ℝ} (op : IsOpen V) (cover : tsupport χ ⊆ V) :
    let x := fun y : X => c+(d:ℝ) • y
    let f := fun y => P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ
    ForcingJet J d (x ⁻¹' V) (x ⁻¹' V) f C → ForcingJet J d (x ⁻¹' U) (x ⁻¹' U) f C := by
  exact registeredKernelBuffer (d:=d) (w:=d) P j c t q A B a b χ op cover

#print axioms MaterialHaarRoom.registered_offset_extensions
#print axioms MaterialHaarRoom.registered_extended_first
#print axioms MaterialHaarRoom.registered_kernel_jet_of_buffer

end RegisteredKernelExtension

end RegisteredPhysicalSlotSolve
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
