import CriticalEmbedding.Feedback.HarmonicSourceJets
import CriticalEmbedding.Feedback.SignedHarmonicSlots

/-! Place the two quadratures on their common window and pay at the affine scale. -/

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
set_option maxRecDepth 13000

open CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets

open Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.NewBatch08
set_option maxHeartbeats 36000000

/-- Extend the observed jet across the part of an observation window
where both physical positions vanish. -/
private theorem registered_pair_extend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {v : Pos} {Ω Z : Set X} {f : X → V} {fee : ℝ}
    (jet : ForcingJet N v Ω Z f fee) (sample : Set X)
    (dead : ∀ x ∈ sample, x ∉ Z → f =ᶠ[𝓝 x] (0 : X → V)) :
    ForcingJet N v Ω sample f fee := by
  refine ⟨jet.smooth,jet.budget.1,jet.budget.2.1,?_⟩
  intro k hk x hx
  by_cases here : x ∈ Z
  · exact jet.budget.2.2 k hk x here
  change (v:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ ≤ fee
  rw [((dead x hx here).iteratedFDeriv ℝ k).eq_of_nhds]
  exact ((ForcingJet.zero (N:=N) (ell:=v) (U:=Ω) (Z:=sample) (V:=V)).budget.2.2 k hk x hx).trans
    jet.budget.2.1

/-- The two rotated real fields, their exact strain, and one home
reading for both quadratures come from the same placement. -/
theorem exists_registered_rotating_home
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (grade : ℕ) (cG G₀ B₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hB : 0 ≤ B₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    let g := grade+2
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧
    ∀ (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (mat : FixedGaussianMaterial site)
      (l : ℕ⊕ℕ) (h : ℤ) (_ : 1 ≤ h) (_ : h ≤ 4)
      (low high x : ℝ) (_ : x = low ∨ x = high),
    let e := mat.chart
    let φ := site.phase mat.source
    let wave := site.wavelength mat.source
    let m := Finsupp.single l h
    let carrier := materialIntegerPhase m φ wave
    let G := site.reference ∘ (e.symm : X → M)
    let μ := site.σ
    φ l = mat.extension.phase ∘ (e.symm : X → M) → wave l = site.amplitude^x →
    ∀ (Ω K : Set X) (b v w : Pos), (b:ℝ) ≤ 1 → (v:ℝ) ≤ b →
      (v:ℝ) = registeredHarmonicScale (wave l) h → (w:ℝ)^2 = wave l →
      IsOpen Ω → mat.body ⊆ Ω → Ω ⊆ e.target → IsCompact K → K ⊆ mat.body →
    ∀ (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q),
    let B := physicalMaterialShapeRow j μ G frame strength
    PhysicalSourceRowGeometry j μ G frame strength Ω mat.body b b (g+2) cG G₀ R₀ R_B F₀ E₀ →
    (∀ z ∈ mat.body, ‖B z‖ ≤ B₀) →
    ∀ (χ : X → ℝ) (mask seed : ℝ) (N : ℕ) (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)),
    tsupport χ ⊆ K → ForcingJet (g+2) v Ω mat.body χ mask → 0 ≤ seed →
    g+2 ≤ N → IntegerReturnInput Ω mat.body K (w:ℝ) N seed T →
    ∀ (center : X) (β : Fin 2 → StrongDual ℝ X) (u₁ u₂ : SchwartzMap X ℂ)
      (a₁ a₂ : SchwartzMap X (StrongDual ℝ X)) (lead tail : ℝ), 0 ≤ lead →
    schwartzPacketPrice 0 (g+2) u₁ + schwartzPacketPrice 0 (g+2) u₂ ≤ lead*seed →
    (v:ℝ)*schwartzPacketPrice 0 (g+2) a₁ ≤ tail*seed →
    (v:ℝ)*schwartzPacketPrice 0 (g+2) a₂ ≤ tail*seed →
    let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let t := (2:ℝ)^(g+2)
    let W := ‖(1:ℂ)‖
    let r := ‖Complex.reCLM‖+‖Complex.imCLM‖
    let leading := t*(r*(t*W*lead))*‖sharp (β 0)‖ +
      t*(r*(t*(t*W*‖Complex.I‖)*lead))*‖sharp (β 1)‖
    let correction := ‖sharp‖*(t*(‖Complex.reCLM‖*W)*tail+t*(‖Complex.imCLM‖*W)*tail)
    let profile := t*mask*(leading+correction)
    let read := (contractionKernelCovectorOperator j.toLinearMap).comp
      (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
    let axis := ((ContinuousLinearMap.compL ℝ S X ℝ) mat.frequency).comp read
    let H := registeredSlowStressPrice j (g+1) cG G₀
    let unit := registeredGaussianUnit g A D₀ μ H ‖axis‖ ‖mat.frequency‖ profile t
    let pair := ordinaryReturnCovectors center (v:ℝ) β carrier u₁ u₂ a₁ a₂
    let H₁ := homogeneousStress j G (fun z ↦ χ z • (pair z).1)
    let H₂ := homogeneousStress j G (fun z ↦ χ z • (pair z).2)
    ∃ P : QuarticModeField n M, ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
      tsupport P.realField ⊆ e.symm '' K ∧ tsupport P.imagField ⊆ e.symm '' K ∧
      (∀ z ∈ Ω, ∀ a b : X, let s := j.symm (symmetricSquareProduct X a b)
        let k := metricKernelProjection met (B z) s
        let strain := fun f ↦ quarticPacketComponent e a b (linearStrain (I := IM) μ site.reference f) z
        (strain P.realField : ℂ) + Complex.I * (strain P.imagField : ℂ) =
          carrier z * (((T.1 z s - T.1 z k : ℝ) : ℂ) + Complex.I * ((T.2 z s - T.2 z k : ℝ) : ℂ)) +
            2 * ((H₁ z k : ℂ) + Complex.I * (H₂ z k : ℂ))) ∧
      ∀ sample ⊆ Ω, ∀ allowance : ℝ, seed*unit ≤ allowance →
        RegisteredHarmonicPairJet site grade low high allowance mat.source Ω sample m P := by
  intro g
  obtain ⟨A,D₀,ha,hd,buy⟩ := exists_registered_rotating_fields (M:=M) (κ:=ℕ⊕ℕ) (q:=q)
    j met positive g cG G₀ B₀ R₀ R_B F₀ E₀ hcG hg hB hR hright hF hE
  refine ⟨A,D₀,ha,hd,?_⟩
  intro site mat l h lo hi low high x band e φ wave m carrier G μ registered clock Ω K b v w
    hb le scale width op sub target compact buffer frame strength B geo zero χ mask seed N T
    cutoff cut ns order input center β u₁ u₂ a₁ a₂ lead tail hl main first second
    sharp t W r leading correction profile read axis H unit pair H₁ H₂
  have nz : μ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have pos : 0 < wave l := by rw [clock]; exact Real.rpow_pos_of_pos site.positive _
  have hp : 0 < h := by omega
  have hr : (1:ℝ) ≤ h := by exact_mod_cast lo
  have upper : (h:ℝ) ≤ 4 := by exact_mod_cast hi
  have sq : (v:ℝ)^2 = 2*wave l/(h:ℝ) := by
    rw [scale]
    exact Real.sq_sqrt (by positivity)
  have span : site.amplitude^x ≤ 2*(v:ℝ)^2 := by
    rw [← clock,sq,← mul_div_assoc]
    exact (le_div_iff₀ (zero_lt_one.trans_le hr)).mpr
      ((mul_le_mul_of_nonneg_left upper pos.le).trans_eq (by ring))
  have shift : (v:ℝ)^2 ≤ 2*(w:ℝ)^2 := by
    rw [sq,width]
    exact div_le_self (by positivity) hr
  have rows := registered_harmonic_source_jets input ns order shift
  have phase := mat.registered_envelope_phase l h φ registered g v op target
  have fast (k : ℕ⊕ℕ) (hk : k ∈ m.support) : wave l ≤ wave k := by
    have eq : k = l := by
      by_contra ne
      exact (Finsupp.mem_support_iff.mp hk) (Finsupp.single_eq_of_ne ne)
    exact le_of_eq (congrArg wave eq.symm)
  let cov := ordinaryReturnCovectors center (v:ℝ) β (fun _ ↦ 1) u₁ u₂ a₁ a₂
  let C := fun z ↦ (cov z).1
  let D₁ := fun z ↦ (cov z).2
  let c := fun z ↦ χ z • C z
  let d := fun z ↦ χ z • D₁ z
  have uncut := registered_ordinary_profile_slow (N:=g+2) (d:=v) (w:=v) op sub le_rfl center β
    u₁ u₂ a₁ a₂ (ForcingJet.const (1:ℝ)) carrier
  have sc : ContDiffOn ℝ ∞ C Ω := by simpa only [one_smul] using uncut.1.smooth
  have sd : ContDiffOn ℝ ∞ D₁ Ω := by simpa only [one_smul] using uncut.2.1.smooth
  obtain ⟨P,smooth,left,right,_,strain,velocity⟩ := buy site.reference site.smooth e
    mat.localPhase.smoothChart μ nz m φ wave (wave l) pos fast χ C D₁ T.1 T.2 frame strength
    Ω mat.body K b hb op sub target compact (buffer.trans sub) cutoff input.2.2.1 cut.smooth sc sd
    (fun k hk ↦ (phase k hk).1) input.1 input.2.1 (geo.lower (Nat.le_succ _)) zero
  have paid := registered_ordinary_profile_slow (d:=v) op sub le_rfl center β u₁ u₂ a₁ a₂ cut carrier
  refine ⟨P,smooth,left,right,?_,?_⟩
  · have eq₁ : (fun z ↦ χ z • (pair z).1) =
        (fun z ↦ (carrier z).re • c z + (-(carrier z).im) • d z) := by
      funext z
      dsimp only [pair]
      rw [paid.2.2 z]
      dsimp only [c,d,C,D₁,cov]
      module
    have eq₂ : (fun z ↦ χ z • (pair z).2) =
        (fun z ↦ (carrier z).im • c z + (carrier z).re • d z) := by
      funext z
      dsimp only [pair]
      rw [paid.2.2 z]
      dsimp only [c,d,C,D₁,cov]
      module
    dsimp only [H₁,H₂]
    rw [eq₁,eq₂]
    exact strain
  let L := registeredSlotProfileFee (g+2) v β u₁ u₂ a₁ a₂ mask W
  have bound : L ≤ (v:ℝ)*profile*seed :=
    registered_slow_profile_bound (g+2) v β u₁ u₂ a₁ a₂ cut.budget.2.1 ns hl main first second
  have nn : 0 ≤ L := paid.1.budget.2.1
  obtain ⟨hh,c₁,c₂,error₁,error₂⟩ :=
    mat.registered_slow_residuals j l h hp φ wave pos registered g v op target sub scale
      geo hcG hg le paid.1 paid.2.1 (registeredPaidLower rows.1) (registeredPaidLower rows.2)
  let J₀ := H*(L/(v:ℝ)) + 2/(v:ℝ)^2*(‖axis‖*L) + |(1/2:ℝ)| * (t*seed)
  let cost := A*(|μ| * L) + D₀*J₀
  let fee := (v:ℝ)⁻¹*cost + (2:ℝ)^g*
    (∑ k ∈ m.support, |(m k:ℝ)*(wave l/wave k)| * ‖mat.frequency‖)*((wave l)⁻¹*cost)
  have same : fee = (v:ℝ)⁻¹*cost + (2:ℝ)^g*(2/(v:ℝ)^2)*‖mat.frequency‖*cost := by
    dsimp only [fee]
    rw [scale]
    exact registered_harmonic_clock_fee l h hp wave pos g _ _
  have price : (v:ℝ)^3*fee ≤ seed*unit := by
    rw [same]
    exact (registered_harmonic_unit_bound (μ:=μ) (source:=t) g v.property (le.trans hb) ns ha hd hh
      (norm_nonneg axis) (norm_nonneg mat.frequency) nn rows.1.budget.2.1 bound le_rfl).2
  let weight : QuarticWeight n M :=
    ⟨1,fun _ ↦ 0,fun _ ↦ P.realField,fun _ ↦ P.imagField,contMDiff_const,
      fun _ ↦ P.realSmooth,fun _ ↦ wave l⟩
  let tab := WeightCarrierTable.integer weight (fun _ ↦ m) φ wave
  let a : Fin weight.count := ⟨0,Nat.zero_lt_one⟩
  have result := (velocity v L J₀ (fun _ ↦ ‖mat.frequency‖) le c₁ c₂ error₁ error₂
    (fun k hk ↦ (phase k hk).2)).2 tab a rfl rfl rfl
  intro sample inside allowance enough
  have vanish (z : X) (hz : z ∈ sample) (out : z ∉ mat.body) :
      ∀ᶠ y in 𝓝 z, fullIntegerVelocityOperators tab e y (some a) = 0 := by
    have away : z ∉ K := fun h => out (buffer h)
    filter_upwards [op.mem_nhds (inside hz),compact.isClosed.isOpen_compl.mem_nhds away] with y hy off
    have notHere : e.symm y ∉ e.symm '' K := by
      rintro ⟨u,hu,sameY⟩
      have h₁ := congrArg e sameY
      rw [e.right_inv (target (sub (buffer hu))),e.right_inv (target hy)] at h₁
      exact off (h₁ ▸ hu)
    exact fullIntegerVelocityOperators_zero_off_positions tab e y a
      (fun h => notHere (left h)) (fun h => notHere (right h))
  refine ⟨x,v,fee,band,span,?_,?_,price.trans enough⟩
  · exact registered_pair_extend result.1 sample
      (fun z hz out => (vanish z hz out).mono fun _ eq => congrArg Prod.fst eq)
  · exact registered_pair_extend result.2 sample
      (fun z hz out => (vanish z hz out).mono fun _ eq => congrArg Prod.snd eq)

#print axioms exists_registered_rotating_home

/-- Read a rotated mode in the actual grid chart. The chart need not be
the original material chart. The registered phase derivative is charged
on the measured samples, including any cutoff collar. -/
theorem exists_registered_rotating_window
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (grade : ℕ) (cG G₀ B₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hB : 0 ≤ B₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    let g := grade+2
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧
    ∀ (site : MixedPhysicalSite κ «ι» n M) (src : «ι»)
      (l : κ) (h : ℤ) (_ : 1 ≤ h) (_ : h ≤ 4)
      (low high x : ℝ) (_ : x = low ∨ x = high),
    let e := site.chart src
    let φ := site.phase src
    let wave := site.wavelength src
    let m := Finsupp.single l h
    let carrier := materialIntegerPhase m φ wave
    let G := site.reference ∘ (e.symm : X → M)
    let μ := site.σ
    wave l = site.amplitude^x →
    ∀ (Ω Z K : Set X) (b v w : Pos) (p : ℝ), (b:ℝ) ≤ 1 → (v:ℝ) ≤ b →
      (v:ℝ) = registeredHarmonicScale (wave l) h → (w:ℝ)^2 = wave l →
      IsOpen Ω → Z ⊆ Ω → Ω ⊆ e.target → IsCompact K → K ⊆ Ω →
    ContDiffOn ℝ ∞ (φ l) Ω → ForcingJet (g+1) v Ω Z (fderiv ℝ (φ l)) p →
    ∀ (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q),
    let B := physicalMaterialShapeRow j μ G frame strength
    PhysicalSourceRowGeometry j μ G frame strength Ω Z b b (g+2) cG G₀ R₀ R_B F₀ E₀ →
    (∀ z ∈ Z, ‖B z‖ ≤ B₀) →
    ∀ (χ : X → ℝ) (mask seed : ℝ) (N : ℕ) (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)),
    tsupport χ ⊆ K → ForcingJet (g+2) v Ω Z χ mask → 0 ≤ seed →
    g+2 ≤ N → IntegerReturnInput Ω Z K (w:ℝ) N seed T →
    ∀ (center : X) (β : Fin 2 → StrongDual ℝ X) (u₁ u₂ : SchwartzMap X ℂ)
      (a₁ a₂ : SchwartzMap X (StrongDual ℝ X)) (lead tail : ℝ), 0 ≤ lead →
    schwartzPacketPrice 0 (g+2) u₁ + schwartzPacketPrice 0 (g+2) u₂ ≤ lead*seed →
    (v:ℝ)*schwartzPacketPrice 0 (g+2) a₁ ≤ tail*seed →
    (v:ℝ)*schwartzPacketPrice 0 (g+2) a₂ ≤ tail*seed →
    let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let t := (2:ℝ)^(g+2)
    let W := ‖(1:ℂ)‖
    let r := ‖Complex.reCLM‖+‖Complex.imCLM‖
    let leading := t*(r*(t*W*lead))*‖sharp (β 0)‖ +
      t*(r*(t*(t*W*‖Complex.I‖)*lead))*‖sharp (β 1)‖
    let correction := ‖sharp‖*(t*(‖Complex.reCLM‖*W)*tail+t*(‖Complex.imCLM‖*W)*tail)
    let profile := t*mask*(leading+correction)
    let read := (contractionKernelCovectorOperator j.toLinearMap).comp
      (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
    let axis := (2:ℝ)^(g+1)*p*‖read‖
    let H := registeredSlowStressPrice j (g+1) cG G₀
    let unit := registeredGaussianUnit g A D₀ μ H axis p profile t
    let pair := ordinaryReturnCovectors center (v:ℝ) β carrier u₁ u₂ a₁ a₂
    let H₁ := homogeneousStress j G (fun z ↦ χ z • (pair z).1)
    let H₂ := homogeneousStress j G (fun z ↦ χ z • (pair z).2)
    ∃ P : QuarticModeField n M, ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
      tsupport P.realField ⊆ e.symm '' K ∧ tsupport P.imagField ⊆ e.symm '' K ∧
      CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.RegisteredSlotRepresentatives j met μ G frame strength e Ω χ
        pair carrier T.1 T.2 P.realField P.imagField ∧
      (∀ z ∈ Ω, ∀ a b : X, let s := j.symm (symmetricSquareProduct X a b)
        let k := metricKernelProjection met (B z) s
        let strain := fun f ↦ quarticPacketComponent e a b (linearStrain (I := IM) μ site.reference f) z
        (strain P.realField : ℂ) + Complex.I * (strain P.imagField : ℂ) =
          carrier z * (((T.1 z s - T.1 z k : ℝ) : ℂ) + Complex.I * ((T.2 z s - T.2 z k : ℝ) : ℂ)) +
            2 * ((H₁ z k : ℂ) + Complex.I * (H₂ z k : ℂ))) ∧
      ∀ sample ⊆ Ω, K ∩ sample ⊆ Z →
        (∀ (d₀ : Pos) (C₀ : ℝ), (d₀:ℝ) ≤ v → ForcingJet (g+1) d₀ Ω Z carrier C₀ →
          let cost := registeredRotationFee g C₀ (seed*unit/(v:ℝ))
          let fee := (max 1 (site.δ/(d₀:ℝ)))^g * (cost/(d₀:ℝ))
          ∀ z ∈ sample, NativePacketBound e z g site.δ P.realField fee ∧
            NativePacketBound e z g site.δ P.imagField fee) ∧
        ∀ allowance : ℝ, seed*unit ≤ allowance →
          RegisteredHarmonicPairJet site grade low high allowance src Ω sample m P := by
  intro g
  obtain ⟨A,D₀,ha,hd,buy⟩ := exists_registered_rotating_fields (M:=M) (κ:=κ) (q:=q)
    j met positive g cG G₀ B₀ R₀ R_B F₀ E₀ hcG hg hB hR hright hF hE
  refine ⟨A,D₀,ha,hd,?_⟩
  intro site src l h lo hi low high x band e φ wave m carrier G μ clock Ω Z K b v w p
    hb le scale width op sub target compact buffer regular phaseFee frame strength B geo zero χ mask seed N T
    cutoff cut ns order input center β u₁ u₂ a₁ a₂ lead tail hl main first second
    sharp t W r leading correction profile read axis H unit pair H₁ H₂
  have nz : μ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have pos : 0 < wave l := by rw [clock]; exact Real.rpow_pos_of_pos site.positive _
  have hp : 0 < h := by omega
  have hr : (1:ℝ) ≤ h := by exact_mod_cast lo
  have upper : (h:ℝ) ≤ 4 := by exact_mod_cast hi
  have sq : (v:ℝ)^2 = 2*wave l/(h:ℝ) := by
    rw [scale]
    exact Real.sq_sqrt (by positivity)
  have span : site.amplitude^x ≤ 2*(v:ℝ)^2 := by
    rw [← clock,sq,← mul_div_assoc]
    exact (le_div_iff₀ (zero_lt_one.trans_le hr)).mpr
      ((mul_le_mul_of_nonneg_left upper pos.le).trans_eq (by ring))
  have shift : (v:ℝ)^2 ≤ 2*(w:ℝ)^2 := by
    rw [sq,width]
    exact div_le_self (by positivity) hr
  have rows := registered_harmonic_source_jets input ns order shift
  have sameLetter (k : κ) (hk : k ∈ m.support) : k = l := by
    by_contra ne
    exact (Finsupp.mem_support_iff.mp hk) (Finsupp.single_eq_of_ne ne)
  have phase (k : κ) (hk : k ∈ m.support) :
      ContDiffOn ℝ ∞ (φ k) Ω ∧ ForcingJet (g+1) v Ω Z (fderiv ℝ (φ k)) p := by
    rw [sameLetter k hk]
    exact ⟨regular,phaseFee⟩
  have fast (k : κ) (hk : k ∈ m.support) : wave l ≤ wave k := by
    have eq : k = l := by
      by_contra ne
      exact (Finsupp.mem_support_iff.mp hk) (Finsupp.single_eq_of_ne ne)
    exact le_of_eq (congrArg wave eq.symm)
  let cov := ordinaryReturnCovectors center (v:ℝ) β (fun _ ↦ 1) u₁ u₂ a₁ a₂
  let C := fun z ↦ (cov z).1
  let D₁ := fun z ↦ (cov z).2
  let c := fun z ↦ χ z • C z
  let d := fun z ↦ χ z • D₁ z
  have uncut := registered_ordinary_profile_slow (N:=g+2) (d:=v) (w:=v) op sub le_rfl center β
    u₁ u₂ a₁ a₂ (ForcingJet.const (1:ℝ)) carrier
  have sc : ContDiffOn ℝ ∞ C Ω := by simpa only [one_smul] using uncut.1.smooth
  have sd : ContDiffOn ℝ ∞ D₁ Ω := by simpa only [one_smul] using uncut.2.1.smooth
  obtain ⟨P,smooth,left,right,reps,strain,velocity⟩ := buy site.reference site.smooth e
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart src) _ _) μ nz m φ wave (wave l) pos fast χ C D₁ T.1 T.2 frame strength
    Ω Z K b hb op sub target compact buffer cutoff input.2.2.1 cut.smooth sc sd
    (fun k hk ↦ (phase k hk).1) input.1 input.2.1 (geo.lower (Nat.le_succ _)) zero
  have paid := registered_ordinary_profile_slow (d:=v) op sub le_rfl center β u₁ u₂ a₁ a₂ cut carrier
  refine ⟨P,smooth,left,right,?_,?_,?_⟩
  · have pairEq : pair = fun z => ((carrier z).re • C z + (-(carrier z).im) • D₁ z,
        (carrier z).im • C z + (carrier z).re • D₁ z) := funext paid.2.2
    rw [pairEq]
    exact reps
  · have eq₁ : (fun z ↦ χ z • (pair z).1) =
        (fun z ↦ (carrier z).re • c z + (-(carrier z).im) • d z) := by
      funext z
      dsimp only [pair]
      rw [paid.2.2 z]
      dsimp only [c,d,C,D₁,cov]
      module
    have eq₂ : (fun z ↦ χ z • (pair z).2) =
        (fun z ↦ (carrier z).im • c z + (carrier z).re • d z) := by
      funext z
      dsimp only [pair]
      rw [paid.2.2 z]
      dsimp only [c,d,C,D₁,cov]
      module
    dsimp only [H₁,H₂]
    rw [eq₁,eq₂]
    exact strain
  let L := registeredSlotProfileFee (g+2) v β u₁ u₂ a₁ a₂ mask W
  have bound : L ≤ (v:ℝ)*profile*seed :=
    registered_slow_profile_bound (g+2) v β u₁ u₂ a₁ a₂ cut.budget.2.1 ns hl main first second
  have nn : 0 ≤ L := paid.1.budget.2.1
  have pp := phaseFee.budget.2.1
  have nx : 0 ≤ axis := by dsimp only [axis]; positivity
  have c₁ := registeredPaidLower paid.1
  have c₂ := registeredPaidLower paid.2.1
  obtain ⟨hh,leftStress⟩ := geo.registered_slow_stress op sub hcG hg le paid.1
  have rightStress := (geo.registered_slow_stress op sub hcG hg le paid.2.1).2
  let J₀ := H*(L/(v:ℝ)) + 2/(v:ℝ)^2*(axis*L) + |(1/2:ℝ)| * (t*seed)
  have residual := registered_rotating_residual_price j G c d T.1 T.2 m φ wave (wave l)
    op sub L (H*(L/(v:ℝ))) (t*seed) (fun _ ↦ p) (fun k hk ↦ (phase k hk).2)
    c₁ c₂ leftStress rightStress (registeredPaidLower rows.1) (registeredPaidLower rows.2)
  let freq := |(wave l)⁻¹| * (∑ k ∈ m.support, |(m k:ℝ)*(wave l/wave k)| * p)
  have frequency : freq = 2/(v:ℝ)^2*p := by
    have hp' : (0:ℝ) < h := zero_lt_one.trans_le hr
    rw [sq]
    simp [freq,m,Finsupp.support_single l hp.ne',hp.ne',div_self pos.ne',abs_of_pos hp',
      abs_of_pos hp,abs_of_pos (inv_pos.mpr pos)]
      <;> field_simp [pos.ne',hp'.ne'] <;> ring
  have charge : H*(L/(v:ℝ)) + (2:ℝ)^(g+1)*freq*(‖read‖*L) + |(1/2:ℝ)| * (t*seed) ≤ J₀ := by
    rw [frequency]
    exact le_of_eq (by dsimp only [J₀,axis]; ring)
  have error₁ := residual.1.increase charge
  have error₂ := residual.2.increase charge
  let cost := A*(|μ| * L) + D₀*J₀
  let fee := (v:ℝ)⁻¹*cost + (2:ℝ)^g*
    (∑ k ∈ m.support, |(m k:ℝ)*(wave l/wave k)| * p)*((wave l)⁻¹*cost)
  have same : fee = (v:ℝ)⁻¹*cost + (2:ℝ)^g*(2/(v:ℝ)^2)*p*cost := by
    dsimp only [fee]
    rw [scale]
    exact registered_harmonic_clock_fee l h hp wave pos g _ _
  have joint := registered_harmonic_joint_bound (μ:=μ) (source:=t) g v.property (le.trans hb)
    ns ha hd hh nx pp nn rows.1.budget.2.1 bound le_rfl
  have price : (v:ℝ)^3*fee ≤ seed*unit := by rw [same]; exact joint.1.2
  let weight : QuarticWeight n M :=
    ⟨1,fun _ ↦ 0,fun _ ↦ P.realField,fun _ ↦ P.imagField,contMDiff_const,
      fun _ ↦ P.realSmooth,fun _ ↦ wave l⟩
  let tab := WeightCarrierTable.integer weight (fun _ ↦ m) φ wave
  let a : Fin weight.count := ⟨0,Nat.zero_lt_one⟩
  have purchase := velocity v L J₀ (fun _ ↦ p) le c₁ c₂ error₁ error₂
    (fun k hk ↦ registeredPaidLower (phase k hk).2)
  have result := purchase.2 tab a rfl rfl rfl
  intro sample inside captured
  have away (z : X) (hz : z ∈ sample) (out : z ∉ Z) : e.symm z ∉ e.symm '' K := by
    rintro ⟨u,hu,sameY⟩
    have h₁ := congrArg e sameY
    rw [e.right_inv (target (buffer hu)),e.right_inv (target (inside hz))] at h₁
    exact out (captured ⟨h₁ ▸ hu,hz⟩)
  have collar (f : M → Y) (support : tsupport f ⊆ e.symm '' K)
      (z : X) (hz : z ∈ sample) (out : z ∉ Z) :
      (f ∘ (e.symm : X → M)) =ᶠ[𝓝 z] (0 : X → Y) := by
    have zero : e.symm z ∉ tsupport f := fun h => away z hz out (support h)
    exact (notMem_tsupport_iff_eventuallyEq.mp zero).comp_tendsto
      (e.continuousAt_symm (target (inside hz)))
  constructor
  · intro d₀ C₀ narrow osc₀ native fee₀ z hz
    have enough : registeredRotationFee g C₀ cost ≤ native := by
      have posC := osc₀.budget.2.1
      exact mul_le_mul_of_nonneg_left joint.2 (by positivity)
    have give (f : M → Y) (support : tsupport f ⊆ e.symm '' K)
        (localJet : ForcingJet (g+1) d₀ Ω Z (f ∘ (e.symm : X → M)) (registeredRotationFee g C₀ cost)) :
        NativePacketBound e z g site.δ f fee₀ :=
      ForcingJet.harmonic_native_bound
        (registered_pair_extend (localJet.increase enough) sample (collar f support))
        hz (target (inside hz)) (narrow.trans (le.trans hb))
        (Real.rpow_pos_of_pos site.positive _).le
    have fields := purchase.1 d₀ C₀ narrow osc₀
    exact ⟨give _ left fields.1,give _ right fields.2⟩
  intro allowance enough
  have vanish (z : X) (hz : z ∈ sample) (out : z ∉ Z) :
      ∀ᶠ y in 𝓝 z, fullIntegerVelocityOperators tab e y (some a) = 0 := by
    have gone : z ∉ K := fun h => out (captured ⟨h,hz⟩)
    filter_upwards [op.mem_nhds (inside hz),compact.isClosed.isOpen_compl.mem_nhds gone] with y hy off
    have notHere : e.symm y ∉ e.symm '' K := by
      rintro ⟨u,hu,sameY⟩
      have h₁ := congrArg e sameY
      rw [e.right_inv (target (buffer hu)),e.right_inv (target hy)] at h₁
      exact off (h₁ ▸ hu)
    exact fullIntegerVelocityOperators_zero_off_positions tab e y a
      (fun h => notHere (left h)) (fun h => notHere (right h))
  refine ⟨x,v,fee,band,span,?_,?_,price.trans enough⟩
  · exact registered_pair_extend result.1 sample
      (fun z hz out => (vanish z hz out).mono fun _ eq => congrArg Prod.fst eq)
  · exact registered_pair_extend result.2 sample
      (fun z hz out => (vanish z hz out).mono fun _ eq => congrArg Prod.snd eq)

/-- Read the native estimate at the square of the Gaussian width.
An affine phase in a neighborhood of each measured point suffices,
and both physical fields have the same cubic charge. -/
theorem registered_affine_native_packets
    {κ : Type*} [DecidableEq κ] (l : κ) (h : ℤ) (hp : 0 < h) (hi : h ≤ 4)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (g : ℕ) (v : Pos) (small : (v:ℝ) ≤ 1)
    (clock : (h:ℝ)*(v:ℝ)^2 = 2*wave l)
    (ξ : StrongDual ℝ X) (center : X) {Ω Z sample : Set X}
    (regular : ContDiffOn ℝ ∞ (φ l) Ω)
    (affine : ∀ z ∈ Z, φ l =ᶠ[𝓝 z] fun x ↦ ξ (x-center))
    (e : OpenPartialHomeomorph M X) (P : QuarticModeField n M)
    (δ seed unit : ℝ) (inside : δ ≤ wave l) (nn : 0 ≤ seed*unit)
    (native : ∀ (d₀ : Pos) (C₀ : ℝ), (d₀:ℝ) ≤ v →
      ForcingJet (g+1) d₀ Ω Z (materialIntegerPhase (Finsupp.single l h) φ wave) C₀ →
      let cost := registeredRotationFee g C₀ (seed*unit/(v:ℝ))
      let fee := (max 1 (δ/(d₀:ℝ)))^g * (cost/(d₀:ℝ))
      ∀ z ∈ sample, NativePacketBound e z g δ P.realField fee ∧
        NativePacketBound e z g δ P.imagField fee) :
    let p := (max 1 ‖(2:ℝ) • ξ‖)^(g+1)
    let osc := ‖Complex.ofRealCLM‖*p + (2:ℝ)^(g+1)*p*‖Complex.I‖
    ∃ fee : ℝ, 0 ≤ fee ∧ (v:ℝ)^3*fee ≤ seed*((2:ℝ)^g * registeredRotationFee g osc unit) ∧
      ∀ z ∈ sample, NativePacketBound e z g δ P.realField fee ∧
        NativePacketBound e z g δ P.imagField fee := by
  intro p osc
  let d₀ : Pos := ⟨(v:ℝ)^2,pow_pos v.property 2⟩
  have narrow : (d₀:ℝ) ≤ v := by
    change (v:ℝ)^2 ≤ v
    rw [sq]
    exact mul_le_of_le_one_right v.property.le small
  have h₄ : (h:ℝ) ≤ 4 := by exact_mod_cast hi
  have width : δ ≤ 2*(d₀:ℝ) := by
    change δ ≤ 2*(v:ℝ)^2
    linarith only [inside,clock,mul_le_mul_of_nonneg_right h₄ (sq_nonneg (v:ℝ))]
  have oscJet := ForcingJet.harmonic_affine_carrier l h hp φ wave (g+1) d₀ clock ξ center
    regular affine
  have nop : 0 ≤ osc := oscJet.budget.2.1
  let charge := registeredRotationFee g osc (seed*unit/(v:ℝ))
  have nc : 0 ≤ charge := by
    have env := div_nonneg nn v.property.le
    unfold charge registeredRotationFee
    positivity
  have left : 0 ≤ max 1 (δ/(d₀:ℝ)) := zero_le_one.trans (le_max_left _ _)
  have right : max 1 (δ/(d₀:ℝ)) ≤ 2 :=
    max_le (by norm_num) ((div_le_iff₀ d₀.property).2 width)
  refine ⟨(max 1 (δ/(d₀:ℝ)))^g * (charge/(d₀:ℝ)),
    mul_nonneg (pow_nonneg left _) (div_nonneg nc d₀.property.le),?_,
    native d₀ osc narrow oscJet⟩
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ left right g) (div_nonneg nc d₀.property.le))
    (pow_nonneg v.property.le 3)).trans
  apply le_of_eq
  dsimp only [charge,d₀,registeredRotationFee]
  field_simp [v.property.ne']
  <;> ring

#print axioms registered_affine_native_packets

/-- Use the exact fields supplied by the ordinary double-kernel construction.
The affine wave pays the native cost at the squared width, while the
demodulated pair is still paid at the Gaussian width itself. -/
theorem exists_registered_affine_window_fields
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (grade : ℕ) (cG G₀ B₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hB : 0 ≤ B₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    let g := grade+2
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧
    ∀ (site : MixedPhysicalSite κ «ι» n M) (src : «ι»)
      (l : κ) (h : ℤ) (_ : 1 ≤ h) (_ : h ≤ 4)
      (low high x : ℝ) (_ : x = low ∨ x = high),
    let e := site.chart src
    let φ := site.phase src
    let wave := site.wavelength src
    let m := Finsupp.single l h
    let carrier := materialIntegerPhase m φ wave
    let G := site.reference ∘ (e.symm : X → M)
    let μ := site.σ
    wave l = site.amplitude^x →
    ∀ (Ω Z K : Set X) (b v w : Pos) (p : ℝ), (b:ℝ) ≤ 1 → (v:ℝ) ≤ b →
      (v:ℝ) = registeredHarmonicScale (wave l) h → (w:ℝ)^2 = wave l →
      IsOpen Ω → Z ⊆ Ω → Ω ⊆ e.target → IsCompact K → K ⊆ Ω →
    ContDiffOn ℝ ∞ (φ l) Ω → ForcingJet (g+1) v Ω Z (fderiv ℝ (φ l)) p →
    ∀ (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q),
    let B := physicalMaterialShapeRow j μ G frame strength
    PhysicalSourceRowGeometry j μ G frame strength Ω Z b b (g+2) cG G₀ R₀ R_B F₀ E₀ →
    (∀ z ∈ Z, ‖B z‖ ≤ B₀) →
    ∀ (χ : X → ℝ) (mask seed : ℝ) (N : ℕ) (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)),
    tsupport χ ⊆ K → ForcingJet (g+2) v Ω Z χ mask → 0 ≤ seed →
    g+2 ≤ N → IntegerReturnInput Ω Z K (w:ℝ) N seed T →
    ∀ (center : X) (β : Fin 2 → StrongDual ℝ X) (u₁ u₂ : SchwartzMap X ℂ)
      (a₁ a₂ : SchwartzMap X (StrongDual ℝ X)) (lead tail : ℝ), 0 ≤ lead →
    schwartzPacketPrice 0 (g+2) u₁ + schwartzPacketPrice 0 (g+2) u₂ ≤ lead*seed →
    (v:ℝ)*schwartzPacketPrice 0 (g+2) a₁ ≤ tail*seed →
    (v:ℝ)*schwartzPacketPrice 0 (g+2) a₂ ≤ tail*seed →
    let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let t := (2:ℝ)^(g+2)
    let W := ‖(1:ℂ)‖
    let r := ‖Complex.reCLM‖+‖Complex.imCLM‖
    let leading := t*(r*(t*W*lead))*‖sharp (β 0)‖ +
      t*(r*(t*(t*W*‖Complex.I‖)*lead))*‖sharp (β 1)‖
    let correction := ‖sharp‖*(t*(‖Complex.reCLM‖*W)*tail+t*(‖Complex.imCLM‖*W)*tail)
    let profile := t*mask*(leading+correction)
    let read := (contractionKernelCovectorOperator j.toLinearMap).comp
      (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
    let axis := (2:ℝ)^(g+1)*p*‖read‖
    let H := registeredSlowStressPrice j (g+1) cG G₀
    let unit := registeredGaussianUnit g A D₀ μ H axis p profile t
    let pair := ordinaryReturnCovectors center (v:ℝ) β carrier u₁ u₂ a₁ a₂
    ∀ (U V : M → Y), tsupport U ⊆ e.symm '' tsupport χ →
      tsupport V ⊆ e.symm '' tsupport χ →
      RegisteredSlotRepresentatives j met μ G frame strength e Ω χ pair carrier T.1 T.2 U V →
    ∀ (ξ : StrongDual ℝ X) (base : X), site.δ ≤ wave l →
      (∀ z ∈ Z, φ l =ᶠ[𝓝 z] fun y ↦ ξ (y-base)) →
    let p₀ := (max 1 ‖(2:ℝ) • ξ‖)^(g+1)
    let osc := ‖Complex.ofRealCLM‖*p₀ + (2:ℝ)^(g+1)*p₀*‖Complex.I‖
    ∃ P : QuarticModeField n M, P.realField = U ∧ P.imagField = V ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ e.symm '' tsupport χ ∧
      ∀ sample ⊆ Ω, K ∩ sample ⊆ Z →
        RegisteredHarmonicPairJet site grade low high (seed*unit) src Ω sample m P ∧
        ∃ fee : ℝ, 0 ≤ fee ∧ (v:ℝ)^3*fee ≤ seed*((2:ℝ)^g * registeredRotationFee g osc unit) ∧
        ∀ z ∈ sample, NativePacketBound e z g site.δ P.realField fee ∧
          NativePacketBound e z g site.δ P.imagField fee := by
  intro g
  obtain ⟨A,D₀,ha,hd,buy⟩ := exists_registered_rotating_window (M:=M) (κ:=κ) («ι»:=«ι») (q:=q)
    j met positive grade cG G₀ B₀ R₀ R_B F₀ E₀ hcG hg hB hR hright hF hE
  refine ⟨A,D₀,ha,hd,?_⟩
  intro site src l h lo hi low high x band e φ wave m carrier G μ clock Ω Z K b v w p
    hb le scale width op sub target compact buffer regular phaseFee frame strength B geo zero χ mask seed N T
    cutoff cut ns order input center β u₁ u₂ a₁ a₂ lead tail hl main first second
    sharp t W r leading correction profile read axis H unit pair U V left right rows ξ base small affine p₀ osc
  obtain ⟨P,smooth,real,imag,placed,_,get⟩ := buy site src l h lo hi low high x band
    clock Ω Z K b v w p hb le scale width op sub target compact buffer regular phaseFee
    frame strength geo zero χ mask seed N T cutoff cut ns order input center β u₁ u₂ a₁ a₂
    lead tail hl main first second
  have inside := Set.image_mono (f:=(e.symm : X → M)) buffer
  have support := Set.image_mono (f:=(e.symm : X → M)) (cutoff.trans buffer)
  obtain ⟨hu,hv⟩ := RegisteredSlotRepresentatives.unique_fields placed rows
    (real.trans inside) (imag.trans inside) (left.trans support) (right.trans support)
  refine ⟨P,hu,hv,smooth,?_,?_⟩
  · rw [hu,hv]
    exact union_subset left right
  intro sample within₀ covered
  obtain ⟨native,home⟩ := get sample within₀ covered
  have price := home (seed*unit) le_rfl
  have nn : 0 ≤ seed*unit := by
    obtain ⟨_,u,fee,_,_,one,_,cost⟩ := price
    exact (mul_nonneg (pow_nonneg u.property.le 3) one.budget.2.1).trans cost
  have hp : 0 < h := by omega
  have pos : 0 < wave l := by rw [clock]; exact Real.rpow_pos_of_pos site.positive _
  have hr : (0:ℝ) < (h:ℝ) := by exact_mod_cast hp
  have pulse : (h:ℝ)*(v:ℝ)^2 = 2*wave l := by
    rw [scale,registeredHarmonicScale,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hr.ne']
  exact ⟨price,registered_affine_native_packets l h hp hi φ wave g v (le.trans hb)
    pulse ξ base regular affine e P site.δ seed unit small nn native⟩


/-- A native derivative costs one more physical velocity factor. The
clock is allowed to be wider than the physical increment. Its conversion
to the observed price does not charge another change of band. -/
theorem registered_harmonic_native_transport
    {h e τ extra seed unit fee transition fixed : ℝ} {i : ℕ} {d : Pos}
    (incoming : ForcingSeedRate) (hp : 0 < h) (width : h^e ≤ 2*(d:ℝ)^2)
    (ns : 0 ≤ seed) (paid : seed ≤ incoming.value h (h^e) τ i * h^(-extra))
    (nn : 0 ≤ fee) (native : (d:ℝ)^3 * fee ≤ seed*unit)
    (tr : 0 ≤ transition) (nf : 0 ≤ fixed) (cap : transition*unit ≤ fixed) :
    let growth := (incoming.loss:ℝ)*τ + extra + ((i+1:ℕ):ℝ)*e/2
    transition * fee ≤ 8*(incoming.coefficient:ℝ)*fixed *
      h^(-growth - e*((i+1:ℕ):ℝ)) := by
  intro growth
  have dp : 0 < h^e := Real.rpow_pos_of_pos hp _
  have pos := d.property
  have root : Real.sqrt (h^e) ≤ 2*(d:ℝ) := by
    nlinarith [Real.sq_sqrt dp.le]
  have cube : (Real.sqrt (h^e))^3 ≤ 8*(d:ℝ)^3 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) root 3).trans_eq (by ring)
  have both : (d:ℝ)^3 * (transition * fee) ≤ seed*fixed := by
    calc
      _ = transition * ((d:ℝ)^3 * fee) := by ring
      _ ≤ transition * (seed * unit) := mul_le_mul_of_nonneg_left native tr
      _ = seed * (transition * unit) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cap ns
  have price : transition*fee ≤
      8*(seed*fixed)*((Real.sqrt (h^e))^3)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (Real.sqrt_pos.2 dp) 3)]
    exact (mul_le_mul_of_nonneg_left cube (mul_nonneg tr nn)).trans
      (by nlinarith only [both])
  apply (price.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right paid nf) (by norm_num : (0:ℝ) ≤ 8))
    (by positivity))).trans_eq
  dsimp only [growth,ForcingSeedRate.value]
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast dp.le,← Real.rpow_neg dp.le,
    ← Real.rpow_mul hp.le,← Real.rpow_mul hp.le]
  have expo : -((incoming.loss:ℝ)*τ + extra + ((i+1:ℕ):ℝ)*e/2) - e*((i+1:ℕ):ℝ) =
      -(incoming.loss:ℝ)*τ + e*(-3*(i:ℝ)/2) + (-extra) + e*(-((1/2:ℝ)*(3:ℕ))) := by
    push_cast
    ring
  rw [expo,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_add hp]
  ring

/-- In the harmonic budget the extra half-power in the native price
cancels exactly. The remaining loss only comes from the count and seed. -/
theorem registered_harmonic_paid_slack
    (i : Fin 3) (incoming : ForcingSeedRate) (e τ extra loss decay : ℝ)
    (count : loss + (incoming.loss:ℝ)*τ + extra < 1/40)
    (error : 2+1/8 + loss < ((i.succ.val:ℝ)+1)/2 + decay) :
    0 < registeredHarmonicSlack i.succ e loss
      ((incoming.loss:ℝ)*τ + extra + ((i.val+1:ℕ):ℝ)*e/2) decay := by
  unfold registeredHarmonicSlack
  apply lt_min
  · change 0 < ((i.val+1:ℕ):ℝ)*e/2 + 1/40 - loss -
      ((incoming.loss:ℝ)*τ + extra + ((i.val+1:ℕ):ℝ)*e/2)
    linarith only [count]
  · linarith only [error]

#print axioms registered_harmonic_native_transport
#print axioms registered_harmonic_paid_slack


/-- The affine clock compares every derivative width with the squared
profile width. The sum over the requested orders is fixed by the atlas. -/
private theorem registered_transport_squared_window {T δ d C B a : ℝ} {m : ℕ}
    (tr : 0 ≤ T) (pos : 0 < d) (width : δ ≤ 2*d) (nn : 0 ≤ C)
    (small : C ≤ B*a) {k : ℕ} (le : k ≤ m) :
    packetTransportPrice T k * ((max 1 (δ/d))^k*C) ≤
      (forcingTransitionPrice T m * (2:ℝ)^m * B) * a := by
  have nonneg (q : ℕ) : 0 ≤ packetTransportPrice T q := by
    unfold packetTransportPrice
    positivity
  have trans : packetTransportPrice T k ≤ forcingTransitionPrice T m :=
    Finset.single_le_sum (f:=packetTransportPrice T) (fun i _ => nonneg i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  have up : max 1 (δ/d) ≤ 2 := max_le (by norm_num) ((div_le_iff₀ pos).2 width)
  have change := (pow_le_pow_left₀ (zero_le_one.trans (le_max_left (1:ℝ) (δ/d))) up k).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le)
  apply (mul_le_mul trans (mul_le_mul change small nn (by positivity))
    (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) nn)
    ((nonneg k).trans trans)).trans_eq
  ring

/-- Combine the ordinary slot error with the two estimates on the same
placed fields. The output is the positive harmonic used by the grid.
The seed charge for the pair is common to all cells at this order. -/
theorem registered_affine_slot_bounds
    (site : MixedPhysicalSite κ «ι» n M) (r : «ι») (m : ℕ) (i : Fin 3)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (l : κ) (h : ℤ) (lo : 1 ≤ h) (hi : h ≤ 4)
    (rows : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    (Ω Z K sample : Set X) (W : Set M) (χ : X → ℝ) (U V : M → Y) (v : Pos)
    (incoming : ForcingSeedRate) (τ extra seed unit nativeUnit fixed pairCap errCap : ℝ)
    (low high bound decay C : ℝ) (err : X → ChartForm X) :
    let e := site.chart r
    let T := site.transition m
    let s := Finsupp.single l h
    let wave := site.wavelength r
    let phase := materialIntegerPhase s (site.phase r) wave
    let limit := incoming.value site.amplitude site.δ τ i.val * site.amplitude^(-extra)
    let growth := (incoming.loss:ℝ)*τ + extra + (i.succ.val:ℝ)*site.exponent/2
    let width : Pos := ⟨(v:ℝ)^2,pow_pos v.property 2⟩
    IsOpen Ω → sample ⊆ Ω → Ω ⊆ e.target → K ∩ sample ⊆ Z →
    e.symm '' tsupport χ ⊆ W → W ⊆ e.symm '' sample → W ⊆ site.window r →
    site.δ ≤ wave l → (v:ℝ) = registeredHarmonicScale (wave l) h →
    0 ≤ seed → seed ≤ limit → 0 ≤ pairCap → unit ≤ pairCap →
    0 ≤ fixed → packetTransitionPrice T (m+2)*nativeUnit ≤ fixed →
    8*(incoming.coefficient:ℝ)*fixed ≤ bound →
    forcingTransitionPrice T m * (2:ℝ)^m * errCap ≤ bound →
    0 ≤ C → C ≤ errCap * site.amplitude^decay →
    ContDiffOn ℝ ∞ err Ω →
    (∀ x ∈ Ω, ∀ u w : X, quarticPacketComponent e u w
      (linearStrain (I:=IM) site.σ site.reference U) x -
      (phase x * integerReturnPrincipal j rows u w x).re = err x u w) →
    (∀ q ≤ m, ∀ u w : X, ForcingJet q width Ω Ω (fun x => err x u w) (C*‖u‖*‖w‖)) →
    (∃ P : QuarticModeField n M, P.realField = U ∧ P.imagField = V ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ e.symm '' tsupport χ ∧
      ∀ window₀ ⊆ Ω, K ∩ window₀ ⊆ Z →
        RegisteredHarmonicPairJet site m low high (seed*unit) r Ω window₀ s P ∧
        ∃ fee : ℝ, 0 ≤ fee ∧ (v:ℝ)^3*fee ≤ seed*nativeUnit ∧
        ∀ z ∈ window₀, NativePacketBound e z (m+2) site.δ P.realField fee ∧
          NativePacketBound e z (m+2) site.δ P.imagField fee) →
    ∃ (P : QuarticModeField n M) (freq : ℝ), freq ≠ 0 ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ W ∧
      RegisteredHarmonicPairJet site m low high (limit*pairCap) r Ω sample s P ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
      IsOpen Ω ∧ sample ⊆ Ω ∧ Ω ⊆ e.target ∧ W ⊆ e.symm '' sample ∧ W ⊆ site.window r ∧
      ∃ (d : Pos) (C D₀ : ℝ) (err : X → ChartForm X), 0 ≤ C ∧
        ContDiffOn ℝ ∞ err Ω ∧
        (∀ x ∈ Ω, ∀ u w : X, quarticPacketComponent e u w
          (linearStrain (I:=IM) site.σ site.reference P.realField) x -
          (phase x * integerReturnPrincipal j rows u w x).re = err x u w) ∧
        (∀ q ≤ m, ∀ u w : X, ForcingJet q d Ω sample (fun x => err x u w) (C*‖u‖*‖w‖)) ∧
        (∀ x ∈ sample, NativePacketBound e x (m+2) site.δ P.realField D₀ ∧
          NativePacketBound e x (m+2) site.δ P.imagField D₀) ∧
        packetTransitionPrice T (m+2)*D₀ ≤ bound*site.amplitude^(-growth-site.exponent*(i.succ.val:ℝ)) ∧
        ∀ k ≤ m, packetTransportPrice T k * ((max 1 (site.δ/(d:ℝ)))^k*C) ≤ bound*site.amplitude^decay := by
  intro e T s wave phase limit growth width op sub target held inside cover window
    increment scale ns paid hp pairBound nf cap move travel nn price reg actual jets fields
  obtain ⟨P,real,_,smooth,placed,get⟩ := fields
  obtain ⟨home,D₀,nd,native,packet⟩ := get sample sub held
  have pos : 0 < wave l :=
    (Real.rpow_pos_of_pos site.positive site.exponent).trans_le increment
  have hr : (0:ℝ) < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  have narrow : site.δ ≤ 2*(v:ℝ)^2 := by
    have four : (h:ℝ) ≤ 4 := by exact_mod_cast hi
    rw [scale,registeredHarmonicScale,Real.sq_sqrt (by positivity),← mul_div_assoc]
    exact increment.trans ((le_div_iff₀ hr).mpr
      ((mul_le_mul_of_nonneg_left four pos.le).trans_eq (by ring)))
  have tr : 0 ≤ T := zero_le_one.trans
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside m).1
  refine ⟨P,wave l,pos.ne',placed.trans inside,?_,smooth,op,sub,target,cover,window,
    width,C,D₀,err,nn,reg,?_,?_,packet,?_,?_⟩
  · obtain ⟨x,d,p,band,span,left,right,cost⟩ := home
    exact ⟨x,d,p,band,span,left,right,cost.trans ((mul_le_mul_of_nonneg_left pairBound ns).trans
      (mul_le_mul_of_nonneg_right paid hp))⟩
  · rw [real]
    exact actual
  · intro q hq u w
    have jet := jets q hq u w
    exact ⟨jet.smooth,jet.budget.1,jet.budget.2.1,fun k hk z hz => jet.budget.2.2 k hk z (sub hz)⟩
  · have nt : 0 ≤ packetTransitionPrice T (m+2) := by unfold packetTransitionPrice; positivity
    exact (registered_harmonic_native_transport (e:=site.exponent) (τ:=τ) (extra:=extra)
      (i:=i.val) (d:=v) incoming site.positive narrow ns paid nd native nt nf cap).trans
        (mul_le_mul_of_nonneg_right move (Real.rpow_nonneg site.positive.le _))
  · intro k hk
    exact (registered_transport_squared_window tr width.property narrow nn price hk).trans
      (mul_le_mul_of_nonneg_right travel (Real.rpow_nonneg site.positive.le _))

/-- Work on the open physical ball with the actual two fields of the
ordinary solve. Only the representatives need a larger chart. The affine
germ pays for all phase derivatives. The flat cutoff contains both rows,
and the ordinary residual enters with its original real principal. -/
theorem exists_registered_affine_physical_slot
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (grade : ℕ) (cG G₀ B₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hB : 0 ≤ B₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    let g := grade+2
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧
    ∀ (site : MixedPhysicalSite κ «ι» n M) (src : «ι»)
      (l : κ) (h : ℤ) (_ : 1 ≤ h) (_ : h ≤ 4)
      (low high x : ℝ) (_ : x = low ∨ x = high),
    let e := site.chart src
    let φ := site.phase src
    let wave := site.wavelength src
    let m := Finsupp.single l h
    let carrier := materialIntegerPhase m φ wave
    let G := site.reference ∘ (e.symm : X → M)
    let μ := site.σ
    wave l = site.amplitude^x →
    ∀ (Ω large : Set X) (b v w : Pos) (ξ : StrongDual ℝ X) (base : X),
    let p := ‖ξ‖
    (b:ℝ) ≤ 1 → (v:ℝ) ≤ b →
    (v:ℝ) = registeredHarmonicScale (wave l) h → (w:ℝ)^2 = wave l →
    site.δ ≤ wave l → IsOpen Ω → Ω ⊆ large → Ω ⊆ e.target →
    (∀ z ∈ Ω, φ l =ᶠ[𝓝 z] fun y ↦ ξ (y-base)) →
    ∀ (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q),
    let B := physicalMaterialShapeRow j μ G frame strength
    PhysicalSourceRowGeometry j μ G frame strength Ω Ω b b (g+2) cG G₀ R₀ R_B F₀ E₀ →
    (∀ z ∈ Ω, ‖B z‖ ≤ B₀) →
    ∀ (χ : X → ℝ) (mask seed : ℝ) (N : ℕ) (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)),
    HasCompactSupport χ → tsupport χ ⊆ Ω → ForcingJet (g+2) v Ω Ω χ mask → 0 ≤ seed →
    g+2 ≤ N → ForcingJet N w Ω Ω T.1 seed → ForcingJet N w Ω Ω T.2 seed →
    (∀ y ∈ Ω, χ y ≠ 1 → T.1 y = 0 ∧ T.2 y = 0) →
    ∀ (center : X) (β : Fin 2 → StrongDual ℝ X) (u₁ u₂ : SchwartzMap X ℂ)
      (a₁ a₂ : SchwartzMap X (StrongDual ℝ X)) (lead tail : ℝ), 0 ≤ lead →
    schwartzPacketPrice 0 (g+2) u₁ + schwartzPacketPrice 0 (g+2) u₂ ≤ lead*seed →
    (v:ℝ)*schwartzPacketPrice 0 (g+2) a₁ ≤ tail*seed →
    (v:ℝ)*schwartzPacketPrice 0 (g+2) a₂ ≤ tail*seed →
    let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let t := (2:ℝ)^(g+2)
    let W := ‖(1:ℂ)‖
    let r := ‖Complex.reCLM‖+‖Complex.imCLM‖
    let leading := t*(r*(t*W*lead))*‖sharp (β 0)‖ +
      t*(r*(t*(t*W*‖Complex.I‖)*lead))*‖sharp (β 1)‖
    let correction := ‖sharp‖*(t*(‖Complex.reCLM‖*W)*tail+t*(‖Complex.imCLM‖*W)*tail)
    let profile := t*mask*(leading+correction)
    let read := (contractionKernelCovectorOperator j.toLinearMap).comp
      (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
    let axis := (2:ℝ)^(g+1)*p*‖read‖
    let H := registeredSlowStressPrice j (g+1) cG G₀
    let unit := registeredGaussianUnit g A D₀ μ H axis p profile t
    let pair := ordinaryReturnCovectors center (v:ℝ) β carrier u₁ u₂ a₁ a₂
    ∀ (U V : M → Y), tsupport U ⊆ e.symm '' tsupport χ →
      tsupport V ⊆ e.symm '' tsupport χ →
      RegisteredSlotRepresentatives j met μ G frame strength e large χ pair carrier T.1 T.2 U V →
    let p₀ := (max 1 ‖(2:ℝ) • ξ‖)^(g+1)
    let osc := ‖Complex.ofRealCLM‖*p₀ + (2:ℝ)^(g+1)*p₀*‖Complex.I‖
    ∀ (W : Set M) (i : Fin 3) (incoming : ForcingSeedRate)
      (τ extra fixed pairCap errCap bound decay total : ℝ),
    let tr := site.transition grade
    let limit := incoming.value site.amplitude site.δ τ i.val * site.amplitude^(-extra)
    let growth := (incoming.loss:ℝ)*τ + extra + (i.succ.val:ℝ)*site.exponent/2
    let width : Pos := ⟨(v:ℝ)^2,pow_pos v.property 2⟩
    let combine := fun (u z : StrongDual ℝ S) =>
      Complex.ofRealCLM.comp u + Complex.I • (Complex.ofRealCLM.comp z)
    let forcing := fun z => combine (T.1 z) (T.2 z)
    let principal := fun z u a =>
      (carrier z * forcing z (j.symm (symmetricSquareProduct X u a))).re
    e.symm '' tsupport χ ⊆ W → W ⊆ e.symm '' Ω → W ⊆ site.window src →
    seed ≤ limit → 0 ≤ pairCap → unit ≤ pairCap → 0 ≤ fixed →
    packetTransitionPrice tr g * ((2:ℝ)^g * registeredRotationFee g osc unit) ≤ fixed →
    8*(incoming.coefficient:ℝ)*fixed ≤ bound →
    forcingTransitionPrice tr grade * (2:ℝ)^grade * errCap ≤ bound →
    total ≤ errCap * site.amplitude^decay →
    0 ≤ total → (∃ err : X → ChartForm X, ContDiffOn ℝ ∞ err Ω ∧
      (∀ z ∈ Ω, ∀ u a, quarticPacketComponent e u a (linearStrain (I:=IM) μ site.reference U) z -
        principal z u a = err z u a) ∧
      (∀ k ≤ grade, ∀ u a : X, ForcingJet k width Ω Ω (fun z => err z u a) (total*‖u‖*‖a‖))) →
    ∃ (P : QuarticModeField n M) (freq : ℝ), freq ≠ 0 ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ W ∧
      RegisteredHarmonicPairJet site grade low high (limit*pairCap) src Ω Ω m P ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
      IsOpen Ω ∧ Ω ⊆ e.target ∧ W ⊆ e.symm '' Ω ∧ W ⊆ site.window src ∧
      ∃ (d : Pos) (C D₀ : ℝ) (err : X → ChartForm X), 0 ≤ C ∧
        ContDiffOn ℝ ∞ err Ω ∧
        (∀ x ∈ Ω, ∀ u w : X, quarticPacketComponent e u w
          (linearStrain (I:=IM) site.σ site.reference P.realField) x -
          (carrier x * integerReturnPrincipal j T u w x).re = err x u w) ∧
        (∀ q ≤ grade, ∀ u w : X, ForcingJet q d Ω Ω (fun x => err x u w) (C*‖u‖*‖w‖)) ∧
        (∀ x ∈ Ω, NativePacketBound e x (grade+2) site.δ P.realField D₀ ∧
          NativePacketBound e x (grade+2) site.δ P.imagField D₀) ∧
        packetTransitionPrice tr (grade+2)*D₀ ≤ bound*site.amplitude^(-growth-site.exponent*(i.succ.val:ℝ)) ∧
        ∀ k ≤ grade, packetTransportPrice tr k * ((max 1 (site.δ/(d:ℝ)))^k*C) ≤ bound*site.amplitude^decay := by
  intro g
  obtain ⟨A,D₀,ha,hd,buy⟩ := exists_registered_affine_window_fields (M:=M) (κ:=κ) («ι»:=«ι») (q:=q)
    j met positive grade cG G₀ B₀ R₀ R_B F₀ E₀ hcG hg hB hR hright hF hE
  refine ⟨A,D₀,ha,hd,?_⟩
  intro site src l h lo hi low high x band e φ wave m carrier G μ clock Ω large b v w ξ base p
    hb le scale sq increment op sub target affine frame strength B geo zero χ mask seed N T
    compact inside jets ns ord re im away center β u₁ u₂ a₁ a₂ lead tail hl left right first
    sharp t W₀ coeff leading correction profile read axis H unit pair U V su sv reps p₀ osc
    W i incoming τ extra fixed pairCap errCap bound decay total tr limit growth width combine forcing
    principal held cover window paid np cap nf native price transport small nn residual
  have regular : ContDiffOn ℝ ∞ (φ l) Ω :=
    (show ContDiff ℝ ∞ (fun y ↦ ξ (y-base)) from ξ.contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffOn.congr (fun y hy => (affine y hy).eq_of_nhds)
  have phaseJet : ForcingJet (g+1) v Ω Ω (fderiv ℝ (φ l)) p := by
    apply ForcingJet.congr op Subset.rfl (ForcingJet.const ξ)
    intro y hy
    have E : φ l =ᶠ[𝓝 y] fun z ↦ ξ z - ξ base := by simpa only [map_sub] using affine y hy
    exact E.fderiv_eq.trans ((ξ.hasFDerivAt.sub_const (ξ base)).fderiv)
  have input : IntegerReturnInput Ω Ω (tsupport χ) (w:ℝ) N seed T := by
    refine ⟨re.smooth,im.smooth,?_,fun k hk z hz => ⟨re.budget.2.2 k hk z hz,im.budget.2.2 k hk z hz⟩⟩
    intro y hy out
    exact away y hy (by rw [image_eq_zero_of_notMem_tsupport out]; exact zero_ne_one)
  have fields := buy site src l h lo hi low high x band clock Ω Ω (tsupport χ) b v w p hb le scale
    sq op Subset.rfl target compact inside regular phaseJet frame strength geo zero χ mask seed N T
    Subset.rfl jets ns ord input center β u₁ u₂ a₁ a₂ lead tail hl left right first U V su sv
    ⟨reps.1.mono sub,reps.2.mono sub⟩ ξ base increment affine
  obtain ⟨err,smooth,val,deriv⟩ := residual
  have both := registered_affine_slot_bounds site src grade i j l h lo hi T Ω Ω (tsupport χ) Ω
    W χ U V v incoming τ extra seed unit ((2:ℝ)^g * registeredRotationFee g osc unit)
    fixed pairCap errCap low high bound decay total err op Subset.rfl target inter_subset_right
    held cover window increment scale ns paid np cap nf native price transport nn small smooth val deriv fields
  obtain ⟨P,freq,nz,placed,cost,sV,hΩ,_,tar,cov,win,bill⟩ := both
  exact ⟨P,freq,nz,placed,cost,sV,hΩ,tar,cov,win,bill⟩

#print axioms exists_registered_affine_physical_slot

#print axioms registered_affine_slot_bounds

#print axioms exists_registered_affine_window_fields

#print axioms exists_registered_rotating_window

end CriticalEmbedding.Convergence
end
