import CriticalEmbedding.Convergence.PhysicalReachedPositiveMotion

/-! Actual two-quadrature movement on the paid sample set. The connection
part is charged from the position jets, using the same `frame`, without
any separately postulated bounds on the homogeneous stress. -/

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
open Endpoint.GaussianPrimary Correction.IntegerCarriers CriticalEmbedding.NewBatch08
local notation "IM" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
variable {κ ι₁ : Type*} [Fintype ι₁]

/-- Equal to the two ordinary return covectors before the outer mask. -/
def preclosedCovectors (d : Pos) (c : X) (β : Fin 2 → StrongDual ℝ X)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (carrier : X → ℂ) : X → X × X :=
    let y := fun x : X ↦ (d:ℝ)⁻¹ • (x-c)
    let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let plus := fun x ↦ carrier x * (A (y x) + B (y x))
    let minus := fun x ↦ carrier x * Complex.I * (A (y x) - B (y x))
    let smallR := fun x ↦ (carrier x).re • a (y x) - (carrier x).im • b (y x)
    let smallI := fun x ↦ (carrier x).re • b (y x) + (carrier x).im • a (y x)
    fun x ↦
      ((d:ℝ) • ((plus x).re • sharp (β 0) + (minus x).re • sharp (β 1)) +
          (d:ℝ)^2 • sharp (smallR x),
       (d:ℝ) • ((plus x).im • sharp (β 0) + (minus x).im • sharp (β 1)) +
          (d:ℝ)^2 • sharp (smallI x))

def preclosedPrice (N : ℕ) (d : Pos) (β : Fin 2 → StrongDual ℝ X)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (K W : ℝ) : ℝ :=
    let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let t := (2:ℝ)^N
    let p := schwartzPacketPrice 0 N A + schwartzPacketPrice 0 N B
    let q := fun (f : SchwartzMap X (StrongDual ℝ X)) ↦ schwartzPacketPrice 0 N f
    let leading := fun r : ℝ ↦ t*(r*(t*W*p))*‖sharp (β 0)‖ +
      t*(r*(t*(t*W*‖Complex.I‖)*p))*‖sharp (β 1)‖
    let correction := fun u v : ℝ ↦ ‖sharp‖ * (t*(‖Complex.reCLM‖*W)*u + t*(‖Complex.imCLM‖*W)*v)
    let cost := fun r u v : ℝ ↦ t*K*(|(d:ℝ)| *leading r + |(d:ℝ)^2| *correction u v)
    max (cost ‖Complex.reCLM‖ (q a) (q b)) (cost ‖Complex.imCLM‖ (q b) (q a))

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

private abbrev ordinaryPaidDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] ordinaryPaidDualSeminorm

private abbrev ordinaryPaidFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev ordinaryPaidFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] ordinaryPaidFormNorm ordinaryPaidFormSeminorm

private abbrev ordinaryPaidFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] ordinaryPaidFormSpace

private abbrev ordinaryPaidReadNorm (W V : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Norm (ChartForm W →L[ℝ] StrongDual ℝ V) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm W) (F := StrongDual ℝ V)

attribute [local instance 2450] ordinaryPaidReadNorm

def preclosedStressPrice (N : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X) (cG G₀ : ℝ)
    (b w : Pos) (L : ℝ) : ℝ :=
    let R := (2:ℝ)^N*G₀*slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
    let D₀ := ‖integerFeedbackStressRead j‖*((2:ℝ)^N*R*(G₀/(b:ℝ)))
    let axis := EuclideanSpace.basisFun (Fin n) ℝ
    let H := fun i ↦ D₀ * ‖axis i‖
    let dual := fun i ↦ InnerProductSpace.toDual ℝ X (axis i)
    let read := fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (axis i) : StrongDual ℝ X →L[ℝ] ℝ)
    let slot := fun i ↦ ‖(EuclideanSpace.proj i : X →L[ℝ] ℝ)‖ * L
    ∑ i, ((2:ℝ)^N*slot i*H i + ∑ l, (2:ℝ)^N*(‖read l‖*(slot i/(w:ℝ)))*
      ‖mixedStressCovector j (dual l) (dual i)‖)

private theorem smallerJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ} {w : Pos} {Ω Z : Set X} {f : X → V} {K : ℝ}
    (paid : ForcingJet (m+1) w Ω Z f K) : ForcingJet m w Ω Z f K :=
  ⟨paid.smooth,paid.smooth.of_le (by simp),paid.budget.2.1,
    fun k hk ↦ paid.budget.2.2 k (hk.trans (Nat.le_succ _))⟩

set_option maxHeartbeats 5600000 in
/-- Apply to the four Schwartz profiles that solve the projected row
equations. No other displacement is selected for the motion estimate. -/
theorem exists_priced_ordinary_pair [T2Space M]
    {q : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (g : ℕ) (cG G₀ Mrow R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hm : 0 ≤ Mrow) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ A₀ D₀ : ℝ, 0 ≤ A₀ ∧ 0 ≤ D₀ ∧
    ∀ (site : MixedPhysicalSite κ ι₁ n M) (i : ι₁)
      (F : M → Y) (_ : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (μ : ℝ) (_ : μ ≠ 0)
      (d w b : Pos) (c : X) (β : Fin 2 → StrongDual ℝ X)
      (A B' : SchwartzMap X ℂ) (a b' : SchwartzMap X (StrongDual ℝ X))
      (χ : X → ℝ) (carrier : X → ℂ) (T₁ T₂ : X → StrongDual ℝ S)
      (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
      (Ω Z K : Set X) (cut W R : ℝ), (w:ℝ) ≤ d → (w:ℝ) ≤ b → (b:ℝ) ≤ 1 →
      IsOpen Ω → Z ⊆ Ω → Ω ⊆ (site.chart i).target →
      IsCompact K → K ⊆ Ω → tsupport χ ⊆ K → (∀ x ∈ Ω, x ∉ K → T₁ x = 0 ∧ T₂ x = 0) →
      ForcingJet (g+2) w Ω Z χ cut → ForcingJet (g+2) w Ω Z carrier W →
      ForcingJet (g+1) w Ω Z T₁ R → ForcingJet (g+1) w Ω Z T₂ R →
      let C := preclosedCovectors d c β A B' a b' carrier
      let L := preclosedPrice (g+2) d β A B' a b' cut W
      let H := preclosedStressPrice (g+1) j cG G₀ b w L
      let e := site.chart i
      let G := F ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow j μ G frame strength
      let c₁ := fun x ↦ χ x • (C x).1
      let c₂ := fun x ↦ χ x • (C x).2
      let H₁ := homogeneousStress j G c₁
      let H₂ := homogeneousStress j G c₂
      ∀ {Δ R₀ : ℝ}, PhysicalSourceRowGeometry j μ G frame strength Ω Z b Δ (g+2) cG G₀ R₀ R_B F₀ E₀ →
      (∀ k, 1 ≤ k → k ≤ g+1 → ∀ x ∈ Z, (b:ℝ)^k*‖iteratedFDeriv ℝ k B x‖ ≤ Mrow) →
        e.symm '' K ⊆ site.window i →
        (∀ a z, z ∈ site.obs a → (site.chart a).symm z ∈ e.symm '' K →
          e ((site.chart a).symm z) ∈ Z) →
      ∃ P : QuarticModeField n M, ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
        tsupport P.realField ⊆ e.symm '' K ∧ tsupport P.imagField ⊆ e.symm '' K ∧
        (∀ x ∈ Ω, ∀ u v : X, let t := j.symm (symmetricSquareProduct X u v)
          let k := metricKernelProjection met (B x) t
          let strain := fun f ↦ quarticPacketComponent e u v (linearStrain (I := IM) μ F f) x
          (strain P.realField : ℂ) + Complex.I * (strain P.imagField : ℂ) =
            carrier x * (((T₁ x t - T₁ x k : ℝ) : ℂ) + Complex.I * ((T₂ x t - T₂ x k : ℝ) : ℂ)) +
              2 * ((H₁ x k : ℂ) + Complex.I * (H₂ x k : ℂ))) ∧
        let rotated := (2:ℝ)^(g+1)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W)*R
        let cost := A₀ * (|μ| * L) + D₀ * (H + |(1/2:ℝ)| * rotated)
        let price := packetTransitionPrice (site.transition (g-2)) g *
          ((max 1 (site.δ/(w:ℝ)))^g * (cost/(w:ℝ)))
        ∀ a z, z ∈ site.obs a →
          NativePacketBound (site.chart a) z g site.δ P.realField
            (if (site.chart a).symm z ∈ tsupport P.realField then price else 0) ∧
          NativePacketBound (site.chart a) z g site.δ P.imagField
            (if (site.chart a).symm z ∈ tsupport P.imagField then price else 0) := by
  obtain ⟨A₀,D₀,ha,hd,buy⟩ := exists_positive_observed_pair
    (M:=M) (q:=q) (κ:=κ) (ι₁:=ι₁) j met positive g cG G₀ Mrow R_B F₀ E₀ hcG hg hm hright hF hE
  refine ⟨A₀,D₀,ha,hd,?_⟩
  intro site i F smooth μ nonzero d w b c β A B' a b' χ carrier T₁ T₂ frame strength Ω Z K
    cut W R narrow le hb op sub target compact buffer supp off gate phase first second C L H
    e G B c₁ c₂ H₁ H₂ Δ R₀ geo rows window sample
  have raw := ForcingJet.harmonic_cut_profiles op sub narrow c β A B' a b'
    (ForcingJet.const (1:ℝ)) phase
  have reg₁ : ContDiffOn ℝ ∞ (fun x ↦ (C x).1) Ω := by
    have sm : ContDiffOn ℝ ∞ (fun x ↦ (1:ℝ) • (C x).1) Ω := raw.1.smooth
    simpa only [one_smul] using sm
  have reg₂ : ContDiffOn ℝ ∞ (fun x ↦ (C x).2) Ω := by
    have sm : ContDiffOn ℝ ∞ (fun x ↦ (1:ℝ) • (C x).2) Ω := raw.2.smooth
    simpa only [one_smul] using sm
  obtain ⟨P,sm,ku,kv,strain,pay⟩ := buy site i F smooth μ nonzero χ C carrier T₁ T₂ frame strength
    Ω Z K b hb op sub target compact buffer supp off gate.smooth reg₁ reg₂ phase.smooth
    first.smooth second.smooth (geo.lower (Nat.le_succ (g+1))) rows
  refine ⟨P,sm,ku,kv,strain,?_⟩
  have cutJets : ForcingJet (g+2) w Ω Z c₁ L ∧ ForcingJet (g+2) w Ω Z c₂ L :=
    ForcingJet.harmonic_cut_profiles op sub narrow c β A B' a b' gate phase
  have connection := geo.harmonic_connection (N:=g+1) op sub hcG hg le
  let axis := EuclideanSpace.basisFun (Fin n) ℝ
  let ri := (2:ℝ)^(g+1)*G₀*slowInverseMajorant cG⁻¹ ((2:ℝ)^(g+1)*G₀^2) (g+1)
  let conn := fun i ↦ ‖integerFeedbackStressRead j‖*((2:ℝ)^(g+1)*ri*(G₀/(b:ℝ)))*‖axis i‖
  have price₁ : ForcingJet (g+1) w Ω Z H₁ H :=
    ForcingJet.harmonic_covector_stress (H:=conn) j G op sub cutJets.1 (fun k ↦ connection (axis k))
  have price₂ : ForcingJet (g+1) w Ω Z H₂ H :=
    ForcingJet.harmonic_covector_stress (H:=conn) j G op sub cutJets.2 (fun k ↦ connection (axis k))
  exact pay w L H R W le (smallerJet cutJets.1) (smallerJet cutJets.2) price₁ price₂
    first second (smallerJet phase) window sample

#print axioms exists_priced_ordinary_pair
end ReachedNormal
end CriticalEmbedding.Convergence
end
