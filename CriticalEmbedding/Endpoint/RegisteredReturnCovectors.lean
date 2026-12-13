import CriticalEmbedding.Endpoint.PrimaryGaussianTransport
import CriticalEmbedding.NewBatch08.SchwartzPacketJets

/-! The two quadratures of one physical return. Construct their common
representatives before projecting to the strain identity. Both the
finite harmonic solve and the terminal shape use this construction. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Installation GlobalEmbedding.Continuation
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.NewBatch08

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {qFrame : ℕ}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

/-- The real and imaginary covectors of the ordinary return in the original
chart. The two right-null profiles have amplitude d and the complementary
profile has amplitude d² at the registered wavelength. -/
def ordinaryReturnCovectors (c : Model) (d : ℝ) (β : Fin 2 → StrongDual ℝ Model)
    (carrier : Model → ℂ) (A B : SchwartzMap Model ℂ)
    (a b : SchwartzMap Model (StrongDual ℝ Model)) (x : Model) : Model × Model :=
  let y := d⁻¹ • (x-c)
  let sharp := (InnerProductSpace.toDual ℝ Model).symm
  let plus := carrier x * (A y + B y)
  let minus := carrier x * Complex.I * (A y - B y)
  let smallR := (carrier x).re • a y - (carrier x).im • b y
  let smallI := (carrier x).re • b y + (carrier x).im • a y
  (d • (plus.re • sharp (β 0) + minus.re • sharp (β 1)) + d^2 • sharp smallR,
   d • (plus.im • sharp (β 0) + minus.im • sharp (β 1)) + d^2 • sharp smallI)

/-- Local formula of one quadrature, retained before the covector solver
forgets the physical representative. -/
def registeredSlotVector
    {Vg : Type*} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    (stress : Vg ≃ₗ[ℝ] SymmetricSquare Model)
    (met : Vg ≃L[ℝ] StrongDual ℝ Vg) (μ : ℝ) (G : Model → Target)
    (frame : Model → CriticalEmbedding.E qFrame →L[ℝ] Target)
    (strength : Model → CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame)
    (cut : Model → Model) (T : Model → StrongDual ℝ Vg) (x : Model) : Target :=
  let row := physicalMaterialShapeRow stress μ G frame strength x
  let coeff := metricRowCoefficient met row (homogeneousStress stress G cut x - (1/2:ℝ) • T x)
  freeGramRightInverse (fderiv ℝ G x) (μ • cut x) +
    frame x (strength x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E qFrame)).symm coeff))

/-- Both equalities refer to the fields chosen by the ordinary solve. -/
def RegisteredSlotRepresentatives
    {Vg : Type*} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    (stress : Vg ≃ₗ[ℝ] SymmetricSquare Model)
    (met : Vg ≃L[ℝ] StrongDual ℝ Vg) (μ : ℝ) (G : Model → Target)
    (frame : Model → CriticalEmbedding.E qFrame →L[ℝ] Target)
    (strength : Model → CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame)
    (chart : OpenPartialHomeomorph M Model) (Ω : Set Model)
    (χ : Model → ℝ) (cov : Model → Model × Model) (carrier : Model → ℂ)
    (T₁ T₂ : Model → StrongDual ℝ Vg) (U V : M → Target) : Prop :=
  EqOn (U ∘ (chart.symm : Model → M))
    (registeredSlotVector stress met μ G frame strength (fun x ↦ χ x • (cov x).1)
      (fun x ↦ (carrier x).re • T₁ x - (carrier x).im • T₂ x)) Ω ∧
  EqOn (V ∘ (chart.symm : Model → M))
    (registeredSlotVector stress met μ G frame strength (fun x ↦ χ x • (cov x).2)
      (fun x ↦ (carrier x).im • T₁ x + (carrier x).re • T₂ x)) Ω

/-- Once the carrier, both folded rows and both cut covectors are
fixed, the two compactly placed fields are determined globally.
This lets the error estimate and the velocity estimate use the same
actual fields even when the placement proofs are independent. -/
theorem RegisteredSlotRepresentatives.unique_fields
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {stress : S ≃ₗ[ℝ] SymmetricSquare Model} {met : S ≃L[ℝ] StrongDual ℝ S}
    {μ : ℝ} {G : Model → Target}
    {frame : Model → CriticalEmbedding.E qFrame →L[ℝ] Target}
    {strength : Model → CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame}
    {e : OpenPartialHomeomorph M Model} {Ω : Set Model}
    {χ : Model → ℝ} {cov : Model → Model × Model} {carrier : Model → ℂ}
    {T₁ T₂ : Model → StrongDual ℝ S} {U V U' V' : M → Target}
    (first : RegisteredSlotRepresentatives stress met μ G frame strength e Ω χ cov carrier T₁ T₂ U V)
    (second : RegisteredSlotRepresentatives stress met μ G frame strength e Ω χ cov carrier T₁ T₂ U' V')
    (l : tsupport U ⊆ e.symm '' Ω) (r : tsupport V ⊆ e.symm '' Ω)
    (l' : tsupport U' ⊆ e.symm '' Ω) (r' : tsupport V' ⊆ e.symm '' Ω) :
    U = U' ∧ V = V' := by
  have read (f g : M → Target) (hf : tsupport f ⊆ e.symm '' Ω)
      (hg : tsupport g ⊆ e.symm '' Ω) (eq : EqOn (f ∘ e.symm) (g ∘ e.symm) Ω) : f = g := by
    funext p
    by_cases hp : p ∈ e.symm '' Ω
    · obtain ⟨z,hz,rfl⟩ := hp
      exact eq hz
    · exact (image_eq_zero_of_notMem_tsupport (fun h => hp (hf h))).trans
        (image_eq_zero_of_notMem_tsupport (fun h => hp (hg h))).symm
  exact ⟨read U U' l l' (first.1.trans second.1.symm),read V V' r r' (first.2.trans second.2.symm)⟩

#print axioms RegisteredSlotRepresentatives.unique_fields

private theorem registeredSlotCovectors_smooth (c : Model) (d : ℝ)
    (β : Fin 2 → StrongDual ℝ Model) (carrier : Model → ℂ) (A B : SchwartzMap Model ℂ)
    (a b : SchwartzMap Model (StrongDual ℝ Model)) {Ω : Set Model}
    (phase : ContDiffOn ℝ ∞ carrier Ω) :
    ContDiffOn ℝ ∞ (fun x ↦ (ordinaryReturnCovectors c d β carrier A B a b x).1) Ω ∧
    ContDiffOn ℝ ∞ (fun x ↦ (ordinaryReturnCovectors c d β carrier A B a b x).2) Ω := by
  let y := fun x : Model ↦ d⁻¹ • (x-c)
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have sA := (A.smooth'.comp sy).contDiffOn (s := Ω)
  have sB := (B.smooth'.comp sy).contDiffOn (s := Ω)
  have sa := (a.smooth'.comp sy).contDiffOn (s := Ω)
  have sb := (b.smooth'.comp sy).contDiffOn (s := Ω)
  have re := Complex.reCLM.contDiff.comp_contDiffOn phase
  have im := Complex.imCLM.contDiff.comp_contDiffOn phase
  have plus := phase.mul (sA.add sB)
  have minus := (phase.mul (contDiffOn_const (c := Complex.I))).mul (sA.sub sB)
  let sharp := (InnerProductSpace.toDual ℝ Model).symm.toContinuousLinearEquiv.toContinuousLinearMap
  constructor
  · exact ((((Complex.reCLM.contDiff.comp_contDiffOn plus).smul contDiffOn_const).add
      ((Complex.reCLM.contDiff.comp_contDiffOn minus).smul contDiffOn_const)).const_smul d).add
      ((sharp.contDiff.comp_contDiffOn ((re.smul sa).sub (im.smul sb))).const_smul (d^2))
  · exact ((((Complex.imCLM.contDiff.comp_contDiffOn plus).smul contDiffOn_const).add
      ((Complex.imCLM.contDiff.comp_contDiffOn minus).smul contDiffOn_const)).const_smul d).add
      ((sharp.contDiff.comp_contDiffOn ((re.smul sb).add (im.smul sa))).const_smul (d^2))

/-- The four Schwartz profiles determine two globally smooth displacements
in the same chart. Their support lies inside the purchased cutoff buffer,
and both strain readings include its product-rule contribution.
The placement also retains the two chart germs needed to bound
the velocity of these very same fields. -/
theorem registeredSlotCovectors_placed
    (F : M → Target) (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (chart : OpenPartialHomeomorph M Model) (good : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (stress : Vg ≃ₗ[ℝ] SymmetricSquare Model) (met : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (positive : ∀ u : Vg, u ≠ 0 → 0 < met u u) {μ : ℝ} (nonzero : μ ≠ 0)
    (c : Model) (d : ℝ) (β : Fin 2 → StrongDual ℝ Model) (carrier : Model → ℂ)
    (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
    (χ : Model → ℝ) (T₁ T₂ : Model → StrongDual ℝ Vg)
    (frame : Model → CriticalEmbedding.E qFrame →L[ℝ] Target)
    (strength : Model → CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame)
    {Ω Z K : Set Model} (op : IsOpen Ω) (inside : Ω ⊆ chart.target) (compact : IsCompact K)
    (buffer : K ⊆ Ω) (cutoff : tsupport χ ⊆ K)
    (off : ∀ x ∈ Ω, x ∉ K → T₁ x = 0 ∧ T₂ x = 0)
    (phase : ContDiffOn ℝ ∞ carrier Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (h₁ : ContDiffOn ℝ ∞ T₁ Ω) (h₂ : ContDiffOn ℝ ∞ T₂ Ω)
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {p : ℕ} :
    let G := F ∘ (chart.symm : Model → M)
    let B₀ := physicalMaterialShapeRow stress μ G frame strength
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    let Tᵣ := fun x ↦ (carrier x).re • T₁ x - (carrier x).im • T₂ x
    let Tᵢ := fun x ↦ (carrier x).im • T₁ x + (carrier x).re • T₂ x
    PhysicalSourceRowGeometry stress μ G frame strength Ω Z ℓ Δ p cG G₀ R₀ R_B F₀ E₀ →
    ∃ U V : M → Target, ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' K ∧ tsupport V ⊆ chart.symm '' K ∧
      RegisteredSlotRepresentatives stress met μ G frame strength chart Ω χ cov carrier T₁ T₂ U V ∧
      ∀ x ∈ Ω, ∀ u v : Model,
        let t := stress.symm (symmetricSquareProduct Model u v)
        let k := metricKernelProjection met (B₀ x) t
        let strain := fun f ↦ quarticPacketComponent chart u v (linearStrain (I := IM) μ F f) x
        ((strain U : ℝ) : ℂ) + Complex.I * ((strain V : ℝ) : ℂ) =
          carrier x * (((T₁ x t - T₁ x k : ℝ) : ℂ) + Complex.I * ((T₂ x t - T₂ x k : ℝ) : ℂ)) +
          2 * (((homogeneousStress stress G (fun y ↦ χ y • (cov y).1) x k : ℝ) : ℂ) +
            Complex.I * ((homogeneousStress stress G (fun y ↦ χ y • (cov y).2) x k : ℝ) : ℂ)) := by
  intro G B₀ cov Tᵣ Tᵢ geo
  have re := Complex.reCLM.contDiff.comp_contDiffOn phase
  have im := Complex.imCLM.contDiff.comp_contDiffOn phase
  have sc := registeredSlotCovectors_smooth c d β carrier A B a b phase
  obtain ⟨U,su,ku,localU,ru⟩ := exists_placed_material_forcing_covector F smooth chart good stress met
    positive nonzero χ (fun x ↦ (cov x).1) Tᵣ frame strength op inside compact buffer cutoff
    (fun x hx out ↦ by simp [Tᵣ,(off x hx out).1,(off x hx out).2]) hχ sc.1
    ((re.smul h₁).sub (im.smul h₂)) geo
  obtain ⟨V,sv,kv,localV,rv⟩ := exists_placed_material_forcing_covector F smooth chart good stress met
    positive nonzero χ (fun x ↦ (cov x).2) Tᵢ frame strength op inside compact buffer cutoff
    (fun x hx out ↦ by simp [Tᵢ,(off x hx out).1,(off x hx out).2]) hχ sc.2
    ((im.smul h₁).add (re.smul h₂)) geo
  refine ⟨U,V,su,sv,ku,kv,⟨fun x hx ↦ (localU x hx).eq_of_nhds,
    fun x hx ↦ (localV x hx).eq_of_nhds⟩,?_⟩
  intro x hx u v t k strain
  dsimp only [strain]
  rw [ru x hx u v,rv x hx u v]
  apply Complex.ext <;>
    simp [Tᵣ,Tᵢ,t,k,Complex.mul_re,Complex.mul_im] <;> ring

/-- The strain-only projection of the placement theorem. -/
theorem ordinaryReturnCovectors_placed
    (F : M → Target) (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (chart : OpenPartialHomeomorph M Model) (good : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (stress : Vg ≃ₗ[ℝ] SymmetricSquare Model) (met : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (positive : ∀ u : Vg, u ≠ 0 → 0 < met u u) {μ : ℝ} (nonzero : μ ≠ 0)
    (c : Model) (d : ℝ) (β : Fin 2 → StrongDual ℝ Model) (carrier : Model → ℂ)
    (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
    (χ : Model → ℝ) (T₁ T₂ : Model → StrongDual ℝ Vg)
    (frame : Model → CriticalEmbedding.E qFrame →L[ℝ] Target)
    (strength : Model → CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame)
    {Ω Z K : Set Model} (op : IsOpen Ω) (inside : Ω ⊆ chart.target) (compact : IsCompact K)
    (buffer : K ⊆ Ω) (cutoff : tsupport χ ⊆ K)
    (off : ∀ x ∈ Ω, x ∉ K → T₁ x = 0 ∧ T₂ x = 0)
    (phase : ContDiffOn ℝ ∞ carrier Ω) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (h₁ : ContDiffOn ℝ ∞ T₁ Ω) (h₂ : ContDiffOn ℝ ∞ T₂ Ω)
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {p : ℕ} :
    let G := F ∘ (chart.symm : Model → M)
    let B₀ := physicalMaterialShapeRow stress μ G frame strength
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    let Tᵣ := fun x ↦ (carrier x).re • T₁ x - (carrier x).im • T₂ x
    let Tᵢ := fun x ↦ (carrier x).im • T₁ x + (carrier x).re • T₂ x
    PhysicalSourceRowGeometry stress μ G frame strength Ω Z ℓ Δ p cG G₀ R₀ R_B F₀ E₀ →
    ∃ U V : M → Target, ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' K ∧ tsupport V ⊆ chart.symm '' K ∧
      ∀ x ∈ Ω, ∀ u v : Model,
        let t := stress.symm (symmetricSquareProduct Model u v)
        let k := metricKernelProjection met (B₀ x) t
        let strain := fun f ↦ quarticPacketComponent chart u v (linearStrain (I := IM) μ F f) x
        ((strain U : ℝ) : ℂ) + Complex.I * ((strain V : ℝ) : ℂ) =
          carrier x * (((T₁ x t - T₁ x k : ℝ) : ℂ) + Complex.I * ((T₂ x t - T₂ x k : ℝ) : ℂ)) +
          2 * (((homogeneousStress stress G (fun y ↦ χ y • (cov y).1) x k : ℝ) : ℂ) +
            Complex.I * ((homogeneousStress stress G (fun y ↦ χ y • (cov y).2) x k : ℝ) : ℂ)) := by
  intro G B₀ cov Tᵣ Tᵢ geo
  obtain ⟨U,V,su,sv,ku,kv,_,read⟩ := registeredSlotCovectors_placed F smooth chart good
    stress met positive nonzero c d β carrier A B a b χ T₁ T₂ frame strength
    op inside compact buffer cutoff off phase hχ h₁ h₂ geo
  exact ⟨U,V,su,sv,ku,kv,read⟩

def registeredSlotProfileFee (N : ℕ) (d : Pos) (β : Fin 2 → StrongDual ℝ X)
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

#print axioms ordinaryReturnCovectors
#print axioms registeredSlotVector
#print axioms RegisteredSlotRepresentatives
#print axioms registeredSlotCovectors_placed
#print axioms ordinaryReturnCovectors_placed
#print axioms registeredSlotProfileFee

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
