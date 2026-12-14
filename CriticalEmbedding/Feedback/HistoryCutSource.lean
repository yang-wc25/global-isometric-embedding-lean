import CriticalEmbedding.Feedback.HistoryGroundJet
import CriticalEmbedding.Feedback.GroundTensorTail

/-! The actual growing-cutoff error of one signed history row.
The grade factor is brought inside the original angular integral before
subtracting the two radii. Its gain is therefore retained in all centre
derivatives on the physical room. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev sealMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sealMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sealMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] sealMapNorm sealMapSeminorm sealMapSpace

private abbrev sealMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev sealMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := sealMapNorm A B
  infer_instance

attribute [local instance 2300] sealMapOpNorm sealMapTopology

private abbrev sealDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] sealDualSeminorm

private abbrev sealFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev sealFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] sealFormNorm sealFormSeminorm

private abbrev sealFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] sealFormSpace

universe u
namespace SpatialGaussianFamily
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

variable {k : ℕ} {«ι» M I P : Type*} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

variable {G : SpatialGaussianFamily A I} {a : I} {t : MeanIntensityField A}
local notation "Z" => P × (ℝ × X)
local notation "Wide" => (P × (ℝ × X)) × X

local notation "Cov" => StrongDual ℝ S
local notation "Phase" => ℝ × X

namespace Coefficients
variable (E₀ : G.Coefficients a t)

/-- A readout of the actual cut marks, without changing their density
or imposing a support restriction. -/
def historyCutTensor (ρ : ℝ) (w : Wide) : Cov :=
  let M := G.menu a
  let T₀ := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let mark := weightedGaussianMark (E₀.density w.1) (E₀.raw w.1)
  T₀ (fun j : Fin n × Fin n => mark.cutSlot M.cutoff M.coordinate M.grade M.multi ρ w.2
    (nativeSlotBasis n j.1) (nativeSlotBasis n j.2))

theorem history_cut_smooth (ρ : ℝ) : ContDiff ℝ ∞ (E₀.cutAngularMean ρ) := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  apply angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val (E₀.historyCutTensor ρ)
  let M₀ := G.menu a
  let T₀ := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  apply T₀.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  exact PolynomialMark.cutSlot_joint _ (weightedGaussianMark_smooth _ _ E₀.smoothDensity E₀.smooth)
    M₀.cutoff M₀.regularCutoff M₀.coordinate M₀.grade M₀.multi (fun _ => ρ) contDiff_const _ _

/-- Put the grade factor inside every slot, without differentiating an
absolute value of a signed weight. -/
theorem normalized_cut (l : Fin (G.menu a).size) (single : (G.menu a).size = 1)
    (transport : G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (rate cap : ℝ) (hc : 0 < rate)
    (cut : (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : (G.menu a).coordinate = (groundParameterMenu n rate cap hc).coordinate)
    (grade : (G.menu a).grade = fun _ => 0)
    (powers : (G.menu a).multi = fun _ _ => 0)
    (v : Pos) (ℓ : ℕ) (f : X → ℝ) (same : ∀ p : Z, (v:ℝ)^ℓ*E₀.density p = f p.2.2)
    (ρ : ℝ) :
    (v:ℝ)^ℓ • E₀.cutAngularMean ρ = angularIntegral G.law₀ ((↑) : Kθ → P)
      (fun p : Wide => growingTensorRead (flightStressReader «D».stress)
        (groundParameterMenu n rate cap hc) ρ (flightParameter l (f p.1.2.2) (E₀.raw p.1),p.2)) := by
  have reader : (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots =
      flightStressReader «D».stress := by
    rw [transport]
    rfl
  have slot (p : Wide) : (v:ℝ)^ℓ • E₀.historyCutTensor ρ p =
      growingTensorRead (flightStressReader «D».stress)
        (groundParameterMenu n rate cap hc) ρ (flightParameter l (f p.1.2.2) (E₀.raw p.1),p.2) := by
    unfold historyCutTensor growingTensorRead
    rw [reader,← map_smul]
    apply congrArg (flightStressReader «D».stress)
    funext ij
    let b := nativeSlotBasis n
    let host := groundParameterMenu n rate cap hc
    change (v:ℝ)^ℓ * (weightedGaussianMark (E₀.density p.1) (E₀.raw p.1)).cutSlot
      (G.menu a).cutoff (G.menu a).coordinate (G.menu a).grade (G.menu a).multi
      ρ p.2 (b ij.1) (b ij.2) =
      (parameterMark (flightParameter l (f p.1.2.2) (E₀.raw p.1))).cutSlot
        (physicalGroundCutoff n) host.coordinate (fun _ => 0) (fun _ _ => 0)
        ρ p.2 (b ij.1) (b ij.2)
    rw [weightedGaussianMark_slot,← mul_assoc,same,cut,coords,grade,powers]
    exact (flight_parameter_slot l single _ _ _ _ _ _ _ _).symm
  funext w
  change (v:ℝ)^ℓ • (∫ θ : Kθ, E₀.historyCutTensor ρ ((θ.val,w.1),w.2) ∂G.law₀) = _
  rw [← integral_smul]
  unfold angularIntegral
  apply integral_congr_ae
  exact ae_of_all _ fun θ => slot ((θ.val,w.1),w.2)

#print axioms history_cut_smooth
#print axioms normalized_cut

/-- The signed spatial derivative of the actual cut difference has an
arbitrary power of the cutoff radius. The numerical charge uses only the
fixed stress reader, the prior bounds and the derivative orders. -/
theorem prior_cut_remainder
    (l : Fin (G.menu a).size) (single : (G.menu a).size = 1)
    (transport : G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (rate D₀ L : ℝ) (hc : 0 < rate)
    (cut : (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : (G.menu a).coordinate = (groundParameterMenu n rate L hc).coordinate)
    (grade : (G.menu a).grade = fun _ => 0)
    (powers : (G.menu a).multi = fun _ _ => 0)
    (v : Pos) (small : (v:ℝ) ≤ 1) (m ℓ : ℕ)
    (f : X → ℝ) (sf : ContDiff ℝ ∞ f)
    (same : ∀ p : Z, (v:ℝ)^ℓ*E₀.density p = f p.2.2)
    (paid : WeightedJetBound m v «D».domain f D₀)
    (d : ℝ) (hd : |d| ≤ 1)
    (germ : ∀ θ : Kθ, ∀ x ∈ «D».domain, ∀ᶠ p in 𝓝 (θ.val,(d,x)),
      (E₀.raw p).width = p.2.1 ∧ (E₀.raw p).weight = 1)
    (shape : WeightedJetBound m v {p : Z | p.1 ∈ Kθ ∧ p.2.2 ∈ «D».domain}
      (flightRawShape l E₀.raw) L)
    (floor : ∀ θ : Kθ, ∀ x ∈ «D».domain, ∀ y : X,
      rate*‖y‖^2 ≤ (E₀.raw (θ.val,(d,x))).damping y y)
    (N : ℕ) {mass : ℝ} (law : G.law₀.real univ ≤ mass)
    (ρ : ℝ) (hr : ρ ∈ Ioc (0:ℝ) 1) (x : X) (hx : x ∈ «D».domain) (y : X) (j : ℕ) (hj : j ≤ m) :
    let rem := fun z : X => E₀.cutAngularMean ρ ((d,z),y) - E₀.cutAngularMean 0 ((d,z),y)
    ContDiff ℝ ∞ rem ∧ ((v:ℝ)^ℓ*(v:ℝ)^j)*‖iteratedFDeriv ℝ j rem x‖ ≤
      (groundTailFee (flightStressReader «D».stress) rate (max (max 1 D₀) L) hc m N*mass) *
        (ρ^N * Real.exp (-(rate/2)*‖y‖^2)) := by
  intro rem
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  let cap := max (max 1 D₀) L
  have one : 1 ≤ cap := (le_max_left _ _).trans (le_max_left _ _)
  let g := fun p : Z => flightParameter l (f p.2.2) (E₀.raw p)
  have reg : ContDiff ℝ ∞ g := by
    let sm := E₀.smooth
    exact (sm.width.prodMk ((sf.comp (contDiff_snd.comp contDiff_snd)).mul sm.weight)).prodMk
      (sm.frequency.prodMk (sm.damping.prodMk (sm.chirp.prodMk
        ((sm.realCoeff l).prodMk (sm.imagCoeff l)))))
  have bounds (θ : Kθ) (b : ℕ) (hb : b ≤ m) : (v:ℝ)^b*‖iteratedFDeriv ℝ b g (θ.val,(d,x))‖ ≤ cap :=
    flight_parameter_price l E₀.raw E₀.smooth f sf v small θ.val d hd x b (germ θ x hx)
      (shape.2 b hb _ ⟨θ.property,hx⟩) (paid.2 b hb _ hx)
  have bound := ground_angular_tail (flightStressReader «D».stress) rate cap hc one m N v small
    G.law₀ ((↑) : Kθ → P) continuous_subtype_val law g reg (d,x) bounds
    (fun θ => floor θ x hx) ρ hr y j hj
  let diff := E₀.cutAngularMean ρ - E₀.cutAngularMean 0
  have sd : ContDiff ℝ ∞ diff := (E₀.history_cut_smooth ρ).sub (E₀.history_cut_smooth 0)
  have sr : ContDiff ℝ ∞ rem := sd.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
  refine ⟨sr,?_⟩
  have eq := E₀.normalized_cut l single transport rate cap hc cut coords grade powers v ℓ f same
  dsimp only at bound
  unfold g at bound
  rw [← eq ρ,← eq 0,← smul_sub] at bound
  let J : X →L[ℝ] Phase × X := ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)).prod (0 : X →L[ℝ] X)
  have nj : ‖J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖(((0:ℝ),u),(0:X))‖ ≤ 1*‖u‖
    simp [Prod.norm_def]
  have point (u : X) : ((d,(0:X)),y)+J u = ((d,u),y) := by simp [J]
  have sub := material_affine_slice_bound ((v:ℝ)^ℓ • diff) (sd.const_smul ((v:ℝ)^ℓ)) ((d,0),y) J nj x j
  simp only [point] at sub
  change ‖iteratedFDeriv ℝ j (fun z => (v:ℝ)^ℓ • rem z) x‖ ≤ _ at sub
  rw [iteratedFDeriv_const_smul_apply' (sr.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg v.property.le ℓ)] at sub
  rw [mul_comm ((v:ℝ)^ℓ),mul_assoc]
  exact (mul_le_mul_of_nonneg_left sub (pow_nonneg v.property.le _)).trans bound

#print axioms prior_cut_remainder
end Coefficients
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
