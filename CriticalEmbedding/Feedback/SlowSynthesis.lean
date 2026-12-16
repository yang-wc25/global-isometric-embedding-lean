import CriticalEmbedding.Feedback.SlowResidual

/-! Recover the envelopes of the two placed Hermite positions
from the finite row and profile prices. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



variable {h : ℕ}


open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


open Installation.FirstJetClass CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open SignedPencils.P04
variable {L : Type*} [Fintype L]
set_option maxHeartbeats 3100000
set_option maxRecDepth 16000

/-- The constant for one unmodulated field depends on the early
frequency and right-column bounds, with no scale or sample argument. -/
def registeredFineSlowLiftPrice (j : S ≃ₗ[ℝ] SymmetricSquare X) (dim J : ℕ)
    (cG G₀ Cχ freq Bβ B₁ invoice : ℝ) : ℝ :=
  let L₁ := registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ
  let H := registeredFineSlowStressPrice j J cG G₀ L₁ freq
  let T := registeredFineTangentPrice J cG G₀
  let R := registeredCompFee J (max 1 B₁) invoice
  |(2:ℝ)^J*T*L₁ + (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*H*R))|

/-- Lift the slow vector and the shifted normal stress at the same
Gaussian width. The original metric inverse comes from the purchased
row, and the tangent inverse uses the divided chart. -/
private theorem registered_fine_slow_lift
    {dim J ord : ℕ} {κ : Type*} [DecidableEq κ] {site : MixedPhysicalSite κ L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (c : X) (hc : c ∈ N₁.domain)
    (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ bill : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J+1 ≤ ord)
    (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (nn : 0 ≤ bill) (v : X → X)
    (field : ForcingJet (J+1) d₀ U₀ U₀ v (registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ*(d₀:ℝ)^4*bill))
    (residual : X → StrongDual ℝ S)
    (stress : ForcingJet J d₀ U₀ U₀ residual
      (registeredFineSlowStressPrice N₁.stress J cG G₀
        (registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ) freq*(d₀:ℝ)^2*bill)) :
    ForcingJet J d₀ U₀ U₀
      (registeredHarmonicSynthesis N₁.stress met site.σ
        (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) v residual)
      (registeredFineSlowLiftPrice N₁.stress dim J cG G₀ Cχ freq Bβ B₁ invoice*(d₀:ℝ)^2*bill) := by
  let F := site.reference ∘ ((site.chart o).symm : X → M)
  let G := site.G ∘ ((site.chart o).symm : X → M)
  let a := (site.scale:ℝ)
  let L₁ := registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ
  let H := registeredFineSlowStressPrice N₁.stress J cG G₀ L₁ freq
  let P := registeredFineTangentPrice J cG G₀
  let R := registeredCompFee J (max 1 B₁) invoice
  have nz : a ≠ 0 := site.scale.property.ne'
  have same : F = a • G := by
    funext x
    exact (smul_inv_smul₀ nz (F x)).symm
  have wp := d₀.2.trans_le narrow
  have geom := registered_slot_geometry geo inside sample order wp d₀
  have one : (max 1 ((d₀:ℝ)/ℓ))^(J+1) = 1 := by
    rw [max_eq_left ((div_le_one wp).mpr narrow),one_pow]
  simp only [one,one_mul,abs_of_nonneg hg] at geom
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) U₀ := geom.smooth.fderiv_of_isOpen op (by simp)
  obtain ⟨sr,paid⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) U₀ U₀ op Subset.rfl reg geom.immersion J d₀ cG G₀ d₀.2 cg hg geom.gram
    (fun k hk x hx => by rw [norm_iteratedFDeriv_fderiv]; exact geom.position k (hk.trans (Nat.le_succ _)) x hx)
  have pn : 0 ≤ P := mul_nonneg (mul_nonneg (by positivity) hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr cg.le) (by positivity) J)
  have lift : ForcingJet J d₀ U₀ U₀ (fun x => freeGramRightInverse (fderiv ℝ G x)) P :=
    ⟨sr,sr.of_le (by simp),pn,paid⟩
  have vn : 0 ≤ L₁*(d₀:ℝ)^2*bill := by
    apply le_of_mul_le_mul_left _ (pow_pos d₀.property 2)
    rw [mul_zero]
    exact field.budget.2.1.trans_eq (by unfold L₁; ring)
  have low : ForcingJet J d₀ U₀ U₀ v (L₁*(d₀:ℝ)^2*bill) := by
    apply (registered_lower_jet field).increase
    calc
      _ = (d₀:ℝ)^2*(L₁*(d₀:ℝ)^2*bill) := by unfold L₁; ring
      _ ≤ _ := mul_le_of_le_one_left vn (pow_le_one₀ d₀.2.le small)
  have scaled := (ForcingJet.scale op Subset.rfl site.slope low).increase
    (mul_le_of_le_one_left vn site.slope_le)
  have tangent := ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.id ℝ (X →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le lift scaled
  have positive : ∀ p : S, p ≠ 0 → 0 < met p p := by
    rw [← metric]
    exact N₁.positive c hc
  have normal := registered_fine_position_normal N₁ met op dom room (narrow.trans fit)
    ((Nat.le_succ J).trans order) rows positive _ stress
  have total := ForcingJet.add op Subset.rfl tangent normal
  let coeff := (2:ℝ)^J*P*L₁ + (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*H*R))
  have cost : (2:ℝ)^J*P*(L₁*(d₀:ℝ)^2*bill) +
      (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*(H*(d₀:ℝ)^2*bill)*R)) ≤
      |coeff| * (d₀:ℝ)^2*bill := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self coeff) (sq_nonneg _)) nn)
    unfold coeff
    ring
  refine ForcingJet.congr op Subset.rfl (total.increase cost) ?_
  intro x hx
  have sf : ContDiffOn ℝ ∞ F U₀ := by
    rw [same]
    exact geom.smooth.const_smul a
  have row := normalChart_physical_shape N₁ x (dom hx) (sf.contDiffAt (op.mem_nhds hx))
  have first : fderiv ℝ F x = a • fderiv ℝ G x := by
    rw [same,fderiv_const_smul_field]
    <;> rfl
  have scaledLift : freeGramRightInverse (fderiv ℝ F x) (site.σ • v x) =
      freeGramRightInverse (fderiv ℝ G x) (site.slope • v x) := by
    change freeGramRightInverse (fderiv ℝ F x) ((a*site.slope) • v x) = _
    rw [first,← smul_smul,map_smul,registered_offset_lift_scale _ (geom.immersion x hx) a nz]
  change freeGramRightInverse (fderiv ℝ F x) (site.σ • v x) +
    N₁.frame x (registeredRiesz dim (metricRowCoefficient met
      (physicalMaterialShapeRow N₁.stress site.σ F N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) x)
      (residual x))) = _
  rw [← row,scaledLift]
  all_goals rfl

/-- For the actual two fields the unmodulated pair is constructed on
the occupied cell at the full profile width. Its price has two powers
of the profile width, independent of the derivative order. -/
theorem registered_fine_slow_fields
    {dim J ord L₀ : ℕ} {κ : Type*} [DecidableEq κ] {site : MixedPhysicalSite κ L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ h₀ η : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J+1 ≤ ord)
    (fits : (d₀:ℝ) ≤ mesh) (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (χ : ℕ → X → ℝ) (grade : ℕ → ℕ) (solution : Fin (L₀+1) → ℝ)
    (vals : ℕ → ℝ) (i : Fin (L₀+1)) (hi : J ≤ grade i.val)
    (cut : ForcingJet (grade i.val+1) mesh U₀ U₀ (χ i.val) Cχ)
    (profiles : ∀ k ≤ grade i.val, RegisteredProfileCosts (grade i.val) k
      (A i.val) (B i.val) (a i.val) (b i.val) (solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val)))
    (U V : M → Y) :
    let ob := site.chart o
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let bill := solution i*h₀^(-η)*vals i.val
    let price := registeredFineSlowLiftPrice j dim J cG G₀ Cχ freq Bβ B₁ invoice
    let fee := price*(d₀:ℝ)^2*bill
    RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω (χ i.val)
      (ordinaryReturnCovectors c d₀ β carrier (A i.val) (B i.val) (a i.val) (b i.val))
      carrier 0 0 U V →
    ∃ re im : X → Y,
      ForcingJet J d₀ U₀ U₀ re fee ∧ ForcingJet J d₀ U₀ U₀ im fee ∧
      ∀ x ∈ U₀,
        U (ob.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
        V (ob.symm x) = (carrier x).im • re x + (carrier x).re • im x := by
  intro ob φ wave carrier G str bill price fee reps
  let cov := ordinaryReturnCovectors c d₀ β (fun _ => 1) (A i.val) (B i.val) (a i.val) (b i.val)
  let C := fun x => χ i.val x • (cov x).1
  let Dᵢ := fun x => χ i.val x • (cov x).2
  let α := fun _ : X => (2/(d₀:ℝ)^2) • ξ
  let R := fun y => homogeneousStress N₁.stress G C y - registeredPhaseStress N₁.stress α Dᵢ y
  let I := fun y => homogeneousStress N₁.stress G Dᵢ y + registeredPhaseStress N₁.stress α C y
  let lift := registeredHarmonicSynthesis N₁.stress met site.σ G N₁.frame str
  have cost : RegisteredProfileCosts (grade i.val) 0
      (A i.val) (B i.val) (a i.val) (b i.val) ((d₀:ℝ)^3*bill) := by
    rw [show (d₀:ℝ)^3*bill = solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val) by unfold bill; ring]
    exact profiles 0 (Nat.zero_le _)
  obtain ⟨nn,cr,di⟩ := registered_fine_slow_cov c d₀ β (χ i.val)
    (A i.val) (B i.val) (a i.val) (b i.val) op hi fits small right cut cost
  let divided := site.G ∘ (ob.symm : X → M)
  have same : G = (site.scale:ℝ) • divided := by
    funext x
    exact (smul_inv_smul₀ site.scale.property.ne' (G x)).symm
  obtain ⟨hR,hI⟩ := registered_fine_slow_residual N₁.stress G divided
    (site.scale:ℝ) site.scale.property.ne' same geo op inside sample order narrow small cg hg ξ hf C Dᵢ cr di
  have eq : registeredFineSlowLiftPrice N₁.stress dim J cG G₀ Cχ freq Bβ B₁ invoice = price := by
    rw [tensor] <;> rfl
  refine ⟨lift C R,lift Dᵢ I,?_,?_,?_⟩
  · unfold fee
    rw [← eq]
    exact registered_fine_slow_lift (site:=site) (o:=o) (J:=J) (Cχ:=Cχ) (Bβ:=Bβ) (freq:=freq)
      N₁ met c hc metric geo op inside sample dom room order narrow small fit cg hg rows nn C cr R hR
  · unfold fee
    rw [← eq]
    exact registered_fine_slow_lift (site:=site) (o:=o) (J:=J) (Cχ:=Cχ) (Bβ:=Bβ) (freq:=freq)
      N₁ met c hc metric geo op inside sample dom room order narrow small fit cg hg rows nn Dᵢ di I hI
  intro x hx
  have pair := registered_fine_slow_rotate N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω
    c d₀ ξ β (χ i.val) (A i.val) (B i.val) (a i.val) (b i.val) U V reps x (inside hx)
    ((cr.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    ((di.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
  rw [metric] at pair
  exact pair

#print axioms registered_fine_slow_fields

/-- The price is uniform in the centre and all geometric input.  The fourth
power base allows an open far collar around an observed point. -/
def registeredWeightedCost (_n _J p : ℕ) : ℝ := 4^p

theorem registeredWeightedCost_nonneg (n J p : ℕ) :
    0 ≤ registeredWeightedCost n J p := by
  unfold registeredWeightedCost
  positivity

/-- Preserve the complete registered position pair.  We first choose the
two slow fields, then read their derivatives near an arbitrary point.
Only the domain of the estimates changes; the profiles, output fields,
coordinates, carrier and pulse width are fixed throughout. -/
theorem registered_fine_weighted_fields
    {dim J ord L₀ : ℕ} {κ : Type*} [DecidableEq κ] {site : MixedPhysicalSite κ L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ h₀ η : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J+1 ≤ ord)
    (fits : (d₀:ℝ) ≤ mesh) (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (χ : ℕ → X → ℝ) (grade : ℕ → ℕ) (solution : Fin (L₀+1) → ℝ)
    (vals : ℕ → ℝ) (i : Fin (L₀+1)) (p : ℕ) (hi : J+p ≤ grade i.val)
    (cut : ForcingJet (grade i.val+1) mesh U₀ U₀ (χ i.val) Cχ)
    (profiles : ∀ k ≤ grade i.val, RegisteredProfileCosts (grade i.val) k
      (A i.val) (B i.val) (a i.val) (b i.val) (solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val)))
    (U V : M → Y) :
    let ob := site.chart o
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let bill := solution i*h₀^(-η)*vals i.val
    let price := registeredFineSlowLiftPrice j dim J cG G₀ Cχ freq Bβ B₁ invoice
    let fee := price*(d₀:ℝ)^2*bill
    RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω (χ i.val)
      (ordinaryReturnCovectors c d₀ β carrier (A i.val) (B i.val) (a i.val) (b i.val))
      carrier 0 0 U V →
    ∃ re im : X → Y,
      (∀ x ∈ U₀, let y := (d₀:ℝ)⁻¹ • (x-c);
        ForcingJet J d₀ U₀ {x} re (registeredWeightedCost n J p * fee / (1+‖y‖)^p) ∧
        ForcingJet J d₀ U₀ {x} im (registeredWeightedCost n J p * fee / (1+‖y‖)^p)) ∧
      ∀ x ∈ U₀,
        U (ob.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
        V (ob.symm x) = (carrier x).im • re x + (carrier x).re • im x := by
  intro ob φ wave carrier G str bill price fee reps
  let cov := ordinaryReturnCovectors c d₀ β (fun _ => 1) (A i.val) (B i.val) (a i.val) (b i.val)
  let C := fun x => χ i.val x • (cov x).1
  let Dᵢ := fun x => χ i.val x • (cov x).2
  let α := fun _ : X => (2/(d₀:ℝ)^2) • ξ
  let R := fun y => homogeneousStress N₁.stress G C y - registeredPhaseStress N₁.stress α Dᵢ y
  let I := fun y => homogeneousStress N₁.stress G Dᵢ y + registeredPhaseStress N₁.stress α C y
  let lift := registeredHarmonicSynthesis N₁.stress met site.σ G N₁.frame str
  have cost : RegisteredProfileCosts (grade i.val) 0
      (A i.val) (B i.val) (a i.val) (b i.val) ((d₀:ℝ)^3*bill) := by
    rw [show (d₀:ℝ)^3*bill = solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val) by unfold bill; ring]
    exact profiles 0 (Nat.zero_le _)
  have hj : J ≤ grade i.val := by omega
  obtain ⟨nn,cr,di⟩ := registered_fine_slow_cov c d₀ β (χ i.val)
    (A i.val) (B i.val) (a i.val) (b i.val) op hj fits small right cut cost
  let divided := site.G ∘ (ob.symm : X → M)
  have same : G = (site.scale:ℝ) • divided := by
    funext x
    exact (smul_inv_smul₀ site.scale.property.ne' (G x)).symm
  have eq : registeredFineSlowLiftPrice N₁.stress dim J cG G₀ Cχ freq Bβ B₁ invoice = price := by
    rw [tensor] <;> rfl
  let L₁ := registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ
  have read (W : Set X) (ow : IsOpen W) (sub : W ⊆ U₀) (am : ℝ) (na : 0 ≤ am)
      (left : ForcingJet (J+1) d₀ W W C (L₁*(d₀:ℝ)^4*am))
      (right' : ForcingJet (J+1) d₀ W W Dᵢ (L₁*(d₀:ℝ)^4*am)) :
      ForcingJet J d₀ W W (lift C R) (price*(d₀:ℝ)^2*am) ∧
      ForcingJet J d₀ W W (lift Dᵢ I) (price*(d₀:ℝ)^2*am) := by
    have inΩ := sub.trans inside
    have inZ := sub.trans sample
    obtain ⟨hR,hI⟩ := registered_fine_slow_residual N₁.stress G divided
      (site.scale:ℝ) site.scale.property.ne' same geo ow inΩ inZ order narrow small cg hg ξ hf
      C Dᵢ left right'
    rw [← eq]
    exact ⟨registered_fine_slow_lift (site:=site) (o:=o) (J:=J) (Cχ:=Cχ) (Bβ:=Bβ) (freq:=freq)
        N₁ met c hc metric geo ow inΩ inZ (sub.trans dom) (sub.trans room) order narrow small fit
        cg hg rows na C left R hR,
      registered_fine_slow_lift (site:=site) (o:=o) (J:=J) (Cχ:=Cχ) (Bβ:=Bβ) (freq:=freq)
        N₁ met c hc metric geo ow inΩ inZ (sub.trans dom) (sub.trans room) order narrow small fit
        cg hg rows na Dᵢ right' I hI⟩
  obtain ⟨base,orth⟩ := read U₀ op Subset.rfl bill nn cr di
  refine ⟨lift C R,lift Dᵢ I,?_,?_⟩
  · intro x hx y
    have pos : 0 < 1 + ‖y‖ := by positivity
    have point {W : Set X} (hw : x ∈ W) {f : X → Y} {B : ℝ}
        (full : ForcingJet J d₀ U₀ U₀ f fee) (paid : ForcingJet J d₀ W W f B)
        (le : B ≤ registeredWeightedCost n J p * fee / (1+‖y‖)^p) :
        ForcingJet J d₀ U₀ {x} f (registeredWeightedCost n J p * fee / (1+‖y‖)^p) := by
      refine ⟨full.smooth, full.smooth.of_le (by simp), paid.budget.2.1.trans le, ?_⟩
      intro l hl z hz
      rw [mem_singleton_iff.mp hz]
      exact (paid.budget.2.2 l hl x hw).trans le
    by_cases inUnit : ‖y‖ ≤ 1
    · have h : fee ≤ registeredWeightedCost n J p * fee / (1+‖y‖)^p := by
        rw [le_div_iff₀ (pow_pos pos p),mul_comm fee]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le (by linarith : 1+‖y‖ ≤ 4) p)
          base.budget.2.1
      exact ⟨point hx base base h,point hx orth orth h⟩
    let t := (1+‖y‖)/4
    have tp : 0 < t := by unfold t; positivity
    let W := U₀ ∩ {z : X | t < ‖(d₀:ℝ)⁻¹ • (z-c)‖}
    have ow : IsOpen W := by
      have continuousRadius : Continuous (fun z:X => ‖(d₀:ℝ)⁻¹ • (z-c)‖) :=
        (continuous_const.smul (continuous_id.sub continuous_const)).norm
      exact op.inter (isOpen_lt continuous_const continuousRadius)
    have hw : x ∈ W := ⟨hx, show t < ‖y‖ by unfold t; linarith⟩
    have sub : W ⊆ U₀ := inter_subset_left
    have atRadius : RegisteredProfileCosts (grade i.val) p
        (A i.val) (B i.val) (a i.val) (b i.val) ((d₀:ℝ)^3*bill) := by
      rw [show (d₀:ℝ)^3*bill = solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val) by unfold bill; ring]
      exact profiles p (by omega)
    have mask : ForcingJet (J+1) d₀ W W (χ i.val) Cχ := by
      simpa only [max_eq_left ((div_le_one mesh.property).mpr fits),one_pow,one_mul] using
        cut.change_width (v:=d₀) (Nat.succ_le_succ hj) sub sub
    have phase : ForcingJet (J+1) d₀ W W (fun _ => (1:ℂ)) ‖(1:ℂ)‖ := ForcingJet.const _
    obtain ⟨re,im⟩ := registered_fine_covector_jets c d₀ β (fun _ => 1)
      (A i.val) (B i.val) (a i.val) (b i.val) ow Subset.rfl hj le_rfl small right phase
      atRadius tp (Or.inr (fun z hz => le_of_lt hz.2))
    have gate : (2:ℝ)^(J+1)*Cχ*((d₀:ℝ)*registeredFineCovectorPrice J ‖(1:ℂ)‖ Bβ*
        ((d₀:ℝ)^3*bill/t^p)) ≤ L₁*(d₀:ℝ)^4*(bill/t^p) := by
      dsimp only [L₁,registeredFineGatedPrice]
      exact le_of_eq (by ring)
    obtain ⟨local₁,local₂⟩ := read W ow sub (bill/t^p) (div_nonneg nn (pow_pos tp p).le)
      ((ForcingJet.product ow Subset.rfl mask
        (registered_fine_covector_vector ow (fun z => (cov z).1) re)).increase gate)
      ((ForcingJet.product ow Subset.rfl mask
        (registered_fine_covector_vector ow (fun z => (cov z).2) im)).increase gate)
    have h : price*(d₀:ℝ)^2*(bill/t^p) ≤ registeredWeightedCost n J p * fee / (1+‖y‖)^p := by
      dsimp only [t,registeredWeightedCost,fee]
      rw [div_pow]
      exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring)
    exact ⟨point hw base local₁ h,point hw orth local₂ h⟩
  intro x hx
  have pair := registered_fine_slow_rotate N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω
    c d₀ ξ β (χ i.val) (A i.val) (B i.val) (a i.val) (b i.val) U V reps x (inside hx)
    ((cr.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    ((di.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
  rw [metric] at pair
  exact pair
#print axioms registered_fine_weighted_fields

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
