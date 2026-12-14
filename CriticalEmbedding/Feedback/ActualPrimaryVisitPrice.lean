import CriticalEmbedding.Feedback.FineAngularCells

/-! Velocity of a single placed visit on a region with a prescribed
lower bound on the profile radius. The weight comes from the original
Schwartz seminorms before removing the common carrier. -/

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
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)

open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets

private abbrev visitMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev visitMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev visitMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] visitMapNorm visitMapSeminorm visitMapSpace

private abbrev visitMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev visitMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := visitMapNorm A B
  infer_instance

attribute [local instance 2300] visitMapOpNorm visitMapTopology

private abbrev visitDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] visitDualSeminorm

private abbrev visitFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev visitFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] visitFormNorm visitFormSeminorm

private abbrev visitFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] visitFormSpace

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms

open Installation.FirstJetClass CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open SignedPencils.P04
variable {L : Type*} [Fintype L]
set_option maxRecDepth 36000


private theorem visit_gated_covectors
    (c : X) (d₀ : Pos) (β : Fin 2 → StrongDual ℝ X)
    (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {J grade p : ℕ} {mesh : Pos} {U₀ : Set X} {Bβ Cχ bill radius : ℝ}
    (op : IsOpen U₀) (order : J ≤ grade) (fits : (d₀:ℝ) ≤ mesh) (small : (d₀:ℝ) ≤ 1)
    (right : ‖β‖ ≤ Bβ) (cut : ForcingJet (grade+1) mesh univ univ χ Cχ)
    (cost : RegisteredProfileCosts grade p A B a b ((d₀:ℝ)^3*bill))
    (rp : 0 < radius) (far : p = 0 ∨ ∀ x ∈ U₀, radius ≤ ‖(d₀:ℝ)⁻¹ • (x-c)‖) :
    let cov := ordinaryReturnCovectors c d₀ β (fun _ => 1) A B a b
    let L₁ := registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ
    0 ≤ bill/radius^p ∧
    ForcingJet (J+1) d₀ U₀ U₀ (fun x => χ x • (cov x).1) (L₁*(d₀:ℝ)^4*(bill/radius^p)) ∧
    ForcingJet (J+1) d₀ U₀ U₀ (fun x => χ x • (cov x).2) (L₁*(d₀:ℝ)^4*(bill/radius^p)) := by
  intro cov L₁
  have mask : ForcingJet (J+1) d₀ U₀ U₀ χ Cχ := by
    simpa only [max_eq_left ((div_le_one mesh.2).mpr fits),one_pow,one_mul] using
      cut.change_width (v:=d₀) (Nat.succ_le_succ order) (subset_univ U₀) (subset_univ U₀)
  have nn : 0 ≤ bill := by
    apply le_of_mul_le_mul_left _ (pow_pos d₀.property 3)
    rw [mul_zero]
    exact (apply_nonneg _ _).trans ((cost.2 0 (Nat.zero_le _)).2.1)
  have phase : ForcingJet (J+1) d₀ U₀ U₀ (fun _ => (1:ℂ)) ‖(1:ℂ)‖ := ForcingJet.const _
  obtain ⟨re,im⟩ := registered_fine_covector_jets c d₀ β (fun _ => 1)
    A B a b op Subset.rfl order le_rfl small right phase cost rp far
  have price : (2:ℝ)^(J+1)*Cχ*((d₀:ℝ)*registeredFineCovectorPrice J ‖(1:ℂ)‖ Bβ*
      ((d₀:ℝ)^3*bill/radius^p)) ≤ L₁*(d₀:ℝ)^4*(bill/radius^p) := by
    unfold L₁ registeredFineGatedPrice
    exact le_of_eq (by ring)
  exact ⟨div_nonneg nn (pow_nonneg rp.le _),
    (ForcingJet.product op Subset.rfl mask
      (registered_fine_covector_vector op (fun x => (cov x).1) re)).increase price,
    (ForcingJet.product op Subset.rfl mask
      (registered_fine_covector_vector op (fun x => (cov x).2) im)).increase price⟩

/-- Scale the tangent jet by the square of the old width and the normal
jet by the common amount. The latter may already include a radial weight. -/
private theorem visit_scaled_lift
    {dim J ord : ℕ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (c : X) (hc : c ∈ N₁.domain)
    (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice tangentCost stressCost amount : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J+1 ≤ ord)
    (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (nn : 0 ≤ amount) (v : X → X)
    (field : ForcingJet (J+1) d₀ U₀ U₀ v (tangentCost*(d₀:ℝ)^2*amount))
    (residual : X → StrongDual ℝ S)
    (stress : ForcingJet J d₀ U₀ U₀ residual
      (stressCost*amount)) :
    ForcingJet J d₀ U₀ U₀
      (registeredHarmonicSynthesis N₁.stress met site.σ
        (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) v residual)
      (|(2:ℝ)^J*registeredFineTangentPrice J cG G₀*tangentCost +
        (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*stressCost*registeredCompFee J (max 1 B₁) invoice))| * amount) := by
  let F := site.reference ∘ ((site.chart o).symm : X → M)
  let G := site.G ∘ ((site.chart o).symm : X → M)
  let a := (site.scale:ℝ)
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
  have vn : 0 ≤ tangentCost*amount := by
    apply le_of_mul_le_mul_left _ (pow_pos d₀.property 2)
    rw [mul_zero]
    exact field.budget.2.1.trans_eq (by ring)
  have low : ForcingJet J d₀ U₀ U₀ v (tangentCost*amount) := by
    apply (registered_lower_jet field).increase
    calc
      _ = (d₀:ℝ)^2*(tangentCost*amount) := by ring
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
  let coeff := (2:ℝ)^J*P*tangentCost + (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*stressCost*R))
  have cost : (2:ℝ)^J*P*(tangentCost*amount) +
      (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*(stressCost*amount)*R)) ≤
      |coeff| * amount := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_abs_self coeff) nn)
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

private theorem visit_weighted_fields
    {dim J ord grade p : ℕ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ amount radius : ℝ}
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
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (χ : X → ℝ) (hi : J ≤ grade)
    (cut : ForcingJet (grade+1) mesh univ univ χ Cχ)
    (cost : RegisteredProfileCosts grade p A B a b ((d₀:ℝ)^3*amount))
    (rp : 0 < radius) (far : p = 0 ∨ ∀ x ∈ U₀, radius ≤ ‖(d₀:ℝ)⁻¹ • (x-c)‖)
    (U V : M → Y) :
    let ob := site.chart o
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let bill := amount/radius^p
    let price := registeredFineSlowLiftPrice j dim J cG G₀ Cχ freq Bβ B₁ invoice
    let fee := (d₀:ℝ)^2*(price*bill)
    RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω χ
      (ordinaryReturnCovectors c d₀ β carrier A B a b) carrier 0 0 U V →
    ∃ re im : X → Y,
      ForcingJet J d₀ U₀ U₀ re fee ∧ ForcingJet J d₀ U₀ U₀ im fee ∧
      ∀ x ∈ U₀,
        U (ob.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
        V (ob.symm x) = (carrier x).im • re x + (carrier x).re • im x := by
  intro ob φ wave carrier G str bill price fee reps
  let cov := ordinaryReturnCovectors c d₀ β (fun _ => 1) A B a b
  let C := fun x => χ x • (cov x).1
  let Dᵢ := fun x => χ x • (cov x).2
  let α := fun _ : X => (2/(d₀:ℝ)^2) • ξ
  let R := fun y => homogeneousStress N₁.stress G C y - registeredPhaseStress N₁.stress α Dᵢ y
  let I := fun y => homogeneousStress N₁.stress G Dᵢ y + registeredPhaseStress N₁.stress α C y
  let lift := registeredHarmonicSynthesis N₁.stress met site.σ G N₁.frame str
  obtain ⟨nn,cr,di⟩ := visit_gated_covectors c d₀ β χ A B a b op hi fits small right cut cost rp far
  let divided := site.G ∘ (ob.symm : X → M)
  have same : G = (site.scale:ℝ) • divided := by
    funext x
    exact (smul_inv_smul₀ site.scale.property.ne' (G x)).symm
  obtain ⟨hR,hI⟩ := registered_fine_slow_residual N₁.stress G divided
    (site.scale:ℝ) site.scale.property.ne' same geo op inside sample order narrow small cg hg ξ hf C Dᵢ cr di
  have eq : registeredFineSlowLiftPrice N₁.stress dim J cG G₀ Cχ freq Bβ B₁ invoice = price := by
    rw [tensor] <;> rfl
  let t := registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ
  let s := registeredFineSlowStressPrice N₁.stress J cG G₀ t freq
  have liftJet (v : X → X) (residual : X → StrongDual ℝ S)
      (dv : ForcingJet (J+1) d₀ U₀ U₀ v (t*(d₀:ℝ)^4*bill))
      (dr : ForcingJet J d₀ U₀ U₀ residual (s*(d₀:ℝ)^2*bill)) :
      ForcingJet J d₀ U₀ U₀ (lift v residual) fee := by
    have money : 0 ≤ (d₀:ℝ)^2*bill := mul_nonneg (sq_nonneg _) nn
    have out := visit_scaled_lift (site:=site) (o:=o) (J:=J) (d₀:=d₀)
      (tangentCost:=t) (stressCost:=s) (amount:=(d₀:ℝ)^2*bill)
      N₁ met c hc metric geo op inside sample dom room order
      narrow small fit cg hg rows money v (dv.increase (le_of_eq (by ring)))
      residual (dr.increase (le_of_eq (by ring)))
    apply out.increase
    change registeredFineSlowLiftPrice N₁.stress dim J cG G₀ Cχ freq Bβ B₁ invoice *
      ((d₀:ℝ)^2*bill) ≤ (d₀:ℝ)^2*(price*bill)
    rw [eq]
    exact le_of_eq (by ring)
  refine ⟨lift C R,lift Dᵢ I,liftJet C R cr hR,liftJet Dᵢ I di hI,?_⟩
  intro x hx
  have pair := registered_fine_slow_rotate N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω
    c d₀ ξ β χ A B a b U V reps x (inside hx)
    ((cr.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    ((di.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
  rw [metric] at pair
  exact pair

private theorem visit_extend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {d v : Pos} {O H : Set X} {f : X → V} {fee : ℝ}
    (width : (v:ℝ) ≤ d) (op : IsOpen (O ∩ H))
    (jet : ForcingJet J d (O ∩ H) (O ∩ H) f fee)
    (held : ∀ x ∈ O, x ∈ tsupport f → x ∈ H) :
    ForcingJet J v O O f fee := by
  have off (x : X) (hx : x ∈ O) (out : x ∉ H) : f =ᶠ[𝓝 x] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => out (held x hx h))
  have sm : ContDiffOn ℝ ∞ f O := by
    intro x hx
    by_cases live : x ∈ H
    · exact (jet.smooth.contDiffAt (op.mem_nhds ⟨hx,live⟩)).contDiffWithinAt
    · have zero : ContDiffAt ℝ ∞ f x := contDiffAt_const.congr_of_eventuallyEq (off x hx live)
      exact zero.contDiffWithinAt
  refine ⟨sm,sm.of_le (by simp),jet.budget.2.1,?_⟩
  intro k hk x hx
  by_cases live : x ∈ H
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.2.le width k)
      (norm_nonneg _)).trans (jet.budget.2.2 k hk x ⟨hx,live⟩)
  change (v:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ ≤ fee
  rw [((off x hx live).iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,
    Pi.zero_apply,norm_zero,mul_zero]
  exact jet.budget.2.1

/-- This price uses only the given normal row, gate and frequency bounds.
The order of the radial moment has no effect on it. -/
def registeredActualVisitPrice (j : S ≃ₗ[ℝ] SymmetricSquare X) (dim J : ℕ)
    (cG G₀ Cχ freq Bβ B₁ invoice : ℝ) : ℝ :=
  (1+(2:ℝ)^J*(2*freq))*registeredFineSlowLiftPrice j dim (J+1) cG G₀ Cχ freq Bβ B₁ invoice

variable [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

/-- Both dephased columns of a single placed visit at any lower width.
The original gate gives the price on the occupied region and the two
physical support inclusions extend the jets across its boundary. The
zeroth moment is valid on the entire chart target. -/
theorem registered_actual_visit_slot
    {dim J ord grade p : ℕ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z H window : Set X} {d₀ mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ amount radius : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen H) (inside : H ⊆ Ω) (sample : H ⊆ Z)
    (dom : H ⊆ N₁.domain) (room : H ⊆ window) (order : J+2 ≤ ord)
    (fits : (d₀:ℝ) ≤ mesh) (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (χ : X → ℝ) (hi : J+1 ≤ grade)
    (cut : ForcingJet (grade+1) mesh univ univ χ Cχ)
    (cost : RegisteredProfileCosts grade p A B a b ((d₀:ℝ)^3*amount))
    (rp : 0 < radius)
    (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin W.weight.count)
    (phase : (ℕ⊕ℕ) → X → ℝ) (length : (ℕ⊕ℕ) → ℝ)
    {v : Pos} (width : (v:ℝ) ≤ d₀) {O : Set X} (opO : IsOpen O)
    (far : p = 0 ∨ ∀ x ∈ O, radius ≤ ‖(d₀:ℝ)⁻¹ • (x-c)‖) :
    let ob := site.chart o
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let table := WeightCarrierTable.integer W.weight W.label phase length
    let F := registeredFineSlotVelocity W i phase length ob U V su
    let fee := registeredActualVisitPrice j dim J cG G₀ Cχ freq Bβ B₁ invoice*(amount/radius^p)
    ob ∈ maximalAtlas IM ∞ M → O ⊆ ob.target → H ⊆ ob.target → tsupport χ ⊆ H →
    EqOn (table.phase i) carrier H →
    tsupport U ⊆ ob.symm '' tsupport χ → tsupport V ⊆ ob.symm '' tsupport χ →
    RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω χ
      (ordinaryReturnCovectors c d₀ β carrier A B a b) carrier 0 0 U V →
    ForcingJet J v O O (fun x => (F x).1) fee ∧
      ForcingJet J v O O (fun x => (F x).2) fee := by
  intro ob φ wave carrier G str table F fee chart target cell held same kU kV reps
  have openB : IsOpen (O ∩ H) := opO.inter op
  have sub : O ∩ H ⊆ H := inter_subset_right
  have away : p = 0 ∨ ∀ x ∈ O ∩ H, radius ≤ ‖(d₀:ℝ)⁻¹ • (x-c)‖ :=
    far.imp id (fun h x hx => h x hx.1)
  obtain ⟨re,im,left,rightJet,rotate⟩ := visit_weighted_fields
    (site:=site) (o:=o) (J:=J+1) (d₀:=d₀) (amount:=amount)
    N₁ j met c hc tensor metric geo openB (sub.trans inside) (sub.trans sample)
    (sub.trans dom) (sub.trans room) order fits narrow small fit cg hg rows β ξ right hf
    A B a b χ hi cut cost rp away U V reps
  let speed := registeredFineSlowLiftPrice j dim (J+1) cG G₀ Cχ freq Bβ B₁ invoice*(amount/radius^p)
  have ns : 0 ≤ speed := by
    apply le_of_mul_le_mul_left _ (pow_pos d₀.property 2)
    rw [mul_zero]
    exact left.budget.2.1
  let swap := registeredFineSwap W i U V su
  let tab := WeightCarrierTable.integer swap.weight swap.label phase length
  obtain ⟨_,_,_,_,clock,real,imag,_⟩ := registered_fine_swap_same W i U V su phase length
  change swap.weight.realField i = U at real
  change swap.weight.imagField i = V at imag
  have eq : EqOn (tab.phase i) carrier (O ∩ H) :=
    fun x hx => (congrFun (clock i) x).trans (same hx.2)
  have jets := registered_fine_slow_table (J:=J) tab ob chart i c d₀ ξ hf ns small
    openB (sub.trans cell) re im left rightJet eq (by rw [real,imag]; exact rotate)
  have active (x : X) (hx : x ∈ O)
      (live : x ∈ tsupport (fun y => (F y).1) ∪ tsupport (fun y => (F y).2)) : x ∈ H := by
    have pos := registered_fine_slot_velocity_support W i phase length ob U V su x (target hx) live
    obtain ⟨y,hy,hit⟩ := union_subset kU kV pos
    have yx : y = x := (ob.right_inv (cell (held hy))).symm.trans
      ((congrArg (fun z => ob z) hit).trans (ob.right_inv (target hx)))
    exact yx ▸ held hy
  have bill : (1+(2:ℝ)^J*(2*freq))*speed ≤ fee := by
    unfold fee speed registeredActualVisitPrice
    exact le_of_eq (mul_assoc _ _ _).symm
  exact ⟨visit_extend width openB (jets.1.increase bill) (fun x hx h => active x hx (Or.inl h)),
    visit_extend width openB (jets.2.increase bill) (fun x hx h => active x hx (Or.inr h))⟩

#print axioms registeredActualVisitPrice
#print axioms registered_actual_visit_slot

/-- Combine all occupied grid cells at this visit, in the same observer
region. The multiplicity counts the original physical supports, and the
angular amplitude is applied once to the assembled pair. -/
theorem registered_actual_visit_fiber {Idx : Type*} [Fintype Idx]
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin W.weight.count)
    (φ : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ) (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (U V : Idx → M → Y)
    (su : ∀ q, ContMDiff IM 𝓘(ℝ,Y) ∞ (U q)) (sv : ∀ q, ContMDiff IM 𝓘(ℝ,Y) ∞ (V q))
    {J : ℕ} {v : Pos} {O : Set X} (op : IsOpen O) (target : O ⊆ e.target)
    {overlap price : ℝ} (np : 0 ≤ price)
    (active : ∀ x : M,
      ((Finset.univ.filter fun q => x ∈ tsupport (U q) ∪ tsupport (V q)).card:ℝ) ≤ overlap)
    (mag : ℝ) (A B : M → Y) (sa : ContMDiff IM 𝓘(ℝ,Y) ∞ A)
    (re : A = mag • ∑ q, U q) (im : B = mag • ∑ q, V q) :
    let read := registeredFineSlotVelocity W i φ wave e
    let F := fun q => read (U q) (V q) (su q)
    let total := read A B sa
    (∀ q, ForcingJet J v O O (fun z => (F q z).1) price ∧
      ForcingJet J v O O (fun z => (F q z).2) price) →
    let fee := |mag|*(overlap*price)
    ForcingJet J v O O (fun z => (total z).1) fee ∧
      ForcingJet J v O O (fun z => (total z).2) fee := by
  intro read F total each fee
  have nonneg : 0 ≤ overlap := (Nat.cast_nonneg _).trans (active (e.symm 0))
  have add (f : Idx → X → X →L[ℝ] Y)
      (jets : ∀ q, ForcingJet J v O O (f q) price)
      (held : ∀ q, tsupport (f q) ⊆
        tsupport (fun z => (F q z).1) ∪ tsupport (fun z => (F q z).2)) :
      ForcingJet J v O O (fun z => ∑ q, f q z) (overlap*price) := by
    have sm : ContDiffOn ℝ ∞ (fun z => ∑ q, f q z) O :=
      ContDiffOn.sum (s:=Finset.univ) fun q _ => (jets q).smooth
    have paid : ForcingJet J v O O (fun z => ∑ q, f q z) ((⌊overlap⌋₊:ℝ)*price) := by
      refine ⟨sm,sm.of_le (by simp),?_⟩
      refine weighted_jet_sum_overlap f op (fun q => (jets q).smooth) Subset.rfl
        v J ⌊overlap⌋₊ (fun q => (jets q).budget.2) np ?_
      intro z hz
      refine (Finset.card_le_card ?_).trans (Nat.le_floor (active (e.symm z)))
      intro q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        registered_fine_slot_velocity_support W i φ wave e (U q) (V q) (su q)
          z (target hz) (held q (Finset.mem_filter.mp hq).2)⟩
    exact paid.increase (mul_le_mul_of_nonneg_right (Nat.floor_le nonneg) np)
  have smoothU := contMDiff_finsetSum' (t:=Finset.univ) (f:=U) (fun q _ => su q)
  have smoothV := contMDiff_finsetSum' (t:=Finset.univ) (f:=V) (fun q _ => sv q)
  have eq := registered_fine_slot_velocity_linear W i φ wave e he U V su sv
  refine registered_fine_primary_scaled_jet W i φ wave e _ _ smoothU smoothV mag A B sa re im
    (N:=J) (v:=v) (bill:=overlap*price) op Subset.rfl ?_ ?_
  · exact ForcingJet.congr op Subset.rfl
      (add (fun q z => (F q z).1) (fun q => (each q).1) (fun _ => subset_union_left))
      (fun z hz => (eq z (target hz)).1)
  · exact ForcingJet.congr op Subset.rfl
      (add (fun q z => (F q z).2) (fun q => (each q).2) (fun _ => subset_union_right))
      (fun z hz => (eq z (target hz)).2)

#print axioms registered_actual_visit_fiber

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
