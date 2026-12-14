import CriticalEmbedding.Feedback.SlowSynthesis

/-! Exterior prices for the same purchased profiles, cutoff and placed fields.
The exterior moment is retained through the moving tangent and normal lifts. -/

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



variable {h : ℕ}


open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


open Installation.FirstJetClass CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open SignedPencils.P04
variable {L : Type*} [Fintype L]


/-- Lift the slow vector and the shifted normal stress at the same
Gaussian width. The original metric inverse comes from the purchased
row, and the tangent inverse uses the divided chart. -/
theorem radial_fine_slow_lift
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


#print axioms radial_fine_slow_lift

/-- The purchased spatial moment survives the cutoff at its actual
physical width. Neither the profile nor the cutoff is replaced. -/
theorem radial_fine_far_cov
    (c : X) (d₀ : Pos) (β : Fin 2 → StrongDual ℝ X)
    (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {J grade p : ℕ} {mesh : Pos} {U₀ : Set X} {Bβ Cχ bill R : ℝ}
    (op : IsOpen U₀) (order : J ≤ grade) (fits : (d₀:ℝ) ≤ mesh) (small : (d₀:ℝ) ≤ 1)
    (right : ‖β‖ ≤ Bβ) (cut : ForcingJet (grade+1) mesh U₀ U₀ χ Cχ)
    (cost : RegisteredProfileCosts grade p A B a b ((d₀:ℝ)^3*bill))
    (rp : 0 < R) (far : p = 0 ∨ ∀ x ∈ U₀, R ≤ ‖(d₀:ℝ)⁻¹ • (x-c)‖) :
    let cov := ordinaryReturnCovectors c d₀ β (fun _ => 1) A B a b
    let L₁ := registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ
    0 ≤ bill ∧
    ForcingJet (J+1) d₀ U₀ U₀ (fun x => χ x • (cov x).1)
      (L₁*(d₀:ℝ)^4*(bill/R^p)) ∧
    ForcingJet (J+1) d₀ U₀ U₀ (fun x => χ x • (cov x).2)
      (L₁*(d₀:ℝ)^4*(bill/R^p)) := by
  intro cov L₁
  have mask : ForcingJet (J+1) d₀ U₀ U₀ χ Cχ := by
    simpa only [max_eq_left ((div_le_one mesh.2).mpr fits),one_pow,one_mul] using
      cut.change_width (v:=d₀) (Nat.succ_le_succ order) Subset.rfl Subset.rfl
  have nn : 0 ≤ bill := by
    apply le_of_mul_le_mul_left _ (pow_pos d₀.property 3)
    rw [mul_zero]
    exact (apply_nonneg _ _).trans ((cost.2 0 (Nat.zero_le _)).2.1)
  have phase : ForcingJet (J+1) d₀ U₀ U₀ (fun _ => (1:ℂ)) ‖(1:ℂ)‖ := ForcingJet.const _
  obtain ⟨re,im⟩ := registered_fine_covector_jets c d₀ β (fun _ => 1)
    A B a b op Subset.rfl order le_rfl small right phase cost rp far
  have price : (2:ℝ)^(J+1)*Cχ*((d₀:ℝ)*registeredFineCovectorPrice J ‖(1:ℂ)‖ Bβ*
      ((d₀:ℝ)^3*bill/R^p)) ≤ L₁*(d₀:ℝ)^4*(bill/R^p) := by
    unfold L₁ registeredFineGatedPrice
    exact le_of_eq (by ring)
  exact ⟨nn,
    (ForcingJet.product op Subset.rfl mask
      (registered_fine_covector_vector op (fun x => (cov x).1) re)).increase price,
    (ForcingJet.product op Subset.rfl mask
      (registered_fine_covector_vector op (fun x => (cov x).2) im)).increase price⟩

#print axioms radial_fine_far_cov

/-- The exterior read of the actual placed pair uses the same carrier,
metric, row, cutoff and four profiles as the original placement. The
moving normal lift retains the complete factor `bill / R^p`. -/
theorem radial_fine_far_fields
    {dim J ord grade p : ℕ} {κ : Type*} [DecidableEq κ]
    {site : MixedPhysicalSite κ L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ bill R : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope
      (site.G ∘ ((site.chart o).symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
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
    (cut : ForcingJet (grade+1) mesh U₀ U₀ χ Cχ)
    (profiles : RegisteredProfileCosts grade p A B a b ((d₀:ℝ)^3*bill))
    (rp : 0 < R) (far : p = 0 ∨ ∀ x ∈ U₀, R ≤ ‖(d₀:ℝ)⁻¹ • (x-c)‖)
    (U V : M → Y) :
    let ob := site.chart o
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let price := registeredFineSlowLiftPrice N₁.stress dim J cG G₀ Cχ freq Bβ B₁ invoice
    let fee := price*(d₀:ℝ)^2*(bill/R^p)
    RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω χ
      (ordinaryReturnCovectors c d₀ β carrier A B a b) carrier 0 0 U V →
    ∃ re im : X → Y,
      ForcingJet J d₀ U₀ U₀ re fee ∧ ForcingJet J d₀ U₀ U₀ im fee ∧
      ∀ x ∈ U₀,
        U (ob.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
        V (ob.symm x) = (carrier x).im • re x + (carrier x).re • im x := by
  intro ob φ wave carrier G str price fee reps
  let cov := ordinaryReturnCovectors c d₀ β (fun _ => 1) A B a b
  let C := fun x => χ x • (cov x).1
  let Dᵢ := fun x => χ x • (cov x).2
  let α := fun _ : X => (2/(d₀:ℝ)^2) • ξ
  let R₁ := fun y => homogeneousStress N₁.stress G C y - registeredPhaseStress N₁.stress α Dᵢ y
  let I₁ := fun y => homogeneousStress N₁.stress G Dᵢ y + registeredPhaseStress N₁.stress α C y
  let lift := registeredHarmonicSynthesis N₁.stress met site.σ G N₁.frame str
  obtain ⟨nn,cr,di⟩ := radial_fine_far_cov c d₀ β χ A B a b
    op hi fits small right cut profiles rp far
  have qn : 0 ≤ bill/R^p := div_nonneg nn (pow_nonneg rp.le p)
  let divided := site.G ∘ (ob.symm : X → M)
  have same : G = (site.scale:ℝ) • divided := by
    funext x
    exact (smul_inv_smul₀ site.scale.property.ne' (G x)).symm
  obtain ⟨hR,hI⟩ := registered_fine_slow_residual N₁.stress G divided
    (site.scale:ℝ) site.scale.property.ne' same geo op inside sample order narrow small cg hg ξ hf C Dᵢ cr di
  refine ⟨lift C R₁,lift Dᵢ I₁,?_,?_,?_⟩
  · exact radial_fine_slow_lift (site:=site) (o:=o) (J:=J) (Cχ:=Cχ) (Bβ:=Bβ) (freq:=freq)
      N₁ met c hc metric geo op inside sample dom room order narrow small fit cg hg rows qn C cr R₁ hR
  · exact radial_fine_slow_lift (site:=site) (o:=o) (J:=J) (Cχ:=Cχ) (Bβ:=Bβ) (freq:=freq)
      N₁ met c hc metric geo op inside sample dom room order narrow small fit cg hg rows qn Dᵢ di I₁ hI
  intro x hx
  have pair := registered_fine_slow_rotate N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω
    c d₀ ξ β χ A B a b U V reps x (inside hx)
    ((cr.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    ((di.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
  rw [metric] at pair
  exact pair

#print axioms radial_fine_far_fields

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
