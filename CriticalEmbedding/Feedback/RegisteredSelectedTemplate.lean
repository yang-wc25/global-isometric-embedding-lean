import CriticalEmbedding.Feedback.RegisteredStressNet
import CriticalEmbedding.Feedback.RegisteredRadialSignedPayment
import CriticalEmbedding.Feedback.RegisteredTrueTemplateCenter

/-! Select genuine angular sheets before forming their common product.
Only the physical integrand, not its encoding by a pair of right marks,
is required to agree under the radial lift. -/

noncomputable section
open Set Function Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace ENNReal NNReal
namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing PhysicalAngles
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096
set_option maxRecDepth 7500
set_option maxHeartbeats 2200000

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {n k : ℕ}
local notation "X" => E n
local notation "Slot" => RegisteredGroundSlot S n k

private theorem selected_integrable
    {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S k F e σ) (y : X)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {K : Set W} (compact : IsCompact K)
    (μ : Measure W) [μ.IsAddHaarMeasure]
    {basis : Module.Basis (Fin n) ℝ X} {ξ : X × W → StrongDual ℝ X} {anchor : X × W}
    (G : NativeAngularField (Z:=W) N basis (fderiv ℝ N.row) ξ anchor)
    (center : W) (ρ : ℝ)
    (inside : ∀ θ : K, (y,center + ρ • θ.val) ∈ G.guard) :
    let pt := fun θ : K => (y,center + ρ • θ.val)
    let mark := fun θ : K => N.complexColumnMark y (ξ (pt θ))
      (G.right (pt θ) 0) (G.right (pt θ) 1) (G.gaussianMass (pt θ))
    Integrable (fun θ => N.primaryIntegrand y (mark θ)) (compactMaterialHaar K μ) := by
  intro pt mark
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure (compactMaterialHaar K μ) := (compactMaterialHaar_spec K μ compact).1
  have cont : Continuous pt :=
    continuous_const.prodMk (continuous_const.add (continuous_const.smul continuous_subtype_val))
  have exactValue (θ : K) : N.primaryIntegrand y (mark θ) = G.unitColumn (pt θ) := by
    dsimp only [mark,NativeAngularField.unitColumn]
    rw [N.complexColumnMark_value] <;> rfl
  simp_rw [exactValue]
  have smooth : Continuous (fun θ => G.unitColumn (pt θ)) :=
    continuousOn_univ.mp (G.unitColumn_smooth.continuousOn.comp
      (cont.continuousOn (s:=univ)) (fun θ _ => inside θ))
  exact smooth.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

/-- The geometric covering and the signed test use one and the same
`N`, original stress and slot. The radial palette is allowed to depend on
the selected addresses, but neither the count nor the two payments are. -/
theorem registered_selected_template
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v:S,v ≠ 0 → 0 < met v v)
    (core : Set S) (finite : IsCompact core)
    (r minMass volumeFloor volumeFee fee bound : ℝ)
    (hr : 0 < r) (hm : 0 < minMass) (hl : 0 < volumeFloor) :
    ∃ count : ℕ, ∃ B > (0:ℝ), ∃ γ > (0:ℝ),
    ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace X M]
      [IsManifold 𝓘(ℝ,X) ∞ M] {F : M → E (criticalDim n)}
      {e : OpenPartialHomeomorph M X} {σ : ℝ}
      (N : NormalMeanChart S k F e σ) (y : N.domain),
    N.stress = tensor → N.metric y.val = met → ‖N.row y.val‖ ≤ fee →
    (∃ A : E k →L[ℝ] S, (N.row y.val).comp A = ContinuousLinearMap.id ℝ (E k) ∧ ‖A‖ ≤ bound) →
    (∃ v ∈ (N.row y.val).ker, v ≠ (0:S)) →
    ∀ {Y Label : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (b : S ≃ₗ[ℝ] Y) (form : Y →L[ℝ] StrongDual ℝ Y),
    (∀ v:Y,v ≠ 0 → 0 < form v v) →
    ∀ (old : Label → S) (accepted : Label → Prop)
      {W : Label → Type} [∀ i,NormedAddCommGroup (W i)] [∀ i,NormedSpace ℝ (W i)]
      [∀ i,FiniteDimensional ℝ (W i)] [∀ i,MeasurableSpace (W i)] [∀ i,BorelSpace (W i)]
      (K : ∀ i,Set (W i)) (compact : ∀ i,IsCompact (K i))
      (μ : ∀ i,Measure (W i)) [∀ i,(μ i).IsAddHaarMeasure]
      {basis : Module.Basis (Fin n) ℝ X}
      {freq : ∀ i,X × W i → StrongDual ℝ X} {anchor : ∀ i,X × W i}
      (G : ∀ i,NativeAngularField (Z:=W i) N basis (fderiv ℝ N.row) (freq i) (anchor i))
      (center : ∀ i,W i) (ρ : ℝ),
    let law := fun i => compactMaterialHaar (K i) (μ i)
    let pt := fun i (θ : K i) => (y.val,center i + ρ • θ.val)
    let χ := fun i θ => freq i (pt i θ)
    let pair := fun i θ => (G i).right (pt i θ)
    let value := fun i θ => (G i).gaussianMass (pt i θ)
    let original := fun i θ => N.complexColumnMark y.val (χ i θ) (pair i θ 0) (pair i θ 1) (value i θ)
    let unit := fun v : S => v ∈ (N.row y.val).ker ∧ form (b v) (b v) = 1
    (∀ v,unit v → ∃ i,accepted i ∧ old i ∈ core ∧ ‖v-old i‖ ≤ r/4) →
    (∀ i,accepted i → volumeFloor ≤ (law i).real univ ∧ (law i).real univ ≤ volumeFee) →
    (∀ i,accepted i → ∀ θ,pt i θ ∈ (G i).guard ∧
      ‖(((N.row y.val,N.frame y.val),χ i θ,pair i θ,value i θ) : Slot)‖ ≤ fee ∧
      minMass ≤ value i θ) →
    (∀ i,accepted i → ∀ v,unit v → ‖v-old i‖ ≤ r → ∀ θ,
      r < mixedStressCovector N.stress (χ i θ) (χ i θ) v ∧
      r^2 ≤ N.groundEnergy y.val (χ i θ) (pair i θ 0) (pair i θ 1)) →
    ∃ s:ℕ, 0<s ∧ s ≤ count ∧ ∃ address : Fin s → Label,
      Injective address ∧ (∀ i,accepted (address i) ∧ old (address i) ∈ core) ∧
      ∀ (R : NormalMeanChart S k F e σ),
      N.stress = R.stress → N.groundVector y.val = R.groundVector y.val →
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        [MeasurableSpace P] [BorelSpace P] {body : Set P}
        (weights : Fin s → Measure body)
        (key : ∀ j, body → K (address j))
        (ξ : Fin s → body → StrongDual ℝ X)
        (β : Fin s → body → Fin 2 → StrongDual ℝ X)
        (mass : Fin s → body → ℝ),
      (∀ j,MeasurePreserving (key j) (weights j) (law (address j))) →
      (∀ j θ, N.primaryIntegrand y.val
        (N.complexColumnMark y.val (ξ j θ) (β j θ 0) (β j θ 1) (mass j θ)) =
        N.primaryIntegrand y.val (original (address j) (key j θ))) →
      let live := fun j θ => R.complexColumnMark y.val (ξ j θ) (β j θ 0) (β j θ 1) (mass j θ)
      let H := fun j => R.primaryColumn y.val (weights j) (live j)
      (∀ j, H j = N.primaryColumn y.val (law (address j)) (original (address j))) ∧
      ∃ (chart : KernelAtlasChart N.row (N.row y.val).ker y.val)
        (_ : y.val ∈ chart.domain) (d : ℕ) (reader : (N.row y.val).ker ≃L[ℝ] E d),
      let raw₀ := fun _ : Fin s ↦ (H,nativeMeanGraphRead N chart reader y.val,(1:ℝ),(1:ℝ))
      ‖raw₀‖ ≤ B ∧ ∀ i : Fin s, ∀ u : E d, ‖u‖ = 1 →
        let p := raw₀ i
        ∃ j, γ ≤ inner ℝ (p.2.1 (p.1 j)) u := by
  obtain ⟨count,U,hu,electNet⟩ := registered_stress_net core finite r hr
  obtain ⟨C,hC,bounded,_⟩ := registered_polar_covector_compact (k:=k) tensor met positive fee bound
  let physical := (minMass * (1/2:ℝ) * r^2 * r) * volumeFloor
  have hp : 0 < physical := by unfold physical; positivity
  let γ := physical / ((1 + ‖met.toContinuousLinearMap‖)*U)
  obtain ⟨hγ,B,hB,template⟩ := registered_true_template_center (n:=n) (k:=k)
    met positive fee bound U (C*volumeFee) physical hu hp
  refine ⟨count,B,hB,γ,hγ,?_⟩
  intro M _ _ _ _ F e σ N y stress fixed row right has Y Label _ _ b form pos old accepted
    W _ _ _ _ _ K compact μ _ basis freq anchor G center ρ law pt χ pair value original unit
    nearby size paid signed
  let column := fun i => N.primaryColumn y.val (law i) (original i)
  have liveIntegral (i : Label) (hi : accepted i) :
      Integrable (fun θ => N.primaryIntegrand y.val (original i θ)) (law i) :=
    selected_integrable N y.val (compact i) (μ i) (G i) (center i) ρ
      (fun θ => (paid i hi θ).1)
  have budget (i : Label) (hi : accepted i) (v : S) (hv : unit v) (hd : ‖v-old i‖ ≤ r) :
      ‖column i‖ ≤ C * volumeFee ∧ physical ≤ column i v := by
    have cap (θ : K i) : ‖N.primaryIntegrand y.val (original i θ)‖ ≤ C := by
      let slot : Slot := ((N.row y.val,N.frame y.val),χ i θ,pair i θ,value i θ)
      have same : N.primaryIntegrand y.val (original i θ) = registeredPolarCovector tensor met slot := by
        dsimp only [original]
        rw [N.complexColumnMark_value]
        simp only [NormalMeanChart.groundEnergy,NormalMeanChart.groundVector,stress,fixed,
          registeredPolarCovector,registeredPolarGround,slot]
      rw [same]
      exact bounded slot ⟨(paid i hi θ).2.1,right⟩
    exact registered_radial_signed_payment N N y.val rfl rfl (law i) (μ i) (compact i)
      id ⟨measurable_id,Measure.map_id⟩ (χ i) (pair i) (value i)
      (χ i) (pair i) (value i) v hr hm hC.le (fun θ => (paid i hi θ).2.2)
      (signed i hi v hv hd) (size i hi).1 (size i hi).2 (liveIntegral i hi) cap (fun _ => rfl)
  let emits := fun i => accepted i ∧ ∃ v, unit v ∧ ‖v-old i‖ ≤ r
  have covers : ∀ v ∈ (N.row y.val).ker, form (b v) (b v) = 1 →
      ∃ i, emits i ∧ old i ∈ core ∧ ‖v-old i‖ ≤ r/4 := by
    intro v hv normed
    obtain ⟨i,ok,within,close⟩ := nearby v ⟨hv,normed⟩
    exact ⟨i,⟨ok,v,⟨hv,normed⟩,close.trans (by linarith)⟩,within,close⟩
  obtain ⟨s,positiveS,small,address,inj,good,tests⟩ :=
    electNet b form pos (N.row y.val).ker has old emits column physical covers
      (fun i hi v hv nv hd => (budget i hi.1 v ⟨hv,nv⟩ hd).2)
  refine ⟨s,positiveS,small,address,inj,fun i => ⟨(good i).1.1,(good i).2⟩,?_⟩
  intro R same ground P _ _ _ _ _ body weights key ξ β mass track balance live H
  have exactH (j : Fin s) : H j = column (address j) :=
    (registered_radial_center R N y.val same ground (weights j) (μ (address j))
      (key j) (track j) (original (address j)) (ξ j) (β j) (mass j)
      (liveIntegral _ (good j).1.1) (balance j)).2
  refine ⟨exactH,?_⟩
  apply template N y fixed row right (Equiv.refl (Fin s)) H
  · intro j
    obtain ⟨v,hv,hd⟩ := (good j).1.2
    rw [exactH]
    exact (budget _ (good j).1.1 v hv hd).1
  · intro v hv nv
    obtain ⟨a,ha,_,limit,j,_,hit⟩ := tests v hv nv
    exact ⟨a,ha,limit,j,by rw [exactH]; exact hit⟩

#print axioms registered_selected_template
end CriticalEmbedding.Endpoint
end
