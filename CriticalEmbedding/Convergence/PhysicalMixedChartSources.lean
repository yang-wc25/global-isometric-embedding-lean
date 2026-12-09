import CriticalEmbedding.Convergence.PhysicalMixedQuarticChain

/-! The first covector pair of a mixed word is constructed once in its
solving chart. Physical material characters agree on active overlaps, so
the two chart Jacobians give its readings in every observing chart. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
set_option synthInstance.maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance pmcsDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pmcsDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance pmcsChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pmcsChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

variable {n : ℕ} {κ «ι» M : Type*} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- The old velocity is a single linear map on the physical tangent
fiber, with the native chart Jacobian applied to its varying argument. -/
theorem weightChartVelocity_chart_transition (e d : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M) (P : M → Y)
    (z u : X) (hz : z ∈ d.target) (hit : d.symm z ∈ e.source) :
    let R := (e : M → X) ∘ (d.symm : X → M)
    weightChartVelocity d P z u = weightChartVelocity e P (R z) (fderiv ℝ R z u) := by
  intro R
  let x := d.symm z
  have atFrame (v : TangentSpace IM x) :
      weightChartVelocity e P (e x) (forwardChartFrame e x v) = actualVelocity (I := IM) P x v := by
    have cast {y : M} (h : y = x) (v : TangentSpace IM y) :
        actualVelocity (I := IM) P y v = actualVelocity (I := IM) P x (h ▸ v) := by subst y; rfl
    change actualVelocity (I := IM) P (e.symm (e x)) (backwardChartFrame e (e x) _) = _
    rw [cast (e.left_inv hit),← maximalChartFrame_symm_apply he hit]
    change actualVelocity (I := IM) P x ((maximalChartFrame he hit).symm ((maximalChartFrame he hit) v)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [← maximalChartTransition_apply he hd hz hit u]
  exact (atFrame (backwardChartFrame d z u)).symm

private theorem weightChartVelocity_off_support (d : OpenPartialHomeomorph M X) (P : M → Y)
    (z u : X) (off : d.symm z ∉ tsupport P) : weightChartVelocity d P z u = 0 := by
  have localZero : P =ᶠ[𝓝 (d.symm z)] (fun _ ↦ (0:Y)) := notMem_tsupport_iff_eventuallyEq.mp off
  have derivative := localZero.mfderiv_eq (I := IM) (I' := IY)
  change (mfderiv IM IY P (d.symm z)) (inverseChartTangent d z u) = 0
  rw [derivative]
  simp

/-- Each active mode only needs agreement of the material letters in
its own label. On a neighborhood outside both quadratures its velocity
is zero, regardless of how either angle was extended on that chart. -/
def MixedPhysicalWeight.materialAgreement (U : Weight) (L : Site) (a b : «ι») (z : X) : Prop :=
  let x := (L.chart a).symm z
  ∀ k : Fin U.weight.count, x ∈ tsupport (U.weight.realField k) ∪ tsupport (U.weight.imagField k) →
    ∀ l ∈ (U.label k).support,
      Complex.exp (Complex.I*((L.phase a l z/L.wavelength a l : ℝ):ℂ)) =
        Complex.exp (Complex.I*((L.phase b l (L.chart b x)/L.wavelength b l : ℝ):ℂ))

theorem MixedPhysicalWeight.realVelocity_chart_transition (U : Weight) (L : Site) (a b : «ι»)
    (z u : X) (hz : z ∈ (L.chart a).target) (hit : (L.chart a).symm z ∈ (L.chart b).source)
    (material : U.materialAgreement L a b z) :
    let d := L.chart a
    let e := L.chart b
    let R := (e : M → X) ∘ (d.symm : X → M)
    let src := WeightCarrierTable.integer U.weight U.label (L.phase a) (L.wavelength a)
    let obs := WeightCarrierTable.integer U.weight U.label (L.phase b) (L.wavelength b)
    realVelocityCoefficients src d z u = realVelocityCoefficients obs e (R z) (fderiv ℝ R z u) := by
  classical
  intro d e R src obs
  have he := nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have hd := nativeChart_mem_maximalAtlas (L.atlas.smoothChart a) (L.center a) L.scale
  have same (f : M → Y) := weightChartVelocity_chart_transition e d he hd f z u hz hit
  funext k
  have eq : weightFourierVelocity U.weight src.phase d k z u =
      weightFourierVelocity U.weight obs.phase e k (R z) (fderiv ℝ R z u) := by
    cases k with
    | none =>
      unfold weightFourierVelocity
      rw [same (weightRealSlot U.weight none),same (weightImagSlot U.weight none)] <;> rfl
    | some k =>
      by_cases onBody : d.symm z ∈ tsupport (U.weight.realField k) ∪ tsupport (U.weight.imagField k)
      · have phaseEq : src.phase k z = obs.phase k (R z) := by
          change (∏ l ∈ (U.label k).support, Complex.exp (Complex.I*((L.phase a l z/L.wavelength a l : ℝ):ℂ))^(U.label k l)) =
            ∏ l ∈ (U.label k).support, Complex.exp (Complex.I*((L.phase b l (R z)/L.wavelength b l : ℝ):ℂ))^(U.label k l)
          exact Finset.prod_congr rfl fun l hl ↦ congrArg (fun t : ℂ ↦ t^(U.label k l)) (material k onBody l hl)
        change demodulatedVelocity (src.phase k z) (weightChartVelocity d (U.weight.realField k) z u)
            (weightChartVelocity d (U.weight.imagField k) z u) = _
        rw [phaseEq,same _,same _] <;> rfl
      · have zeroR := weightChartVelocity_off_support d (U.weight.realField k) z u
          (fun h ↦ onBody (Or.inl h))
        have zeroI := weightChartVelocity_off_support d (U.weight.imagField k) z u
          (fun h ↦ onBody (Or.inr h))
        have goneR := (same (U.weight.realField k)).symm.trans zeroR
        have goneI := (same (U.weight.imagField k)).symm.trans zeroI
        dsimp only [Function.comp_apply] at goneR goneI
        funext c
        simp [R,weightFourierVelocity,weightRealSlot,weightImagSlot,demodulatedVelocity,zeroR,zeroI,goneR,goneI]
  unfold realVelocityCoefficients
  rw [eq]

/-- This is equality of the complete signed coefficient tables, including
both real Fourier quadratures and all coincidences of integer labels.
The observer contributes one Jacobian in each slot. -/
theorem materialGram_chart_transition (U V : Weight) (L : Site) (a b : «ι») (z u v : X)
    (hz : z ∈ (L.chart a).target) (hit : (L.chart a).symm z ∈ (L.chart b).source)
    (phaseU : U.materialAgreement L a b z) (phaseV : V.materialAgreement L a b z) :
    let R := (L.chart b : M → X) ∘ ((L.chart a).symm : X → M)
    physicalGramCoefficients (U.carriers (L.phase a) (L.wavelength a)) (V.carriers (L.phase a) (L.wavelength a))
        (L.chart a) z u v =
      physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b)) (V.carriers (L.phase b) (L.wavelength b))
        (L.chart b) (R z) (fderiv ℝ R z u) (fderiv ℝ R z v) := by
  intro R
  have lu := U.realVelocity_chart_transition L a b z u hz hit phaseU
  have rv := V.realVelocity_chart_transition L a b z v hz hit phaseV
  dsimp only [physicalGramCoefficients,jointLeftVelocity,jointRightVelocity,MixedPhysicalWeight.carriers]
  rw [lu,rv] <;> rfl

/-- At weight two only the primary fields are read. Each following
weight adds precisely the material agreement needed by its Gram terms. -/
theorem MixedPhysicalSite.forcing_chart_transition (L : Site) (U V Z : Weight) (i : Fin 3)
    (a b : «ι») (z u v : X) (hz : z ∈ (L.chart a).target) (hit : (L.chart a).symm z ∈ (L.chart b).source)
    (pU : U.materialAgreement L a b z) (pV : 1 ≤ i.val → V.materialAgreement L a b z)
    (pZ : 2 ≤ i.val → Z.materialAgreement L a b z) :
    let R := (L.chart b : M → X) ∘ ((L.chart a).symm : X → M)
    L.forcing U V Z i a u v z = L.forcing U V Z i b (fderiv ℝ R z u) (fderiv ℝ R z v) (R z) := by
  intro R
  fin_cases i
  · exact congrArg Neg.neg (materialGram_chart_transition U U L a b z u v hz hit pU pU)
  · exact congrArg Neg.neg (congrArg₂ (·+·) (materialGram_chart_transition U V L a b z u v hz hit pU (pV (by decide)))
      (materialGram_chart_transition V U L a b z u v hz hit (pV (by decide)) pU))
  · exact congrArg Neg.neg (congrArg₂ (·+·) (congrArg₂ (·+·)
      (materialGram_chart_transition U Z L a b z u v hz hit pU (pZ (by decide)))
      (materialGram_chart_transition Z U L a b z u v hz hit (pZ (by decide)) pU))
      (materialGram_chart_transition V V L a b z u v hz hit (pV (by decide)) (pV (by decide))))

variable {S F : Type*} {q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- A single construction of the two true incoming rows, in their own
solving chart, suffices for every observation used by the mixed assembly. -/
theorem MixedIntegerWord.reads_all_charts («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site)
    (U V Z : Weight) (i : Fin 3) (mask : X → ℝ) (inside : «D».domain ⊆ (L.chart «D».source).target)
    (build : «D».forcing = quarticFoldedSourceRows j (U.carriers (L.phase «D».source) (L.wavelength «D».source))
      (V.carriers (L.phase «D».source) (L.wavelength «D».source)) (Z.carriers (L.phase «D».source) (L.wavelength «D».source))
      (L.chart «D».source) (L.chart «D».source) «D».label i mask)
    (phU : ∀ b y, y ∈ «D».domain → (L.chart «D».source).symm y ∈ (L.chart b).source → U.materialAgreement L «D».source b y)
    (phV : 1 ≤ i.val → ∀ b y, y ∈ «D».domain → (L.chart «D».source).symm y ∈ (L.chart b).source → V.materialAgreement L «D».source b y)
    (phZ : 2 ≤ i.val → ∀ b y, y ∈ «D».domain → (L.chart «D».source).symm y ∈ (L.chart b).source → Z.materialAgreement L «D».source b y) :
    ∀ b, «D».reads j (L.chart «D».source) (L.chart b) mask (L.forcing U V Z i b) := by
  intro b y hy hit u v
  let e := L.chart «D».source
  let ob := L.chart b
  let R := (ob : M → X) ∘ (e.symm : X → M)
  have target : y ∈ e.target := inside hy
  have identity : ((e : M → X) ∘ (e.symm : X → M)) =ᶠ[𝓝 y] id :=
    (show EqOn ((e : M → X) ∘ (e.symm : X → M)) id e.target from fun z hz ↦ e.right_inv hz).eventuallyEq_of_mem
      (e.open_target.mem_nhds target)
  have jac (x : X) : fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y x = x := by
    rw [identity.fderiv_eq,fderiv_id] <;> rfl
  have compare (u v : X) := L.forcing_chart_transition U V Z i «D».source b y u v target hit (phU b y hy hit)
    (fun need ↦ phV need b y hy hit) (fun need ↦ phZ need b y hy hit)
  have first := «D».reads_of_folded_rows j (U := U) (V := V) (Z := Z) e e (L.phase «D».source) (L.wavelength «D».source)
    i mask build y hy (e.map_target target) u v
  change integerReturnPrincipal j «D».forcing u v y =
    (mask y : ℂ)*(foldedIntegerSource (L.forcing U V Z i «D».source
      (fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y u) (fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y v)
      (e (e.symm y))) «D».label +
      foldedIntegerSource (L.forcing U V Z i «D».source
      (fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y v) (fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y u)
      (e (e.symm y))) «D».label)/2 at first
  simp only [jac,e.right_inv target] at first
  rw [compare u v,compare v u] at first
  exact first

/-- The global character of a material letter need only be prescribed on
the support of a slot carrying it. The condition also allows local angles
to differ by integral periods. -/
theorem MixedPhysicalWeight.materialAgreement_of_character (U : Weight) (L : Site) (char : κ → M → ℂ)
    (realizes : ∀ b k l, l ∈ (U.label k).support → ∀ z ∈ (L.chart b).target,
      (L.chart b).symm z ∈ tsupport (U.weight.realField k) ∪ tsupport (U.weight.imagField k) →
      Complex.exp (Complex.I*((L.phase b l z/L.wavelength b l : ℝ):ℂ)) = char l ((L.chart b).symm z))
    {a b : «ι»} {z : X} (hz : z ∈ (L.chart a).target) (hit : (L.chart a).symm z ∈ (L.chart b).source) :
    U.materialAgreement L a b z := by
  intro k active l hl
  let x := (L.chart a).symm z
  have obs : (L.chart b).symm ((L.chart b) x) = x := (L.chart b).left_inv hit
  have lifted : (L.chart b).symm ((L.chart b) x) ∈ tsupport (U.weight.realField k) ∪ tsupport (U.weight.imagField k) := by
    rw [obs]; exact active
  exact (realizes a k l hl z hz active).trans ((realizes b k l hl _ ((L.chart b).map_source hit) lifted).trans
    (congrArg (char l) obs)).symm

/-- Read global real phases through each actual native chart. The phase
and wavelength of a letter are shared by all descendant word products. -/
def MixedPhysicalSite.withMaterialPhases (L : Site) (phase : κ → M → ℝ) (wavelength : κ → ℝ) : Site :=
  { L with phase := fun b l z ↦ phase l ((L.chart b).symm z), wavelength := fun _ ↦ wavelength }

theorem MixedPhysicalWeight.materialAgreement_of_pullback (U : Weight) (L : Site) (phase : κ → M → ℝ)
    (wavelength : κ → ℝ) {a b : «ι»} {z : X} (hz : z ∈ (L.chart a).target)
    (hit : (L.chart a).symm z ∈ (L.chart b).source) :
    U.materialAgreement (L.withMaterialPhases phase wavelength) a b z := by
  apply U.materialAgreement_of_character (L.withMaterialPhases phase wavelength) (fun l x ↦ Complex.exp (Complex.I*((phase l x/wavelength l : ℝ):ℂ)))
    _ hz hit
  intro b k l hs y hy hp
  rfl

/-- Install a pair of stress duals from the actual lower fields in the
source chart. Only those two functions change, so all other word geometry
and its preselected sampling sets remain available. -/
def MixedIntegerWord.withFoldedSource («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site)
    (U V Z : Weight) (stage : Fin 3) (mask : X → ℝ) : Word :=
  let a := «D».source
  {«D» with forcing := (quarticFoldedSourceRows j (U.carriers (L.phase a) (L.wavelength a))
    (V.carriers (L.phase a) (L.wavelength a)) (Z.carriers (L.phase a) (L.wavelength a))
    (L.chart a) (L.chart a) «D».label stage mask)}

/-- All cross-chart readings used by the mixed solver are now conclusions
of the single source construction on the global material phases. -/
theorem MixedIntegerWord.withFoldedSource_reads («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site)
    (phase : κ → M → ℝ) («λ₀» : κ → ℝ) (U V Z : Weight) (stage : Fin 3) (mask : X → ℝ)
    (inside : «D».domain ⊆ (site.chart «D».source).target) :
    let L := site.withMaterialPhases phase «λ₀»
    let W := «D».withFoldedSource j L U V Z stage mask
    ∀ b, W.reads j (L.chart W.source) (L.chart b) mask (L.forcing U V Z stage b) := by
  intro L W
  exact W.reads_all_charts j L U V Z stage mask inside rfl
    (fun b y hy hit ↦ U.materialAgreement_of_pullback site phase «λ₀» (inside hy) hit)
    (fun _ b y hy hit ↦ V.materialAgreement_of_pullback site phase «λ₀» (inside hy) hit)
    (fun _ b y hy hit ↦ Z.materialAgreement_of_pullback site phase «λ₀» (inside hy) hit)

section NativeSource
variable {J : Type*} [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]

/-- The source chart uses its own Jacobian twice in the abstract folded
construction. On its open target that transition is exactly the identity.
No input transition table is needed to price the newly installed rows. -/
theorem MixedIntegerWord.withFoldedSource_geometry («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (L : Site) (U V Z : Weight) (stage : Fin 3) (R : MixedInverseRates) (N : ℕ)
    (mask : X → ℝ) (P : ℝ) (hw : L.amplitude^«D».exponent ≤ 1)
    (geometry : R.words j β basis «D».blank (L.chart «D».source) L.G L.slope L.amplitude N)
    (a : Option (Fin U.weight.count) → ℝ) (b : Option (Fin V.weight.count) → ℝ) (c : Option (Fin Z.weight.count) → ℝ) :
    let W := «D».withFoldedSource j L U V Z stage mask
    let e := L.chart «D».source
    let ell : {t : ℝ // 0 < t} := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    let ku := U.carriers (L.phase «D».source) (L.wavelength «D».source)
    let kv := V.carriers (L.phase «D».source) (L.wavelength «D».source)
    let kz := Z.carriers (L.phase «D».source) (L.wavelength «D».source)
    let Q := quarticSourcePrice ku kv kz N a b c
    ForcingJet N ell «D».domain «D».samples mask P → (∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0) →
    FullVelocityJetTable (WeightCarrierTable.integer U.weight U.label (L.phase «D».source) (L.wavelength «D».source))
      e N ell «D».domain «D».samples a →
    (1 ≤ stage.val → FullVelocityJetTable (WeightCarrierTable.integer V.weight V.label (L.phase «D».source) (L.wavelength «D».source))
      e N ell «D».domain «D».samples b) →
    (2 ≤ stage.val → FullVelocityJetTable (WeightCarrierTable.integer Z.weight Z.label (L.phase «D».source) (L.wavelength «D».source))
      e N ell «D».domain «D».samples c) →
    2^N*P*(‖integerFeedbackStressRead j‖*(forcingTransitionPrice 1 N*(Q «D».label stage+Q (-«D».label) stage))) ≤ «D».seed →
    R.words j β basis W e L.G L.slope L.amplitude N := by
  intro W e ell ku kv kz Q cutoff off first second third seed
  let T := (e : M → X) ∘ (e.symm : X → M)
  have eq : EqOn T id «D».domain := fun y hy ↦ e.right_inv (geometry.inChart hy)
  have cmap : MapsTo T «D».domain «D».domain := fun y hy ↦ by rw [eq hy]; exact hy
  have image : T '' «D».samples = «D».samples := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [eq (geometry.sample hy)]
      exact hy
    · intro hz
      exact ⟨z,hz,eq (geometry.sample hz)⟩
  have tr (z : X) (hz : z ∈ «D».samples) (k : ℕ) (hk : 1 ≤ k) (_hi : k ≤ N+1) :
      ‖iteratedFDeriv ℝ k T z‖ ≤ (1:ℝ)^k := by
    have germ := eq.eventuallyEq_of_mem (geometry.openDomain.mem_nhds (geometry.sample hz))
    rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds,one_pow]
    rcases eq_or_lt_of_le hk with h | h
    · subst k
      rw [norm_iteratedFDeriv_one,fderiv_id]
      exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)
    · have constant : fderiv ℝ (id : X → X) = fun _ ↦ ContinuousLinearMap.id ℝ X :=
        funext fun _ ↦ fderiv_id
      calc
        _ = ‖iteratedFDeriv ℝ (k-1) (fderiv ℝ (id : X → X)) z‖ := by
          rw [norm_iteratedFDeriv_fderiv,show k-1+1 = k by omega]
        _ = 0 := by rw [constant,iteratedFDeriv_const_of_ne (by omega : k-1 ≠ 0) _,Pi.zero_apply,norm_zero]
        _ ≤ 1 := zero_le_one
  apply R.words_of_folded_tables j β basis W L «D».source U V Z stage N mask «D».domain geometry.openDomain hw
    geometry rfl a b c 1 P zero_le_one cutoff off (contDiffOn_id.congr eq) cmap tr
  · change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) a
    rw [image]; exact first
  · intro h
    change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) b
    rw [image]; exact second h
  · intro h
    change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) c
    rw [image]; exact third h
  · exact seed


/-- The unmodulated forcing inputs at a word's own positive slow width.
They concern the lower fields selected before the present weight. -/
structure MixedWordNativeSource (j : S ≃ₗ[ℝ] SymmetricSquare X) («D» : Word) (L : Site)
    (U V Z : Weight) (i : Fin 3) (N : ℕ) (mask : X → ℝ) where
  first : Option (Fin U.weight.count) → ℝ
  second : Option (Fin V.weight.count) → ℝ
  third : Option (Fin Z.weight.count) → ℝ
  cutoffPrice : ℝ
  bounds :
    let ell : {t : ℝ // 0 < t} :=
      ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    let e := L.chart «D».source
    let φ := L.phase «D».source
    let «λ₀» := L.wavelength «D».source
    let Q := quarticSourcePrice (U.carriers φ «λ₀») (V.carriers φ «λ₀») (Z.carriers φ «λ₀») N first second third
    ForcingJet N ell «D».domain «D».samples mask cutoffPrice ∧
    (∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0) ∧
    FullVelocityJetTable (WeightCarrierTable.integer U.weight U.label φ «λ₀») e N ell «D».domain «D».samples first ∧
    (1 ≤ i.val → FullVelocityJetTable (WeightCarrierTable.integer V.weight V.label φ «λ₀») e N ell «D».domain «D».samples second) ∧
    (2 ≤ i.val → FullVelocityJetTable (WeightCarrierTable.integer Z.weight Z.label φ «λ₀») e N ell «D».domain «D».samples third) ∧
    2^N*cutoffPrice*(‖integerFeedbackStressRead j‖*(forcingTransitionPrice 1 N*(Q «D».label i+Q (-«D».label) i))) ≤ «D».seed

/-- Construct all source and observation fields of one mixed stage from
a finite family of raw geometric cells and the physical material phases.
Each modulus uses the cut and folded sum of both signed characters. -/
def mixedStageInput_of_material_cells {Cut : Type*} [DecidableEq Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : κ → M → ℝ) (wavelength : κ → ℝ)
    (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ) (U V Z : Weight) (i : Fin 3)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wavelength) U)
    (N : ℕ) (cells : Fin N → Word) (cut : Fin N → Cut) (mask : Fin N → X → ℝ)
    (unique : Function.Injective (fun a ↦ (cut a,(cells a).label))) :
    let L := site.withMaterialPhases phase wavelength
    let W := fun a ↦ (cells a).withFoldedSource j L U V Z i (mask a)
    (∀ a, R.words j β basis (cells a).blank (L.chart (cells a).source) L.G L.slope L.amplitude (m+3+depth)) →
    (∀ a, MixedWordNativeSource j (cells a) L U V Z i (m+3+depth) (mask a)) →
    (∀ a, (L.chart (cells a).source).symm '' (cells a).outerBody ⊆ L.window (cells a).source) →
    (∀ a, let w := L.amplitude^(cells a).exponent
      L.δ ≤ w ∧ w ≤ 1 ∧ 0 < (cells a).determinant ∧ L.δ^(1/2:ℝ) ≤ c.determinant*(cells a).determinant ∧
      w/(Real.sqrt w*(cells a).determinant) ≤ c.determinant*L.amplitude^c.gap) →
    let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    3 ≤ c.gap*((depth+1:ℕ):ℝ) → fees.1*((c.determinant:ℝ)*L.amplitude^c.gap) ≤ 1 →
    c.cutLoss+((i.val+2:ℕ):ℝ)*cover.loss+c.seedLoss ≤ 1/40 →
    (∀ a, (cells a).seed ≤ (c.seed:ℝ)*L.amplitude^(-c.seedLoss)*L.δ^(-3*(i.val:ℝ)/2)) →
    (∀ b z, z ∈ L.obs b →
      (((activeIntegerPacketModes L.chart (fun a ↦ (W a).source) (fun a ↦ (W a).body) b z).image cut).card:ℝ) ≤
        (c.cut:ℝ)*L.amplitude^(-c.cutLoss)) →
    ∀ (nMean : ℕ) (P : Fin nMean → QuarticMeanField n M) (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ),
    let «D» := mixedComponentData W j L.chart depth m L.slope L.amplitude fees.1 fees.2 (L.transition m) L.δ meanValue meanError
    (∀ b z, z ∈ L.obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ P).field ∘ ((L.chart b).symm : X → M)) z m L.δ ≤ meanValue b z) →
    FourierMeanErrorBounds (mixedChartSelection L.demand U V Z L.phase L.wavelength i) «D»
      L.chart L.obs L.G L.slope L.δ m Finset.univ P →
    (∀ b z, z ∈ L.obs b → (Real.sqrt L.amplitude)^(i.succ.val+1)*meanValue b z ≤
      c.meanMovement*(L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2))) →
    (∀ b z, z ∈ L.obs b → ∀ k ≤ m,
      (Real.sqrt L.amplitude)^(i.succ.val+1)*meanError b z k ≤ c.meanError*L.amplitude^(2+1/8:ℝ)) →
    MixedStageInput (Cut := Cut) (q := q) j β basis L R c m depth U V Z i cover := by
  intro L W geometry slow inWindow band fees depthGain small reserve seed overlap nMean P meanValue meanError «D» hP hMean hMove hLast
  refine ⟨N,W,cut,unique,mask,?_,?_,inWindow,band,depthGain,small,reserve,seed,overlap,nMean,P,meanValue,meanError,
    hP,hMean,hMove,hLast⟩
  · intro b a
    exact (cells a).withFoldedSource_reads j site phase wavelength U V Z i (mask a) (geometry a).inChart b
  · intro a
    obtain ⟨cutoff,off,first,second,third,paid⟩ := (slow a).bounds
    exact (cells a).withFoldedSource_geometry j β basis L U V Z i R (m+3+depth) (mask a) (slow a).cutoffPrice
      (band a).2.1 (geometry a) (slow a).first (slow a).second (slow a).third cutoff off first second third paid

end NativeSource

#print axioms weightChartVelocity_chart_transition
#print axioms materialGram_chart_transition
#print axioms MixedPhysicalSite.forcing_chart_transition
#print axioms MixedIntegerWord.withFoldedSource_reads
#print axioms MixedIntegerWord.withFoldedSource_geometry
#print axioms mixedStageInput_of_material_cells

end CriticalEmbedding.Convergence
end
