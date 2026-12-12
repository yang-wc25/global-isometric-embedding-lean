import CriticalEmbedding.SignedPencils.P04.CoordinatedColumnSampling
import CriticalEmbedding.SignedPencils.P04.RegisteredColumnSampling
import CriticalEmbedding.SignedPencils.P04.RegisteredSplitColumnBudget
import CriticalEmbedding.SignedPencils.P04.RegisteredFullColumnBudget

/-! # Sampling tolerances before the terminal window is chosen

The original compact signed source is fixed first. Its cells, source
measures, stresses and positive radius are retained while the actual
material window varies. The reference column price and terminal shape
price therefore precede the terminal width. Only the ordinary coupling
radius is chosen after a particular old frame and window are supplied.

The two scale estimates are applied to the complete registered columns.
They do not identify the leading angular jet with the material derivative.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Set Function Filter MeasureTheory Measure Manifold Bundle Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.AffineFundedStall CriticalEmbedding.Coefficients.FundedPrefixInventory
open CriticalEmbedding.Coefficients.MaterialDirection CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.FundedBaseline
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.OldClassification CriticalEmbedding.Incidence.OldRows
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation.FirstJetClass CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.NewBatch09 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers CriticalEmbedding.Stress SignedPencilScratch
open scoped ContDiff Topology BigOperators Classical AtlasParameterInstances Matrix.Norms.Elementwise

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

private local instance prepaidJetEuMapNorm {n q : ℕ} : NormedAddCommGroup (Eu n →L[ℝ] Eu q) := inferInstance
private local instance prepaidJetEuMapSpace {n q : ℕ} : NormedSpace ℝ (Eu n →L[ℝ] Eu q) := inferInstance
private local instance prepaidJetHeldShapeNorm {n q : ℕ} : NormedAddCommGroup (HeldShapeTensor n q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance prepaidJetHeldShapeSpace {n q : ℕ} : NormedSpace ℝ (HeldShapeTensor n q) := inferInstance
private local instance prepaidJetStressMapNorm {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (S →L[ℝ] Eu q) := inferInstance
private local instance prepaidJetStressMapSpace {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedSpace ℝ (S →L[ℝ] Eu q) := inferInstance
private local instance prepaidJetReadOpNorm {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (HeldShapeTensor n q →L[ℝ] S →L[ℝ] Eu q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance prepaidJetChangeNorm {q : ℕ} {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedAddCommGroup ((A →L[ℝ] Eu q) →L[ℝ] A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance prepaidJetDerivativeNorm {n : ℕ} {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedAddCommGroup (Eu n →L[ℝ] A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance prepaidJetDerivativeSpace {n : ℕ} {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedSpace ℝ (Eu n →L[ℝ] A →L[ℝ] B) := inferInstance
private local instance prepaidReconstructionNorm {k q : ℕ} {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedAddCommGroup ((Fin k → Eu q) →L[ℝ] A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The reserve is selected after the actual compact prices and before
either terminal scale. The prices may be zero; no nonempty family is
needed to obtain a positive reserve. -/
theorem registered_two_scale_reserve (C₀ C₁ η : ℝ) (h₀ : 0≤C₀) (h₁ : 0≤C₁) (hη : 0<η) :
    ∃ reserve : ℝ, 0<reserve ∧ ∀ scale pulse : ℝ,
      scale<reserve → scale/pulse<reserve → scale*C₀+(scale/pulse)*C₁<η := by
  let reserve := η/(C₀+C₁+1)
  have hp : 0<C₀+C₁+1 := by positivity
  have hr : 0<reserve := div_pos hη hp
  refine ⟨reserve,hr,?_⟩
  intro scale pulse hs hpulse
  calc
    scale*C₀+(scale/pulse)*C₁ ≤ reserve*C₀+reserve*C₁ :=
      add_le_add (mul_le_mul_of_nonneg_right hs.le h₀) (mul_le_mul_of_nonneg_right hpulse.le h₁)
    _ < reserve*(C₀+C₁+1) := by nlinarith
    _ = η := by dsimp only [reserve]; field_simp [hp.ne']

/-- The inverse of the original named splitting pays the full column
norm. The held and residual prices share one reserve, including a zero
price or an empty primitive index set. -/
theorem registered_split_scale_reserve (B C₀ C₁ C₂ C₃ η : ℝ)
    (hB : 0≤B) (h₀ : 0≤C₀) (h₁ : 0≤C₁) (h₂ : 0≤C₂) (h₃ : 0≤C₃) (hη : 0<η) :
    ∃ reserve : ℝ, 0<reserve ∧ ∀ scale pulse : ℝ, 0≤scale → 0<pulse →
      scale<reserve → scale/pulse<reserve →
      B * max (scale*C₀+(scale/pulse)*C₁) (scale*C₂+(scale/pulse)*C₃)<η := by
  obtain ⟨reserve,hr,buy⟩ := registered_two_scale_reserve
    (B*(C₀+C₂)) (B*(C₁+C₃)) η (mul_nonneg hB (add_nonneg h₀ h₂)) (mul_nonneg hB (add_nonneg h₁ h₃)) hη
  refine ⟨reserve,hr,?_⟩
  intro scale pulse hs hp hsmall hratio
  have hheld : 0≤scale*C₀+(scale/pulse)*C₁ :=
    add_nonneg (mul_nonneg hs h₀) (mul_nonneg (div_nonneg hs hp.le) h₁)
  have hres : 0≤scale*C₂+(scale/pulse)*C₃ :=
    add_nonneg (mul_nonneg hs h₂) (mul_nonneg (div_nonneg hs hp.le) h₃)
  calc
    B * max (scale*C₀+(scale/pulse)*C₁) (scale*C₂+(scale/pulse)*C₃) ≤
        B * ((scale*C₀+(scale/pulse)*C₁)+(scale*C₂+(scale/pulse)*C₃)) :=
      mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right hres) (le_add_of_nonneg_left hheld)) hB
    _ = scale*(B*(C₀+C₂))+(scale/pulse)*(B*(C₁+C₃)) := by ring
    _ < η := buy scale pulse hsmall hratio

private theorem prepaid_terminal_shape_price (A B ρ : ℝ) (hA : 0≤A) (hB : 0≤B) (hρ : 0<ρ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ price : ℝ, price≤δ → A*(B*price+δ)≤ρ/2 := by
  let denominator := (A+1)*(B+1)
  have hp : 0<denominator := mul_pos (by linarith) (by linarith)
  let δ := (ρ/2)/denominator
  have hδ : 0<δ := div_pos (half_pos hρ) hp
  refine ⟨δ,hδ,?_⟩
  intro price hprice
  calc
    A*(B*price+δ) ≤ A*((B+1)*δ) :=
      mul_le_mul_of_nonneg_left (by rw [add_mul,one_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hprice hB) le_rfl) hA
    _ ≤ (A+1)*((B+1)*δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hδ.le)
    _ = ρ/2 := by rw [← mul_assoc]; change denominator*((ρ/2)/denominator)=ρ/2; field_simp [hp.ne']

section ElectedColumns

open CriticalEmbedding.SignedPencils.P03
variable {n q m s v d p : ℕ} {S F Y Z Reg Lab Donor Copy : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [Fintype Lab] [Fintype Donor] [Fintype Copy]

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q m s v d p

/-- Transport the very same priced cells to the primitive value columns. -/
theorem PricedSmoothNativeSignedSamplingCover.registeredDataColumns
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (b : Basis (Fin n) ℝ (Eu n)) (T : Eu q →L[ℝ] F) (K : Set Z)
    (data : Z → Data) (basis : ∀ z, (data z).primal = b) (output : ∀ z, (data z).output = T)
    («D» : Z → Eu n →L[ℝ] S →L[ℝ] F) (τ : ∀ z, ((data z).full j).ker) (sign : Z → ℝ)
    (μ : K → ∀ k, Measure (NativeMarkSource 96 k)) (support : K → ∀ k, Set (NativeMarkSource 96 k))
    (cover : PricedSmoothNativeSignedSamplingCover j metric b K (fun z => (data z).full j) «D» τ sign μ support) :
    PricedSmoothNativeSignedSamplingCover j metric b K
      (fun z => registeredColumnReconstruction b j T (registeredDataColumns (data z))) «D»
      (fun z => registeredDataStress (data z) j b T (basis z) (output z) (τ z)) sign μ support := by
  have transfer (C₀ C₁ : Z → S →L[ℝ] F) (same : C₀ = C₁)
      (τ₀ : ∀ z, (C₀ z).ker) (τ₁ : ∀ z, (C₁ z).ker)
      (stress : ∀ z, (τ₀ z:S) = (τ₁ z:S))
      (h : PricedSmoothNativeSignedSamplingCover j metric b K C₀ «D» τ₀ sign μ support) :
      PricedSmoothNativeSignedSamplingCover j metric b K C₁ «D» τ₁ sign μ support := by
    subst C₁
    have eqstress : τ₀ = τ₁ := funext fun z => Subtype.ext (stress z)
    subst τ₁
    exact h
  exact transfer _ _ (funext fun z => registeredDataColumns_full (data z) j b T (basis z) (output z))
    τ _ (fun _ => rfl) cover

/-- For the named output the jet is recovered from its primitive columns,
so no prior agreement with the spatial derivative is required. -/
theorem PricedSmoothNativeSignedSamplingCover.registeredNamedJets
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (b : Basis (Fin n) ℝ (Eu n)) (K : Set Z)
    (data : Z → RegisteredMaterialGroupData Reg Lab Donor Copy (Eu q) Y n q m s v d p)
    (basis : ∀ z, (data z).primal = b) (output : ∀ z, (data z).output = ContinuousLinearMap.id ℝ (Eu q))
    (jet : Z → Eu n →L[ℝ] S →L[ℝ] Eu q) (τ : ∀ z, ((data z).full j).ker) (sign : Z → ℝ)
    (μ : K → ∀ k, Measure (NativeMarkSource 96 k)) (support : K → ∀ k, Set (NativeMarkSource 96 k))
    (cover : PricedSmoothNativeSignedSamplingCover j metric b K (fun z => (data z).full j) jet τ sign μ support) :
    let T := ContinuousLinearMap.id ℝ (Eu q)
    let L₀ := registeredColumnReconstruction b j T
    PricedSmoothNativeSignedSamplingCover j metric b K
      (fun z => L₀ (CriticalEmbedding.SignedPencils.P04.registeredDataColumns (data z)))
      (fun z => L₀.comp (ContinuousLinearMap.pi (registeredJetPrimitiveColumns b j (jet z))))
      (fun z => registeredDataStress (data z) j b T (basis z) (output z) (τ z)) sign μ support := by
  intro T L₀
  have jets : (fun z => L₀.comp (ContinuousLinearMap.pi (registeredJetPrimitiveColumns b j (jet z)))) = jet :=
    funext fun z => registeredJetPrimitiveColumns_reconstruction b j (jet z)
  rw [jets]
  exact PricedSmoothNativeSignedSamplingCover.registeredDataColumns j metric b T K data basis output jet τ sign μ support cover

end ElectedColumns

variable {n p q v m k d s h : ℕ} {M W N U L R Reg Lab Donor Copy S Site Color F Z : Type*}
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
  [Fintype W] [Fintype N] [Fintype U] [Fintype L] [Fintype R] [Fintype Site]
  [Fintype Lab] [Fintype Donor] [Fintype Copy] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Shape" => S →L[ℝ] F
local notation "Cov" => StrongDual ℝ (Eu n)

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) := Fintype.ofFinite _

private theorem prepaid_jet_component_bounds {E G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup G] {x anchor nominal : E × G} {ρ : ℝ}
    (physical : dist x anchor ≤ ρ/2) (reference : dist anchor nominal ≤ ρ/2) :
    ‖x.1-nominal.1‖ ≤ ρ ∧ ‖x.2-nominal.2‖ ≤ ρ := by
  have bound : dist x nominal ≤ ρ :=
    (dist_triangle x anchor nominal).trans ((add_le_add physical reference).trans_eq (add_halves ρ))
  change max (dist x.1 nominal.1) (dist x.2 nominal.2) ≤ ρ at bound
  simpa only [dist_eq_norm] using (max_le_iff.mp bound)

/-- All finite native cells and all three tolerances are fixed before
the material window, old frame or observation map. A particular window
then receives a positive ordinary coupling radius. Its actual complete
columns and terminal residual enter those same cells, with the same
Haar measure, compact source and physical stress. -/
theorem registered_prepaid_smooth_installed_sampling {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (b : Basis (Fin n) ℝ (Eu n)) (T : Eu q →L[ℝ] F) (K : Set Z) (hK : IsCompact K)
    (a : Z → Fin ((n+1).choose 2) → Eu q) (A₁ : Z → Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (support : K → ∀ d, Set (NativeMarkSource 96 d)) :
    let L₀ := registeredColumnReconstruction b j T
    let nominal := fun z => L₀ (a z)
    let nominalJet := fun z => L₀.comp (ContinuousLinearMap.pi (A₁ z))
    ∀ (τ : ∀ z, (nominal z).ker) (sign : Z → ℝ),
    SmoothNativeSignedSamplingCover j metric b K nominal nominalJet τ sign μ support →
    ∃ l : K → StrongDual ℝ Cov, ∃ seed : ∀ x : K, NativeCubicCenter 96 j metric b (nominal x) (nominalJet x)
      (l x).ker (l x).ker (Fin 96),
    (∀ x : K, (seed x).stress = τ x ∧ (seed x).sign = sign x) ∧
    ∃ centers : Finset K, ∃ c : (i : centers) → NativeMarkedCell 96 Z (l i.val).ker (Eu n) S F (Fin n),
    ∃ O : centers → Set K, ∃ ρ ηcol δ : ℝ, 0<ρ ∧ 0<ηcol ∧ 0<δ ∧
      (∀ z : K, ∃ i, z∈O i) ∧
      (∀ i, IsOpen (O i) ∧ i.val∈O i ∧ ρ≤(c i).scale ∧ 0<(c i).constant ∧ IsOpen (c i).guard ∧ (c i).smoothOnGuard) ∧
      (∀ B C₀ C₁ C₂ C₃ : ℝ, 0≤B → 0≤C₀ → 0≤C₁ → 0≤C₂ → 0≤C₃ →
        ∃ reserve : ℝ, 0<reserve ∧ ∀ scale pulse : ℝ, 0≤scale → 0<pulse →
          scale<reserve → scale/pulse<reserve → B*max (scale*C₀+(scale/pulse)*C₁) (scale*C₂+(scale/pulse)*C₃)<ηcol) ∧
      ∀ (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f ≃ Fin m)
        (base : Recipe M m k) (slots : Fin m ↪ Fin s) (ord : Fin v ≃ PhysicalRegisterNames n W)
        (numbers : PhysicalNumericWeights n U L R) (input : PhysicalRegister.RawNames n W L R U ↪ N)
        (A : FiniteJetAtlas IM M) (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ),
      (∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ a)) →
      ∀ (t : Fin h → ℝ) (mark : PhysicalRegister.Mark n s pos W)
        (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
        (e : OpenPartialHomeomorph M (Eu n)), e∈IsManifold.maximalAtlas IM ∞ M →
      ∀ (color : Site → Color) (target : Site → Fin s) (assign : Fin 2 → Quints n → Option Color)
        (η : Site → M → ℝ), (∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (η a)) →
      ∀ atMark : Z → Eu n, ContinuousOn atMark K →
        MapsTo (w.point ∘ atMark) K e.target → MapsTo atMark K w.observations →
      let field := affineGlobalField A f₀ (params t)
      let baseline := fundedBaselineFields ord numbers input field mark banks
      let layout := fullPositionMeasuringLayout mark.name color target assign
      let frame := fun ε => frameFromOrdinaryRecipe f rows (namedCoupledOrdinaryRecipe base slots layout η baseline ε) e
      let P := fullRegisteredChartSample ord numbers input field b e.symm
      let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
      let columns := registeredMaterialColumn w f rows slots b P first
      let actual := fun ε y => T.comp (terminalPhysicalShape j w (frame ε) y)
      ∃ r : ℝ, 0<r ∧ ∀ i, ∀ z∈O i, ∀ «D» : Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q,
        (∀ h, HasFDerivAt (fun y => columns y h) («D» h) (atMark z)) →
        (∀ h, ‖columns (atMark z) h-a z h‖≤ηcol) → (∀ h, ‖«D» h-A₁ z h‖≤ηcol) →
        ∀ ε : ℝ, |ε|≤r → ∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
        ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1≤J → ∀ price : ℝ,
        JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price≤δ →
        let y := atMark z
        let point := ((z:Z),(actual ε y,fderiv ℝ (actual ε) y))
        ∀ σ : (actual ε y).ker, ‖(σ:S)-(τ z:S)‖≤ρ → ∀ sign' : ℝ, |sign'-sign z|≤ρ →
          (c i).works j metric b (seed i.val) (μ i.val (c i).d) (support i.val (c i).d) point ∧
            ∀ scale : ℝ, 0≤scale → scale≤ρ → ∀ u∈support i.val (c i).d,
              ρ<(c i).sampledStress j (seed i.val).chart point (σ:S) sign' scale u := by
  intro L₀ nominal nominalJet τ sign cover
  obtain ⟨l,seed,hseed,centers,c,O,ρ,hρ,hcover,hcell⟩ := cover
  obtain ⟨ηcol,hηcol,hcolumn⟩ := registered_column_half_tolerance ‖L₀‖ ρ (norm_nonneg L₀) hρ
  obtain ⟨δ,hδ,hprice⟩ := prepaid_terminal_shape_price
    ‖terminalTargetChange (S:=S) T‖ ‖terminalTensorStressRead (q:=q) j‖ ρ
    (norm_nonneg _) (norm_nonneg _) hρ
  refine ⟨l,seed,hseed,centers,c,O,ρ,ηcol,δ,hρ,hηcol,hδ,hcover,?_,?_,?_⟩
  · intro i
    obtain ⟨ho,hi,hs,hc,hg,hm,_⟩ := hcell i
    exact ⟨ho,hi,hs,hc,hg,hm⟩
  · intro B C₀ C₁ C₂ C₃ hB h₀ h₁ h₂ h₃
    exact registered_split_scale_reserve B C₀ C₁ C₂ C₃ ηcol hB h₀ h₁ h₂ h₃ hηcol
  · intro w f rows base slots ord numbers input A params f₀ hf₀ t mark banks e chart
      color target assign η smoothEta atMark hpos chartMarks observed
      field baseline layout frame P first columns actual
    have inChart : MapsTo w.point (atMark '' K) e.target := by
      rintro _ ⟨z,hz,rfl⟩
      exact chartMarks hz
    obtain ⟨r,hr,hreal⟩ := registered_projected_reference_uniform j w f rows base slots ord numbers input A params f₀ hf₀ t
      mark banks b e chart color target assign η smoothEta (atMark '' K) (hK.image_of_continuousOn hpos)
      inChart δ hδ T
    refine ⟨r,hr,?_⟩
    intro i z hz «D» diff values derivatives ε hε J Ω₀ Ω₁ initial history hist hJ price
      hresidual small y point σ hσ sign' hsign
    let anchor := fun x => T.comp (registeredReferenceShape j w f rows slots b P first x)
    have hgap : dist (physicalShapeJetAt anchor y) (nominal z,nominalJet z)≤ρ/2 :=
      (registeredReferenceShape_column_jet_error j w f rows slots b P first y T «D» diff
        (a z) (A₁ z) ηcol hηcol.le values derivatives).trans hcolumn
    have hy : y∈atMark '' K := ⟨(z:Z),z.property,rfl⟩
    have physical := hreal y hy ε hε J Ω₀ Ω₁ initial history hist hJ price hresidual (observed z.property)
    have hphysical : dist (physicalShapeJetAt (actual ε) y) (physicalShapeJetAt anchor y)≤ρ/2 :=
      physical.trans (hprice price small)
    obtain ⟨hvalue,hjet⟩ := prepaid_jet_component_bounds hphysical hgap
    obtain ⟨_,_,_,_,_,_,useCell⟩ := hcell i
    exact useCell z hz (z:Z) (by simpa only [dist_self] using hρ.le)
      (actual ε y) hvalue (fderiv ℝ (actual ε) y) hjet (σ:S) hσ sign' hsign

/-- The registered material jet enters the elected priced cell. Its positive section
price is fixed before the material window and controls the canonical inverse on the
entire radial sampling tube of that same cell. -/
theorem registered_prepaid_smooth_installed_sampling_with_radial_section_bound {pos : 0<n}
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (b : Basis (Fin n) ℝ (Eu n)) (T : Eu q →L[ℝ] F) (K : Set Z) (hK : IsCompact K)
    (a : Z → Fin ((n+1).choose 2) → Eu q) (A₁ : Z → Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q)
    (μ : K → ∀ d, Measure (NativeMarkSource 96 d)) (support : K → ∀ d, Set (NativeMarkSource 96 d)) :
    let L₀ := registeredColumnReconstruction b j T
    let nominal := fun z => L₀ (a z)
    let nominalJet := fun z => L₀.comp (ContinuousLinearMap.pi (A₁ z))
    ∀ (τ : ∀ z, (nominal z).ker) (sign : Z → ℝ),
    PricedSmoothNativeSignedSamplingCover j metric b K nominal nominalJet τ sign μ support →
    ∃ l : K → StrongDual ℝ Cov, ∃ seed : ∀ x : K, NativeCubicCenter 96 j metric b (nominal x) (nominalJet x)
      (l x).ker (l x).ker (Fin 96),
    (∀ x : K, (seed x).stress = τ x ∧ (seed x).sign = sign x) ∧
    ∃ centers : Finset K, ∃ c : (i : centers) → NativeMarkedCell 96 Z (l i.val).ker (Eu n) S F (Fin n),
    ∃ O : centers → Set K, ∃ ρ sectionPrice ηcol δ : ℝ, 0<ρ ∧ 0<sectionPrice ∧ 0<ηcol ∧ 0<δ ∧
      (∀ z : K, ∃ i, z∈O i) ∧
      (∀ i, IsOpen (O i) ∧ i.val∈O i ∧ ρ≤(c i).scale ∧ 0<(c i).constant ∧ IsOpen (c i).guard ∧ (c i).smoothOnGuard) ∧
      (∀ B C₀ C₁ C₂ C₃ : ℝ, 0≤B → 0≤C₀ → 0≤C₁ → 0≤C₂ → 0≤C₃ →
        ∃ reserve : ℝ, 0<reserve ∧ ∀ scale pulse : ℝ, 0≤scale → 0<pulse →
          scale<reserve → scale/pulse<reserve → B*max (scale*C₀+(scale/pulse)*C₁) (scale*C₂+(scale/pulse)*C₃)<ηcol) ∧
      ∀ (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (rows : OrdinaryFramePosition f ≃ Fin m)
        (base : Recipe M m k) (slots : Fin m ↪ Fin s) (ord : Fin v ≃ PhysicalRegisterNames n W)
        (numbers : PhysicalNumericWeights n U L R) (input : PhysicalRegister.RawNames n W L R U ↪ N)
        (A : FiniteJetAtlas IM M) (params : (Fin h → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ),
      (∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ a)) →
      ∀ (t : Fin h → ℝ) (mark : PhysicalRegister.Mark n s pos W)
        (banks : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
        (e : OpenPartialHomeomorph M (Eu n)), e∈IsManifold.maximalAtlas IM ∞ M →
      ∀ (color : Site → Color) (target : Site → Fin s) (assign : Fin 2 → Quints n → Option Color)
        (η : Site → M → ℝ), (∀ a, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (η a)) →
      ∀ atMark : Z → Eu n, ContinuousOn atMark K →
        MapsTo (w.point ∘ atMark) K e.target → MapsTo atMark K w.observations →
      let field := affineGlobalField A f₀ (params t)
      let baseline := fundedBaselineFields ord numbers input field mark banks
      let layout := fullPositionMeasuringLayout mark.name color target assign
      let frame := fun ε => frameFromOrdinaryRecipe f rows (namedCoupledOrdinaryRecipe base slots layout η baseline ε) e
      let P := fullRegisteredChartSample ord numbers input field b e.symm
      let first := completeFundedFirst banks mark.enabled mark.shift mark.name (physicalColumnOrder ord)
      let columns := registeredMaterialColumn w f rows slots b P first
      let actual := fun ε y => T.comp (terminalPhysicalShape j w (frame ε) y)
      ∃ r : ℝ, 0<r ∧ ∀ i, ∀ z∈O i, ∀ «D» : Fin ((n+1).choose 2) → Eu n →L[ℝ] Eu q,
        (∀ h, HasFDerivAt (fun y => columns y h) («D» h) (atMark z)) →
        (∀ h, ‖columns (atMark z) h-a z h‖≤ηcol) → (∀ h, ‖«D» h-A₁ z h‖≤ηcol) →
        ∀ ε : ℝ, |ε|≤r → ∀ (J : ℕ) (Ω₀ Ω₁ : Set (Eu n)) (initial : MainPacket.Event Lab d → ℝ) (history : ShapePrices),
        ShapeInputs J Ω₀ Ω₁ initial history w (frame ε) → 1≤J → ∀ price : ℝ,
        JetBudget J nativeScale w.domain w.observations (shapeResidual w (frame ε)) price → price≤δ →
        let y := atMark z
        let point := ((z:Z),(actual ε y,fderiv ℝ (actual ε) y))
        (c i).works j metric b (seed i.val) (μ i.val (c i).d) (support i.val (c i).d) point ∧
          (∀ σ : (actual ε y).ker, ‖(σ:S)-(τ z:S)‖≤ρ → ∀ sign' : ℝ, |sign'-sign z|≤ρ →
            ∀ scale : ℝ, 0≤scale → scale≤ρ → ∀ u∈support i.val (c i).d,
              ρ<(c i).sampledStress j (seed i.val).chart point (σ:S) sign' scale u) ∧
          Function.Surjective (actual ε y) ∧
          ∀ scale ∈ Icc (0 : ℝ) (c i).scale, ∀ u ∈ support i.val (c i).d,
            ∀ radius : ℝ, 1 ≤ radius →
              ContinuousLinearMap.opNorm (E := StrongDual ℝ (actual ε y).ker) (F := Cov)
                (σ₁₂ := RingHom.id ℝ)
                (mixedStressRangeSection j (actual ε y)
                  (radius • (seed i.val).chart (1,(c i).angle (point,(c i).sectionPoint point + scale • u)))) ≤
                  radius⁻¹ * sectionPrice := by
  intro L₀ nominal nominalJet τ sign cover
  obtain ⟨l,seed,hseed,centers,c,O,ρ,sectionPrice,hρ,hsectionPrice,hcover,hcell⟩ := cover
  obtain ⟨ηcol,hηcol,hcolumn⟩ := registered_column_half_tolerance ‖L₀‖ ρ (norm_nonneg L₀) hρ
  obtain ⟨δ,hδ,hprice⟩ := prepaid_terminal_shape_price
    ‖terminalTargetChange (S:=S) T‖ ‖terminalTensorStressRead (q:=q) j‖ ρ
    (norm_nonneg _) (norm_nonneg _) hρ
  refine ⟨l,seed,hseed,centers,c,O,ρ,sectionPrice,ηcol,δ,hρ,hsectionPrice,hηcol,hδ,hcover,?_,?_,?_⟩
  · intro i
    obtain ⟨ho,hi,hs,hc,hg,hm,_⟩ := hcell i
    exact ⟨ho,hi,hs,hc,hg,hm⟩
  · intro B C₀ C₁ C₂ C₃ hB h₀ h₁ h₂ h₃
    exact registered_split_scale_reserve B C₀ C₁ C₂ C₃ ηcol hB h₀ h₁ h₂ h₃ hηcol
  · intro w f rows base slots ord numbers input A params f₀ hf₀ t mark banks e chart
      color target assign η smoothEta atMark hpos chartMarks observed
      field baseline layout frame P first columns actual
    have inChart : MapsTo w.point (atMark '' K) e.target := by
      rintro _ ⟨z,hz,rfl⟩
      exact chartMarks hz
    obtain ⟨r,hr,hreal⟩ := registered_projected_reference_uniform j w f rows base slots ord numbers input A params f₀ hf₀ t
      mark banks b e chart color target assign η smoothEta (atMark '' K) (hK.image_of_continuousOn hpos)
      inChart δ hδ T
    refine ⟨r,hr,?_⟩
    intro i z hz «D» diff values derivatives ε hε J Ω₀ Ω₁ initial history hist hJ price
      hresidual small y point
    let anchor := fun x => T.comp (registeredReferenceShape j w f rows slots b P first x)
    have hgap : dist (physicalShapeJetAt anchor y) (nominal z,nominalJet z)≤ρ/2 :=
      (registeredReferenceShape_column_jet_error j w f rows slots b P first y T «D» diff
        (a z) (A₁ z) ηcol hηcol.le values derivatives).trans hcolumn
    have hy : y∈atMark '' K := ⟨(z:Z),z.property,rfl⟩
    have physical := hreal y hy ε hε J Ω₀ Ω₁ initial history hist hJ price hresidual (observed z.property)
    have hphysical : dist (physicalShapeJetAt (actual ε) y) (physicalShapeJetAt anchor y)≤ρ/2 :=
      physical.trans (hprice price small)
    obtain ⟨hvalue,hjet⟩ := prepaid_jet_component_bounds hphysical hgap
    obtain ⟨_,_,_,_,_,_,useCell⟩ := hcell i
    have raw := useCell z hz (z:Z) (by simpa only [dist_self] using hρ.le)
      (actual ε y) hvalue (fderiv ℝ (actual ε) y) hjet
    obtain ⟨works,_,onto,radial⟩ := raw (τ z:S) (by simpa using hρ.le) (sign z) (by simpa using hρ.le)
    exact ⟨works,fun σ hσ sign' hsign => (raw (σ:S) hσ sign' hsign).2.1,onto,radial⟩

section NamedColumns

variable {rest t : ℕ}

/-- Consume the original held and residual prices at a tolerance that
has already been chosen by the signed source. Both parts retain their
earlier-pulse derivative term. The same reserve works for every later
window, its entire primitive table and every material observation. -/
theorem registered_named_columns_prepaid_budget
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest))
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1))
    (C₀ C₁ C₂ C₃ ηcol : ℝ) (h₀ : 0≤C₀) (h₁ : 0≤C₁) (h₂ : 0≤C₂) (h₃ : 0≤C₃) (hηcol : 0<ηcol) :
    let back := (registeredNamedOutputSplit (registeredFundedOrder names order)).toContinuousLinearEquiv.symm.toContinuousLinearMap
    ∃ reserve : ℝ, 0<reserve ∧
    ∀ (w : Window Reg Lab Donor Copy n d d) (f : OldFrame n d q)
      (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
      (b : Basis (Fin n) ℝ (Eu n)) (P : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ)
      (pulse : ℝ), 0<pulse → (w.scale:ℝ)<reserve → (w.scale:ℝ)/pulse<reserve →
    let data := registeredNamedGroupData names order w f rows slots b P first
    let column := registeredMaterialColumn w f rows slots b P first
    ∀ (y : Eu n) (h : Fin ((n+1).choose 2))
      (H : Eu n →L[ℝ] (Fin (verticalSlotCount n) → ℝ)) (V : Eu n →L[ℝ] Eu rest),
    let held := fun z => (data z).held (Pi.single h 1)
    let residual := fun z => P03.registeredPrimitiveResidual (data z) h
    DifferentiableAt ℝ held y → DifferentiableAt ℝ residual y →
    ‖fderiv ℝ held y-H‖≤(w.scale:ℝ)*C₀+((w.scale:ℝ)/pulse)*C₁ →
    ‖fderiv ℝ residual y-V‖≤(w.scale:ℝ)*C₂+((w.scale:ℝ)/pulse)*C₃ →
    HasFDerivAt (fun z => column z h) (fderiv ℝ (fun z => column z h) y) y ∧
      column y h=back (held y,residual y) ∧
      ‖fderiv ℝ (fun z => column z h) y-back.comp (H.prod V)‖<ηcol := by
  intro back
  obtain ⟨reserve,hr,buy⟩ := registered_split_scale_reserve
    ‖back‖ C₀ C₁ C₂ C₃ ηcol (norm_nonneg _) h₀ h₁ h₂ h₃ hηcol
  refine ⟨reserve,hr,?_⟩
  intro w f rows slots b P first pulse hp hsmall hratio data column y h H V held residual hh hv ph pv
  obtain ⟨diff,value,price⟩ := registered_named_full_column_budget names order w f rows slots b P first y h H V
    ((w.scale:ℝ)*C₀+((w.scale:ℝ)/pulse)*C₁) ((w.scale:ℝ)*C₂+((w.scale:ℝ)/pulse)*C₃) hh hv ph pv
  exact ⟨diff,value,price.trans_lt (buy (w.scale:ℝ) pulse w.scale.property.le hp hsmall hratio)⟩

/-- One reserve buys a simultaneous derivative table for the installation
consumer. All observations use the same two scale tests. -/
theorem registered_named_prepaid_column_table
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest))
    (order : Fin (verticalSlotCount n) ≃ Fin (m+1))
    (C₀ C₁ C₂ C₃ ηcol : ℝ) (h₀ : 0≤C₀) (h₁ : 0≤C₁) (h₂ : 0≤C₂) (h₃ : 0≤C₃) (hηcol : 0<ηcol) :
    let back := (registeredNamedOutputSplit (registeredFundedOrder names order)).toContinuousLinearEquiv.symm.toContinuousLinearMap
    ∃ reserve : ℝ, 0<reserve ∧
    ∀ (w : Window Reg Lab Donor Copy n d d) (f : OldFrame n d q)
      (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s)
      (b : Basis (Fin n) ℝ (Eu n)) (P : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ)
      (pulse : ℝ), 0<pulse → (w.scale:ℝ)<reserve → (w.scale:ℝ)/pulse<reserve →
    let data := registeredNamedGroupData names order w f rows slots b P first
    let column := registeredMaterialColumn w f rows slots b P first
    ∀ (y : Eu n) (H : Fin (Nat.choose (n+1) 2) → Eu n →L[ℝ] (Fin (verticalSlotCount n) → ℝ))
      (V : Fin (Nat.choose (n+1) 2) → Eu n →L[ℝ] Eu rest),
    let held := fun h z => (data z).held (Pi.single h 1)
    let residual := fun h z => P03.registeredPrimitiveResidual (data z) h
    (∀ h, DifferentiableAt ℝ (held h) y) → (∀ h, DifferentiableAt ℝ (residual h) y) →
    (∀ h, ‖fderiv ℝ (held h) y-H h‖≤(w.scale:ℝ)*C₀+((w.scale:ℝ)/pulse)*C₁) →
    (∀ h, ‖fderiv ℝ (residual h) y-V h‖≤(w.scale:ℝ)*C₂+((w.scale:ℝ)/pulse)*C₃) →
    ∃ deriv : Fin (Nat.choose (n+1) 2) → Eu n →L[ℝ] Eu q,
      (∀ h, HasFDerivAt (fun z => column z h) (deriv h) y) ∧
      (∀ h, column y h = back (held h y,residual h y)) ∧
      (∀ h, ‖deriv h - back.comp ((H h).prod (V h))‖ ≤ ηcol) := by
  intro back
  obtain ⟨reserve,hr,buy⟩ := registered_named_columns_prepaid_budget
    (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy) (d := d) (s := s) (t := t)
    names order C₀ C₁ C₂ C₃ ηcol h₀ h₁ h₂ h₃ hηcol
  refine ⟨reserve,hr,?_⟩
  intro w f rows slots b P first pulse hp hsmall hratio data column y H V held residual hh hv ph pv
  have ready (i : Fin (Nat.choose (n+1) 2)) := buy w f rows slots b P first pulse hp hsmall hratio
    y i (H i) (V i) (hh i) (hv i) (ph i) (pv i)
  exact ⟨fun i => fderiv ℝ (fun z => column z i) y,fun i => (ready i).1,
    fun i => (ready i).2.1,fun i => (ready i).2.2.le⟩

end NamedColumns

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_two_scale_reserve
#print axioms CriticalEmbedding.SignedPencils.P04.registered_split_scale_reserve
#print axioms CriticalEmbedding.SignedPencils.P04.registered_prepaid_smooth_installed_sampling
#print axioms CriticalEmbedding.SignedPencils.P04.registered_prepaid_smooth_installed_sampling_with_radial_section_bound
#print axioms CriticalEmbedding.SignedPencils.P04.registered_named_columns_prepaid_budget
#print axioms CriticalEmbedding.SignedPencils.P04.PricedSmoothNativeSignedSamplingCover.registeredDataColumns
#print axioms CriticalEmbedding.SignedPencils.P04.PricedSmoothNativeSignedSamplingCover.registeredNamedJets
#print axioms CriticalEmbedding.SignedPencils.P04.registered_named_prepaid_column_table
