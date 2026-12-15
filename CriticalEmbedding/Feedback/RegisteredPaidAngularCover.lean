import CriticalEmbedding.Feedback.RegisteredAngularIntegralTolerance
import CriticalEmbedding.Feedback.RegisteredPhysicalColumnTolerance
import CriticalEmbedding.Feedback.RegisteredCenterMargin
import CriticalEmbedding.Feedback.FreshRadialKernelRoom

/-! A single angular ticket pays the entire attached room, not a different
ball around each observed site. The old directional support need be supplied
only at the owner center. The two right covectors and the actual Gaussian
mass stay on the same tagged Haar support throughout. -/
noncomputable section
open Set Function Metric Filter Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace ENNReal NNReal
namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing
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

theorem measured_template_center
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {s r m count : ℕ} (positive : 0 < s)
    (slots : Fin m ≃ Fin s) (size : m ≤ count)
    (H : Fin s → StrongDual ℝ S)
    (read : StrongDual ℝ S →L[ℝ] CriticalEmbedding.E r)
    (B γ : ℝ) :
    let raw₀ := fun _ : Fin m ↦ ((fun j ↦ H (slots j)),read,(1:ℝ),(1:ℝ))
    ‖raw₀‖ ≤ B →
    (∀ i : Fin m, ∀ u : CriticalEmbedding.E r, ‖u‖ = 1 →
      let p := raw₀ i
      ∃ j, γ ≤ inner ℝ (p.2.1 (p.1 j)) u) →
    s ≤ count ∧ ‖read‖ ≤ B ∧ (∀ a, ‖H a‖ ≤ B) ∧
      (∀ u : CriticalEmbedding.E r, ‖u‖ = 1 → ∃ a, γ ≤ inner ℝ (read (H a)) u) := by
  intro raw₀ normed margin
  let i := slots.symm ⟨0,positive⟩
  have card := Fintype.card_congr slots
  rw [Fintype.card_fin,Fintype.card_fin] at card
  have whole := (norm_le_pi_norm raw₀ i).trans normed
  refine ⟨card.symm.le.trans size,(norm_fst_le (raw₀ i).2).trans ((norm_snd_le (raw₀ i)).trans whole),?_,?_⟩
  · intro a
    obtain ⟨j,rfl⟩ := slots.surjective a
    exact (norm_le_pi_norm (fun j ↦ H (slots j)) j).trans ((norm_fst_le (raw₀ i)).trans whole)
  · intro u hu
    obtain ⟨j,hit⟩ := margin i u hu
    exact ⟨slots j,hit⟩

/-- Retain the frame used for the positive sheet, not a separately chosen
kernel trivialization with the same center. All integrals use the original
restricted product law, including the sheet density. -/
theorem registered_paid_angular_cover_with_chart
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (hmet : ∀ q:S, q ≠ 0 → 0 < met q q)
    (fee bound volumeFee B γ : ℝ) (vol : 0 < volumeFee) (budget : 0 ≤ B)
    (margin : 0 < γ) (count : ℕ) :
    let γ₀ := γ/(1+B*‖met.toContinuousLinearMap‖)
    ∃ K > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ 1 ∧
    ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
      {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M X} {σ : ℝ}
      (R N : NormalMeanChart S k F e σ) (y : R.domain)
      {basis : Module.Basis (Fin n) ℝ X}
      (stress : R.stress = tensor) (same : N.stress = R.stress)
      (ground : ∀ z ∈ R.domain, N.groundVector z = R.groundVector z)
      (fixed : ∀ z ∈ R.domain, R.metric z = met)
      (right : ∀ z ∈ R.domain, ∃ A : E k →L[ℝ] S,
        (R.row z).comp A = ContinuousLinearMap.id ℝ (E k) ∧ ‖A‖ ≤ bound)
      {s c m : ℕ} (positive : 0 < s) (slots : Fin m ≃ Fin s) (size : m ≤ count)
      {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [MeasurableSpace P] [BorelSpace P] {body : Set P}
      (θ₀ : body) (compact : IsCompact body) (μ : Measure P) [μ.IsAddHaarMeasure]
      (density : Fin s → ℝ≥0)
      {W : Fin s → Type} [∀ a,NormedAddCommGroup (W a)] [∀ a,NormedSpace ℝ (W a)]
      [∀ a,FiniteDimensional ℝ (W a)] [∀ a,MeasurableSpace (W a)] [∀ a,BorelSpace (W a)]
      {ξ : ∀ a, X × W a → StrongDual ℝ X} {anchor : ∀ a, X × W a}
      (field : ∀ a, NativeAngularField (Z:=W a) N basis (fderiv ℝ N.row) (ξ a) (anchor a))
      (shift : ∀ a, X → W a) (read : ∀ a, P →L[ℝ] W a) (ρ : ℝ)
      (reg : ∀ a, ContDiffOn ℝ ∞ (shift a) R.domain)
      (inside : ∀ a, ∀ z ∈ R.domain, ∀ θ : body,
        (z,shift a z + ρ • read a θ.val) ∈ (field a).guard)
      {W₀ : Fin s → Type} [∀ a,NormedAddCommGroup (W₀ a)] [∀ a,NormedSpace ℝ (W₀ a)]
      [∀ a,FiniteDimensional ℝ (W₀ a)] [∀ a,MeasurableSpace (W₀ a)] [∀ a,BorelSpace (W₀ a)]
      {ξ₀ : ∀ a, X × W₀ a → StrongDual ℝ X} {anchor₀ : ∀ a, X × W₀ a}
      (field₀ : ∀ a, NativeAngularField (Z:=W₀ a) N basis (fderiv ℝ N.row) (ξ₀ a) (anchor₀ a))
      (shift₀ : ∀ a, X → W₀ a) (read₀ : ∀ a, P →L[ℝ] W₀ a)
      (reg₀ : ∀ a, ContDiffOn ℝ ∞ (shift₀ a) R.domain)
      (inside₀ : ∀ a, ∀ z ∈ R.domain, ∀ θ : body,
        (z,shift₀ a z + ρ • read₀ a θ.val) ∈ (field₀ a).guard)
      (balanced : ∀ a, ∀ z ∈ R.domain, ∀ θ : body,
        N.primaryIntegrand z (registeredAngularMark N N (field a) (shift a) (read a) ρ z θ) =
        N.primaryIntegrand z (registeredAngularMark N N (field₀ a) (shift₀ a) (read₀ a) ρ z θ))
      (hy : y.val ∈ N.domain) (kernel : (R.row y.val).ker = (N.row y.val).ker)
      (old : KernelAtlasChart N.row (N.row y.val).ker y.val) (oldAt : y.val ∈ old.domain)
      (reader : (N.row y.val).ker ≃L[ℝ] E c),
    let laws := fun a => (compactMaterialHaar body μ).withDensity (fun _ => (density a : ℝ≥0∞))
    let mark : X → Fin s → body → MeanAngularMark n :=
      fun z a => registeredAngularMark R N (field a) (shift a) (read a) ρ z
    let slot : Fin s → X → body → Slot :=
      fun a => registeredAngularSlot R N (field₀ a) (shift₀ a) (read₀ a) ρ
    let H := fun a => R.primaryColumn y.val (laws a) (mark y.val a)
    (∀ a, (laws a).real univ ≤ volumeFee) →
    (∀ a z, z ∈ R.domain → ∀ θ, ‖slot a z θ‖ ≤ fee) →
    (∀ a z, z ∈ R.domain → ∀ θ, ‖slot a z θ - slot a y.val θ‖ ≤ δ) →
    let raw₀ := fun _ : Fin m ↦ ((fun j ↦ H (slots j)), nativeMeanGraphRead N old reader y.val,(1:ℝ),(1:ℝ))
    ‖raw₀‖ ≤ B →
    (∀ i : Fin m, ∀ u : E c, ‖u‖ = 1 → let p := raw₀ i
      ∃ j, γ ≤ inner ℝ (p.2.1 (p.1 j)) u) →
    (∀ (z : R.domain) a, Integrable (fun θ => R.primaryIntegrand z.val (mark z.val a θ)) (laws a)) ∧
    (∃ chart : KernelAtlasChart R.row (R.row y.val).ker y.val,
       chart.coordinates = (R.row y.val).ker.orthogonalProjectionOnto ∧
       ∃ domain : R.domain ⊆ chart.domain,
       let frame := (stdOrthonormalBasis ℝ (R.row y.val).ker).repr
       let coords := fun z : R.domain =>
         (chart.fiberEquiv z.val (domain z.property)).symm.trans frame.toContinuousLinearEquiv
       let vector := fun (z : R.domain) a =>
         coords z (R.projectMean z.val z.property (R.primaryColumn z.val (laws a) (mark z.val a)))
       (∀ a, ‖vector y a‖ ≤ K) ∧
       (∀ u, ‖u‖ = 1 → ∃ a, γ₀ ≤ inner ℝ (vector y a) u) ∧
       (∀ z a, ‖vector z a - vector y a‖ ≤ γ₀/2)) ∧
    0 < registeredMaterialFloor K γ₀ count ∧
    (∀ a, ContDiffOn ℝ ∞ (fun z => R.primaryColumn z (laws a) (mark z a)) R.domain) ∧
    ∃ (A : (z : R.domain) → PhysicalMeanCover R z.val z.property body)
      (labels : ∀ z : R.domain, Fin s ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count)),
      (∀ z a, ((A z).menu (labels z a).1).law (labels z a).2 = laws a) ∧
      (∀ (z : R.domain) a (θ : body),
        let pt := (z.val,shift a z.val + ρ • read a θ.val)
        let β := (field a).right pt
        ((A z).menu (labels z a).1).mark (labels z a).2 θ =
          R.complexColumnMark z.val (ξ a pt) (β 0) (β 1)
            (nativeGaussianMass (markHessianForm ((field a).hessian pt)
              (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))) ∧
      (∀ z b, (A z).mask b = 1 ∧ (A z).guard b = 1) ∧
      (∀ z b, (A z).mask b ≠ 0 → (A z).guard b = 1) ∧
      (∀ z b, ((A z).guard b)^2 ≤ 1) ∧
      (∀ z b j, ((A z).menu b).positiveWeight j ∈
        Icc (registeredMaterialFloor K γ₀ count) (count:ℝ)) ∧
      ∀ (z : R.domain) (grade : ℕ) (C : ℝ) (H : StrongDual ℝ S) (v : (R.row z.val).ker),
        (A z).leading ((A z).selected grade C H) v = H v := by
  intro γ₀
  have hγ : 0 < γ₀ := by dsimp only [γ₀]; positivity
  obtain ⟨M₀,_,column⟩ :=
    registered_angular_integral_tolerance (k:=k) tensor met hmet fee bound volumeFee vol
  obtain ⟨K,hK,η,hη,unit,priceRoom⟩ :=
    registered_physical_column_tolerance (n:=n) (k:=k) met hmet fee bound M₀ 1 γ₀ zero_le_one hγ
  obtain ⟨δ,hδ,columns⟩ := column η hη
  refine ⟨K,hK,min η δ,lt_min hη hδ,(min_le_left _ _).trans unit,?_⟩
  intro M _ _ _ _ F e σ R N y basis stress same ground fixed right s c m positive slots size P _ _ _ _ _
    body θ₀ compact μ _ density W _ _ _ _ _ ξ anchor field shift read ρ reg inside
    W₀ _ _ _ _ _ ξ₀ anchor₀ field₀ shift₀ read₀ reg₀ inside₀ balanced hy kernel old oldAt
    reader laws mark slot H mass paid changeSlot raw₀ normed support
  obtain ⟨cap,price,_,test⟩ := measured_template_center positive slots size H
    (nativeMeanGraphRead N old reader y.val) B γ normed support
  let a₀ : Fin s := ⟨0,positive⟩
  have bounded (z : X) (hz : z ∈ R.domain) : ‖R.row z‖ ≤ fee :=
    (norm_fst_le (slot a₀ z θ₀).1).trans ((norm_fst_le (slot a₀ z θ₀)).trans (paid a₀ z hz θ₀))
  have move (z : X) (hz : z ∈ R.domain) : ‖R.row z-R.row y.val‖ ≤ η := by
    let dif := slot a₀ z θ₀ - slot a₀ y.val θ₀
    exact (norm_fst_le dif.1).trans ((norm_fst_le dif).trans
      ((changeSlot a₀ z hz θ₀).trans (min_le_left _ _)))
  obtain ⟨small,moved⟩ := priceRoom R y fixed bounded right move
  obtain ⟨chart,_,projected,_,domain⟩ :=
    freshRadial_kernel_room R R.domain Subset.rfl y.property small
  let frame := (stdOrthonormalBasis ℝ (R.row y.val).ker).repr
  let coords := fun z : R.domain =>
    (chart.fiberEquiv z.val (domain z.property)).symm.trans frame.toContinuousLinearEquiv
  let col := fun (a : Fin s) (z : R.domain) => R.primaryColumn z.val (laws a) (mark z.val a)
  let vector := fun (z : R.domain) a => coords z (R.projectMean z.val z.property (col a z))
  have directional := (registered_center_margin R y met (fixed _ y.property) positive
    margin H N hy kernel old oldAt reader price test chart projected domain frame).2
  letI : CompactSpace body := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure (compactMaterialHaar body μ) := (compactMaterialHaar_spec body μ compact).1
  have both (a : Fin s) :
      ‖vector y a‖ ≤ K ∧ ∀ z : R.domain, ‖vector z a - vector y a‖ ≤ γ₀/2 := by
    letI : IsFiniteMeasure (laws a) :=
      compactMaterialHaar_weight_finite (compactMaterialHaar body μ) (fun _ => density a) continuous_const
    let oldMark : X → body → MeanAngularMark n :=
      registeredAngularMark R N (field₀ a) (shift₀ a) (read₀ a) ρ
    let previous := fun z : R.domain => R.primaryColumn z.val (laws a) (oldMark z.val)
    have equal (z : R.domain) : col a z = previous z := by
      apply integral_congr_ae
      refine ae_of_all _ (fun θ => ?_)
      change R.primaryIntegrand z.val (mark z.val a θ) =
        R.primaryIntegrand z.val (oldMark z.val θ)
      have actual := balanced a z.val z.property θ
      dsimp only [mark,oldMark,registeredAngularMark] at actual ⊢
      rw [N.complexColumnMark_value,N.complexColumnMark_value] at actual
      rw [R.complexColumnMark_value,R.complexColumnMark_value]
      simpa only [NormalMeanChart.groundEnergy,ground z.val z.property,same] using actual
    obtain ⟨base,motion⟩ := columns R N stress same ground fixed right
      (field₀ a) (shift₀ a) (read₀ a) ρ (laws a) compact (mass a) (reg₀ a) (inside₀ a) y
      (fun z => paid a z.val z.property)
      (fun z θ => (changeSlot a z.val z.property θ).trans (min_le_right _ _))
    refine moved chart projected domain frame (col a) ?_ ?_
    · rw [equal y]
      exact base
    · intro z
      rw [equal z,equal y,one_mul]
      exact motion z
  refine ⟨?_,⟨chart,projected,domain,fun a => (both a).1,directional,fun z a => (both a).2 z⟩,?_⟩
  · intro z a
    letI : IsFiniteMeasure (laws a) :=
      compactMaterialHaar_weight_finite (compactMaterialHaar body μ) (fun _ => density a) continuous_const
    exact (registered_angular_column R N same ground compact (laws a) (field a)
      (shift a) (read a) ρ (reg a) (inside a)).1 z.val z.property
  · exact registered_angular_cover R N same ground positive cap hγ y coords compact μ
      density field shift read ρ reg inside (fun a => (both a).1) directional (fun z a => (both a).2 z)

theorem registered_paid_angular_cover
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (hmet : ∀ q:S, q ≠ 0 → 0 < met q q)
    (fee bound volumeFee B γ : ℝ) (vol : 0 < volumeFee) (budget : 0 ≤ B)
    (margin : 0 < γ) (count : ℕ) :
    let γ₀ := γ/(1+B*‖met.toContinuousLinearMap‖)
    ∃ K > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ 1 ∧
    ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
      {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M X} {σ : ℝ}
      (R N : NormalMeanChart S k F e σ) (y : R.domain)
      {basis : Module.Basis (Fin n) ℝ X}
      (stress : R.stress = tensor) (same : N.stress = R.stress)
      (ground : ∀ z ∈ R.domain, N.groundVector z = R.groundVector z)
      (fixed : ∀ z ∈ R.domain, R.metric z = met)
      (right : ∀ z ∈ R.domain, ∃ A : E k →L[ℝ] S,
        (R.row z).comp A = ContinuousLinearMap.id ℝ (E k) ∧ ‖A‖ ≤ bound)
      {s c m : ℕ} (positive : 0 < s) (slots : Fin m ≃ Fin s) (size : m ≤ count)
      {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [MeasurableSpace P] [BorelSpace P] {body : Set P}
      (θ₀ : body) (compact : IsCompact body) (μ : Measure P) [μ.IsAddHaarMeasure]
      (density : Fin s → ℝ≥0)
      {W : Fin s → Type} [∀ a,NormedAddCommGroup (W a)] [∀ a,NormedSpace ℝ (W a)]
      [∀ a,FiniteDimensional ℝ (W a)] [∀ a,MeasurableSpace (W a)] [∀ a,BorelSpace (W a)]
      {ξ : ∀ a, X × W a → StrongDual ℝ X} {anchor : ∀ a, X × W a}
      (field : ∀ a, NativeAngularField (Z:=W a) N basis (fderiv ℝ N.row) (ξ a) (anchor a))
      (shift : ∀ a, X → W a) (read : ∀ a, P →L[ℝ] W a) (ρ : ℝ)
      (reg : ∀ a, ContDiffOn ℝ ∞ (shift a) R.domain)
      (inside : ∀ a, ∀ z ∈ R.domain, ∀ θ : body,
        (z,shift a z + ρ • read a θ.val) ∈ (field a).guard)
      {W₀ : Fin s → Type} [∀ a,NormedAddCommGroup (W₀ a)] [∀ a,NormedSpace ℝ (W₀ a)]
      [∀ a,FiniteDimensional ℝ (W₀ a)] [∀ a,MeasurableSpace (W₀ a)] [∀ a,BorelSpace (W₀ a)]
      {ξ₀ : ∀ a, X × W₀ a → StrongDual ℝ X} {anchor₀ : ∀ a, X × W₀ a}
      (field₀ : ∀ a, NativeAngularField (Z:=W₀ a) N basis (fderiv ℝ N.row) (ξ₀ a) (anchor₀ a))
      (shift₀ : ∀ a, X → W₀ a) (read₀ : ∀ a, P →L[ℝ] W₀ a)
      (reg₀ : ∀ a, ContDiffOn ℝ ∞ (shift₀ a) R.domain)
      (inside₀ : ∀ a, ∀ z ∈ R.domain, ∀ θ : body,
        (z,shift₀ a z + ρ • read₀ a θ.val) ∈ (field₀ a).guard)
      (balanced : ∀ a, ∀ z ∈ R.domain, ∀ θ : body,
        N.primaryIntegrand z (registeredAngularMark N N (field a) (shift a) (read a) ρ z θ) =
        N.primaryIntegrand z (registeredAngularMark N N (field₀ a) (shift₀ a) (read₀ a) ρ z θ))
      (hy : y.val ∈ N.domain) (kernel : (R.row y.val).ker = (N.row y.val).ker)
      (old : KernelAtlasChart N.row (N.row y.val).ker y.val) (oldAt : y.val ∈ old.domain)
      (reader : (N.row y.val).ker ≃L[ℝ] E c),
    let laws := fun a => (compactMaterialHaar body μ).withDensity (fun _ => (density a : ℝ≥0∞))
    let mark : X → Fin s → body → MeanAngularMark n :=
      fun z a => registeredAngularMark R N (field a) (shift a) (read a) ρ z
    let slot : Fin s → X → body → Slot :=
      fun a => registeredAngularSlot R N (field₀ a) (shift₀ a) (read₀ a) ρ
    let H := fun a => R.primaryColumn y.val (laws a) (mark y.val a)
    (∀ a, (laws a).real univ ≤ volumeFee) →
    (∀ a z, z ∈ R.domain → ∀ θ, ‖slot a z θ‖ ≤ fee) →
    (∀ a z, z ∈ R.domain → ∀ θ, ‖slot a z θ - slot a y.val θ‖ ≤ δ) →
    let raw₀ := fun _ : Fin m ↦ ((fun j ↦ H (slots j)), nativeMeanGraphRead N old reader y.val,(1:ℝ),(1:ℝ))
    ‖raw₀‖ ≤ B →
    (∀ i : Fin m, ∀ u : E c, ‖u‖ = 1 → let p := raw₀ i
      ∃ j, γ ≤ inner ℝ (p.2.1 (p.1 j)) u) →
    0 < registeredMaterialFloor K γ₀ count ∧
    (∀ a, ContDiffOn ℝ ∞ (fun z => R.primaryColumn z (laws a) (mark z a)) R.domain) ∧
    ∃ (A : (z : R.domain) → PhysicalMeanCover R z.val z.property body)
      (labels : ∀ z : R.domain, Fin s ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count)),
      (∀ z a, ((A z).menu (labels z a).1).law (labels z a).2 = laws a) ∧
      (∀ (z : R.domain) a (θ : body),
        let pt := (z.val,shift a z.val + ρ • read a θ.val)
        let β := (field a).right pt
        ((A z).menu (labels z a).1).mark (labels z a).2 θ =
          R.complexColumnMark z.val (ξ a pt) (β 0) (β 1)
            (nativeGaussianMass (markHessianForm ((field a).hessian pt)
              (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM))) ∧
      (∀ z b, (A z).mask b = 1 ∧ (A z).guard b = 1) ∧
      (∀ z b, (A z).mask b ≠ 0 → (A z).guard b = 1) ∧
      (∀ z b, ((A z).guard b)^2 ≤ 1) ∧
      (∀ z b j, ((A z).menu b).positiveWeight j ∈
        Icc (registeredMaterialFloor K γ₀ count) (count:ℝ)) ∧
      ∀ (z : R.domain) (grade : ℕ) (C : ℝ) (H : StrongDual ℝ S) (v : (R.row z.val).ker),
        (A z).leading ((A z).selected grade C H) v = H v := by
  intro γ₀
  obtain ⟨K,hK,δ,hδ,small,serve⟩ := registered_paid_angular_cover_with_chart (k:=k)
    tensor met hmet fee bound volumeFee B γ vol budget margin count
  refine ⟨K,hK,δ,hδ,small,?_⟩
  intro M _ _ _ _ F e σ R N y basis stress same ground fixed right s c m positive slots size P _ _ _ _ _
    body θ₀ compact μ _ density W _ _ _ _ _ ξ anchor field shift read ρ reg inside
    W₀ _ _ _ _ _ ξ₀ anchor₀ field₀ shift₀ read₀ reg₀ inside₀ balanced hy kernel old oldAt
    reader laws mark slot H mass paid changeSlot raw₀ normed support
  exact (serve R N y stress same ground fixed right positive slots size θ₀ compact μ density
    field shift read ρ reg inside field₀ shift₀ read₀ reg₀ inside₀ balanced hy kernel old oldAt
    reader mass paid changeSlot normed support).2.2

#print axioms registered_paid_angular_cover_with_chart
#print axioms measured_template_center
#print axioms registered_paid_angular_cover
end CriticalEmbedding.Endpoint

