import CriticalEmbedding.Feedback.PhysicalNativeMenu
import CriticalEmbedding.Feedback.PhysicalNativeTube

/-! Construct the scheduled family from the actual projected law and
the original elected fields. The two components of the Hessian, both
ground columns and the site energy all refer to one translated angle. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open SpatialGaussianFamily CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev nativeFamilyMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev nativeFamilyMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev nativeFamilyMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] nativeFamilyMapNorm nativeFamilyMapSeminorm nativeFamilyMapSpace

private abbrev nativeFamilyMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev nativeFamilyMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := nativeFamilyMapNorm A B
  infer_instance

attribute [local instance 2300] nativeFamilyMapOpNorm nativeFamilyMapTopology

private abbrev nativeFamilyDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] nativeFamilyDualSeminorm

private abbrev nativeFamilyFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev nativeFamilyFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] nativeFamilyFormNorm nativeFamilyFormSeminorm

private abbrev nativeFamilyFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] nativeFamilyFormSpace

namespace SpatialGaussianFamily
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- Construct the source plan, unit transport and energy agreement
directly from the two original angular polarizations. Only pointwise
law and mark identities of the given cover are used. -/
theorem physical_native_family
    (labels : ∀ z : «D».domain, I ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count))
    (haar : Measure P) (additive : haar.IsAddHaarMeasure) (compact : IsCompact Kθ)
    (density : I → ℝ≥0)
    (law : ∀ z : «D».domain, ∀ a : I,
      ((A z).menu (labels z a).1).law (labels z a).2 = (compactMaterialHaar Kθ haar).withDensity
        (fun _ => (density a : ℝ≥0∞)))
    {Y : I → Type*} [∀ a, NormedAddCommGroup (Y a)] [∀ a, NormedSpace ℝ (Y a)]
    [∀ a, FiniteDimensional ℝ (Y a)] [∀ a, MeasurableSpace (Y a)] [∀ a, BorelSpace (Y a)]
    {k₀ : ℕ} {F₀ : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ₀ : ℝ}
    {N : NormalMeanChart S k₀ F₀ e σ₀} {basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {ξ : ∀ a, X × Y a → StrongDual ℝ X} {anchor : ∀ a, X × Y a}
    (field : ∀ a, NativeAngularField N basis (fderiv ℝ N.row) (ξ a) (anchor a))
    (offset : ∀ a, X → Y a) (read : ∀ a, P →L[ℝ] Y a)
    (W : Set X) (op : IsOpen W) (reg : ∀ a, ContDiffOn ℝ ∞ (offset a) W)
    (ρ : ℝ) (inside : ∀ a, ∀ x ∈ W, ∀ θ : Kθ,
      (x,offset a x + ρ • read a θ.val) ∈ (field a).guard)
    (gate : X → ℝ) (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate ⊆ W)
    (one : ∀ z ∈ «D».domain, gate z = 1)
    (ground : ∀ z ∈ «D».domain, N.groundVector z = «D».groundVector z)
    (column : ∀ z : «D».domain, ∀ a, ∀ θ : Kθ,
      let p := (z.1,offset a z.1 + ρ • read a θ.val)
      let β := (field a).right p
      ((A z).menu (labels z a).1).mark (labels z a).2 θ =
        «D».complexColumnMark z.1 (ξ a p) (β 0) (β 1)
          (nativeGaussianMass (markHessianForm ((field a).hessian p)
            (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)))
    (c : X) (u : Pos) (sub : «D».domain ⊆ ball c (32*(u:ℝ)))
    (collar : closedBall c (64*(u:ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site i)
    (d : Pos) (R : ℝ) (hr : R ∈ Ioc (0:ℝ) 1) (short : (d:ℝ)/R ≤ u) (order : ℕ) :
    let menu := fun a => (field a).physicalNativeMenu (offset a) W op (reg a) Kθ
      (read a) ρ (inside a) gate sg gs
    ∃ G : SpatialGaussianFamily A I, (∀ a, GaussianSourcePlan.EnergyAgreement
      (G.plan a) (G.measureData a)) ∧ G.menu = menu ∧ G.labels = labels ∧
      G.law₀ = compactMaterialHaar Kθ haar ∧ G.order = order ∧ ∀ a,
        (G.plan a).cap = (d:ℝ) ∧ (G.plan a).tube.cap = 4*(u:ℝ) ∧
        G.radius a d = R ∧ G.centers a = closure «D».domain ∧
        G.offsets a = closedBall (0:X) 1 ∧ G.transport a = ContinuousLinearEquiv.refl ℝ _ ∧
        G.jacobian a = (fun _ => 1) ∧ G.weights a = (fun _ _ => density a) := by
  intro menu
  have live (x : X) (hx : x ∈ «D».domain) : x ∈ W :=
    gs (subset_tsupport gate ((one x hx).trans_ne one_ne_zero))
  have data (a : I) (x : X) (hx : x ∈ «D».domain) (θ : Kθ) :=
    (field a).physical_native_entry (offset a) W op (reg a) Kθ (read a) ρ
      (inside a) gate sg gs x (live x hx) (one x hx) θ 0
  let G : SpatialGaussianFamily A I := {
    labels := labels
    haar := haar
    additiveHaar := additive
    compactAngle := compact
    weights := fun a _ _ => density a
    weightsContinuous := fun _ _ => continuous_const
    law := law
    jacobian := fun _ _ => 1
    nonzeroJacobian := fun _ _ _ => one_ne_zero
    transport := fun _ => ContinuousLinearEquiv.refl ℝ _
    menu := menu
    measurableDamping := fun a => (field a).physical_native_damping
      (offset a) W op (reg a) Kθ (read a) ρ (inside a) gate sg gs
    positiveDamping := fun a x hx θ => (data a x hx θ).2.2.2.2.2.2.2
    centers := fun _ => closure «D».domain
    offsets := fun _ => closedBall (0:X) 1
    radius := fun _ => scheduledRadius d R
    plan := fun a => (menu a).physicalNativePlan rfl c u «D».domain sub collar d R hr short
    shrink := fun _ => scheduled_radius_shrinks d R
    order := order }
  refine ⟨G,?_,rfl,rfl,rfl,rfl,fun a =>
    ⟨rfl,rfl,scheduled_radius_at d R,rfl,rfl,rfl,rfl,rfl⟩⟩
  intro a
  let point := fun (z : «D».domain) (θ : Kθ) => (z.val,offset a z.val + ρ • read a θ.val)
  have unique : ∀ j : Fin 1, j = 0 := fun _ => Subsingleton.elim _ _
  apply G.energyOfNativeGround a (0 : Fin 1) rfl
    (fun j ne => (ne (unique j)).elim) (fun _ => rfl)
    (fun z θ => (field a).right (point z θ) 0)
    (fun z θ => (field a).right (point z θ) 1)
    (fun z => (G.plan a).tube.centers (subset_closure z.property))
  · intro z θ
    have h := data a z.1 z.2 θ
    rw [← ground z.1 z.2]
    exact ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  · intro z θ
    let m := (menu a).mark θ (0,z.1)
    have h := data a z.1 z.2 θ
    change ((A z).menu (labels z a).1).mark (labels z a).2 θ =
      «D».complexColumnMark z.1 m.frequency ((field a).right (point z θ) 0)
        ((field a).right (point z θ) 1) (1 * nativeGaussianMass m.damping * m.weight)
    have freq : m.frequency = ξ a (point z θ) := h.2.2.1
    have damp : m.damping = markHessianForm ((field a).hessian (point z θ))
        (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM := h.2.2.2.1
    have unit : m.weight = 1 := h.2.1
    rw [freq,damp,unit,one_mul,mul_one]
    exact column z a θ

#print axioms physical_native_family
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
