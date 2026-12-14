import CriticalEmbedding.Feedback.PhysicalNativeShape
import CriticalEmbedding.Endpoint.NativeSelectedMeanCoefficients

/-! The original angular field and menu determine one extension for
every signed width. Only the five native entries are cut off. Width and
unit weight are exact, even outside the region of integration. -/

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
open SpatialGaussianFamily
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev liftMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev liftMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev liftMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] liftMapNorm liftMapSeminorm liftMapSpace

private abbrev liftMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev liftMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := liftMapNorm A B
  infer_instance

attribute [local instance 2300] liftMapOpNorm liftMapTopology

private abbrev liftDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] liftDualSeminorm

private abbrev liftFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev liftFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] liftFormNorm liftFormSeminorm

private abbrev liftFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] liftFormSpace

namespace SpatialGaussianFamily
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  (G : SpatialGaussianFamily A I)
local notation "X" => CriticalEmbedding.E n

/-- A unit coefficient obtained by extending the original translated
shape over the compact product, before evaluating any width. Both the
germ and the signed width identities belong to this same coefficient. -/
theorem physical_unit_lift (a : I)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {k₀ : ℕ} {F₀ : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ₀ : ℝ}
    {N : NormalMeanChart S k₀ F₀ e σ₀} {basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {ξ : (CriticalEmbedding.E n) × Y → StrongDual ℝ (CriticalEmbedding.E n)}
    {anchor : (CriticalEmbedding.E n) × Y}
    (field : NativeAngularField N basis (fderiv ℝ N.row) ξ anchor)
    (offset : X → Y) (window : Set X) (op : IsOpen window) (reg : ContDiffOn ℝ ∞ offset window)
    (convex : Convex ℝ Kθ) (zero : (0:P) ∈ Kθ)
    (read : P →L[ℝ] Y) (ρ : ℝ) (hr : 0 ≤ ρ)
    (inside : ∀ x ∈ window, ∀ θ : Kθ, (x,offset x + ρ • read θ.val) ∈ field.guard)
    (compact : IsCompact (closure «D».domain)) (fits : closure «D».domain ⊆ window)
    (placed : «D».domain ⊆ G.centers a) (mass : ℝ)
    (volumeFactor : ∀ z ∈ «D».domain, ∀ θ : Kθ, G.jacobian a z * (G.weights a z θ : ℝ) = mass) :
    let entry := fun (r : ℝ) (p : BroadShape n) =>
      (⟨r,1,p.1,p.2.1,p.2.2.1,fun _ => p.2.2.2.1,fun _ => p.2.2.2.2⟩ :
        PolynomialMark (Fin (G.menu a).size) n (criticalDim n))
    let shape := field.physicalShape offset
    (∀ θ : Kθ, ∀ z ∈ «D».domain, ∀ r : ℝ, (G.menu a).mark θ (r,z) =
      entry r (shape z (ρ • read θ.val))) →
    ∃ E₀ : G.Coefficients a unitIntensity, closure «D».domain ⊆ interior E₀.compactCenters ∧
      E₀.buffer = (Prod.snd : ℝ × X → X) ⁻¹' «D».domain ∧ E₀.density = (fun _ => mass) ∧
      E₀.compactCenters ⊆ window ∧ (∀ p, (E₀.raw p).width = p.2.1 ∧ (E₀.raw p).weight = 1) ∧
      ∀ x ∈ E₀.compactCenters, ∀ θ : Kθ, ∀ r : ℝ,
        E₀.raw =ᶠ[𝓝 (θ.val,(r,x))] fun p => entry p.2.1 (shape p.2.2 (ρ • read p.1)) := by
  intro entry shape menu
  obtain ⟨outer⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer _ _ compact op fits
  let K := tsupport outer.cutoff
  have thick : closure «D».domain ⊆ interior K := by
    apply outer.includes.trans
    apply interior_maximal _ outer.openBody
    intro z hz
    apply subset_tsupport
    change outer.cutoff z ≠ 0
    rw [outer.plateau hz]
    exact one_ne_zero
  have contains : «D».domain ⊆ K := subset_closure.trans (thick.trans interior_subset)
  obtain ⟨U,opened,smooth,rays⟩ :=
    field.physical_shift_window offset window op reg Kθ convex zero read ρ inside
  let lift := fun p : P × X => (ρ • read p.1,p.2)
  have sl : ContDiff ℝ ∞ lift :=
    (contDiff_const.smul (read.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have ck : IsCompact (lift '' (Kθ ×ˢ K)) :=
    (G.compactAngle.prod outer.compact).image sl.continuous
  have included : lift '' (Kθ ×ˢ K) ⊆ U := by
    rintro _ ⟨⟨θ,x⟩,⟨ht,hx⟩,rfl⟩
    exact rays x (outer.supported hx) ⟨θ,ht⟩ ρ ⟨hr,le_rfl⟩
  obtain ⟨inner⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer _ _ ck opened included
  let original := fun p : Y × X => shape p.2 p.1
  let key := fun p : P × (ℝ × X) => lift (p.1,p.2.2)
  have sk : ContDiff ℝ ∞ key := sl.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  let extended := inner.extend original ∘ key
  have se : ContDiff ℝ ∞ extended := (inner.extend_smooth opened original smooth).comp sk
  let raw := fun p : P × (ℝ × X) => entry p.2.1 (extended p)
  have sr : PolynomialMarkSmooth raw :=
    ⟨contDiff_fst.comp contDiff_snd,contDiff_const,se.fst,se.snd.fst,se.snd.snd.fst,
      fun _ => se.snd.snd.snd.fst,fun _ => se.snd.snd.snd.snd⟩
  have germ (x : X) (hx : x ∈ K) (θ : Kθ) (r : ℝ) :
      raw =ᶠ[𝓝 (θ.val,(r,x))] fun p => entry p.2.1 (shape p.2.2 (ρ • read p.1)) := by
    have hit : key (θ.val,(r,x)) ∈ inner.body :=
      inner.includes ⟨(θ.val,x),⟨θ.property,hx⟩,rfl⟩
    have eq := (inner.extend_germ original hit).comp_tendsto
      (sk.continuous.tendsto (θ.val,(r,x)))
    filter_upwards [eq] with p hp
    exact congrArg (entry p.2.1) hp
  refine ⟨{
    buffer := (Prod.snd : ℝ × X → X) ⁻¹' «D».domain
    openBuffer := «D».openDomain.preimage continuous_snd
    centers := fun _ hz => hz
    inside := fun _ hz => hz
    placed := fun _ hz => (G.plan a).tube.centers (placed hz)
    raw := raw
    smooth := sr
    marks := ?_
    density := fun _ => mass
    smoothDensity := contDiff_const
    certified := ?_
    compactCenters := K
    compact := outer.compact
    contains := contains
    definite := ?_ },thick,rfl,rfl,outer.supported,fun _ => ⟨rfl,rfl⟩,germ⟩
  · rintro ⟨r,x⟩ hx θ
    exact (germ x (contains hx) θ r).self_of_nhds.trans (menu θ x hx r).symm
  · rintro ⟨r,x⟩ hx θ
    change mass = 1 * G.jacobian a x * (G.weights a x θ : ℝ)
    rw [one_mul,volumeFactor x hx θ]
  · intro θ ht x hx y hy
    have onBody : raw (θ,(0,x)) = entry 0 (shape x (ρ • read θ)) :=
      (germ x hx ⟨θ,ht⟩ 0).self_of_nhds
    rw [onBody]
    exact field.damping_definite (EuclideanSpace.equiv (Fin n) ℝ)
      (inside x (outer.supported hx) ⟨θ,ht⟩) y hy

#print axioms physical_unit_lift

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
