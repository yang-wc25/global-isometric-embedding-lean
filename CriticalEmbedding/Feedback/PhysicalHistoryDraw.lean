import CriticalEmbedding.Feedback.PhysicalHistorySlicePrice
import CriticalEmbedding.Feedback.PhysicalOriginalGain

/-! At the selected physical width, build the sampling presentation from
one original coefficient table and the same history used to evaluate its
intensity. In particular the angular and spatial prices and the density
all refer to the same packet. -/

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

private abbrev historyMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev historyMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev historyMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] historyMapNorm historyMapSeminorm historyMapSpace

private abbrev historyMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev historyMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := historyMapNorm A B
  infer_instance

attribute [local instance 2300] historyMapOpNorm historyMapTopology

private abbrev historyDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] historyDualSeminorm

private abbrev historyFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev historyFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] historyFormNorm historyFormSeminorm

private abbrev historyFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] historyFormSpace

universe uAngle uIdx uSheet

namespace SpatialGaussianFamily
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I}
  {pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a)}
  {T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)} {C : ℝ} {degree : ℕ}
  {τ : Type uAngle} [Fintype τ]
local notation "X" => CriticalEmbedding.E n
local notation "Ang" => EuclideanSpace ℝ τ
local notation "Pos" => {s : ℝ // 0 < s}

open GlobalEmbedding.Continuation
local notation "Cov" => StrongDual ℝ S

variable [CompactSpace ↥Kθ] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y]

/-- Read the native sheet at every signed width, including the origin
used to form the Taylor history. -/
def nativeSheetEntry (s : ℕ) (r : ℝ) (p : BroadShape n) :
    PolynomialMark (Fin s) n (criticalDim n) :=
  ⟨r,1,p.1,p.2.1,p.2.2.1,fun _ => p.2.2.2.1,fun _ => p.2.2.2.2⟩

/-- A single fee is chosen from the prior angular, geometric and
signed-history bounds. The same original angles at the actual radius
remain the keys of the presentation. -/
theorem selected_history_draw (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M))
    (C : ℝ) (a : I) (degree m : ℕ) (d v u : Pos) (dv : (d:ℝ) ≤ v) (small : (d:ℝ) ≤ 1)
    (center : X) (inner : «D».support ⊆ closedBall center (8*(u:ℝ)))
    (outer : closedBall center (16*(u:ℝ)) ⊆ «D».domain)
    (pos : 0 < G.radius a d) (flight : (d:ℝ)*(2/G.radius a d) ≤ (u:ℝ))
    (cut : (G.menu a).cutoff = physicalGroundCutoff n)
    (unit : G.Coefficients a unitIntensity)
    (cylinder : unit.buffer = (Prod.snd : ℝ × X → X) ⁻¹' «D».domain)
    (density : ℝ) (constant : unit.density = fun _ => density)
    (geo : G.SelectedLabelGeometry a)
    (H : Fin (degree+1) → X → Cov) (reg : ∀ j, ContDiff ℝ ∞ (H j))
    (same : ∀ j (z : «D».domain), H j z.val = (constructedMeanGrade A
      (fun y => «D».readGlobalMeanTensor T y.val) C (G.table pol).operator j.val).1 z)
    (mass R : ℝ) (cost : |density| ≤ mass)
    (offset : ForcingJet m v «D».domain «D».domain geo.offset R)
    (reader : ForcingJet m v «D».domain «D».domain geo.response R)
    (fees : Fin (degree+1) → ℝ)
    (paid : ∀ j, ForcingJet m v «D».domain «D».domain ((v:ℝ)^j.val • H j) (fees j))
    (coords : Kθ → τ → ℝ) (cc : Continuous coords) (ρ : ℝ) (hr : 0 ≤ ρ)
    (L : Ang →L[ℝ] Y) (B : ℝ) (one : 1 ≤ B) (norm : ‖L‖ ≤ B)
    (shape : X → Y → BroadShape n) {U : Set (Y × X)} (op : IsOpen U)
    (smooth : ContDiffOn ℝ ∞ (fun p : Y × X => shape p.2 p.1) U)
    (rays : ∀ x ∈ unit.compactCenters, ∀ θ, ∀ t ∈ Icc 0 ρ, (t • L (angularVector coords θ),x) ∈ U)
    (original : ∀ x ∈ unit.compactCenters, ∀ θ : Kθ,
      unit.raw (θ.val,(d.val,x)) =
        broadMark (G.menu a).size d (shape x (ρ • L (angularVector coords θ))))
    (c angular spatial : ℝ)
    (frozen : ∀ x ∈ unit.compactCenters, ∀ θ, ∀ t ∈ Icc 0 ρ, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (shape x) (t • L (angularVector coords θ))‖ ≤ angular)
    (damping : ∀ x ∈ unit.compactCenters, ∀ θ, ∀ t ∈ Icc 0 ρ, ∀ y : X,
      c*‖y‖^2 ≤ (shape x (t • L (angularVector coords θ))).2.1 y y)
    (l : Fin (G.menu a).size)
    (joint : WeightedJetBound m v {t : P × (ℝ × X) | t.1 ∈ Kθ ∧ t.2.2 ∈ «D».domain}
      (flightRawShape l unit.raw) spatial) :
    let key := fun θ => 0+ρ • angularVector coords θ
    let χ := flightWindow center u
    let zone := contractedAngularBody coords 0 ρ
    let bound := max (max 1 (selectedDensityPrice m C R mass fees)) (max spatial (angular * B^m))
    ∃ p : G.PacketPresentation pol T C degree a d key χ,
      (∀ b ∈ zone, ∀ z : X, (v:ℝ) • z ∈ tsupport χ → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun t => p.normalizedGround l v (t,z)) b‖ ≤ bound) ∧
      (∀ θ, ∀ z : X, (v:ℝ) • z ∈ tsupport χ → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun t => p.normalizedGround l v (key θ,t)) z‖ ≤ bound) ∧
      (∀ b ∈ zone, ∀ x ∈ tsupport χ, ∀ y : X, c*‖y‖^2 ≤ (p.mark (b,x)).damping y y) ∧
      (∀ x ∈ «D».domain, ∀ θ : Kθ, ((G.menu a).mark θ ((d:ℝ),x)).weight = 1) := by
  intro key χ zone bound
  obtain ⟨mark,sm,width,weight,agrees,lower,price⟩ := realize_broad_mark (G.menu a).size m d
    coords cc ρ hr L one norm unit.compactCenters unit.compact shape op smooth rays c angular frozen damping
  have live (x : X) (hx : x ∈ «D».domain) : ((d:ℝ),x) ∈ unit.buffer := by
    rw [cylinder]
    exact hx
  have inside : tsupport χ ⊆ «D».domain := by
    rw [show χ = flightWindow center u from rfl,flight_window_support]
    exact outer
  have marks (x : X) (hx : x ∈ «D».domain) (θ : Kθ) :
      mark (key θ,x) = (G.menu a).mark θ ((d:ℝ),x) :=
    (agrees x (unit.contains hx) θ).trans
      ((original x (unit.contains hx) θ).symm.trans (unit.marks _ (live x hx) θ))
  let p := G.present_broad_flight pol T C a d u center inner outer unit density
    (unit_table_mass unit density constant) geo H reg same key mark sm marks pos flight cut
  let f := flightPolynomial d (flightRows C density geo H)
  have sf : ContDiff ℝ ∞ f :=
    flight_polynomial_smooth d _ (flight_rows_smooth C density geo H reg)
  have weighted := selected_density_price C m v d dv geo density H reg cost offset reader fees paid
  have slices := p.history_slices l v small unit (fun x hx => live x (inside hx)) marks width weight f sf
    (fun _ => rfl) weighted (L := max spatial (angular * B^m))
    ⟨joint.1.trans (le_max_left ..),fun j hj x hx => (joint.2 j hj x hx).trans (le_max_left ..)⟩
    zone (fun b hb x hx j hj => (price l b hb x (unit.contains (inside hx)) j hj).trans (le_max_right ..))
  refine ⟨p,slices.1,slices.2,fun b hb x hx => lower b hb x (unit.contains (inside hx)),?_⟩
  intro x hx θ
  rw [← marks x hx θ]
  exact weight _

#print axioms selected_history_draw
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
