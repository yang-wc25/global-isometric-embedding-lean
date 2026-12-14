import CriticalEmbedding.Feedback.PhysicalOrderMean
import CriticalEmbedding.Feedback.PhysicalMeasuredStencils
import CriticalEmbedding.Feedback.HistoryGaussianColumn

/-! Assemble all successive predecessor tensors using the same registered
angle tuple and the actual original measures. Each charged layer keeps
the assigned labels, Jacobians, positive rules, supporting bodies,
and marked pairs of the positions in the resulting first mean. -/

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage m : ℕ} {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

open Endpoint.PhysicalAngles Endpoint.SpatialGaussianFamily Endpoint.GaussianPrimary
open Endpoint.PhysicalSampleRoom
universe uRooms

/-- The admissible amplitude is fixed before any state, room, tensor, or rule. -/
theorem measured_stencil_gate
    {q : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts) (fraction : Pos)
    (need : ℕ → ℕ) (Q order : ℕ) (le : order ≤ Q)
    (blocks : ℕ → TransferBlock) (ρ L α : ℝ)
    (count cap overlap : ℕ) :
    let depth := (refinement_depth stage).choose
    let N₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let cost := historyFirstBook N₀ raw
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis atlas win stage m rates cost
    let grade := historyGrade depth N₀ need
    let initial := max 0 (exitGainPrice (n:=n) (blocks stage) Q ρ)
    let output := fun t : Fin depth => grade t.succ
    let size := normalRegionCount n (Fintype.card idx) overlap
    grade 0 ≤ order →
    ∀ (credit bill atom error : Fin depth → ℝ) (limit : Pos),
    ∃ gate : Pos, (gate:ℝ) ≤ limit ∧
    (gate:ℝ) ≤ pricedGridAmplitudeCap (κ:=Key) (q:=q) stress dual basis atlas win stage m rates cost fraction ∧
    (gate:ℝ) ≤ pricedGridAmplitudeCap (κ:=Key) (q:=q) stress dual basis atlas win stage m rates
      (compactPhysicalBook cost) fraction ∧
    ∀ (centers : idx → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
    PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ stage Q p →
    PhysicalIterationStandard atlas centers scale hs blocks g F₀ ((scale:ℝ)*μ) stage p →
    (blocks stage).ε = blockExponent stage/2048 → p.amplitude ≤ (gate:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ mp unit stage
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let r := h^(blockExponent stage/4096)
    let s := fun i : Fin depth => r^i.val
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let band := fun i : Fin (depth+1) => (⟨bandWidth par depth h i.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let quote := fun t => earlyLayerQuote atlas win (output t) (bill t) size count cap 2 (atom t) (error t)
    ∀ (keep : Fin depth → Tensor → PhysicalBand n M → Prop),
    (∀ t : Fin depth, N₀+3 ≤ grade t.castSucc → need (output t) ≤ grade t.castSucc →
      8*(output t+1)+1+1 ≤ order → grade t.castSucc ≤ order →
      ∀ T : Tensor, Priced site T (grade t.castSucc) (band t.castSucc)
        (if t.val = 0 then initial else 1) →
      ∃ layer : PhysicalBand n M, keep t T layer ∧
        Nonempty (LocalNormals S site layer (N₀+2) v (((cost.mean 0).coefficient:ℝ)/2)) ∧
        SolvedGrid.{0,_,_,0} S par (output t) order 2 (∑ j, |credit j|) L α (quote t)
          site T (band t.succ) layer) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates (compactPhysicalBook cost) U V Z (0:Fin 2).castSucc) := by
  intro depth N₀ cost par grade initial output size start credit bill atom error limit
  let C := ∑ t, |credit t|
  have cn : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let quote := fun t => earlyLayerQuote atlas win (output t) (bill t) size count cap 2 (atom t) (error t)
  obtain ⟨cutoff,prior,adjusted,run⟩ := installed_grid_mean_at (q:=q) (stage:=stage) (m:=m) stress dual basis
    atlas win rates raw fraction need quote 2 C cn
  refine ⟨⟨min (limit:ℝ) (cutoff:ℝ),lt_min limit.property cutoff.property⟩,min_le_left _ _,
    (min_le_right _ _).trans prior,(min_le_right _ _).trans adjusted,?_⟩
  intro centers scale hs g F₀ sm μ mp unit floor p phase tune source std exp small
  exact run centers scale hs blocks g F₀ sm μ L α ρ mp unit floor p phase tune Q source
    order le std exp (le_min_iff.mp small).2 start

/-- At the fixed site each original sheet supplies one rule for all later
predecessor tensors. Its actual Gaussian family and every occupied point
are retained when passing to the installed mean. -/
theorem measured_stencil_mean
    {q : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (par : PhysicalFeedbackParameters n stage)
    (need : ℕ → ℕ) (order : ℕ) (initial L α : ℝ)
    (count cap overlap moment : ℕ)
    (site : MixedPhysicalSite Key idx n M)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (exponent : site.exponent = blockExponent stage+2*par.β)
    {Room : Type uRooms} [Fintype Room] (k : ℕ)
      (owner : Room → idx) (center : Room → X) (u : Pos)
    (inside : ∀ i, ball (center i) (32*(u:ℝ)) ⊆ (site.chart (owner i)).target)
    (mask : Room → M → ℝ) (partition : ∀ x, ∑ i, mask i x = 1)
    (many : ∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap)
    (sheets slots : Room → ℕ) (cut : Room → X → ℝ)
    (interior : ∀ i z, cut i z ≠ 0 → z ∈ closedBall (center i) (4*(u:ℝ)))
    (Θ : Room → Type) [∀ i, NormedAddCommGroup (Θ i)] [∀ i, NormedSpace ℝ (Θ i)]
    [∀ i, FiniteDimensional ℝ (Θ i)] [∀ i, MeasurableSpace (Θ i)] [∀ i, BorelSpace (Θ i)]
    (Kθ : ∀ i, Set (Θ i))
    (R : ∀ i, NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
    (support : ∀ i, (R i).support = closedBall (center i) (8*(u:ℝ)))
    (cover : ∀ i, (z : (R i).domain) → PhysicalMeanCover (R i) z.1 z.2 (Kθ i))
    (law : ∀ i, Measure ↥(Kθ i)) (density : ∀ i, Fin (sheets i) → ℝ≥0)
    (labels : ∀ i, ∀ z : (R i).domain, Fin (sheets i) ≃
      ((b : Fin (cover i z).count) × Fin ((cover i z).menu b).count)) :
    let depth := (refinement_depth stage).choose
    let N₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let grade := historyGrade depth N₀ need
    let output := fun t : Fin depth => grade t.succ
    let size := normalRegionCount n (Fintype.card idx) overlap
    grade 0 ≤ order →
    ∀ (degree : Fin depth → ℕ) (base credit bill atom error normal ratio : Fin depth → ℝ)
      (old : Fin depth → Pos) (limit : Pos),
    (∀ t, 0 ≤ atom t) →
    EntryForRoomsWith.{0,0,0} atlas win par N₀ output (fun _ => size) (fun _ => count)
      (fun _ => cap) bill (fun _ => 2) atom error normal
      (fun _ => ((cost.mean 0).coefficient:ℝ)/2) ratio old limit →
    site.amplitude ≤ (limit:ℝ) →
    let h := site.amplitude
    let r := h^(blockExponent stage/4096)
    let s := fun i : Fin depth => r^i.val
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let band := fun i : Fin (depth+1) => (⟨bandWidth par depth h i.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let d := fun t : Fin depth => band t.succ
    let step := fun t => (⟨(d t:ℝ)*h^par.β,mul_pos (d t).property
      (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let quote := fun t => earlyLayerQuote atlas win (output t) (bill t) size count cap 2 (atom t) (error t)
    (∀ (keep : Fin depth → Tensor → PhysicalBand n M → Prop),
    (∀ t : Fin depth, N₀+3 ≤ grade t.castSucc → need (output t) ≤ grade t.castSucc →
      8*(output t+1)+1+1 ≤ order → grade t.castSucc ≤ order →
      ∀ T : Tensor, Priced site T (grade t.castSucc) (band t.castSucc)
        (if t.val = 0 then initial else 1) →
      ∃ layer : PhysicalBand n M, keep t T layer ∧
        Nonempty (LocalNormals S site layer (N₀+2) v (((cost.mean 0).coefficient:ℝ)/2)) ∧
        SolvedGrid.{0,_,_,0} S par (output t) order 2 (∑ j, |credit j|) L α (quote t)
          site T (band t.succ) layer) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates (compactPhysicalBook cost) U V Z (0:Fin 2).castSucc)) →
    let χ := fun i => flightWindow (center i) u
    let K := fun i => tsupport (χ i)
    let compact := fun i => flight_window_compact (center i) u
    let sites := fun t i => physicalLatticeSites (K i) (compact i) (step t)
    let φ := fun i => polynomialMoments (polynomialMomentExponent (σ:=Axes (Θ i)) moment)
      (coords (Kθ i))
    let Grid := fun i : Room => SpatialGaussianFamily (site:=site) (i:=owner i) (cover i) (Fin (sheets i))
    let Energy := fun (i : Room) (G : Grid i) => ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a)
    let Single := fun (i : Room) (G : Grid i) => ∀ j, (G.menu j).size = 1
    let actual := fun (t : Fin depth) (i : Room) (G : Grid i) =>
      G.labels = labels i ∧ G.law₀ = law i ∧ G.order = max (output t+moment+n+1) (N₀+3)+degree t ∧
      (∀ j, G.jacobian j = (fun _ => 1) ∧ G.weights j = (fun _ _ => density i j))
    let Rule := fun (t : Fin depth) (i : Room) (G : Grid i) => Fin (sheets i) → ↥(sites t i) →
      PositiveMomentRule (samplingProbability G.law₀) (φ i) (slots i)
    let original := fun (t : Fin depth) (i : Room) (G : Grid i) (rule : Rule t i G) => ∀ a j,
      (∑ b, G.law₀.real univ * (rule a j).weight b) = G.law₀.real univ ∧
      (∑ b, (G.law₀.real univ * (rule a j).weight b) • φ i ((rule a j).node b)) =
        ∫ θ, φ i θ ∂G.law₀
    ∀ (node : ∀ t i, Fin (sheets i) → ↥(sites t i) → Fin (slots i) → Kθ i)
      (trace : ∀ t i, Fin (sheets i) → ↥(sites t i) → Fin (slots i) →
        PolynomialMark (Fin 1) n (criticalDim n) → (Fin n → StrongDual ℝ X) →
        (M → Y) → (M → Y) → (M → Y) → (M → Y) → Prop),
    let retained := fun (t : Fin depth) (i : Room) (G : Grid i) (single : Single i G)
        (j : Fin (sheets i)) (a : ↥(sites t i)) (b : Fin (slots i)) =>
      let z := physicalLatticeSite (step t:ℝ) a.val
      let mark := singleHistoryMark ((G.menu j).mark (node t i j a b) ((d t:ℝ),z)) (single j)
      let field := (G.plan j).family (d t) z
      trace t i j a b mark (G.menu j).coordinate (field.realPosition (node t i j a b))
        (field.imagPosition (node t i j a b))
    let record := fun (t : Fin depth) (T : Tensor) (i : Room) (G : Grid i) (pol : Energy i G)
        (single : Single i G) (rule : Rule t i G) (j : Fin (sheets i)) (a : ↥(sites t i))
        (b : Fin (slots i)) (charge : ℝ) (f g : M → Y) =>
      let z := physicalLatticeSite (step t:ℝ) a.val
      (rule j a).node b = node t i j a b ∧
      charge = G.siteMass pol T (base t) (degree t) j (step t) (d t) (fun x => cut i x * χ i x)
        z (node t i j a b) ((rule j a).weight b) ∧ retained t i G single j a b f g
    let paid := fun (t : Fin depth) (T : Tensor) (layer : PhysicalBand n M)
        (G : ∀ i, Grid i) (pol : ∀ i, Energy i (G i))
        (single : ∀ i, Single i (G i)) (rules : ∀ i, Rule t i (G i)) =>
      (∀ i, (∀ a j, (rules i a j).node = node t i a j) ∧ original t i (G i) (rules i)) ∧
      ∃ (locate : Fin layer.count ↪ HistoryLayerLabels K compact sheets slots (step t))
        (body : Fin layer.count → Set M), ∀ p,
        let y := locate p
        let z := physicalLatticeSite (step t:ℝ) y.2.2.1.val
        (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
          tsupport (layer.primary.realPosition p) ⊆ body p ∧
          tsupport (layer.primary.imagPosition p) ⊆ body p ∧
          z ∈ closedBall (center y.1) (4*(u:ℝ)) ∧
          ∀ x ∈ body p, ‖site.chart (owner y.1) x-z‖ ≤ (d t:ℝ)*(2/h^par.β)) ∧
        layer.wavelength p = (d t:ℝ)^2 ∧
        ∃ (charge : ℝ) (f g : M → Y),
          charge ∈ Ioc (0:ℝ) (((step t:ℝ)/d t)^n * atom t) ∧
          layer.primary.realPosition p = Real.sqrt charge • f ∧
          layer.primary.imagPosition p = Real.sqrt charge • g ∧
          tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧
          cut y.1 z ≠ 0 ∧ record t T y.1 (G y.1) (pol y.1) (single y.1) (rules y.1)
            y.2.1 y.2.2.1 y.2.2.2 charge f g
    (∀ t : Fin depth, N₀+3 ≤ grade t.castSucc → need (output t) ≤ grade t.castSucc →
      8*(output t+1)+1+1 ≤ order → grade t.castSucc ≤ order →
      h ≤ (old t:ℝ) → (d t:ℝ)/(band t.castSucc:ℝ) ≤ ratio t →
      (d t:ℝ) ≤ (band t.castSucc:ℝ) → (band t.castSucc:ℝ) ≤ (v:ℝ) → (v:ℝ) ≤ 1 →
      ∀ i : Room, ∃ (G : Grid i) (pol : Energy i G) (single : Single i G),
      actual t i G ∧ ∃ rule : Rule t i G,
      (∀ a j, (rule a j).node = node t i a j) ∧
      ∀ T : Tensor, Priced site T (grade t.castSucc) (band t.castSucc)
        (if t.val = 0 then initial else 1) →
      let family := fun a => PhysicalStencil.fromPolynomialRule moment (coords (Kθ i))
        (step t) (χ i) (compact i) (rule a)
      let A := G.activeRoom pol T (base t) (degree t) (step t) (d t) (cut i) family
      (∀ a j, (rule a j).node = node t i a j) ∧ original t i G rule ∧
      (∀ p : A.Point, cut i (physicalLatticeSite (step t:ℝ) (A.code p).2.2) ≠ 0) ∧
      ∃ P : NormalPlan.{_,_,0} S site T (N₀+2) v (d t),
      P.owner = owner i ∧ P.mask = mask i ∧
      P.region = (site.chart (owner i)).symm '' (R i).support ∧
      (earlyNormalChartPrice atlas win (N₀+2):ℝ)*P.price ≤ |normal t| * h^(-par.η) ∧
      (Injective A.code ∧ ∀ p : A.Point, (A.code p).1 < count ∧ (A.code p).2.1 < cap) ∧
      (∀ p : A.Point,
        let z := physicalLatticeSite (step t:ℝ) (A.code p).2.2
        A.mass p ∈ Ioc (0:ℝ) (((step t:ℝ)/d t)^n * atom t) ∧
        IsClosed (A.body p) ∧ A.body p ⊆ P.region ∧
        tsupport (A.positions.realPosition p) ⊆ A.body p ∧
        tsupport (A.positions.imagPosition p) ⊆ A.body p ∧
        ∀ x ∈ A.body p, ‖site.chart P.owner x - z‖ ≤ (d t:ℝ)*(2/h^par.β)) ∧
      ForcingJet (output t) (d t) P.chart.domain P.chart.support
        (P.nominal - A.reading (site.chart P.owner)) (error t*h^(3*blockExponent stage/8192)) ∧
      ∀ p : A.Point, ∃ f g : M → Y,
        ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ f ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ g ∧
        tsupport f ⊆ A.body p ∧ tsupport g ⊆ A.body p ∧
        (∃ (j : Fin (sheets i)) (a : ↥(sites t i)) (b : Fin (slots i)),
          A.code p = ((Fintype.equivFin (Fin (sheets i)) j).val,b.val,a.val) ∧
          record t T i G pol single rule j a b (A.mass p) f g) ∧
        ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
          W.realField j = A.positions.realPosition p → W.imagField j = A.positions.imagPosition p →
          U.realField l = f → U.imagField l = g →
          SolvedColumn.{_,_,_,0} (W:=W) (T:=U) S par (output t) order 2 (credit t) L α (bill t)
            site (d t) P.owner j l (A.body p)) →
    ∃ (G : Fin depth → ∀ i, Grid i) (pol : ∀ t i, Energy i (G t i))
      (single : ∀ t i, Single i (G t i)) (rules : ∀ t i, Rule t i (G t i)),
      (∀ t i, actual t i (G t i) ∧ ∀ a j, (rules t i a j).node = node t i a j) ∧
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, paid i (T i.castSucc) (family i) (G i) (pol i) (single i) (rules i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates (compactPhysicalBook cost) U V Z (0:Fin 2).castSucc) := by
  intro depth N₀ grade output size start degree base credit bill atom error normal ratio old limit
    nn entry small h r s v band d step quote run χ K compact sites φ Grid Energy Single actual
    Rule original node trace retained record paid supply
  let C := ∑ t, |credit t|
  have funded (t) : credit t ≤ C := (le_abs_self _).trans
    (Finset.single_le_sum (f:=fun t => |credit t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t))
  unfold EntryForRoomsWith at entry
  obtain ⟨_,_,each⟩ := entry site sameAtlas sameWindow exponent small
  obtain ⟨_,orders⟩ := history_grade depth N₀ need
  have fitted (t : Fin depth) := (orders t).2.2.2.trans start
  have fundedRooms (t : Fin depth) (i : Room) := supply t (orders t).1 (orders t).2.1
    ((orders t).2.2.1.trans (fitted t)) (fitted t) (each t).1 (each t).2.1
    (each t).2.2.2.1.1 (each t).2.2.2.1.2.1 (each t).2.2.2.1.2.2.1 i
  let G : Fin depth → ∀ i, Grid i := fun t i => (fundedRooms t i).choose
  let pol : ∀ t i, Energy i (G t i) := fun t i => (fundedRooms t i).choose_spec.choose
  let single : ∀ t i, Single i (G t i) :=
    fun t i => (fundedRooms t i).choose_spec.choose_spec.choose
  have data (t : Fin depth) (i : Room) := (fundedRooms t i).choose_spec.choose_spec.choose_spec
  let rules : ∀ t i, Rule t i (G t i) := fun t i => (data t i).2.choose
  have ready (t : Fin depth) (i : Room) := (data t i).2.choose_spec
  refine ⟨G,pol,single,rules,fun t i => ⟨(data t i).1,(ready t i).1⟩,?_⟩
  let keep := fun t T layer => paid t T layer (G t) (pol t) (single t) (rules t)
  refine run keep ?_
  intro t rawGrade fittedNeed ample bounded T priced
  have installed :=
    measured_stencils atlas win par N₀ count cap overlap output bill atom error normal
      (fun _ => ((cost.mean 0).coefficient:ℝ)/2) ratio old limit entry site sameAtlas sameWindow exponent
      small t (nn t) owner center u inside mask partition many T (grade t.castSucc) order
      (if t.val = 0 then initial else 1) (credit t) C L α (funded t) moment (degree t) (base t)
      sheets slots cut interior Θ Kθ R support cover (G t) (pol t) (node t)
      (fun i => retained t i (G t i) (single t i)) (rules t) priced (fun i => (ready t i).2 T priced)
  exact ⟨installed.choose,⟨installed.choose_spec.1,installed.choose_spec.2.1⟩,
    installed.choose_spec.2.2⟩

#print axioms measured_stencil_gate
#print axioms measured_stencil_mean
end CriticalEmbedding.Feedback.PhysicalBand
