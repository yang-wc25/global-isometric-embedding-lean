import CriticalEmbedding.Feedback.PhysicalMeasuredLayer
import CriticalEmbedding.Feedback.PhysicalRetainedSupport
import CriticalEmbedding.Feedback.PhysicalHistorySupport
import CriticalEmbedding.Feedback.PhysicalOriginalAngles

/-! Realize all rooms at once. One positive rule per original site
serves every occupied point. The measured pair retains its original
node, pre-normalization mass and profiles in that same rule. -/

noncomputable section
open Set Function Metric IsManifold Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint.PhysicalSampleRoom
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n stage depth : ℕ} {M idx Room : Type*} [Fintype idx] [DecidableEq idx] [Fintype Room]
  [TopologicalSpace M] [ChartedSpace (E n) M] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,E n) M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Tensor" => SymmetricTensorSection (I:=𝓘(ℝ,X)) (M:=M)
local notation "Address" => ℕ × ℕ × (Fin n → ℤ)

open PhysicalAngles SpatialGaussianFamily GaussianPrimary
variable {k : ℕ}
theorem measured_stencils
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n stage) (N₀ count cap overlap : ℕ)
    (grade : Fin depth → ℕ) (bill atom error normal fee ratio : Fin depth → ℝ)
    (old : Fin depth → Pos) (limit : Pos)
    (entry : EntryForRoomsWith.{0,0,0} atlas win par N₀ grade
      (fun _ => normalRegionCount n (Fintype.card idx) overlap) (fun _ => count) (fun _ => cap)
      bill (fun _ => 2) atom error normal fee ratio old limit)
    (site : MixedPhysicalSite (ℕ⊕ℕ) idx n M)
    (sameAtlas : site.atlas = atlas) (sameWindow : site.window = win.window)
    (exponent : site.exponent = blockExponent stage+2*par.β)
    (small : site.amplitude ≤ (limit:ℝ))
    (t : Fin depth) (nn : 0 ≤ atom t)
    (owner : Room → idx) (center : Room → X) (u : Pos)
    (inside : ∀ i, ball (center i) (32*(u:ℝ)) ⊆ (site.chart (owner i)).target)
    (mask : Room → M → ℝ) (partition : ∀ x, ∑ i, mask i x = 1)
    (many : ∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap)
    (T : Tensor) (before order : ℕ) (target credit C L α : ℝ) (funded : credit ≤ C)
    (q degree : ℕ) (base : ℝ)
    (sheets slots : Room → ℕ) (cut : Room → X → ℝ)
    (interior : ∀ i z, cut i z ≠ 0 → z ∈ closedBall (center i) (4*(u:ℝ)))
    (Θ : Room → Type) [∀ i, NormedAddCommGroup (Θ i)] [∀ i, NormedSpace ℝ (Θ i)]
    [∀ i, FiniteDimensional ℝ (Θ i)] [∀ i, MeasurableSpace (Θ i)] [∀ i, BorelSpace (Θ i)]
    (Kθ : ∀ i, Set (Θ i))
    (R : ∀ i, NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
    (support : ∀ i, (R i).support = closedBall (center i) (8*(u:ℝ)))
    (cover : ∀ i, (z : (R i).domain) → PhysicalMeanCover (R i) z.1 z.2 (Kθ i))
    (G : ∀ i, SpatialGaussianFamily (site:=site) (i:=owner i) (cover i) (Fin (sheets i)))
    (pol : ∀ i j, GaussianSourcePlan.EnergyAgreement ((G i).plan j) ((G i).measureData j)) :
    let h := site.amplitude
    let J := N₀+2
    let N := grade t
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h t.val,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let quote := earlyLayerQuote atlas win N (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom t) (error t)
    let χ := fun i => flightWindow (center i) u
    let K := fun i => tsupport (χ i)
    let compact := fun i => flight_window_compact (center i) u
    let sites := fun i => physicalLatticeSites (K i) (compact i) step
    let φ := fun i => polynomialMoments (polynomialMomentExponent (σ:=Axes (Θ i)) q) (coords (Kθ i))
    let Rule := fun i => Fin (sheets i) → ↥(sites i) →
      PositiveMomentRule (samplingProbability (G i).law₀) (φ i) (slots i)
    let original := fun i (r : Rule i) => ∀ a j,
      (∑ b, (G i).law₀.real univ * (r a j).weight b) = (G i).law₀.real univ ∧
      (∑ b, ((G i).law₀.real univ * (r a j).weight b) • φ i ((r a j).node b)) =
        ∫ θ, φ i θ ∂(G i).law₀
    ∀ (node : ∀ i, Fin (sheets i) → ↥(sites i) → Fin (slots i) → Kθ i)
      (retained : ∀ i, Fin (sheets i) → ↥(sites i) → Fin (slots i) → (M → Y) → (M → Y) → Prop),
    let record := fun i (r : Rule i) (j : Fin (sheets i)) (a : ↥(sites i)) (b : Fin (slots i))
        (m : ℝ) (f g : M → Y) =>
      let z := physicalLatticeSite (step:ℝ) a.val
      (r j a).node b = node i j a b ∧
      m = (G i).siteMass (pol i) T base degree j step d (fun x => cut i x * χ i x)
        z (node i j a b) ((r j a).weight b) ∧ retained i j a b f g
    ∀ rules : ∀ i, Rule i,
    Priced site T before w target →
    (∀ i : Room,
      let r := rules i
      let family := fun a => PhysicalStencil.fromPolynomialRule q (coords (Kθ i)) step (χ i) (compact i) (r a)
      let A := (G i).activeRoom (pol i) T base degree step d (cut i) family
      (∀ a j, (r a j).node = node i a j) ∧ original i r ∧
      (∀ p : A.Point, cut i (physicalLatticeSite (step:ℝ) (A.code p).2.2) ≠ 0) ∧
      ∃ P : NormalPlan.{_,_,0} S site T J v d,
      P.owner = owner i ∧ P.mask = mask i ∧
      P.region = (site.chart (owner i)).symm '' (R i).support ∧
      (earlyNormalChartPrice atlas win J:ℝ)*P.price ≤ |normal t| * h^(-par.η) ∧
      (Injective A.code ∧ ∀ p : A.Point, (A.code p).1 < count ∧ (A.code p).2.1 < cap) ∧
      (∀ p : A.Point,
        let z := physicalLatticeSite (step:ℝ) (A.code p).2.2
        A.mass p ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom t) ∧
        IsClosed (A.body p) ∧ A.body p ⊆ P.region ∧
        tsupport (A.positions.realPosition p) ⊆ A.body p ∧
        tsupport (A.positions.imagPosition p) ⊆ A.body p ∧
        ∀ x ∈ A.body p, ‖site.chart P.owner x - z‖ ≤ (d:ℝ)*(2/h^par.β)) ∧
      ForcingJet N d P.chart.domain P.chart.support
        (P.nominal - A.reading (site.chart P.owner)) (error t*h^(3*blockExponent stage/8192)) ∧
      ∀ p : A.Point, ∃ f g : M → Y,
        ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ f ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ g ∧
        tsupport f ⊆ A.body p ∧ tsupport g ⊆ A.body p ∧
        (∃ (j : Fin (sheets i)) (a : ↥(sites i)) (b : Fin (slots i)),
          A.code p = ((Fintype.equivFin (Fin (sheets i)) j).val,b.val,a.val) ∧
          record i r j a b (A.mass p) f g) ∧
        ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
          W.realField j = A.positions.realPosition p → W.imagField j = A.positions.imagPosition p →
          U.realField l = f → U.imagField l = g →
          SolvedColumn.{_,_,_,0} (W:=W) (T:=U) S par N order 2 credit L α (bill t)
            site d P.owner j l (A.body p)) →
    ∃ layer : PhysicalBand n M,
      (∀ i, (∀ a j, (rules i a j).node = node i a j) ∧ original i (rules i)) ∧
      (∃ (locate : Fin layer.count ↪ HistoryLayerLabels K compact sheets slots step)
        (body : Fin layer.count → Set M), ∀ p,
        let y := locate p
        let z := physicalLatticeSite (step:ℝ) y.2.2.1.val
        (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
          tsupport (layer.primary.realPosition p) ⊆ body p ∧
          tsupport (layer.primary.imagPosition p) ⊆ body p ∧
          z ∈ closedBall (center y.1) (4*(u:ℝ)) ∧
          ∀ x ∈ body p, ‖site.chart (owner y.1) x-z‖ ≤ (d:ℝ)*(2/h^par.β)) ∧
        layer.wavelength p = (d:ℝ)^2 ∧
        ∃ (m : ℝ) (f g : M → Y),
          m ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom t) ∧
          layer.primary.realPosition p = Real.sqrt m • f ∧
          layer.primary.imagPosition p = Real.sqrt m • g ∧
          tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧
          cut y.1 z ≠ 0 ∧ record y.1 (rules y.1) y.2.1 y.2.2.1 y.2.2.2 m f g) ∧
      Nonempty (LocalNormals S site layer J v (fee t)) ∧
      SolvedGrid.{0,_,_,0} S par N order 2 C L α quote site T d layer := by
  intro h J N v w d step quote χ K compact sites φ Rule original node retained record rules priced valid
  let Labels := HistoryLayerLabels K compact sheets slots step
  let name := drawAddress K compact sheets slots step
  let trace := fun (y : Labels) (m : ℝ) (f g : M → Y) =>
    cut y.1 (physicalLatticeSite (step:ℝ) y.2.2.1.val) ≠ 0 ∧
    record y.1 (rules y.1) y.2.1 y.2.2.1 y.2.2.2 m f g
  let keep := fun (i : Room) (code : Address) (m : ℝ) (_ : Set M) (f g : M → Y) =>
    physicalLatticeSite (step:ℝ) code.2.2 ∈ closedBall (center i) (4*(u:ℝ)) ∧
    ∃ y : Labels, name y = (i,code) ∧ trace y m f g
  obtain ⟨layer,⟨address,unique,raw⟩,normals,solved⟩ := measured_layer (S:=S) atlas win par N₀
    count cap overlap grade bill atom error normal fee ratio old limit entry site sameAtlas sameWindow
    exponent small t nn owner center u inside mask partition many T before order target credit C L α
    funded keep priced (fun i => by
      let family := fun a => PhysicalStencil.fromPolynomialRule q (coords (Kθ i)) step
        (χ i) (compact i) (rules i a)
      let A := (G i).activeRoom (pol i) T base degree step d (cut i) family
      obtain ⟨_,_,live,P,own,part,region,paid,code,rows,accuracy,columns⟩ := valid i
      rw [support i] at region
      refine ⟨A,P,own,part,region,paid,code,rows,accuracy,?_⟩
      intro p
      obtain ⟨f,g,sf,sg,tf,tg,⟨j,a,b,eq,kept⟩,column⟩ := columns p
      have hit := live p
      refine ⟨f,g,sf,sg,tf,tg,⟨interior i _ hit,⟨i,j,a,b⟩,Prod.ext rfl eq.symm,?_,kept⟩,column⟩
      rw [eq] at hit
      exact hit)
  obtain ⟨locate,body,closed⟩ := measured_support par site owner center u d step K compact sheets slots
    layer count cap (atom t) trace address unique raw
  refine ⟨layer,fun i => ⟨(valid i).1,(valid i).2.1⟩,⟨locate,body,?_⟩,normals,solved⟩
  intro p
  exact ⟨(closed p).1,(closed p).2.2⟩

#print axioms measured_stencils
end CriticalEmbedding.Endpoint.PhysicalSampleRoom
