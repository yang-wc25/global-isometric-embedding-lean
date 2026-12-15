import CriticalEmbedding.Feedback.FreshBandChargedRoom
import CriticalEmbedding.Feedback.PhysicalMeasuredLayer

noncomputable section
open Set Function Metric IsManifold Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PhysicalSampleRoom
open CriticalEmbedding.Endpoint.SpatialGaussianFamily CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.NewBatch08 GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.Feedback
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
local notation "Address₀" => ℕ × ℕ × (Fin n → ℤ)


local notation "SiteK" => MixedPhysicalSite (ℕ⊕ℕ) idx n M
local notation "MarkK" => PolynomialMark (Fin 1) n (criticalDim n)
variable {k ℓ:ℕ}

/-- Data attached *inside* the chosen position. The provenance relation
may record the actual node, its weight, the pivot and the signed equation. -/
def broadRoomKeep (site:SiteK) (par:PhysicalFeedbackParameters n stage)
    (owner:Room→idx) (center:Room→X) (u d:Pos)
    (N:∀i,NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
    (freq right:ℝ) (fee solution:Fin (ℓ+1)→ℝ) (initial:ℝ) (grades:ℕ→ℕ)
    (source:Room→Address₀→ℝ→MarkK→BroadTrace n→Prop)
    (i:Room) (address:Address₀) (wt:ℝ) (_:Set M) (f g:M→Y) : Prop :=
  broadKeptAt (site:=site) (i:=owner i) par (N i) (center i) (u:ℝ)
    ((d:ℝ)*site.amplitude^par.β) d freq right fee solution initial grades (source i) address wt f g

/-- An injective address and both real fields at exactly the same mass.
No new support or phase is chosen after solving the mean equation. -/
def broadBandKeep (site:SiteK) (par:PhysicalFeedbackParameters n stage)
    (owner:Room→idx) (d:Pos) (count cap:ℕ) (atom:ℝ)
    (keep:Room→Address₀→ℝ→Set M→(M→Y)→(M→Y)→Prop)
    (layer:PhysicalBand n M) : Prop :=
  let h := site.amplitude
  let step : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
  ∃ address : Fin layer.count → Room × Address₀, Injective address ∧
    ∀ p, let a := address p
    layer.wavelength p = (d:ℝ)^2 ∧ a.2.1 < count ∧ a.2.2.1 < cap ∧
    ∃ (m : ℝ) (body : Set M) (f g : M → Y),
      m ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom) ∧
      layer.primary.realPosition p = Real.sqrt m • f ∧
      layer.primary.imagPosition p = Real.sqrt m • g ∧
      IsClosed body ∧ body ⊆ site.window (owner a.1) ∧ tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
      (∀ x ∈ body, ‖site.chart (owner a.1) x - physicalLatticeSite (step:ℝ) a.2.2.2‖ ≤
        (d:ℝ)*(2/h^par.β)) ∧ keep a.1 a.2 m body f g

/-- Before making a layer, every active point carries the same
unreweighted pair supplied by broad_charged_room. -/
def broadRoomSupply (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (site:SiteK) (par:PhysicalFeedbackParameters n stage)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (owner:Room→idx) (center:Room→X) (mask:Room→M→ℝ)
    (T:Tensor) (J N order count cap:ℕ) (u v d:Pos)
    (normal atom error credit L α bill:ℝ)
    (keep:Room→Address₀→ℝ→Set M→(M→Y)→(M→Y)→Prop) : Prop :=
  let h := site.amplitude
  let step : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
  ∀ i : Room, ∃ A : PhysicalSampleRoom.{_,0} n M, ∃ P : NormalPlan.{_,_,0} S site T J v d,
      P.owner = owner i ∧ P.mask = mask i ∧
      P.region = (site.chart (owner i)).symm '' closedBall (center i) (8*(u:ℝ)) ∧
      (earlyNormalChartPrice atlas win J:ℝ)*P.price ≤ |normal| * h^(-par.η) ∧
      (Injective A.code ∧ ∀ p : A.Point, (A.code p).1 < count ∧ (A.code p).2.1 < cap) ∧
      (∀ p : A.Point,
        let z := physicalLatticeSite (step:ℝ) (A.code p).2.2
        A.mass p ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom) ∧
        IsClosed (A.body p) ∧ A.body p ⊆ P.region ∧
        tsupport (A.positions.realPosition p) ⊆ A.body p ∧
        tsupport (A.positions.imagPosition p) ⊆ A.body p ∧
        ∀ x ∈ A.body p, ‖site.chart P.owner x - z‖ ≤ (d:ℝ)*(2/h^par.β)) ∧
      ForcingJet N d P.chart.domain P.chart.support
        (P.nominal - A.reading (site.chart P.owner)) (error*h^(3*blockExponent stage/8192)) ∧
      ∀ p : A.Point, ∃ f g : M → Y,
        ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ f ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ g ∧
        tsupport f ⊆ A.body p ∧ tsupport g ⊆ A.body p ∧ keep i (A.code p) (A.mass p) (A.body p) f g ∧
        ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
          W.realField j = A.positions.realPosition p → W.imagField j = A.positions.imagPosition p →
          U.realField l = f → U.imagField l = g →
          SolvedColumn.{_,_,_,0} (W:=W) (T:=U) S par N order 2 credit L α bill
            site d P.owner j l (A.body p)

theorem broad_charged_layer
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
    (charts:∀i,NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
    (freq right:ℝ) (charges solution:Fin (ℓ+1)→ℝ) (initial:ℝ) (grades:ℕ→ℕ)
    (source:Room→Address₀→ℝ→MarkK→BroadTrace n→Prop) :
    let h := site.amplitude
    let J := N₀+2
    let N := grade t
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h t.val,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let quote := earlyLayerQuote atlas win N (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom t) (error t)
    let keep:=broadRoomKeep site par owner center u d charts freq right charges solution initial grades source
    Priced site T before w target →
    broadRoomSupply (S:=S) site par atlas win owner center mask T J N order count cap
      u v d (normal t) (atom t) (error t) credit L α (bill t) keep →
    ∃ layer : PhysicalBand n M,
      broadBandKeep site par owner d count cap (atom t) keep layer ∧
      Nonempty (LocalNormals S site layer J v (fee t)) ∧
      SolvedGrid.{0,_,_,0} S par N order 2 C L α quote site T d layer := by
  intro h J N v w d step quote keep priced provide
  exact measured_layer (S:=S) atlas win par N₀ count cap overlap grade bill atom error normal fee ratio
    old limit entry site sameAtlas sameWindow exponent small t nn owner center u inside mask partition
    many T before order target credit C L α funded keep priced provide


def broadInstalledKeep (site:SiteK) (par:PhysicalFeedbackParameters n stage)
    (owner:Room→idx) (d:Pos) (count cap overlap:ℕ) (atom:ℝ)
    (keep:Room→Address₀→ℝ→Set M→(M→Y)→(M→Y)→Prop)
    (layer:PhysicalBand n M) : Prop :=
  let h := site.amplitude
  let step : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
  ∃ address : Fin layer.count → Room × Address₀, Injective address ∧
  ∃ mass : Fin layer.count → ℝ, ∃ body : Fin layer.count → Set M,
  ∃ f g : Fin layer.count → M → Y,
    (∀ p, let a := address p
      layer.wavelength p = (d:ℝ)^2 ∧ a.2.1 < count ∧ a.2.2.1 < cap ∧
      mass p ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom) ∧
      layer.primary.realPosition p = Real.sqrt (mass p) • f p ∧
      layer.primary.imagPosition p = Real.sqrt (mass p) • g p ∧
      IsClosed (body p) ∧ body p ⊆ site.window (owner a.1) ∧
      tsupport (f p) ⊆ body p ∧ tsupport (g p) ⊆ body p ∧
      (∀ x ∈ body p, ‖site.chart (owner a.1) x - physicalLatticeSite (step:ℝ) a.2.2.2‖ ≤
        (d:ℝ)*(2/h^par.β)) ∧ keep a.1 a.2 (mass p) (body p) (f p) (g p)) ∧
    ∀ x : M, ((Finset.univ.filter (fun p => x ∈ body p)).card:ℝ) ≤
      ((((Fintype.card idx * freshObserverCount n * overlap)*count*cap : ℕ):ℝ)*7^n) *
        h^(-((2:ℝ)*n*par.β))

/-- Count the support of the very two retained positions, not a new
family of dominating packets. -/
theorem broad_charged_count (site:SiteK) (par:PhysicalFeedbackParameters n stage)
    (owner:Room→idx) (center:Room→X) (u d:Pos)
    (charts:∀i,NormalMeanChart S k site.reference (site.chart (owner i)) site.σ)
    (freq right:ℝ) (fee solution:Fin (ℓ+1)→ℝ) (initial:ℝ) (grades:ℕ→ℕ)
    (source:Room→Address₀→ℝ→MarkK→BroadTrace n→Prop)
    (count cap overlap:ℕ) (atom:ℝ) (layer:PhysicalBand n M)
    (small : site.amplitude ≤ 1)
    (narrow : (d:ℝ)*(2/site.amplitude^par.β) ≤ (u:ℝ))
    (inside : ∀ i, ball (center i) (32*(u:ℝ)) ⊆ (site.chart (owner i)).target)
    (many : ∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap)
    (kept : broadBandKeep site par owner d count cap atom
      (broadRoomKeep site par owner center u d charts freq right fee solution initial grades source) layer) :
    broadInstalledKeep site par owner d count cap overlap atom
      (broadRoomKeep site par owner center u d charts freq right fee solution initial grades source) layer := by
  classical
  let h := site.amplitude
  let step : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
  obtain ⟨address,inj,paid⟩ := kept
  let K := fun i => closedBall (center i) (4*(u:ℝ))
  let compact : ∀ i, IsCompact (K i) := fun i => isCompact_closedBall (center i) _
  let slots := fun i : Room => physicalLatticeSites (K i) (compact i) step
  choose mass body f g ready using (fun p => (paid p).2.2.2)
  refine ⟨address,inj,mass,body,f,g,
    fun p => ⟨(paid p).1,(paid p).2.1,(paid p).2.2.1,ready p⟩,?_⟩
  have actual (p : Fin layer.count) :
      let a := address p
      let z := physicalLatticeSite (step:ℝ) a.2.2.2
      z ∈ K a.1 ∧ body p ⊆ site.window (owner a.1) ∧
        ∀ x ∈ body p, ‖site.chart (owner a.1) x-z‖ ≤ (d:ℝ)*(2/h^par.β) := by
    intro a z
    obtain ⟨_,_,_,_,incl,_,_,reach,slot⟩ := ready p
    exact ⟨slot.1,incl,reach⟩
  let pack : Fin layer.count → (Σ i : Room, Fin count × ↥(slots i) × Fin cap) := fun p =>
    let a := address p
    ⟨a.1,⟨a.2.1,(paid p).2.1⟩,⟨a.2.2.2,
      (mem_physicalLatticeSites (K a.1) (compact a.1) step a.2.2.2).mpr (actual p).1⟩,⟨a.2.2.1,(paid p).2.2.1⟩⟩
  let back : (Σ i : Room, Fin count × ↥(slots i) × Fin cap) → Room × Address₀ :=
    fun p => (p.1,p.2.1.val,p.2.2.2.val,p.2.2.1.val)
  have mono : Injective pack := fun _ _ ht => inj (congrArg back ht)
  exact broad_retained_count site layer owner center u d par.beta_pos.le small narrow
    overlap count cap inside many (fun _ => count) (fun _ => cap) (fun _ => ⟨le_rfl,le_rfl⟩)
    K compact body ⟨pack,mono⟩ (fun p => ⟨(actual p).2.1,(actual p).1,(actual p).2.2⟩)

#print axioms broad_charged_layer
#print axioms broad_charged_count
end CriticalEmbedding.Feedback.PhysicalBand
end
