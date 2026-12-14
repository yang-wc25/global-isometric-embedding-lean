import CriticalEmbedding.Feedback.PhysicalPrepaidLayer
import CriticalEmbedding.Feedback.PhysicalRegionMultiplicity
import CriticalEmbedding.Feedback.PhysicalColumnPrice

/-! The prepaid layer consumes one installed result per original label.
The inserted pair is retained at the same address and multiplied by
the square root of its true mass. The size of the room cover is not
an input to the uniform cost. -/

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

theorem measured_layer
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
    (keep : Room → Address → ℝ → Set M → (M → Y) → (M → Y) → Prop) :
    let h := site.amplitude
    let J := N₀+2
    let N := grade t
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w : Pos := ⟨bandWidth par depth h t.val,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let quote := earlyLayerQuote atlas win N (bill t)
      (normalRegionCount n (Fintype.card idx) overlap) count cap 2 (atom t) (error t)
    Priced site T before w target →
    (∀ i : Room, ∃ A : PhysicalSampleRoom.{_,0} n M, ∃ P : NormalPlan.{_,_,0} S site T J v d,
      P.owner = owner i ∧ P.mask = mask i ∧
      P.region = (site.chart (owner i)).symm '' closedBall (center i) (8*(u:ℝ)) ∧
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
        tsupport f ⊆ A.body p ∧ tsupport g ⊆ A.body p ∧ keep i (A.code p) (A.mass p) (A.body p) f g ∧
        ∀ (W U : QuarticWeight n M) (j : Fin W.count) (l : Fin U.count),
          W.realField j = A.positions.realPosition p → W.imagField j = A.positions.imagPosition p →
          U.realField l = f → U.imagField l = g →
          SolvedColumn.{_,_,_,0} (W:=W) (T:=U) S par N order 2 credit L α (bill t)
            site d P.owner j l (A.body p)) →
    ∃ layer : PhysicalBand n M,
      (∃ address : Fin layer.count → Room × Address, Injective address ∧
        ∀ p, let a := address p
        layer.wavelength p = (d:ℝ)^2 ∧ a.2.1 < count ∧ a.2.2.1 < cap ∧
        ∃ (m : ℝ) (body : Set M) (f g : M → Y),
          m ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n * atom t) ∧
          layer.primary.realPosition p = Real.sqrt m • f ∧
          layer.primary.imagPosition p = Real.sqrt m • g ∧
          IsClosed body ∧ body ⊆ site.window (owner a.1) ∧ tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
          (∀ x ∈ body, ‖site.chart (owner a.1) x - physicalLatticeSite (step:ℝ) a.2.2.2‖ ≤
            (d:ℝ)*(2/h^par.β)) ∧ keep a.1 a.2 m body f g) ∧
      Nonempty (LocalNormals S site layer J v (fee t)) ∧
      SolvedGrid.{0,_,_,0} S par N order 2 C L α quote site T d layer := by
  intro h J N v w d step quote priced provide
  unfold EntryForRoomsWith at entry
  obtain ⟨_,_,each⟩ := entry site sameAtlas sameWindow exponent small
  obtain ⟨_,_,_,_,run⟩ := each t
  choose data plans valid using provide
  let index : Fin (Fintype.card Room) ≃ Room := (Fintype.equivFin _).symm
  let rooms := data ∘ index
  let P := plans ∘ index
  have good i := valid (index i)
  obtain ⟨sum,few⟩ := installed_region_partition site owner center u mask overlap
    inside partition many index P (fun i => (good i).2.1) (fun i => (good i).2.2.1)
  let record := fun i (p : (rooms i).Point) (f g : M → Y) =>
    tsupport f ⊆ (rooms i).body p ∧ tsupport g ⊆ (rooms i).body p ∧
    keep (index i) ((rooms i).code p) ((rooms i).mass p) ((rooms i).body p) f g
  have names (i : Fin (Fintype.card Room)) := (good i).2.2.2.2.1
  have rows (i : Fin (Fintype.card Room)) := (good i).2.2.2.2.2.1
  obtain ⟨U,held,fields,_,normals,solved⟩ := run rooms P order 2 C L α names rows (by norm_num)
    nn sum few record (fun i p => by
      obtain ⟨f,g,sf,sg,tf,tg,stored,column⟩ := (good i).2.2.2.2.2.2.2 p
      refine ⟨f,g,sf,sg,tf,tg,⟨tf,tg,stored⟩,?_⟩
      intro W V j l re im realEq imagEq
      exact (column W V j l re im realEq imagEq).mono le_rfl funded le_rfl)
    (fun i => (good i).2.2.2.1) (fun i => (priced i).smooth)
    (fun i => (good i).2.2.2.2.2.2.1)
  let layer := ((band rooms d).measured (weight rooms d U) id U.imagSmooth (charge rooms)).withNormals fields
  refine ⟨layer,?_,normals,solved⟩
  let address := fun p : Fin (Count rooms) => (index (room rooms p),label rooms p)
  refine ⟨address,?_,?_⟩
  · intro p q eq
    apply distinct rooms (fun i => (names i).1)
    have short := congrArg (fun x : Room × Address => x.2) eq
    have same := congrArg (fun x : Room × Address => x.1) eq
    exact Prod.ext (index.injective same) short
  intro p a
  let j := room rooms p
  let r := slot rooms p
  obtain ⟨mass,closed,covered,_,_,close⟩ := rows j r
  refine ⟨rfl,((names j).2 r).1,((names j).2 r).2,charge rooms p,footprint rooms p,
    U.realPosition p,U.imagPosition p,mass,rfl,rfl,closed,?_,
    (held p).1,(held p).2.1,?_,(held p).2.2⟩
  · rw [← show (P j).owner = owner a.1 from (good j).1]
    exact covered.trans (P j).body
  · rw [← show (P j).owner = owner a.1 from (good j).1]
    exact close

#print axioms measured_layer
end CriticalEmbedding.Endpoint.PhysicalSampleRoom
