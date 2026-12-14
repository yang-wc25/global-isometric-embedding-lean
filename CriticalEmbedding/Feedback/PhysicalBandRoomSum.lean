import CriticalEmbedding.Feedback.PhysicalBandSampling
import CriticalEmbedding.Feedback.LayerFromRooms

/-! Put the occupied samples of different chart rooms on one ordered list.
The list represents the original fields and the corrected columns with
the same indices. The unweighted Gaussian pair is used before squaring. -/

noncomputable section
open Set Function Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

structure PhysicalSampleRoom (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] where
  Point : Type*
  [finite : Fintype Point]
  positions : GlobalSamplingPrimary Point n M
  mass : Point → ℝ
  code : Point → ℕ × ℕ × (Fin n → ℤ)
  body : Point → Set M

attribute [instance] PhysicalSampleRoom.finite

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

def PhysicalSampleRoom.reading (A : PhysicalSampleRoom n M)
    (e : OpenPartialHomeomorph M X) (z : X) : ChartForm X :=
  ∑ a : A.Point, A.mass a • A.positions.chartMean e a z

namespace SpatialGaussianFamily
variable {k : ℕ} {«ι» I P : Type*} {S : Type} [Fintype «ι»] [Fintype I] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
  (r d : {s:ℝ//0<s}) (W : CriticalEmbedding.E n → ℝ)
  (family : I → PhysicalStencil (samplingProbability G.law₀) n r)
local notation "kept" => G.paidPoints pol T C degree r d W family

def activeRoom : PhysicalSampleRoom n M where
  Point := ↥kept
  positions := {
    realPosition := fun p => (G.stencilPrimary r d family).realPosition p.val
    imagPosition := fun p => (G.stencilPrimary r d family).imagPosition p.val
    realSmooth := fun p => (G.stencilPrimary r d family).realSmooth p.val
    imagSmooth := fun p => (G.stencilPrimary r d family).imagSmooth p.val }
  mass p := G.stencilMass pol T C degree r d W family p.val
  code p := ((Fintype.equivFin I p.val.1).val,p.val.2.2.val,p.val.2.1.val)
  body p := G.stencilBody r d family p.val

local notation "room₀" => G.activeRoom pol T C degree r d W family

theorem active_room_reading :
    (room₀).reading (site.chart i) = G.paidGrid pol T C degree r d W family := rfl

theorem active_room_indices {L : ℕ} (count : ∀ a, (family a).count = L) :
    Injective (room₀).code ∧
    ∀ p : (room₀).Point, ((room₀).code p).1 < Fintype.card I ∧ ((room₀).code p).2.1 < L := by
  constructor
  · change Injective (fun x : ↥kept => ((Fintype.equivFin I x.val.1).val,x.val.2.2.val,x.val.2.1.val))
    intro x y e
    change ((Fintype.equivFin I x.val.1).val,x.val.2.2.val,x.val.2.1.val) =
        ((Fintype.equivFin I y.val.1).val,y.val.2.2.val,y.val.2.1.val) at e
    have same : x.val.1 = y.val.1 := (Fintype.equivFin I).injective (Fin.ext (congrArg Prod.fst e))
    apply Subtype.ext
    apply PhysicalStencil.index_injective family
    have tail := congrArg Prod.snd e
    exact Prod.ext same tail
  · intro p
    exact ⟨(Fintype.equivFin I p.val.1).isLt,p.val.2.2.isLt.trans_eq (count _)⟩

#print axioms active_room_reading
#print axioms active_room_indices

theorem active_room_rows {scale R atom : ℝ} (hs : 0 < scale)
    (cap : ∀ a, (d:ℝ) ≤ (G.plan a).cap)
    (cover : ∀ a, tsupport (family a).cut ⊆ «D».domain)
    (active : ∀ a, «D».domain ⊆ (G.plan a).tube.centerWindow)
    (radius : ∀ a, scale ≤ |G.radius a d|)
    (window : ∀ a, ∀ v ∈ tsupport (G.menu a).cutoff, ‖v‖ ≤ R)
    (weights : ∀ p, G.stencilMass pol T C degree r d W family p ∈ Icc (0:ℝ) (((r:ℝ)/d)^n * atom)) :
    ∀ p : (room₀).Point,
    let z := physicalLatticeSite (r:ℝ) ((room₀).code p).2.2
    W z ≠ 0 ∧ (room₀).mass p ∈ Ioc (0:ℝ) (((r:ℝ)/d)^n * atom) ∧
      IsClosed ((room₀).body p) ∧ (room₀).body p ⊆ site.window i ∧
      tsupport ((room₀).positions.realPosition p) ⊆ (room₀).body p ∧
      tsupport ((room₀).positions.imagPosition p) ⊆ (room₀).body p ∧
      ∀ x ∈ (room₀).body p, ‖site.chart i x - z‖ ≤ (d:ℝ)*(R/scale) := by
  intro p z
  have geo := G.stencil_body_spec r d family cap cover active p.val
  have pos := lt_of_le_of_ne (weights p.val).1 (Finset.mem_filter.mp p.property).2.symm
  exact ⟨(G.paid_point_active pol T C degree r d W family p).1,⟨pos,(weights p.val).2⟩,
    geo.1,geo.2.1,geo.2.2.1,geo.2.2.2.1,fun x hx =>
      (G.stencil_body_distance r d family hs cap cover active radius window p.val x hx).1⟩

#print axioms active_room_rows
end SpatialGaussianFamily

namespace PhysicalSampleRoom
variable {cnt : ℕ} (rooms : Fin cnt → PhysicalSampleRoom n M)
abbrev Slots := Σ a, (rooms a).Point
abbrev Count := Fintype.card (Slots rooms)
def locate : Fin (Count rooms) ≃ Slots rooms := (Fintype.equivFin _).symm
def room (p : Fin (Count rooms)) : Fin cnt := (locate rooms p).1
def slot (p : Fin (Count rooms)) : (rooms (room rooms p)).Point := (locate rooms p).2
def label (p : Fin (Count rooms)) : ℕ × ℕ × (Fin n → ℤ) :=
  (rooms (room rooms p)).code (slot rooms p)
def charge (p : Fin (Count rooms)) : ℝ := (rooms (room rooms p)).mass (slot rooms p)
def footprint (p : Fin (Count rooms)) : Set M := (rooms (room rooms p)).body (slot rooms p)

def raw : GlobalSamplingPrimary (Fin (Count rooms)) n M where
  realPosition p := (rooms (room rooms p)).positions.realPosition (slot rooms p)
  imagPosition p := (rooms (room rooms p)).positions.imagPosition (slot rooms p)
  realSmooth p := (rooms (room rooms p)).positions.realSmooth (slot rooms p)
  imagSmooth p := (rooms (room rooms p)).positions.imagSmooth (slot rooms p)

def weight (d : Pos) (U : GlobalSamplingPrimary (Fin (Count rooms)) n M) : QuarticWeight n M where
  count := Count rooms
  mean := fun _ => 0
  realField := U.realPosition
  imagField := U.imagPosition
  meanSmooth := contMDiff_const
  realSmooth := U.realSmooth
  wavelength := fun _ => (d:ℝ)^2

def nominal (d : Pos) := weight rooms d (raw rooms)
def band (d : Pos) : PhysicalBand n M where
  count := Count rooms
  primary := raw rooms
  wavelength := fun _ => (d:ℝ)^2
  normals := 0
  field := Fin.elim0

theorem distinct (unique : ∀ i, Injective (rooms i).code) :
    Injective (fun p => (room rooms p,label rooms p)) := by
  have inj : Injective (fun p : Slots rooms => (p.1,(rooms p.1).code p.2)) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have same : i = j := congrArg Prod.fst eq
    subst j
    exact congrArg (fun z : (rooms i).Point => (⟨i,z⟩ : Slots rooms)) (unique i (congrArg Prod.snd eq))
  exact inj.comp (locate rooms).injective

theorem read_room (d : Pos) (a : Fin cnt) (e : OpenPartialHomeomorph M X) (z : X) :
    (∑ p : Fin (Count rooms) with room rooms p = a,
      charge rooms p • bandGram (nominal rooms d) p e z) = (rooms a).reading e z := by
  let f := fun p : Slots rooms =>
    if p.1 = a then (rooms p.1).mass p.2 • (rooms p.1).positions.chartMean e p.2 z else 0
  rw [Finset.sum_filter]
  change (∑ p, f (locate rooms p)) = _
  rw [(locate rooms).sum_comp f,Fintype.sum_sigma]
  rw [Finset.sum_eq_single a]
  · simp only [f,if_true,reading]
  · intro b _ ne
    simp only [f,if_neg ne,Finset.sum_const_zero]
  · intro h
    exact (h (Finset.mem_univ a)).elim

#print axioms distinct
#print axioms read_room

open CriticalEmbedding.Feedback.PhysicalBand
open IsManifold
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {idx : Type*} [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] {stage J : ℕ} {v d : {s:ℝ//0<s}}
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M}
  {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)}

universe uVisit

/-- Apply the installed room theorem to the single flattened list.
Each supplied Hermite pair keeps the index and wavelength of the
corresponding nominal pair. The finite sum is reconstructed here. -/
theorem layer
    (P : Fin cnt → NormalPlan S site T J v d)
    (par : PhysicalFeedbackParameters n stage) (N order : ℕ)
    (radius C L α quote : ℝ)
    (U : GlobalSamplingPrimary (Fin (Count rooms)) n M)
    (size sheets angles : ℕ) (step : Pos) (K R atom H fee E₀ : ℝ)
    (names : ∀ i, Injective (rooms i).code ∧ ∀ p : (rooms i).Point,
      ((rooms i).code p).1 < sheets ∧ ((rooms i).code p).2.1 < angles)
    (rows : ∀ i, ∀ p : (rooms i).Point,
      let z := physicalLatticeSite (step:ℝ) ((rooms i).code p).2.2
      (rooms i).mass p ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n*atom) ∧
      IsClosed ((rooms i).body p) ∧ (rooms i).body p ⊆ (P i).region ∧
      tsupport ((rooms i).positions.realPosition p) ⊆ (rooms i).body p ∧
      tsupport ((rooms i).positions.imagPosition p) ⊆ (rooms i).body p ∧
      ∀ x ∈ (rooms i).body p, ‖site.chart (P i).owner x - z‖ ≤ (d:ℝ)*(R/site.amplitude^par.β))
    (live : ∀ p, tsupport (U.realPosition p) ⊆ footprint rooms p ∧
      tsupport (U.imagPosition p) ⊆ footprint rooms p)
    (fine : (step:ℝ) ≤ d) (small : (d:ℝ) ≤ 1) (nr : 0 ≤ R) (na : 0 ≤ atom)
    (partition : ∀ x, (∑ i, (P i).mask x) = 1)
    (overlap : ∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤ size)
    (columns : ∀ p : Fin (Count rooms), SolvedColumn.{_,_,_,uVisit}
      (W:=nominal rooms d) (T:=weight rooms d U) S par N order radius C L α K
      site d (P (room rooms p)).owner p p (footprint rooms p))
    (hn : 0 ≤ H) (en : 0 ≤ E₀)
    (cap : ∀ i, (normalMeanChartPrice site J:ℝ)*(P i).price ≤ H)
    (reserve : (size:ℝ)*H ≤ fee * site.δ^(-1:ℝ))
    (smooth : ∀ i, ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target) :
    let r := site.amplitude^(3*blockExponent stage/8192)
    let E₁ := (size:ℝ)*(forcingTransitionPrice (site.transition N) N * E₀)
    gridCoefficient n N K size sheets angles R atom E₁ (site.transition N) ≤ quote →
    (∀ i, ForcingJet N d (P i).chart.domain (P i).chart.support
      ((P i).nominal - (rooms i).reading (site.chart (P i).owner)) (E₀*r)) →
    ∃ fields : Fin cnt → QuarticMeanField n M, (∀ i, RoomRead (P i) (fields i)) ∧
      let result := ((band rooms d).measured (weight rooms d U) id U.imagSmooth (charge rooms)).withNormals fields
      Nonempty (LocalNormals S site result J v fee) ∧
      SolvedGrid.{uVisit,_,_,0} S par N order radius C L α quote site T d result := by
  intro r E₁ budget localError
  have entry (p : Fin (Count rooms)) := rows (room rooms p) (slot rooms p)
  have bound (p : Fin (Count rooms)) := (names (room rooms p)).2 (slot rooms p)
  refine layer_from_rooms P par N order radius C L α quote
    (band rooms d) (nominal rooms d) (weight rooms d U) id id (raw rooms).imagSmooth U.imagSmooth
    (charge rooms) (fun p => (entry p).1.1.le)
    (room rooms) (fun p => (label rooms p).1) (fun p => (label rooms p).2.1)
    (fun p => (label rooms p).2.2) size sheets angles
    (footprint rooms) step K R atom H fee E₀ (distinct rooms (fun i => (names i).1))
    (fun p => (bound p).1) (fun p => (bound p).2)
    (fun p => (entry p).2.1) (fun p => (entry p).2.2.1)
    (fun p => ⟨(entry p).2.2.2.1,(entry p).2.2.2.2.1⟩) live fine small nr na partition overlap
    ?_ (fun p => (entry p).1.2) columns hn en cap reserve smooth budget ?_
  · intro p x hx j
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ j).trans ((entry p).2.2.2.2.2 x hx)
  · intro i e
    change ForcingJet N d (P i).chart.domain (P i).chart.support
      ((P i).nominal - fun z => ∑ p : Fin (Count rooms) with room rooms p = i,
        charge rooms p • bandGram (nominal rooms d) p e z) (E₀*r)
    have same := funext (read_room rooms d i e)
    rw [same]
    exact localError i

#print axioms layer
end PhysicalSampleRoom
end CriticalEmbedding.Endpoint
