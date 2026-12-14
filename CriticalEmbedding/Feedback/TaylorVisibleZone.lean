import CriticalEmbedding.Feedback.PhysicalPrimaryDraw
import CriticalEmbedding.Feedback.HistoryRetainedVisibility
import CriticalEmbedding.Feedback.HistoryReferenceCoefficients

/-! # Visible tests on the entire primary lattice

The multiplicity of the installed bumps pays for all visible neighbours
of an arbitrary lattice label, before removing any zero masses. The
fixed fine endpoint gives the same signed coefficient bounds for all
later words, even if no retained wavelength realizes the endpoint.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Endpoint Installation CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint.PhysicalAngles
set_option backward.isDefEq.respectTransparency false

universe uRoom uBank
variable {n stage levels : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype L]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ (CriticalEmbedding.E n)

/-- The radius and count use the actual band schedule, the room indexing
bijection and the chart used to freeze each word at its first letter. -/
theorem taylor_visible_zone_count (par : PhysicalFeedbackParameters n stage)
    (A : ℝ) (big : 1 ≤ A) (maxSheet maxSlot overlap : ℕ) :
    ∃ entry : Pos,
    ∀ (site : MixedPhysicalSite (ℕ⊕ℕ) L n M), site.amplitude ≤ (entry:ℝ) →
    let h := site.amplitude
    let e := blockExponent stage
    let halo := ((A+1)*2)*h^(e/2-par.β)
    let d := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let step := fun t => (⟨(d t:ℝ)*h^par.β,mul_pos (d t).property
      (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let roomCap := normalRegionCount n (Fintype.card L) overlap
    let cap := ⌈∑ t : Fin levels, ((roomCap*maxSheet*maxSlot:ℕ):ℝ)*
      (2*(halo/(step t:ℝ))+5)^n⌉₊
    ∀ {cnt : ℕ} {Room : Type uRoom} [Fintype Room] (index : Fin cnt ≃ Room)
      (owner : Room → L) (center : Room → X) (u : Pos),
    (u:ℝ) = 33*h^(e/2-e/640)/128 →
    (∀ i, ball (center i) (8*(u:ℝ)) ⊆ (site.chart (owner i)).target) →
    (∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
    ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i)),
    (∀ i, K i ⊆ closedBall (center i) (16*(u:ℝ))) →
    ∀ (sheets slots : Room → ℕ),
    (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
    let bank := fun t => HistoryLayerLabels (fun i => K (index i)) (fun i => compact (index i))
      (fun i => sheets (index i)) (fun i => slots (index i)) (step t)
    let Key := Σ t : Fin levels, bank t
    let src := fun a : Key => owner (index a.2.1)
    let point := fun a : Key => physicalLatticeSite (step a.1:ℝ) a.2.2.2.1.val
    0 ≤ halo ∧ halo ≤ (u:ℝ) ∧
      ∀ (active : Key → Set X) (a : Key),
        (historyVisibleZone site.chart src point active halo a).card ≤ cap := by
  obtain ⟨entry,ready⟩ := history_cluster_collar par (δ:=1) one_pos A big
  refine ⟨entry,?_⟩
  intro site small h e halo d step roomCap cap cnt Room finite index owner center u width
    inside many K compact inner sheets slots hs ha bank Key src point
  have nn : 0 ≤ halo := mul_nonneg (by linarith only [big] : 0 ≤ (A+1)*2)
    (Real.rpow_nonneg site.positive.le _)
  have short : halo ≤ (u:ℝ) := by
    rw [width]
    exact (ready h site.positive small).2.1
  refine ⟨nn,short,?_⟩
  intro active
  have ball₄ (i : Room) : closedBall (center i) (4*(u:ℝ)) ⊆
      (site.chart (owner i)).target :=
    (closedBall_subset_ball (by linarith only [u.property] :
      4*(u:ℝ) < 8*(u:ℝ))).trans (inside i)
  let bump := fun i => materialPhysicalBump (site.chart (owner i)) (center i) u
  have bound := history_chart_overlap site owner center u bump overlap ball₄
    (fun _ _ hit close => materialPhysicalBump_one _ _ _ hit close) many
  have few (b : L) (x : X) :
      (Finset.univ.filter (fun i => owner (index i) = b ∧ dist x (center (index i)) ≤ (u:ℝ))).card ≤ overlap := by
    refine le_trans ?_ (bound b x)
    refine Finset.card_le_card_of_injOn index ?_ index.injective.injOn
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  let origin := fun (a : Key) (i : L) => site.chart i ((site.chart (src a)).symm (point a))
  exact history_layer_neighbors (fun i => owner (index i)) (fun i => center (index i)) u
    overlap few (fun i => K (index i)) (fun i => compact (index i)) (fun i => inner (index i))
    (fun i => sheets (index i)) (fun i => slots (index i)) maxSheet maxSlot
    (fun i => hs (index i)) (fun i => ha (index i)) step halo nn short origin
    (historyVisibleZone site.chart src point active halo)
    (fun _ _ hit => (Finset.mem_filter.mp hit).2.2.2)

#print axioms taylor_visible_zone_count

/-- Every angular event uses this same measured frequency. The arguments
other than the angle are fixed when the two-coordinate law is applied. -/
theorem taylor_visible_frequency {Θ V : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (table : Θ × (ℝ × X) → Cov × V) (smooth : ContDiff ℝ ∞ table)
    (d : ℝ) (cross : X → X) (z : X) :
    Measurable (fun θ : Θ =>
      (table (θ,(d,cross z))).1.comp (fderiv ℝ cross z)) := by
  have read : Continuous (fun θ : Θ => (table (θ,(d,cross z))).1) :=
    (smooth.continuous.comp (continuous_id.prodMk (continuous_const (y:=(d,cross z))))).fst
  exact (read.clm_comp (continuous_const (y:=fderiv ℝ cross z))).measurable

#print axioms taylor_visible_frequency

/-- Two different coordinates always have the required signed size.
The fast scale is selected before the word and need not occur in it. -/
theorem taylor_visible_coefficients (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    {bank : Fin levels → Type uBank} :
    let Key := Σ t, bank t
    let ref := h^(blockExponent stage+2*par.β)
    let wave := fun a : Key => (bandWidth par levels h (a.1.val+1))^2
    ∀ m : Key →₀ ℤ, 2 ≤ m.support.card → (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4 →
      let coeff := fun a : Key => (m a:ℝ)*(ref/wave a)
      (∀ a ∈ m.support, 0 < ref ∧ ref ≤ wave a ∧
        h^(2*par.β) ≤ |coeff a| ∧ |coeff a| ≤ 4) ∧
      (∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b) ∧
      ∀ gain : ℝ, gain*(h^(2*par.β))^n*h^par.η = gain*h^par.detLoss := by
  intro Key ref wave m two mass coeff
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp two
  obtain ⟨_,_,paid,rate⟩ := history_reference_coefficients par positive hp small m
    ⟨a,ha⟩ mass (fun j => j.1.val+1) wave (fun j _ => j.1.isLt) (fun _ _ => rfl) true
  exact ⟨paid,⟨a,ha,b,hb,ne⟩,rate⟩

#print axioms taylor_visible_coefficients

/-- Recover the signed full-word test needed by the carrier purchase.
Use the first occurrence in the surviving tuple, including its own
chart as the domain of every pulled-back covector. -/
theorem taylor_visible_words (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) {bank : Fin levels → Type uBank} [∀ t, Fintype (bank t)]
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (halo : ℝ) :
    let h := site.amplitude
    let ref := h^(blockExponent stage+2*par.β)
    let Key := Σ t, bank t
    let width := fun b : Key => bandWidth par levels h (b.1.val+1)
    ∀ (owner : Key → L) (point : Key → X) (active : Key → Set X)
      (pencil : Key → Cov → Matrix (Fin n) (Fin n) ℝ)
      (Θ : Key → Type*) (letter : ∀ b, Θ b → X → Cov) (node : ∀ b, Θ b),
    let chart := fun a => site.chart (owner a)
    let zone := historyVisibleZone site.chart owner point active halo
    let freq := fun (l : Fin 4 → Key) (b : Key) (θ : Θ b) =>
      let cross := ((chart b) : M → X) ∘ ((chart (l 0)).symm : X → M)
      (letter b θ (cross (point (l 0)))).comp (fderiv ℝ cross (point (l 0)))
    (∀ m : Key →₀ ℤ, 2 ≤ m.support.card → (∑ b ∈ m.support, |(m b:ℝ)|) ≤ 4 →
      (∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) →
      ∃ l : Fin 4 → Key, (∀ i, l i ∈ m.support) ∧
        h^par.detLoss < |(pencil (l 0) (∑ b ∈ m.support,
          ((m b:ℝ)*(ref/(width b)^2)) • freq l b (node b))).det|) →
    let draw := fun b => letter b (node b)
    let frozen := fun a b =>
      let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
      (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
    ∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ b ∈ full.support, |(full b:ℝ)|) ≤ 4 →
      (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
      ∃ a ∈ full.support,
        let coeff := fun b : Key => (full b:ℝ)*(ref/(width b)^2)
        (∀ b ∈ full.support, 0 < ref ∧ ref ≤ (width b)^2 ∧
          h^(2*par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
        h^par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det| := by
  intro h ref Key width owner point active pencil Θ letter node chart zone freq avoid
    draw frozen full two mass nearby
  obtain ⟨l,hit,gap⟩ := avoid full two mass nearby
  have cost := taylor_visible_coefficients (bank:=bank) par positive site.positive site.small
    full two mass
  exact ⟨l 0,hit 0,cost.1,gap⟩

#print axioms taylor_visible_words
end CriticalEmbedding.Feedback.PhysicalBand
end
