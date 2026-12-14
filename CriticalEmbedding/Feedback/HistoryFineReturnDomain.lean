import CriticalEmbedding.Feedback.HistoryCenterPlacement
import CriticalEmbedding.Feedback.HistoryCenterSpan
import CriticalEmbedding.Feedback.HistoryPhaseRegister

/-! # An affine solving domain for a single retained letter

View the entire receiving ball in the chart of the actual letter.
Its inverse image is the original physical ball. This makes the
owner phase affine everywhere it is used and keeps the original
cell in the support count after returning to the observing chart.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
variable {n stage : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)

theorem history_fine_return_domain (par : PhysicalFeedbackParameters n stage)
    {δ A : ℝ} (ep : 0 < δ) (big : 1 ≤ A) :
    ∃ limit : Pos,
    ∀ (site : MixedPhysicalSite Reg L n M) (collar : MaterialPhaseCollar site.atlas site.window),
    site.amplitude ≤ (limit:ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale:ℝ)*dist (site.chart i y) (site.chart i p) ≤ δ →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A*dist (site.chart i y) (site.chart i p)) →
    (∀ i, tsupport (site.atlas.part i) ⊆ site.window i) →
    let h := site.amplitude
    let e := blockExponent stage
    let u := 33*h^(e/2-e/640)/128
    ∀ (origin : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    2*materialGridRadius n mesh ≤ site.atlas.radius →
    ∀ (o i : L) (m : Fin n → ℤ) (point room : X) (d : Pos) (ξ : StrongDual ℝ X),
    let ob := site.chart o
    let own := site.chart i
    let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o m
    let z := nativeGridCenter (origin o) mesh m
    let Z := ball z (materialGridRadius n mesh)
    let domain := integerModeSolveOverlap ob own Z
    let phase := (collar.affine site.center site.scale i ξ (-(ξ point))).phase
    (d:ℝ) ≤ mesh → point ∈ closedBall room (4*u) →
    closedBall room (8*u) ⊆ own.target ∩ own.symm ⁻¹' site.window i →
    (∃ y ∈ mask, ob.symm y ∈ site.window i ∧ dist (own (ob.symm y)) point ≤ (d:ℝ)*(2/h^par.β)) →
    IsOpen domain ∧ domain ⊆ own.target ∧ domain ⊆ closedBall room (8*u) ∧
    own.symm '' domain = ob.symm '' Z ∧ own.symm '' domain ⊆ site.window i ∧
    ob.symm '' mask ⊆ own.symm '' domain ∧
    (∀ y ∈ own.symm '' domain, ob y ∈ closedBall z (materialGridRadius n mesh)) ∧
    ∀ x ∈ domain, phase ∘ (own.symm : X → M) =ᶠ[𝓝 x] fun y => ξ (y-point) := by
  obtain ⟨_,limit,work⟩ := history_center_span par ep big
  refine ⟨limit,?_⟩
  intro site collar small compare carried h e u origin mesh width size o i m point room d ξ
    ob own mask z Z domain phase fit core inside touch
  obtain ⟨y,hit,active,close⟩ := touch
  obtain ⟨_,_,_,_,short,_,bound⟩ := work h site.positive site.small small
  obtain ⟨diameter,step⟩ := bound mesh width
  have residence := (history_center_placement site (zero_le_one.trans big) compare carried
    origin mesh o m short diameter (step d fit) core inside hit active close).2.2
  have seen := physicalGrid_closedBall_observed site origin mesh o m ⟨y,hit⟩ size
  have target (x) (hx : x ∈ Z) : x ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (seen (ball_subset_closedBall hx))
  have live (x) (hx : x ∈ Z) := residence x (ball_subset_closedBall hx) (target x hx)
  have back (x) (hx : x ∈ domain) :
      ob (own.symm x) ∈ Z ∧ ob.symm (ob (own.symm x)) = own.symm x :=
    ⟨hx.2,ob.left_inv hx.1.2⟩
  have real : own.symm '' domain = ob.symm '' Z := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,back x hx⟩
    · rintro _ ⟨x,hx,rfl⟩
      have placed := (live x hx).1
      refine ⟨own (ob.symm x),⟨⟨own.map_source placed,?_⟩,?_⟩,own.left_inv placed⟩
      · rw [Set.mem_preimage,own.left_inv placed]
        exact ob.map_target (target x hx)
      · change ob (own.symm (own (ob.symm x))) ∈ Z
        rw [own.left_inv placed,ob.right_inv (target x hx)]
        exact hx
  have held : own.symm '' domain ⊆ site.window i := by
    rw [real]
    rintro _ ⟨x,hx,rfl⟩
    exact (live x hx).2.1
  refine ⟨isOpen_integerModeSolveOverlap ob own
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) _ _)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) _ _) isOpen_ball,
    fun _ hx => hx.1.1,?_,real,held,?_,?_,?_⟩
  · intro x hx
    have inRoom := (live _ (back x hx).1).2.2.1
    change own (ob.symm (ob (own.symm x))) ∈ closedBall room (8*u) at inRoom
    rwa [(back x hx).2,own.right_inv hx.1.1] at inRoom
  · rw [real]
    exact Set.image_mono (physicalGridSourceBody_ball site origin mesh o m)
  · rintro _ ⟨x,hx,rfl⟩
    exact ball_subset_closedBall (back x hx).1
  intro x hx
  have member := interior_subset (collar.protects i (held ⟨x,hx,rfl⟩))
  have germ := collar.affine_germ site.center site.scale i i ξ (-(ξ point)) x hx.1.1 member
  apply germ.trans
  filter_upwards [own.open_target.mem_nhds hx.1.1] with y hy
  change ξ (own (own.symm y)) + -ξ point = ξ (y-point)
  rw [own.right_inv hy,map_sub,sub_eq_add_neg]

#print axioms history_fine_return_domain

end CriticalEmbedding.Feedback.PhysicalBand
