import CriticalEmbedding.Feedback.GridSecondPrimaryDraw

/-!
# The signed material frequency of each retained label

The first coordinate of the joint coefficient table is the signed
frequency. Keep the angle and the physical width fixed while moving
the center. Use the price at the room scale for this derivative.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal Classical

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand Endpoint.PhysicalAngles

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Read the zeroth and first derivatives of a joint table on the
original slice. The other coordinates of the table can include both
Hessian forms and both ground vectors. -/
theorem joint_frequency_on_ball
    {Θ X V W : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m : ℕ} (first : 1 ≤ m) {u : Pos} {fee d : ℝ}
    {K : Set Θ} {θ : Θ} (node : θ ∈ K)
    {Z : Set X} {c : X} (inside : closedBall c (8*(u:ℝ)) ⊆ Z)
    {table : Θ × (ℝ × X) → V × W} (smooth : ContDiff ℝ ∞ table)
    (paid : WeightedJetBound m u {p | p.1 ∈ K ∧ p.2.2 ∈ Z} table fee)
    (draw : X → V)
    (same : ∀ z ∈ closedBall c (8*(u:ℝ)), (table (θ,(d,z))).1 = draw z)
    {z : X} (held : z ∈ closedBall c (4*(u:ℝ))) :
    ∀ x ∈ closedBall c (8*(u:ℝ)), ‖draw x‖ ≤ fee ∧
      ‖draw z - draw x‖ ≤ (fee/(u:ℝ))*dist z x := by
  let room := closedBall c (8*(u:ℝ))
  let line := ({θ} : Set Θ) ×ˢ (({d} : Set ℝ) ×ˢ room)
  let atPoint := fun x : X ↦ (θ,(d,x))
  have hit : z ∈ room :=
    closedBall_subset_closedBall (by linarith only [u.property] : 4*(u:ℝ) ≤ 8*(u:ℝ)) held
  have convex : Convex ℝ line :=
    (convex_singleton θ).prod ((convex_singleton d).prod (convex_closedBall c _))
  have price (p) (hp : p ∈ line) : ‖fderiv ℝ table p‖ ≤ fee/(u:ℝ) := by
    have key : p.1 = θ := hp.1
    have bound := paid.2 1 first p ⟨key.symm ▸ node,inside hp.2.2⟩
    rw [le_div_iff₀ u.property,mul_comm]
    simpa only [pow_one,norm_iteratedFDeriv_one] using bound
  intro x hx
  have low := paid.2 0 (Nat.zero_le _) (atPoint x) ⟨node,inside hx⟩
  rw [pow_zero,one_mul,norm_iteratedFDeriv_zero] at low
  have move := convex.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ ↦ smooth.differentiable (by simp) p) price
    (show atPoint x ∈ line from ⟨rfl,rfl,hx⟩)
    (show atPoint z ∈ line from ⟨rfl,rfl,hit⟩)
  rw [← same x hx,← same z hit]
  refine ⟨(norm_fst_le (table (atPoint x))).trans low,?_⟩
  have span : ‖atPoint z - atPoint x‖ = dist z x := by
    change ‖(θ-θ,(d-d,z-x))‖ = dist z x
    simp [Prod.norm_def,dist_eq_norm]
  rw [span] at move
  exact (norm_fst_le (table (atPoint z)-table (atPoint x))).trans move

#print axioms joint_frequency_on_ball

universe uRoom uM uIdx uTest
variable {Tag : Type*} {Test : Type uTest} [Fintype Tag] [Fintype Test] {n q : ℕ}
  {M : Type uM} {idx : Type uIdx} {S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
  {raw : ℕ → Pos} {metric : Pos} {required : HistoryFloor}
  {r k : ℕ} {plan : SpatialGridPriceBook}

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Install the actual signs read by the draw at the lattice sites.
The same address carries its table price and its two weighted fields.
The resulting owner and frequency conditions hold on the installed
cover, with the original three velocity windows. -/
theorem MenuReceipt.primary_letters
    (material : ℕ) (firstOrder : 1 ≤ material) (spatial : ℝ)
    (menu : HistoryMenu Tag Test)
    (schedule : (i : ℕ) → (Fin i → StageQuote) → ℕ → PrimaryDrawQuote) :
    let before := fun (i : ℕ) (past : Fin i → StageQuote) (a : ℕ) ↦
      let bill := schedule i past a
      let sz := bill.size
      let P := earlySampling (q:=q) j dual basis ag geometry i (loss i)
      let first := (primary_draw_cover.{uRoom,uM,uIdx,uTest} (M:=M) (L:=idx) P
        (loss i).dimension (loss i).exponent bill.positive sz.maxSheet sz.maxSlot sz.overlap).choose
      let second := (history_observed_primary (M:=M) (L:=idx) P bill.positive (samplingGrade i)
        bill.freq bill.base bill.atom bill.nonnegative).choose
      (⟨min (first:ℝ) (second:ℝ),lt_min first.property second.property⟩ : Pos)
    let sizes := fun i past a ↦ (schedule i past a).size
    let extra := HistoryMenu.withPrimaryGate menu before
    let inner := HistoryMenu.withGridCount extra n (Fintype.card idx) sizes
    MenuReceipt (q:=q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit inner) required r k plan →
    let past := plan.quoteHistory r
    let bill := schedule r past k
    let sz := bill.size
    let levels := sz.levels
    let roomCap := normalRegionCount n (Fintype.card idx) sz.overlap
    let count := samplingGridCountRate n ((levels*roomCap)*sz.maxSheet*sz.maxSlot)
      2 (loss r).dimension (loss r).exponent
    let par := samplingAt (q:=q) j dual basis ag geometry plan r
    let τ := par.β+par.η
    let e := blockExponent r
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let order := quarticFeedbackOrder m depth
    let R := fun i ↦ (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ:=Reg) («ι»:=idx) (q:=q) (M:=M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    let cap := fundedCap (q:=q) j dual basis ag geometry collar plan r
    (∀ t, ChargedSamplingPrice (q:=q) j dual basis ag geometry collar
      (orders r) (loss r) r plan (menu r past k t)) ∧
    PaidModes (q:=q) j dual basis ag geometry r m (plan.inverse r) (plan.seed r) cap ∧
    ∀ (site : MixedPhysicalSite Reg idx n M) (atlas : site.atlas = ag)
      (window : site.window = geometry.window), site.amplitude ≤ cap →
    let own : MaterialPhaseCollar site.atlas site.window := by
      rw [atlas,window]
      exact collar
    let h := site.amplitude
    let s := fun t : Fin levels ↦ (h^(e/4096))^t.val
    let d := fun t : Fin levels ↦ (⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let step := fun t ↦ (⟨(d t:ℝ)*h^par.β,mul_pos (d t).property
      (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    ∀ {cnt : ℕ} {Room : Type uRoom} [Fintype Room] (index : Fin cnt ≃ Room)
      (owner : Room → idx) (center : Room → X) (u : Pos),
      (u:ℝ) = 33*h^(e/2-e/640)/128 →
      (∀ a, ball (center a) (8*(u:ℝ)) ⊆ (site.chart (owner a)).target) →
      (∀ x, (Finset.univ.filter (fun a ↦ x ∈ tsupport
        (materialPhysicalBump (site.chart (owner a)) (center a) u))).card ≤ sz.overlap) →
    ∀ (K : Room → Set X) (compact : ∀ a, IsCompact (K a)) (sheets slots : Room → ℕ),
      (∀ a, sheets a ≤ sz.maxSheet) → (∀ a, slots a ≤ sz.maxSlot) →
    ∀ family : Fin levels → PhysicalBand n M,
    let label := fun t ↦ HistoryLayerLabels K compact sheets slots (step t)
    let bank := fun t ↦ HistoryLayerLabels (fun a ↦ K (index a)) (fun a ↦ compact (index a))
      (fun a ↦ sheets (index a)) (fun a ↦ slots (index a)) (step t)
    let signed := fun t (y : label t) (ξ : StrongDual ℝ X) (f g : M → Y) ↦
      let ob := site.chart (owner y.1)
      let z := physicalLatticeSite (step t:ℝ) y.2.2.1.val
      0 ≤ bill.base t ∧ ‖ξ‖ ≤ bill.freq ∧
        SlowPair order (registeredPrimaryWidth (d t)) z ξ (ball (center y.1) (8*(u:ℝ)))
          (f ∘ (ob.symm : X → M)) (g ∘ (ob.symm : X → M)) (bill.base t*h^(-par.η))
    ∀ (Θ : ∀ t, label t → Type*) [∀ t y, NormedAddCommGroup (Θ t y)]
      [∀ t y, NormedSpace ℝ (Θ t y)]
      (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (angles : ∀ t y, Set (Θ t y)) (node : ∀ t y, Θ t y)
      (zone : ∀ t, label t → Set X)
      (table : ∀ t y, Θ t y × (ℝ × X) → StrongDual ℝ X × V)
      (draw : ∀ t, label t → X → StrongDual ℝ X),
    (∀ t y, node t y ∈ angles t y ∧
      closedBall (center y.1) (8*(u:ℝ)) ⊆ zone t y ∧
      ContDiff ℝ ∞ (table t y) ∧
      WeightedJetBound material u {p | p.1 ∈ angles t y ∧ p.2.2 ∈ zone t y}
        (table t y) spatial ∧
      ∀ x ∈ closedBall (center y.1) (8*(u:ℝ)),
        (table t y (node t y,((d t:ℝ),x))).1 = draw t y x) →
    ∀ keep : ∀ t, label t → StrongDual ℝ X → ℝ → (M → Y) → (M → Y) → Prop,
    (∀ t, ∃ (locate : Fin (family t).count ↪ label t) (body : Fin (family t).count → Set M),
      ∀ a,
        let y := locate a
        let z := physicalLatticeSite (step t:ℝ) y.2.2.1.val
        (IsClosed (body a) ∧ body a ⊆ site.window (owner y.1) ∧
          tsupport ((family t).primary.realPosition a) ⊆ body a ∧
          tsupport ((family t).primary.imagPosition a) ⊆ body a ∧
          z ∈ closedBall (center y.1) (4*(u:ℝ)) ∧
          ∀ x ∈ body a, ‖site.chart (owner y.1) x-z‖ ≤ (d t:ℝ)*(2/h^par.β)) ∧
        (family t).wavelength a = (d t:ℝ)^2 ∧
        ∃ (w : ℝ) (f g : M → Y), w ∈ Ioc (0:ℝ) (((step t:ℝ)/d t)^n*bill.atom t) ∧
          (family t).primary.realPosition a = Real.sqrt w • f ∧
          (family t).primary.imagPosition a = Real.sqrt w • g ∧
          tsupport f ⊆ body a ∧ tsupport g ⊆ body a ∧
          signed t y (draw t y z) f g ∧ keep t y (draw t y z) w f g) →
    let U := total family s
    ∃ slot : ∀ t, Fin (family t).count ↪ bank t,
      let ix := historyRetainedIndex family slot
      let room := fun a ↦ index (ix a).2.1
      let src := fun a ↦ owner (room a)
      let point := fun a ↦ physicalLatticeSite (step (ix a).1:ℝ) (ix a).2.2.2.1.val
      let readAt := fun a ↦ draw (ix a).1 (⟨room a,(ix a).2.2⟩ : label (ix a).1)
      let ξ := fun a ↦ readAt a (point a)
      (∀ t a, (family t).wavelength a = (d t:ℝ)^2) ∧
      ∃ cover : MixedPrimaryCover site U,
        let offset := fun a ↦ -(ξ a (point a))
        let φ := historyPad (fun a ↦
          (own.affine site.center site.scale (src a) (ξ a) (offset a)).phase) 0
        let tune := historyPad (wave family) 1
        let live := site.withMaterialPhases φ tune
        let placed := historyInstalledCover φ tune cover
        let v : Pos := ⟨Real.sqrt (h^(e+2*par.β)),Real.sqrt_pos.mpr
          (Real.rpow_pos_of_pos site.positive _)⟩
        cover.source = src ∧ (∀ a, cover.primary a = Sum.inl a.val) ∧
        cover.countRate = count.coefficient ∧ (cover.loss:ℝ) = (count.loss:ℝ)*τ ∧
        placed.countRate ≤ (plan.seed r).primaryCount.coefficient ∧
        (placed.loss:ℝ) ≤ ((plan.seed r).primaryCount.loss:ℝ)*τ ∧
        (∀ a, point a ∈ (live.chart (src a)).target ∧
          point a ∈ closedBall (center (room a)) (4*(u:ℝ)) ∧
          (∀ x ∈ (live.chart (placed.source a)).symm '' placed.body a,
            x ∈ live.window (src a) ∧
            ‖live.chart (src a) x-point a‖ ≤ (d (ix a).1:ℝ)*(2/h^par.β)) ∧
          ∀ x ∈ closedBall (center (room a)) (8*(u:ℝ)), ‖readAt a x‖ ≤ spatial ∧
            ‖ξ a-readAt a x‖ ≤ (spatial/(u:ℝ))*dist (point a) x) ∧
        (∀ a,
          let t := (ix a).1
          let y := (⟨room a,(ix a).2.2⟩ : label t)
          let body := (site.chart (src a)).symm '' cover.body a
          point a ∈ closedBall (center (room a)) (4*(u:ℝ)) ∧
          (∀ x ∈ body, x ∈ site.window (src a) ∧ ‖site.chart (src a) x-point a‖ ≤
            (d t:ℝ)*(2/h^par.β)) ∧
          U.weight.wavelength a = (d t:ℝ)^2 ∧ U.label a = sampledPrimaryLabel a ∧
          ∃ (w : ℝ) (f g : M → Y), w ∈ Ioc (0:ℝ) (((step t:ℝ)/d t)^n*bill.atom t) ∧
            U.weight.realField a = Real.sqrt (s t) • Real.sqrt w • f ∧
            U.weight.imagField a = Real.sqrt (s t) • Real.sqrt w • g ∧
            tsupport f ⊆ body ∧ tsupport g ⊆ body ∧
            signed t y (ξ a) f g ∧ keep t y (ξ a) w f g) ∧
        ∀ (i : Fin 3) b z, z ∈ site.obs b →
          live.observedVelocityWindow U b (quarticFeedbackSourceOrder m depth i) v (book.2 0) τ 0 z := by
  intro before sizes extra inner receipt past bill sz levels roomCap count par τ e m depth order
    R cost book cap
  obtain ⟨charged,modes,purchase⟩ := MenuReceipt.primary_draw (q:=q)
    j dual basis ag geometry collar menu schedule receipt
  refine ⟨charged,modes,?_⟩
  intro site atlas window eligible own h s d step cnt Room finite index owner center u radius
    inside many K compact sheets slots hs ha family label bank signed
    Θ normΘ spaceΘ V normV spaceV angles node zone table draw joint keep samples U
  let retained := fun t (y : label t) (ξ : StrongDual ℝ X) w (f g : M → Y) ↦
    ξ = draw t y (physicalLatticeSite (step t:ℝ) y.2.2.1.val) ∧ keep t y ξ w f g
  have applyDraw := purchase site atlas window eligible index owner center u radius inside
    many K compact sheets slots hs ha family retained
  have paid := applyDraw (by
    intro t
    obtain ⟨locate,body,fields⟩ := samples t
    refine ⟨locate,body,?_⟩
    intro a y z
    obtain ⟨hits,clock,w,f,g,bound,re,im,sf,sg,slow,extra⟩ := fields a
    exact ⟨hits,clock,w,f,g,bound,re,im,sf,sg,draw t y z,slow,rfl,extra⟩)
  obtain ⟨slot,paid⟩ := paid
  refine ⟨slot,?_⟩
  intro ix room src point readAt ξ
  obtain ⟨scheduled,cover,letter,source,primary,amount,actual,price,lossPaid,
    record,velocity⟩ := paid
  have same : letter = ξ := by
    funext a
    obtain ⟨_,_,_,_,w,f,g,_,_,_,_,_,_,equal,_⟩ := record a
    exact equal
  subst letter
  refine ⟨scheduled,cover,?_⟩
  intro offset φ tune live placed v
  refine ⟨source,primary,amount,actual,price,lossPaid,?_,?_,velocity⟩
  · intro a
    let t := (ix a).1
    let y := (⟨room a,(ix a).2.2⟩ : label t)
    obtain ⟨hit,nearby,_⟩ := record a
    obtain ⟨angle,region,reg,purchased,agrees⟩ := joint t y
    have atSite := closedBall_subset_ball
      (by linarith only [u.property] : 4*(u:ℝ) < 8*(u:ℝ)) hit
    refine ⟨inside (room a) atSite,hit,?_,
      joint_frequency_on_ball firstOrder angle region reg purchased (draw t y) agrees hit⟩
    change ∀ x ∈ (site.chart (cover.source a)).symm '' cover.body a, _
    rw [source]
    exact nearby
  intro a t y body
  obtain ⟨hit,nearby,tuned,tag,w,f,g,bound,re,im,sf,sg,slow,_,extra⟩ := record a
  exact ⟨hit,nearby,tuned,tag,w,f,g,bound,re,im,sf,sg,slow,extra⟩

#print axioms MenuReceipt.primary_letters

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
