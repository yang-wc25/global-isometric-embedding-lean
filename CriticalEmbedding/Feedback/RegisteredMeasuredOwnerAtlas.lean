import CriticalEmbedding.Feedback.RegisteredPreparedCenters
import CriticalEmbedding.Feedback.RegisteredPaidNormalRoom

/-! Original measured rooms for the history layer. The finite indexing,
cut fee, chart transitions, and true inverse are obtained on the original
site, without replacing its partition, reference, window or charge. -/
noncomputable section
open Set Function Metric Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8300
set_option backward.isDefEq.respectTransparency false

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [T2Space M] [IsManifold 𝓘(ℝ,E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,E n) M]
    [CompactSpace M] {idx : Type*} [Fintype idx]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Model" => E n
local notation "Out" => E k
local notation "Pos" => {a:ℝ // 0<a}
local notation "IM" => 𝓘(ℝ,Model)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M

/-- The larger aperture is chosen *before* the actual amplitude. -/
theorem registered_owner_width (stage : ℕ) {h : ℝ} (hp : 0 < h) :
    66*Real.sqrt (h^(blockExponent stage-blockExponent stage/320)) =
      256*(33*h^(blockExponent stage/2-blockExponent stage/640)/128) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
  rw [show (blockExponent stage-blockExponent stage/320)*((1:ℝ)/2) =
    blockExponent stage/2-blockExponent stage/640 by ring]
  ring

private theorem registered_owner_transitions
    (ag : BufferedScalarAtlas idx n M) (win : idx → Set M)
    (closed : ∀ i, IsClosed (win i)) (inside : ∀ i, win i ⊆ (ag.chart i).source) (J : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (site : Site), site.atlas = ag → site.window = win →
    (∀ i, site.obs i ⊆ CenteredGaussianMenu.sourceInterior site i) →
    ∀ i j z, z ∈ site.obs i → (site.chart i).symm z ∈ (site.chart j).source →
      site.chart j ((site.chart i).symm z) ∈ site.obs j → ∀ m, 1 ≤ m → m ≤ J →
      ‖iteratedFDeriv ℝ m ((site.chart j : M→Model) ∘ (site.chart i).symm) z‖ ≤ A^m := by
  let K := fun j i => (ag.chart i) '' (win j ∩ win i)
  have compact (j i) : IsCompact (K j i) :=
    ((closed j).inter (closed i)).isCompact.image_of_continuousOn
      ((ag.chart i).continuousOn.mono (inter_subset_right.trans (inside i)))
  have into (j i) : K j i ⊆ (ag.chart i).target ∩ (ag.chart i).symm ⁻¹' (ag.chart j).source := by
    rintro _ ⟨x,⟨hx,hi⟩,rfl⟩
    refine ⟨(ag.chart i).map_source (inside i hi),?_⟩
    rw [mem_preimage,(ag.chart i).left_inv (inside i hi)]
    exact inside j hx
  obtain ⟨A,hA,serve⟩ := exists_finite_nativeTransition_power_bound ag.chart
    ag.smoothChart K compact into J
  refine ⟨A,hA,?_⟩
  intro site ha hw seen i j z hz src live m h₁ hJ
  subst ag
  subst win
  let x := (site.chart i).symm z
  have hz' : z ∈ ((site.chart i).target ∩ ((site.chart i).symm ⁻¹' site.window i)) :=
    interior_subset (seen i hz)
  have hx : (site.chart j).symm ((site.chart j) x) ∈ site.window j :=
    (interior_subset (seen j live)).2
  rw [(site.chart j).left_inv src] at hx
  refine serve j i (site.center j) (site.center i) site.scale site.smallScale m h₁ hJ z ?_
  have atZ : site.center i + (site.scale:ℝ) • z ∈ (site.atlas.chart i).target := by
    change z ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff i) (site.center i) site.scale) at hz
    rw [nativeOuterCutoff_tsupport] at hz
    exact site.atlas.supportCutoff i hz
  exact ⟨x,⟨hx,hz'.2⟩,(site.atlas.chart i).right_inv atZ⟩

private theorem registered_owner_sources (site : Site)
    (buy : ∀ i, (site.atlas.chart i).symm '' tsupport (site.atlas.cutoff i) ⊆ interior (site.window i)) :
    ∀ i, site.obs i ⊆ CenteredGaussianMenu.sourceInterior site i := by
  intro i z hz
  let e := site.chart i
  have target : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) (site.center i) site.scale hz
  have inside : e.symm z ∈ interior (site.window i) := by
    apply buy i
    refine ⟨site.center i+(site.scale:ℝ) • z,?_,rfl⟩
    change z ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff i) (site.center i) site.scale) at hz
    rw [nativeOuterCutoff_tsupport] at hz
    exact hz
  let V := e.target ∩ e.symm ⁻¹' interior (site.window i)
  have op : IsOpen V := e.symm.continuousOn.isOpen_inter_preimage e.open_target isOpen_interior
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (op.mem_nhds ⟨target,inside⟩)
    (fun x hp => ⟨hp.1,show e.symm x ∈ site.window i from interior_subset hp.2⟩))

/-- The local interface keeps the actual old jet and material label in
`attached`.  Its provider is free to use the original smooth force,
since we specify the two-radius cutoff before choosing the chart. -/
def RegisteredAffineCenter (site : Site) (i : idx) (y : Model)
    (stress : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (fee bound η : ℝ) (L : ℕ) (t : Pos)
    (attached : NormalMeanChart S k site.reference (site.chart i) site.σ → Prop) : Prop :=
  let V := closedBall y (t:ℝ)
  ∀ force : Model → StrongDual ℝ S, ContDiffOn ℝ ∞ force (site.chart i).target →
    ∃ N : NormalMeanChart S k site.reference (site.chart i) site.σ,
      V ⊆ site.obs i ∩ N.domain ∧ N.stress = stress ∧
      N.metric = (fun _ => metric) ∧ attached N ∧
      (∀ z ∈ closedBall y ((t:ℝ)/2), N.forcing =ᶠ[𝓝 z] force) ∧
      (∀ z ∈ V, ∃ R : Out →L[ℝ] S, (N.row z).comp R = ContinuousLinearMap.id ℝ Out ∧ ‖R‖ ≤ bound) ∧
      WeightedJetBound L t V N.row fee ∧
      WeightedJetBound L t V (fderiv ℝ N.row) fee ∧
      WeightedJetBound L t V N.frame (1+η)

/-- Quantitative owner atlas for one genuine mixed site. The elected room
retains the full-domain witness N and its marked packet at the same center
as the truncated room R. This is the geometric and normal part only. -/
theorem registered_measured_owner_atlas
    (ag : BufferedScalarAtlas idx n M) (win : idx → Set M)
    (closed : ∀ i, IsClosed (win i)) (inside : ∀ i, win i ⊆ (ag.chart i).source)
    (buy : ∀ i, (ag.chart i).symm '' tsupport (ag.cutoff i) ⊆ interior (win i))
    (stress : S ≃ₗ[ℝ] SymmetricSquare Model)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q ≠ 0 → 0 < metric q q)
    (fee bound : ℝ) (order priceOrder : ℕ) :
    ∃ overlap : ℕ, ∃ cutFee > (0:ℝ), ∃ inverseFee > (0:ℝ),
    ∀ (site : Site), site.atlas = ag → site.window = win →
    ∀ (stage N₀ J L : ℕ), N₀+3 ≤ priceOrder → J+1 ≤ priceOrder → order ≤ L →
    ∀ η : ℝ, η ≤ 1 →
    let u : Pos := ⟨33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128,
      by have hp := site.positive; positivity⟩
    let t : Pos := ⟨66 * Real.sqrt (site.amplitude^(blockExponent stage-blockExponent stage/320)),
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))⟩
    (t:ℝ) ≤ 1 →
    ∀ (force : idx → Model → StrongDual ℝ S),
    (∀ i, ContDiffOn ℝ ∞ (force i) (site.chart i).target) →
    ∀ (attached : M → ∀ i : idx, Model →
        NormalMeanChart S k site.reference (site.chart i) site.σ → Prop),
    (∀ x : M, ∃ i y, (site.chart i).symm y = x ∧
      RegisteredAffineCenter site i y stress metric fee bound η L t (attached x i y)) →
    ∃ (Room : Type) (_ : Fintype Room) (who : Room → M)
      (owner : Room → idx) (center : Room → Model)
      (mask : Room → M → ℝ) (cut : Room → Model → ℝ)
      (R : ∀ i, NormalMeanChart S k site.reference (site.chart (owner i)) site.σ),
      (∀ i, ball (center i) (32*(u:ℝ)) ⊆ (site.chart (owner i)).target) ∧
      (∀ x, ∑ i, mask i x = 1) ∧
      (∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
        (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) ∧
      (∀ i z, cut i z ≠ 0 → z ∈ closedBall (center i) (4*(u:ℝ))) ∧
      ∀ i, (site.chart (owner i)).symm (center i) = who i ∧
        ∃ N : NormalMeanChart S k site.reference (site.chart (owner i)) site.σ,
        attached (who i) (owner i) (center i) N ∧
        closedBall (center i) (t:ℝ) ⊆ site.obs (owner i) ∩ N.domain ∧
        (∀ z ∈ (R i).domain, N.groundVector z = (R i).groundVector z) ∧
        (R i).row = N.row ∧ (R i).frame = N.frame ∧ (R i).forcing = N.forcing ∧
        EqOn (R i).forcing (force (owner i)) (closedBall (center i) (4*(u:ℝ))) ∧
        (R i).stress = stress ∧ (R i).domain ⊆ site.obs (owner i) ∧
        (R i).domain ⊆ CenteredGaussianMenu.sourceInterior site (owner i) ∧
        (∀ z ∈ (R i).domain, (R i).metric z = metric) ∧
        PurchasedNormalRowBounds (R i) metric order (R i).domain (128*(u:ℝ)) fee inverseFee ∧
        ContMDiff IM 𝓘(ℝ,ℝ) ∞ (mask i) ∧
        tsupport (mask i) ⊆ (site.chart (owner i)).source ∩
          (site.chart (owner i)) ⁻¹' closedBall (center i) (4*(u:ℝ)) ∧
        (R i).support = closedBall (center i) (8*(u:ℝ)) ∧
        closedBall (center i) (16*(u:ℝ)) ⊆ (R i).domain ∧
        (R i).domain ⊆ ball (center i) (32*(u:ℝ)) ∧
        closedBall (center i) (64*(u:ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site (owner i) ∧
        EqOn (cut i) (mask i ∘ ((site.chart (owner i)).symm : Model → M)) (site.chart (owner i)).target ∧
        ContDiff ℝ ∞ (cut i) ∧ WeightedJetBound (N₀+3) u univ (cut i) cutFee ∧
        IsCompact (closure (R i).domain) ∧ closure (R i).domain ⊆ (site.chart (owner i)).target ∧
        WeightedJetBound (J+1) u univ (cut i) cutFee ∧ (∀ x, cut i x ∈ Icc (0:ℝ) 1) := by
  obtain ⟨A,hA,transitions⟩ := registered_owner_transitions ag win closed inside priceOrder
  obtain ⟨overlap,cutFee,hCut,partition⟩ :=
    registered_prepared_centers (n:=n) (M:=M) (L:=idx) priceOrder A hA
  obtain ⟨inverse,hInv,pay⟩ :=
    registered_paid_normal_room (n:=n) (k:=k) (M:=M) metric positive fee bound order
  refine ⟨overlap,cutFee,hCut,inverse,hInv,?_⟩
  intro site ha hw stage N₀ J L hn hj hl η hη u t small force smooth attached covers
  have equal : (t:ℝ) = 256*(u:ℝ) := registered_owner_width stage site.positive
  have width := equal.ge
  have hu := u.2
  have limit : (u:ℝ) ≤ 1 := by linarith only [hu,width,small]
  have seen := registered_owner_sources site (by rw [ha,hw]; exact buy)
  have maximal (i : idx) : site.chart i ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have target (i : idx) : site.obs i ⊆ (site.chart i).target :=
    fun _ hz => (interior_subset (seen i hz)).1
  let data (x : M) (i : idx) (y : Model) : Prop :=
    ∃ N : NormalMeanChart S k site.reference (site.chart i) site.σ,
      attached x i y N ∧ N.stress = stress ∧ closedBall y (t:ℝ) ⊆ site.obs i ∩ N.domain ∧
      ∃ R : NormalMeanChart S k site.reference (site.chart i) site.σ,
        R.stress = N.stress ∧ R.metric = N.metric ∧ R.row = N.row ∧ R.frame = N.frame ∧
        R.forcing = N.forcing ∧ EqOn R.forcing (force i) (closedBall y (4*(u:ℝ))) ∧
        (∀ z ∈ R.domain, N.groundVector z = R.groundVector z) ∧
        R.domain ⊆ site.obs i ∧ R.domain ⊆ CenteredGaussianMenu.sourceInterior site i ∧
        (∀ z ∈ R.domain, R.metric z = metric) ∧
        PurchasedNormalRowBounds R metric order R.domain (128*(u:ℝ)) fee inverse ∧
        R.support = closedBall y (8*(u:ℝ)) ∧
        closedBall y (16*(u:ℝ)) ⊆ R.domain ∧ R.domain ⊆ ball y (32*(u:ℝ)) ∧
        closedBall y (64*(u:ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site i ∧
        IsCompact (closure R.domain) ∧ closure R.domain ⊆ (site.chart i).target
  have pieces (x : M) : ∃ i y, (site.chart i).symm y = x ∧
      closedBall y (256*(u:ℝ)) ⊆ site.obs i ∧ data x i y := by
    obtain ⟨i,y,rep,offer⟩ := covers x
    obtain ⟨N,located,rowId,metId,witness,active,right,rows,high,frames⟩ :=
      offer (registeredRoomForce y u (force i)) (registeredRoomForce_contDiffOn y u (smooth i))
    exact ⟨i,y,rep,(closedBall_subset_closedBall width).trans (located.trans inter_subset_left),
      N,witness,rowId,located,pay N y u t (site.obs i) (CenteredGaussianMenu.sourceInterior site i)
        L η (force i) hl hη width located (seen i) metId active right rows high frames⟩
  obtain ⟨Room,finite,who,owner,center,mask,cut,total,many,active,all⟩ :=
    partition site.chart maximal site.obs target (transitions site ha hw seen) u limit data pieces
  letI : Fintype Room := finite
  have selected (i : Room) := (all i).2.1
  unfold data at selected
  choose N witnessed using selected
  choose R paid using fun i => (witnessed i).2.2.2
  refine ⟨Room,finite,who,owner,center,mask,cut,R,?_,total,many,active,?_⟩
  · intro i
    exact ball_subset_closedBall.trans ((closedBall_subset_closedBall
      (show 32*(u:ℝ) ≤ 256*(u:ℝ) by linarith only [hu])).trans
        (((all i).2.2.1).trans (target _)))
  · intro i
    obtain ⟨back,_,_,reg,support,eqn,cutReg,price,unit⟩ := all i
    obtain ⟨mark,st,whereN,_⟩ := witnessed i
    obtain ⟨same,_,sameRow,sameFrame,sameForce,reads,ground,live,src,met,
      normal,body,lower,upper,whole,compact,insideChart⟩ := paid i
    have lo : WeightedJetBound (N₀+3) u univ (cut i) cutFee :=
      ⟨price.1,fun m h => price.2 m (h.trans hn)⟩
    have hi : WeightedJetBound (J+1) u univ (cut i) cutFee :=
      ⟨price.1,fun m h => price.2 m (h.trans hj)⟩
    exact ⟨back,N i,mark,whereN,ground,sameRow,sameFrame,sameForce,reads,same.trans st,
      live,src,met,normal,reg,support,body,lower,upper,whole,eqn,cutReg,lo,compact,insideChart,hi,unit⟩

#print axioms registered_owner_width
#print axioms registered_measured_owner_atlas
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
