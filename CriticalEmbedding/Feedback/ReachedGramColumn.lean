import CriticalEmbedding.Feedback.FirstProfileEntry

/-! Price the full, actually placed Hermite column against its original
Gaussian. The column retains both members of the pair, all late visits
and the common signed gain on its initial masks. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 3900000



variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
variable {r : ℕ}

open CriticalEmbedding.Feedback
variable {I : Type*} [Fintype I]


open CriticalEmbedding.Feedback.PhysicalBand
variable {ℓ : ℕ}

abbrev GramColumnAt (par : PhysicalFeedbackParameters n r) (radius C : ℝ)
    (limit : Pos) (k ℓ : ℕ) (I : Type*) [Fintype I] : Prop :=
    ∀ (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
      (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ),
    PhysicalAnalyticState atlas centers scale blocks g F₀ μ L α ρ r p →
    p.amplitude ≤ (limit:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ positive unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let t := 33*h^(blockExponent r/2-blockExponent r/640)
    let γ := h^(blockExponent r/1024)
    ∀ (i : ι₀) (z : X) (w : Pos), (w:ℝ) ≤ Real.sqrt (h^blockExponent r) →
    let ob := site.chart i
    ∀ (N : NormalMeanChart S k site.reference ob site.σ)
      (Z : Set X), Z ⊆ N.domain → Convex ℝ Z → z ∈ Z →
    ∀ order : ℕ, 1 ≤ order → ∀ rowCost inverseCost : ℝ,
      PurchasedNormalRowBounds N (N.metric z) order Z t rowCost inverseCost →
    ∀ B : ℝ, 1 ≤ B → α⁻¹ ≤ B → α⁻¹*L ≤ B → 2*inverseCost*(1+rowCost) ≤ B →
    ∀ (m : PolynomialMark (Fin 1) n (criticalDim n)) (β : Fin 2 → StrongDual ℝ X),
      ‖m.frequency‖ ≤ B → (∀ j, ‖β j‖ ≤ B) → (∀ y, 0 ≤ m.damping y y) →
      ‖m.damping‖+‖m.chirp‖ ≤ B →
    ∀ (c₁ ρ₁ : ℝ) (moments count : ℕ), 0 < c₁ → 0 < ρ₁ → ρ₁ ≤ 1 →
      blockExponent r/1024 ≤ 2*par.β*(moments:ℝ) →
      (∀ y, c₁*‖y‖^2 ≤ m.damping y y) → ‖m.realCoeff 0‖+‖m.imagCoeff 0‖ ≤ B →
      m.realCoeff 0 = N.groundVector z m.frequency (β 0) →
      m.imagCoeff 0 = N.groundVector z m.frequency (β 1) →
    ∀ (coord : Fin n → StrongDual ℝ X) (weight cut : X → ℝ),
      (∀ y, |weight y| ≤ 1) → (∀ y, |cut y| ≤ 1) → (∀ y, ‖y‖ < 1 → cut y = 1) →
      (∀ v : Pos, (v:ℝ) = t/128 → ForcingJet 1 v univ univ weight B) →
    ∀ (χ : I → X → ℝ) (U V : I → M → Y) (Ω : Set X),
      (∀ j, Continuous (χ j)) →
      (∀ j, ∀ y : X, z+(w:ℝ) • y ∈ tsupport (χ j) → ‖y‖ < ρ₁*h^(-par.β) →
        χ j =ᶠ[𝓝 (z+(w:ℝ) • y)] (fun _ => 1)) →
      (weight z ≠ 0 → ∃ j, z ∈ tsupport (χ j)) →
    let d₀ := registeredPrimaryWidth w
    let φ := fun _ : Unit => fun y => m.frequency (y-z)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let E₀ := symbolErrorCost ‖integerFeedbackStressRead N.stress‖ (max B (complementaryPrice B))
    let price := positionGatePrice moments c₁ ρ₁ count E₀ B B B
    let shape := fun y => weight (z+(w:ℝ) • y) * cut (h^par.β • y)
    let amp := fun side => shape • m.chartAmplitude shape coord (fun _ => 0) (fun _ _ => 0) false side 0
    let re := GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w
    let im := GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w
    let gain := visitGain χ z (weight z)

    ∀ (J : ℕ) (fee solution : Fin (ℓ+1) → ℝ), (∀ i, 0 ≤ fee i) → (∀ i, 0 ≤ solution i) →
    ∀ initial P nominal : ℝ, 0 ≤ initial → 0 ≤ P →
    let budget := revisitBill par fee solution h initial
    let base := revisitBase par fee solution initial P
    let highOrder := 8*(J+1)
    let K := max (nominalSlowPrice highOrder nominal) base
    let bill := matchedVelocityPrice highOrder K (2*base+price) B
    ∀ (W T : QuarticWeight n M) (j : Fin W.count) (l : Fin T.count),
      ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j) → ContMDiff IM 𝓘(ℝ,Y) ∞ (T.imagField l) →
    ∀ D₀ : Set M, IsClosed D₀ → D₀ ⊆ ob.source →
      (tsupport (W.realField j) ⊆ D₀ ∧ tsupport (W.imagField j) ⊆ D₀) →
      (tsupport (T.realField l) ⊆ D₀ ∧ tsupport (T.imagField l) ⊆ D₀) →
    ∀ O : Set X, IsOpen O → ob '' D₀ ⊆ O → O ⊆ ob.target →
    ∀ (F H : ℕ → M → Y),
      F 0 = gain • ∑ j, U j → H 0 = gain • ∑ j, V j →
      T.realField l = (∑ a ∈ Finset.range (ℓ+1), F a) →
      T.imagField l = (∑ a ∈ Finset.range (ℓ+1), H a) →
      EqOn (W.realField j ∘ (ob.symm : X → M)) re O →
      EqOn (W.imagField j ∘ (ob.symm : X → M)) im O →
      (∀ side, ForcingJet (highOrder+1) (⟨1,one_pos⟩:Pos) univ univ
        (fun y => GaussianPrimary.envelope y • amp side y) nominal) →
      (∀ a : Fin (ℓ+1), SlowPair highOrder d₀ z m.frequency O (F a.val ∘ (ob.symm : X → M))
        (H a.val ∘ (ob.symm : X → M)) (P*budget a)) →
      (∀ x ∈ ob '' D₀, x ∈ site.obs i ∧ x ∈ Z ∧ x ∈ Ω ∧
        ‖x-z‖ ≤ (w:ℝ)*(radius/h^par.β) ∧
        ∃ live : Finset I, live.card ≤ count ∧
        (∀ j, j ∉ live → χ j x = 0 ∧ U j (ob.symm x) = 0 ∧ V j (ob.symm x) = 0) ∧
        ∀ j ∈ live, DifferentiableAt ℝ (χ j) x ∧ WeightedJetBound 1 w {x} (χ j) B ∧
        ∃ (A : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (degree : ℕ) (q : ℝ),
          0 ≤ q ∧ q ≤ C*h^(-par.η)*(d₀:ℝ)^3 ∧ RegisteredProfileCosts degree 0 A 0 a b q ∧
          (∀ y, A y = registeredPrimaryScale d₀ *
            (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) ∧
          RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob Ω (χ j)
            (ordinaryReturnCovectors z d₀ β carrier A 0 a b) carrier 0 0 (U j) (V j)) →
    ForcingJet J d₀ ob.target (ob '' D₀)
      (chartTensorField ob (gramChange (W:=W) (U:=T) j l))
      (visitOrderMass J bill * h^incomingExponent par)

theorem uniform_reached_gram_column (par : PhysicalFeedbackParameters n r)
    (angle : par.η < blockExponent r/400000)
    (radius C : ℝ) (cn : 0 ≤ C) :
    ∃ limit : Pos, ∀ (k ℓ : ℕ) (I : Type*) [Fintype I],
      GramColumnAt (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par radius C limit k ℓ I := by
  obtain ⟨c₀,reach⟩ := uniform_reached_initial_match (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par radius
  obtain ⟨c₁,room⟩ := draw_room_entry par radius
  obtain ⟨c₂,entered⟩ := first_profile_entry par angle C cn
  refine ⟨⟨min (c₀:ℝ) (min (c₁:ℝ) (c₂:ℝ)),lt_min c₀.property (lt_min c₁.property c₂.property)⟩,?_⟩
  intro k ℓ I instI atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase tune analytic
    small site h t γ i z w width ob N Z inside convex hz order grade rowCost inverseCost purchase
    B one lift curvature reserve m β freq norms damp form κ₁ ρ₁ moments count ap rp rs high decays
    magnitude left right coord weight cut mask unitCut flat seller χ U V Ω smooth plateau center
    d₀ φ wave carrier G str E₀ price shape amp re im gain J fee solution nf ns initial P nominal
    start np budget base highOrder K bill W T j l sw su D₀ closed owned old live O op incl target
    F H real imag fullReal fullImag oldReal oldImag profiles charges data
  have a₀ : p.amplitude ≤ (c₀:ℝ) := small.trans (min_le_left ..)
  have a₁ : p.amplitude ≤ (c₁:ℝ) := (small.trans (min_le_right ..)).trans (min_le_left ..)
  have a₂ : p.amplitude ≤ (c₂:ℝ) := (small.trans (min_le_right ..)).trans (min_le_right ..)
  have hp : 0 < h := p.positive
  obtain ⟨unitH,_,_,_,_,widths⟩ := room h hp a₁
  have short : (d₀:ℝ) ≤ 1 := (widths w width).1
  have chart : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have nn : 0 ≤ price := by
    have bn := zero_le_one.trans one
    have val : 0 ≤ E₀ := by
      unfold E₀ symbolErrorCost
      have nonneg : 0 ≤ max B (complementaryPrice B) := bn.trans (le_max_left ..)
      positivity
    unfold price positionGatePrice gaussianCutPrice
    positivity
  have initialSlot := nominal_slot par hp unitH highOrder w z m.frequency (amp false) (amp true)
    O ob j (profiles false) (profiles true) oldReal oldImag
  refine matched_visits par angle J fee solution nf ns initial P (nominalSlowPrice highOrder nominal)
    price start np nn hp unitH w width short z m.frequency freq ob chart j l sw su
    D₀ closed owned old live O op incl target F H fullReal fullImag initialSlot charges ?_
  intro x hx
  obtain ⟨active,hit,inΩ,close,visits,size,off,bills⟩ := data x hx
  have rr : W.realField j (ob.symm x) = re x := oldReal (incl hx)
  have ii : W.imagField j (ob.symm x) = im x := oldImag (incl hx)
  rw [real,imag,rr,ii]
  refine reach k I atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase tune
    analytic a₀ i z x w active width close N Z inside convex hz hit order grade rowCost inverseCost
    purchase B one lift curvature reserve m β freq norms damp form κ₁ ρ₁ moments count ap rp rs
    high decays magnitude left right coord weight cut mask unitCut flat seller χ U V Ω
    visits inΩ size smooth plateau center off ?_
  intro u hu
  obtain ⟨dj,edge,A,a,b,degree,q,qpos,cost,profile,lead,slot⟩ := bills u hu
  refine ⟨dj,edge,A,a,b,degree,0,fun _ => q,fun _ => qpos,profile,lead,slot,?_⟩
  have fit := entered h hp a₂ w width q cost
  have zero : (∑ a : Fin (0+1) with 0 < a.val, q) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have bad := (Finset.mem_filter.mp ha).2
    omega
  change (d₀:ℝ)*q + (∑ a : Fin (0+1) with 0 < a.val, q) ≤ (d₀:ℝ)^3*γ
  rw [zero,add_zero]
  exact fit

#print axioms uniform_reached_gram_column

theorem reached_gram_column (par : PhysicalFeedbackParameters n r)
    (angle : par.η < blockExponent r/400000)
    (radius C : ℝ) (cn : 0 ≤ C) :
    ∃ limit : Pos,
      GramColumnAt (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par radius C limit k ℓ I := by
  obtain ⟨limit,ready⟩ := uniform_reached_gram_column (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par angle radius C cn
  exact ⟨limit,ready k ℓ I⟩

#print axioms reached_gram_column

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
