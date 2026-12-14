import CriticalEmbedding.Feedback.MatchedCenters

/-! Compare the first Hermite representatives on the same occupied
sites to the actual spatially masked Gaussian position. The entry
precedes the choice of the mesh and of the repeated visits. -/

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

abbrev InitialMatchAt (par : PhysicalFeedbackParameters n r) (radius : ℝ)
    (limit : Pos) (k : ℕ) (I : Type*) [Fintype I] : Prop :=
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
    ∀ (i : ι₀) (z x : X) (w : Pos), x ∈ site.obs i →
      (w:ℝ) ≤ Real.sqrt (h^blockExponent r) →
      ‖x-z‖ ≤ (w:ℝ)*(radius/h^par.β) →
    let ob := site.chart i
    ∀ (N : NormalMeanChart S k site.reference ob site.σ)
      (Z : Set X), Z ⊆ N.domain → Convex ℝ Z → z ∈ Z → x ∈ Z →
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
    ∀ (χ : I → X → ℝ) (U V : I → M → Y) (Ω : Set X) (live : Finset I),
      x ∈ Ω → live.card ≤ count →
      (∀ j, Continuous (χ j)) →
      (∀ j, ∀ y : X, z+(w:ℝ) • y ∈ tsupport (χ j) → ‖y‖ < ρ₁*h^(-par.β) →
        χ j =ᶠ[𝓝 (z+(w:ℝ) • y)] (fun _ => 1)) →
      (weight z ≠ 0 → ∃ j, z ∈ tsupport (χ j)) →
      (∀ j, j ∉ live → χ j x = 0 ∧ U j (ob.symm x) = 0 ∧ V j (ob.symm x) = 0) →
    let d₀ := registeredPrimaryWidth w
    let φ := fun _ : Unit => fun y => m.frequency (y-z)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    (∀ j ∈ live, DifferentiableAt ℝ (χ j) x ∧ WeightedJetBound 1 w {x} (χ j) B ∧
      ∃ (A : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
        (degree ℓ : ℕ) (bill : Fin (ℓ+1) → ℝ),
        (∀ i, 0 ≤ bill i) ∧ RegisteredProfileCosts degree 0 A 0 a b (bill 0) ∧
        (∀ y, A y = registeredPrimaryScale d₀ *
          (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) ∧
        RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob Ω (χ j)
          (ordinaryReturnCovectors z d₀ β carrier A 0 a b) carrier 0 0 (U j) (V j) ∧
        (d₀:ℝ)*bill 0 + (∑ t : Fin (ℓ+1) with 0 < t.val, bill t) ≤ (d₀:ℝ)^3*γ) →
    let E₀ := symbolErrorCost ‖integerFeedbackStressRead N.stress‖ (max B (complementaryPrice B))
    let price := positionGatePrice moments c₁ ρ₁ count E₀ B B B
    let shape := fun y => weight (z+(w:ℝ) • y) * cut (h^par.β • y)
    let amp := fun side => shape • m.chartAmplitude shape coord (fun _ => 0) (fun _ _ => 0) false side 0
    let re := GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w
    let im := GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w
    let gain := visitGain χ z (weight z)
    ‖(gain • ∑ i, U i) (ob.symm x) - re x‖ ≤ price*(w:ℝ)^2*γ ∧
      ‖(gain • ∑ i, V i) (ob.symm x) - im x‖ ≤ price*(w:ℝ)^2*γ

theorem uniform_reached_initial_match (par : PhysicalFeedbackParameters n r)
    (radius : ℝ) :
    ∃ limit : Pos, ∀ (k : ℕ) (I : Type*) [Fintype I],
      InitialMatchAt (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par radius limit k I := by
  obtain ⟨limit₀,run⟩ := uniform_reached_first_visit (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par radius
  obtain ⟨limit₁,room⟩ := draw_room_entry par radius
  refine ⟨⟨min (limit₀:ℝ) (limit₁:ℝ),lt_min limit₀.property limit₁.property⟩,?_⟩
  intro k I instI atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase tune analytic
    small site h t γ i z x w active width dist ob N Z inside convex hz hit order grade
    rowCost inverseCost purchase B one lift curvature reserve m β freq norms damp form
    c₁ ρ₁ moments count ap rp rs high decays magnitude left right coord weight cut mask unitCut flat
    seller χ U V Ω live hx card smooth plateau center off d₀ φ wave carrier G str bills
    E₀ price shape amp re im gain
  have placed := run k atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase tune
    analytic (small.trans (min_le_left ..)) i z x w active width dist N Z inside convex hz hit order grade
    rowCost inverseCost purchase B one lift curvature reserve m β freq norms damp form
  obtain ⟨small₀,vp,_,_,_,prices⟩ := room h p.positive (small.trans (min_le_right ..))
  let v : Pos := ⟨t/128,vp⟩
  have bound := seller v rfl
  have delta : ‖x-z‖/(v:ℝ) ≤ γ := ((prices w width).2.2 _ dist).1
  have bn := zero_le_one.trans one
  have close : |weight z - weight x| ≤ B*γ := by
    have change := frame_drift convex_univ (le_refl 1)
      (fun y hy => (bound.smooth.contDiffAt (isOpen_univ.mem_nhds hy)).differentiableAt (by simp))
      bound.budget.2 (mem_univ z) (mem_univ x)
    rw [Real.norm_eq_abs,abs_sub_comm] at change
    exact change.trans (mul_le_mul_of_nonneg_left delta bn)
  have reg : ContDiffAt ℝ ∞ G z :=
    ((site.smooth _).comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale)
      (N.inside (inside hz)))).contDiffAt
  have nn : 0 ≤ E₀ := by
    unfold E₀ symbolErrorCost
    have nonneg : 0 ≤ max B (complementaryPrice B) := bn.trans (le_max_left ..)
    positivity
  have edge : ∀ j ∈ live, |χ j x| ≤ B := by
    intro j activeJ
    simpa only [Real.norm_eq_abs] using reader_zero_le (bills j activeJ).2.1 x (mem_singleton _)
  apply masked_first_sum N m z x w β (inside hz) reg left right coord weight cut mask unitCut flat χ U V
    moments ap rp rs p.positive small₀ high decays smooth plateau center nn bn bn bn magnitude
    live count card edge off close
  · intro j activeJ
    obtain ⟨dj,bj,A,a,b,q,ℓ,bill,pos,profile,lead,fields,tail⟩ := bills j activeJ
    exact placed (χ j) Ω hx dj bj A a b (U j) (V j) q ℓ bill pos profile lead fields tail

#print axioms uniform_reached_initial_match

theorem reached_initial_match (par : PhysicalFeedbackParameters n r)
    (radius : ℝ) :
    ∃ limit : Pos,
      InitialMatchAt (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par radius limit k I := by
  obtain ⟨limit,ready⟩ := uniform_reached_initial_match (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par radius
  exact ⟨limit,ready k I⟩

#print axioms reached_initial_match

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
