import CriticalEmbedding.Feedback.NominalProfiles
import CriticalEmbedding.Feedback.ReachedProfileColumn

/-! Uniformity over every selected column, including its finite
index set. The mesh and the actual physical data are chosen after
the entry, and the quoted price does not involve the location. -/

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
set_option maxHeartbeats 1600000



variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
variable {r : ℕ}

open CriticalEmbedding.Feedback
variable {I : Type*} [Fintype I]


open CriticalEmbedding.Feedback.PhysicalBand
variable {ℓ : ℕ}

abbrev ChargedColumnAt (par : PhysicalFeedbackParameters n r) (radius C : ℝ)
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
    ∀ (c₁ ρ₁ : ℝ) (moments count : ℕ) (ap : 0 < c₁), 0 < ρ₁ → ρ₁ ≤ 1 →
      blockExponent r/1024 ≤ 2*par.β*(moments:ℝ) →
      (∀ y, c₁*‖y‖^2 ≤ m.damping y y) → ‖m.realCoeff 0‖+‖m.imagCoeff 0‖ ≤ B →
      m.realCoeff 0 = N.groundVector z m.frequency (β 0) →
      m.imagCoeff 0 = N.groundVector z m.frequency (β 1) →
    ∀ (coord : Fin n → StrongDual ℝ X) (weight : X → ℝ),
    let cut := physicalGroundCutoff n
    (∀ y, |weight y| ≤ 1) →
      (∀ v : Pos, (v:ℝ) = t/128 → ForcingJet order v univ univ weight B) →
    ∀ (χ : I → ℕ → X → ℝ) (U V : I → ℕ → M → Y) (Ω : Set X),
    let χ₀ := fun l => χ l 0
    (∀ j, Continuous (χ₀ j)) →
      (∀ j, ∀ y : X, z+(w:ℝ) • y ∈ tsupport (χ₀ j) → ‖y‖ < ρ₁*h^(-par.β) →
        χ₀ j =ᶠ[𝓝 (z+(w:ℝ) • y)] (fun _ => 1)) →
      (weight z ≠ 0 → ∃ j, z ∈ tsupport (χ₀ j)) →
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
    let gain := visitGain χ₀ z (weight z)

    ∀ (J : ℕ) (fee solution : Fin (ℓ+1) → ℝ), (∀ i, 0 ≤ fee i) → (∀ i, 0 ≤ solution i) →
    ∀ initial : ℝ, 0 ≤ initial → solution 0*initial ≤ C →
    ∀ (Z₁ : Set X) (v Δ cG G₀ R₀ R_B F₁ E₁ : ℝ) (mesh : Pos),
      0 < cG → 0 ≤ G₀ → (d₀:ℝ) ≤ mesh → (d₀:ℝ) ≤ v → v ≤ 2*t →
      PhysicalSourceRowGeometry N.stress site.slope (site.G ∘ (ob.symm : X → M))
        N.frame str Ω Z₁ v Δ order cG G₀ R₀ R_B F₁ E₁ →
    let highOrder := 8*(J+1)
    highOrder+1+1 ≤ order →
    let P := (count:ℝ)*registeredFineSlowLiftPrice N.stress k (highOrder+1) cG G₀ B B B rowCost inverseCost
    let vals := registeredFineValues fee h par.η (7*(blockExponent r/5120)) initial
    let base := revisitBase par fee solution initial P
    let nominal := fixedMarkPrice n (highOrder+1) c₁ B B ap
    let K := max (nominalSlowPrice highOrder nominal) base
    let bill := matchedVelocityPrice highOrder K (2*base+price) B
    ∀ (W T : QuarticWeight n M) (j : Fin W.count) (l : Fin T.count),
      ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j) → ContMDiff IM 𝓘(ℝ,Y) ∞ (T.imagField l) →
    ∀ D₀ : Set M, IsClosed D₀ → D₀ ⊆ ob.source →
      (tsupport (W.realField j) ⊆ D₀ ∧ tsupport (W.imagField j) ⊆ D₀) →
      (tsupport (T.realField l) ⊆ D₀ ∧ tsupport (T.imagField l) ⊆ D₀) →
    ∀ O : Set X, IsOpen O → ob '' D₀ ⊆ O → O ⊆ ob.target →
      O ⊆ Ω → O ⊆ Z₁ → O ⊆ Z →
      (∀ x ∈ ob '' D₀, x ∈ site.obs i ∧ ‖x-z‖ ≤ (w:ℝ)*(radius/h^par.β)) →
    let F := fun a => gain • ∑ l, U l a
    let H := fun a => gain • ∑ l, V l a
    T.realField l = (∑ a ∈ Finset.range (ℓ+1), F a) →
      T.imagField l = (∑ a ∈ Finset.range (ℓ+1), H a) →
      EqOn (W.realField j ∘ (ob.symm : X → M)) re O →
      EqOn (W.imagField j ∘ (ob.symm : X → M)) im O →
    ∀ (A D₁ : I → ℕ → SchwartzMap X ℂ)
      (a b : I → ℕ → SchwartzMap X (StrongDual ℝ X)) (grade : ℕ → ℕ),
      (∀ l, D₁ l 0 = 0) →
      (∀ l y, A l 0 y = registeredPrimaryScale d₀ *
        (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) →
      (∀ p : Fin (ℓ+1),
        highOrder+1 ≤ grade p.val ∧
        (∀ x ∈ O, (Finset.univ.filter fun l => x ∈ tsupport (χ l p.val)).card ≤ count) ∧
        (∀ l, ForcingJet (grade p.val+1) mesh O O (χ l p.val) B) ∧
        (∀ l, ∀ t ≤ grade p.val, RegisteredProfileCosts (grade p.val) t
          (A l p.val) (D₁ l p.val) (a l p.val) (b l p.val)
          (solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val))) ∧
        (∀ l, RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob Ω (χ l p.val)
          (ordinaryReturnCovectors z d₀ β carrier (A l p.val) (D₁ l p.val) (a l p.val) (b l p.val))
          carrier 0 0 (U l p.val) (V l p.val))) →
    ForcingJet J d₀ ob.target (ob '' D₀)
      (chartTensorField ob (gramChange (W:=W) (U:=T) j l))
      (visitOrderMass J bill * h^incomingExponent par)


theorem uniform_charged_column (par : PhysicalFeedbackParameters n r)
    (angle : par.η < blockExponent r/400000) (radius C : ℝ) (cn : 0 ≤ C) :
    ∃ limit : Pos, ∀ (k ℓ : ℕ) (I : Type*) [Fintype I],
      ChargedColumnAt (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par radius C limit k ℓ I := by
  obtain ⟨c₀,reach⟩ := uniform_reached_profile_column (M:=M) (S:=S) (ι₀:=ι₀)
    (κ:=κ) par angle radius C cn
  obtain ⟨c₁,room⟩ := draw_room_entry par 1
  refine ⟨⟨min (c₀:ℝ) (c₁:ℝ),lt_min c₀.property c₁.property⟩,?_⟩
  intro k ℓ I instI atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase tune analytic
    small site h t γ i z w width ob N Z inside convex hz order grade rowCost inverseCost purchase
    B one lift curvature reserve m β freq norms damp form κ₁ ρ₁ moments count ap rp rs high decays
    magnitude left right coord weight cut mask seller χ U V Ω χ₀ smooth plateau center
    d₀ φ wave carrier G str E₀ price shape amp re im gain J fee solution nf ns initial
    start allowed Z₁ v Δ cG G₀ R₀ R_B F₁ E₁ mesh cg hg fit narrow within geo highOrder ord P
    vals base nominal K bill W T j l sw su D₀ closed owned old live O op incl target sub sample dom
    region F H fullReal fullImag oldReal oldImag A D₁ a b orders noImag lead solved
  have hp : 0 < h := p.positive
  obtain ⟨unitH,vp,_,_,gs,widths⟩ := room h hp (small.trans (min_le_right ..))
  let u : Pos := ⟨t/128,vp⟩
  have withinU : (w:ℝ) ≤ u := by
    have unitB := Real.rpow_le_one hp.le unitH par.beta_pos.le
    have bound : (w:ℝ) ≤ (w:ℝ)*(1/h^par.β) :=
      le_mul_of_one_le_right w.property.le ((one_le_div (Real.rpow_pos_of_pos hp _)).mpr unitB)
    have fraction : (w:ℝ)/(u:ℝ) ≤ γ := ((widths w width).2.2 _ bound).1
    exact (div_le_one u.property).mp (fraction.trans gs)
  have cutPrice : ∀ y, |cut y| ≤ 1 := by
    let bump : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
    intro y
    change |bump y| ≤ 1
    have nn : 0 ≤ bump y := bump.nonneg
    rw [abs_of_nonneg nn]
    first | exact bump.le_one | exact bump.le_one y
  have plateauCut : ∀ y, ‖y‖ < 1 → cut y = 1 := groundParameterMenu_plateau κ₁ B ap
  have maskBudget (a : Pos) (ha : (a:ℝ) = t/128) (j : ℕ) (hj : j ≤ order) :
      ForcingJet j a univ univ weight B := by
    have full := seller a ha
    exact ⟨full.smooth,full.smooth.of_le (by simp),full.budget.2.1,
      fun k hk x hx => full.budget.2.2 k (hk.trans hj) x hx⟩
  have scaleH : h^par.β ∈ Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg hp.le _, Real.rpow_le_one hp.le unitH par.beta_pos.le⟩
  have paid := nominal_profiles (highOrder+1) m coord weight z w u withinU ap decays freq form
    magnitude scaleH (maskBudget u rfl _ ((Nat.le_succ _).trans ord))
  exact reach k ℓ I atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase
    tune analytic (small.trans (min_le_left ..)) i z w width N Z inside convex hz order grade
    rowCost inverseCost purchase B one lift curvature reserve m β freq norms damp form κ₁ ρ₁
    moments count ap rp rs high decays magnitude left right coord weight cut mask cutPrice plateauCut
    (fun a ha => maskBudget a ha 1 grade) χ U V Ω smooth plateau center J fee solution nf ns
    initial nominal start allowed Z₁ v Δ cG G₀ R₀ R_B F₁ E₁ mesh cg hg fit narrow within geo ord
    W T j l sw su D₀ closed owned old live O op incl target sub sample dom region fullReal fullImag
    oldReal oldImag paid A D₁ a b orders noImag lead solved

#print axioms uniform_charged_column

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
