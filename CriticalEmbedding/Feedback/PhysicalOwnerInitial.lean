import CriticalEmbedding.Feedback.InstalledColumn

/-! The first registered return on a single installed sheet. The first
profile cost, actual mask and both representatives are kept together.
Its coefficient is bought before the state, location and active sheet. -/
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


private abbrev initialMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev initialMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev initialMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] initialMapNorm initialMapSeminorm initialMapSpace

private abbrev initialMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev initialMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := initialMapNorm A B
  infer_instance

attribute [local instance 2300] initialMapOpNorm initialMapTopology

private abbrev initialDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] initialDualSeminorm

private abbrev initialFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev initialFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] initialFormNorm initialFormSeminorm

private abbrev initialFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] initialFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 3900000



variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
variable {r : ℕ}

open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand

theorem physical_owner_initial (par : PhysicalFeedbackParameters n r)
    (angle : par.η < blockExponent r/400000) (C : ℝ) (cn : 0 ≤ C) :
    ∃ gate : Pos,
    ∀ (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
      (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ) (Q : ℕ),
    PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r Q p →
    p.amplitude ≤ (gate:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ positive unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let t := 33*h^(blockExponent r/2-blockExponent r/640)
    let γ := h^(blockExponent r/1024)
    ∀ (i : ι₀) (z x : X) (w : Pos), x ∈ site.obs i →
      (w:ℝ) ≤ Real.sqrt (h^blockExponent r) →
      ‖x-z‖ ≤ (w:ℝ)*(2/h^par.β) →
    let e := site.chart i
    ∀ (N : NormalMeanChart S k site.reference e site.σ)
      (O : Set X), O ⊆ N.domain → Convex ℝ O → z ∈ O → x ∈ O →
    ∀ order : ℕ, 1 ≤ order → ∀ row inverse : ℝ,
      PurchasedNormalRowBounds N (N.metric z) order O t row inverse →
    ∀ B : ℝ, 1 ≤ B → α⁻¹ ≤ B → α⁻¹*L ≤ B → 2*inverse*(1+row) ≤ B →
    ∀ (m : PolynomialMark (Fin 1) n (criticalDim n)) (β : Fin 2 → StrongDual ℝ X),
      ‖m.frequency‖ ≤ B → (∀ j, ‖β j‖ ≤ B) → ‖m.damping‖+‖m.chirp‖ ≤ B →
    ∀ (c : ℝ) (moments : ℕ), 0 < c → blockExponent r/1024 ≤ 2*par.β*(moments:ℝ) →
      (∀ y, c*‖y‖^2 ≤ m.damping y y) → ‖m.realCoeff 0‖+‖m.imagCoeff 0‖ ≤ B →
      m.realCoeff 0 = N.groundVector z m.frequency (β 0) →
      m.imagCoeff 0 = N.groundVector z m.frequency (β 1) →
    let d := registeredPrimaryWidth w
    let carrier := doubleVisitPhase d z m.frequency
    let G := site.reference ∘ (e.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    ∀ (coord : Fin n → StrongDual ℝ X) (χ : X → ℝ) (U V : M → Y),
      ContDiff ℝ ∞ χ → χ z = 1 →
      (∀ y : X, ‖y‖ < (1/4:ℝ)*(h^par.β)⁻¹ →
        χ =ᶠ[𝓝 (z+(w:ℝ) • y)] (fun _ => 1)) →
    ∀ (A : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
        (degree : ℕ) (q : ℝ), ForcingJet (degree+1) d O O χ B →
      0 ≤ q → q ≤ C*h^(-par.η)*(d:ℝ)^3 → RegisteredProfileCosts degree 0 A 0 a b q →
      (∀ y, A y = registeredPrimaryScale d *
        (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) →
      RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str e O χ
        (ordinaryReturnCovectors z d β carrier A 0 a b) carrier 0 0 U V →
    let E₀ := symbolErrorCost ‖integerFeedbackStressRead N.stress‖ (max B (complementaryPrice B))
    let price := positionGatePrice moments c (1/4) 1 E₀ B B B
    let shape := fun y => physicalGroundCutoff n (h^par.β • y)
    let amp := fun side => shape • m.chartAmplitude shape coord (fun _ => 0) (fun _ _ => 0) false side 0
    let re := GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w
    let im := GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w
    ‖U (e.symm x)-re x‖ ≤ price*(w:ℝ)^2*γ ∧
      ‖V (e.symm x)-im x‖ ≤ price*(w:ℝ)^2*γ := by
  obtain ⟨g₀,reach⟩ := uniform_reached_initial_match (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par 2
  obtain ⟨g₁,enter⟩ := first_profile_entry par angle C cn
  refine ⟨⟨min (g₀:ℝ) (g₁:ℝ),lt_min g₀.property g₁.property⟩,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase tune Q
    source small site h t γ i z x w active width close e N O inside convex hz hx order high
    row inverse purchase B one lift curvature reserve m β freq norms forms c moments cp many
    decay magnitude left right d carrier G str coord χ U V smooth centered flat A a b degree q
    paid qn enough profile lead actual E₀ price shape amp re im
  have hp : 0 < h := site.positive
  have damp (y : X) : 0 ≤ m.damping y y := (mul_nonneg cp.le (sq_nonneg _)).trans (decay y)
  have mask (y : X) : |physicalGroundCutoff n y| ≤ 1 := by
    let bump : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
    change |bump y| ≤ 1
    rw [abs_of_nonneg bump.nonneg]
    first | exact bump.le_one | exact bump.le_one y
  let weight := fun _ : X => (1:ℝ)
  let windows := fun _ : Unit => χ
  have constant : ∀ v : Pos, (v:ℝ) = t/128 → ForcingJet 1 v univ univ weight B := by
    intro v _
    exact (ForcingJet.const (1:ℝ)).increase (by simpa using one)
  have plate (j : Unit) (y : X) (_ : z+(w:ℝ) • y ∈ tsupport (windows j))
      (hy : ‖y‖ < (1/4:ℝ)*h^(-par.β)) :
      windows j =ᶠ[𝓝 (z+(w:ℝ) • y)] (fun _ => 1) := by
    rw [Real.rpow_neg hp.le] at hy
    exact flat y hy
  have hit : weight z ≠ 0 → ∃ j, z ∈ tsupport (windows j) :=
    fun _ => ⟨(),subset_tsupport _ (show χ z ≠ 0 from centered.trans_ne one_ne_zero)⟩
  have fit : (w:ℝ) ≤ d := by
    unfold d
    nlinarith only [registeredPrimaryWidth_sq w,w.property,(registeredPrimaryWidth w).property,
      sq_nonneg (w:ℝ)]
  have single : WeightedJetBound 1 w {x} χ B := by
    have jet := registeredSlotNarrow (w:=w) fit paid
    refine ⟨jet.budget.2.1,?_⟩
    intro j hj y hy
    rw [mem_singleton_iff.mp hy]
    exact jet.budget.2.2 j (by omega) x hx
  have charge : (d:ℝ)*q ≤ (d:ℝ)^3*γ :=
    enter h hp (small.trans (min_le_right ..)) w width q enough
  have tail : (∑ t : Fin (0+1) with 0 < t.val, q) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have bad := (Finset.mem_filter.mp ha).2
    omega
  have bill : (d:ℝ)*q + (∑ t : Fin (0+1) with 0 < t.val, q) ≤ (d:ℝ)^3*γ := by
    rw [tail,add_zero]
    exact charge
  have done₀ := reach k Unit atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit
    floor p phase tune source.1 (small.trans (min_le_left ..)) i z x w active width close N O
    inside convex hz hx order high row inverse purchase B one lift curvature reserve m β freq
    norms damp forms c (1/4) moments 1 cp (by norm_num) (by norm_num) many decay magnitude
    left right coord weight (physicalGroundCutoff n) (fun _ => by simp [weight]) mask
    (groundParameterMenu_plateau c B cp) constant windows (fun _ => U) (fun _ => V) O
    Finset.univ hx (by simp) (fun _ => smooth.continuous) plate hit
    (fun _ no => False.elim (no (Finset.mem_univ _))) (fun _ _ =>
      ⟨smooth.differentiable (by simp) x,single,A,a,b,degree,0,fun _ => q,fun _ => qn,
       profile,lead,actual,bill⟩)
  have gain : visitGain windows z (weight z) = 1 := by simp [visitGain,windows,weight,centered]
  have shapeEq : (fun y => weight (z+(w:ℝ) • y) * physicalGroundCutoff n (h^par.β • y)) =
      shape := by funext y; exact one_mul _
  dsimp only at done₀
  rw [gain,shapeEq] at done₀
  simpa only [one_smul,Fintype.sum_unique] using done₀

#print axioms physical_owner_initial
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
