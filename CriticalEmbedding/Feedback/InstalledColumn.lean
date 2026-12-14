import CriticalEmbedding.Feedback.InstalledDrawWidth

/-! A local column is specified by its actual fields, marked Gaussian,
masks and Schwartz solutions, all on the given installation. The bill
is independent of the mesh. No velocity or Gram error is an input. -/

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


def coveredColumnCost (par : PhysicalFeedbackParameters n r) (J k : ℕ)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (L α B rowCost inverseCost damping ρ₁ : ℝ) (moments count : ℕ) (pd : 0 < damping) :=
  let highOrder := 8*(J+1)
  let E₀ := symbolErrorCost ‖integerFeedbackStressRead stress‖ (max B (complementaryPrice B))
  let price := positionGatePrice moments damping ρ₁ count E₀ B B B
  let P := (count:ℝ)*registeredFineSlowLiftPrice stress k (highOrder+1) (α^2)
    (max L 1) B B B rowCost inverseCost
  let base := revisitBase par fee solution initial P
  let nominal := fixedMarkPrice n (highOrder+1) damping B B pd
  let K := max (nominalSlowPrice highOrder nominal) base
  matchedVelocityPrice highOrder K (2*base+price) B

def SolvedColumn (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n r) (J order : ℕ)
    (radius C L α price : ℝ) (site : MixedPhysicalSite κ ι₀ n M)
    (w : Pos) (i : ι₀) {W T : QuarticWeight n M}
    (j : Fin W.count) (l : Fin T.count) (D₀ : Set M) : Prop :=
  let ob := site.chart i
  let h := site.amplitude
  let t := 33*h^(blockExponent r/2-blockExponent r/640)
  let d₀ := registeredPrimaryWidth w
  let highOrder := 8*(J+1)
  ∃ (k ℓ : ℕ) (I : Type*) (finite : Fintype I),
    letI := finite
    ∃ (z : X) (N : NormalMeanChart S k site.reference ob site.σ)
      (Z O : Set X) (rowCost inverseCost B : ℝ),
    Z ⊆ N.domain ∧ Convex ℝ Z ∧ z ∈ Z ∧ IsOpen O ∧ ob '' D₀ ⊆ O ∧ O ⊆ Z ∧ O ⊆ site.obs i ∧
    (∀ x ∈ ob '' D₀, ‖x-z‖ ≤ (w:ℝ)*(radius/h^par.β)) ∧
    PurchasedNormalRowBounds N (N.metric z) order Z t rowCost inverseCost ∧
    1 ≤ B ∧ α⁻¹ ≤ B ∧ α⁻¹*L ≤ B ∧ 2*inverseCost*(1+rowCost) ≤ B ∧
    ∃ (m : PolynomialMark (Fin 1) n (criticalDim n)) (β : Fin 2 → StrongDual ℝ X)
      (damping ρ₁ : ℝ) (moments count : ℕ) (pd : 0 < damping),
    ‖m.frequency‖ ≤ B ∧ (∀ j, ‖β j‖ ≤ B) ∧ ‖m.damping‖+‖m.chirp‖ ≤ B ∧
    0 < ρ₁ ∧ ρ₁ ≤ 1 ∧ blockExponent r/1024 ≤ 2*par.β*(moments:ℝ) ∧
    (∀ y, damping*‖y‖^2 ≤ m.damping y y) ∧ ‖m.realCoeff 0‖+‖m.imagCoeff 0‖ ≤ B ∧
    m.realCoeff 0 = N.groundVector z m.frequency (β 0) ∧
    m.imagCoeff 0 = N.groundVector z m.frequency (β 1) ∧
    ∃ (coord : Fin n → StrongDual ℝ X) (weight : X → ℝ) (mesh : Pos)
      (χ : I → ℕ → X → ℝ) (U V : I → ℕ → M → Y),
    let cut := physicalGroundCutoff n
    let χ₀ := fun j => χ j 0
    let gain := visitGain χ₀ z (weight z)
    let F := fun a => gain • ∑ i, U i a
    let H := fun a => gain • ∑ i, V i a
    let shape := fun y => weight (z+(w:ℝ) • y) * cut (h^par.β • y)
    let amp := fun side => shape • m.chartAmplitude shape coord (fun _ => 0) (fun _ _ => 0) false side 0
    (d₀:ℝ) ≤ mesh ∧ (∀ y, |weight y| ≤ 1) ∧
    (∀ v : Pos, (v:ℝ) = t/128 → ForcingJet order v univ univ weight B) ∧
    (∀ i, Continuous (χ₀ i)) ∧
    (∀ i, ∀ y : X, z+(w:ℝ) • y ∈ tsupport (χ₀ i) → ‖y‖ < ρ₁*h^(-par.β) →
      χ₀ i =ᶠ[𝓝 (z+(w:ℝ) • y)] (fun _ => 1)) ∧
    (weight z ≠ 0 → ∃ i, z ∈ tsupport (χ₀ i)) ∧
    T.realField l = (∑ a ∈ Finset.range (ℓ+1), F a) ∧
    T.imagField l = (∑ a ∈ Finset.range (ℓ+1), H a) ∧
    EqOn (W.realField j ∘ (ob.symm : X → M))
      (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w) O ∧
    EqOn (W.imagField j ∘ (ob.symm : X → M))
      (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w) O ∧
    ∃ (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ),
    (∀ i, 0 ≤ fee i) ∧ (∀ i, 0 ≤ solution i) ∧ 0 ≤ initial ∧ solution 0*initial ≤ C ∧
    coveredColumnCost par J k N.stress fee solution initial L α B rowCost inverseCost
      damping ρ₁ moments count pd ≤ price ∧
    ∃ (A D₁ : I → ℕ → SchwartzMap X ℂ)
      (a b : I → ℕ → SchwartzMap X (StrongDual ℝ X)) (grade : ℕ → ℕ),
    let carrier := doubleVisitPhase d₀ z m.frequency
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let vals := registeredFineValues fee h par.η (7*(blockExponent r/5120)) initial
    (∀ i, D₁ i 0 = 0) ∧
    (∀ i y, A i 0 y = registeredPrimaryScale d₀ *
        (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) ∧
    ∀ p : Fin (ℓ+1),
      highOrder+1 ≤ grade p.val ∧
      (∀ x ∈ O, (Finset.univ.filter fun i => x ∈ tsupport (χ i p.val)).card ≤ count) ∧
      (∀ i, ForcingJet (grade p.val+1) mesh O O (χ i p.val) B) ∧
      (∀ i, ∀ t ≤ grade p.val, RegisteredProfileCosts (grade p.val) t
        (A i p.val) (D₁ i p.val) (a i p.val) (b i p.val)
        (solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val))) ∧
      (∀ i, RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob O (χ i p.val)
        (ordinaryReturnCovectors z d₀ β carrier (A i p.val) (D₁ i p.val) (a i p.val) (b i p.val))
        carrier 0 0 (U i p.val) (V i p.val))

theorem visit_mass_mono {J : ℕ} {a b : ℝ} (an : 0 ≤ a) (le : a ≤ b) :
    visitOrderMass J a ≤ visitOrderMass J b := by
  unfold visitOrderMass visitGramPrice
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ an le 2) (by positivity)) (by positivity)

#print axioms visit_mass_mono


theorem installed_column (par : PhysicalFeedbackParameters n r)
    (angle : par.η < blockExponent r/400000) (radius C : ℝ) (cn : 0 ≤ C) :
    ∃ limit : Pos,
    ∀ (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
      (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
      (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
      (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ),
    ∀ order : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r order p →
    PhysicalIterationStandard atlas centers scale hs blocks g F₀ μ r p →
    (blocks r).ε = blockExponent r/2048 →
    p.amplitude ≤ (limit:ℝ) →
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ positive unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    ∀ (J : ℕ), 8*(J+1)+1+1 ≤ order → ∀ (price : ℝ) (w : Pos),
    (w:ℝ) ≤ Real.sqrt (h^blockExponent r) →
    ∀ (i : ι₀) (W T : QuarticWeight n M) (j : Fin W.count) (l : Fin T.count),
      ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField j) → ContMDiff IM 𝓘(ℝ,Y) ∞ (T.imagField l) →
    ∀ D₀ : Set M, IsClosed D₀ → D₀ ⊆ (site.chart i).source →
      (tsupport (W.realField j) ⊆ D₀ ∧ tsupport (W.imagField j) ⊆ D₀) →
      (tsupport (T.realField l) ⊆ D₀ ∧ tsupport (T.imagField l) ⊆ D₀) →
    SolvedColumn (W:=W) (T:=T) S par J order radius C L α price site w i j l D₀ →
    let e := site.chart i
    ForcingJet J (registeredPrimaryWidth w) e.target (e '' D₀)
      (chartTensorField e (gramChange (W:=W) (U:=T) j l))
      (visitOrderMass J price * h^incomingExponent par) := by
  obtain ⟨c₀,reach⟩ := uniform_charged_column (M:=M) (S:=S) (ι₀:=ι₀) (κ:=κ) par angle radius C cn
  obtain ⟨c₁,window⟩ := installed_draw_width (M:=M) par
  refine ⟨⟨min (c₀:ℝ) (c₁:ℝ),lt_min c₀.property c₁.property⟩,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase tune order
    source std exp small site h J ord price w width i W T j l sw su D₀ closed owned old live plan e
  obtain ⟨wp,ws⟩ := window p _ std.2 exp (small.trans (min_le_right ..)) w width
  rcases plan with ⟨k,ℓ,I,ft,rest⟩
  letI : Fintype I := ft
  rcases rest with ⟨z,N,Z,O,rowCost,inverseCost,B,inside,convex,hz,op,incl,dom,seen,
    region,purchase,one,lift,curvature,reserve,rest⟩
  rcases rest with ⟨m,β,damping,ρ₁,moments,count,pd,freq,norms,form,rp,rs,high,decays,
    magnitude,left,right,coord,weight,mesh,χ,U,V,rest⟩
  rcases rest with ⟨fit,mask,seller,smooth,plateau,center,fullReal,fullImag,oldReal,oldImag,
    fee,solution,initial,nf,ns,start,allowed,cap,A,D₁,a,b,orders,rest⟩
  rcases rest with ⟨noImag,lead,solved⟩
  let d := registeredPrimaryWidth w
  have geo := reached_owner_geometry (S:=S) (k:=k) atlas win centers scale hs blocks g F₀
    sm μ L α ρ positive unit floor r p par phase tune order source i N (N.metric z) Z O
    op dom inside seen _ rowCost inverseCost purchase d wp ws
  have damp (x : X) : 0 ≤ m.damping x x :=
    (mul_nonneg pd.le (sq_nonneg _)).trans (decays x)
  have pos : 0 < α^2 := sq_pos_of_pos floor
  have nonneg : 0 ≤ max L 1 := zero_le_one.trans (le_max_right ..)
  have paid := reach k ℓ I atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit
    floor p phase tune source.1 (small.trans (min_le_left ..)) i z w width N Z inside convex
    hz order (by omega) rowCost inverseCost purchase B one lift curvature reserve m β freq norms
    damp form damping ρ₁ moments count pd rp rs high decays magnitude left right coord weight
    mask seller χ U V O smooth plateau center J fee solution nf ns initial start allowed O d 1
    (α^2) (max L 1) _ (1+inverseCost) 2 1 mesh pos nonneg fit le_rfl wp geo ord W T j l sw su
    D₀ closed owned old live O op incl ((dom.trans inside).trans N.inside)
    Subset.rfl Subset.rfl dom (fun x hx => ⟨seen (incl hx),region x hx⟩)
    fullReal fullImag oldReal oldImag A D₁ a b orders noImag lead solved
  have nn : 0 ≤ coveredColumnCost par J k N.stress fee solution initial L α B rowCost inverseCost
      damping ρ₁ moments count pd := zero_le_one.trans (le_max_left ..)
  exact paid.increase (mul_le_mul_of_nonneg_right (visit_mass_mono nn cap)
    (Real.rpow_nonneg p.positive.le _))

#print axioms installed_column

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
