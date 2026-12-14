import CriticalEmbedding.Feedback.HistoryHermitePlacement
import CriticalEmbedding.Feedback.HistoryFineFlight

/-! # The sampled Gaussian and its registered return

Use the centred family of masks on the original body. Its centre gain is
exactly one, independently of the number of Hermite returns. The price
uses only the bounds of the original polynomial tuple and the prepaid
profile costs, even after inserting the two fields in the global list. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary CriticalEmbedding.Feedback

variable {n r : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

@[reducible] private local instance historyChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance historyChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))


@[reducible] private local instance columnChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance columnChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

/-- One common purchase covers the denominator, position and marking
costs. Both Hessian forms and both vectors are counted. -/
def historyVisitBound (L α row inverse freq right Cχ : ℝ) : ℝ :=
  max 1 (max (α⁻¹) (max (α⁻¹*L) (max (2*inverse*(1+row))
    (max (2*freq) (max right Cχ)))))

theorem history_visit_bound (L α row inverse freq right Cχ : ℝ)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (β : Fin 2 → StrongDual ℝ X)
    (tuple : ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ freq)
    (pair : ‖β‖ ≤ right) :
    let B := historyVisitBound L α row inverse freq right Cχ
    1 ≤ B ∧ α⁻¹ ≤ B ∧ α⁻¹*L ≤ B ∧ 2*inverse*(1+row) ≤ B ∧
    ‖m.frequency‖ ≤ B ∧ (∀ j, ‖β j‖ ≤ B) ∧ ‖m.damping‖+‖m.chirp‖ ≤ B ∧
    ‖m.realCoeff 0‖+‖m.imagCoeff 0‖ ≤ B ∧ Cχ ≤ B := by
  intro B
  have inv : max (α⁻¹) (max (α⁻¹*L) (max (2*inverse*(1+row))
      (max (2*freq) (max right Cχ)))) ≤ B := le_max_right _ _
  have size : max (α⁻¹*L) (max (2*inverse*(1+row)) (max (2*freq) (max right Cχ))) ≤ B := (le_max_right _ _).trans inv
  have sec : max (2*inverse*(1+row)) (max (2*freq) (max right Cχ)) ≤ B := (le_max_right _ _).trans size
  have sym : max (2*freq) (max right Cχ) ≤ B := (le_max_right _ _).trans sec
  have twice : 2*freq ≤ B := (le_max_left _ _).trans sym
  have last : max right Cχ ≤ B := (le_max_right _ _).trans sym
  simp only [Prod.norm_def,max_le_iff] at tuple
  obtain ⟨hf,hd,hc,hr,hi⟩ := tuple
  exact ⟨le_max_left _ _,(le_max_left _ _).trans inv,(le_max_left _ _).trans size,
    (le_max_left _ _).trans sec,by linarith only [hf,twice,norm_nonneg m.frequency],
    fun j => (norm_le_pi_norm β j).trans (pair.trans ((le_max_left _ _).trans last)),
    by linarith only [hd,hc,twice],by linarith only [hr,hi,twice],(le_max_right _ _).trans last⟩

#print axioms historyVisitBound
#print axioms history_visit_bound

variable {M ι₀ κ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k ℓ : ℕ}

theorem history_column_region (ob : OpenPartialHomeomorph M X)
    (z center : X) (w : Pos) {ρ u : ℝ} (pos : 0 < ρ) (up : 0 < u)
    (nearby : z ∈ closedBall center (4*u)) (flight : (w:ℝ)*(2/ρ) ≤ u)
    (inside : ball center (8*u) ⊆ ob.target) :
    let K := primaryCutoffBody (fun y => physicalGroundCutoff n (ρ • y)) z w
    z ∈ ball center (8*u) ∧ K ⊆ ball center (8*u) ∧
    ob '' (ob.symm '' K) ⊆ ball center (8*u) ∧
    ∀ y ∈ ob '' (ob.symm '' K), ‖y-z‖ ≤ (w:ℝ)*(2/ρ) := by
  intro K
  have c : dist z center ≤ 4*u := mem_closedBall.mp nearby
  have size : ∀ y ∈ K, ‖y-z‖ ≤ (w:ℝ)*(2/ρ) := (history_column_body z w pos).2
  have contained : K ⊆ ball center (8*u) := by
    intro y hy
    have step : dist y z ≤ u := by rw [dist_eq_norm]; exact (size y hy).trans flight
    exact mem_ball.mpr ((dist_triangle y z center).trans_lt (by linarith only [step,c,up]))
  have body : ob '' (ob.symm '' K) ⊆ K := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [ob.right_inv (inside (contained hx))]
  exact ⟨mem_ball.mpr (by linarith only [c,up]),contained,body.trans contained,
    fun y hy => size y (body hy)⟩

#print axioms history_column_region

variable [BoundarylessManifold 𝓘(ℝ,E n) M] [T2Space M] [CompactSpace M]

/-- Use the same order, atlas, map, and scale as the charged correction.
The cutoff is chosen before the state and works for every owner and
every sampled width below the current block width. -/
theorem history_reached_geometry (par : PhysicalFeedbackParameters n r) :
    ∃ limit : Pos,
    ∀ (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
      (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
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
    let t := 33*h^(blockExponent r/2-blockExponent r/640)
    ∀ (w : Pos), (w:ℝ) ≤ Real.sqrt (h^blockExponent r) →
    ∀ (i : ι₀) (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (met : S ≃L[ℝ] StrongDual ℝ S) (Z O : Set X),
    IsOpen O → O ⊆ Z → Z ⊆ N.domain → O ⊆ site.obs i →
    ∀ row inverse : ℝ, PurchasedNormalRowBounds N met order Z t row inverse →
    let G := site.reference ∘ ((site.chart i).symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let fee := ∑ j : Fin k, ‖physicalNormalColumnRead N.stress j‖
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O O (registeredPrimaryWidth w) 1 order
      ((scale:ℝ)^2*α^2) ((scale:ℝ)*max L 1) (fee*row) (1+inverse) 2 1 := by
  obtain ⟨limit,window⟩ := installed_draw_width (M:=M) par
  refine ⟨limit,?_⟩
  intro atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor p phase tune
    order source std exp small site h t w width i N met Z O op sub dom seen row inverse purchase
  obtain ⟨fit,within⟩ := window p _ std.2 exp small w width
  have paid := reached_owner_geometry (S:=S) (k:=k) atlas win centers scale hs blocks g F₀
    sm μ L α ρ positive unit floor r p par phase tune order source i N met Z O
    op sub dom seen t row inverse purchase (registeredPrimaryWidth w) fit within
  exact reference_hermite_geometry site i N met Z O op sub dom purchase
    (registeredPrimaryWidth w) fit paid

#print axioms history_reached_geometry

/-- Insert the actual forced profiles at an arbitrary pair of indices.
The input position readings are obtained from the stencil on the full
chart. The two smooth global sums are constructed on the same body before
choosing their receiving list or their final address. -/
theorem history_placed_column
    (par : PhysicalFeedbackParameters n r) (J order need moments : ℕ)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (L α row inverse freq right floor : ℝ) (pd : 0 < floor)
    (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (fnn : ∀ p, 0 ≤ fee p) (snn : ∀ p, 0 ≤ solution p) (zero : 0 ≤ initial)
    (grade : ℕ → ℕ) (hi : ∀ p, 8*(J+1)+1 ≤ grade p) (low : ∀ p, grade p ≤ need)
    (many : blockExponent r/1024 ≤ 2*par.β*(moments:ℝ))
    (site : MixedPhysicalSite κ ι₀ n M) (unit : site.amplitude ≤ 1)
    (i : ι₀) (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (tensor : N.stress = stress)
    (Z : Set X) (inside : Z ⊆ N.domain) (metric : ∀ z ∈ Z, N.metric z = met)
    (z center : X) (w : Pos) (m : PolynomialMark (Fin 1) n (criticalDim n))
    (coord : Fin n → StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (damp : ∀ y, floor*‖y‖^2 ≤ m.damping y y)
    (tuple : ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ freq)
    (pair : ‖β‖ ≤ right)
    (left : m.realCoeff 0 = N.groundVector z m.frequency (β 0))
    (rightEq : m.imagCoeff 0 = N.groundVector z m.frequency (β 1)) :
    let ob := site.chart i
    let h := site.amplitude
    let t := 33*h^(blockExponent r/2-blockExponent r/640)
    let u := t/128
    let ρ := h^par.β
    let O := ball center (8*u)
    let d₀ := registeredPrimaryWidth w
    let χ := historyFineMask ℓ z w ρ
    let Cχ := (history_fine_masks n ℓ need).choose
    let B := historyVisitBound L α row inverse freq right Cχ
    let price := coveredColumnCost par J k stress fee solution initial L α B row inverse
      floor (1/4) moments 1 pd
    let shape := fun y => physicalGroundCutoff n (ρ • y)
    let K := primaryCutoffBody shape z w
    let body := ob.symm '' K
    let amp := fun side => shape • m.chartAmplitude shape coord
      (fun _ => 0) (fun _ _ => 0) false side 0
    let carrier := doubleVisitPhase d₀ z m.frequency
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let vals := registeredFineValues fee h par.η (7*(blockExponent r/5120)) initial
    0 < u → z ∈ closedBall center (4*u) → (w:ℝ)*(2/ρ) ≤ u →
    O ⊆ Z → O ⊆ site.obs i → PurchasedNormalRowBounds N met order Z t row inverse →
    ∀ {cG G₀ R₀ R_B F₀ E₀ : ℝ},
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O O d₀ 1 order
      cG G₀ R₀ R_B F₀ E₀ →
    ∀ (A D₁ : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)),
    D₁ 0 = 0 →
    (∀ y, A 0 y = registeredPrimaryScale d₀ *
        (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) →
    (∀ p : Fin (ℓ+1), ∀ j ≤ grade p.val, RegisteredProfileCosts (grade p.val) j
      (A p.val) (D₁ p.val) (a p.val) (b p.val)
      (solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val))) →
    ∃ U V : Unit → ℕ → M → Y,
    let u₀ := ∑ p ∈ Finset.range (ℓ+1), (1:ℝ) • ∑ j, U j p
    let v₀ := ∑ p ∈ Finset.range (ℓ+1), (1:ℝ) • ∑ j, V j p
    (∀ j, ∀ p : Fin (ℓ+1),
      ContMDiff IM IY ∞ (U j p.val) ∧ ContMDiff IM IY ∞ (V j p.val) ∧
      tsupport (U j p.val) ⊆ body ∧ tsupport (V j p.val) ⊆ body ∧
      RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob O (χ p.val)
        (ordinaryReturnCovectors z d₀ β carrier (A p.val) (D₁ p.val) (a p.val) (b p.val))
        carrier 0 0 (U j p.val) (V j p.val)) ∧
    ContMDiff IM IY ∞ u₀ ∧ ContMDiff IM IY ∞ v₀ ∧
    tsupport u₀ ⊆ body ∧ tsupport v₀ ⊆ body ∧
    ∀ (W T : QuarticWeight n M) (j : Fin W.count) (l : Fin T.count),
    EqOn (W.realField j ∘ (ob.symm : X → M))
      (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w) ob.target →
    EqOn (W.imagField j ∘ (ob.symm : X → M))
      (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w) ob.target →
    T.realField l = u₀ → T.imagField l = v₀ →
    SolvedColumn.{_,_,_,0} (W:=W) (T:=T) S par J order 2 (solution 0*initial) L α price site w i j l body := by
  intro ob h t u ρ O d₀ χ Cχ B price shape K body amp carrier G str vals
    up nearby flight contained seen purchase cG G₀ R₀ R_B F₀ E₀ geo A D₁ a b base lead profiles
  have hp : 0 < h := site.positive
  have pos : 0 < ρ := Real.rpow_pos_of_pos hp _
  have narrow : ρ ≤ 1 := Real.rpow_le_one hp.le unit par.beta_pos.le
  have target : O ⊆ ob.target := contained.trans (inside.trans N.inside)
  obtain ⟨here,buffer,domain,close⟩ := history_column_region ob z center w pos up nearby flight target
  have paid : PurchasedNormalRowBounds N (N.metric z) order O t row inverse := by
    rw [metric z (contained here)]
    exact ⟨fun x hx => purchase.1 x (contained hx),fun v hv A₀ incl =>
      purchase.2 v hv A₀ (incl.trans contained)⟩
  obtain ⟨one,alpha,force,inv,frequency,beta,forms,vectors,cut⟩ :=
    history_visit_bound L α row inverse freq right Cχ m β tuple pair
  obtain ⟨_,_,held,smooth,jet,_,_,_,flat,centered⟩ :=
    (history_fine_masks n ℓ need).choose_spec.2 grade low z w ρ pos narrow
  let window := fun _ : Unit => χ
  have compact : IsCompact K := (history_column_body z w pos).1
  obtain ⟨U,V,su,sv,ku,kv,reps⟩ := history_registered_placement (ℓ:=ℓ)
    site i N z (inside (contained here)) O K (isOpen_ball) (contained.trans inside) compact
    buffer w m.frequency β window 1 (fun _ => A) (fun _ => D₁) (fun _ => a) (fun _ => b)
    (fun _ p => ⟨(smooth p.val).contDiffOn,held p.val⟩) geo
  refine ⟨U,V,reps,su,sv,ku,kv,?_⟩
  intro W T j l re im real imag
  let weight := fun _ : X => (1:ℝ)
  have gain : visitGain (fun a => window a 0) z (weight z) = 1 := by
    simp [visitGain,window,weight,show χ 0 z = 1 from centered]
  have flat₀ (y : X) (hy : ‖y‖ < (1/4:ℝ)*h^(-par.β)) :
      χ 0 =ᶠ[𝓝 (z+(w:ℝ) • y)] (fun _ => 1) := by
    rw [Real.rpow_neg hp.le] at hy
    exact flat y hy
  have wt : ∀ v : Pos, (v:ℝ) = t/128 → ForcingJet order v univ univ weight B := by
    intro v _
    exact (ForcingJet.const (1:ℝ)).increase (by simpa using one)
  have shapeEq : (fun y => weight (z+(w:ℝ) • y) * physicalGroundCutoff n (ρ • y)) = shape := by
    funext y
    exact one_mul _
  refine ⟨k,ℓ,Unit,inferInstance,z,N,O,O,row,inverse,B,contained.trans inside,
    convex_ball _ _,here,isOpen_ball,domain,Subset.rfl,seen,close,paid,one,alpha,force,inv,
    m,β,floor,1/4,moments,1,pd,frequency,beta,forms,by norm_num,by norm_num,many,damp,
    vectors,left,rightEq,coord,weight,d₀,window,U,V,?_⟩
  intro cut₀ χ₀ g F H old ampl
  refine ⟨le_rfl,fun _ => by simp [weight],wt,fun _ => (smooth 0).continuous,
    fun _ y _ small => flat₀ y small,fun _ => ⟨(),subset_tsupport _ ?_⟩,
    ?_,?_,?_,?_,fee,solution,initial,fnn,snn,zero,le_rfl,?_,
    (fun _ => A),(fun _ => D₁),(fun _ => a),(fun _ => b),grade,
    fun _ => base,fun _ => lead,?_⟩
  · change χ 0 z ≠ 0
    exact (show χ 0 z = 1 from centered).trans_ne one_ne_zero
  · have g₀ : g = 1 := gain
    simpa [F,g₀] using real
  · have g₀ : g = 1 := gain
    simpa [H,g₀] using imag
  · have oldEq : old = shape := shapeEq
    unfold ampl
    rw [oldEq]
    exact re.mono target
  · have oldEq : old = shape := shapeEq
    unfold ampl
    rw [oldEq]
    exact im.mono target
  · rw [tensor]
  · intro p
    refine ⟨hi p.val,?_,fun _ => (jet p.val O).increase cut,fun _ => profiles p,?_⟩
    · intro x _
      exact (Finset.card_le_univ _).trans (show Fintype.card Unit ≤ 1 by simp)
    · intro i₀
      exact (reps i₀ p).2.2.2.2

#print axioms history_placed_column

/-- Project the same two sums for a consumer that needs only the
measured mean. The placement above retains each summand and its
representative for the subsequent forcing estimates. -/
theorem history_solved_column
    (par : PhysicalFeedbackParameters n r) (J order need moments : ℕ)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (L α row inverse freq right floor : ℝ) (pd : 0 < floor)
    (fee solution : Fin (ℓ+1) → ℝ) (initial : ℝ)
    (fnn : ∀ p, 0 ≤ fee p) (snn : ∀ p, 0 ≤ solution p) (zero : 0 ≤ initial)
    (grade : ℕ → ℕ) (hi : ∀ p, 8*(J+1)+1 ≤ grade p) (low : ∀ p, grade p ≤ need)
    (many : blockExponent r/1024 ≤ 2*par.β*(moments:ℝ))
    (site : MixedPhysicalSite κ ι₀ n M) (unit : site.amplitude ≤ 1)
    (i : ι₀) (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (tensor : N.stress = stress)
    (Z : Set X) (inside : Z ⊆ N.domain) (metric : ∀ z ∈ Z, N.metric z = met)
    (z center : X) (w : Pos) (m : PolynomialMark (Fin 1) n (criticalDim n))
    (coord : Fin n → StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (damp : ∀ y, floor*‖y‖^2 ≤ m.damping y y)
    (tuple : ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ freq)
    (pair : ‖β‖ ≤ right)
    (left : m.realCoeff 0 = N.groundVector z m.frequency (β 0))
    (rightEq : m.imagCoeff 0 = N.groundVector z m.frequency (β 1)) :
    let ob := site.chart i
    let h := site.amplitude
    let t := 33*h^(blockExponent r/2-blockExponent r/640)
    let u := t/128
    let ρ := h^par.β
    let O := ball center (8*u)
    let d₀ := registeredPrimaryWidth w
    let χ := historyFineMask ℓ z w ρ
    let Cχ := (history_fine_masks n ℓ need).choose
    let B := historyVisitBound L α row inverse freq right Cχ
    let price := coveredColumnCost par J k stress fee solution initial L α B row inverse
      floor (1/4) moments 1 pd
    let shape := fun y => physicalGroundCutoff n (ρ • y)
    let K := primaryCutoffBody shape z w
    let body := ob.symm '' K
    let amp := fun side => shape • m.chartAmplitude shape coord
      (fun _ => 0) (fun _ _ => 0) false side 0
    let carrier := doubleVisitPhase d₀ z m.frequency
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let vals := registeredFineValues fee h par.η (7*(blockExponent r/5120)) initial
    0 < u → z ∈ closedBall center (4*u) → (w:ℝ)*(2/ρ) ≤ u →
    O ⊆ Z → O ⊆ site.obs i → PurchasedNormalRowBounds N met order Z t row inverse →
    ∀ {cG G₀ R₀ R_B F₀ E₀ : ℝ},
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O O d₀ 1 order
      cG G₀ R₀ R_B F₀ E₀ →
    ∀ (A D₁ : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X)),
    D₁ 0 = 0 →
    (∀ y, A 0 y = registeredPrimaryScale d₀ *
        (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) →
    (∀ p : Fin (ℓ+1), ∀ j ≤ grade p.val, RegisteredProfileCosts (grade p.val) j
      (A p.val) (D₁ p.val) (a p.val) (b p.val)
      (solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val))) →
    ∃ u₀ v₀ : M → Y, ContMDiff IM IY ∞ u₀ ∧ ContMDiff IM IY ∞ v₀ ∧
    tsupport u₀ ⊆ body ∧ tsupport v₀ ⊆ body ∧
    ∀ (W T : QuarticWeight n M) (j : Fin W.count) (l : Fin T.count),
    EqOn (W.realField j ∘ (ob.symm : X → M))
      (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w) ob.target →
    EqOn (W.imagField j ∘ (ob.symm : X → M))
      (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w) ob.target →
    T.realField l = u₀ → T.imagField l = v₀ →
    SolvedColumn.{_,_,_,0} (W:=W) (T:=T) S par J order 2 (solution 0*initial) L α price site w i j l body := by
  intro ob h t u ρ O d₀ χ Cχ B price shape K body amp carrier G str vals
    up nearby flight contained seen purchase cG G₀ R₀ R_B F₀ E₀ geo A D₁ a b base lead profiles
  obtain ⟨U,V,_,su,sv,ku,kv,solved⟩ :=
    history_placed_column par J order need moments stress L α row inverse freq right floor pd
      fee solution initial fnn snn zero grade hi low many site unit i N met tensor Z inside metric
      z center w m coord β damp tuple pair left rightEq up nearby flight contained seen purchase
      geo A D₁ a b base lead profiles
  exact ⟨_,_,su,sv,ku,kv,solved⟩

#print axioms history_solved_column

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
