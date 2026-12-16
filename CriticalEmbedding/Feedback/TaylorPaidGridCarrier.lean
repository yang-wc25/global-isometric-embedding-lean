import CriticalEmbedding.Feedback.HistoryGridCarrier

/-! # Common prices for the observed material carrier

The observed row fixes a request and a determinant fee. A joint purchase
may raise the upper prices and lower the immersion reserve. The center
test must then use the spectral fraction of that purchase. We choose its
threshold before the physical site and the register are supplied.
-/

noncomputable section
open Set Function Module Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff NNReal Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Installation Endpoint
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.NewBatch09
set_option backward.isDefEq.respectTransparency false

variable {n k stage levels : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X
local notation "Reg" => (ℕ⊕ℕ)

section
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Transport the six estimates, keeping the actual row, frame and domain. -/
theorem history_row_geometry_paid
    {R R' : MixedInverseRates} (pay : R.PaidBy R')
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (slope : ℝ)
    (G : X → CriticalEmbedding.E (criticalDim n))
    (frame : X → CriticalEmbedding.E k →L[ℝ] CriticalEmbedding.E (criticalDim n))
    (strength : X → CriticalEmbedding.E k →L[ℝ] CriticalEmbedding.E k)
    (O Z : Set X) (ell δ : ℝ) (nn : 0 ≤ δ) (J : ℕ)
    (geo : PhysicalSourceRowGeometry tensor slope G frame strength O Z ell (δ/2) J
      R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength) :
    PhysicalSourceRowGeometry tensor slope G frame strength O Z ell (δ/2) J
      R'.immersion R'.position (2*(R'.shapeJet:ℝ)) R'.rightInverse R'.frame R'.strength := by
  have wider : 2*(R.shapeJet:ℝ) ≤ 2*(R'.shapeJet:ℝ) :=
    mul_le_mul_of_nonneg_left (show (R.shapeJet:ℝ) ≤ R'.shapeJet from pay.shapeJet) (by norm_num)
  exact { geo with
    gram := fun x hx v =>
      (mul_le_mul_of_nonneg_right pay.immersion (sq_nonneg ‖v‖)).trans (geo.gram x hx v)
    position := fun i hi z hz => (geo.position i hi z hz).trans pay.position
    rows := fun i low hi z hz => (geo.rows i low hi z hz).trans
      (mul_le_mul_of_nonneg_right wider (div_nonneg nn (by norm_num)))
    inverse := fun z hz => (geo.inverse z hz).trans pay.inverse
    frameJets := fun i hi z hz =>
      ⟨(geo.frameJets i hi z hz).1.trans pay.frame,
        (geo.frameJets i hi z hz).2.trans pay.strength⟩ }

end

/-- The common rates are known when we choose the center tolerance. In
particular no comparison of two choices of spectral fraction is needed. -/
theorem history_grid_carrier_paid
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (collar : MaterialPhaseCollar atlas win.window)
    (J : ℕ) (jp : 1 ≤ J) (graph cap K price row inverse α value : ℝ)
    (hg : 1 ≤ graph) (cn : 0 ≤ cap) (kn : 0 ≤ K) (pn : 0 ≤ price)
    (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    ∃ request : MixedInverseRates, ∃ quote : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis request = request ∧
    ∃ fee : ℝ, 1 ≤ fee ∧
    ∀ (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts),
    request.PaidBy rates → quote.angles ≤ kernel.angles →
    quote.rowSlope ≤ kernel.rowSlope → quote.hessian ≤ kernel.hessian →
    ∀ (par : PhysicalFeedbackParameters n stage) (positive : 0 < levels)
      (A drift : ℝ), 1 ≤ A →
    let span := historyCenterSpan n A
    ∃ limit : Pos, ∀ base : MixedPhysicalSite Reg L n M,
      base.atlas = atlas → base.window = win.window → base.amplitude ≤ (limit:ℝ) →
    let h := base.amplitude
    let ref := h^(blockExponent stage+2*par.β)
    let ell := Real.sqrt ref
    let reach := h^(blockExponent stage/2-par.β)
    let δ := materialCenterReserve h par.detLoss fee
    ∀ (u : Pos), (u:ℝ) = 33*h^(blockExponent stage/2-blockExponent stage/640)/128 → (u:ℝ) ≤ 1 →
    ∀ (src : Reg → L) (letter : Reg → Cov) (offset wave : Reg → ℝ),
    ∀ φ : Reg → M → ℝ, φ = (fun a =>
      (collar.affine base.center base.scale (src a) (letter a) (offset a)).phase) →
    let site := base.withMaterialPhases φ wave
    ∀ (o i : L) (word : Reg →₀ ℤ) (level : Reg → ℕ) (z : X) (radius : ℝ),
    0 ≤ radius → 2*radius ≤ collar.radius →
    let Z := closedBall z radius
    let ob := site.chart o
    let own := site.chart i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let G := site.G ∘ (ob.symm : X → M)
    Z ⊆ site.obs o → (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4 →
    (∀ a ∈ word.support, level a ≤ levels ∧
      wave a = (bandWidth par levels h (level a))^2 ∧ ref ≤ wave a ∧
      ‖letter a‖ ≤ price ∧ ∃ y ∈ Z, ob.symm y ∈ win.window (src a)) →
    ∀ {order Q : ℕ}, J ≤ order → J ≤ Q →
    ∀ (N : NormalMeanChart S k site.reference own site.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (room : Set X) (c y : X),
    N.stress = tensor → PurchasedNormalRowBounds N metric order room (128*(u:ℝ)) row inverse →
    closedBall c (8*(u:ℝ)) ⊆ room → room ⊆ N.domain → y ∈ closedBall c (4*(u:ℝ)) →
    (∀ x ∈ Z, ob.symm x ∈ site.window i ∧ back x ∈ closedBall c (8*(u:ℝ)) ∧
      dist (back x) y ≤ span*reach) →
    (∀ x ∈ site.obs o, ∀ v : X, α^2*‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2) →
    (∀ j ≤ Q, ∀ x ∈ site.obs o, ell^j*‖iteratedFDeriv ℝ (j+1) G x‖ ≤ value) →
    ∀ frozen : Reg → Cov,
    let freq := fun a => (frozen a).comp (fderiv ℝ back z)
    let ξ := materialSignedReading word ref wave frozen
    (∀ a ∈ word.support, ‖frozen a‖ ≤ cap ∧ ‖freq a‖ ≤ K ∧
      dist (fderiv ℝ (site.phase o a) z) (freq a) ≤ drift*(reach/(u:ℝ))) →
    ∀ (old : (N.row y).ker ≃ₗᵢ[ℝ] X) (tested : ℝ), h^par.detLoss < tested →
    tested ≤ graph*|(materialGridCenterMatrix tensor dual basis (N.row y) old ξ).det| →
    Nonempty (MaterialGridCarrierSource (q:=k) site tensor dual basis rates kernel J o word z radius
      (blockExponent stage+2*par.β) δ) := by
  obtain ⟨T,_,assemble⟩ := history_fine_collared_material_source
    (Key:=Reg) (S:=S) (F:=X) (q:=k) (stage:=stage) (levels:=levels) atlas win.window collar J jp
  obtain ⟨B,_,P,_,realize⟩ := history_grid_row tensor atlas win.window win.closed win.inside J
  let cost := fun j => ∑ l : Fin k,
    materialTensorPullbackPrice j B*(‖physicalNormalColumnRead tensor l‖*row)
  let paid : ℝ≥0 := ⟨price,pn⟩
  obtain ⟨request,quote,stable,first₀,hess₀,higher₀,angles₀,slope₀,record⟩ :=
    history_observer_budget (q:=k) (S:=S) basis J α ap T K value (1+P*inverse)
      (((J.factorial:ℝ)*B^J)*2) paid cost
  obtain ⟨fee,one,check⟩ := history_grid_spectrum (stage:=stage) tensor dual basis
    atlas win.window win.closed win.inside hg cn
  refine ⟨request,quote,stable,fee,one,?_⟩
  intro rates kernel pay anglePay rowPay hessPay par positive A drift big span
  have first := first₀.trans (show (request.phase:ℝ) ≤ rates.phase from pay.phase)
  have hess := hess₀.trans (show (quote.hessian:ℝ) ≤ kernel.hessian from hessPay)
  have higher := higher₀.trans (show (request.phaseJet:ℝ) ≤ rates.phaseJet from pay.phaseJet)
  have angles := angles₀.trans (show (quote.angles:ℝ) ≤ kernel.angles from anglePay)
  have slope := slope₀.trans (show (quote.rowSlope:ℝ) ≤ kernel.rowSlope from rowPay)
  obtain ⟨limit,covered⟩ := check par (drift:=drift) big rn up
    (kernel.spectralFraction tensor dual basis rates).property
  refine ⟨limit,?_⟩
  intro base same aligned small h ref ell reach δ u width short src letter offset wave φ affine
  subst φ
  intro site o i word level z radius rad diameter Z ob own back G seen mass labels order Q high highQ
    N metric room c y nt priceAt holds domain lattice visits gram jets frozen freq ξ measured old tested gap paidAt
  obtain ⟨dp,narrow,ratio,fits,accuracy,transfer⟩ := covered site same aligned small u width short
  have position : MapsTo back Z room := fun x hx => holds (visits x hx).2.1
  have upos := u.property
  obtain ⟨O,opened,within,target,sameRow,slopeAt,geo⟩ :=
    realize site same aligned o i high highQ N metric nt room Z (128*(u:ℝ)) row inverse priceAt
      seen domain position (fun x hx => (visits x hx).1) u ell (δ/2) α value short
      (by linarith only [upos]) (Real.sqrt_nonneg _) narrow ratio ap
      (fun x hx => gram x (seen hx)) (fun j hj x hx => jets j hj x (seen hx))
  have center : z ∈ Z := mem_closedBall_self rad
  have live := visits z center
  let frame := N.frame ∘ back
  let strength := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
  let grid := physicalMaterialShapeRow tensor site.slope G frame strength z
  obtain ⟨e,det⟩ := transfer i o N metric room c y z priceAt holds domain lattice (seen center)
    live.1 live.2.1 live.2.2 grid (sameRow z (within center)) (geo.onto z (within center))
    word frozen (fun a ha => (labels a ha).2.2.1) mass (fun a ha => (measured a ha).1)
    old tested gap paidAt
  exact assemble base same aligned src letter offset wave par positive tensor dual basis rates kernel
    o word mass level (fun a ha => (labels a ha).1) (fun a ha => (labels a ha).2.1)
    z radius fee paid rad diameter one (fun a ha => (labels a ha).2.2.2.1) first hess higher
    fits seen (fun a ha => (labels a ha).2.2.2.2) O opened within target frame strength freq K kn
    (fun a ha => (measured a ha).2.1) angles (fun a ha => (measured a ha).2.2.trans accuracy)
    e det (fun x hx => (slopeAt x hx).trans slope)
    (history_row_geometry_paid pay tensor site.slope G frame strength O Z ell δ dp.le J
      (record tensor site.slope G frame strength O Z ell δ dp.le geo))

#print axioms history_row_geometry_paid
#print axioms history_grid_carrier_paid

/-- Keep the stencil times fixed while purchasing a calibrated larger geometric reach. -/
theorem history_grid_carrier_paid_at_aperture
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (collar : MaterialPhaseCollar atlas win.window)
    (J : ℕ) (jp : 1 ≤ J) (graph cap K price row inverse α value : ℝ)
    (hg : 1 ≤ graph) (cn : 0 ≤ cap) (kn : 0 ≤ K) (pn : 0 ≤ price)
    (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    ∃ request : MixedInverseRates, ∃ quote : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis request = request ∧
    ∃ fee : ℝ, 1 ≤ fee ∧
    ∀ (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts),
    request.PaidBy rates → quote.angles ≤ kernel.angles →
    quote.rowSlope ≤ kernel.rowSlope → quote.hessian ≤ kernel.hessian →
    ∀ (par aperture : PhysicalFeedbackParameters n stage),
    par.β ≤ aperture.β → aperture.detLoss = par.detLoss →
    ∀ (positive : 0 < levels)
      (A drift : ℝ), 1 ≤ A →
    let span := historyCenterSpan n A
    ∃ limit : Pos, ∀ base : MixedPhysicalSite Reg L n M,
      base.atlas = atlas → base.window = win.window → base.amplitude ≤ (limit:ℝ) →
    let h := base.amplitude
    let ref := h^(blockExponent stage+2*par.β)
    let ell := Real.sqrt ref
    let reach := h^(blockExponent stage/2-aperture.β)
    let δ := materialCenterReserve h par.detLoss fee
    ∀ (u : Pos), (u:ℝ) = 33*h^(blockExponent stage/2-blockExponent stage/640)/128 → (u:ℝ) ≤ 1 →
    ∀ (src : Reg → L) (letter : Reg → Cov) (offset wave : Reg → ℝ),
    ∀ φ : Reg → M → ℝ, φ = (fun a =>
      (collar.affine base.center base.scale (src a) (letter a) (offset a)).phase) →
    let site := base.withMaterialPhases φ wave
    ∀ (o i : L) (word : Reg →₀ ℤ) (level : Reg → ℕ) (z : X) (radius : ℝ),
    0 ≤ radius → 2*radius ≤ collar.radius →
    let Z := closedBall z radius
    let ob := site.chart o
    let own := site.chart i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let G := site.G ∘ (ob.symm : X → M)
    Z ⊆ site.obs o → (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4 →
    (∀ a ∈ word.support, level a ≤ levels ∧
      wave a = (bandWidth par levels h (level a))^2 ∧ ref ≤ wave a ∧
      ‖letter a‖ ≤ price ∧ ∃ y ∈ Z, ob.symm y ∈ win.window (src a)) →
    ∀ {order Q : ℕ}, J ≤ order → J ≤ Q →
    ∀ (N : NormalMeanChart S k site.reference own site.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (room : Set X) (c y : X),
    N.stress = tensor → PurchasedNormalRowBounds N metric order room (128*(u:ℝ)) row inverse →
    closedBall c (8*(u:ℝ)) ⊆ room → room ⊆ N.domain → y ∈ closedBall c (4*(u:ℝ)) →
    (∀ x ∈ Z, ob.symm x ∈ site.window i ∧ back x ∈ closedBall c (8*(u:ℝ)) ∧
      dist (back x) y ≤ span*reach) →
    (∀ x ∈ site.obs o, ∀ v : X, α^2*‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2) →
    (∀ j ≤ Q, ∀ x ∈ site.obs o, ell^j*‖iteratedFDeriv ℝ (j+1) G x‖ ≤ value) →
    ∀ frozen : Reg → Cov,
    let freq := fun a => (frozen a).comp (fderiv ℝ back z)
    let ξ := materialSignedReading word ref wave frozen
    (∀ a ∈ word.support, ‖frozen a‖ ≤ cap ∧ ‖freq a‖ ≤ K ∧
      dist (fderiv ℝ (site.phase o a) z) (freq a) ≤ drift*(reach/(u:ℝ))) →
    ∀ (old : (N.row y).ker ≃ₗᵢ[ℝ] X) (tested : ℝ), h^par.detLoss < tested →
    tested ≤ graph*|(materialGridCenterMatrix tensor dual basis (N.row y) old ξ).det| →
    Nonempty (MaterialGridCarrierSource (q:=k) site tensor dual basis rates kernel J o word z radius
      (blockExponent stage+2*par.β) δ) := by
  obtain ⟨T,_,assemble⟩ := history_fine_collared_material_source
    (Key:=Reg) (S:=S) (F:=X) (q:=k) (stage:=stage) (levels:=levels) atlas win.window collar J jp
  obtain ⟨B,_,P,_,realize⟩ := history_grid_row tensor atlas win.window win.closed win.inside J
  let cost := fun j => ∑ l : Fin k,
    materialTensorPullbackPrice j B*(‖physicalNormalColumnRead tensor l‖*row)
  let paid : ℝ≥0 := ⟨price,pn⟩
  obtain ⟨request,quote,stable,first₀,hess₀,higher₀,angles₀,slope₀,record⟩ :=
    history_observer_budget (q:=k) (S:=S) basis J α ap T K value (1+P*inverse)
      (((J.factorial:ℝ)*B^J)*2) paid cost
  obtain ⟨fee,one,check⟩ := history_grid_spectrum_at_aperture (stage:=stage) tensor dual basis
    atlas win.window win.closed win.inside hg cn
  refine ⟨request,quote,stable,fee,one,?_⟩
  intro rates kernel pay anglePay rowPay hessPay par aperture pitch sameFloor positive A drift big span
  have first := first₀.trans (show (request.phase:ℝ) ≤ rates.phase from pay.phase)
  have hess := hess₀.trans (show (quote.hessian:ℝ) ≤ kernel.hessian from hessPay)
  have higher := higher₀.trans (show (request.phaseJet:ℝ) ≤ rates.phaseJet from pay.phaseJet)
  have angles := angles₀.trans (show (quote.angles:ℝ) ≤ kernel.angles from anglePay)
  have slope := slope₀.trans (show (quote.rowSlope:ℝ) ≤ kernel.rowSlope from rowPay)
  obtain ⟨limit,covered⟩ := check par aperture pitch sameFloor (drift:=drift) big rn up
    (kernel.spectralFraction tensor dual basis rates).property
  refine ⟨limit,?_⟩
  intro base same aligned small h ref ell reach δ u width short src letter offset wave φ affine
  subst φ
  intro site o i word level z radius rad diameter Z ob own back G seen mass labels order Q high highQ
    N metric room c y nt priceAt holds domain lattice visits gram jets frozen freq ξ measured old tested gap paidAt
  obtain ⟨dp,narrow,ratio,fits,accuracy,transfer⟩ := covered site same aligned small u width short
  have position : MapsTo back Z room := fun x hx => holds (visits x hx).2.1
  have upos := u.property
  obtain ⟨O,opened,within,target,sameRow,slopeAt,geo⟩ :=
    realize site same aligned o i high highQ N metric nt room Z (128*(u:ℝ)) row inverse priceAt
      seen domain position (fun x hx => (visits x hx).1) u ell (δ/2) α value short
      (by linarith only [upos]) (Real.sqrt_nonneg _) narrow ratio ap
      (fun x hx => gram x (seen hx)) (fun j hj x hx => jets j hj x (seen hx))
  have center : z ∈ Z := mem_closedBall_self rad
  have live := visits z center
  let frame := N.frame ∘ back
  let strength := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
  let grid := physicalMaterialShapeRow tensor site.slope G frame strength z
  obtain ⟨e,det⟩ := transfer i o N metric room c y z priceAt holds domain lattice (seen center)
    live.1 live.2.1 live.2.2 grid (sameRow z (within center)) (geo.onto z (within center))
    word frozen (fun a ha => (labels a ha).2.2.1) mass (fun a ha => (measured a ha).1)
    old tested gap paidAt
  exact assemble base same aligned src letter offset wave par positive tensor dual basis rates kernel
    o word mass level (fun a ha => (labels a ha).1) (fun a ha => (labels a ha).2.1)
    z radius fee paid rad diameter one (fun a ha => (labels a ha).2.2.2.1) first hess higher
    fits seen (fun a ha => (labels a ha).2.2.2.2) O opened within target frame strength freq K kn
    (fun a ha => (measured a ha).2.1) angles (fun a ha => (measured a ha).2.2.trans accuracy)
    e det (fun x hx => (slopeAt x hx).trans slope)
    (history_row_geometry_paid pay tensor site.slope G frame strength O Z ell δ dp.le J
      (record tensor site.slope G frame strength O Z ell δ dp.le geo))


#print axioms history_grid_carrier_paid_at_aperture

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
