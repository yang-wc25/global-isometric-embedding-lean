import CriticalEmbedding.Coefficients.NativeFundedPostFrame
import CriticalEmbedding.Coefficients.NativeFundedShapeDomains
import CriticalEmbedding.Coefficients.NativeFundedShapePrices

/-! The geometry and numerical fields of the terminal shape input
are evaluated on the same realized post-pulse map. The shape price
uses the original seven component bounds and the prices that precede
the late choice of widths. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology BigOperators NNReal InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.PulseStageMetricBudget Convergence Convergence.Smoothing

variable {n m k N J q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E N
local notation "IM" => 𝓘(ℝ,X)

private theorem shape_floor_positive (B a : ℝ) (ha : 0<a) (j : ℕ) :
    0<(ordinaryReserves B a j).2 := by
  induction j with
  | zero => exact ha
  | succ j ih => exact half_pos ih

/-- The target dimension follows from the actual complete output order. -/
theorem funded_frame_dimension (hn : 0<n) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin ((2*n-1)-n))) :
    q+n=(2*n-1)+(m+1) := by
  have h := Fintype.card_congr names
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit] at h
  omega

def fundedShapePrices (fees : FundedShapeCaps) (hist : HistoryPrices) (J m q : ℕ)
    (B a : ℝ) (ha : 0<a) (column divided axes cut : ℝ≥0) : ShapePrices :=
  fees.prices J q (ordinaryReserves B a (m+1)).2 (shape_floor_positive B a ha _)
    (max hist.oldFirst divided) column ((q:ℝ≥0)*((2:ℝ≥0)^J*(1+cut)*axes))

universe invoiceLab

/-- Validity also restricts on the material side of a shape chart.
Only the packet smoothness domains change. All numerical charges remain
those of the original observation set. -/
theorem funded_shape_material_valid {d : ℕ} {Reg : Type*} {Lab : Type invoiceLab} {Donor Copy : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy]
    {w : Window Reg Lab Donor Copy n d N} {K₀ Ω₀ K Ω : Set X}
    {init : MainPacket.Event Lab d → ℝ} (v : w.Valid J K₀ Ω₀ init)
    (sub : Ω⊆Ω₀) (mat : MapsTo w.point w.domain Ω) (obs : MapsTo w.point w.observations K) :
    w.Valid J K Ω init := by
  have packets {L : Type invoiceLab} [Fintype L] {h : ℕ} {P : MainPacket Reg L n h N}
      {pr : PacketPrices L} {t : ℝ}
      (a : pr.Valid P J Ω₀ w.observations w.center w.scale t) :
      pr.Valid P J Ω w.observations w.center w.scale t :=
    { widths := a.widths
      masks := fun i => ⟨(a.masks i).1.mono sub,(a.masks i).2⟩
      transports := fun i => ⟨(a.transports i).1.mono sub,(a.transports i).2⟩
      accelerations := fun i => ⟨(a.accelerations i).1.mono sub,(a.accelerations i).2⟩ }
  exact {
    openDomain := v.openDomain, observed := v.observed, material := mat, compactMaterial := obs
    scale_le := v.scale_le, μ_pos := v.μ_pos, μ_le := v.μ_le, C_ge := v.C_ge
    t_nonneg := v.t_nonneg, t_le := v.t_le, oldError_nonneg := v.oldError_nonneg
    regularOld := v.regularOld, oldJets := v.oldJets
    regularMain := packets v.regularMain, regularTangent := packets v.regularTangent
    regularDonor := v.regularDonor, donorUnit := v.donorUnit, nonnegColumn := v.nonnegColumn
    slowColumn := v.slowColumn, perpendicular := v.perpendicular, split := v.split, measured := v.measured
    actualLift := v.actualLift, injectiveOld := v.injectiveOld, differentiableNormal := v.differentiableNormal
    normality := v.normality, supportPlateau := v.supportPlateau
    regularAmplitude := fun e => (v.regularAmplitude e).mono sub
    boundedAmplitude := v.boundedAmplitude, positiveAmplitudePrice := v.positiveAmplitudePrice
    slowAmplitude := v.slowAmplitude, amplitudeRatio := v.amplitudeRatio
    coefficients := v.coefficients, mainRows := v.mainRows, donorRows := v.donorRows }

section Prefix

/-- Both the derivative floor and the raw positive derivatives belong
to the same true preterminal map pulled into the material chart. -/
theorem funded_post_physical_firsts (data : Recipe M m k) (bank : InitialColumns M N m k) (initial : M → (CriticalEmbedding.E N))
  (e : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (Ω : Set (CriticalEmbedding.E n)) (width : Fin m → FiniteInstallationFamily.Scale) (p : FiniteInstallationFamily.Scale)
  (height : Fin m → ℝ) (u L B a column cap : ℝ)
    (op : IsOpen Ω)
    (paid : PrefixChartReadings data bank initial e Ω J width p height u L B a column cap) :
    ContDiffOn ℝ ∞ ((realize (n:=n) data bank initial width height p u (m+1)).F ∘ (e.symm : X → M)) Ω ∧
    (∀ x∈Ω, ∀ j≤J+1, (p:ℝ)^j*‖iteratedFDeriv ℝ (j+1) ((realize (n:=n) data bank initial width height p u (m+1)).F ∘ (e.symm : X → M)) x‖≤column) ∧
    ∀ x∈Ω, ∀ v:X, (ordinaryReserves B a (m+1)).2*‖v‖≤‖fderiv ℝ ((realize (n:=n) data bank initial width height p u (m+1)).F ∘ (e.symm : X → M)) x v‖ := by
  have eqn : EqOn ((realize (n:=n) data bank initial width height p u (m+1)).F ∘ (e.symm : X → M))
      (pulseStep (n:=n) (data.inChart e) (bank.inChart e)
        (ordinaryPrefix (n:=n) (data.inChart e) (bank.inChart e) (initial ∘ (e.symm : X → M)) width height m) p u).F Ω :=
    paid.after.map_eq
  refine ⟨paid.post_smooth.congr eqn,?_,?_⟩
  · intro x hx j hj
    rw [((eqn.eventuallyEq_of_mem (op.mem_nhds hx)).iteratedFDeriv ℝ (j+1)).eq_of_nhds]
    simpa only [norm_iteratedFDeriv_fderiv] using
      paid.first_bound.2 j (by omega) x hx
  · intro x hx v
    rw [(eqn.eventuallyEq_of_mem (op.mem_nhds hx)).fderiv_eq]
    exact (paid.floor x hx).2 v

private theorem funded_in_chart_smooth {ChartRange : Type*} [NormedAddCommGroup ChartRange] [NormedSpace ℝ ChartRange]
    (F : M → ChartRange) (f : X → ChartRange)
    (e : OpenPartialHomeomorph M X) (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M)
    (U : Set X) (hU : IsOpen U) (hUe : U ⊆ e.target)
    (hf : ContDiffOn ℝ ∞ f U) (idn : EqOn (F ∘ (e.symm : X → M)) f U)
    (x : X) (hx : x∈U) : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,ChartRange) ∞ F (e.symm x) := by
  have hs := e.map_target (hUe hx)
  have hit := e.right_inv (hUe hx)
  have atf := hf.contDiffAt (hU.mem_nhds hx)
  have at' : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,ChartRange) ∞ f (e (e.symm x)) := hit.symm ▸ atf.contMDiffAt
  apply (at'.comp _ (contMDiffAt_of_mem_maximalAtlas he hs)).congr_of_eventuallyEq
  have nU : e ⁻¹' U ∈ 𝓝 (e.symm x) :=
    (e.continuousAt hs).preimage_mem_nhds (hU.mem_nhds (hit.symm ▸ hx))
  filter_upwards [e.open_source.mem_nhds hs,nU] with z hz hzU
  have agreed := idn (show e z∈U from hzU)
  simpa only [Function.comp_apply,e.left_inv hz] using agreed

/-- A paid coordinate representative supplies manifold differentiability
at every material point of its open chart. -/
private theorem funded_post_mdifferentiable (data : Recipe M m k) (bank : InitialColumns M N m k) (initial : M → (CriticalEmbedding.E N))
  (e : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (Ω : Set (CriticalEmbedding.E n)) (width : Fin m → FiniteInstallationFamily.Scale) (p : FiniteInstallationFamily.Scale)
  (height : Fin m → ℝ) (u L B a column cap : ℝ)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (op : IsOpen Ω) (sub : Ω ⊆ e.target)
    (paid : PrefixChartReadings data bank initial e Ω J width p height u L B a column cap)
    {x : X} (hx : x∈Ω) : MDifferentiableAt IM 𝓘(ℝ,Y) (realize (n:=n) data bank initial width height p u (m+1)).F (e.symm x) := by
  exact (funded_in_chart_smooth _ _ e he Ω op sub paid.post_smooth paid.after.map_eq x hx).mdifferentiableAt (by simp)

end Prefix

section Window

variable {Reg Lab Copy Rest : Type*} [Fintype Lab] [Fintype Copy] [Fintype Rest] {d : ℕ}

/-- Construct the shape input on the positive-cutoff domain of the
original funded window. The two first-derivative bills are obtained
on that whole domain, while the complete H7 error comes from the
original post-pulse fitted array. -/
def funded_recipe_shape_inputs
    (w₀ : Window Reg Lab (Fin m) Copy n d N) (V : Set X)
    (K₀ Ω₀ K Ω : Set X) (init : MainPacket.Event Lab d → ℝ)
    (fees : FundedShapeCaps) (hist : HistoryPrices)
    (wvalid : w₀.Valid (J+1) K₀ Ω₀ init) (wfees : fees.Holds w₀) (wcovers : hist.Covers w₀)
    (openV : IsOpen V) (vobs : V ⊆ w₀.observations)
    (subset : Ω ⊆ Ω₀) (within : MapsTo w₀.point V Ω) (withinK : MapsTo w₀.point V K)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (recipe : Recipe M m k) (χ : Fin m→M→ℝ)
    (initial : M→Y) (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) initial x)
    (weak : Fin k→M→Y) (width : Fin m→FiniteInstallationFamily.Scale) (p : FiniteInstallationFamily.Scale) (L B a : ℝ)
    (ha : 0<a) (column divided axes cut : ℝ≥0)
    (e : OpenPartialHomeomorph M X) (he : e∈IsManifold.maximalAtlas IM ∞ M)
    (op : IsOpen Ω) (target : Ω ⊆ e.target) (rle : (p:ℝ)≤1)
    (ratio : w₀.t=(w₀.scale:ℝ)/(p:ℝ)) (hL : 0<L) (amp : w₀.μ=L*(w₀.scale:ℝ))
    (dim : q+n=N) (bounded : ∀ i x, χ i x∈Icc (0:ℝ) 1)
    (position : JetBudget (J+2) nativeScale w₀.domain w₀.observations (w₀.μ⁻¹ • w₀.Z) divided) :
    let w := workingShapeWindow w₀ V V
    let data := strengthRecipe recipe χ w.C
    let bank := recipeInitialColumns names initial S weak
    let height := fun i => L*(width i:ℝ)
    let u := L*(p:ℝ)
    let st := realize (n:=n) data bank initial width height p u
    let physical := (st (m+1)).F ∘ (e.symm : X → M)
    let cd := data.inChart e
    let cb := bank.inChart e
    let prior := ordinaryPrefix (n:=n) cd cb (initial ∘ (e.symm : X → M)) width height m
    let post := pulseStep (n:=n) cd cb prior p u
    let seedAxis := fun (i : Fin q) x => (S (e.symm x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
    ∀ (ok : bank.Valid (n:=n) data initial)
      (doors : ∀ j≤m,ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
    let frame := realizedRecipeFrame names recipe χ w.C initial S weak width height p u e.symm w.point ok doors
    let payer : Fin m → Fin q := fun j => names.symm (.inl j)
    PrefixChartReadings data bank initial e Ω J width p height u L B a column w.eOld →
    recipeMaterialWindow w physical frame payer = w →
    (∀ j y, y∈V ∩ tsupport (w.b j) → χ j (e.symm (w.point y))=1) →
    (∀ i,ContDiffOn ℝ ∞ (post.read (seedAxis i)) Ω ∧
      WeightedJetBound J p Ω (post.read (seedAxis i)) axes) →
    (∀ i,JetBudget J p Ω (w.point '' w.observations) (χ i ∘ (e.symm : X→M)) cut) →
    (∀ i,ContDiffOn ℝ ∞ (cd.phase i) Ω) → ContDiffOn ℝ ∞ cd.pulsePhase Ω →
    ∀ (reached : X→Y) (offset : Y),
    EqOn reached (fun y => (w₀.old+w₀.Z) y-offset) w₀.domain →
    ContDiffOn ℝ ∞ reached V →
    ShapeInputs J K Ω init (fundedShapePrices fees hist J m q B a ha column divided axes cut) w frame := by
  intro w data bank height u st physical cd cb prior post seedAxis ok doors frame payer reads fixed plateau
    axisJets cuts phase pulse reached offset centering smoothReached
  let price := fundedShapePrices fees hist J m q B a ha column divided axes cut
  have first := workingShapeWindow_firsts wvalid position openV vobs
  have v : w.Valid (J+1) K Ω init := funded_shape_material_valid first.1 subset within withinK
  have mat : MapsTo w.point V Ω := v.material
  have old : nativePosition physical w.center w.scale=w.old :=
    congrArg (fun u : Window Reg Lab (Fin m) Copy n d N => u.old) fixed
  have read := funded_post_physical_firsts (J:=J) data bank initial e Ω width p height u L B a column w.eOld op reads
  have aff : ContDiff ℝ ∞ w.point := contDiff_const.add (contDiff_id.const_smul _)
  have oldSmooth : ContDiffOn ℝ ∞ w.old V := by
    rw [←old]
    exact ((read.1.comp aff.contDiffOn mat).sub contDiffOn_const).const_smul _
  have sm := workingShapeWindow_displacement_smooth w₀ V reached offset centering
    (vobs.trans wvalid.observed) oldSmooth smoothReached
  have fit : (w.scale:ℝ)≤p := by
    have ht := v.t_le
    rw [show w.t=(w.scale:ℝ)/(p:ℝ) from ratio] at ht
    simpa using (div_le_iff₀ p.property).mp ht
  have funds := paid_complete_held_history (J:=J) w names recipe χ initial S weak width p L e he Ω op target
    mat openV Subset.rfl fit v.C_ge axes cut B a column w.eOld cut.property ok doors
    reads axisJets cuts phase pulse
  have native := realizedRecipeFrame_native_data names recipe χ w.C initial S weak width height p u e he
    w.center w.scale ok doors
  have sameReader : ((q:ℝ)*((2:ℝ)^J*(1+(cut:ℝ))*(axes:ℝ)))=(price.reader:ℝ) := by
    simp [price,fundedShapePrices,FundedShapeCaps.prices]
  have reader : JetBudget J nativeScale w.domain w.observations (frame.reader w.C) (price.reader:ℝ) :=
    by rw [← sameReader]; exact funds.1
  have oldFee : hist.oldFirst ≤ price.firsts := le_max_left _ _
  have changeFee : divided ≤ price.firsts := le_max_right _ _
  have rawFirst : WeightedJetBound (J+1) nativeScale V (fderiv ℝ w.old) price.firsts :=
    ⟨(first.2.1.1.trans wcovers.2.2.1).trans oldFee,
      fun i hi x hx => ((first.2.1.2 i hi x hx).trans wcovers.2.2.1).trans oldFee⟩
  have changeFirst : WeightedJetBound (J+1) nativeScale V (fderiv ℝ (w.μ⁻¹ • w.Z)) price.firsts :=
    ⟨first.2.2.1.trans changeFee,
      fun i hi x hx => (first.2.2.2 i hi x hx).trans changeFee⟩
  have out := recipeMaterialWindow_shapeInputs (J:=J) w physical frame payer K Ω init price p L 1
    (by rw [fixed]; exact v) rle ratio hL amp read.1 op
    (fun j hj y hy => read.2.1 _ (mat hy) j hj) (by rw [fixed]; exact sm)
    (fun y hy v => by
      rw [nativePosition_fderiv physical w.center w.scale y
        ((read.1.contDiffAt (op.mem_nhds (mat hy))).differentiableAt (by simp))]
      exact read.2.2 _ (mat hy) v)
    (by rw [old]; exact rawFirst) (by rw [fixed]; exact changeFirst)
    wfees.1 wfees.2.1 wfees.2.2 dim
    (fun y hy z => native.2.1 y (target (mat hy))
      (funded_post_mdifferentiable data bank initial e Ω width p height u L B a column w.eOld
        he op target reads (mat hy)) z)
    (fun i y _ _ => by
      cases h : names i with
      | inl j => simpa [frame,realizedRecipeFrame,recipeTerminalFrame,h] using bounded j (e.symm (w.point y))
      | inr z => simp [frame,realizedRecipeFrame,recipeTerminalFrame,h])
    reader
    (fun j y hy => ⟨(native.2.2 j y).1,((native.2.2 j y).2).trans (plateau j y hy)⟩)
    (by simpa only [mul_one] using funds.2)
    (by simp [price,fundedShapePrices,FundedShapeCaps.prices])
  simpa only [fixed] using out

end Window
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
