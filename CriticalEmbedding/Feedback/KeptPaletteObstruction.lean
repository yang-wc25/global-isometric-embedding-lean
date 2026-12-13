import CriticalEmbedding.Feedback.ElectedMeanSources
import CriticalEmbedding.Feedback.FineAngularElection
import CriticalEmbedding.Feedback.ReadPaid
import CriticalEmbedding.Feedback.FineChosenSlots
import CriticalEmbedding.Feedback.FinePrimarySlots
import CriticalEmbedding.Feedback.FineAngularCells
import CriticalEmbedding.Feedback.FineAngularTable
import CriticalEmbedding.Feedback.FinePrimaryPayment
import CriticalEmbedding.Feedback.FinePaidLattice
import CriticalEmbedding.Feedback.WavelengthSelection

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

abbrev RegisteredRadialData.KeptPaletteRoomObstructionWith
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (spatialLoss : ℕ → ℕ) (minimum : Option (ℕ → ℕ))
    (record : Option (∀ k, PhysicalFeedbackParameters n k → ℕ → Pos → ℕ → ℕ → ℕ → Prop)) : Prop :=
  data.KeptPaletteRoomObstructionRows book false spatialLoss minimum record

/-- The original interface retains precisely the original degree clause. -/
abbrev RegisteredRadialData.KeptPaletteRoomObstructionAt
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (spatialLoss : ℕ → ℕ := fun _ => 0)
    (minimum : Option (ℕ → ℕ) := none) : Prop :=
  data.KeptPaletteRoomObstructionWith book spatialLoss minimum none

set_option maxHeartbeats 650000000 in
theorem RegisteredRadialData.actual_kept_palette_room_row_orders (retainRows : Bool)
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (quad : ∀ i side room,(book.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius))
    (actual : OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book)
    {spatialLoss : ℕ → ℕ} (paid : data.ActualTableRoomObstructionRows book retainRows spatialLoss)
    (minimum : Option (ℕ → ℕ) := none) :
    data.KeptPaletteRoomObstructionRows book retainRows spatialLoss minimum none := by
  classical
  unfold RegisteredRadialData.KeptPaletteRoomObstructionRows RegisteredRadialData.KeptPaletteRoomObstructionGrid
    RegisteredRadialData.KeptPaletteRoomObstructionGridWith
  intro atlas chart r tol
  obtain ⟨Kright,kpos,readRight⟩:=actual
  refine ⟨Kright,kpos,?_⟩
  obtain ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,serve⟩ := paid
  refine ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,?_⟩
  obtain ⟨δ₀,hδ₀,A,hA,compare⟩:=original_charged_chart_displacement_near atlas geometry
  refine ⟨δ₀,hδ₀,A,hA,compare,?_⟩
  intro dual basis early required det
  obtain ⟨ε₀,thin,mₑ,d,hm,hd,pex,buy⟩ := bank.exists_charged_mixed_grid_packets_full_late_gain
    dual basis quad pivots ((by decide : 2 ≤ 7).trans data.h7)
  let power : Pos := ⟨min (1/(2*(mₑ:ℝ))) (1/(4*(n:ℝ))),pex⟩
  refine ⟨d,power,?_⟩
  intro p N parAt costs

  obtain ⟨q,trunc,material,budget,select⟩:=serve dual basis early det d power p N
    (fun k => registeredStageDemand minimum k (required k))
  refine ⟨q,trunc,material,budget,?_⟩
  intro wanted
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,roomsAt⟩:=select
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within
  obtain ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,
    degrees,gap,slots,reserve,speeds,layout,rest⟩:=roomsAt room positive within
  refine ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,
    degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,bigCoord,bigAngular,large,plans⟩:=rest
  refine ⟨coord,angular,inventory,bigCoord,bigAngular,large,?_⟩
  intro demandFee count₀ M₀ value rp rawBound
  obtain ⟨rightFee,base,gridLimit,nn,higher,ask⟩:=plans
  refine ⟨rightFee,base,gridLimit,nn,higher,?_⟩
  intro table bills cutoff normalFee tags massCap intensity signal tariffAt firstFee pre
  choose barrier settle using fun (k:ℕ) (B I z:ℝ)=>registered_motion_cap k (normalFee k B I z)
  let inv := chargedReferenceJacobianPrice atlas geometry
  have invOne : 1 ≤ inv := (compact_material_native_transition_price atlas.chart atlas.smoothChart
    geometry.window (fun i=>(geometry.closed i).isCompact) geometry.inside 2).choose_spec.1.trans (le_max_right _ _)
  have invNN := zero_le_one.trans invOne
  have vNN : 0 ≤ value := by
    have rr : 0 < r := hδ.trans_le small
    have val : 0 < quote.gaussianValue := quote.numbers.2.2.2.2.2.2.2.2.2.1
    dsimp only [value,radialMaterialValueFee]
    positivity
  choose inverse kernel gain gainNN invert using fun (k:ℕ) (B I:ℝ) =>
    registered_actual_failed_kept_reserved (spatialLoss:=spatialLoss k) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
      dual basis atlas geometry chosen k (criticalDim n-n) ⟨1,one_pos⟩ ⟨α,hα⟩ weightL B I value vNN
  refine ⟨inverse,kernel,gain,gainNN,?_⟩
  intro K hK charges requests count quoteAt budgetAt fourthCap
  have selection (k:ℕ) (B I:ℝ) := registered_selected_entry (parAt k) A δ₀ atlas.radius I B hA hδ₀ atlas.radius_pos ⟨1,one_pos⟩
  choose single pair elect using fun (k:ℕ) (B I:ℝ) => buy count₀ bank.momentArityBound inv (gain k B I) invOne (gainNN k B I)
  let hold := fun k => (⟨reserve k,(layout k).2.1.le⟩:ℝ≥0)
  have trials (k:ℕ) (B I:ℝ) := (registered_fine_reference_entry_reserved
    (spatialLoss:=spatialLoss k) (registeredMaterialTensor n) dual basis geometry
    k (Checks.outputGrade (blockExponent (k+1))) count₀ (slots k) (early k) (det k) d power ε₀ thin
    (single k B I) (pair k B I) (hold k) (show (0:ℝ)<reserve k from (layout k).2.1) A hA (criticalDim n-n)).2
  let bill := fun z:ℝ => |z| * inv + value*inv^3
  have billNN (z:ℝ) : 0 ≤ bill z := add_nonneg (mul_nonneg (abs_nonneg _) invNN)
    (mul_nonneg vNN (pow_nonneg invNN 3))
  have window (k:ℕ) (z:ℝ) := (registered_wide_word_entry (parAt k) A δ₀ atlas.radius (bill z)
    hA hδ₀ atlas.radius_pos (billNN z)).2.2
  let entry (k:ℕ) (B I s j z:ℝ) : Pos :=
    ⟨min (fourthCap k B I s j z:ℝ) (min (barrier k B I z:ℝ)
      (min (1/2) (min (trials k B I).choose (min (window k z).choose (selection k B I).choose)))),
      lt_min (fourthCap k B I s j z).property (lt_min (barrier k B I z).property
        (lt_min (by norm_num) (lt_min (trials k B I).choose_spec.1
          (lt_min (window k z).choose_spec.1 (selection k B I).choose_spec.1))))⟩
  obtain ⟨W,limit,limited,dominates,accepted⟩:=ask K hK charges count quoteAt budgetAt entry
  refine ⟨W,limit,fun k B I s j z=>(limited k B I s j z).trans (min_le_left _ _),dominates,?_⟩
  intro upperBound hUpper
  obtain ⟨mc,hmc,allow,respond⟩:=accepted upperBound hUpper
  refine ⟨mc,hmc,allow,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,step,globalBound,Fout,e,widthSmall,slope,slopePos,slopeOne,smooth,rowCost,inverseCost,
    rowZero,inverseZero,slow,joint,feesAtZero,integralPrice,feeAtZero,ceiling,bound,slot,inRooms,atCenters⟩ :=
    respond request req
  refine ⟨hp,h1,step,globalBound,Fout,e,widthSmall,slope,slopePos,slopeOne,smooth,rowCost,inverseCost,
    rowZero,inverseZero,slow,joint,feesAtZero,integralPrice,feeAtZero,ceiling,bound,slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,failed,actual⟩:=atCenters centers
  refine ⟨caps,capBounds,atZero,same,successor,reference,failed,?_⟩
  intro stage state k h

  obtain ⟨cap,ready,paidHere,charged,entered,spend,price,sourceHere,integral,fields⟩:=actual
  have capBound := (bound k).2.2.1.trans (limited k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k))
  have quarter : ceiling stage ≤ 1/4 :=
    registered_frozen_ceiling_reserve (bound k).1 (bound k).2.1
      (settle k (rowCost k) (inverseCost k) (integralPrice k)
        (ceiling k) (bound k).1 (le_min_iff.mp (le_min_iff.mp capBound).2).1).1
  have extra := (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp cap).2).2).2
  obtain ⟨smallTest,_,dependency⟩ := (trials k (rowCost k) (inverseCost k)).choose_spec.2.2 h state.positive (le_min_iff.mp extra).1
  obtain ⟨paidWindow,paidSelection⟩ := le_min_iff.mp (le_min_iff.mp extra).2
  obtain ⟨comparison,normalPrice⟩:=settle k (rowCost k) (inverseCost k) (integralPrice k)
    h state.positive (le_min_iff.mp (le_min_iff.mp cap).2).1
  refine ⟨cap.trans (min_le_left _ _),ready,paidHere,charged,entered,spend,price,sourceHere,integral,?_⟩
  have funded := price.2.2.1
  have movement := price.2.2.2.2.2.2.1
  have reserveLoss := price.2.1
  have moveCap := price.2.2.2.2.2.2.2.2.1
  have keepHere := invert stage (rowCost stage) (inverseCost stage) (parAt stage) centers e widthSmall
    metric Fout smooth slope room slopePos slopeOne state tags (slots stage) d power (ceiling stage)
    (quoteAt stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
    rfl rfl price sourceHere failed.standard (prices.prices stage).2.1
  intro phase wave par J fee site t own baseWidth
  obtain ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,trace,hw,oneSlow,
    ⟨vMean,uMean,receipts⟩,mass,actualGrids,targets⟩:=fields phase wave
  refine ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,trace,hw,?_⟩
  intro v
  refine ⟨oneSlow,⟨vMean,uMean,receipts⟩,mass,?_,targets⟩
  intro order picked x band d₀ τ step
  obtain ⟨arity,selected,strata,runGrid⟩:=actualGrids order
  refine ⟨arity,selected,strata,?_⟩
  let traces := fun a:M => (trace a).1
  refine ⟨traces,?_⟩
  intro xAt stepAt price factor C₁ e₁ h₁ span halo big dAt Sites Key center zone ownNode ref baseRadius sheet
  have scale : (v:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 := by
    simpa only [show (1+32:ℝ)=33 by norm_num] using charged.2.2.1.registered_width.1
  have widths (y:M) : E₀.width y=16*(v:ℝ) := by
    rw [eq]
    change (R y).radius/2=16*(v:ℝ)
    rw [(receipts y).1]
    change t/4/2=16*(t/128)
    ring
  have eight (i:↥E₀.labels) : 8*(v:ℝ)≤E₀.width i.val := by
    rw [widths]
    linarith only [v.property]
  have carried (o:↥data.indices) : tsupport (atlas.part o) ⊆ geometry.window o :=
    (registered_part_carried atlas chart data.charted o).trans ((covering o).trans interior_subset)
  have arityBound (i:↥E₀.labels) (j:Fin (R i.val).packet.count) : arity i j ≤ bank.momentArityBound := by
    have old := OriginalRadialRoomTrace.to_unregistered (anchors:=bank) (traces i.val)
    obtain ⟨y,N₁,P,hx,stamp,kernel,frame,menu,_,labels,_,_,_,_,shape,_⟩:=old
    have size := menu.arity_le bank hx stamp kernel frame (labels.symm j)
    have same := (shape (labels.symm j)).1
    simp only [labels.apply_symm_apply,selected i] at same
    omega
  have low : 1 ≤ material stage := (Nat.le_add_left 1 _).trans (budget stage).2.2.2
  obtain ⟨_,_,_,observe⟩ := registered_actual_ticket_window (fullBank:=bank)
    R E₀ traces order (p stage) (material stage) count₀ (degrees stage) (slots stage) scalar par xAt
    (fun _=>band) stepAt (fun _=>rfl) v scale
    (fun _=>(charged.2.2.1.registered_width.2.2.2 x band).1) bumps eight widthSmall
    (fun i=>counts i.val) (fun i=>(mass i.val).1) quote.«λ» value rp (fun i=>(mass i.val).2.1)
    (fun _=>bands order x band) arity selected A δ₀ |integralPrice stage| hA hδ₀ (abs_nonneg _)
    vNN compare carried low (by
      intro i Z sub a c₀ coeff agrees l
      have jets := (trace i.val).2.2.2.1 hw Z sub a c₀ coeff agrees l
      exact ⟨abs_nonneg _,fun j hj y hy=>(jets.2 j hj y hy).trans (le_abs_self _)⟩)
  obtain ⟨nnHalo,smallHalo,b,bigEq,path,fits,collar₁,mesh,coords,read⟩ := observe paidWindow
  refine ⟨nnHalo,smallHalo,b,bigEq,path,fits,collar₁,mesh,coords,?_⟩
  intro idv chartRead rf ticket ratio fineTrial waveAt
  obtain ⟨packets,ordinary,passed⟩ := elect stage (rowCost stage) (inverseCost stage) stage par (site:=site) smallTest own R E₀ traces
    v bumps (fun y=>(widths y).le) stepAt (degrees stage) (slots stage) (hold stage)
    (show (0:ℝ)<reserve stage from (layout stage).2.1) (fun i=>counts i.val) arity selected
    arityBound (fun i=>(strata i).1) halo nnHalo smallHalo dependency coords fineTrial
  refine ⟨packets,?_⟩
  intro draw
  refine ⟨ordinary,passed,?_⟩
  intro rules atoms Family grid output O η F
  obtain ⟨prim,masked,bounds,ep,es,rows,iters,u,pos,close,solve,aggregate,fields,supp,germs,old⟩:=runGrid rules
  refine ⟨prim,masked,?_⟩
  intro seed I₀ loc c strength row den response term bill
  refine ⟨bounds,ep,es,rows,iters,u,pos,close,solve,?_⟩
  intro T W₀ δ
  refine ⟨aggregate,fields,supp,germs,?_⟩
  intro normal fresh frozen
  let m₀ := fun i:↥E₀.labels => (receipts i.val).2.2.2.choose
  let name := fun i:↥E₀.labels => (receipts i.val).2.2.2.choose_spec.choose
  have template (i:↥E₀.labels) := (receipts i.val).2.2.2.choose_spec.choose_spec

  have orderBound := registered_radial_order_bounds n stage (chosen.block (stage+1)).grade
  have fitStage : observer stage+p stage+5 ≤ J := orderBound.1
  have high : observer stage ≤ N stage := by
    have upper : max 1 (J+513)+1 ≤ N stage := by
      have rank : max 1 (J+513)+1 ≤ quarticFeedbackOrder (chosen.block (stage+1)).grade
          (nativeGridFeedbackDepth n stage) := orderBound.2
      rw [(prices.prices (stage+1)).1] at rank
      exact rank
    omega
  have depthOK : N stage+q stage+5 ≤ material stage := by
    let last := N stage+q stage+5
    have lower : registeredIntegralDepth n (q stage) last (trunc stage-trunc stage) ≤
        registeredIntegralDepth n (q stage) last (trunc stage) :=
      (registered_integral_depth_schedule n (q stage) last (trunc stage)).2.2 (trunc stage) le_rfl
    rw [Nat.sub_self,registeredIntegralDepth] at lower
    have upper : registeredIntegralDepth n (q stage) last (trunc stage)+p stage ≤ material stage :=
      (budget stage).2.2.1
    change last ≤ material stage
    omega
  have fine : (d₀:ℝ) ≤ baseWidth := Real.sqrt_le_sqrt
    (Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) par.beta_pos.le)))
  have narrow : (baseWidth:ℝ) ≤ v :=
    (charged.2.2.1.registered_width.2.2.2 (blockExponent stage) (Or.inl rfl)).1
  have oneV : (v:ℝ) ≤ 1 := charged.2.2.1.registered_width.2.2.1
  have pair : (baseWidth:ℝ) ≤ 2*t := narrow.trans (by change t/128≤2*t; linarith only [hw])
  have evaluated :
      ∀ o : (↥data.indices),
        let ob := site.chart o
        let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
        let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
        let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
          (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
        let residual := fun z => (d₀:ℝ)^2 • ∑ m : Fin ((q stage)+1), ∑ i : ↥E₀.labels,
          (W₀ m.val).registeredOwnerDifference R E₀ order (p stage) ((q stage)-m.val) scalar
            par band step i (atoms i) ob z
        let leading := chartTensorField ob site.demand.val - chartTensorField ob
          (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order (p stage) scalar d₀).field)
        (∀ z ∈ site.obs o, ∀ j ≤ observer stage, ∀ a b : CriticalEmbedding.E n,
          Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) a b)
            z j (h^x) ((2*h^(9/8:ℝ))*(‖a‖*‖b‖)))) ∧
        ForcingJet (N stage) δ ob.target (site.obs o) (changed - original + strain)
          (h^(9/8:ℝ)) ∧
        EqOn (changed - original + strain) residual ob.target ∧
        ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - original + strain) ob.target)
          (iteratedFDerivWithin ℝ k residual ob.target) ob.target := by
    intro o ob changed original strain residual leading
    refine ⟨?_,old o⟩
    intro z hz j hj u₀ v₀
    let packets := fun a : (Σ i : ↥E₀.labels,E₀.chargedGridIndex R i step) =>
      rules a.1 (Fintype.equivFin _ a.2)
    have frozenEstimate := (registered_frozen_primary_return (q:=data.p) (bank:=bank)
      (chosen:=chosen) (costs:=costs stage) (charges:=charges) (degrees:=degrees)
      quote data.charted covering par (slots stage) widthSmall smooth slopePos slopeOne state phase wave
      own inventory charged R E₀ bumps bands counts (fun y=>(trace y).1) hw mass targets order x band
      arity selected packets).2 o z hz j hj u₀ v₀
    let stored := fun i : ↥E₀.labels => fun l => E₀.radialSiteMomentAtoms R order i (arity i)
      (selected i) (packets ⟨i,(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩)
    have sameAtoms : stored=atoms := by
      funext i l
      dsimp only [stored,packets,atoms]
      rw [Equiv.apply_symm_apply]
    have originalEq : original = fun y=>∑ i,∑ l,(stored i l).diagonal (frozen i l) ob y := by
      rw [sameAtoms]
      exact E₀.registered_grid_tensor_chart R order step atoms frozen ob
    let physical := fun y => ∑ i : ↥E₀.labels,
      chartTensorField ob (E₀.integratedRoomTensor R order (p stage) scalar par band i d₀).val y
    have obs : site.obs o ⊆ ob.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
    refine registered_fine_reserved_comparison (physical:=physical) (leading:=leading) (original:=original)
      (changed:=changed) (strain:=strain) (width:=δ) ob.open_target (obs hz) hz state.positive
      quarter (Real.sq_sqrt (Real.rpow_nonneg state.positive.le _))
      (hj.trans high) u₀ v₀ ?_ frozenEstimate.2 (old o).1
    rw [originalEq]
    exact frozenEstimate.1
  refine ⟨?_,?_,?_,fun o => ⟨fun z hz l hl a b =>
    registered_fine_reserved_relax (u:=a) (v:=b) state.positive ((evaluated o).1 z hz l hl a b),
    (evaluated o).2⟩⟩
  · intro i
    have l := le_trans (le_abs_self _) (close i)
    have upper : η/(1-η) ≤ 1 := (div_le_iff₀ (by linarith only [es])).mpr (by linarith only [es])
    linarith only [l,upper]
  · intro o z hz j hj
    have shape (i:↥E₀.labels) :
        WeightedJetBound (observer stage+2+1) baseWidth (R i.val).active (R i.val).normal.row (rowCost stage) ∧
        WeightedJetBound (observer stage+2+1) baseWidth (R i.val).active (R i.val).normal.frame 2 ∧
        (∀ y ∈ (R i.val).active, FullMetricRowJetPrice metric 0 |inverseCost stage| ((R i.val).normal.row y)) := by
      have rank : observer stage+2+1 ≤ J := by omega
      obtain ⟨row₀,_,frame⟩ := (trace i.val).2.1.2 baseWidth pair (R i.val).active (R i.val).subset
      refine ⟨⟨row₀.1,fun k hk => row₀.2 k (hk.trans rank)⟩,
        ⟨frame.1,fun k hk => frame.2 k (hk.trans rank)⟩,?_⟩
      intro y hy
      obtain ⟨onto,right,bd,jets⟩ := (trace i.val).2.1.1 y ((R i.val).subset hy)
      exact ⟨onto,right,bd.trans (le_abs_self _),fun k hk =>
        (jets k (hk.trans (Nat.zero_le _))).trans (le_abs_self _)⟩
    have normalControl := T.registered_aggregate_normal R E₀ order (N stage+q stage+5)
      (q stage) (observer stage+2) picked.total v baseWidth narrow (narrow.trans oneV) bumps widthSmall
      count₀ quote.«λ» value M₀ (integralPrice stage) rawBound (γ/2)
      (highSlow stage (rowCost stage) (inverseCost stage)) rp bank.productMassFee_one (half_pos hγ)
      (highOne _ _ _) m₀ name (fun i=>(template i).1) (fun i=>(mass i.val).1)
      (fun i=>(mass i.val).2.1) d₀ fine (by omega) fields supp germs (rowCost stage) |inverseCost stage|
      (abs_nonneg _) (fun i=>(shape i).1) (fun i=>(shape i).2.1) (fun i=>(shape i).2.2)
      (fun i=>(mass i.val).2.2.1.1) (fun i=>(mass i.val).2.2.1.2)
      (fun i=>(template i).2.1) (fun i=>(template i).2.2.1) (by
        intro i
        have jets := (template i).2.2.2.2.2
        exact ⟨jets.1,fun l hl y hy=>
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ baseWidth.property.le narrow l) (norm_nonneg _)).trans
            (jets.2 l (hl.trans depthOK) y hy)⟩) (by
        intro i Z sub a c₁ coeff agrees l
        have jets := (trace i.val).2.2.2.2 baseWidth (narrow.trans oneV) pair Z sub a c₁ coeff agrees l
        exact ⟨jets.1, fun m hm => jets.2 m (hm.trans depthOK)⟩) aggregate o z hz j hj
    refine registered_motion_width fine ?_ ?_ ?_ normalControl
    · exact mul_nonneg (Nat.cast_nonneg _) (normalMeanChartPrice site (observer stage+2)).property
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact normalPrice

  · intro other later U wave₁
    have right := (readRight bank R E₀ (fun y=>(trace y).1)).1
    have floor := RegisteredFailedStage.radial_slow_floor failed smooth slopePos slopeOne par
      geometry phase wave sourceHere
    have allOrders (a : ℕ) :=
      E₀.registered_actual_band_velocity_reach_width R order (p stage) a J count₀ (slots stage)
        scalar par band site.small step rfl v (fine.trans narrow) bumps widthSmall (fun i=>counts i.val)
        (fun i=>(mass i.val).1) quote.«λ» value rp (fun i=>(mass i.val).2.1) (bands order x band)
        atoms prim F masked u (weight:=weightL) hα (fun i=>right i.val)
        (fun i z hz=>floor (own i.val) z ((receipts i.val).2.2.1 hz)) es close (fun _ _=>le_rfl)
        other later fee M₀ M₀ (fun i=>(mass i.val).2.2.1.1) (fun i=>(mass i.val).2.2.1.2)
        (fun i a j hj=>((targets order).1 j (by omega) i).2 a)

    obtain ⟨src,cover,amount,loss,geom,reach,velocity⟩ := allOrders (N stage)
    refine ⟨src,?_⟩
    intro phase₁ observed grade depth reply cost rates geo groups
    have exp : site.exponent = blockExponent stage + 2 *
        (registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
          geometry stage grade (early stage) (registeredReservedSeed (det stage) (spatialLoss stage)) d power).β := by
      rw [← calibrated stage] <;> rfl
    refine ⟨?_,?_⟩
    · obtain ⟨c,means,⟨sourcePaid⟩,combined,widthPaid,lossPaid,movePaid,errPaid⟩ :=
        T.registered_elected_table_sources (codim:=criticalDim n-n)
          (spatialLoss:=spatialLoss stage) R E₀ dual basis
          phase₁ wave₁ stage grade order (N stage+q stage+5) (q stage) picked.total
          rates (early stage) (det stage) d power tags (slots stage)
          reply.mass reply.intensity reply.shape reply.frequency (p stage) J scalar t hw bumps widthSmall
          count₀ quote.«λ» value M₀ (integralPrice stage) rawBound (γ/2)
          (highSlow stage (rowCost stage) (inverseCost stage)) rp bank.productMassFee_one (half_pos hγ)
          (highOne _ _ _) m₀ name (fun i=>(template i).1) fields supp germs (rowCost stage) (inverseCost stage)
          (radialMaterialJointFee n J r quote.gaussianValue (joint stage)) fee
          (fun y=>(trace y).2.1) counts exp narrow (by
            change observer stage+2+1+q stage ≤ N stage+q stage+5
            omega) fitStage mass (targets order).1
          (fun i=>(template i).2.1) (fun i=>(template i).2.2.1) (by
            intro i
            have jets := (template i).2.2.2.2.2
            exact ⟨jets.1,fun l hl y hy=>
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ baseWidth.property.le narrow l) (norm_nonneg _)).trans
                (jets.2 l (hl.trans depthOK) y hy)⟩) (by
            intro i Z sub a c₁ coeff agrees l
            have jets := (trace i.val).2.2.2.2 baseWidth (narrow.trans oneV) pair Z sub a c₁ coeff agrees l
            exact ⟨jets.1, fun m hm => jets.2 m (hm.trans depthOK)⟩) aggregate
          movement
      have tight := E₀.registered_elected_mean_two (q:=criticalDim n-n) R dual basis
        phase₁ wave₁ stage grade order rates
        (registeredPhysicalAtomsFrom geometry stage grade tags (slots stage) (registeredReservedSeed (det stage) (spatialLoss stage)) d power
          reply.pre reply.mass reply.intensity reply.shape reply.frequency)
        lossPaid (E₀.triangleMean R order (p stage) scalar (d₀:ℝ))
        (registeredSignedMeanScale ((d₀:ℝ)^2) normal) means sourcePaid combined step atoms fresh
        widthPaid movePaid movement (fun o => (evaluated o).1) (fun _ => (d₀:ℝ)^2)
      refine RegisteredSourceFields.mk retainRows ?_ ?_
      · exact registered_first_mean_forget_share (q:=criticalDim n-n) (raw:=cost) (portion:=2)
          (by norm_num <;> exact (by norm_num : (2:ℝ) ≤ 3).trans errPaid) (tight phase₁ wave₁)
      · obtain ⟨_,_,tailEntry,collectTail⟩ := paidHere
        have reservedAggregate := E₀.registered_masked_old_reserve R order (p stage)
          (N stage+q stage+5) (q stage) (trunc stage) scalar step atoms par prim
          (registeredNodeSignalPrice site quote.«λ» value rp) value (rightFee stage (integralPrice stage)/α)
          M₀ picked.entry picked.ticket picked.charge M₀.property
          (fun i => (mass i.val).2.2.1.1) (fun i => (mass i.val).2.2.1.2)
          v bumps count₀ (fun i => counts i.val) picked.charges.K picked.charges.kn
          masked rfl (narrow.trans oneV) tailEntry collectTail es bounds response u rows solve iters
        have shiftWindow : E₀.RegisteredPaidShiftWindow R order step atoms prim (p stage) (q stage)
          scalar par band u (N stage+q stage+5) baseWidth
          (registeredNodeSignalPrice site quote.«λ» value rp) value
          (rightFee stage (integralPrice stage)/α) M₀ picked.entry picked.total := by
          intro purchase
          have qDepth : q stage ≤ material stage :=
            le_trans (by omega : q stage ≤ N stage+q stage+5) depthOK
          have fineWidth : (d₀:ℝ) = (baseWidth:ℝ)*site.amplitude^par.β := by
            change Real.sqrt (site.amplitude^(blockExponent stage+2*par.β)) =
              Real.sqrt (site.amplitude^blockExponent stage)*site.amplitude^par.β
            rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le,
              ← Real.rpow_mul site.positive.le,← Real.rpow_add site.positive]
            congr 1
            ring
          exact E₀.registered_paid_shift R order step atoms prim (p stage) (q stage) scalar par band
            u purchase (N stage+q stage+5) count₀ v baseWidth narrow rfl bumps (fun i => counts i.val)
            quote.«λ» value M₀ (integralPrice stage) rawBound (γ/2)
            (highSlow stage (rowCost stage) (inverseCost stage)) rp bank.productMassFee_one
            (half_pos hγ) (highOne _ _ _) m₀ name (fun i => (template i).1)
            (fun i => (mass i.val).1) (fun i => (mass i.val).2.1)
            (rightFee stage (integralPrice stage)/α) picked.entry picked.total rfl fineWidth tailEntry
            (fun i => (mass i.val).2.2.1.1) (fun i => (mass i.val).2.2.1.2)
            (fun i => (template i).2.1) (fun i => (template i).2.2.1) (by
              intro i
              have jets := (template i).2.2.2.2.2
              exact ⟨jets.1,fun l hl => jets.2 l (hl.trans qDepth)⟩) (by
              intro i Z sub a c₁ coeff agrees l
              have jets := (trace i.val).2.2.2.1 hw Z sub a c₁ coeff agrees l
              exact ⟨jets.1,fun m hm => jets.2 m (hm.trans qDepth)⟩) bounds solve reservedAggregate
        refine ⟨E₀.registered_replacement_window R order step atoms prim (p stage) (q stage)
          scalar par band η u (fun j => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (bounds j).1)
          rows solve,reservedAggregate,shiftWindow,errPaid,?_,tight⟩
        let liveCore (o : ↥data.indices) : Type _ :=
          ↥(nominalUnitChartCore (f:=data.P) data.b data.inventory data.raw'
            data.z data.m data.ρ data.sf data.θ data.d data.ds data.ε 1 data.C data.code
            data.weight (fun _ _=>1) data.B' data.p (fun i x=>(data.fields.2.1 i x).2)
            (chart o) (registeredMaterialTensor n) metric (originalCutoffBody atlas chart o))
        have enough : 0+1 ≤ max (chosen.block (stage+1)).grade (wanted stage) := by
          change 1 ≤ max (chosen.block (stage+1)).grade (max 1 (material stage)+514)
          exact ((le_max_left 1 (material stage)).trans
            (Nat.le_add_right _ 514)).trans (le_max_right _ _)
        have pBound : p stage ≤ J :=
          (Nat.le_add_left (p stage) (observer stage)).trans
            ((Nat.le_add_right _ 5).trans fitStage)
        have rawMove := (RegisteredFailedStage.registered_grid_strain
          (aux:=aux) (h:=criticalDim n-n) (tensor:=registeredMaterialTensor n)
          (metric:=registeredStressCoordinateMetric n)
          (H:=liveCore)
          (laws:=fun o => nativeRadialLaws (H:=liveCore o)
            (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
          (body:=fun o => nativeRadialBodies (H:=liveCore o)
            (fun _ k=>nativeSamplingUnitBall k))
          (r:=r*state.amplitude^par.β)
          (weightL:=weightL) (α:=α) (orderCap:=max (chosen.block (stage+1)).grade (wanted stage))
          failed smooth slopePos slopeOne par geometry phase wave (prices.prices stage).2.1
          integral 0 enough (x:=x) band (own:=own) R E₀ (fun y => (receipts y).2.2.1) eq
          order (p stage) scalar step atoms v (fine.trans narrow) bumps (fun i => (mass i.val).1)
          quote.«λ» value rp (fun i => (mass i.val).2.1) Kright hα (fun i => right i.val)
          (bands order x band) prim F masked rfl count₀ (slots stage)
          (fun i => counts i.val) (fun _ _ => le_rfl) J fee M₀ M₀
          (fun i => (mass i.val).2.2.1.1) (fun i => (mass i.val).2.2.1.2)
          (fun i a j hj => ((targets order).1 j (hj.trans pBound) i).2 a) u η es close).1
        have purchased :
            spatialPrimaryTotalPrice n (tags*slots stage) 1 2
              (massCap*intensity stage (slow stage) (joint stage)) *
            (packetTransitionPrice (site.transition (quarticFeedbackOrder grade depth))
              (quarticFeedbackOrder grade depth) *
              spatialPrimaryNativePrice (quarticFeedbackOrder grade depth)
                value.toNNReal (tariffAt stage).toNNReal) *
            site.amplitude^(3/160:ℝ) ≤ 1 := moveCap
        have position := registered_grid_position_half_band site U par
          ((by decide : 0 < 7).trans_le data.h7) grade (3 * registeredAtlasMeshPrice atlas geometry)
          count₀ (slots stage) (p stage) M₀ M₀ fee quote.«λ» value Kright α
          rp vNN kpos hα reserveLoss purchased rawMove
        exact position
    · have rank : quarticFeedbackOrder grade depth = N stage := by
        dsimp only [grade,depth]
        rw [(prices.prices (stage+1)).1] <;> rfl
      have receipt := E₀.registered_actual_native_palette R order (p stage) count₀ (slots stage)
        scalar par band site.small step rfl v (fine.trans narrow) bumps widthSmall (fun i=>counts i.val)
        (fun i=>(mass i.val).1) quote.«λ» value rp (fun i=>(mass i.val).2.1) (bands order x band)
        atoms prim F masked u (weight:=weightL) hα (fun i=>right i.val)
        (fun i z hz=>floor (own i.val) z ((receipts i.val).2.2.1 hz)) (fun _ _=>le_rfl)
        other later grade ((by decide : 0<7).trans_le data.h7) (det stage) d power reply.pre
        rfl funded scale (fun i=>(widths i.val).ge) rfl chart data.charted covering fee M₀ M₀
        src cover amount loss geom
      obtain ⟨speeds,newCover,newLayout,active,srcEq,bodyEq,primaryEq,paidCount,rest⟩ :=
        receipt (by
          intro k hk
          change k ≤ quarticFeedbackOrder grade depth at hk
          rw [rank] at hk
          change ∀ chart:ℝ≥0,
            returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
            ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:(↥data.indices),∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              observed.observedVelocityWindow U o k v (sampledPrimarySeedRate (primaryGridCountRate n (physicalMaterialOverlap (n:=n) M (↥data.indices)*count₀*(slots stage)) 2 2) (reply.mass*reply.intensity)
                (registeredReturnTariff (quarticFeedbackOrder grade depth) (registeredNodeSignalPrice site quote.«λ» value rp (quarticFeedbackOrder grade depth+1)) value (Kright/α)).toNNReal value.toNNReal chart (quarticFeedbackOrder grade depth)) par.β 0 z
          rw [rank]
          intro chartFee fits y bandY
          exact velocity k hk chartFee fits y bandY (N stage) (Or.inl hk))
      have newReach : ∀ a, newCover.body a ⊆ Metric.closedBall (geo a).2.1
          (Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/site.amplitude^par.β))) := by
        rw [bodyEq]
        exact reach
      have nodes := read packets other later 0 fresh src newCover newLayout newReach

      let Node := Σ i:↥E₀.labels,E₀.chargedGridIndex R i step × Fin (slots stage)
      let emb : Node → Key := fun a => ⟨0,a⟩
      let number : Node ≃ Fin U.weight.count :=
        registered_actual_ticket (fun i => E₀.chargedGridIndex R i step) (slots stage)
      have inj : Function.Injective emb := by
        intro a b eq
        exact eq_of_heq (Sigma.mk.inj eq).2
      have cells := keepHere phase wave own _ _ _ _ R E₀ U src other true later newCover geo groups
        newLayout (fun _=>rfl) v scale bumps (fun i=>(widths i.val).ge)
        δ₀ A hA hδ₀ compare carried paidSelection (by
          intro i
          have time : 128*(v:ℝ) = t := by change 128*(t/128)=t; ring
          rw [time]
          exact (trace i.val).2.1)
        number emb inj zone center (fun a=>a.2.1) ref (fun a k=>rf a k (draw k))
        nodes.1 passed b bigEq path nodes.2
      obtain ⟨budgetLoss,oneBase,roots,origins⟩ := rest
      refine ⟨RegisteredSourceFields.mk retainRows speeds ?_,
        newCover,newLayout,newReach,nodes,active,paidCount,budgetLoss,oneBase,roots,?_⟩
      · intro a transit y bandY mode chartFee tariff rawCost o z hz v₁
        obtain ⟨prior,Q,_,_,oldLayout,_,highVelocity⟩ := allOrders a
        rcases mode with fits | same
        · have reserved : (spatialLoss stage:ℝ)*par.β < par.η :=
            (registered_reserved_spatial_loss (q:=criticalDim n-n)
              (registeredMaterialTensor n) dual basis geometry stage
              (Checks.outputGrade (blockExponent (stage+1))) (early stage)
              (det stage) d power (spatialLoss stage)).1
          exact registered_primary_velocity_reserved observed U par
            ((by decide : 0 < 7).trans_le data.h7) (spatialLoss stage) reserved
            (transit:=transit)
            (registered_same_primary_velocity site U other wave₁ src prior geo
              newCover Q newLayout.1 oldLayout.1 rfl rfl
              (highVelocity a le_rfl chartFee le_rfl y bandY
                (transit+spatialLoss stage) (Or.inl fits) o z hz))
        · exact registered_primary_velocity_raise observed U par.eta_pos.le
            (registered_same_primary_velocity site U other wave₁ src prior geo
              newCover Q newLayout.1 oldLayout.1 rfl rfl
              (highVelocity a le_rfl chartFee le_rfl y bandY transit (Or.inr same) o z hz))
      intro o
      obtain ⟨box,enough,inside,contained,grids⟩ := origins o
      refine ⟨box,enough,?_⟩
      intro cuts part origin idx cellRoom window₁
      refine ⟨inside,contained,?_⟩
      intro V Z i two three G
      obtain ⟨overlap,body,mask,alphabet,transport,palette⟩ := grids V Z i two three
      refine ⟨overlap,body,mask,alphabet,transport,?_⟩
      intro second third
      refine ⟨palette second third,?_⟩
      intro reserve₁ book₁ label cell many ownerAt N₁ rows₁ prices₁ amounts τ₁ velocity₁ previous last
      have same (a:↥cuts) :
          tsupport (physicalGridMask site.atlas site.center site.scale o baseWidth (G.origin a) (idx a)) =
          cellRoom a := by
        rw [← mask a] <;> rfl
      have table := cells i reserve₁ o V Z G idx body mask (by
        intro a
        rw [same]
        exact alphabet a) (by
        intro h₂
        simp only [same]
        exact second h₂) (by
        intro h₃
        simp only [same]
        exact third h₃) (speeds i) previous last
      by_cases point : Nonempty M
      · exact table point.some
      · have empty (a : Fin G.count) : False :=
          point ⟨(G.origin (cell a)).val⟩
        refine ⟨(fun a => (point ⟨a.val.1.val⟩).elim),?_⟩
        intro base maskAt
        exact ⟨fun a => (empty a).elim,fun a => (empty a).elim,fun a => (empty a).elim,
          fun a => (empty a).elim,fun a => (empty a).elim,fun a => (empty a).elim,
          fun a => (empty a).elim,fun a => (empty a).elim⟩

#print axioms RegisteredRadialData.actual_kept_palette_room_row_orders

set_option maxHeartbeats 650000000 in
theorem RegisteredRadialData.actual_kept_palette_room
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (quad : ∀ i side room,(book.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius))
    (actual : OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book)
    {spatialLoss : ℕ → ℕ} (paid : data.ActualTableRoomObstructionAt book spatialLoss)
    (minimum : Option (ℕ → ℕ) := none) :
    data.KeptPaletteRoomObstructionAt book spatialLoss minimum :=
  RegisteredRadialData.actual_kept_palette_room_row_orders false data book quad pivots actual (spatialLoss:=spatialLoss) paid minimum

#print axioms RegisteredRadialData.actual_kept_palette_room

theorem _root_.CriticalEmbedding.Endpoint.original_metric_kept_palette_fields_reserved_row_orders (retainRows : Bool)
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (spatialLoss : ℕ → ℕ) (minimum : Option (ℕ → ℕ)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.KeptPaletteRoomObstructionRows book retainRows spatialLoss minimum none := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩

  obtain ⟨data,book,bills,windows,pivots,actual,paid⟩:=
    CriticalEmbedding.Endpoint.original_metric_actual_table_fields_reserved_row_orders retainRows g dimension absent spatialLoss
  exact ⟨data,book,bills,windows,pivots,actual,RegisteredRadialData.actual_kept_palette_room_row_orders retainRows data book windows pivots actual (spatialLoss:=spatialLoss) paid minimum⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_kept_palette_fields_reserved_row_orders

theorem _root_.CriticalEmbedding.Endpoint.original_metric_kept_palette_fields_reserved
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (spatialLoss : ℕ → ℕ) (minimum : Option (ℕ → ℕ)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.KeptPaletteRoomObstructionAt book spatialLoss minimum :=
  CriticalEmbedding.Endpoint.original_metric_kept_palette_fields_reserved_row_orders false g dimension absent spatialLoss minimum

#print axioms CriticalEmbedding.Endpoint.original_metric_kept_palette_fields_reserved

theorem _root_.CriticalEmbedding.Endpoint.original_metric_kept_palette_fields
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.KeptPaletteRoomObstructionAt book := by
  exact CriticalEmbedding.Endpoint.original_metric_kept_palette_fields_reserved g dimension absent (fun _ => 0) none

#print axioms CriticalEmbedding.Endpoint.original_metric_kept_palette_fields

/-- Elect the two physical seminorm tables before any Gaussian floor
or cap. Their input orders and their total moment loss are both
supplied to the same terminal installation. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_prepaid_palette_fields_row_orders (retainRows : Bool)
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (N J ℓ : ℕ → ℕ) :
    let ids := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
      (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let reserve := fun k => registeredPrimaryReserve ids (N k) (J k) (ℓ k)
    let need := fun k => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N k) (J k) (ℓ k+1)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.KeptPaletteRoomObstructionRows book retainRows reserve (some need) none := by
  intro ids reserve need
  exact CriticalEmbedding.Endpoint.original_metric_kept_palette_fields_reserved_row_orders retainRows
    g dimension absent reserve (some need)

#print axioms CriticalEmbedding.Endpoint.original_metric_prepaid_palette_fields_row_orders

theorem _root_.CriticalEmbedding.Endpoint.original_metric_prepaid_palette_fields
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (N J ℓ : ℕ → ℕ) :
    let ids := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
      (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let reserve := fun k => registeredPrimaryReserve ids (N k) (J k) (ℓ k)
    let need := fun k => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N k) (J k) (ℓ k+1)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.KeptPaletteRoomObstructionAt book reserve (some need) :=
  CriticalEmbedding.Endpoint.original_metric_prepaid_palette_fields_row_orders false g dimension absent N J ℓ

#print axioms CriticalEmbedding.Endpoint.original_metric_prepaid_palette_fields

set_option maxHeartbeats 210000000 in
/-- Buy one extra initial rectangle and retain the ordinary degree
clause in full. At each stage the installed quantities also carry the
Hermite bounds, prior to choosing the failed state. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_guarded_palette_fields_row_orders (retainRows : Bool)
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (N J ℓ : ℕ → ℕ) :
    let ids := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
      (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let reserve := fun k => registeredPrimaryReserve ids (N k) (J k) (ℓ k+1)
    let top := fun k => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N k) (J k) (ℓ k+1+1)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.KeptPaletteRoomObstructionRows book retainRows reserve (some top)
        (some (fun k par d power a material degree =>
          RegisteredHermiteBudget ids (N k) (J k) (ℓ k) par d power a material degree)) := by
  classical
  intro ids reserve top
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨data,book,bills,windows,pivots,actual,paid⟩ :=
    CriticalEmbedding.Endpoint.original_metric_prepaid_palette_fields_row_orders retainRows
      g dimension absent N J (fun k => ℓ k+1)
  refine ⟨data,book,bills,windows,pivots,actual,?_⟩
  unfold RegisteredRadialData.KeptPaletteRoomObstructionRows RegisteredRadialData.KeptPaletteRoomObstructionGrid
    RegisteredRadialData.KeptPaletteRoomObstructionGridWith at paid ⊢
  intro atlas chart r tol
  obtain ⟨Kright,kpos,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,δ₀,hδ₀,A,hA,compare,serve⟩ := paid
  refine ⟨Kright,kpos,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,δ₀,hδ₀,A,hA,compare,?_⟩
  intro dual basis early required det
  obtain ⟨d,power,q,trunc,material,budget,select⟩ := serve dual basis early required
  refine ⟨d,power,?_⟩
  intro p base parAt costs
  refine ⟨q,trunc,material,budget,?_⟩
  intro wanted
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,roomsAt⟩ := select
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within
  obtain ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,
    degrees,gap,rest⟩ := roomsAt room positive within
  refine ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,
    degrees,?_,rest⟩
  intro k
  refine ⟨gap k,?_⟩
  exact registered_guarded_stage geometry dual basis ids N J ℓ k
    (Checks.outputGrade (blockExponent (k+1))) (early k) (det k) d power
    (q k) (trunc k) (base k) (material k) (degrees k) (required k)
    (budget k).1 (budget k).2.2.2 (gap k).2.1

#print axioms CriticalEmbedding.Endpoint.original_metric_guarded_palette_fields_row_orders

set_option maxHeartbeats 650000000 in
/-- The same early offer covers either requested output. The motion
branch reserves room for changing the observation chart. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_hermite_grid_with (detailed : Bool)
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    let N := fun _ : ℕ => 7
    let J := fun k => quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1)))
      (nativeGridFeedbackDepth n k) 0+3
    let ℓ := fun k => 2*nativeGridFeedbackDepth n k+1
    let ids := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
      (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let reserve := fun k => registeredPrimaryReserve ids (N k) (J k) (ℓ k+1)
    let top := fun k => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N k) (J k) (ℓ k+1+1)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.KeptPaletteRoomObstructionGridWith book true reserve (some top)
        (some (fun k par d power a material degree =>
          RegisteredHermiteBudget ids (N k) (J k) (ℓ k) par d power a material degree)) true detailed := by
  classical
  intro N J ℓ ids reserve top
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨data,book,rootBills,windows,pivots,actual,paid⟩ :=
    CriticalEmbedding.Endpoint.original_metric_guarded_palette_fields_row_orders true
      g dimension absent N J ℓ
  refine ⟨data,book,rootBills,windows,pivots,actual,?_⟩
  unfold RegisteredRadialData.KeptPaletteRoomObstructionRows at paid
  unfold RegisteredRadialData.KeptPaletteRoomObstructionGrid at paid
  unfold RegisteredRadialData.KeptPaletteRoomObstructionGridWith at paid ⊢
  intro atlas chart r tol
  obtain ⟨Kright,kpos,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,δ₀,hδ₀,A,hA,compare,serve⟩ := paid
  refine ⟨Kright,kpos,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,δ₀,hδ₀,A,hA,compare,?_⟩
  intro dual basis early required det
  obtain ⟨d,power,q,trunc,material,budget,select⟩ := serve dual basis early required
  refine ⟨d,power,?_⟩
  intro p base parAt costs
  refine ⟨q,trunc,material,budget,?_⟩
  intro wanted
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,roomsAt⟩ := select
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within
  obtain ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,
    degrees,gap,slots,reserve,speeds,layout,rest⟩:=roomsAt room positive within
  refine ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,
    degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,bigCoord,bigAngular,large,plans⟩:=rest
  refine ⟨coord,angular,inventory,bigCoord,bigAngular,large,?_⟩
  intro demandFee count₀ M₀ value rp rawBound
  obtain ⟨rightFee,base,gridLimit,nn,higher,ask⟩:=plans
  refine ⟨rightFee,base,gridLimit,nn,higher,?_⟩
  intro table bills cutoff normalFee tags massCap intensity signal tariffAt firstFee pre
  have vNN : 0 ≤ value := by
    have rr : 0 < r := hδ.trans_le small
    have val : 0 < quote.gaussianValue := quote.numbers.2.2.2.2.2.2.2.2.2.1
    dsimp only [value,radialMaterialValueFee]
    positivity
  obtain ⟨inverse,kernel,gain,gainNN,purchase⟩ := ask
  refine ⟨inverse,kernel,gain,gainNN,?_⟩
  intro K hK charges requests count quoteAt budgetAt fourthCap
  unfold RegisteredFinePlan
  intro errFine
  have ranks (k : ℕ) := registered_fine_flight_orders (M:=M) (parAt k) (budget k)
  let scale := registeredClosedMultiplicity n (Fintype.card (↥data.indices))*8
  choose countLimit countPaid using fun k : ℕ => registered_fine_count_entry (parAt k)
    ((by decide : 0 < 7).trans_le data.h7) tags (slots k) d power scale
  let oldFine (k : ℕ) (B I s j z : ℝ) : Pos :=
    ⟨min (fourthCap k B I s j z:ℝ) (countLimit k:ℝ),
      lt_min (fourthCap k B I s j z).property (countLimit k).property⟩
  let sourceErr (k : ℕ) (B I s j z : ℝ) : Pos :=
    if detailed then registeredFineTransitionTolerance atlas geometry (J k) (errFine k B I s j z)
    else errFine k B I s j z
  choose limitFine feeFine solutionFine positionFine stressFine using fun (k : ℕ) (B I s j z : ℝ) =>
    OriginalTerminalTemplates.originalOuterShell.registered_fine_grid_positions
      (parameter:=data.p) (cbk:=book) (J:=J k) (L₀:=ℓ k)
      (dim:=d) (pow₀:=power) (a₀:=q k) (material:=material k) (degree:=degrees k)
      geometry rootBills.1 rfl (parAt k) rfl quote.«λ» value (α^2) (max weightL 1)
      (B+1) (registeredMaterialInversePrice n (material k) B I)
      rp vNN (pow_pos hα _) (zero_le_one.trans (le_max_right _ _))
      (oldFine k B I s j z) (sourceErr k B I s j z) (gap k).2 (ranks k).2.1
  have prior (k : ℕ) (B I s j z : ℝ) :
      (limitFine k B I s j z:ℝ) ≤ (fourthCap k B I s j z:ℝ) :=
    (stressFine k B I s j z).2.2.2.1.trans (min_le_left _ _)
  refine ⟨feeFine,solutionFine,?_,?_⟩
  · intro k B I s j z p
    exact ⟨(stressFine k B I s j z).1 p,(stressFine k B I s j z).2.1 p⟩
  refine registered_fine_position_plan detailed positionFine
    (fun k B I s j z => (stressFine k B I s j z).2.2.1) ?_
  refine registered_fine_entry_plan detailed ?_
  intro fineEntry
  let restricted (k : ℕ) (B I s j z : ℝ) : Pos :=
    ⟨min (limitFine k B I s j z:ℝ) (fineEntry k B I s j z:ℝ),
      lt_min (limitFine k B I s j z).property (fineEntry k B I s j z).property⟩
  have earlier (k : ℕ) (B I s j z : ℝ) :
      (restricted k B I s j z:ℝ) ≤ (fourthCap k B I s j z:ℝ) :=
    (min_le_left (limitFine k B I s j z:ℝ) (fineEntry k B I s j z:ℝ)).trans
      (prior k B I s j z)
  obtain ⟨W,limit,limited,dominates,accepted⟩ :=
    purchase K hK charges requests budgetAt restricted
  refine ⟨W,limit,fun k B I s j z =>
    (limited k B I s j z).trans (earlier k B I s j z),dominates,?_⟩
  intro upperBound hUpper
  obtain ⟨mc,hmc,allow,respond⟩:=accepted upperBound hUpper
  refine ⟨mc,hmc,allow,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,step,globalBound,Fout,e,widthSmall,slope,slopePos,slopeOne,smooth,rowCost,inverseCost,
    rowZero,inverseZero,slow,joint,feesAtZero,integralPrice,feeAtZero,ceiling,bound,slot,inRooms,atCenters⟩ :=
    respond request req
  refine ⟨hp,h1,step,globalBound,Fout,e,widthSmall,slope,slopePos,slopeOne,smooth,rowCost,inverseCost,
    rowZero,inverseZero,slow,joint,feesAtZero,integralPrice,feeAtZero,ceiling,bound,slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,failed,actual⟩:=atCenters centers
  refine ⟨caps,capBounds,atZero,same,successor,reference,failed,?_⟩
  intro stage state k h

  obtain ⟨both,ready,paidHere,charged,entered,spend,price,sourceHere,integral,fields⟩:=actual
  change h ≤ min
    (limitFine k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ)
    (fineEntry k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ) at both
  have cap := both.trans (min_le_left _ _)
  have extra := both.trans (min_le_right _ _)
  obtain ⟨_,_,_,under,solve⟩ := stressFine stage (rowCost stage) (inverseCost stage)
    (slow stage) (joint stage) (integralPrice stage)
  have counted := countPaid stage h state.positive (cap.trans (under.trans (min_le_right _ _)))
  refine ⟨RegisteredSourceFields.mk detailed (cap.trans (under.trans (min_le_left _ _)))
      extra,ready,paidHere,charged,entered,spend,
    price,sourceHere,integral,?_⟩
  intro phase wave par order fee site t own baseWidth
  obtain ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,trace,hw,oneSlow,
    ⟨vMean,uMean,receipts⟩,mass,actualGrids,targets⟩:=fields phase wave
  refine ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,trace,hw,?_⟩
  intro w
  obtain ⟨sameAtlas,sameWindow,carried,scale,_,pay⟩ :=
    failed.registered_fine_flight (aux:=aux) smooth slopePos slopeOne hα par
      geometry chart data.charted covering phase wave prices (ranks stage).2.1
      sourceHere integral w rfl
  have byOwner (xm : M) :=
    pay (R xm) (receipts xm).1 (congrFun eq xm) (receipts xm).2.2.1 (trace xm).2.2.1
  have solveGrid := solve detailed bank (site:=site) (owner:=own) R E₀ (fun y => (trace y).1)
    (fun i => (mass i.val).2.1) cap sameAtlas sameWindow price.2.2.1 carried
    (τ:=t) w rfl scale (fun i => ⟨(receipts i.val).1,congrFun eq i.val,(byOwner i.val).2⟩)

  exact ⟨oneSlow,⟨vMean,uMean,receipts⟩,⟨mass,counted,solveGrid⟩,actualGrids,targets⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_hermite_grid_with

set_option maxHeartbeats 650000000 in
/-- Fix the two price tables before the failed stage. Every original
clause, including the two masked returns, uses the same partition as the
priced fields. The caller can request an arbitrarily small positive
tolerance for each early quote. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_hermite_grid_fields
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    let N := fun _ : ℕ => 7
    let J := fun k => quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1)))
      (nativeGridFeedbackDepth n k) 0+3
    let ℓ := fun k => 2*nativeGridFeedbackDepth n k+1
    let ids := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
      (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let reserve := fun k => registeredPrimaryReserve ids (N k) (J k) (ℓ k+1)
    let top := fun k => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N k) (J k) (ℓ k+1+1)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.KeptPaletteRoomObstructionGrid book true reserve (some top)
        (some (fun k par d power a material degree =>
          RegisteredHermiteBudget ids (N k) (J k) (ℓ k) par d power a material degree)) true := by
  exact CriticalEmbedding.Endpoint.original_metric_hermite_grid_with false g dimension absent

#print axioms CriticalEmbedding.Endpoint.original_metric_hermite_grid_fields

set_option maxHeartbeats 650000000 in
/-- The installed fields supply both strains and motion at the same
grid entries. The owner strain uses the transition tolerance computed
from the chosen atlas, windows and the caller's original request. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_hermite_grid_motion
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    let N := fun _ : ℕ => 7
    let J := fun k => quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1)))
      (nativeGridFeedbackDepth n k) 0+3
    let ℓ := fun k => 2*nativeGridFeedbackDepth n k+1
    let ids := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
      (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let reserve := fun k => registeredPrimaryReserve ids (N k) (J k) (ℓ k+1)
    let top := fun k => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N k) (J k) (ℓ k+1+1)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.KeptPaletteRoomObstructionGridWith book true reserve (some top)
        (some (fun k par d power a material degree =>
          RegisteredHermiteBudget ids (N k) (J k) (ℓ k) par d power a material degree)) true true := by
  exact CriticalEmbedding.Endpoint.original_metric_hermite_grid_with true g dimension absent

#print axioms CriticalEmbedding.Endpoint.original_metric_hermite_grid_motion

section RegisteredFineEntryPayment
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

/-- Use the motion branch only after both price tables and the position
prices have been fixed. Its extra failure receipt pays for the velocity
and the weighted joint estimate at exactly the same amplitude. -/
theorem registered_fine_entry_from_plan
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    (geometry : MixedPriceGeometry atlas)
    (parAt : ∀ k, PhysicalFeedbackParameters n k) (hn : 0 < n)
    (grade : ℕ → ℕ) (tags : ℕ) (slots : ℕ → ℕ) (dim : ℕ) (power : Pos)
    (costs : ℕ → NativeGridSeedCosts)
    (quoteAt : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
    (position : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (fourthCap : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Pos)
    {deliver : (ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Pos) → Prop}
    (plan : RegisteredFineEntryPlan true deliver) :
    ∃ entry : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Pos, deliver entry ∧
      ∀ (k : ℕ) (B I s j z h : ℝ), 0 < h →
        RegisteredSourceFields true (h ≤ (fourthCap k B I s j z:ℝ))
          (h ≤ (entry k B I s j z:ℝ)) →
        RegisteredFineQuotePaid geometry (parAt k) (grade k) tags (slots k) dim power
          (costs k) (quoteAt k B I s j z) (position k B I s j z) h := by
  choose entry spec using fun (k : ℕ) (B I s j z : ℝ) =>
    registered_fine_entry_quote geometry (parAt k) hn (grade k) tags (slots k) dim power
      (costs k) (quoteAt k B I s j z) (position k B I s j z) (fourthCap k B I s j z)
  refine ⟨entry,plan entry,?_⟩
  intro k B I s j z h hp ticket
  exact (spec k B I s j z).2 h hp ticket.2

#print axioms registered_fine_entry_from_plan

end RegisteredFineEntryPayment

set_option maxHeartbeats 210000000 in
theorem _root_.CriticalEmbedding.Endpoint.original_metric_guarded_palette_fields
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (N J ℓ : ℕ → ℕ) :
    let ids := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
      (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let reserve := fun k => registeredPrimaryReserve ids (N k) (J k) (ℓ k+1)
    let top := fun k => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N k) (J k) (ℓ k+1+1)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.KeptPaletteRoomObstructionWith book reserve (some top)
        (some (fun k par d power a material degree =>
          RegisteredHermiteBudget ids (N k) (J k) (ℓ k) par d power a material degree)) :=
  CriticalEmbedding.Endpoint.original_metric_guarded_palette_fields_row_orders false g dimension absent N J ℓ

#print axioms CriticalEmbedding.Endpoint.original_metric_guarded_palette_fields

end ActualKeptPalette


end ActualTableFailure

theorem _root_.CriticalEmbedding.Endpoint.original_metric_paid_actual_fields
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.RoomObstructionAt book := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨data,book,paid,windows,pivots,failed⟩ :=
    CriticalEmbedding.Endpoint.original_metric_paid_node_obstruction g dimension absent
  exact ⟨data,book,paid,windows,pivots,
    OriginalTerminalTemplates.registeredRightBills.actual_grid (parameter:=data.p) (cbk:=book) paid.2.2,failed⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_paid_actual_fields

#print axioms CriticalEmbedding.Endpoint.original_metric_paid_node_obstruction

#print axioms RegisteredRadialData.paid_room_obstruction
#print axioms CriticalEmbedding.Endpoint.original_metric_paid_room_obstruction

#print axioms RegisteredRadialData.PaidRoomPivot.to_rooms
#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_paid_rooms
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
