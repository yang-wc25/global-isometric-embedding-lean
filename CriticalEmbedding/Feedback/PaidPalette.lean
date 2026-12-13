import CriticalEmbedding.Feedback.PaidVisit
import CriticalEmbedding.Feedback.PrimaryMomentSchedule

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

/-- The installation and matrix payments share a single existential
book. The fee is chosen before the first amplitude and the two bands. -/
abbrev RegisteredRadialData.PaidRoomPivot
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (elected : RegisteredRadialData g distance) : Prop :=
  OriginalRadialPrimaryInstallationWithShellReceipt true true (tol:=elected.tolerance)
    (j₀:=registeredMaterialTensor n) (basis₀:=elected.b) (chart:=fun i : ↥elected.indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (hh:=elected.hh) (seed:=elected.seed) (spray:=elected.live) (q:=elected.p)
    (g:=g) (g₀:=elected.reserved) (h₇:=elected.h7) (height:=elected.heightMap) (s:=elected.scale) (dist:=distance)
    (cb:=elected.chord) (db:=elected.gap) (lim:=elected.lim) (χ:=elected.χ) (weight:=elected.weight) (weak:=elected.weak) (fields:=elected.fields)
    (rawSmooth:=elected.smoothRaw) (core:=elected.core) (copies:=elected.copies)
    (atlas:=elected.preferredAtlas) (names:=inventoryMeasuredRowNames elected.inventory) elected.radius
    (fun book => book.originalOuterShell ∧
      OriginalTerminalTemplates.registeredShellBills (parameter:=elected.p) book)

theorem RegisteredRadialData.RoomPivotWithShell.pay
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    {elected : RegisteredRadialData g distance} (provided : elected.RoomPivotWithShell) :
    elected.PaidRoomPivot := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,shell,installed⟩ := provided
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,⟨shell,?_⟩,installed⟩
  exact OriginalTerminalTemplates.originalOuterShell.pays_rows (parameter:=elected.p) (cbk:=book) shell

theorem RegisteredRadialData.PaidRoomPivot.to_rooms
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    {elected : RegisteredRadialData g distance} (provided : elected.PaidRoomPivot) :
    elected.RoomPivot := by
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,_,installed⟩ := provided
  exact ⟨book,δ₁,hδ,small,bank,fit,cash,installed⟩

theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_paid_rooms
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ elected : RegisteredRadialData g distance, elected.PaidRoomPivot := by
  obtain ⟨elected,shell⟩ :=
    CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_outer_rooms g dimension
  exact ⟨elected,RegisteredRadialData.RoomPivotWithShell.pay (elected:=elected) shell⟩

/-- The row coefficient is fixed before the choice of the failed stage.
The anchors, trace and partition in the obstruction all refer to this book. -/
theorem RegisteredRadialData.paid_room_obstruction
    {target : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData target distance) (pivot : data.PaidRoomPivot)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨target.toRiemannianMetric⟩
     distance = (fun x y : M => (riemannianEDist IM x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F) :
    ∃ book : data.RoomBook, (book.originalOuterShell ∧
      OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book) ∧
      data.RoomObstructionAt book :=
  RegisteredRadialData.room_obstruction_keeping data
    (fun book => book.originalOuterShell ∧
      OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book) pivot hdist absent

theorem _root_.CriticalEmbedding.Endpoint.original_metric_paid_room_obstruction
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      data.RoomObstructionAt book := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨data,pivot⟩ :=
    CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_paid_rooms g dimension
  obtain ⟨book,paid,failed⟩ := RegisteredRadialData.paid_room_obstruction data pivot rfl absent
  obtain ⟨windows,pivots⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_joined_windows
      (parameter:=data.p) (cbk:=book) paid.1
  exact ⟨data,book,paid,windows,pivots,failed⟩

/-- Strengthen the retained receipt before obtaining the failed state.
All prices concern the same original book and registered rooms. -/
theorem RegisteredRadialData.paid_node_obstruction
    {target : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData target distance) (pivot : data.PaidRoomPivot)
    (hdist : letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨target.toRiemannianMetric⟩
     distance = (fun x y : M => (riemannianEDist IM x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F) :
    ∃ book : data.RoomBook, (book.originalOuterShell ∧
      OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
      OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      data.RoomObstructionAt book := by
  refine RegisteredRadialData.room_obstruction_keeping data
    (fun book => book.originalOuterShell ∧
      OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
      OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ?_ hdist absent
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,⟨shell,rows⟩,installed⟩ := pivot
  have right := OriginalTerminalTemplates.originalOuterShell.pays_right (parameter:=data.p) (cbk:=book) shell
  exact ⟨book,δ₁,hδ,small,bank,fit,cash,⟨shell,rows,right⟩,installed⟩

#print axioms RegisteredRadialData.paid_node_obstruction

theorem _root_.CriticalEmbedding.Endpoint.original_metric_paid_node_obstruction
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
      data.RoomObstructionAt book := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨data,pivot⟩ :=
    CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_paid_rooms g dimension
  obtain ⟨book,paid,failed⟩ := RegisteredRadialData.paid_node_obstruction data pivot rfl absent
  obtain ⟨windows,pivots⟩ :=
    OriginalTerminalTemplates.originalOuterShell.registered_joined_windows
      (parameter:=data.p) (cbk:=book) paid.1
  exact ⟨data,book,paid,windows,pivots,failed⟩

theorem _root_.CriticalEmbedding.Endpoint.original_metric_paid_material_fields_reserved_row_orders (retainRows : Bool)
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (spatialLoss : ℕ → ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.MaterialRoomObstructionRows book retainRows spatialLoss := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨data,_,pivot⟩ :=
    CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_joint_shell g dimension
  obtain ⟨book,shell,failed⟩:=RegisteredRadialData.material_room_obstruction_row_orders retainRows data pivot rfl absent spatialLoss
  have rows:=OriginalTerminalTemplates.originalOuterShell.pays_rows (parameter:=data.p) (cbk:=book) shell
  have right:=OriginalTerminalTemplates.originalOuterShell.pays_right (parameter:=data.p) (cbk:=book) shell
  obtain ⟨windows,pivots⟩:=OriginalTerminalTemplates.originalOuterShell.registered_joined_windows
    (parameter:=data.p) (cbk:=book) shell
  exact ⟨data,book,⟨shell,rows,right⟩,windows,pivots,
    OriginalTerminalTemplates.registeredRightBills.actual_grid (parameter:=data.p) (cbk:=book) right,failed⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_paid_material_fields_reserved_row_orders

theorem _root_.CriticalEmbedding.Endpoint.original_metric_paid_material_fields_reserved
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (spatialLoss : ℕ → ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.MaterialRoomObstructionAt book spatialLoss :=
  CriticalEmbedding.Endpoint.original_metric_paid_material_fields_reserved_row_orders false g dimension absent spatialLoss

#print axioms CriticalEmbedding.Endpoint.original_metric_paid_material_fields_reserved

theorem _root_.CriticalEmbedding.Endpoint.original_metric_paid_material_fields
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
      data.MaterialRoomObstructionAt book := by
  exact CriticalEmbedding.Endpoint.original_metric_paid_material_fields_reserved g dimension absent (fun _ => 0)

#print axioms CriticalEmbedding.Endpoint.original_metric_paid_material_fields


/-- All costs in the three numerical tests are fixed before the exit
amplitude. They may depend on the stage and the five installed prices. -/
structure RegisteredTailCharges where
  limit : ℕ → ℝ
  nn : ∀ J, 0 ≤ limit J
  fees : ℕ → ℝ × ℝ
  C : ℝ
  K : ℝ
  cost : ℝ
  cn : 0 ≤ C
  kn : 0 ≤ K
  cp : 0 ≤ cost

def RegisteredTailCharges.Paid {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (p last trunc budget degree : ℕ) {r : ℝ} (nr : 0 ≤ r)
    (bill : RegisteredTailCharges) (h : ℝ) : Prop :=
  ∃ high : registeredIterateDegree P budget 0 ≤ degree,
    h ≤ min ((registered_iterate_threshold P budget 0 degree high bill.limit bill.nn nr).choose:ℝ)
      ((registered_iterate_density_threshold P.beta_pos p bill.fees).choose:ℝ) ∧
    h ≤ ((registered_tail_threshold stage last P.β bill.C bill.K bill.cost
      bill.cn bill.kn bill.cp).choose:ℝ) ∧
    ∀ price : ℝ, price ≤ h^(-registeredTailLoss stage last P.β) →
      ((h^(blockExponent stage/2))^trunc * 2) * price ≤ h^(9/8:ℝ)

/-- Specialize to the physical width and the derivative used by the
projection at the elected feedback order, on the unchanged window. -/
theorem RegisteredMaterialWindow.feedback_rows
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
    {D₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n) F e σ}
    {Z : Set (CriticalEmbedding.E n)} {y : CriticalEmbedding.E n} {t B I : ℝ}
    {N q trunc m : ℕ}
    (paid : RegisteredMaterialWindow true D₁ Z y t t m B I)
    (fit : registeredIntegralDepth n q (N+q+5) trunc + 1 ≤ m)
    {w : {s : ℝ // 0 < s}} (width : (w:ℝ) = t/128) :
    PurchasedNormalRowBounds D₁ (registeredStressCoordinateMetric n) (N+1) Z
      (128*(w:ℝ)) (B+1) (registeredMaterialInversePrice n m B I) := by
  have lower : N+q+5 ≤ registeredIntegralDepth n q (N+q+5) trunc :=
    registered_tail_depth n q (N+q+5) trunc
  have enough : N+1 ≤ m := by omega
  rw [show 128*(w:ℝ) = t by rw [width]; ring]
  exact paid.2.2.2 (N+1) enough

#print axioms RegisteredMaterialWindow.feedback_rows

/-- The flat part of the old fine grid has radius proportional to
h^(-β) in the translated coordinates. Buy the number of moments only
after β is known, before the cubature, degrees and failed state. -/
def registeredFineMoments {k : ℕ} (P : PhysicalFeedbackParameters n k) : ℕ :=
  (exists_nat_gt ((blockExponent k/640)/P.β)).choose

theorem registered_fine_moments {k : ℕ} (P : PhysicalFeedbackParameters n k) :
    7*(blockExponent k/5120) < (registeredFineMoments P : ℝ)*P.β := by
  have high : blockExponent k/640 < (registeredFineMoments P : ℝ)*P.β :=
    (div_lt_iff₀ P.beta_pos).mp (exists_nat_gt ((blockExponent k/640)/P.β)).choose_spec
  linarith only [high,blockExponent_pos k]

/-- The Gaussian seed uses the singleton, the subsequent profiles use
the uniform physical rectangle. This is a cover, not an identification. -/
def registeredFineSlots (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (a b : ℕ) :
    Finset (ℕ × ℕ) := insert (a,b) (ids a b)

theorem registered_fine_slots (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (J : ℕ)
    (slots : ℕ → ℕ → Finset (ℕ × ℕ))
    (which : slots = ids ∨ slots = fun a b => {(a,b)}) :
    registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) J ⊆
      registeredPrimaryRequest (registeredFineSlots ids)
        (registeredPrimarySectionSlots (registeredFineSlots ids)) J := by
  have cover (a b : ℕ) : slots a b ⊆ registeredFineSlots ids a b := by
    intro z hz
    rcases which with eq | eq
    · rw [eq] at hz
      exact Finset.mem_insert_of_mem hz
    · rw [eq] at hz
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hz))
  have subset (out : Finset (ℕ × ℕ)) :
      (out.biUnion fun r => slots r.1 r.2) ⊆
        (out.biUnion fun r => registeredFineSlots ids r.1 r.2) := by
    intro z hz
    obtain ⟨r,hr,hit⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨r,hr,cover r.1 r.2 hit⟩
  exact Finset.union_subset_union (Finset.union_subset_union (subset (Finset.Iic (J+2,J+1))) (subset (Finset.Iic (J+1,J+2))))
    (fun _ hz => hz)

/-- A table with an additional last rectangle, so even the last
weighted output has a fully paid destination. -/
def registeredFineNeed {k : ℕ} (P : PhysicalFeedbackParameters n k) : ℕ :=
  let ids := registeredFineSlots (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
    (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
  let «D» := nativeGridFeedbackDepth n k
  let J := quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1))) «D» 0+3
  let ℓ := 2*«D»+1
  registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) (registeredFineMoments P) J (ℓ+1+1)

theorem RegisteredSourceFields.original {retain : Bool} {ordinary extra : Prop}
    (p : RegisteredSourceFields retain ordinary extra) : ordinary := by
  cases retain with
  | false => exact p
  | true => exact p.1

/-- Read the late moments against the same q, material order and angular
degree. In particular the derivative of the last rotating cutoff and
the extra jet of the projection are included. -/
theorem registered_fine_orders_purchased {k : ℕ} (P : PhysicalFeedbackParameters n k)
    (q trunc tail material degree : ℕ)
    (order : registeredFineNeed (M:=M) P + 1 ≤ q)
    (paid : registeredIntegralDepth n q (tail+q+5) trunc + 1 ≤ material)
    (loss : (blockExponent k/2+2*P.β)*(n:ℝ)+P.β*((q:ℝ)+1) ≤ P.β*((degree:ℝ)+1)) :
    let ids := registeredFineSlots (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
      (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let «D» := nativeGridFeedbackDepth n k
    let g := quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1))) «D»
    let J := g 0+3
    let ℓ := 2*«D»+1
    let N := registeredFineMoments P
    let profile := fun i => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1-i)
    let rect := registeredPrimaryRectangles ids N J (ℓ+1)
    let need := registeredFineNeed (M:=M) P
    7*(blockExponent k/5120) < (N:ℝ)*P.β ∧ need+1 ≤ material ∧ need+1 ≤ degree ∧
      (∀ t : Fin 3, ∀ i, g t+4 ≤ profile i+1 ∧ profile i+1 ≤ need) ∧
      (∀ i : Fin (ℓ+1), (rect i.succ).sup Prod.fst + N ≤ profile i.val ∧
        (rect i.succ).sup Prod.snd ≤ profile i.val) ∧
      (∀ i : Fin (ℓ+1+1), (rect i).sup Prod.fst + N ≤ need ∧ (rect i).sup Prod.snd ≤ need) := by
  intro ids «D» g J ℓ N profile rect need
  have lower := registered_tail_depth n q (tail+q+5) trunc
  have qmat : q ≤ material :=
    (((Nat.le_add_left q tail).trans (Nat.le_add_right _ 5)).trans lower).trans
      ((Nat.le_add_right _ 1).trans paid)
  have extra : 0 ≤ (blockExponent k/2+2*P.β)*(n:ℝ) := by
    have e := blockExponent_pos k
    have b := P.beta_pos
    positivity
  have sc := le_of_mul_le_mul_left ((le_add_of_nonneg_left extra).trans loss) P.beta_pos
  have qdeg : q ≤ degree := Nat.cast_le.mp (le_of_add_le_add_right sc)
  refine ⟨registered_fine_moments P,order.trans qmat,order.trans qdeg,
    (registered_primary_rotation_orders ids (Checks.outputGrade (blockExponent (k+1))) «D» N (ℓ+1)).1,
    ?_,?_⟩
  · intro i
    exact (registered_primary_profile_orders ids N J (ℓ+1)).2.2 i.val i.isLt
  · intro i
    have fit := (registered_primary_rectangles_fit ids N J (ℓ+1)).2 i
    exact ⟨fit.2.2.1.trans fit.1,fit.2.2.2.1.trans fit.1⟩

#print axioms registered_fine_moments
#print axioms registered_fine_slots
#print axioms RegisteredSourceFields.original
#print axioms registered_fine_orders_purchased

set_option maxHeartbeats 140000000 in
/-- The displayed calibrated start uses the prescribed grade, so that
the required derivative orders can be selected before the first window.
The auxiliary atlas prices change neither the parameter nor the room. -/
abbrev RegisteredRadialData.CappedMaterialRoomObstructionRows
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) (retainRows : Bool)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Prop :=
    let atlas := data.preferredAtlas
    let chart := fun i : ↥data.indices => i.val
    let r := data.radius
    let tol := data.tolerance
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) metric atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → {x:ℝ // 0<x})
      (d : ℕ) (power : {x:ℝ // 0<x}) (p N : ℕ → ℕ) (required : ℕ → ℝ),
    let parAt := fun k => registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (Checks.outputGrade (blockExponent (k+1))) (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power
    let costs := fun k => registeredReservedSeed (det k) (spatialLoss k)

    ∃ q trunc material : ℕ → ℕ,
    (∀ k, (9/8:ℝ) < (parAt k).β*((q k:ℝ)+1) ∧
      RegisteredSourceFields retainRows (0 < trunc k)
        (registeredFineNeed (M:=M) (parAt k) + 1 ≤ q k) ∧
      registeredIntegralDepth n (q k) (N k+q k+5) (trunc k) + p k ≤ material k ∧
      registeredIntegralDepth n (q k) (N k+q k+5) (trunc k) + 1 ≤ material k) ∧
    let wanted := fun k => max 1 (material k)+514
    ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius →
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ aux : ℕ → TransferBlock,
    ∃ collar : PrefixChartCollars atlas data.inventory.beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch data.P),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    RegisteredSourceFields retainRows (quote.AngularStageLaw (anchors:=bank) true)
      (∀ k, CorrectionSourceObservation atlas (registeredIntegralBlocks chosen.block aux k)
        (max (chosen.block (k+1)).grade (wanted k))) ∧ ∃ initialFee:ℝ,
    ∃ highSlow : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 1 ≤ highSlow k B I) ∧

    (∀ k, parAt k = registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (chosen.block (k+1)).grade (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power) ∧
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      registeredIterateDegree (parAt k) (material k) 0 ≤ degrees k ∧
      (blockExponent k/2+2*(parAt k).β)*(n:ℝ) + (parAt k).β*((q k:ℝ)+1) ≤
        (parAt k).β*((degrees k:ℝ)+1)) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : (↥data.indices), Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧

    ∃ bigCoord : ℝ, ∃ bigAngular : ℕ → ℝ, bank.RadialAngularInventory degrees material bigCoord bigAngular ∧
    let demandFee := fun k => (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent k)) (material k)).choose
    ∀ bills : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredTailCharges,
    ∀ K : ℝ, 0 ≤ K →
    ∀ (charges : RegisteredRadialCharges) (count : ℕ → ℕ)
      (quoteAt : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
      (budgetAt : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (fourthCap : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    ∃ (W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (limit : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    (∀ k B K slow joint higher, (limit k B K slow joint higher:ℝ) ≤ (fourthCap k B K slow joint higher:ℝ)) ∧
    (∀ k B I s j h, |budgetAt k B I s j h| ≤ |W k B I s j h|) ∧
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance metric atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : Installation.FiniteInstallationFamily.Scale) (widthSmall : (e:ℝ) ≤ 1)
      (slope : ℝ) (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout),
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∃ integralPrice : ℕ → ℝ, integralPrice 0=initialFee ∧
    ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k ∧ ceiling k ≤ 1 ∧
      ceiling k ≤ (limit k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k) : ℝ) ∧
      |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)| * ceiling k ≤ 1) ∧
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : (↥data.indices) → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall metric Fout
        ((e:ℝ)*slope) fourthExitSlope h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude

    h ≤ (fourthCap k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ) ∧
    RegisteredTailCharges.Paid (parAt k) (p k) (N k+q k+5) (trunc k) (material k) (degrees k)
      (hδ.le.trans small) (bills k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)) h ∧
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      h ≤ ceiling k ∧
      (∀ cost gain : ℝ, cost ≤ max 1 |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)| →
        1/40 ≤ gain → cost*h^gain ≤ ceiling k) ∧
      RegisteredPhysicalQuote.PaidFailure (q:=criticalDim n-n) (registeredMaterialTensor n)
        dual basis geometry k (chosen.block (k+1)).grade (count k) (slots k) (det k) d power
        (parAt k) (quoteAt k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k))
        (rowCost k) (inverseCost k) (ceiling k) chosen centers e widthSmall metric Fout smooth
        slope slopePos slopeOne state (spatialLoss k) ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block metric Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) metric Fout
        slope weightL α room stage (max (chosen.block (stage+1)).grade (wanted stage)) state ∧
      ∀ (phase:(↥data.indices)→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:(↥data.indices)→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) metric Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)

      let baseWidth : {s:ℝ // 0<s} := ⟨Real.sqrt (h^blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
      (∀ o, ForcingJet (material stage) baseWidth (site.chart o).target (site.obs o)
        (chartTensorField (site.chart o) site.demand.val) (demandFee stage)) ∧
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=data.P) data.b data.inventory data.raw' data.z data.m data.ρ data.sf data.θ data.d data.ds data.ε 1 data.C data.code data.weight (fun _ _=>1)
          data.B' data.p (fun i x=>(data.fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          metric (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      (∀ xm : M, ∀ z ∈ (R xm).normal.domain, Function.Injective
        (fderiv ℝ (site.reference ∘ ((site.chart (own xm)).symm : CriticalEmbedding.E n → M)) z)) ∧
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:(↥data.indices),Fintype.card (bank.Label o true)) ∧

        (∀ xm : M, let A := R xm
          (∀ l ≤ material stage, A.packet.FrozenAngularJets (degrees stage+1+l) (bigAngular stage)) ∧
          ∃ a : Fin A.packet.count → ℕ, A.packet.arity = (fun j ↦ a j+1) ∧
            (‖(nativeMomentEuclidean (fun j ↦ a j+1)).toContinuousLinearMap‖ ≤ bigCoord ∧
             ‖(nativeMomentEuclidean (fun j ↦ a j+1)).symm.toContinuousLinearMap‖ ≤ bigCoord) ∧
            RadialMomentStrata a (degrees stage) (slots stage) (reserve stage) ∧
            Real.sqrt ((radialMomentHaar a).real univ)*Real.sqrt (slots stage) ≤ speeds stage ∧
            Nonempty (RadialFixedMomentPacket a (degrees stage) (slots stage))) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage)) ∧
          RegisteredMaterialWindow retainRows (R xm).normal (R xm).packet.window (R xm).center
            t t (material stage) (rowCost stage) (inverseCost stage) ∧
          (∀ hw:0<t/128,∀ Z⊆(R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) ⟨t/128,hw⟩ Z (integralPrice stage)) ∧
          ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ (R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) v Z (integralPrice stage)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        1 ≤ slow stage ∧
        (∃ vMean:{s:ℝ // 0<s}, ∃ uMean:ℝ, ∀ xm : M, let A := R xm
          A.radius = t/4 ∧ Metric.closedBall A.center (2*A.radius) ⊆
            CenteredGaussianMenu.sourceInterior site (own xm) ∧ A.active ⊆ site.obs (own xm) ∧
          ∃ c : ℕ, ∃ f : Fin c ≃ Fin A.packet.count,
            c ≤ ∑ o : (↥data.indices), Fintype.card (bank.Label o true) ∧
            (∀ z ∈ A.active, ‖A.packet.templateRaw f z‖ ≤ max quote.M₀
              (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*quote.K₀) 1)+1) ∧
            (∀ z ∈ A.active, ∀ a : Fin c, ∀ u : CriticalEmbedding.E n, ‖u‖ = 1 →
              let p := A.packet.templateRaw f z a
              ∃ j, γ/2 ≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
            WeightedJetBound J w A.active (A.packet.templateRaw f) (slow stage) ∧
            A.packet.PhysicalMeanPrice f site (own xm) J vMean scalar uMean true ∧
            WeightedJetBound (material stage) w A.active (A.packet.templateRaw f)
              (highSlow stage (rowCost stage) (inverseCost stage))) ∧
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

abbrev RegisteredRadialData.CappedMaterialRoomObstructionAt
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Prop :=
  data.CappedMaterialRoomObstructionRows book false spatialLoss

set_option maxHeartbeats 180000000 in
theorem RegisteredRadialData.capped_material_room_row_orders (retainRows : Bool)
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    {spatialLoss : ℕ → ℕ} (paid : data.MaterialRoomObstructionRows book retainRows spatialLoss) : data.CappedMaterialRoomObstructionRows book retainRows spatialLoss := by
  classical
  unfold RegisteredRadialData.CappedMaterialRoomObstructionRows
  intro atlas chart r tol
  obtain ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,serve⟩ := paid
  refine ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro dual basis early det d power p N required parAt costs
  obtain ⟨q₀,grow⟩ := registered_degree_schedule parAt required
  let q := fun k => max (q₀ k) (registeredFineNeed (M:=M) (parAt k)+1)
  choose trunc material first pay using fun k : ℕ =>
    registered_actual_tail_orders (parAt k) (p k) (q k) (N k+q k+5) 0
  refine ⟨q,trunc,material,?_,?_⟩
  · intro k
    have fine : registeredFineNeed (M:=M) (parAt k)+1 ≤ q k := le_max_right _ _
    refine ⟨?_,RegisteredSourceFields.mk retainRows (pay k).1 fine,
      (pay k).2.1,(pay k).2.2.1⟩
    have low : (9/8:ℝ) < (parAt k).β*((q₀ k:ℝ)+1) := by
      simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using (grow k).2.2
    exact low.trans_le (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr (show q₀ k ≤ q k from le_max_left _ _)) le_rfl)
      (parAt k).beta_pos.le)
  intro wanted
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩:=serve material
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within
  obtain ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,entries⟩:=select room positive within
  have calibrated (k:ℕ) : parAt k = registeredCalibratedStart (q:=criticalDim n-n)
      (registeredMaterialTensor n) dual basis geometry k (chosen.block (k+1)).grade
      (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power := by
    rw [(prices.prices (k+1)).1] <;> rfl
  refine ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,?_⟩
  let loss := fun k => (blockExponent k/2+2*(parAt k).β)*(n:ℝ) + (parAt k).β*((q k:ℝ)+1)
  let more := fun k => max (required k) (max ((first k:ℝ)*(parAt k).β) (loss k))
  have installed := entries dual basis early det d power more
  simp only [← calibrated] at installed
  obtain ⟨degrees,gap,slots,reserve,speeds,layout,extra⟩ := installed
  have enough (k:ℕ) : first k ≤ degrees k := by
    have lt : (first k:ℝ)*(parAt k).β < ((degrees k+1:ℕ):ℝ)*(parAt k).β := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (gap k).2.1
    have smaller : (first k:ℝ) < ((degrees k+1:ℕ):ℝ) :=
      lt_of_mul_lt_mul_right lt (parAt k).beta_pos.le
    have nat : first k < degrees k+1 := by exact_mod_cast smaller
    exact Nat.le_of_lt_succ nat
  choose high buy using fun k => (pay k).2.2.2 (degrees k) (enough k)
  refine ⟨degrees,?_,slots,reserve,speeds,layout,?_⟩
  · intro k
    refine ⟨(gap k).1,(le_max_left _ _).trans_lt (gap k).2.1,(gap k).2.2,high k,?_⟩
    have strict : loss k < ((degrees k+1:ℕ):ℝ)*(parAt k).β :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (gap k).2.1
    simpa only [loss,Nat.cast_add,Nat.cast_one,mul_comm] using strict.le
  intro observer orders
  obtain ⟨coord,angular,inventory,ask⟩ := extra
  obtain ⟨bigCoord,bigAngular,large⟩:=bank.radial_moment_jet_costs cash.1 degrees material
  refine ⟨coord,angular,inventory,bigCoord,bigAngular,large,?_⟩
  intro demandFee bills K hK charges count quoteAt budgetAt fourthCap
  have nr : 0 ≤ r := hδ.le.trans small
  choose top settle using fun (k:ℕ) (B I s j z:ℝ) =>
    let a := bills k B I s j z
    buy k a.limit a.nn r nr a.fees a.C a.K a.cost a.cn a.kn a.cp
  let entry (k:ℕ) (B I s j z:ℝ) : {v:ℝ // 0<v} :=
    ⟨min (fourthCap k B I s j z:ℝ)
      (min (top k B I s j z:ℝ) (physicalObserverEntry k 32 atlas.radius)),
      lt_min (fourthCap k B I s j z).property (lt_min (top k B I s j z).property
        (physicalObserverEntry_spec (parAt k) 32 atlas.radius (by norm_num) atlas.radius_pos).1)⟩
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
  obtain ⟨charged,entered,spend,price,sourceHere,integral,fields⟩:=actual
  have cap := (entered.trans (bound k).2.2.1).trans
    (limited k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k))
  obtain ⟨tail,window⟩:=le_min_iff.mp (cap.trans (min_le_right _ _))
  have settled:=settle k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)
    h state.positive tail
  refine ⟨cap.trans (min_le_left _ _),⟨high k,settled⟩,charged,entered,spend,price,sourceHere,integral,?_⟩
  intro phase wave par J fee site t own baseWidth
  constructor
  · have exp := (prices.prices stage).2.1
    have arms := (physicalObserverEntry_spec par 32 atlas.radius (by norm_num) atlas.radius_pos).2
      h state.positive state.small.le window state.incomingExponent (chosen.block stage).ε exp
      state.width_le_one (failed.standard.feedback_margin exp)
    obtain ⟨_,_,_,uSmall,_,sourceSmall,_⟩:=native_flight_interpolation_window failed.standard exp par
      (blockExponent stage) (by linarith only [blockExponent_pos stage])
    exact (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent stage)) (material stage)).choose_spec.2
      geometry centers e widthSmall (chosen.block stage) (prices.prices stage).1
      metric Fout smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width
      state phase wave failed.standard.1 arms.2 baseWidth (sourceSmall.trans uSmall)
  obtain ⟨R,immersion,E₀,eq,bumps,bands,counts,trace,rest⟩:=fields phase wave
  refine ⟨R,immersion,E₀,eq,bumps,bands,counts,?_,trace,rest⟩
  intro xm A
  exact registered_room_angular_material (fullBank:=bank) (trace xm).1 large stage (slots stage)
    (reserve stage) (speeds stage) (layout stage).2.1 (counts xm) (layout stage).2.2.2

#print axioms RegisteredRadialData.capped_material_room_row_orders

set_option maxHeartbeats 180000000 in
theorem RegisteredRadialData.capped_material_room
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    {spatialLoss : ℕ → ℕ} (paid : data.MaterialRoomObstructionAt book spatialLoss) : data.CappedMaterialRoomObstructionAt book spatialLoss :=
  RegisteredRadialData.capped_material_room_row_orders false data book (spatialLoss:=spatialLoss) paid

#print axioms RegisteredRadialData.capped_material_room

theorem _root_.CriticalEmbedding.Endpoint.original_metric_capped_material_fields_reserved_row_orders (retainRows : Bool)
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (spatialLoss : ℕ → ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.CappedMaterialRoomObstructionRows book retainRows spatialLoss := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩

  obtain ⟨data,book,bills,windows,pivots,actual,paid⟩:=
    CriticalEmbedding.Endpoint.original_metric_paid_material_fields_reserved_row_orders retainRows g dimension absent spatialLoss
  exact ⟨data,book,bills,windows,pivots,actual,RegisteredRadialData.capped_material_room_row_orders retainRows data book (spatialLoss:=spatialLoss) paid⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_capped_material_fields_reserved_row_orders

theorem _root_.CriticalEmbedding.Endpoint.original_metric_capped_material_fields_reserved
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (spatialLoss : ℕ → ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.CappedMaterialRoomObstructionAt book spatialLoss :=
  CriticalEmbedding.Endpoint.original_metric_capped_material_fields_reserved_row_orders false g dimension absent spatialLoss

#print axioms CriticalEmbedding.Endpoint.original_metric_capped_material_fields_reserved

theorem _root_.CriticalEmbedding.Endpoint.original_metric_capped_material_fields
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
      data.CappedMaterialRoomObstructionAt book := by
  exact CriticalEmbedding.Endpoint.original_metric_capped_material_fields_reserved g dimension absent (fun _ => 0)

#print axioms CriticalEmbedding.Endpoint.original_metric_capped_material_fields

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
