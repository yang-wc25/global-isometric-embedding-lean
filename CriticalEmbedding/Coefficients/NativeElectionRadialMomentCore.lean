import CriticalEmbedding.Coefficients.NativeMeasuredRadialTraceData
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredWeakQuotes
import CriticalEmbedding.Coefficients.NativeElectionRadialCharges
import CriticalEmbedding.Coefficients.NativeElectionScalarEntries

/-! Independent radial-moment core extracted from `NativeElectionContinuousStages.lean`.
Exports the room-strata, angular-inventory, observer-estimate, and registered-atom
primary return theorems without depending on `NativeElectionAnchorPrices` or
`NativeElectionRadialRoomTrace`. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}
variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
variable {names}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)

section RadialMomentCore

open scoped NNReal
open Module SignedPencils.P04 CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline
  _root_.CriticalEmbedding.Endpoint GaussianPrimary Convergence.Smoothing Installation.TerminalShapeBudget
  Correction.Phase1 MeasureTheory Metric

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)

/-- Read the angular dimensions of this elected radial room and use its original layout
to produce moment strata on the augmented coordinates. -/
theorem OriginalRadialRoomTrace.moment_strata
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R)
    (degree slots:ℕ) (reserve velocity:ℝ)
    (count:R.packet.count≤∑o:«ι»,Fintype.card (anchors.Label o true))
    (layouts:∀c≤∑o:«ι»,Fintype.card (anchors.Label o true),∀arity:Fin c→ℕ,
      (∀j,arity j≤anchors.momentArityBound)→RadialMomentStrata arity degree slots reserve ∧
      Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt slots≤velocity) :
    ∃oldArity:Fin R.packet.count→ℕ,(∀j,R.packet.arity j=oldArity j+1) ∧
      RadialMomentStrata oldArity degree slots reserve ∧
      Real.sqrt ((radialMomentHaar oldArity).real univ)*Real.sqrt slots≤velocity := by
  obtain ⟨y,N,P,hx,stamp,kernel,frame,menu,_,labels,_,_,_,_,shape,_⟩:=trace
  let old:=fun j=>P.arity (labels.symm j)
  refine ⟨old,?_,layouts _ count old (fun j=>menu.arity_le anchors hx stamp kernel frame (labels.symm j))⟩
  intro j
  simpa only [old,labels.apply_symm_apply] using (shape (labels.symm j)).1

theorem radial_estimate_of_rows {keepRows : Bool} {estimate rows : Prop}
    (paid : MaterialEstimateWithRows keepRows estimate rows) : estimate := by
  cases keepRows
  · exact paid
  · exact paid.1

theorem radial_rows_at_purchase {keepRows : Bool} {estimate rows : Prop}
    (paid : MaterialEstimateWithRows keepRows estimate rows) (kept : keepRows=true) : rows := by
  subst keepRows
  exact paid.2

theorem radial_estimate_keep_rows {estimate rows : Prop} (keepRows : Bool)
    (paid : estimate) (price : keepRows=true → rows) : MaterialEstimateWithRows keepRows estimate rows := by
  cases keepRows
  · exact paid
  · exact ⟨paid,price rfl⟩

/-- The angular and material derivatives of the same Gaussian book share a price for all
spatial orders at or below the prescribed observer order. -/
theorem OriginalTerminalTemplates.Anchors.fixed_moment_jet_costs (cash:anchors.PrepaidGaussianBounds 3)
    (degree observer:ℕ→ℕ) :
    ∃ coord:ℝ,1≤coord ∧
      (∀k≤∑i:«ι»,Fintype.card (anchors.Label i true),∀arity:Fin k→ℕ,(∀j,arity j≤anchors.momentArityBound) →
        ‖(nativeMomentEuclidean arity).toContinuousLinearMap‖≤coord ∧ ‖(nativeMomentEuclidean arity).symm.toContinuousLinearMap‖≤coord) ∧
    ∃ cost:ℕ→ℝ,∀k,0<cost k ∧ ∀m≤observer k,book.GaussianJets δ₁ 3 (degree k+1+m) (cost k) := by
  classical
  obtain ⟨bound,one,coordinates⟩:=finite_native_moment_coordinate_price
    (∑i:«ι»,Fintype.card (anchors.Label i true)) anchors.momentArityBound
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,jets⟩:=cash
  choose cost positive paid using fun k=>jets (degree k+1+observer k)
  refine ⟨bound,one,coordinates,cost,?_⟩
  intro k
  refine ⟨positive k,?_⟩
  intro m hm i side address stem move row jet close frame hf angle ha θ inside j hj
  exact paid k i side address stem move row jet close frame hf angle ha θ inside j (hj.trans (Nat.add_le_add_left hm _))

theorem OriginalRadialRoomTrace.arity_le
    {i:«ι»} {site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {xm:M} {a:ℝ}
    {R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
      (nativeRadialBodies (bodies i)) a xm}
    (trace:OriginalRadialRoomTrace (δ₁:=δ₁) anchors R) (j:Fin R.packet.count) :
    R.packet.arity j≤anchors.momentArityBound+1 := by
  obtain ⟨y,N,P,hx,stamp,ker,frame,menu,_,labels,_,_,_,_,layout,_⟩:=trace
  obtain ⟨k,rfl⟩:=labels.surjective j
  rw [(layout k).1]
  exact Nat.succ_le_succ (menu.arity_le anchors hx stamp ker frame k)

def OriginalTerminalTemplates.Anchors.RadialAngularInventory
    (degree observer:ℕ→ℕ) (coord:ℝ) (cost:ℕ→ℝ) : Prop :=
    1≤coord ∧
      (∀c≤∑o:«ι»,Fintype.card (anchors.Label o true),∀v:Fin c→ℕ,
        (∀j,v j≤anchors.momentArityBound+1)→‖(nativeMomentEuclidean v).toContinuousLinearMap‖≤coord ∧
        ‖(nativeMomentEuclidean v).symm.toContinuousLinearMap‖≤coord) ∧
      (∀k,1≤cost k) ∧ ∀k (i:«ι») (site:MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (xm:M) (a:ℝ)
        (R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (laws i))
          (nativeRadialBodies (bodies i)) a xm),
        OriginalRadialRoomTrace (δ₁:=δ₁) anchors R →
        (∀l s,nativeSamplingUnitBall s⊆bodies i l s) →
        ∀m≤observer k,R.packet.FrozenAngularJets (degree k+1+m) (cost k)

/-- The angular derivatives of the radial field are priced before choosing a room.
The coordinate comparison includes the additional radial variable in every sheet. -/
theorem OriginalTerminalTemplates.Anchors.radial_moment_jet_costs
    (cash:anchors.PrepaidGaussianBounds 3) (degree observer:ℕ→ℕ) :
    ∃coord:ℝ,∃cost:ℕ→ℝ,anchors.RadialAngularInventory degree observer coord cost := by
  classical
  obtain ⟨coord,one,coordinates⟩:=finite_native_moment_coordinate_price
    (∑o:«ι»,Fintype.card (anchors.Label o true)) (anchors.momentArityBound+1)
  obtain ⟨_,_,_,base,baseline⟩:=anchors.fixed_moment_jet_costs cash degree observer
  let orders:=fun k=>degree k+1+observer k
  let cost:=fun k=>max 1 (radialMaterialJointFee n (orders k) r (base k) (base k))
  refine ⟨coord,cost,one,coordinates,fun k=>le_max_left _ _,?_⟩
  intro k i site xm a R trace body m hm
  obtain ⟨y,N,P,hx,stamp,ker,frame,menu,_,labels,_,_,_,_,layout,original,_⟩:=trace
  have count:P.count≤∑o:«ι»,Fintype.card (anchors.Label o true):=menu.count_uniform anchors hx stamp ker frame
  have co:=coordinates P.count count P.arity (fun j=>
    (menu.arity_le anchors hx stamp ker frame j).trans (Nat.le_succ _))
  have charged:=original (degree k) (observer k) (base k) coord (baseline k).1.le
    ((baseline k).2 (observer k) le_rfl) one co.1 co.2 (fun j=>body (P.sheet j) (P.arity j))
  intro label center atCenter
  obtain ⟨U,oU,sm,atAngle⟩:=charged label center atCenter
  refine ⟨U,oU,sm,?_⟩
  intro θ s hs
  obtain ⟨inside,fees⟩:=atAngle θ s hs
  exact ⟨inside,fun j hj=>(fees j (hj.trans (Nat.add_le_add_left hm _))).trans (le_max_right _ _)⟩

private theorem fixed_positive_primary_entry_local (n stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (K tolerance : ℝ) (one : 1 ≤ K) (ht : 0 < tolerance) :
    let p := nativeGridFeedbackDepth n stage - 520
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry → ∀ x : ℝ,
      (x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β) →
      let d := Real.sqrt (h ^ x)
      let w := (1 + 32 : ℝ) * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128
      K * (d / w) ^ (p + 1) ≤ tolerance * h ^ (9 / 8 : ℝ) ∧ d ≤ w := by
  intro p
  let depth := nativeGridFeedbackDepth n stage
  have returns : 4 < ((depth : ℝ) + 1) * (32 * blockExponent stage / 10000) := by
    have bought := (nativeGridFeedbackDepth_spec n stage).1
    simp only [physicalFeedbackMargin, Nat.cast_add, Nat.cast_one] at bought
    dsimp only [depth]
    convert bought using 1 <;> push_cast <;> ring
  obtain ⟨entry, hEntry, entryOne, price⟩ := exists_fixed_flight_taylor_entry (blockExponent_pos stage)
    ((blockExponent_le stage).trans (by norm_num)) depth returns K (128 / 33) (min tolerance 1) (zero_le_one.trans one)
    (by norm_num) (lt_min ht zero_lt_one)
  refine ⟨entry, hEntry, entryOne, ?_⟩
  intro h hh used x band d w
  have small := used.trans entryOne
  have lower : blockExponent stage ≤ x := by
    rcases band with eq | eq <;> rw [eq] <;> linarith only [par.beta_pos]
  have hw : 0 < w := by dsimp only [w]; positivity
  have dn : 0 ≤ d := Real.sqrt_nonneg _
  have base : d / w ≤ (128 / 33 : ℝ) * h ^ (blockExponent stage / 640) := by
    have hz : d = h ^ (x / 2) := by
      rw [show d = Real.sqrt (h ^ x) from rfl, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
      congr 1
      ring
    have ratio := (fixed_flight_scale_ratios (β := par.β) hh small lower).1
    rw [show (blockExponent stage - 2 * (blockExponent stage / 640)) / 2 =
      blockExponent stage / 2 - blockExponent stage / 640 by ring] at ratio
    rw [hz]
    calc
      h ^ (x / 2) / w = (128 / 33 : ℝ) * (h ^ (x / 2) / h ^ (blockExponent stage / 2 - blockExponent stage / 640)) := by
        dsimp only [w]
        have hpow : h ^ (blockExponent stage / 2 - blockExponent stage / 640) ≠ 0 :=
          (Real.rpow_pos_of_pos hh (blockExponent stage / 2 - blockExponent stage / 640)).ne'
        field_simp [hpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ratio (by norm_num)
  have nn := div_nonneg dn hw.le
  have spent := price h hh used (d / w) nn base
  have short : (d / w) ^ (p + 1) ≤ 1 := calc
    _ ≤ K * (d / w) ^ (p + 1) := le_mul_of_one_le_left (pow_nonneg nn _) one
    _ ≤ min tolerance 1 * h ^ (9 / 8 : ℝ) := spent
    _ ≤ 1 := by
      have low := mul_le_mul_of_nonneg_right (min_le_right tolerance 1) (Real.rpow_nonneg hh.le (9 / 8 : ℝ))
      rw [one_mul] at low
      exact low.trans (Real.rpow_le_one hh.le small (by norm_num))
  have ratio : d / w ≤ 1 := by
    by_contra! larger
    exact (not_lt_of_ge short) (one_lt_pow₀ larger (Nat.succ_ne_zero p))
  exact ⟨spent.trans (mul_le_mul_of_nonneg_right (min_le_left tolerance 1) (Real.rpow_nonneg hh.le _)),
    (div_le_one hw).1 ratio⟩

theorem exists_fixed_moment_pair_entry {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (geometry:MixedPriceGeometry base) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (p N degree count:ℕ) (radius rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤radius)
    (fees:ℕ→ℝ×ℝ) (tolerance:ℝ) (ht:0<tolerance) (gap:(9/8:ℝ)<((degree+1:ℕ):ℝ)*par.β) :
    ∃ cap>0,cap≤1 ∧ ∀h:ℝ,0<h→h≤cap→
      (radius*h^par.β)^(degree+1)*physicalMomentPairFee base geometry p N degree count par rate value mass cost coord positive fees
        ≤tolerance*h^(9/8:ℝ) ∧
      ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        Real.sqrt (h^x)≤(1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128 := by
  let price:=physicalMomentPairFee base geometry p N degree count par rate value mass cost coord positive fees
  have nn:0≤price:=zero_le_one.trans (le_max_left _ _)
  obtain ⟨a,ap,ao,angular⟩:=angular_moment_entry degree rr nn ht gap
  obtain ⟨b,bp,_,width⟩:=fixed_positive_primary_entry_local n stage par 1 1 le_rfl zero_lt_one
  refine ⟨min a b,lt_min ap bp,(min_le_left _ _).trans ao,?_⟩
  intro h hp small
  exact ⟨(mul_comm _ _).le.trans (angular h hp (small.trans (min_le_left _ _))),
    fun x band=>(width h hp (small.trans (min_le_right _ _)) x band).2⟩

end RadialMomentCore

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
