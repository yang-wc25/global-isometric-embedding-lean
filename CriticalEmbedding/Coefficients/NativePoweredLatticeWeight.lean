import CriticalEmbedding.Coefficients.NativeReachedBandAdmission
import CriticalEmbedding.Coefficients.NativeAngularMomentLayouts

/-!
# Powered Lattice Packets & Frozen Source Grid Errors

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance localFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

variable (H₁ : ReachedGaussianTarget R E₀)

private local instance roomCommonBody_compact (x : M) :
    CompactSpace (R x).packet.commonBody :=
  isCompact_iff_compactSpace.mp
    (materialProductBody_compact (R x).packet.arity _ (R x).compact)

section PoweredLatticePacket

variable {I₁:Type*} [Fintype I₁] {angle:I₁→Type*} [∀i,MeasurableSpace (angle i)]
  {law₁:∀i,Measure (angle i)} {points:I₁→ℕ}

/-- Index the real and imaginary positions of every occupied chart, spatial
site, sheet and positive angular atom in one physical weight. -/
def originalLatticeWeight
    (atoms:∀i,OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (wave:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ) : QuarticWeight n M :=
  let layout:=Σi:I₁,Fin (points i) × Fin (atoms i).count
  let enum:Fin (Fintype.card layout)≃layout:=(Fintype.equivFin layout).symm
  let choose:=fun j:layout=>(atoms j.1).positions (prim j.1 j.2.1)
  ⟨Fintype.card layout,0,fun j=>(choose (enum j)).realPosition (enum j).2.2,
    fun j=>(choose (enum j)).imagPosition (enum j).2.2,contMDiff_const,
    fun j=>(choose (enum j)).realSmooth (enum j).2.2,fun j=>wave (enum j)⟩

theorem originalLatticeWeight_hermitian
    (atoms:∀i,OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (wave:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ)
    (carrier:WeightCarrierTable (originalLatticeWeight atoms prim wave))
    (e:OpenPartialHomeomorph M Model) (z u v:Model) :
    let weight:=originalLatticeWeight atoms prim wave
    (∑j:Fin weight.count,fourierHermitianPair
      (weightFourierVelocity weight carrier.phase e (some j) z u)
      (weightFourierVelocity weight carrier.phase e (some j) z v))=
      ∑i:I₁,∑l:Fin (points i),(atoms i).diagonal (prim i l) e z u v:=by
  classical
  intro weight
  let layout:=Σi:I₁,Fin (points i) × Fin (atoms i).count
  let enum:Fin (Fintype.card layout)≃layout:=(Fintype.equivFin layout).symm
  let ground:=fun j:layout=>((atoms j.1).positions (prim j.1 j.2.1)).chartMean e j.2.2 z u v
  calc
    _=∑j:Fin (Fintype.card layout),ground (enum j):=by
      apply Finset.sum_congr rfl
      intro j _
      exact hermitianPair_demodulated (carrier.phase j z) (carrier.unit j z)
        (weightChartVelocity e (weight.realField j) z u) (weightChartVelocity e (weight.imagField j) z u)
        (weightChartVelocity e (weight.realField j) z v) (weightChartVelocity e (weight.imagField j) z v)
    _=∑j:layout,ground j:=enum.sum_comp ground
    _=∑i:I₁,∑l:Fin (points i),(atoms i).diagonal (prim i l) e z u v:=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      simp only [ground,OriginalAngularAtoms.diagonal,ContinuousLinearMap.sum_apply]

/-- Flatten a positive angular rule separately at every original sheet and lattice site.
The singleton primary in the existing weight constructor only carries its stored site. -/
def originalSiteLatticeWeight
    (atoms:∀i,Fin (points i)→OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σ j:(Σi:I₁,Fin (points i)),Fin (atoms j.1 j.2).count)→ℝ) : QuarticWeight n M :=
  originalLatticeWeight (I₁:=Σi:I₁,Fin (points i)) (angle:=fun j=>angle j.1)
      (law₁:=fun j=>law₁ j.1) (points:=fun _=>1)
    (fun j=>atoms j.1 j.2) (fun j _=>prim j.1 j.2) (fun a=>waves ⟨a.1,a.2.2⟩)

/-- The Hermitian diagonal of the single flat Fourier register is the original nested sum,
also when neighboring sites chose different nodes or masses. -/
theorem originalSiteLatticeWeight_hermitian
    (atoms:∀i,Fin (points i)→OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σj:(Σi:I₁,Fin (points i)),Fin (atoms j.1 j.2).count)→ℝ)
    (carrier:WeightCarrierTable (originalSiteLatticeWeight atoms prim waves))
    (e:OpenPartialHomeomorph M Model) (z u v:Model) :
    let weight:=originalSiteLatticeWeight atoms prim waves
    (∑a:Fin weight.count,fourierHermitianPair
      (weightFourierVelocity weight carrier.phase e (some a) z u)
      (weightFourierVelocity weight carrier.phase e (some a) z v))=
      ∑i:I₁,∑l:Fin (points i),(atoms i l).diagonal (prim i l) e z u v:=by
  classical
  simpa only [originalSiteLatticeWeight,Fintype.sum_sigma,Fin.sum_univ_one] using
    originalLatticeWeight_hermitian (I₁:=Σi:I₁,Fin (points i)) (angle:=fun j=>angle j.1)
      (law₁:=fun j=>law₁ j.1) (points:=fun _=>1)
      (fun j=>atoms j.1 j.2) (fun j _=>prim j.1 j.2) (fun a=>waves ⟨a.1,a.2.2⟩) carrier e z u v

private theorem lattice_singleton_positions (q:ℕ) (field:GlobalSamplingPrimary (Fin q) n M) :
    (fixedLabelCells q).positions (primaryAtomicLaw (fun _:Fin q=>(1:ℝ))) id field=field:=by
  have one:(fixedLabelCells q).weight (primaryAtomicLaw (fun _:Fin q=>(1:ℝ)))=(fun _=>1):=
    funext fun j=>primaryAtomicLaw_cell_weight (fun _:Fin q=>(1:ℝ)) (fun _=>zero_le_one) j
  cases field with
  | mk re im sre sim =>
    simp only [MeanSamplingCells.positions,GlobalSamplingPrimary.select,GlobalSamplingPrimary.reweight,
      one,Real.sqrt_one,one_smul]
    rfl

/-- The once-weighted positions have an exact countable-register description.
Rolling them into singleton labels leaves both components and every wavelength
unchanged, including when some of the selected angles coincide. -/
theorem originalLatticeWeight_registered_zero
    (atoms:∀i,OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ)
    (phase:(ℕ⊕ℕ)→Model→ℝ) (lam₀:(ℕ⊕ℕ)→ℝ)
    (e:OpenPartialHomeomorph M Model) (z u v:Model) :
    let weight:=originalLatticeWeight atoms prim waves
    let lifted:=LiftedWeightCarriers.integer weight sampledPrimaryLabel phase lam₀
    formalTrigMean (physicalGramCoefficients lifted lifted e z u v)=
      ∑i:I₁,∑l:Fin (points i),(atoms i).diagonal (prim i l) e z u v:=by
  classical
  intro weight lifted
  let layout:=Σi:I₁,Fin (points i) × Fin (atoms i).count
  let num:=Fintype.card layout
  let enum:Fin num≃layout:=(Fintype.equivFin layout).symm
  let chosen:=fun j:layout=>(atoms j.1).positions (prim j.1 j.2.1)
  let flat:GlobalSamplingPrimary (Fin num) n M:=
    ⟨fun j=>(chosen (enum j)).realPosition (enum j).2.2,
     fun j=>(chosen (enum j)).imagPosition (enum j).2.2,
     fun j=>(chosen (enum j)).realSmooth (enum j).2.2,
     fun j=>(chosen (enum j)).imagSmooth (enum j).2.2⟩
  let cells:=fixedLabelCells num
  let law₂:=primaryAtomicLaw (fun _:Fin num=>(1:ℝ))
  have same:cells.positions law₂ id flat=flat:=lattice_singleton_positions num flat
  have packed:cells.weightField law₂ id flat (fun j=>waves (enum j))=weight:=by
    exact congrArg (fun U : GlobalSamplingPrimary (Fin num) n M =>
      (⟨num, 0, U.realPosition, U.imagPosition, contMDiff_const, U.realSmooth,
        fun j => waves (enum j)⟩ : QuarticWeight n M)) same
  have registered:=sampled_registered_zero_coefficient cells law₂ id flat (fun j=>waves (enum j))
    phase lam₀ e z u v
  dsimp only at registered
  rw [packed,same] at registered
  let ground:=fun j:layout=>(chosen j).chartMean e j.2.2 z u v
  calc
    _=∑j:Fin num,ground (enum j):=registered
    _=∑j:layout,ground j:=enum.sum_comp ground
    _=∑i:I₁,∑l:Fin (points i),(atoms i).diagonal (prim i l) e z u v:=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      simp only [ground,chosen,OriginalAngularAtoms.diagonal,_root_.sum_apply]

/-- In the chart lift the formal zero mode is the prescribed demand
minus the diagonal of these same powered lattice positions. -/
theorem originalLatticeWeight_mixed_formalMean
    (atoms:∀i,OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ)
    (live:MixedPhysicalSite (ℕ⊕ℕ) L n M) (phase:(ℕ⊕ℕ)→M→ℝ) (lam₀:(ℕ⊕ℕ)→ℝ)
    (b:L) (z u v:Model) :
    let site₁:=live.withMaterialPhases phase lam₀
    let packed:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    (mixedChartLift site₁ packed packed packed (0:Fin 2).castSucc).formalMean b (site₁.chart b) u v z=
      quarticPacketComponent (site₁.chart b) u v site₁.demand.val z-
        ∑i:I₁,∑l:Fin (points i),(atoms i).diagonal (prim i l) (site₁.chart b) z u v:=by
  intro site₁ packed
  exact congrArg (fun q:ℝ=>quarticPacketComponent (site₁.chart b) u v site₁.demand.val z-q)
    (originalLatticeWeight_registered_zero atoms prim waves (site₁.phase b) (site₁.wavelength b)
      (site₁.chart b) z u v)

/-- Discharge the native broad mean factory with the actual lattice
weight and its registered labels. The first error is measured against
the chosen continuum, and the second against the strain of the same
finite normal field supplied to the source constructor. -/
def originalLatticeWeight_grid_mean {q cnt:ℕ} {BIdx F₀:Type*} {S₀:Type}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (stress:S₀≃ₗ[ℝ] SymmetricSquare Model) (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model))
    (basis:Module.Basis BIdx ℝ F₀) (live:MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (phase:(ℕ⊕ℕ)→M→ℝ) (lam₀:(ℕ⊕ℕ)→ℝ)
    (stage order:ℕ) (rates:Fin 3→MixedInverseRates) (raw₀:NativeGridSeedCosts)
    (means:Fin cnt→QuarticMeanField n M)
    (source:SpatialNormalMeanSources (q:=q) stress βbasis basis live phase lam₀ stage order rates raw₀
      (0:Fin 2).castSucc cnt means 0)
    (atoms:∀i,OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ)
    (continuum:L→Model→ChartForm Model) :
    let site₁:=live.withMaterialPhases phase lam₀
    let win:MixedPriceGeometry live.atlas:=⟨live.window,live.closed,live.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) stress βbasis basis live.atlas win stage order rates raw₀
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw₀.mean 0).coefficient
    let err:=(raw₀.meanError 0:ℝ)*live.amplitude^(1+1/8:ℝ)
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    let sampled:=fun (b:L) (z u v:Model)=>∑i:I₁,∑l:Fin (points i),
      (atoms i).diagonal (prim i l) (site₁.chart b) z u v
    live.exponent=blockExponent stage+2*params.β → (raw₀.mean 0).loss=0 → movement≤raw₀.meanMovement 0 →
    (∀b z,z∈site₁.obs b→∀k≤grade,∀u v:Model,∃left right:ℝ,left+right≤err*(‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y=>continuum b y u v-sampled b y u v) z k site₁.δ left) ∧
      Nonempty (QuarticComponentJet (fun y=>quarticPacketComponent (site₁.chart b) u v site₁.demand.val y-
        quarticPacketComponent (site₁.chart b) u v
          (linearStrain (I:=IM) site₁.slope site₁.G (finiteNormalMean Finset.univ means).field) y-
        continuum b y u v) z k site₁.δ right)) →
    MaterialGridMeanData (q:=q) stress βbasis basis live phase lam₀ stage order rates raw₀ U U U
      (0:Fin 2).castSucc:=by
  classical
  intro site₁ win params grade movement err U sampled width loss reserve prices
  apply MaterialGridMeanData.of_broad_physical_error_jets (q:=q) stress βbasis basis live phase lam₀
    stage order rates raw₀ U U U means source width loss reserve
  intro b z hz k hk u v
  obtain ⟨left,right,paid,first,second⟩:=prices b z hz k hk u v
  let target:=fun y=>quarticPacketComponent (site₁.chart b) u v site₁.demand.val y
  let normal:=fun y=>quarticPacketComponent (site₁.chart b) u v
    (linearStrain (I:=IM) site₁.slope site₁.G (finiteNormalMean Finset.univ means).field) y
  let diff:=fun y=>target y-continuum b y u v
  refine ⟨diff,left,right,paid,?_,?_⟩
  · have same:(fun y=>(mixedChartLift site₁ U U U (0:Fin 2).castSucc).formalMean b (site₁.chart b) u v y-
          diff y)=(fun y=>continuum b y u v-sampled b y u v):=by
      funext y
      have reg:=originalLatticeWeight_mixed_formalMean atoms prim waves live phase lam₀ b y u v
      change (mixedChartLift site₁ U U U (0:Fin 2).castSucc).formalMean b (site₁.chart b) u v y=
        target y-sampled b y u v at reg
      rw [reg]
      dsimp only [diff]
      ring
    rw [same]
    exact first
  · change Nonempty (QuarticComponentJet (fun y=>diff y-normal y) z k site₁.δ right)
    have same:(fun y=>diff y-normal y)=(fun y=>target y-normal y-continuum b y u v):=by
      funext y
      dsimp only [diff]
      ring
    rw [same]
    exact second

/-- Use the reached source and its actual site-dependent rule for both broad mean errors. -/
def originalSiteLatticeWeight_grid_mean {q cnt:ℕ} {BIdx F₀:Type*} {S₀:Type}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (stress:S₀≃ₗ[ℝ] SymmetricSquare Model) (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model))
    (basis:Module.Basis BIdx ℝ F₀) (live:MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (phase:(ℕ⊕ℕ)→M→ℝ) (lam₀:(ℕ⊕ℕ)→ℝ)
    (stage order:ℕ) (rates:Fin 3→MixedInverseRates) (raw₀:NativeGridSeedCosts)
    (means:Fin cnt→QuarticMeanField n M)
    (source:SpatialNormalMeanSources (q:=q) stress βbasis basis live phase lam₀ stage order rates raw₀
      (0:Fin 2).castSucc cnt means 0)
    (atoms:∀i,Fin (points i)→OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σj:(Σi:I₁,Fin (points i)),Fin (atoms j.1 j.2).count)→ℝ)
    (continuum:L→Model→ChartForm Model) :
    let site₁:=live.withMaterialPhases phase lam₀
    let win:MixedPriceGeometry live.atlas:=⟨live.window,live.closed,live.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) stress βbasis basis live.atlas win stage order rates raw₀
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw₀.mean 0).coefficient
    let err:=(raw₀.meanError 0:ℝ)*live.amplitude^(1+1/8:ℝ)
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    let sampled:=fun (b:L) (z u v:Model)=>∑i:I₁,∑l:Fin (points i),
      (atoms i l).diagonal (prim i l) (site₁.chart b) z u v
    live.exponent=blockExponent stage+2*params.β → (raw₀.mean 0).loss=0 → movement≤raw₀.meanMovement 0 →
    (∀b z,z∈site₁.obs b→∀k≤grade,∀u v:Model,∃left right:ℝ,left+right≤err*(‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y=>continuum b y u v-sampled b y u v) z k site₁.δ left) ∧
      Nonempty (QuarticComponentJet (fun y=>quarticPacketComponent (site₁.chart b) u v site₁.demand.val y-
        quarticPacketComponent (site₁.chart b) u v
          (linearStrain (I:=IM) site₁.slope site₁.G (finiteNormalMean Finset.univ means).field) y-
        continuum b y u v) z k site₁.δ right)) →
    MaterialGridMeanData (q:=q) stress βbasis basis live phase lam₀ stage order rates raw₀ U U U
      (0:Fin 2).castSucc:=by
  classical
  intro site₁ win params grade movement err U sampled width loss reserve prices
  apply originalLatticeWeight_grid_mean (I₁:=Σi:I₁,Fin (points i)) (angle:=fun j=>angle j.1)
    (law₁:=fun j=>law₁ j.1) (points:=fun _=>1)
    (q:=q) stress βbasis basis live phase lam₀ stage order rates raw₀ means source
    (fun j=>atoms j.1 j.2) (fun j _=>prim j.1 j.2) (fun a=>waves ⟨a.1,a.2.2⟩)
    continuum width loss reserve
  simpa only [Fintype.sum_sigma,Fin.sum_univ_one] using prices


end PoweredLatticePacket

/-- The admitted band on the actual partition, at a common prescribed mesh.
A single finite physical weight realizes the complete diagonal on every
observer. Its continuum comparison integrates the original angular law in
each room at exactly the same finite spatial sites. -/
theorem ReachedGaussianPartition.powered_lattice_weight
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h₀)
    (bandAdmitted:∀i a,E₀.admitsBand R order par x h₀ i a)
    (mesh:{r₀:ℝ//0<r₀}) (m observers:ℕ) (ob:Fin observers→OpenPartialHomeomorph M Model)
    (atlas:∀b,ob b∈maximalAtlas IM ∞ M) (W:Fin observers→Set Model)
    (compact:∀b,IsCompact (W b)) (inside:∀b,W b⊆(ob b).target)
    (vmax ε:ℝ) (vpos:0≤vmax) (eps:0<ε) :
    let G:=E₀.gaussian R order
    let ν:=2*par.β/x
    let Q:=fun i=>powerGaussianFamily (G i) ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let d:=Real.sqrt (h₀^x)
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    let grid:=fun i=>physicalLatticeSites (K i) (isCompact_closedBall _ _) mesh
    let layout:=fun i:↥E₀.labels=>Fin (R i.val).packet.count × ↥(grid i)
    let names:=fun i=>(Fintype.equivFin (layout i)).symm
    let slot:=fun i l=>(names i l).1
    let point:=fun i l=>physicalLatticeSite mesh.val (names i l).2.val
    let jac:=(mesh.val/d)^n
    let gain:=fun i l=>jac*((R i.val).packet.density (slot i l):ℝ)*
      E₀.actualStrength R order p C i (slot i l) d (point i l)
    let prim:=fun i l=>(materialAmplitudePrimary (((Q i).plan (slot i l)).family d (point i l))
      (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1).reweight (fun _=>gain i l)
    (∀ (i:↥E₀.labels) a (z:(E₀.equation R i).domain),(1/2:ℝ)≤
      ∑j:Fin (p+1),d^j.val*(E₀.sharedTargets R order C j.val).intensities R E₀ j.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀i l,0<gain i l) ∧
    (∀i l (θ:(R i.val).packet.commonBody) z u v,
      let a:=slot i l
      let unit:=powerGaussianCoefficients (G i) ν (physical_band_radius par band).1
        (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
      (prim i l).chartMean (site.chart (owner i.val)) θ z u v=
        jac*reachedPositiveHermitianRead (Q i) a unit (E₀.actualStrength R order p C i a d)
          (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z (d⁻¹ • (z-point i l)) θ) ∧
    ∃ A:∀i:↥E₀.labels,GlobalPrimaryObservations (Fin (Fintype.card (layout i))) (Fin observers)
        (R i.val).packet.commonBody n M m,
    ∃ atoms:∀i:↥E₀.labels,OriginalAngularAtoms (Q i).law₀,
      (∀i,(A i).primary=prim i ∧ (A i).chart=ob ∧ (A i).window=W ∧
        (∀j,0<Real.sqrt ((atoms i).weight j)) ∧
        (∑j,(Real.sqrt ((atoms i).weight j))^2=(Q i).law₀.real univ)) ∧
      (∀b z,z∈W b→∀k≤m,∀v:ℝ,0≤v→ v≤vmax→
        v^k*‖iteratedFDeriv ℝ k (fun z'=>∑i:↥E₀.labels,∑l:Fin (Fintype.card (layout i)),
          ((atoms i).diagonal (prim i l) (ob b)-(A i).continuum (Q i).law₀ l b) z') z‖<ε) ∧
      ∀wave:(Σi:↥E₀.labels,Fin (Fintype.card (layout i)) × Fin (atoms i).count)→ℝ,
      let weight:=originalLatticeWeight atoms prim wave
      ∀carrier:WeightCarrierTable weight,∀b z u v,(∑j:Fin weight.count,fourierHermitianPair
        (weightFourierVelocity weight carrier.phase (ob b) (some j) z u)
        (weightFourierVelocity weight carrier.phase (ob b) (some j) z v))=
          ∑i:↥E₀.labels,∑l:Fin (Fintype.card (layout i)),(atoms i).diagonal (prim i l) (ob b) z u v:=by
  classical
  intro G ν Q d K grid layout names slot point jac gain prim floor
  have floorAt(i:↥E₀.labels)(a:Fin (R i.val).packet.count)(c:Model)(zc:c∈K i):
      (1/2:ℝ)≤E₀.actualStrength R order p C i a d c:=by
    have hdom:c∈(E₀.equation R i).domain:=((E₀.buffer i.val).2.trans inter_subset_left) zc
    rw [E₀.actualStrength_eq R order p C i a d ⟨c,hdom⟩]
    exact floor i a ⟨c,hdom⟩
  have paid(i:↥E₀.labels):=E₀.powered_lattice_primary_atoms R order p C par band hh i
    (bandAdmitted i) mesh m observers ob atlas W compact inside (floorAt i)
  refine ⟨fun i=>(paid i).1,fun i=>(paid i).2.1,?_⟩
  choose A primEq chart window sample using fun i=>(paid i).2.2
  let count:=Fintype.card ↥E₀.labels
  let tol:=ε/(count+1:ℝ)
  have denom:0<(count+1:ℝ):=by positivity
  have pos:0<tol:=div_pos eps denom
  choose atoms positive mass error realized using fun i=>sample i vmax tol vpos pos
  refine ⟨A,atoms,fun i=>⟨primEq i,chart i,window i,positive i,mass i⟩,?_,?_⟩
  · intro b z hz k hk v hv small
    let delta:=fun (i:↥E₀.labels)(l:Fin (Fintype.card (layout i)))=>
      (atoms i).diagonal (prim i l) (ob b)-(A i).continuum (Q i).law₀ l b
    let diff:=fun (i:↥E₀.labels)(q:Model)=>∑l:Fin (Fintype.card (layout i)),delta i l q
    have regular(i:↥E₀.labels):ContDiffAt ℝ k (diff i) z:=by
      letI := (Q i).law₀_finite
      have jet(l:Fin (Fintype.card (layout i))):ContDiffOn ℝ k (delta i l) (ob b).target:=by
        have cont:ContDiffOn ℝ m ((A i).continuum (Q i).law₀ l b) ((A i).chart b).target:=
          ((A i).family.atInput l b).mean_regular (Q i).law₀
        rw [chart i] at cont
        have sampled:ContDiffOn ℝ k ((atoms i).diagonal (prim i l) (ob b)) (ob b).target:=
          ((atoms i).diagonal_smooth (prim i l) (ob b) (atlas b)).of_le (by simp)
        exact sampled.sub (cont.of_le (by exact_mod_cast hk))
      exact (ContDiffOn.sum (s:=Finset.univ) (fun l _=>jet l)).contDiffAt
        ((ob b).open_target.mem_nhds (inside b hz))
    change v^k*‖iteratedFDeriv ℝ k (fun q=>∑i:↥E₀.labels,diff i q) z‖<ε
    rw [iteratedFDeriv_fun_sum_apply (fun i _=>regular i)]
    calc
      _≤∑i:↥E₀.labels,v^k*‖iteratedFDeriv ℝ k (diff i) z‖:=by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hv k)
      _≤∑_:↥E₀.labels,tol:=Finset.sum_le_sum fun i _=>(error i b z hz k hk v hv small).le
      _=(count:ℝ)*tol:=by simp [count,nsmul_eq_mul]
      _<(count+1:ℝ)*tol:=mul_lt_mul_of_pos_right (lt_add_one _) pos
      _=ε:=by dsimp [tol]; field_simp [denom.ne'] <;> ring
  · intro wave weight carrier b z u v
    exact originalLatticeWeight_hermitian atoms prim wave carrier (ob b) z u v


/-- Read an observed, globally placed mother as a native angular integral.
Both covariant slots use the actual change of chart. Off the owner chart
the physical mask vanishes on a neighborhood, so its first derivative
and both mixed position terms vanish as well. -/
private theorem masked_lattice_observer_read {Γ₁ B₁ Θ : Type*}
    [PseudoMetricSpace Γ₁] [CompactSpace Γ₁] [Fintype B₁] [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {m₁:ℕ}
    (A:GlobalPrimaryObservations Γ₁ B₁ Θ n M m₁) (key:Γ₁) (b:B₁)
    (μ₁:Measure Θ) [IsFiniteMeasure μ₁] (base:GlobalSamplingPrimary Θ n M)
    (α:M→ℝ) (smooth:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (gain jac:ℝ) (gn:0≤gain)
    (same:A.primary key=(materialAmplitudePrimary base α smooth).reweight (fun _=>gain))
    (e:OpenPartialHomeomorph M Model) (emax:e∈maximalAtlas IM ∞ M) (foot:tsupport α⊆e.source)
    (material:Θ→Model→Model→Model→ℝ)
    (native:∀θ z u v,(A.primary key).chartMean e θ z u v=jac*material θ z u v)
    (u v:Model) :
    let ob:=A.chart b
    let transition:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
    let actual:=fun z:Model=>if ob.symm z∈e.source then jac*∫θ,
      material θ (transition z) (fderiv ℝ transition z u) (fderiv ℝ transition z v) ∂μ₁ else 0
    EqOn (fun z=>(A.continuum μ₁ key b z) u v) actual ob.target ∧
    ∀k:ℕ,EqOn (iteratedFDeriv ℝ k (fun z=>(A.continuum μ₁ key b z) u v))
      (iteratedFDeriv ℝ k actual) ob.target:=by
  classical
  intro ob transition actual
  have read:EqOn (fun z=>(A.continuum μ₁ key b z) u v) actual ob.target:=by
    intro z hz
    let obs:=A.family.atInput key b
    have tested:z∈obs.domain:=hz
    let forget:=continuousMultilinearCurryFin0 ℝ Model (ChartForm Model)
    have q:=forget.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (obs.jet_integrable μ₁ 0 (by omega) tested)
    have sumOk:Integrable (fun θ=>(A.primary key).chartMean ob θ z) μ₁:=by
      change Integrable (fun θ=>forget (forget.symm ((A.primary key).chartMean ob θ z))) μ₁ at q
      simpa only [LinearIsometryEquiv.apply_symm_apply] using q
    let ev:=bilinearEvaluation u v
    have slot:(A.continuum μ₁ key b z) u v=∫θ,(A.primary key).chartMean ob θ z u v ∂μ₁:=
      (ev.integral_comp_comm sumOk).symm
    dsimp only
    rw [slot]
    by_cases hit:ob.symm z∈e.source
    · change _=if ob.symm z∈e.source then _ else _
      rw [if_pos hit,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with θ
      let T:=physicalHermitianMeanTensor ((A.primary key).realPosition θ) ((A.primary key).imagPosition θ)
      exact (quarticPacketComponent_chart_transition e ob emax (A.maximal b) T.val z u v hz hit).trans
        (native θ (transition z) (fderiv ℝ transition z u) (fderiv ℝ transition z v))
    · change _=if ob.symm z∈e.source then _ else _
      rw [if_neg hit]
      have far:ob.symm z∉tsupport α:=fun h=>hit (foot h)
      have gone:α ∘ (ob.symm:Model→M)=ᶠ[𝓝 z] (0:Model→ℝ):=by
        have notSupport:∀ᶠ q in 𝓝 z,ob.symm q∉tsupport α:=
          (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
            ((isClosed_tsupport _).isOpen_compl.mem_nhds far)
        exact notSupport.mono fun q hq => by
          change α (ob.symm q) = 0
          exact image_eq_zero_of_notMem_tsupport hq
      have dz:fderiv ℝ (α ∘ (ob.symm:Model→M)) z=0:=by
        rw [gone.fderiv_eq (𝕜:=ℝ)] <;> simp
      have zero(θ:Θ):(A.primary key).chartMean ob θ z u v=0:=by
        rw [same,(materialAmplitudePrimary base α smooth).chartMean_reweight (fun _=>gain)
          (fun _=>gn) ob θ z]
        change gain*(materialAmplitudePrimary base α smooth).chartMean ob θ z u v=0
        rw [materialAmplitudePrimary_mean base α smooth ob (A.maximal b) θ hz]
        simp [image_eq_zero_of_notMem_tsupport far,dz]
      simp only [zero,integral_zero]
  exact ⟨read,fun k z hz=>((read.eventuallyEq_of_mem (ob.open_target.mem_nhds hz)).iteratedFDeriv ℝ k).eq_of_nhds⟩

/-- For the actual positive-width lattice slot, the Bochner continuum is
the integral of the original four Hermitian terms in an arbitrary observer,
including all jets of the chart transition. The equality applies to the
observation and angular nodes already chosen in the common quadrature. -/
theorem ReachedGaussianPartition.powered_lattice_observer_read
    {keys observers m₁:ℕ} (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h₀)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (c:Model)
    (inside:c∈(E₀.equation R i).domain) (mesh:{s:ℝ//0<s})
    (A:GlobalPrimaryObservations (Fin keys) (Fin observers) (R i.val).packet.commonBody n M m₁)
    (key:Fin keys) (b:Fin observers) (u v:Model) :
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h₀^x)
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    let jac:=(mesh.val/d)^n
    let gain:=jac*((R i.val).packet.density a:ℝ)*strength c
    let e:=site.chart (owner i.val)
    let ob:=A.chart b
    let changeChart:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
    let actual:=fun z:Model=>if ob.symm z∈e.source then jac*∫θ,
      reachedPositiveHermitianRead Q a unit strength α sm (fderiv ℝ changeChart z u) (fderiv ℝ changeChart z v)
        d (changeChart z) (d⁻¹ • (changeChart z-c)) θ ∂Q.law₀ else 0
    0≤strength c →
    A.primary key=(materialAmplitudePrimary ((Q.plan a).family d c) α sm).reweight (fun _=>gain) →
    EqOn (fun z=>(A.continuum Q.law₀ key b z) u v) actual ob.target ∧
      ∀k:ℕ,EqOn (iteratedFDeriv ℝ k (fun z=>(A.continuum Q.law₀ key b z) u v))
        (iteratedFDeriv ℝ k actual) ob.target:=by
  classical
  intro G ν Q unit d α sm strength jac gain e ob changeChart actual nonneg chosen
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have gn:0≤gain:=mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg mesh.property.le dd.le) n)
    ((R i.val).packet.density a).property) nonneg
  have chart:e∈maximalAtlas IM ∞ M:=original_mixed_chart_maximal (site:=site) (owner i.val)
  have foot:tsupport α⊆e.source:=by
    rw [show tsupport α=tsupport (E₀.part i : M→ℝ) from ((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  let stage₀:=E₀.sharedTargets R order C 0
  let row:=stage₀.coefficient R E₀ order 0 C i a
  have thick:c∈row.compactCenters:=interior_subset
    ((stage₀.thick R E₀ order 0 C i a) (subset_closure inside))
  have buf:(d,c)∈unit.buffer:=by
    change (d,c)∈(E₀.unitPacket R order i a).buffer
    rw [(E₀.unitPacket_cylinder R order i a).1]
    exact inside
  letI : CompactSpace (R i.val).packet.commonBody:=isCompact_iff_compactSpace.mp Q.compactAngle
  letI := Q.law₀_finite
  apply masked_lattice_observer_read A key b Q.law₀ ((Q.plan a).family d c) α sm gain jac gn
    chosen e chart foot (fun θ z u₀ v₀=>reachedPositiveHermitianRead Q a unit strength α sm u₀ v₀
      d z (d⁻¹ • (z-c)) θ) _ u v
  intro θ z u₀ v₀
  let base:=materialAmplitudePrimary ((Q.plan a).family d c) α sm
  have raw:=((stage₀.coefficient_original_parameters R E₀ order 0 C i a).1 θ c thick d).eq_of_nhds
  have wt:(unit.raw (θ.val,(d,c))).weight=1:=congrArg PolynomialMark.weight raw
  have mark:((Q.menu a).mark θ (d,c)).weight=1:=
    (congrArg PolynomialMark.weight (unit.marks (d,c) buf θ)).symm.trans wt
  have dens:unit.density (θ.val,(d,c))=((R i.val).packet.density a:ℝ):=by
    change (E₀.unitPacket R order i a).density _=_
    rw [(E₀.unitPacket_cylinder R order i a).2]
  have back:z-d•(d⁻¹ • (z-c))=c:=by rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul]; abel
  rw [chosen,base.chartMean_reweight (fun _=>gain) (fun _=>gn) e θ z]
  unfold reachedPositiveHermitianRead
  rw [back]
  dsimp only
  rw [mark,dens,mul_one,base.chartMean_reweight (fun _=>max 0 (strength c))
    (fun _=>le_max_left _ _) e θ z,max_eq_right nonneg]
  change gain*base.chartMean e θ z u₀ v₀=jac*(((R i.val).packet.density a:ℝ)*
    (strength c*base.chartMean e θ z u₀ v₀))
  dsimp only [gain]
  ring


/-- At a fixed material center the motional observation scale is the
square of the packet width. Rescaling the observation variable costs
exactly one inverse width per spatial derivative of the offset profile. -/
private theorem fixed_center_observer_jet (f:Model→ℝ) (c y:Model) (d:ℝ) (hd:0<d) (k:ℕ) :
    (d^2)^k*‖iteratedFDeriv ℝ k (fun z:Model=>f (d⁻¹ • (z-c))) (c+d•y)‖=
      d^k*‖iteratedFDeriv ℝ k f y‖ := by
  let g:=fun z:Model=>f (d⁻¹ • (z-c))
  have same:(fun t:Model=>g ((c+d•y)+d•t))=(fun t:Model=>f (y+(1:ℝ)•t)):=by
    funext t
    dsimp only [g]
    rw [show c+d•y+d•t-c=d•(y+t) by rw [smul_add]; abel,smul_smul,inv_mul_cancel₀ hd.ne',one_smul,one_smul]
  have a:=norm_material_dilated_jet g (c+d•y) ⟨d,hd⟩ k
  have b:=norm_material_dilated_jet f y ⟨1,one_pos⟩ k
  change ‖iteratedFDeriv ℝ k (fun t:Model=>g ((c+d•y)+d•t)) 0‖=_ at a
  rw [same] at a
  simp only [one_pow,one_mul] at b
  have scale:d^k*‖iteratedFDeriv ℝ k g (c+d•y)‖=‖iteratedFDeriv ℝ k f y‖:=a.symm.trans b
  change _*(‖iteratedFDeriv ℝ k g (c+d•y)‖)=_
  rw [pow_two,mul_pow,mul_assoc,scale]

private theorem fixed_parameter_offset_jet {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f:X×Model→ℝ) (reg:ContDiff ℝ ∞ f) (p:X) (y:Model) (k:ℕ) :
    ‖iteratedFDeriv ℝ k (fun t:Model=>f (p,t)) y‖≤‖iteratedFDeriv ℝ k f (p,y)‖ := by
  let L:=ContinuousLinearMap.inr ℝ X Model
  let g:=fun z:X×Model=>f ((p,(0:Model))+z)
  have sm:ContDiff ℝ ∞ g:=reg.comp (contDiff_const.add contDiff_id)
  have eqn:g ∘ L=(fun t:Model=>f (p,t)):=by funext t; simp [g,L]
  have tr:iteratedFDeriv ℝ k g (L y)=iteratedFDeriv ℝ k f (p,y):=by
    simpa [g,L] using iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=f) k (p,(0:Model)) (L y)
  have jet:=L.iteratedFDerivWithin_comp_right (sm.contDiffOn (s:=univ)) uniqueDiffOn_univ
    (by simpa only [preimage_univ] using (uniqueDiffOn_univ:UniqueDiffOn ℝ (univ:Set Model)))
    (mem_univ (L y)) (i:=k) (by simp)
  simp only [preimage_univ,iteratedFDerivWithin_univ,eqn,tr] at jet
  rw [jet]
  apply ((iteratedFDeriv ℝ k f (p,y)).norm_compContinuousLinearMap_le (fun _:Fin k=>L)).trans
  have normL:‖L‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t=>by simp [L])
  have prodL:(∏_i:Fin k,‖L‖)≤1:=by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using pow_le_one₀ (norm_nonneg L) normL
  simpa only [mul_one] using mul_le_mul_of_nonneg_left prodL (norm_nonneg (iteratedFDeriv ℝ k f (p,y)))

/-- Every observer derivative at fixed center is a derivative in the offset
of the original normalized Gaussian. The same early parameter body pays
arbitrarily many such derivatives from the Gaussian value and damping
alone. The displayed estimate is at the true scale d squared. -/
theorem fixed_center_gaussian_observer_price {X:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (rate value:ℝ) (positive:0<rate)
    (cut:A.cutoff=(groundParameterMenu n rate value positive).cutoff)
    (coords:A.coordinate=(groundParameterMenu n rate value positive).coordinate)
    (levels:A.grade=(groundParameterMenu n rate value positive).grade)
    (powers:A.powers=(groundParameterMenu n rate value positive).powers)
    (ν:ℝ) (hν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (N:ℕ)
    (a:X) (gain:ℝ) (hg:0<gain) (hw:|(A.mark a).width|≤1) (weight:|(A.mark a).weight|≤gain)
    (params:‖((A.mark a).frequency,((A.mark a).damping,((A.mark a).chirp,
      ((A.mark a).realCoeff 0,(A.mark a).imagCoeff 0))))‖≤value)
    (floor:∀u:Model,rate*‖u‖^2≤(A.mark a).damping u u)
    (d:ℝ) (hd:d∈Ioc (0:ℝ) 1) (c y:Model) (k:ℕ) (hk:k≤N) :
    let F:=fun z:Model=>cutTranslatedPacketSlot A slot (d^ν) (a,d⁻¹ • (z-c))
    (d^2)^k*‖iteratedFDeriv ℝ k F (c+d•y)‖≤d^k*
      (2*gain*groundParameterPrice rate value positive ν hν test slot N 0*
        Real.exp (-(rate/2)*‖y‖^2)) := by
  intro F
  let menu:=groundParameterMenu n rate value positive
  let p:=normalizedGroundParameter gain (A.mark a)
  let uncut:=translatedPacketSlot menu slot
  let field:=cutTranslatedPacketSlot menu slot (d^ν)
  have su:ContDiff ℝ ∞ uncut:=by
    rw [show uncut=cutTranslatedPacketSlot menu slot 0 from (cut_slot_at_zero menu test slot).symm]
    exact cutTranslatedPacketSlot_regular menu test slot 0
  have sc:ContDiff ℝ ∞ field:=cutTranslatedPacketSlot_regular menu test slot _
  have member:p∈menu.parameters:=normalizedGroundParameter_mem gain rate value (A.mark a) hg hw weight params floor
  have bought:=(ground_parameter_slot_prices rate value positive ν hν test slot N 0).choose_spec.2
    p member y k hk
  let B:=groundParameterPrice rate value positive ν hν test slot N 0*Real.exp (-(rate/2)*‖y‖^2)
  have full:‖iteratedFDeriv ℝ k uncut (p,y)‖≤B:=bought.1
  have diff:‖iteratedFDeriv ℝ k (field-uncut) (p,y)‖≤B:=by
    simpa only [field,uncut,B,menu,groundParameterPrice,pow_zero,one_mul] using bought.2 d hd
  rw [iteratedFDeriv_sub_apply (sc.contDiffAt.of_le (by simp)) (su.contDiffAt.of_le (by simp))] at diff
  have cf:‖iteratedFDeriv ℝ k field (p,y)‖≤B+B:=by
    let U₀:=iteratedFDeriv ℝ k uncut (p,y)
    let V₀:=iteratedFDeriv ℝ k field (p,y)
    calc
      ‖V₀‖=‖(V₀-U₀)+U₀‖:=by rw [sub_add_cancel]
      _≤‖V₀-U₀‖+‖U₀‖:=norm_add_le _ _
      _≤_:=add_le_add diff full
  have slicebd:‖iteratedFDeriv ℝ k (fun t:Model=>field (p,t)) y‖≤B+B:=
    (fixed_parameter_offset_jet field sc p y k).trans cf
  let f:=fun t:Model=>cutTranslatedPacketSlot A slot (d^ν) (a,t)
  have identity:f=fun t:Model=>gain • field (p,t):=by
    funext t
    exact ground_parameter_cut_slot A rate value positive gain hg cut coords levels powers test slot (d^ν) a t
  have smoothSlice:ContDiff ℝ ∞ (fun t:Model=>field (p,t)):=sc.comp (contDiff_const.prodMk contDiff_id)
  have priced:‖iteratedFDeriv ℝ k f y‖≤gain*(B+B):=by
    rw [identity,iteratedFDeriv_const_smul_apply' (smoothSlice.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_eq_abs,abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left slicebd hg.le
  change (d^2)^k*‖iteratedFDeriv ℝ k (fun z:Model=>f (d⁻¹ • (z-c))) (c+d•y)‖≤_
  rw [fixed_center_observer_jet f c y d hd.1 k]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd.1.le k)
  exact priced.trans_eq (by dsimp [B];ring)

abbrev FrozenGaussianTuple (n:ℕ) :=
  StrongDual ℝ (CriticalEmbedding.E n) × (ChartForm (CriticalEmbedding.E n) ×
    (ChartForm (CriticalEmbedding.E n) × (CriticalEmbedding.E (criticalDim n) ×
      CriticalEmbedding.E (criticalDim n))))

/-- Width and material density are fixed at this site. Frequency, both
quadratic forms, both ground vectors and the observation offset still
enter the nonlinear Gaussian together. -/
def groundFixedWidthSlot (rate value:ℝ) (positive:0<rate)
    (slot:(Model×Model)⊕Option Model) (radius width density gain:ℝ)
    (p:FrozenGaussianTuple n×Model) : ℝ :=
  gain*cutTranslatedPacketSlot (groundParameterMenu n rate value positive) slot radius
    (((width,density/gain),p.1),p.2)

theorem groundFixedWidthSlot_prices (rate value:ℝ) (positive:0<rate)
    (ν:ℝ) (hν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model)
    (J:ℕ) (d:ℝ) (hd:d∈Ioc (0:ℝ) 1) (density gain:ℝ) (gp:0<gain) :
    let menu:=groundParameterMenu n rate value positive
    let slotRead:=groundFixedWidthSlot rate value positive slot (d^ν) d density gain
    let price:=2*gain*groundParameterPrice rate value positive ν hν test slot J 0
    ContDiff ℝ ∞ slotRead ∧ 0<price ∧
    ∀G:FrozenGaussianTuple n,((d,density/gain),G)∈menu.parameters →
    ∀Y:Model,∀j≤J,‖iteratedFDeriv ℝ j slotRead (G,Y)‖≤price*Real.exp (-(rate/2)*‖Y‖^2) := by
  intro menu slotRead price
  let add:GroundParameterSpace n×Model:=(((d,density/gain),0),0)
  let L:(FrozenGaussianTuple n×Model)→L[ℝ](GroundParameterSpace n×Model):=
    ((ContinuousLinearMap.inr ℝ (ℝ×ℝ) (FrozenGaussianTuple n)).comp
      (ContinuousLinearMap.fst ℝ _ Model)).prod (ContinuousLinearMap.snd ℝ _ Model)
  let cut:=cutTranslatedPacketSlot menu slot (d^ν)
  let uncut:=translatedPacketSlot menu slot
  have cs:ContDiff ℝ ∞ cut:=cutTranslatedPacketSlot_regular menu test slot _
  have us:ContDiff ℝ ∞ uncut:=by
    rw [show uncut=cutTranslatedPacketSlot menu slot 0 from (cut_slot_at_zero menu test slot).symm]
    exact cutTranslatedPacketSlot_regular menu test slot _
  have embed(p:FrozenGaussianTuple n×Model):add+L p=(((d,density/gain),p.1),p.2):=by simp [add,L]
  have nL:‖L‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    change max (max ‖(0:ℝ×ℝ)‖ ‖p.1‖) ‖p.2‖≤1*max ‖p.1‖ ‖p.2‖
    simp)
  have identity:slotRead=fun p:FrozenGaussianTuple n×Model=>gain • cut (add+L p):=by
    funext p;rw [embed];rfl
  have js:ContDiff ℝ ∞ (fun p:FrozenGaussianTuple n×Model=>cut (add+L p)):=
    cs.comp (contDiff_const.add L.contDiff)
  have early:0<groundParameterPrice rate value positive ν hν test slot J 0:=
    (ground_parameter_slot_prices rate value positive ν hν test slot J 0).choose_spec.1
  refine ⟨by rw [identity];exact js.const_smul _,mul_pos (mul_pos (by norm_num) gp) early,?_⟩
  intro G hG Y j hj
  let p:FrozenGaussianTuple n×Model:=(G,Y)
  let B:=groundParameterPrice rate value positive ν hν test slot J 0*Real.exp (-(rate/2)*‖Y‖^2)
  have prices:=(ground_parameter_slot_prices rate value positive ν hν test slot J 0).choose_spec.2
    _ hG Y j hj
  have unc:‖iteratedFDeriv ℝ j uncut (add+L p)‖≤B:=by simpa only [embed,uncut,B,menu,groundParameterPrice,p] using prices.1
  have diff:‖iteratedFDeriv ℝ j (cut-uncut) (add+L p)‖≤B:=by
    rw [embed];simpa only [cut,uncut,B,menu,groundParameterPrice,p,pow_zero,one_mul] using prices.2 d hd
  rw [iteratedFDeriv_sub_apply (cs.contDiffAt.of_le (by simp)) (us.contDiffAt.of_le (by simp))] at diff
  have both:‖iteratedFDeriv ℝ j cut (add+L p)‖≤B+B:=by
    calc
      _=‖(iteratedFDeriv ℝ j cut (add+L p)-iteratedFDeriv ℝ j uncut (add+L p))+
          iteratedFDeriv ℝ j uncut (add+L p)‖:=by rw [sub_add_cancel]
      _≤_:= (norm_add_le _ _).trans (add_le_add diff unc)
  have slice:=material_affine_slice_jet cut cs add L p j
  rw [identity,iteratedFDeriv_const_smul_apply' (js.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos gp,slice]
  apply (mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ j cut (add+L p)).norm_compContinuousLinearMap_le
    (fun _:Fin j=>L)) gp.le).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)).trans both) gp.le).trans_eq
  dsimp only [price,B];ring

theorem fixed_center_observer_jet_eq (f:Model→ℝ) (regular:ContDiff ℝ ∞ f)
    (c Y:Model) (d:ℝ) (positive:0<d) (m:ℕ) :
    iteratedFDeriv ℝ m (fun q:Model=>f (d⁻¹ • (q-c))) (c+d • Y)=
      (d⁻¹)^m • iteratedFDeriv ℝ m f Y := by
  let L:=d⁻¹ • ContinuousLinearMap.id ℝ Model
  let offset:=-(d⁻¹ • c)
  have mk(q:Model):offset+L q=d⁻¹ • (q-c):=by
    change -(d⁻¹ • c)+d⁻¹ • q=_
    rw [smul_sub];abel
  have point:offset+L (c+d • Y)=Y:=by
    rw [mk,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ positive.ne',one_smul]
  have eqn:=material_affine_slice_jet f regular offset L (c+d • Y) m
  rw [point] at eqn
  simp only [mk] at eqn
  rw [eqn]
  apply ContinuousMultilinearMap.ext
  intro args
  change (iteratedFDeriv ℝ m f Y) (fun j=>d⁻¹ • args j)=(d⁻¹)^m • (iteratedFDeriv ℝ m f Y) args
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ m f Y).map_smul_univ (fun _:Fin m=>d⁻¹) args

/-- Cubature of one of the four actual Hermitian slots uses a single
rule at the fixed spatial site. Its derivatives may run over the
whole observer space. The spatial price keeps the original Gaussian
tail, including for observation points far from the center. -/
theorem ReachedGaussianPartition.unit_fixed_moment_slot
    (order:ℕ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius rate value)
    (body:∀θ:nativeMomentBody (R i.val).packet.arity,θ.val∈(R i.val).packet.commonBody)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:E₀.admitsBand R order par x h i a) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (degree slots m:ℕ) (cost coord:ℝ)
    (paid:(R i.val).packet.FrozenMomentResponses degree m cost coord)
    (rule:NativeFixedMomentPacket (R i.val).packet.arity degree slots) :
    let P:=(R i.val).packet
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let actual:=originalPositionMenu Q a unit
    let d:=Real.sqrt (h^x)
    let J:=degree+1+m
    let gain:=max 1 (P.density a:ℝ)
    let profile:=2*gain*groundParameterPrice rate value positive ν (physical_band_radius par band).1 test slot J 0
    let fee:=(nativeMomentHaar P.arity).real univ*
      (2*(m.factorial:ℝ)*((J.factorial:ℝ)*profile*(max 1 cost)^J*coord^J)*
        coord^(degree+1)/(degree.factorial:ℝ))
    ∀c∈(E₀.equation R i).domain,∀Y:Model,
      let jets:=fun θ:nativeMomentBody P.arity=>iteratedFDeriv ℝ m
        (fun z:Model=>cutTranslatedPacketSlot actual slot (h^par.β) ((θ.val,(d,c)),d⁻¹ • (z-c))) (c+d • Y)
      (h^x)^m*‖rule.atoms.read jets-∫θ,jets θ ∂(nativeMomentHaar P.arity)‖≤
        d^m*(fee*P.samplingRadius^(degree+1)*Real.exp (-(rate/2)*‖Y‖^2)) := by
  classical
  intro P G ν Q unit actual d J gain profile fee c hc Y jets
  let density:ℝ:=P.density a
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have legal:d∈Ioc (0:ℝ) 1:=⟨dd,admitted.1⟩
  have window:c∈P.window:=(R i.val).subset hc
  let response:=groundFixedWidthSlot rate value positive slot (d^ν) d density gain
  obtain ⟨smooth,pricePos,charged⟩:=groundFixedWidthSlot_prices rate value positive
    ν (physical_band_radius par band).1 test slot J d legal density gain gp
  let tail:=Real.exp (-(rate/2)*‖Y‖^2)
  have densityBound:|density|≤gain:=by dsimp only [density]; rw [abs_of_nonneg (P.density a).property]; exact le_max_right _ _
  have price (θ:nativeMomentBody P.arity) (t:ℝ) (ht:t∈Icc (0:ℝ) P.samplingRadius) (k:ℕ) (hk:k≤J):
      let mark:=P.sheetPolynomial a 1 (c,(P.original a).offset c+t • θ.val a) d
      ‖iteratedFDeriv ℝ k response ((mark.frequency,(mark.damping,(mark.chirp,
        (mark.realCoeff 0,mark.imagCoeff 0)))),Y)‖≤profile*tail:=by
    intro mark
    obtain ⟨floor,size⟩:=early c window a t ht ⟨θ.val a,body θ a (mem_univ a)⟩ d
    let marked:PolynomialMark (Fin 1) n (criticalDim n):={mark with weight:=density}
    have member:=normalizedGroundParameter_mem gain rate value marked gp
      (by change |d|≤1;rw [abs_of_pos dd];exact legal.2) densityBound size floor
    exact charged _ member Y k hk
  let marked:=fun θ:nativeMomentBody P.arity=>P.sheetPolynomial a 1
    (c,(P.original a).offset c+P.samplingRadius • θ.val a) d
  let offsetJets:=fun θ:nativeMomentBody P.arity=>
    let g:=marked θ
    iteratedFDeriv ℝ m (fun u:Model=>response ((g.frequency,(g.damping,(g.chirp,
      (g.realCoeff 0,g.imagCoeff 0)))),u)) Y
  have cubature:=paid a c window d slots rule response smooth Y (profile*tail)
    (mul_nonneg pricePos.le (Real.exp_pos _).le) price
  change ‖rule.atoms.read offsetJets-∫θ,offsetJets θ ∂(nativeMomentHaar P.arity)‖≤_ at cubature
  have step:=E₀.sharedTargets R order 0 0
  let row:=step.coefficient R E₀ order 0 0 i a
  have thick:c∈row.compactCenters:=interior_subset ((step.thick R E₀ order 0 0 i a) (subset_closure hc))
  have rad:d^ν=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have equal (θ:nativeMomentBody P.arity) :
      (fun u:Model=>cutTranslatedPacketSlot actual slot (h^par.β) ((θ.val,(d,c)),u)) =
        fun u:Model=>let g:=marked θ
          response ((g.frequency,(g.damping,(g.chirp,(g.realCoeff 0,g.imagCoeff 0)))),u) := by
    let p:=(θ.val,(d,c))
    let name:=actual.mark p
    have raw:=((step.coefficient_original_parameters R E₀ order 0 0 i a).1 ⟨θ.val,body θ⟩ c thick d).eq_of_nhds
    have wid:name.width=d:=congrArg PolynomialMark.width raw
    have wt₀:(unit.raw p).weight=1:=congrArg PolynomialMark.weight raw
    have wt:name.weight=density:=by
      change (E₀.unitPacket R order i a).density p*(unit.raw p).weight=density
      rw [(E₀.unitPacket_cylinder R order i a).2,wt₀,mul_one]
    have tuple:(name.frequency,(name.damping,(name.chirp,(name.realCoeff (0:Fin 1),name.imagCoeff (0:Fin 1)))))=
        ((marked θ).frequency,((marked θ).damping,((marked θ).chirp,
          ((marked θ).realCoeff 0,(marked θ).imagCoeff 0)))):=by
      change ((unit.raw p).frequency,((unit.raw p).damping,((unit.raw p).chirp,
        ((unit.raw p).realCoeff (0:Fin 1),(unit.raw p).imagCoeff (0:Fin 1))))) = _
      exact congrArg (fun g:PolynomialMark (Fin 1) n (criticalDim n)=>
        (g.frequency,(g.damping,(g.chirp,(g.realCoeff 0,g.imagCoeff 0))))) raw
    have parEq:normalizedGroundParameter gain name=
        ((d,density/gain),((marked θ).frequency,((marked θ).damping,((marked θ).chirp,
          ((marked θ).realCoeff 0,(marked θ).imagCoeff 0))))) :=by
      change ((name.width,name.weight/gain),_)=_;rw [wid,wt,tuple]
    funext u
    rw [←rad,ground_parameter_cut_slot actual rate value positive gain gp cut rfl rfl rfl
      test slot (d^ν) p u,parEq]
    rfl
  have move (θ:nativeMomentBody P.arity):jets θ=(d⁻¹)^m • offsetJets θ:=by
    let f:=fun u:Model=>cutTranslatedPacketSlot actual slot (h^par.β) ((θ.val,(d,c)),u)
    have regular:ContDiff ℝ ∞ f:=(cutTranslatedPacketSlot_regular actual test slot _).comp
      (contDiff_const.prodMk contDiff_id)
    change iteratedFDeriv ℝ m (fun z:Model=>f (d⁻¹ • (z-c))) (c+d • Y)=_
    rw [fixed_center_observer_jet_eq f regular c Y d dd m,show f=_ from equal θ]
  have moveAll:rule.atoms.read jets-∫θ,jets θ ∂(nativeMomentHaar P.arity)=
      (d⁻¹)^m • (rule.atoms.read offsetJets-∫θ,offsetJets θ ∂(nativeMomentHaar P.arity)):=by
    rw [smul_sub]
    congr 1
    · rw [funext move]
      exact rule.atoms.read_smul ((d⁻¹)^m) offsetJets
    · simp only [move,integral_smul]
  have square:d^2=h^x:=Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  rw [moveAll,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr dd.le) _),
    ←mul_assoc,←square,←mul_pow,show d^2*d⁻¹=d from by field_simp [dd.ne'] <;> ring]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg dd.le _)
  exact cubature.trans_eq (by dsimp only [fee];ring)

/-- The four fixed-center slots of the elected physical pair use only
the value of the original unit-sheet density. No width, angular, or
center derivative of this density or its Gaussian parameters is
needed, for any observer order. -/
theorem ReachedGaussianPartition.unit_powered_offset_price
    (order:ℕ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:E₀.admitsBand R order par x h i a) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (N:ℕ) :
    let P:=(R i.val).packet
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let menu:=originalPositionMenu Q a unit
    let d:=Real.sqrt (h^x)
    ∀c∈(E₀.equation R i).domain,∀θ:P.commonBody,∀y:Model,∀k≤N,
      let F:=fun z:Model=>cutTranslatedPacketSlot menu slot (h^par.β) ((θ.val,(d,c)),d⁻¹ • (z-c))
      d^k*‖iteratedFDeriv ℝ k F (c+d•y)‖≤
        2*max 1 (P.density a:ℝ)*groundParameterPrice rate value positive ν
          (physical_band_radius par band).1 test slot N 0 * Real.exp (-(rate/2)*‖y‖^2) := by
  classical
  intro P G ν Q unit menu d c hc θ y k hk F
  let stage₀:=E₀.sharedTargets R order 0 0
  let row:=stage₀.coefficient R E₀ order 0 0 i a
  let p:=(θ.val,(d,c))
  let gain:=max 1 (P.density a:ℝ)
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have legal:d∈Ioc (0:ℝ) 1:=⟨dd,admitted.1⟩
  have thick:c∈row.compactCenters:=interior_subset ((stage₀.thick R E₀ order 0 0 i a) (subset_closure hc))
  have values:=stage₀.coefficient_original_parameters R E₀ order 0 0 i a
  have raw:=(values.1 θ c thick d).eq_of_nhds
  have price:=values.2 rate value early θ c thick d
  have wid:(menu.mark p).width=d:=congrArg PolynomialMark.width raw
  have wt:(unit.raw p).weight=1:=congrArg PolynomialMark.weight raw
  have size:|(menu.mark p).weight|≤gain:=by
    change |(E₀.unitPacket R order i a).density p*(unit.raw p).weight|≤_
    rw [(E₀.unitPacket_cylinder R order i a).2,wt,mul_one]
    dsimp only
    rw [abs_of_nonneg ((R i.val).packet.density a).property]
    exact le_max_right _ _
  have rad:d^ν=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have bound:=fixed_center_gaussian_observer_price menu rate value positive cut rfl rfl rfl
    ν (physical_band_radius par band).1 test slot N p gain gp (by rw [wid,abs_of_pos dd];exact legal.2)
    size (price.2 (0:Fin 1)) price.1 d legal c y k hk
  dsimp only at bound
  rw [rad,pow_two,mul_pow,mul_assoc] at bound
  exact le_of_mul_le_mul_left bound (pow_pos dd k)

/-- Full original Hermitian reading with the center held fixed. Observer
derivatives at the physical scale acquire a power of the packet width in
every order. The cost of each of the four amplitude terms comes from the
chosen physical bumps, including the two differentiated masks. -/
theorem ReachedGaussianPartition.fixed_center_positive_hermitian_price
    (order p:ℕ) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:E₀.admitsBand R order par x h i a) (test:Fin n) (u v:Model)
    (N:ℕ) (w:{t:ℝ//0<t}) (within:Real.sqrt (h^x)≤(w:ℝ))
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h^x)
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    let ampFee:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let maskFee:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*ampFee*ampFee)
    let price:=(∑s:Fin 4,2^N*maskFee*(2*max 1 (P.density a:ℝ)*
      groundParameterPrice rate value positive ν (physical_band_radius par band).1 test (maskedMomentSlot u v s) N 0))
    ∀ c∈(E₀.equation R i).domain,∀θ:P.commonBody,∀y:Model,c+d•y∈(E₀.equation R i).domain→
      let F:=fun z:Model=>reachedPositiveHermitianRead Q a unit strength α sm u v d z (d⁻¹ • (z-c)) θ
      ∀ k≤N,(h^x)^k*‖iteratedFDeriv ℝ k F (c+d•y)‖≤d^k*
        (max 0 (strength c)*price*Real.exp (-(rate/2)*‖y‖^2)) := by
  classical
  intro G P ν Q unit d α sm strength ampFee maskFee price c hc θ y zIn F
  let e:=site.chart (owner i.val)
  let z:=c+d•y
  let v₀:{s:ℝ//0<s}:=⟨d,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
  have dd:0<d:=v₀.property
  have one:d≤1:=admitted.1
  let scalar:=max 0 (strength c)
  let α₀:=materialChartPart e α
  let mul₀:=fun s:Fin 4=>scaledMaskedMultiplier α₀ (w:ℝ) u v s
  let menu:=originalPositionMenu Q a unit
  let prof:=fun (s:Fin 4) (q:Model)=>cutTranslatedPacketSlot menu (maskedMomentSlot u v s)
    (h^par.β) ((θ.val,(d,c)),d⁻¹ • (q-c))
  let pref:=fun s:Fin 4=>d^(maskedMomentDegree s-maskedCutDerivativeCount s)*
    (d/(w:ℝ))^(maskedCutDerivativeCount s)
  let term:=fun (s:Fin 4) (q:Model)=>pref s • (mul₀ s q • prof s q)
  let expY:=Real.exp (-(rate/2)*‖y‖^2)
  let val:=fun s:Fin 4=>2*max 1 (P.density a:ℝ)*groundParameterPrice rate value positive ν
    (physical_band_radius par band).1 test (maskedMomentSlot u v s) N 0
  have prefNN(s):0≤pref s:=mul_nonneg (pow_nonneg dd.le _) (pow_nonneg (div_nonneg dd.le w.property.le) _)
  have prefOne(s):pref s≤1:=mul_le_one₀ (pow_le_one₀ dd.le one)
    (pow_nonneg (div_nonneg dd.le w.property.le) _) (pow_le_one₀ (div_nonneg dd.le w.property.le)
      ((div_le_one w.property).mpr within))
  have scalarNN:0≤scalar:=le_max_left _ _
  have factor(s):pref s*(w:ℝ)^(maskedCutDerivativeCount s)=d^(maskedMomentDegree s):=by
    have cnt:maskedCutDerivativeCount s≤maskedMomentDegree s:=by fin_cases s <;> decide
    dsimp only [pref]
    rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne'),←pow_add,Nat.sub_add_cancel cnt]
  have posScale:Q.radius a d=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have center (q:Model):q-d•(d⁻¹ • (q-c))=c:=by
    rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul]
    abel
  have epos:z∈e.target:=(E₀.equation R i).inside zIn
  have same:F=ᶠ[𝓝 z] fun q => scalar • ∑s:Fin 4,term s q:=by
    filter_upwards [e.open_target.mem_nhds epos] with q hq
    have hd:d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨dd,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    have buf:(d,c)∈unit.buffer:=by
      change (d,c)∈(E₀.unitPacket R order i a).buffer
      rw [(E₀.unitPacket_cylinder R order i a).1]
      exact hc
    have exactRows:=materialPlanHermitianRead_slots Q a unit α sm test u v hd q (d⁻¹ • (q-c))
      hq (fun _=>by rw [center];exact buf) θ
    dsimp only at exactRows
    rw [posScale,center] at exactRows
    change reachedPositiveHermitianRead Q a unit strength α sm u v d q (d⁻¹ • (q-c)) θ=scalar*_
    rw [reachedPositiveHermitianRead_scale,center,exactRows]
    apply congrArg (scalar*·)
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [term,mul₀,scaledMaskedMultiplier,prof,smul_eq_mul]
    rw [←factor s]
    ring
  have maskAll:=E₀.selected_mask_prices R i w v₀ bumps within siteSmall u v N
  have asmooth:ContDiff ℝ ∞ α₀:=((E₀.amplitude_data R).2.2.1 i).1
  have ms(s):ContDiff ℝ ∞ (mul₀ s):=contDiff_const.mul (maskedMultiplier_smooth α₀ asmooth u v s)
  have gs(s):ContDiff ℝ ∞ (prof s):=(cutTranslatedPacketSlot_regular menu test _ _).comp
    (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul _))
  have ts(s):ContDiff ℝ ∞ (term s):=((ms s).smul (gs s)).const_smul _
  have sumReg:ContDiff ℝ ∞ (fun q=>∑s:Fin 4,term s q):=ContDiff.sum (fun s _=>ts s)
  have single(s):WeightedJetBound N v₀ ({z}:Set Model) (term s) (2^N*maskFee*(val s*expY)):=by
    have raw:=E₀.unit_powered_offset_price R order i a cut rate value positive early par band hp
      admitted test (maskedMomentSlot u v s) N c hc θ y
    have gh:WeightedJetBound N v₀ ({z}:Set Model) (prof s) (val s*expY):=by
      refine ⟨(mul_nonneg (pow_nonneg dd.le 0) (norm_nonneg _)).trans (raw 0 (Nat.zero_le _)),?_⟩
      intro k hk t ht
      have eq:t=z:=Set.mem_singleton_iff.mp ht
      subst t
      exact raw k hk
    have mh:WeightedJetBound N v₀ ({z}:Set Model) (mul₀ s) maskFee:=
      ⟨(maskAll s).1,fun k hk t ht=>(maskAll s).2 k hk t (by
        rw [Set.mem_singleton_iff.mp ht];exact zIn)⟩
    have both:=weighted_jet_scalar_product (mul₀ s) (prof s) isOpen_univ (ms s).contDiffOn
      (gs s).contDiffOn (subset_univ ({z}:Set Model)) v₀ N mh gh
    have scaled:=weighted_jet_fixed_scalar (fun t=>mul₀ s t • prof s t) isOpen_univ
      ((ms s).smul (gs s)).contDiffOn (subset_univ ({z}:Set Model)) v₀ N both (pref s)
    have upper:|pref s| *(2^N*maskFee*(val s*expY))≤2^N*maskFee*(val s*expY):=by
      rw [abs_of_nonneg (prefNN s)]
      exact mul_le_of_le_one_left both.1 (prefOne s)
    exact ⟨scaled.1.trans upper,fun k hk t ht=>(scaled.2 k hk t ht).trans upper⟩
  intro k hk
  have sumEstimate:d^k*‖iteratedFDeriv ℝ k (fun q=>∑s:Fin 4,term s q) z‖≤price*expY:=by
    rw [iteratedFDeriv_fun_sum_apply (fun s _=>(ts s).contDiffAt.of_le (by simp))]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg dd.le k)).trans
    rw [Finset.mul_sum]
    change _≤(∑s:Fin 4,2^N*maskFee*val s)*expY
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _=>((single s).2 k hk z (Set.mem_singleton z)).trans_eq (by ring)
  have intensity:0≤h^x:=Real.rpow_nonneg hp.le _
  have native:h^x=d^2:=(Real.sq_sqrt intensity).symm
  rw [native,pow_two,mul_pow,mul_assoc,(same.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' (sumReg.contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs,abs_of_nonneg scalarNN]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg dd.le k)
  calc
    _=scalar*(d^k*‖iteratedFDeriv ℝ k (fun q=>∑s:Fin 4,term s q) z‖):=by ring
    _≤scalar*(price*expY):=mul_le_mul_of_nonneg_left sumEstimate scalarNN
    _=_:=by ring


theorem compact_fixed_parameter_regular_jet
    {A X T:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ₁:Measure T) [IsFiniteMeasure μ₁] (key:T→A) (continuousKey:Continuous key)
    (V:A×X→ℝ) (regular:ContDiff ℝ ∞ V) (k:ℕ) (z:X) :
    ContDiff ℝ k (fun x:X=>∫ c:T,V (key c,x) ∂μ₁) ∧
    iteratedFDeriv ℝ k (fun x:X=>∫ c:T,V (key c,x) ∂μ₁) z=
      ∫ c:T,iteratedFDeriv ℝ k (fun x:X=>V (key c,x)) z ∂μ₁ := by
  let L:=ContinuousLinearMap.inr ℝ A X
  have slice (c:A) (x:X) (j:ℕ):iteratedFDeriv ℝ j (fun y:X=>V (c,y)) x=
      (iteratedFDeriv ℝ j V (c,x)).compContinuousLinearMap (fun _=>L):=by
    have same (y:X):(c,(0:X))+L y=(c,y):=by simp [L]
    simpa only [same] using material_affine_slice_jet V regular (c,0) L x j
  let obs:NativeMeanObservation T X ℝ k:=
    { domain:=univ,openDomain:=isOpen_univ,window:=∅,compact:=isCompact_empty,inside:=empty_subset _
      field:=fun c x=>V (key c,x)
      regular:=fun c=>(regular.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      joint:=by
        intro j _
        let read : ContinuousMultilinearMap ℝ (fun _ : Fin j => A × X) ℝ →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin j => X) ℝ :=
          ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin j=>L)
        have sc:Continuous (fun w:X×T=>(key w.2,w.1)):=(continuousKey.comp continuous_snd).prodMk continuous_fst
        exact (read.continuous.comp ((regular.iteratedFDeriv_right (m:=∞) (i:=j) (by simp)).continuous.comp sc)).continuousOn.congr
          (fun w _=>slice _ _ _) }
  exact ⟨contDiffOn_univ.mp (obs.mean_regular μ₁),obs.mean_jet μ₁ k (Nat.le_succ k) (Set.mem_univ z)⟩

theorem compact_fixed_parameter_jet
    {A X T:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ₁:Measure T) [IsFiniteMeasure μ₁] (key:T→A) (continuousKey:Continuous key)
    (V:A×X→ℝ) (regular:ContDiff ℝ ∞ V) (k:ℕ) (z:X) :
    iteratedFDeriv ℝ k (fun x:X=>∫ c:T,V (key c,x) ∂μ₁) z=
      ∫ c:T,iteratedFDeriv ℝ k (fun x:X=>V (key c,x)) z ∂μ₁ :=
  (compact_fixed_parameter_regular_jet μ₁ key continuousKey V regular k z).2


/-- The two prices of a physical slot. The first is for its width
remainder, and the second for its lattice spacing. The sheet density
is a linear factor outside this pair. -/
def originalFrozenGridFees (n₁:ℕ) (J q k Ngrid:ℕ) (test:Fin n₁)
    (slot:(CriticalEmbedding.E n₁×CriticalEmbedding.E n₁)⊕Option (CriticalEmbedding.E n₁))
    (rate cap ν mass joint:ℝ) (positive:0<rate) (posν:0<ν) : ℝ×ℝ :=
  let N₀:=J+(q+1)
  let L:=max 1 joint
  let B:=(N₀.factorial:ℝ)*groundParameterPrice rate cap positive ν posν test slot N₀ (q+1)*L^N₀
  let T:=(1+mass)*B*(1+((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
  let fixed:=fun b:ℕ=>∑l:Fin (q+1),
    (frozen_gaussian_width_coefficient rate cap positive test slot l.val k b).choose*L^l.val
  let esc:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
  let M:=(exists_original_gaussian_grid_mass n₁ (rate/8) (by positivity)).choose
  let Q:=(exists_translated_lattice_quadrature_bound_banach.{0} n₁ Ngrid).choose
  ((T+mass*fixed 0*esc)*(M+∫y:CriticalEmbedding.E n₁,Real.exp (-(rate/8)*‖y‖^2)),
   Q*(∑l∈Finset.range (Ngrid+n₁+1+1),mass*fixed l)*∫y:CriticalEmbedding.E n₁,Real.exp (-(rate/4)*‖y‖^2))

theorem originalFrozenGridFees_positive (J q k Ngrid:ℕ) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (rate cap ν mass joint:ℝ) (positive:0<rate)
    (posν:0<ν) (hn:0≤mass) :
    0≤(originalFrozenGridFees n J q k Ngrid test slot rate cap ν mass joint positive posν).1 ∧
    0≤(originalFrozenGridFees n J q k Ngrid test slot rate cap ν mass joint positive posν).2 := by
  let L:=max 1 joint
  let sum:=fun b:ℕ=>∑l:Fin (q+1),
    (frozen_gaussian_width_coefficient rate cap positive test slot l.val k b).choose*L^l.val
  have nl:0≤L:=zero_le_one.trans (le_max_left _ _)
  have f (b:ℕ):0≤sum b:=Finset.sum_nonneg fun l _=>mul_nonneg
    (frozen_gaussian_width_coefficient rate cap positive test slot l.val k b).choose_spec.1.le (pow_nonneg nl _)
  have p:0≤groundParameterPrice rate cap positive ν posν test slot (J+(q+1)) (q+1):=
    (ground_parameter_slot_prices rate cap positive ν posν test slot (J+(q+1)) (q+1)).choose_spec.1.le
  have m:0<(exists_original_gaussian_grid_mass n (rate/8) (by positivity)).choose:=
    (exists_original_gaussian_grid_mass n (rate/8) (by positivity)).choose_spec.1
  have c:0<(exists_translated_lattice_quadrature_bound_banach.{0} n Ngrid).choose:=
    (exists_translated_lattice_quadrature_bound_banach.{0} n Ngrid).choose_spec.1
  have total:0≤∑j∈Finset.range (Ngrid+n+1+1),mass*sum j:=
    Finset.sum_nonneg fun j _=>mul_nonneg hn (f j)
  have i₄:0≤∫y:Model,Real.exp (-(rate/4)*‖y‖^2):=integral_nonneg fun _=>(Real.exp_pos _).le
  have i₈:0≤∫y:Model,Real.exp (-(rate/8)*‖y‖^2):=integral_nonneg fun _=>(Real.exp_pos _).le
  dsimp only [originalFrozenGridFees]
  change 0≤((_+mass*sum 0*_)*_) ∧ 0≤(_*(∑j∈Finset.range (Ngrid+n+1+1),mass*sum j)*_)
  have h:=f 0
  constructor <;> positivity

/-- The complete fixed-center field, restricted to the closed physical
site set before taking its center integral. -/
def frozenSourceGridError {Ω:Type*} [MeasurableSpace Ω] {Kθ:Set Ω}
    (μ:Measure ↥Kθ) (V:((Ω×(ℝ×Model))×Model)→ℝ) (K:Set Model) (compact:IsCompact K)
    (step:{s:ℝ//0<s}) (d:ℝ) (z:Model):ℝ :=
  let field:=fun c:Model=>∫θ:Kθ,V ((θ.val,(d,c)),siteOffset d z c) ∂μ
  ((step:ℝ)/d)^n*(∑m∈physicalLatticeSites K compact step,field (physicalLatticeSite (step:ℝ) m))-
    (d^n)⁻¹*(∫c in K,field c)

theorem frozenSourceGridError_jet {Ω:Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω} (μ:Measure ↥Kθ) [IsFiniteMeasure μ]
    (angle:IsCompact Kθ) (V:((Ω×(ℝ×Model))×Model)→ℝ) (regular:ContDiff ℝ ∞ V)
    (K:Set Model) (ck:IsCompact K) (step:{s:ℝ//0<s}) (d:ℝ) :
    ContDiff ℝ ∞ (frozenSourceGridError μ V K ck step d) ∧ ∀z:Model,∀k:ℕ,
      let field:=fun (c x:Model)=>∫θ:Kθ,V ((θ.val,(d,c)),siteOffset d x c) ∂μ
      let jet:=fun c:Model=>iteratedFDeriv ℝ k (field c) z
      iteratedFDeriv ℝ k (frozenSourceGridError μ V K ck step d) z=
        (((step:ℝ)/d)^n) • (∑m∈physicalLatticeSites K ck step,jet (physicalLatticeSite (step:ℝ) m))-
          (d^n)⁻¹ • ∫c in K,jet c := by
  classical
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp angle
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp ck
  let μc:Measure K:=Measure.comap Subtype.val volume
  letI:IsFiniteMeasure μc:=by
    constructor
    dsimp only [μc]
    rw [comap_subtype_coe_apply ck.measurableSet,Set.image_univ,Subtype.range_coe]
    exact ck.measure_lt_top
  let G:=fun t:Ω×(Model×Model)=>V ((t.1,(d,t.2.1)),siteOffset d t.2.2 t.2.1)
  have sg:ContDiff ℝ ∞ G:=regular.comp (by dsimp [siteOffset];fun_prop)
  let H := fun x : Model × Model => ∫ θ : Kθ, G (θ.val, x) ∂μ
  have sh : ContDiff ℝ ∞ H := compact_param_integral_smooth μ (Subtype.val : Kθ→Ω) continuous_subtype_val G sg
  let part:=fun c z:Model=>H (c,z)
  have each(c:Model):ContDiff ℝ ∞ (part c):=sh.comp (contDiff_const.prodMk contDiff_id)
  let total := fun x : Model => ∫ c : K, H (c.val, x) ∂μc
  have st : ContDiff ℝ ∞ total := compact_param_integral_smooth μc (Subtype.val : K→Model) continuous_subtype_val H sh
  let sites:=physicalLatticeSites K ck step
  let discrete:=fun z:Model=>∑m∈sites,part (physicalLatticeSite (step:ℝ) m) z
  have sd:ContDiff ℝ ∞ discrete:=ContDiff.sum fun m _=>each _
  have eqn:frozenSourceGridError μ V K ck step d=(fun z=>(((step:ℝ)/d)^n) • discrete z)-(fun z=>(d^n)⁻¹ • total z):=by
    funext z
    change _=_-((d^n)⁻¹*(∫c:K,H (c.val,z) ∂μc))
    dsimp only [μc]
    rw [integral_subtype_comap ck.measurableSet (fun c:Model=>H (c,z))];rfl
  rw [eqn]
  refine ⟨(sd.const_smul _).sub (st.const_smul _),?_⟩
  intro z k field jet
  rw [iteratedFDeriv_sub_apply ((sd.const_smul _).contDiffAt.of_le (by simp)) ((st.const_smul _).contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (sd.contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (st.contDiffAt.of_le (by simp))]
  change _ • iteratedFDeriv ℝ k (fun z=>∑m∈sites,part (physicalLatticeSite (step:ℝ) m) z) z-
    _ • iteratedFDeriv ℝ k (fun x:Model=>∫c:K,H (c.val,x) ∂μc) z=_
  rw [iteratedFDeriv_fun_sum_apply (fun m _=>(each _).contDiffAt.of_le (by simp)),
    compact_fixed_parameter_jet μc (Subtype.val : K→Model) continuous_subtype_val H sh]
  dsimp only [μc]
  rw [integral_subtype_comap ck.measurableSet (fun c:Model=>iteratedFDeriv ℝ k (part c) z)]

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
