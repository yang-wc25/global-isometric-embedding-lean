import CriticalEmbedding.Coefficients.NativeRegisteredAngularRadial
import CriticalEmbedding.Coefficients.NativeChargedWavelengthRegister

/-!
# Registered Visible Radial Moment Grids & Carrier From Paid Rows

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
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
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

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

section FixedSiteMomentPacket

variable (R₀:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (constMarkLaw H (owner xm)) (constMarkBody H (owner xm)) r xm)
    (E₁:ReachedGaussianPartition R₀)
variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (constRadialLaw H (owner xm)) (constRadialBody H (owner xm)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)

private theorem registered_single_raw_section {Key:Type*} [Fintype Key] [DecidableEq Key]
    (Θ:Key→Type*) [∀a,MeasurableSpace (Θ a)] (μ:∀a,Measure (Θ a)) [∀a,IsFiniteMeasure (μ a)]
    (U:∀a,Set (Θ a)) (opened:∀a,MeasurableSet (U a)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀a,(reserve:ℝ≥0∞)≤μ a (U a)) (a:Key) (B:Set (Θ a)) (meas:MeasurableSet B)
    (cost:ℝ≥0) (unrestricted:(μ a).real B≤cost):
    let law:=fun i=>samplingProbability ((μ i).comap (Subtype.val : U i→Θ i))
    (Measure.pi law).real {x|(x a).val∈B}≤(cost:ℝ)/reserve := by
  classical
  intro law
  let S:Finset Key:={a}
  letI singleton:Unique ↥S:=⟨⟨⟨a,Finset.mem_singleton_self a⟩⟩,fun i=>Subtype.ext
    (Finset.mem_singleton.mp i.property)⟩
  let allBad:=Function.eval a ⁻¹' B
  have hm:MeasurableSet allBad:=(measurable_pi_apply a) meas
  have bound:=actual_raw_strata_sections Θ μ U opened reserve rp floor S allBad hm cost
  have card:S.card=1:=Finset.card_singleton _
  rw [card,pow_one] at bound
  dsimp only at bound
  apply bound
  intro y
  let read:=MeasurableEquiv.piUnique (fun i:↥S=>Θ i.val)
  have pres:=measurePreserving_piUnique (fun i:↥S=>μ i.val)
  have same:{x:(i:↥S)→Θ i.val | (MeasurableEquiv.piEquivPiSubtypeProd Θ (·∈S)).symm
      (x,fun j=>(y j).val)∈allBad}=read ⁻¹' B:=by
    ext x
    simp [allBad,Function.eval,MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piEquivPiSubtypeProd,read,MeasurableEquiv.piUnique,Equiv.piUnique,S,singleton]
    rfl
  rw [same,measureReal_def,←Measure.map_apply pres.measurable meas,pres.map_eq]
  exact unrestricted

/-- The marginals needed by the local lemma come from the ordinary raw
sheet and two different surviving labels. All the other coordinates keep
their normalized moment-stratum laws. -/
theorem registered_quartic_test_prices {Key V I S₀:Type*} [Fintype Key] [DecidableEq Key]
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    (Θ:Key→Type*) [∀a,MeasurableSpace (Θ a)] (μ:∀a,Measure (Θ a)) [∀a,IsFiniteMeasure (μ a)]
    (U:∀a,Set (Θ a)) (opened:∀a,MeasurableSet (U a)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀a,(reserve:ℝ≥0∞)≤μ a (U a))
    (tensor:S₀≃ₗ[ℝ]SymmetricSquare V) (basis:QuarticStratumTest Key→I→StrongDual ℝ V)
    (rows:QuarticStratumTest Key→I→S₀) (ratio:∀a,Θ a→ℝ)
    (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ V)
    (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ord tol:ℝ) (zone:Key→Finset Key)
    (mf:∀e a,Measurable (freq e a))
    (single pair:ℝ≥0) (ordinary:∀a,(μ a).real (spectralFailure (ratio a) ord)≤single)
    (mixed:∀(s:Fin 4→Fin 3)(letters:Fin 4→Key), (some s,letters)∈registeredClusterTests zone →
      let e:QuarticStratumTest Key:=(some s,letters)
      let m:=quarticOccurrenceWord s letters
      let c:=fun i=>(m i:ℝ)*(fast e/wave i)
      ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ V,
        ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
          (shift+c a • freq e a x.1+c b • freq e b x.2)).det|≤tol}≤pair) :
    let law:=fun i=>samplingProbability ((μ i).comap (Subtype.val : U i→Θ i))
    let bad:=fun e:QuarticStratumTest Key=> (fun x:(i:Fin 4)→↥(U (e.2 i))=>fun i=>(x i).val) ⁻¹'
      registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ord tol e
        (fun a=>toMeasurable (μ a) (spectralFailure (ratio a) ord))
    (∀e,MeasurableSet (bad e)) ∧ ∀e∈registeredClusterTests zone,
      (Measure.pi law).real {x : (a : Key) → ↥(U a) | (fun i => x (e.2 i)) ∈ bad e} ≤ (single:ℝ)/reserve+(pair:ℝ)/(reserve:ℝ)^2 := by
  classical
  intro law bad
  have smooth(e:QuarticStratumTest Key):ContDiff ℝ ∞ (fun ξ=>(nativeRegisteredPencilMatrix
      tensor (basis e) (rows e) ξ).det):=registered_smooth_det tensor (basis e) (rows e)
  constructor
  · rintro ⟨tag,letters⟩
    cases tag with
    | none => exact (measurable_subtype_coe.comp (measurable_pi_apply 0)) (measurableSet_toMeasurable _ _)
    | some s =>
      let e:QuarticStratumTest Key:=(some s,letters)
      change MeasurableSet {v:(i:Fin 4)→↥(U (letters i)) | _ ∧ _}
      by_cases enough:2≤(quarticOccurrenceWord s letters).support.card
      · simp only [enough,true_and]
        apply measurableSet_le _ measurable_const
        exact continuous_abs.measurable.comp ((smooth e).continuous.measurable.comp (Finset.measurable_sum _ (fun i _=>
          ((mf (some s,letters) (letters i)).comp (measurable_subtype_coe.comp
            (measurable_pi_apply i : Measurable (fun v : (j : Fin 4) → ↥(U (letters j)) => v i)))).const_smul
            ((quarticOccurrenceSign (s i) : ℝ) * (fast (some s,letters) / wave (letters i))))))
      · simp [enough]
  · rintro ⟨tag,letters⟩ inside
    cases tag with
    | none =>
      have price:(μ (letters 0)).real (toMeasurable (μ (letters 0)) (spectralFailure (ratio (letters 0)) ord))≤single:=by
        simpa only [measureReal_def,measure_toMeasurable] using ordinary (letters 0)
      exact (registered_single_raw_section Θ μ U opened reserve rp floor (letters 0) _
        (measurableSet_toMeasurable _ _) single price).trans (le_add_of_nonneg_right
          (div_nonneg pair.property (sq_nonneg _)))
    | some s =>
      let e:QuarticStratumTest Key:=(some s,letters)
      let m:=quarticOccurrenceWord s letters
      let c:=fun i=>(m i:ℝ)*(fast e/wave i)
      obtain ⟨a,ha,b,hb,ne,price⟩:=mixed s letters inside
      have charged:=registered_pair_raw_section Θ μ U opened reserve rp floor tensor (basis e) (rows e)
        m c (freq e) (mf e) a b ha hb ne tol pair price
      have subset:{x:(i:Key)→↥(U i) | (fun l=>x (letters l))∈bad e} ⊆
          {x | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑l∈m.support,c l • freq e l (x l).val)).det|≤tol}:=by
        intro x hit
        exact ((registeredQuarticFailure_word Θ tensor basis rows ratio freq wave fast ord tol s letters
          (fun i=>(x i).val)).mp hit).2
      have finite (i:Key):IsFiniteMeasure ((μ i).comap (Subtype.val : U i→Θ i)):=by
        constructor
        rw [comap_subtype_coe_apply (opened i) _ univ]
        exact measure_lt_top _ _
      letI (i:Key):IsProbabilityMeasure (law i):=by
        letI:=finite i
        apply samplingProbability_univ
        rw [comap_subtype_coe_apply (opened i) _ univ]
        simpa using ((show (0:ℝ≥0∞)<reserve by exact_mod_cast rp).trans_le (floor i)).ne'
      exact (measureReal_mono subset).trans (charged.trans
        (le_add_of_nonneg_left (div_nonneg single.property reserve.property)))

/-- On the two registered spatial meshes a single choice of positive
moment rules meets every ordinary test and every local mixed signed
word. The inputs concerning probability are estimates on one original
sheet or on an original pair with a fixed interference covector. -/
private theorem ReachedGaussianPartition.registered_radial_moment_subzones [DecidableEq L] {I:Type*}
    [Fintype I] [DecidableEq I] (w:ℝ) (bumps:Eᵣ.PhysicalBumps Rᵣ w) (widths:∀x,Eᵣ.width x≤16*w)
    (step:Fin 2→{s:ℝ//0<s}) (degree slots sheets:ℕ) (reserve:ℝ≥0)
    (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1) (positive:0<reserve)
    (strata:∀i:↥Eᵣ.labels,RadialMomentStrata (arity i) degree slots reserve) :
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let Θ:=fun a:Key=>radialMomentBody (arity a.2.1)
    let μ:=fun a:Key=>radialMomentHaar (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    let centers:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    ∀(origin:Key→L→Model) (halo:ℝ),0≤halo→ halo≤w →
    let parent:=fun a:Key=>Finset.univ.filter (fun b:Key=>dist (centers b) (origin a (owner b.2.1.val))≤halo)
    ∀(zone:Key→Finset Key), (∀a,zone a⊆parent a) →
    let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n⌉₊
    ∀(basis:QuarticStratumTest Key→I→StrongDual ℝ Model) (rows:QuarticStratumTest Key→I→S)
      (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ Model)
      (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ) (one two:ℝ≥0),
      (∀e a,Measurable (freq e a)) →
      (∀a,(μ a).real (spectralFailure (ratio a) ordinary)≤one) →
      (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone→
        let e:QuarticStratumTest Key:=(some s,l)
        let m:=quarticOccurrenceWord s l
        let c:=fun i=>(m i:ℝ)*(fast e/wave i)
        ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ Model,
          ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift+c a • freq e a x.1+c b • freq e b x.2)).det|≤mixed}≤two) →
      Real.exp 1*((one:ℝ)/reserve+(two:ℝ)/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 →
      ∃packet:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
        let draw:=fun a:Key=>(packet a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
        (∀a,a∈zone a→ draw a∉spectralFailure (ratio a) ordinary) ∧
        (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone →
          let e:QuarticStratumTest Key:=(some s,l)
          let m:=quarticOccurrenceWord s l
          mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det|) ∧
        ∀m:Key→₀ℤ,2≤m.support.card→(∑a∈m.support,|(m a:ℝ)|)≤4 →
          (∀a∈m.support,∀b∈m.support,b∈zone a) →
          ∃s:Fin 4→Fin 3,∃l:Fin 4→Key,quarticOccurrenceWord s l=m ∧
            let e:QuarticStratumTest Key:=(some s,l)
            mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det| := by
  classical
  intro Sites Key Θ μ roomCap centers origin halo zero small parent zone sub cap basis rows ratio freq wave fast ordinary
    mixed one two freqMeas ordPaid mixedPaid numeric
  have program:=Eᵣ.joint_radial_moment_grids Rᵣ w bumps widths step degree slots sheets sheetBound
    arity selected (show 0<(reserve:ℝ) by exact_mod_cast positive) strata
  obtain ⟨U,openU,prob,localGrid⟩:=program.2
  let law:=fun a:Key=>radialMomentStratumLaw (arity a.2.1) (U a)
  letI (a:Key):IsProbabilityMeasure (law a):=prob a
  letI (a:Key):IsFiniteMeasure (μ a):=(compactMaterialHaar_spec _ _
    (isCompact_univ_pi (fun j=>nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity a.2.1 j))))).1
  have floor (a:Key):(reserve:ℝ≥0∞)≤μ a (U a):=by
    simpa only [ENNReal.ofReal_coe_nnreal] using (openU a).2.2
  let tests:=registeredClusterTests zone
  let bad:=fun e:QuarticStratumTest Key=> (fun x:(j:Fin 4)→↥(U (e.2 j))=>fun j=>(x j).val) ⁻¹'
    registeredQuarticFailure (fun a => ↥(Θ a)) tensor basis rows ratio freq wave fast ordinary mixed e
      (fun a=>toMeasurable (μ a) (spectralFailure (ratio a) ordinary))
  have within:∀e∈tests,∀j k,e.2 k∈parent (e.2 j):=fun e he j k=>
    sub _ ((Finset.mem_filter.mp he).2.1 j k)
  have prices:=registered_quartic_test_prices (fun a => ↥(Θ a)) μ U (fun a=>(openU a).1.measurableSet) reserve positive
    floor tensor basis rows ratio freq wave fast ordinary mixed zone freqMeas one two ordPaid mixedPaid
  obtain ⟨packet,raw,nodes,avoid⟩:=(localGrid origin halo zero small).2 tests within bad
    (fun e _=>prices.1 e) _ prices.2 numeric
  refine ⟨packet,?_⟩
  intro draw
  have same (a:Key):draw a=(raw a).val:=nodes a
  have passed (s:Fin 4→Fin 3) (l:Fin 4→Key) (tested:(some s,l)∈tests) :
      let e:QuarticStratumTest Key:=(some s,l)
      let m:=quarticOccurrenceWord s l
      mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
        (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det| := by
    intro e m
    apply lt_of_not_ge
    intro failure
    apply avoid e tested
    apply (registeredQuarticFailure_word (fun a => ↥(Θ a)) tensor basis rows ratio freq wave fast ordinary mixed s l
      (fun a=>(raw a).val)).mpr
    refine ⟨(Finset.mem_filter.mp tested).2.2,?_⟩
    simpa only [same] using failure
  refine ⟨?_,passed,?_⟩
  · intro a self failure
    let e:QuarticStratumTest Key:=(none,fun _=>a)
    have tested:e∈tests:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fun _ _=>self),fun _=>rfl⟩
    exact avoid e tested ((subset_toMeasurable _ _) (by simpa only [same] using failure))
  · intro m multiple mass nearby
    obtain ⟨s,l,contained,eqn,_⟩:=registeredClusterTests_complete zone m multiple mass nearby
    exact ⟨s,l,eqn,by simpa only [eqn] using passed s l contained⟩

theorem ReachedGaussianPartition.registered_radial_moment_grids [DecidableEq L] {I:Type*}
    [Fintype I] [DecidableEq I] (w:ℝ) (bumps:Eᵣ.PhysicalBumps Rᵣ w) (widths:∀x,Eᵣ.width x≤16*w)
    (step:Fin 2→{s:ℝ//0<s}) (degree slots sheets:ℕ) (reserve:ℝ≥0)
    (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1) (positive:0<reserve)
    (strata:∀i:↥Eᵣ.labels,RadialMomentStrata (arity i) degree slots reserve) :
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let Θ:=fun a:Key=>radialMomentBody (arity a.2.1)
    let μ:=fun a:Key=>radialMomentHaar (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∀(origin:Key→L→Model) (halo:ℝ),0≤halo→ halo≤w →
    let centers:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=fun a:Key=>Finset.univ.filter (fun b:Key=>dist (centers b) (origin a (owner b.2.1.val))≤halo)
    let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n⌉₊
    ∀(basis:QuarticStratumTest Key→I→StrongDual ℝ Model) (rows:QuarticStratumTest Key→I→S)
      (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ Model)
      (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ) (one two:ℝ≥0),
      (∀e a,Measurable (freq e a)) →
      (∀a,(μ a).real (spectralFailure (ratio a) ordinary)≤one) →
      (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone→
        let e:QuarticStratumTest Key:=(some s,l)
        let m:=quarticOccurrenceWord s l
        let c:=fun i=>(m i:ℝ)*(fast e/wave i)
        ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ Model,
          ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift+c a • freq e a x.1+c b • freq e b x.2)).det|≤mixed}≤two) →
      Real.exp 1*((one:ℝ)/reserve+(two:ℝ)/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 →
      ∃packet:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
        let draw:=fun a:Key=>(packet a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
        (∀a,a∈zone a→ draw a∉spectralFailure (ratio a) ordinary) ∧
        (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone →
          let e:QuarticStratumTest Key:=(some s,l)
          let m:=quarticOccurrenceWord s l
          mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det|) ∧
        ∀m:Key→₀ℤ,2≤m.support.card→(∑a∈m.support,|(m a:ℝ)|)≤4 →
          (∀a∈m.support,∀b∈m.support,b∈zone a) →
          ∃s:Fin 4→Fin 3,∃l:Fin 4→Key,quarticOccurrenceWord s l=m ∧
            let e:QuarticStratumTest Key:=(some s,l)
            mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det| := by
  classical
  intro Sites Key Θ μ roomCap origin halo zero small centers zone
  exact Eᵣ.registered_radial_moment_subzones Rᵣ w bumps widths step degree slots sheets reserve
    sheetBound arity selected positive strata origin halo zero small zone (fun _ _ hb=>hb)

/-- The first lattice point must be visible in the second owner's chart,
and the point read in that chart must belong to the second packet's original
window. Both conditions are determined before sampling the angles. -/
noncomputable def chargedVisibleClusterZone {Key:Type*} [Fintype Key]
    (charts:L→OpenPartialHomeomorph M Model) (chartIndex:Key→L) (center:Key→Model)
    (window:Key→Set Model) (halo:ℝ) (a:Key) : Finset Key :=
  Finset.univ.filter fun b=>
    let p:=(charts (chartIndex a)).symm (center a)
    p∈(charts (chartIndex b)).source ∧ (charts (chartIndex b)) p∈window b ∧
      dist (center b) ((charts (chartIndex b)) p)≤halo

/-- A single joint draw produces the two positive moment tables. The tests
use the visible subzones of the original geometric packing, so their joint
dependency count is bounded by exactly the same fourth power. -/
theorem ReachedGaussianPartition.registered_visible_radial_moment_grids [DecidableEq L] {I:Type*}
    [Fintype I] [DecidableEq I] (w:ℝ) (bumps:Eᵣ.PhysicalBumps Rᵣ w) (widths:∀x,Eᵣ.width x≤16*w)
    (step:Fin 2→{s:ℝ//0<s}) (degree slots sheets:ℕ) (reserve:ℝ≥0)
    (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1) (positive:0<reserve)
    (strata:∀i:↥Eᵣ.labels,RadialMomentStrata (arity i) degree slots reserve) :
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Key:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let Θ:=fun a:Key=>radialMomentBody (arity a.2.1)
    let μ:=fun a:Key=>radialMomentHaar (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    let centers:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    ∀(halo:ℝ),0≤halo→ halo≤w →
    let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>owner a.2.1.val)
      centers (fun a:Key=>(Rᵣ a.2.1.val).packet.window) halo
    let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n⌉₊
    ∀(basis:QuarticStratumTest Key→I→StrongDual ℝ Model) (rows:QuarticStratumTest Key→I→S)
      (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Key,∀a,Θ a→StrongDual ℝ Model)
      (wave:Key→ℝ) (fast:QuarticStratumTest Key→ℝ) (ordinary mixed:ℝ) (one two:ℝ≥0),
      (∀e a,Measurable (freq e a)) →
      (∀a,(μ a).real (spectralFailure (ratio a) ordinary)≤one) →
      (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone→
        let e:QuarticStratumTest Key:=(some s,l)
        let m:=quarticOccurrenceWord s l
        let c:=fun i=>(m i:ℝ)*(fast e/wave i)
        ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ Model,
          ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift+c a • freq e a x.1+c b • freq e b x.2)).det|≤mixed}≤two) →
      Real.exp 1*((one:ℝ)/reserve+(two:ℝ)/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 →
      ∃packet:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
        let draw:=fun a:Key=>(packet a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
        (∀a,a∈zone a→ draw a∉spectralFailure (ratio a) ordinary) ∧
        (∀(s:Fin 4→Fin 3)(l:Fin 4→Key),(some s,l)∈registeredClusterTests zone →
          let e:QuarticStratumTest Key:=(some s,l)
          let m:=quarticOccurrenceWord s l
          mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det|) ∧
        ∀m:Key→₀ℤ,2≤m.support.card→(∑a∈m.support,|(m a:ℝ)|)≤4 →
          (∀a∈m.support,∀b∈m.support,b∈zone a) →
          ∃s:Fin 4→Fin 3,∃l:Fin 4→Key,quarticOccurrenceWord s l=m ∧
            let e:QuarticStratumTest Key:=(some s,l)
            mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (∑a∈m.support,((m a:ℝ)*(fast e/wave a)) • freq e a (draw a))).det| := by
  classical
  intro Sites Key Θ μ roomCap centers halo nonnegative small zone
  let origin (a:Key) (l:L):=site.chart l ((site.chart (owner a.2.1.val)).symm (centers a))
  apply Eᵣ.registered_radial_moment_subzones Rᵣ w bumps widths step degree slots sheets reserve
    sheetBound arity selected positive strata origin halo nonnegative small zone
  intro a b hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2.2.2⟩


/-- The rows used by the same-grid Hessian estimate and the matrix used by
the carrier source agree in the actual chosen kernel frame. -/
theorem materialGridCenterMatrix_registered {J F:Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q₁:ℕ} (j:S≃ₗ[ℝ]SymmetricSquare Model)
    (β:Module.Basis J ℝ (StrongDual ℝ Model)) (u:Module.Basis J ℝ F)
    (B:S→L[ℝ]CriticalEmbedding.E q₁) (frame:B.ker≃ₗᵢ[ℝ]F) (ξ:StrongDual ℝ Model) :
    materialGridCenterMatrix j β u B frame ξ=nativeRegisteredPencilMatrix j β
      (fun i=>(frame.symm (u i):S)) ξ := by
  have re:Complex.reCLM.comp (Complex.ofRealCLM.comp ξ)=ξ:=by ext v;rfl
  ext i l
  simp only [materialGridCenterMatrix,nativeRegisteredPencilMatrix,re,coordinatePencilOperator_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] <;> rfl

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- A pure selected return has its actual nonzero folded source. At its
ordinary anchor the normalized carrier is a scalar multiple of the same
sampled covector. The two-dimensional right kernel therefore survives in
every real kernel frame used by the grid. -/
theorem selected_pure_return_singular {Key J F : Type*} [DecidableEq Key]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F] {q₁ : ℕ}
    (palette : Finset Key) (order : ℕ) (body : Set Model)
    (source : Model → Model → Model → ((Key →₀ ℤ) →₀ ℝ) × ((Key →₀ ℤ) →₀ ℝ))
    (a : Key) (k : ℤ)
    (selected : Finsupp.single a k ∈ Convergence.selectedReturnWordSet palette order body source)
    (wavelength : Key → {t : ℝ // 0 < t}) (wave : {t : ℝ // 0 < t})
    (frequency : Key → StrongDual ℝ Model) (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (B : S →L[ℝ] CriticalEmbedding.E q₁) (β : Module.Basis J ℝ (StrongDual ℝ Model))
    (u : Module.Basis J ℝ F) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (ordinary : finrank ℝ (mixedStressPencil j B (frequency a)).ker = 2) :
    let word : Key →₀ ℤ := Finsupp.single a k
    let carrier := ∑ l ∈ word.support, ((word l : ℝ)*((wave:ℝ)/(wavelength l:ℝ))) • frequency l
    k ≠ 0 ∧ (∃ z ∈ body, ∃ v w, Convergence.foldedIntegerSource (source v w z) word ≠ 0) ∧
      finrank ℝ (mixedStressPencil j B carrier).ker = 2 ∧
      ¬ Function.Injective (mixedStressPencil j B carrier) ∧
      (materialGridCenterMatrix j β u B frame carrier).det = 0 ∧
      ∀ Δ : ℝ, 0 < Δ → ¬ 2*Δ ≤ |(materialGridCenterMatrix j β u B frame carrier).det| := by
  classical
  intro word carrier
  obtain ⟨nonzero,_,_,forced⟩ := Convergence.selectedReturnWordSet_spec selected
  have hk : k ≠ 0 := by
    intro equal
    apply nonzero
    simp [equal]
  have scaled : carrier = ((k:ℝ)*((wave:ℝ)/(wavelength a:ℝ))) • frequency a := by
    dsimp only [carrier,word]
    rw [Finsupp.support_single _ hk,Finset.sum_singleton,Finsupp.single_eq_same]
  have gain : (k:ℝ)*((wave:ℝ)/(wavelength a:ℝ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hk) (div_ne_zero wave.property.ne' (wavelength a).property.ne')
  have rank : finrank ℝ (mixedStressPencil j B carrier).ker = 2 := by
    rw [scaled,CriticalEmbedding.SignedPencils.P03.mixedStress_ker_of_nonzero_scale j B _ gain]
    exact ordinary
  have singular : ¬ Function.Injective (mixedStressPencil j B carrier) := by
    intro inj
    have bot : (mixedStressPencil j B carrier).ker = ⊥ := LinearMap.ker_eq_bot.mpr inj
    rw [bot] at rank
    simpa using rank
  have zeroDet : (materialGridCenterMatrix j β u B frame carrier).det = 0 := by
    by_contra det
    rw [Convergence.materialGridCenterMatrix_eq_intrinsic] at det
    have inv := Convergence.integerFeedback_bijective_of_reading β u frame.symm.toContinuousLinearEquiv
      (normedMixedStressPencil j B carrier) det
    apply singular
    intro v w same
    apply inv.1
    ext q
    exact DFunLike.congr_fun same q
  refine ⟨hk,forced,rank,singular,zeroDet,?_⟩
  intro Δ positive
  rw [zeroDet,abs_zero]
  exact not_le.mpr (mul_pos (by norm_num) positive)


theorem material_registered_basis_det_price
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] (b : Module.Basis Idx ℝ V) (M₀ : ℝ) :
    ∃ cost : ℝ, 1 ≤ cost ∧ ∀ L : V →L[ℝ] V, ‖L‖ ≤ M₀ →
      |Matrix.det (fun i j ↦ (b.coord i).toContinuousLinearMap (L (b j)) : Matrix Idx Idx ℝ)| ≤ cost := by
  classical
  let val := fun L : V →L[ℝ] V ↦
    Matrix.det (fun i j ↦ (b.coord i).toContinuousLinearMap (L (b j)) : Matrix Idx Idx ℝ)
  have reg : Continuous (fun L ↦ |val L|) := by
    have entry (i j : Idx) : ContDiff ℝ ∞ (fun L : V →L[ℝ] V ↦ (b.coord i).toContinuousLinearMap (L (b j))) :=
      (b.coord i).toContinuousLinearMap.contDiff.comp
        ((contDiff_id : ContDiff ℝ ∞ (fun L : V →L[ℝ] V ↦ L)).clm_apply contDiff_const)
    have smoothProd (σ : Equiv.Perm Idx) (s : Finset Idx) :
        ContDiff ℝ ∞ (fun L : V →L[ℝ] V ↦ ∏ j ∈ s, (b.coord (σ j)).toContinuousLinearMap (L (b j))) := by
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : V →L[ℝ] V ↦ (1 : ℝ)))
      | insert j s hj ih => simpa only [Finset.prod_insert hj] using (entry (σ j) j).mul ih
    have smoothVal : ContDiff ℝ ∞ val := by
      dsimp only [val]
      simp_rw [Matrix.det_apply']
      exact ContDiff.sum fun σ _ => contDiff_const.mul (smoothProd σ Finset.univ)
    exact continuous_abs.comp smoothVal.continuous
  obtain ⟨B,bound⟩ := (isCompact_closedBall (0 : V →L[ℝ] V) M₀).bddAbove_image reg.continuousOn
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro L cap
  exact (bound ⟨L,by simpa only [Metric.mem_closedBall,dist_zero_right] using cap,rfl⟩).trans
    (le_max_right _ _)

private theorem material_symmetric_transport_price
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (own obs : H ≃ₗ[ℝ] SymmetricSquare Model) (M₀ : ℝ) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ A : Model →L[ℝ] Model, ‖A‖ ≤ M₀ →
      ‖meanObserverStressMap own obs A‖ ≤ bound := by
  have smoothReg : ContDiff ℝ ∞ (fun A : Model →L[ℝ] Model ↦ meanObserverStressMap own obs A) :=
    (contDiff_const (c := obs.symm.toContinuousLinearEquiv.toContinuousLinearMap)).clm_comp
      ((smooth_symmetric_square_transport (E := Model) (F := Model) (n := ∞)).clm_comp
        (contDiff_const (c := own.toContinuousLinearEquiv.toContinuousLinearMap)))
  have reg : Continuous (fun A : Model →L[ℝ] Model ↦ ‖meanObserverStressMap own obs A‖) :=
    continuous_norm.comp smoothReg.continuous
  obtain ⟨B,cap⟩ := (isCompact_closedBall (0 : Model →L[ℝ] Model) M₀).bddAbove_image reg.continuousOn
  exact ⟨max 0 B,le_max_left _ _,fun A hA ↦
    (cap ⟨A,by simpa only [Metric.mem_closedBall,dist_zero_right] using hA,rfl⟩).trans (le_max_right _ _)⟩

/-- The determinant at a common material point is bounded by its value in the
other registered kernel frame. The cost is fixed before either kernel and
its isometric coordinates are selected. -/
theorem material_registered_kernel_det_price
    {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (own obs : H ≃ₗ[ℝ] SymmetricSquare Model) (β : Module.Basis Idx ℝ (StrongDual ℝ Model))
    (u : Module.Basis Idx ℝ F) (bound : ℝ) :
    ∃ cost : ℝ, 1 ≤ cost ∧ ∀ (A Ainv : Model →L[ℝ] Model),
      A.comp Ainv = ContinuousLinearMap.id ℝ Model → ‖A‖ ≤ bound → ‖Ainv‖ ≤ bound →
      ∀ (Kown Kobs : Submodule ℝ H) (eOwn : Kown ≃ₗᵢ[ℝ] F) (eObs : Kobs ≃ₗᵢ[ℝ] F),
      (∀ x ∈ Kown, meanObserverStressMap own obs Ainv x ∈ Kobs) → ∀ ξ : StrongDual ℝ Model,
        |(nativeRegisteredPencilMatrix own β (fun i ↦ (eOwn.symm (u i) : H)) ξ).det| ≤
          cost * |(nativeRegisteredPencilMatrix obs β (fun i ↦ (eObs.symm (u i) : H)) (ξ.comp A)).det| := by
  classical
  obtain ⟨P,_,pushCap⟩ := material_symmetric_transport_price own obs bound
  obtain ⟨U,hU,uCap⟩ := material_registered_basis_det_price u P
  obtain ⟨V,hV,vCap⟩ := material_registered_basis_det_price β bound
  have hUV : 1 ≤ U*V := hU.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hV (zero_le_one.trans hU))
  refine ⟨U*V,hUV,?_⟩
  intro A Ainv inverse forwardBudget backwardBudget Kown Kobs eOwn eObs maps ξ
  let push := meanObserverStressMap own obs Ainv
  let between : Kown →L[ℝ] Kobs := (push.comp Kown.subtypeL).codRestrict Kobs (fun x ↦ maps x x.property)
  let kernelMap : F →L[ℝ] F := eObs.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (between.comp eOwn.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let dualMap : StrongDual ℝ Model →L[ℝ] StrongDual ℝ Model :=
    (ContinuousLinearMap.compL ℝ Model Model ℝ).flip A
  have boundU : ‖kernelMap‖ ≤ ‖push‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro b
    change ‖eObs (between (eOwn.symm b))‖ ≤ _
    rw [eObs.norm_map]
    exact (push.le_opNorm (eOwn.symm b)).trans_eq (by
      change ‖push‖ * ‖eOwn.symm b‖ = _
      rw [eOwn.symm.norm_map])
  have boundV : ‖dualMap‖ ≤ ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    exact (a.opNorm_comp_le A).trans_eq (mul_comm _ _)
  let R : Matrix Idx Idx ℝ := fun i k ↦ (u.coord k).toContinuousLinearMap (kernelMap (u i))
  let B : Matrix Idx Idx ℝ := fun k i ↦ (β.coord k).toContinuousLinearMap (dualMap (β i))
  let lift : F →L[ℝ] H := Kobs.subtypeL.comp eObs.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have rchange (i : Idx) : push (eOwn.symm (u i) : H) = ∑ k, R i k • (eObs.symm (u k) : H) := by
    have up := congrArg lift (u.sum_repr (kernelMap (u i))).symm
    have exactLift : lift (kernelMap (u i)) = push (eOwn.symm (u i) : H) := by
      exact congrArg (fun b : Kobs ↦ (b : H)) (eObs.symm_apply_apply (between (eOwn.symm (u i))))
    rw [exactLift,map_sum] at up
    refine up.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_smul]
    have hLiftK : lift (u k) = (eObs.symm (u k) : H) := rfl
    have hRK : R i k = (u.repr (kernelMap (u i))) k := rfl
    rw [hLiftK, hRK]
  have bchange (i : Idx) : (β i).comp A = ∑ k, B k i • β k :=
    (β.sum_repr (dualMap (β i))).symm
  have back (a : StrongDual ℝ Model) : (a.comp A).comp Ainv = a := by
    ext v
    exact congrArg a (DFunLike.congr_fun inverse v)
  have same := material_registered_pencil_transported own obs Ainv
    (fun k ↦ (β k).comp A) (fun k ↦ (eOwn.symm (u k) : H)) (ξ.comp A)
  simp only [back] at same
  have det := nativeRegisteredPencilMatrix_change obs β (fun k ↦ (β k).comp A)
    (fun k ↦ (eObs.symm (u k) : H)) (fun k ↦ push (eOwn.symm (u k) : H)) R B rchange bchange (ξ.comp A)
  have rbound : |R.det| ≤ U := by
    have t := uCap kernelMap (boundU.trans (pushCap Ainv backwardBudget))
    change |R.transpose.det| ≤ U at t
    rwa [Matrix.det_transpose] at t
  have bbound : |B.det| ≤ V := vCap dualMap (boundV.trans forwardBudget)
  rw [←same,det,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul rbound bbound (abs_nonneg _) (zero_le_one.trans hU))
    (abs_nonneg _)

theorem material_chart_jacobian_right_inverse
    (ob own : OpenPartialHomeomorph M Model)
    (hb : ob ∈ IsManifold.maximalAtlas IM ∞ M) (ho : own ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : Model) (hz : z ∈ ob.target) (hx : ob.symm z ∈ own.source) :
    let f : Model → Model := (own : M → Model) ∘ (ob.symm : Model → M)
    let g : Model → Model := (ob : M → Model) ∘ (own.symm : Model → M)
    (fderiv ℝ f z).comp (fderiv ℝ g (f z)) = ContinuousLinearMap.id ℝ Model := by
  intro f g
  let U := ob.target ∩ (ob.symm : Model → M) ⁻¹' own.source
  let V := own.target ∩ (own.symm : Model → M) ⁻¹' ob.source
  have hU : IsOpen U := ob.isOpen_inter_preimage_symm own.open_source
  have hV : IsOpen V := own.isOpen_inter_preimage_symm ob.open_source
  have inside : f z ∈ V := by
    refine ⟨own.map_source hx,?_⟩
    change own.symm (own (ob.symm z)) ∈ ob.source
    rw [own.left_inv hx]
    exact ob.map_target hz
  have gf : g (f z) = z := by
    change ob (own.symm (own (ob.symm z))) = z
    rw [own.left_inv hx,ob.right_inv hz]
  have smoothF : ContDiffOn ℝ ∞ f U := maximalTransition_contDiffOn ho hb
  have smoothG : ContDiffOn ℝ ∞ g V := maximalTransition_contDiffOn hb ho
  have df := (smoothF.contDiffAt (hU.mem_nhds (show z ∈ U from ⟨hz,hx⟩))).differentiableAt (by simp)
  have dg := (smoothG.contDiffAt (hV.mem_nhds inside)).differentiableAt (by simp)
  have pair : f ∘ g =ᶠ[𝓝 (f z)] id := by
    filter_upwards [hV.mem_nhds inside] with b h
    change own (ob.symm (ob (own.symm b))) = b
    rw [ob.left_inv h.2,own.right_inv h.1]
  have chain := fderiv_comp (f z) (show DifferentiableAt ℝ f (g (f z)) by simpa only [gf] using df) dg
  rw [gf] at chain
  exact chain.symm.trans (pair.fderiv_eq.trans (by simp only [fderiv_id]))

/-- At an overlap the two-slot stress map takes the inverse Jacobian back to
the identity on all stresses. This includes stresses outside the row kernel. -/
theorem measured_stress_chart_right_inverse
    {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    (obs own : V₀ ≃ₗ[ℝ] SymmetricSquare Model) (A B : Model →L[ℝ] Model)
    (cancel : A.comp B = ContinuousLinearMap.id ℝ Model) :
    RightInverse (meanObserverStressMap own obs B) (meanObserverStressMap obs own A) := by
  let up := meanObserverStressMap own obs B
  let down := meanObserverStressMap obs own A
  have scalar (l : StrongDual ℝ V₀) : (l.comp down).comp up = l := by
    apply mean_stress_read_ext own
    intro u v
    simp only [ContinuousLinearMap.comp_apply,up,down,mean_observer_stress_product]
    have cu : A (B u) = u := DFunLike.congr_fun cancel u
    have cv : A (B v) = v := DFunLike.congr_fun cancel v
    rw [cu,cv]
  intro q
  apply ext_inner_left ℝ
  intro p
  exact DFunLike.congr_fun (scalar (InnerProductSpace.toDual ℝ V₀ p)) q

/-- The row in a second chart uses the same material frame at the same
physical point. Its full right inverse is obtained by transporting the
owner's right inverse back through both tensor slots. The constant is
fixed from the two registered stress coordinates and the atlas budget. -/
theorem measured_row_in_observer_chart
    {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    (tensor : V₀ ≃ₗ[ℝ] SymmetricSquare Model) (A : ℝ) :
    ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∀ {h : ℕ} (F : M→Target),ContMDiff IM 𝓘(ℝ,Target) ∞ F →
      ∀ (ob own : OpenPartialHomeomorph M Model), ob ∈ IsManifold.maximalAtlas IM ∞ M →
        own ∈ IsManifold.maximalAtlas IM ∞ M → ∀ (σ : ℝ) (N : NormalMeanChart V₀ h F own σ),
        N.stress = tensor → ∀ z ∈ ob.target,ob.symm z ∈ own.source →
        let back := (own : M → Model) ∘ (ob.symm : Model → M)
        let inv := (ob : M → Model) ∘ (own.symm : Model → M)
        let Fc := F ∘ (ob.symm : Model → M)
        let frame := N.frame ∘ back
        let ident := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
        let row := physicalMaterialShapeRow tensor σ Fc frame ident
        back z ∈ N.domain →
          row z = (N.row (back z)).comp (meanObserverStressMap tensor tensor (fderiv ℝ back z)) ∧
          (∀ v,frame z v ∈ firstJetNormal (fderiv ℝ Fc z)) ∧
          Surjective (row z) ∧
          ∀ K, FullMetricRowJetPrice (N.metric (back z)) 0 K (N.row (back z)) →
            ‖fderiv ℝ inv (back z)‖ ≤ A →
            ‖metricRowRightInverse (InnerProductSpace.toDual ℝ V₀).toContinuousLinearEquiv (row z)‖ ≤ 1+P₀*K := by
  obtain ⟨P₀,pos,cap⟩ := material_symmetric_transport_price tensor tensor A
  refine ⟨P₀,pos,?_⟩
  intro h F smooth ob own hob hown σ N nt z hz hx back inv Fc frame ident row inN
  let pull := meanObserverStressMap tensor tensor (fderiv ℝ back z)
  let push := meanObserverStressMap tensor tensor (fderiv ℝ inv (back z))
  have geom := material_chart_normal_second F smooth ob own hob hown z hz hx
  have reg : ContDiffAt ℝ ∞ Fc z :=
    ((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hob)).contDiffOn).contDiffAt
      (ob.open_target.mem_nhds hz)
  have equal : row z = (N.row (back z)).comp pull := by
    symm
    apply PhysicalRowReading.eq_material (B:=fun y=>(N.row (back y)).comp
      (meanObserverStressMap tensor tensor (fderiv ℝ back y))) (smooth:=reg)
    intro u v
    simp only [ContinuousLinearMap.comp_apply,mean_observer_stress_product,ident,ContinuousLinearMap.comp_id]
    rw [←nt,N.shape (back z) inN]
    change σ⁻¹ • (N.frame (back z)).adjoint
        (nativeSecondFormArray (F ∘ (own.symm : Model → M)) (back z) (fderiv ℝ back z u) (fderiv ℝ back z v)) =
      σ⁻¹ • (N.frame (back z)).adjoint (nativeSecondFormArray Fc z u v)
    rw [geom.2 u v]
  have cancel : RightInverse push pull :=
    measured_stress_chart_right_inverse tensor tensor _ _ (material_chart_jacobian_right_inverse ob own hob hown z hz hx)
  have surj : Surjective (row z) := by
    rw [equal]
    exact (N.onto (back z) inN).comp cancel.surjective
  refine ⟨equal,fun v => ?_,surj,?_⟩
  · rw [geom.1]
    exact N.normal (back z) inN v
  intro K paid jac
  let old := metricRowRightInverse (N.metric (back z)) (N.row (back z))
  have right : RightInverse (push.comp old) (row z) := by
    intro u
    rw [equal]
    change N.row (back z) (pull (push (old u))) = u
    rw [show pull (push (old u)) = old u from cancel (old u)]
    exact paid.2.1 u
  have control : ‖push.comp old‖ ≤ P₀*K :=
    (push.opNorm_comp_le old).trans (mul_le_mul (cap _ jac) paid.2.2.1 (norm_nonneg _) pos)
  exact measured_riesz_section_price (row z) (push.comp old) right control



private theorem measured_grid_observer_columns
    {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    {h : ℕ} (F : M→Target) (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (ob own : OpenPartialHomeomorph M Model)
    (hob : ob ∈ IsManifold.maximalAtlas IM ∞ M) (hown : own ∈ IsManifold.maximalAtlas IM ∞ M)
    (σ : ℝ) (N : NormalMeanChart V₀ h F own σ) (O Z : Set Model) (opened : IsOpen O)
    (body : Z ⊆ O) (inside : O ⊆ ob.target ∩ (ob.symm : Model→M) ⁻¹' own.source)
    (v : {s : ℝ // 0<s}) (small : (v:ℝ)≤1) (J : ℕ) (A R₀ : ℝ) (one : 1≤A) :
    let back := (own : M→Model) ∘ (ob.symm : Model→M)
    let ident := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let cols := fun l : Fin h ↦ normalizedNormalShapeRow σ (F ∘ (ob.symm : Model→M))
      (physicalShapeColumns (N.frame ∘ back) ident l)
    MapsTo back O N.domain → WeightedJetBound J v (back '' Z) N.row R₀ →
    (∀z∈Z,∀k,1≤k→ k≤J+1→‖iteratedFDeriv ℝ k back z‖≤A^k) →
      ∀ l,ContDiffOn ℝ ∞ (cols l) O ∧ WeightedJetBound J v Z (cols l)
        (materialTensorPullbackPrice J A*(‖physicalNormalColumnRead N.stress l‖*R₀)) := by
  intro back ident cols maps rowPrice transition
  let orig := fun l : Fin h ↦ normalizedNormalShapeRow σ (F ∘ (own.symm : Model→M))
    (physicalShapeColumns N.frame ident l)
  have sb : ContDiffOn ℝ ∞ back O := (maximalTransition_contDiffOn hown hob).mono inside
  have dback := sb.fderiv_of_isOpen opened (m:=∞) (by simp)
  have image : back '' Z ⊆ N.domain := by
    rintro _ ⟨z,hz,rfl⟩
    exact maps (body hz)
  have owned (l : Fin h) := measured_column_jet_on N N.openDomain Subset.rfl image v J rowPrice l
  have equal (l : Fin h) : EqOn (cols l)
      (fun y ↦ (orig l (back y)).bilinearComp (fderiv ℝ back y) (fderiv ℝ back y)) O := by
    intro y hy
    have overlap := inside hy
    have geom := material_chart_normal_second F smooth ob own hob hown y overlap.1 overlap.2
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change normalizedNormalShapeRow σ (F ∘ (ob.symm : Model→M))
        (physicalShapeColumns (N.frame ∘ back) ident l) y a b =
      normalizedNormalShapeRow σ (F ∘ (own.symm : Model→M))
        (physicalShapeColumns N.frame ident l) (back y) (fderiv ℝ back y a) (fderiv ℝ back y b)
    unfold physicalShapeColumns
    rw [normalizedNormalShapeRow_frame_apply, normalizedNormalShapeRow_frame_apply,
      Function.comp_apply, geom.2 a b]
  intro l
  let pull := fun y ↦ (orig l (back y)).bilinearComp (fderiv ℝ back y) (fderiv ℝ back y)
  have originalSmooth : ContDiffOn ℝ ∞ (orig l) N.domain := (owned l).smooth
  have smoothPull : ContDiffOn ℝ ∞ pull O := by
    let flip := ContinuousLinearMap.flipₗᵢ ℝ Model Model ℝ
    let first := fun y ↦ (orig l (back y)).comp (fderiv ℝ back y)
    have firstSmooth : ContDiffOn ℝ ∞ first O := (originalSmooth.comp sb maps).clm_comp dback
    exact flip.contDiff.comp_contDiffOn
      ((flip.contDiff.comp_contDiffOn firstSmooth).clm_comp dback)
  have paid := material_tensor_pullback_price back (orig l) opened N.openDomain sb originalSmooth
    body (fun _ hy ↦ maps (body hy)) v small J one (owned l).budget.2 transition
  exact ⟨smoothPull.congr (equal l), weighted_jet_of_germs pull (cols l) Z v J paid
    (fun _ hy ↦ (equal l).eventuallyEq_of_mem (opened.mem_nhds (body hy)))⟩

/-- Pull back the measured normalized second form in both tangent slots.
Full derivatives in the observer chart therefore include derivatives of
both Jacobians. The same material frame has the ordinary composition
bound. -/
theorem measured_grid_observer_jets
    {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    {h : ℕ} (F : M→Target) (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (ob own : OpenPartialHomeomorph M Model)
    (hob : ob ∈ IsManifold.maximalAtlas IM ∞ M) (hown : own ∈ IsManifold.maximalAtlas IM ∞ M)
    (σ : ℝ) (N : NormalMeanChart V₀ h F own σ) (O Z : Set Model) (opened : IsOpen O)
    (body : Z ⊆ O) (inside : O ⊆ ob.target ∩ (ob.symm : Model→M) ⁻¹' own.source)
    (v : {s : ℝ // 0<s}) (small : (v:ℝ)≤1) (J : ℕ) (A R₀ F₀ : ℝ) (one : 1≤A) :
    let back := (own : M→Model) ∘ (ob.symm : Model→M)
    let ident := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let cols := fun l : Fin h ↦ normalizedNormalShapeRow σ (F ∘ (ob.symm : Model→M))
      (physicalShapeColumns (N.frame ∘ back) ident l)
    MapsTo back O N.domain → WeightedJetBound J v (back '' Z) N.row R₀ →
    WeightedJetBound J v (back '' Z) N.frame F₀ →
    (∀z∈Z,∀k,1≤k→ k≤J+1→‖iteratedFDeriv ℝ k back z‖≤A^k) →
      (∀ l,ContDiffOn ℝ ∞ (cols l) O ∧ WeightedJetBound J v Z (cols l)
        (materialTensorPullbackPrice J A*(‖physicalNormalColumnRead N.stress l‖*R₀))) ∧
      ContDiffOn ℝ ∞ (N.frame ∘ back) O ∧
        WeightedJetBound J v Z (N.frame ∘ back) (((J.factorial:ℝ)*A^J)*F₀) := by
  intro back ident cols maps rowPrice framePrice transition
  have sb : ContDiffOn ℝ ∞ back O := (maximalTransition_contDiffOn hown hob).mono inside
  refine ⟨measured_grid_observer_columns F smooth ob own hob hown σ N O Z opened body inside
    v small J A R₀ one maps rowPrice transition,N.frameSmooth.comp sb maps,?_⟩
  refine ⟨mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans one) _)) framePrice.1,?_⟩
  intro k hk z hz
  have singleton : WeightedJetBound J v {back z} N.frame F₀ := by
    refine ⟨framePrice.1,?_⟩
    intro i hi y hy
    rw [mem_singleton_iff.mp hy]
    exact framePrice.2 i hi _ ⟨z,hz,rfl⟩
  exact (weighted_jet_coordinate_composition_at back N.frame opened N.openDomain sb N.frameSmooth
    z (body hz) (maps (body hz)) v small J one singleton
    (fun i hp hi ↦ transition z hz i hp (hi.trans (Nat.le_succ J)))).2 k hk z (mem_singleton _)


/-- Both coordinate directions use the compact intersection of the observation
buffer and the original owner's paid chart window. The constant is chosen
before the origins, the common scale, and the occupied cell. -/
theorem measured_grid_transition_jets {L₁ : Type*} [Fintype L₁]
    (atlas : BufferedScalarAtlas L₁ n M) (windows : MixedPriceGeometry atlas) (J : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (c : L₁→Model) (s : {t:ℝ // 0<t}), (s:ℝ)≤1 →
      ∀ o i, let ob := atlas.nativeCharts c s o
      let own := atlas.nativeCharts c s i
      let back := (own:M→Model) ∘ (ob.symm:Model→M)
      let inv := (ob:M→Model) ∘ (own.symm:Model→M)
      ∀ z ∈ atlas.observationSet c s o, z∈ob.target → ob.symm z ∈ windows.window i →
        (∀ k,1≤k → k≤max 2 (J+1) → ‖iteratedFDeriv ℝ k back z‖ ≤ A^k) ∧
        ‖fderiv ℝ inv (back z)‖ ≤ A := by
  let cores (i:L₁) := atlas.observationBody i ∪ windows.window i
  have compact (i:L₁) : IsCompact (cores i) :=
    (atlas.compact_observationBody i).union (windows.closed i).isCompact
  have inside (i:L₁) : cores i ⊆ (atlas.chart i).source :=
    union_subset (atlas.observationBody_subset_source i) (windows.inside i)
  obtain ⟨A,one,jets⟩ := compact_material_native_transition_price atlas.chart atlas.smoothChart
    cores compact inside (max 2 (J+1))
  refine ⟨A,one,?_⟩
  intro c s small o i ob own back inv z seen target visit
  have nativeCut : c o+(s:ℝ) • z ∈ tsupport (atlas.cutoff o) := by
    change z ∈ tsupport (atlas.nativeCutoffs c s o) at seen
    rwa [nativeOuterCutoff_tsupport] at seen
  have observed : ob.symm z ∈ atlas.observationBody o := ⟨_,nativeCut,rfl⟩
  have ownerSource : ob.symm z ∈ own.source := windows.inside i visit
  have rootPoint : own.symm (back z) = ob.symm z := own.left_inv ownerSource
  have commonO : ob.symm z ∈ cores o := Or.inl observed
  have commonI : ob.symm z ∈ cores i := Or.inr visit
  refine ⟨fun k hk hJ ↦ jets i o (c i) (c o) s small k hk hJ z target ⟨commonI,commonO⟩,?_⟩
  have reverse := jets o i (c o) (c i) s small 1 le_rfl (by omega) (back z)
    (own.map_source ownerSource) (show own.symm (back z) ∈ cores o ∩ cores i by
      rw [rootPoint]; exact ⟨commonO,commonI⟩)
  simpa only [norm_iteratedFDeriv_one,pow_one] using reverse

/-- The observer uses the owner's actual normal frame and divided shape.
The correction map supplies the Gram and position tables. The same purchased
row supplies its inverse, its unweighted slope and the positive order
estimates after both covariant slots have been transported. -/
theorem purchased_normal_grid_geometry
    {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    {L₁ : Type*} [Fintype L₁] (tensor : V₀ ≃ₗ[ℝ] SymmetricSquare Model)
    (atlas : BufferedScalarAtlas L₁ n M) (windows : MixedPriceGeometry atlas) (J : ℕ) :
    ∃ A : ℝ, 1≤A ∧ ∃ P₀ : ℝ, 0≤P₀ ∧
    ∀ (c : L₁→Model) (s : {t:ℝ // 0<t}), (s:ℝ)≤1 → ∀ (o i:L₁),
      let ob := atlas.nativeCharts c s o
      let own := atlas.nativeCharts c s i
      let back := (own:M→Model) ∘ (ob.symm:Model→M)
      ∀ (F : M→Target), ContMDiff IM 𝓘(ℝ,Target) ∞ F → ∀ (σ : ℝ) (h : ℕ)
        (N : NormalMeanChart V₀ h F own σ) (metric : V₀ ≃L[ℝ] StrongDual ℝ V₀),
        N.stress=tensor → ∀ (room O Z : Set Model) (t R K : ℝ), 0<t →
        PurchasedNormalRowBounds N metric J room t R K →
        IsOpen O → Z⊆O → O⊆ob.target ∩ (ob.symm:Model→M) ⁻¹' own.source →
        MapsTo back O N.domain → MapsTo back Z room →
        (∀z∈Z,N.metric (back z)=metric) → Z⊆atlas.observationSet c s o →
        (∀z∈Z,ob.symm z∈windows.window i) →
        ∀ (v : {r:ℝ // 0<r}) (ell Δ α₀ G₀ : ℝ),
        (v:ℝ)≤1 → (v:ℝ)≤2*t → 0≤ell → ell≤v → ell/(v:ℝ)≤Δ → 0<α₀ →
        let Fc := F ∘ (ob.symm:Model→M)
        let frame := N.frame ∘ back
        let identity := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
        let cost := fun j : ℕ ↦ ∑ l:Fin h, materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*R)
        (∀z∈Z,∀u:Model,α₀^2*‖u‖^2 ≤ ‖fderiv ℝ Fc z u‖^2) →
        (∀k≤J,∀z∈Z,ell^k*‖iteratedFDeriv ℝ (k+1) Fc z‖ ≤ G₀) →
        ∃ O' : Set Model, IsOpen O' ∧ Z⊆O' ∧ O'⊆O ∧
          (∀z∈O',physicalMaterialShapeRow tensor σ Fc frame identity z =
            (N.row (back z)).comp (meanObserverStressMap tensor tensor (fderiv ℝ back z))) ∧
          (∀z∈Z,(∑l:Fin h,‖iteratedFDeriv ℝ 1
            (normalizedNormalShapeRow σ Fc (physicalShapeColumns frame identity l)) z‖)≤cost 1) ∧
          PhysicalSourceRowGeometry tensor σ Fc frame identity O' Z ell Δ J (α₀^2) G₀
            (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) 1 := by
  obtain ⟨A,one,jets⟩ := measured_grid_transition_jets atlas windows J
  obtain ⟨P₀,positive,transfer⟩ := measured_row_in_observer_chart (M:=M) tensor A
  refine ⟨A,one,P₀,positive,?_⟩
  intro c s small o i ob own back F reg σ h N metric nt room O Z t R K ht price opened body inside maps
    reaches metricEq seen visits v ell Δ α₀ G₀ smallV flight ellNN within gain hα Fc frame identity cost gram position
  have hob := nativeChart_mem_maximalAtlas (atlas.smoothChart o) (c o) s
  have hown := nativeChart_mem_maximalAtlas (atlas.smoothChart i) (c i) s
  have smooth : ContDiffOn ℝ ∞ Fc O :=
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hob)).contDiffOn).mono (inside.trans inter_subset_left)
  obtain ⟨O',op,entry,sub,imm⟩ := measured_grid_immersion_open Fc O Z opened body smooth α₀ hα gram
  have image : back '' Z ⊆ room := by rintro _ ⟨z,hz,rfl⟩; exact reaches hz
  have atPoint (z : Model) (hz : z∈O') := transfer F reg ob own hob hown σ N nt z
    (inside (sub hz)).1 (inside (sub hz)).2 (maps (sub hz))
  have coords (z : Model) (hz : z∈Z) := jets c s small o i z (seen hz) (inside (body hz)).1 (visits z hz)
  obtain ⟨rows,_,frames⟩ := price.2 v flight _ image
  have low := measured_grid_observer_columns F reg ob own hob hown σ N O' Z op entry (sub.trans inside)
    ⟨1,zero_lt_one⟩ le_rfl 1 A R one (fun _ hz ↦ maps (sub hz)) (price.unweighted_first ht image)
    (fun z hz k hp hk ↦ (coords z hz).1 k hp (hk.trans (le_max_left _ _)))
  have high := measured_grid_observer_jets F reg ob own hob hown σ N O' Z op entry (sub.trans inside)
    v smallV J A R 2 one (fun _ hz ↦ maps (sub hz)) rows frames
    (fun z hz k hp hk ↦ (coords z hz).1 k hp (hk.trans (le_max_right _ _)))
  let cols := fun l : Fin h ↦ normalizedNormalShapeRow σ Fc (physicalShapeColumns frame identity l)
  have components (l : Fin h) : ContDiffOn ℝ ∞ (cols l) O' := (high.1 l).1
  refine ⟨O',op,entry,sub,fun z hz ↦ (atPoint z hz).1,?_,{
    smooth := smooth.mono sub, immersion := imm, gram := gram, position := position,
    rowSmooth := physicalMaterialShapeRow_smooth tensor σ Fc frame identity components,
    onto := fun z hz ↦ (atPoint z hz).2.2.1,
    reading := fun z hz ↦ physicalMaterialShapeRow_read tensor σ Fc frame identity
      ((smooth.mono sub).contDiffAt (op.mem_nhds hz)),
    normal := fun z hz a ↦ (atPoint z hz).2.1 a,
    components := components, rows := ?_, frameSmooth := high.2.1, strengthSmooth := contDiffOn_const,
    inverse := ?_, frameJets := ?_ }⟩
  · intro z hz
    apply Finset.sum_le_sum
    intro l _
    simpa only [nt,one_pow,one_mul] using (low l).2.2 1 le_rfl z hz
  · intro k hk hJ z hz
    have rat := div_nonneg ellNN v.property.le
    have cap : (ell/(v:ℝ))^k ≤ Δ :=
      (pow_le_pow_of_le_one rat ((div_le_one v.property).2 within) hk).trans
        (by simpa only [pow_one] using gain)
    have factor : ell^k=(ell/(v:ℝ))^k*(v:ℝ)^k := by rw [←mul_pow,div_mul_cancel₀ _ v.property.ne']
    change (∑ l:Fin h, ell^k*‖iteratedFDeriv ℝ k (cols l) z‖)≤cost J*Δ
    simp only [cost,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    rw [factor,mul_assoc,mul_comm _ Δ]
    apply mul_le_mul cap _ (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)) (rat.trans gain)
    simpa only [nt] using (high.1 l).2.2 k hJ z hz
  · intro z hz
    have atOwner := price.1 (back z) (reaches hz)
    apply (atPoint z (entry hz)).2.2.2 K _ (coords z hz).2
    rw [metricEq z hz]
    exact ⟨atOwner.1,atOwner.2.1,atOwner.2.2.1,fun k hk ↦ atOwner.2.2.2 k (by omega)⟩
  · intro k hk z hz
    refine ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ellNN within k) (norm_nonneg _)).trans
      (high.2.2.2 k hk z hz),?_⟩
    by_cases zero : k=0
    · subst k
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_const_of_ne zero,Pi.zero_apply,norm_zero,mul_zero]
      exact zero_le_one


/-- On an occupied cell the charged letter chooses the physical room and
the correction-order table supplies the derivatives of the actual divided
map. The observer domain contains the entire closed cell ball. -/
theorem charged_physical_grid_geometry
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (atlas : BufferedScalarAtlas L₁ n M) (windows : MixedPriceGeometry atlas) (J : ℕ) :
    ∃ A : ℝ, 1≤A ∧ ∃ P₀ : ℝ, 0≤P₀ ∧
    ∀ (c:L₁→Model) (s:{u:ℝ // 0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
      (stage:ℕ) (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
      (μ L₀ α₀ low:ℝ) (hμ:0<μ) (one:μ≤1) (hα:0<α₀) (fine:ℝ) (hn:0≤fine)
      (hf:2*fine≤blockExponent stage/4096) (state:PhysicalIterationState (n:=n) (M:=M)),
      PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage J state →
      ∀ (ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
      let site := physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
        stage fine hn hf state ph wv
      ∀ (h:ℕ) (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
        (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
        (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
        (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
        (phase:(ℕ⊕ℕ)→M→ℝ) (wave:(ℕ⊕ℕ)→ℝ) (cover:MixedPrimaryCover (site.withMaterialPhases phase wave) U)
        (src:Fin U.weight.count→FixedGaussianMaterial site) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
        (room:Fin U.weight.count→↥E₀.labels), E₀.ChargedBufferedLayout R cover src geometry room →
      ∀ (w:{u:ℝ // 0<u}), E₀.PhysicalBumps R w → (∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val) →
      ∀ (δ B:ℝ), 1≤B → ChargedAtlasComparisonNear atlas windows δ B →
      (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →
      ∀ (origins:L₁→Model) (b:{u:ℝ // 0<u}) (o:L₁) (idx:Fin n→ℤ),
      (s:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ → B*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ) →
      ∀ (a:Fin U.weight.count), (∃y∈nativeGridPaletteWindow site origins b o idx,
        (site.chart o).symm y∈(site.chart (cover.source a)).symm '' cover.body a) →
      (physicalGridSourceBody atlas c s origins b o idx).Nonempty → 2*materialGridRadius n b≤atlas.radius →
      let i:=room a
      let ob:=site.chart o
      let back:Model→Model:=(site.chart (owner i.val):M→Model) ∘ (ob.symm:Model→M)
      let Z:=Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
      let N:=(R i.val).normal
      let Fc:=site.G ∘ (ob.symm:Model→M)
      let frame:=N.frame ∘ back
      let identity:=fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
      ∀ (t R₀ K:ℝ), 0<t → PurchasedNormalRowBounds N metric J (R i.val).packet.window t R₀ K →
      ∀ (v:{u:ℝ // 0<u}) (ell Δ:ℝ), (v:ℝ)≤1 → (v:ℝ)≤2*t → 0≤ell → ell≤v →
      ell/(v:ℝ)≤Δ → ell≤state.width*state.amplitude^(blocks stage).ε →
      let cost:=fun j : ℕ ↦ ∑l:Fin h, materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*R₀)
      ∃ O:Set Model, IsOpen O ∧ Z⊆O ∧ O⊆ob.target ∧ MapsTo back O (R i.val).active ∧
        (∀z∈O,physicalMaterialShapeRow tensor site.slope Fc frame identity z =
          (N.row (back z)).comp (meanObserverStressMap tensor tensor (fderiv ℝ back z))) ∧
        (∀z∈Z,(∑l:Fin h,‖iteratedFDeriv ℝ 1
          (normalizedNormalShapeRow site.slope Fc (physicalShapeColumns frame identity l)) z‖)≤cost 1) ∧
        PhysicalSourceRowGeometry tensor site.slope Fc frame identity O Z ell Δ J (α₀^2) (max L₀ 1)
          (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) 1 := by
  obtain ⟨A,hA,P₀,hP,paid⟩:=purchased_normal_grid_geometry tensor atlas windows J
  refine ⟨A,hA,P₀,hP,?_⟩
  intro c s small blocks stage g₁ F regular μ L₀ α₀ low hμ one hα fine hn hf state source ph wv site
    h owner H laws bodies r R E₀ U phase wave cover src geometry room layout w bumps wide δ B hB
    compare carried origins b o idx collar mesh a hit occupied observation i ob back Z N Fc frame identity
    t R₀ K ht prices v ell Δ hv flight he within gain smoothing cost
  obtain ⟨V,op,ent,overlap,active,packet,_,visit⟩:=E₀.charged_buffered_grid_material_domain R
    phase wave cover src geometry room layout w bumps wide δ B hB compare carried
    origins b o idx collar mesh a hit occupied observation
  have seen:Z⊆site.obs o:=physicalGrid_closedBall_observed site origins b o idx occupied observation
  have mapPrice:=source.carrier_map_prices small hα o Z Z Subset.rfl seen ell he smoothing
  change ContDiffOn ℝ ∞ Fc Z ∧ (∀z∈Z,Injective (fderiv ℝ Fc z)) ∧
    (∀z∈Z,∀u:Model,α₀^2*‖u‖^2≤‖fderiv ℝ Fc z u‖^2) ∧
    (∀k≤J,∀z∈Z,ell^k*‖iteratedFDeriv ℝ (k+1) Fc z‖≤max L₀ 1) at mapPrice
  have reg:ContMDiff IM 𝓘(ℝ,Target) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun u:Target=>(site.scale:ℝ)⁻¹ • u) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  let Nd:=E₀.collarEquation R i
  have costs:PurchasedNormalRowBounds Nd metric J (R i.val).packet.window t R₀ K:=prices
  have eqm (z:Model) (_:z∈Z):Nd.metric (back z)=metric :=
    congrFun (R i.val).metric_eq (back z)
  obtain ⟨O,openO,whole,sub,row,slope,full⟩:=paid c s small o (owner i.val) site.G reg site.slope h Nd
    metric (R i.val).tensor_eq (R i.val).packet.window V Z t R₀ K ht costs op ent overlap
    (fun _ hz ↦ active hz) (fun _ hz ↦ packet (ent hz)) eqm seen visit v ell Δ α₀ (max L₀ 1)
    hv flight he within gain hα mapPrice.2.2.1 mapPrice.2.2.2
  exact ⟨O,openO,whole,sub.trans (overlap.trans inter_subset_left),fun _ hz ↦ active (sub hz),row,slope,full⟩


/-- Price the original chart row, frame and fixed physical phases. These
are the numerical inputs of the carrier before an occupied word is selected. -/
def measuredGridInverseRates (α₀:{u:ℝ//0<u}) (L₀ shape right frame freq jac:ℝ) (N:ℕ) : MixedInverseRates where
  phase:=Real.toNNReal (freq*jac)
  phaseJet:=Real.toNNReal (freq*jac^(N+1))
  shapeJet:=Real.toNNReal (shape/2)
  kernel:=0
  rightInverse:=Real.toNNReal right
  frame:=Real.toNNReal frame
  strength:=1
  immersion:=⟨(α₀:ℝ)^2,sq_pos_of_pos α₀.property⟩
  position:=Real.toNNReal (max L₀ 1)

def measuredGridKernelCosts (slope freq jac:ℝ) (degree:ℕ) : MaterialGridKernelCosts where
  angles:=Real.toNNReal ((degree:ℝ)*(freq*jac)+1)
  rowSlope:=Real.toNNReal slope
  hessian:=Real.toNNReal (freq*jac^2)

/-- The numerical increases go into the actual rate fields of the carrier.
The original immersion and Gram floor use the prescribed lower bound;
the inverse still acts on the full measured stress row. -/
theorem measured_grid_carrier_rates
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    {h : ℕ} (tensor:S₁ ≃ₗ[ℝ] SymmetricSquare Model) (σ:ℝ) (Fc:Model→Target)
    (frame:Model→CriticalEmbedding.E h→L[ℝ] Target)
    (strength:Model→CriticalEmbedding.E h→L[ℝ] CriticalEmbedding.E h)
    (O Z:Set Model) (ell Δ:ℝ) (positive:0≤Δ) (N degree:ℕ) (α₀:{u:ℝ//0<u})
    (L₀ slope shape right frames freq jac:ℝ)
    (geometry:PhysicalSourceRowGeometry tensor σ Fc frame strength O Z ell (Δ/2) N
      ((α₀:ℝ)^2) (max L₀ 1) shape right frames 1)
    (first:∀z∈Z,(∑l:Fin h,‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow σ Fc (physicalShapeColumns frame strength l)) z‖)≤slope) :
    let rates:=measuredGridInverseRates α₀ L₀ shape right frames freq jac N
    let costs:=measuredGridKernelCosts slope freq jac degree
    freq*jac≤rates.phase ∧ freq*jac^2≤costs.hessian ∧ freq*jac^(N+1)≤rates.phaseJet ∧
      (degree:ℝ)*(freq*jac)+1≤costs.angles ∧
      (∀z∈Z,(∑l:Fin h,‖iteratedFDeriv ℝ 1
        (normalizedNormalShapeRow σ Fc (physicalShapeColumns frame strength l)) z‖)≤costs.rowSlope) ∧
      PhysicalSourceRowGeometry tensor σ Fc frame strength O Z ell (Δ/2) N
        rates.immersion rates.position (2*(rates.shapeJet:ℝ)) rates.rightInverse rates.frame rates.strength := by
  intro rates costs
  refine ⟨Real.le_coe_toNNReal _,Real.le_coe_toNNReal _,Real.le_coe_toNNReal _,Real.le_coe_toNNReal _,
    fun z hz ↦ (first z hz).trans (Real.le_coe_toNNReal _),?_⟩
  have pay : shape≤2*(rates.shapeJet:ℝ) := by
    change shape≤2*(Real.toNNReal (shape/2):ℝ)
    linarith only [Real.le_coe_toNNReal (shape/2)]
  exact { geometry with
    position:=fun k hk z hz ↦ (geometry.position k hk z hz).trans (Real.le_coe_toNNReal _)
    rows:=fun k hk hN z hz ↦ (geometry.rows k hk hN z hz).trans
      (mul_le_mul_of_nonneg_right pay (div_nonneg positive zero_le_two))
    inverse:=fun z hz ↦ (geometry.inverse z hz).trans (Real.le_coe_toNNReal _)
    frameJets:=fun k hk z hz ↦ ⟨((geometry.frameJets k hk z hz).1).trans (Real.le_coe_toNNReal _),
      (geometry.frameJets k hk z hz).2⟩ }


/-- Build the registered carrier with the original divided metric, its
purchased Haar frame and the actual frozen phases. All three inverse-rate
tables are independent of the eventual cell and of the phase word. -/
theorem charged_grid_carrier_from_paid_rows
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    {BIdx F₁ : Type*} [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (J degree h stage:ℕ) (orderPos:1≤J) (par:PhysicalFeedbackParameters n stage)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let T:ℝ:=atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    ∃ A:ℝ,1≤A ∧ ∃ P₀:ℝ,0≤P₀ ∧
      let cost:=fun j:ℕ ↦ ∑l:Fin h,materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*R₀)
      let rates:=measuredGridInverseRates α₀ L₀ (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) value T J
      let budget:=measuredGridKernelCosts (cost 1) value T degree
      ∀(c:L₁→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
        PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage J state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
        state.amplitude≤originalChargedGridRowCap par C →
      ∀(ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
          (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
          (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
          (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
          (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) (d:ℝ),
          let waves:=chargedWaveRegister U.weight.count d later
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase waves
          ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
            (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
            (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) → (∀a,‖(geometry a).2.2‖≤value) →
          ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
            E₀.PhysicalBumps R w → (∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val) →
          ∀(δ B:ℝ), 1≤B → ChargedAtlasComparisonNear atlas windows δ B →
            (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →
          ∀(origins:L₁→Model) (b:{u:ℝ//0<u}) (o:L₁) (idx:Fin n→ℤ),
            (s:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ → B*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ) →
          ∀(a:Fin U.weight.count),(∃z∈nativeGridPaletteWindow site origins b o idx,
            (site.chart o).symm z∈(site.chart (cover.source a)).symm '' cover.body a) →
            (physicalGridSourceBody atlas c s origins b o idx).Nonempty →
            2*materialGridRadius n b≤atlas.radius →
          let i:=room a
          let N:=(R i.val).normal
          let obs:=site.chart o
          let back:Model→Model:=(site.chart (owner i.val):M→Model) ∘ (obs.symm:Model→M)
          let frame:=N.frame ∘ back
          let ident:=fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
          let center:=nativeGridCenter (origins o) b idx
          let row:=physicalMaterialShapeRow tensor site.slope (site.G ∘ (obs.symm:Model→M)) frame ident center
          let palette:=fourierCellPrimaryPalette installed U cover o (nativeGridPaletteWindow site origins b o idx)
          ∀t,0<t → (w:ℝ)≤2*t → PurchasedNormalRowBounds N metric J (R i.val).packet.window t R₀ K →
          ∀(m:(ℕ⊕ℕ)→₀ℤ) (x Δ:ℝ),m∈integerPrimaryWords palette degree →
            (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            state.amplitude^par.detLoss≤(C:ℝ)*Δ → state.amplitude^x≤d^2 →
            let ξ:=chargedObservedFrequency site.chart geometry other obs center
            let nominal:=∑l∈m.support,((m l:ℝ)*(state.amplitude^x/waves l)) • ξ l
            ∀(reference:StrongDual ℝ Model),‖reference‖≤(degree:ℝ)*(value*T) →
              ‖nominal-reference‖≤(budget.spectralFraction tensor dual basis rates:ℝ)*Δ →
            ∀e:row.ker ≃ₗᵢ[ℝ] F₁, 2*Δ≤|(materialGridCenterMatrix tensor dual basis row e reference).det| →
              (materialGridCenterCarrier installed o m x center=Complex.ofRealCLM.comp nominal) ∧
                ∃ data:MaterialGridCarrierSource installed tensor dual basis rates budget J o m center
                  (materialGridRadius n b) x Δ,data.nominal=reference ∧ data.frame=frame ∧
                  data.strength=ident ∧ HEq data.referenceBasis e := by
  intro T
  obtain ⟨A,hA,P₀,hP,geo⟩:=charged_physical_grid_geometry tensor metric atlas windows J
  refine ⟨A,hA,P₀,hP,?_⟩
  intro cost rates budget c s small blocks g₁ F regular μ low hμ one state source std exp cap ph wv site owner H
    laws bodies r R E₀ U src other later d waves phase installed cover geometry room layout named bounded
    w width bumps wide δ B hB compare carried origins b o idx collar mesh a hit occupied seen i N obs back
    frame ident center row palette t ht fit prices m x Δ admitted band reserve widthBand ξ nominal ref refCap
    close e det
  let ell:=Real.sqrt (state.amplitude^x)
  have windows₀:=std.feedback_windows exp par C.property reserve band
  have hpΔ:=windows₀.1
  have limits:0<(w:ℝ) ∧ (w:ℝ)≤1 ∧ ell≤w ∧ ell/(w:ℝ)≤Δ/2:=by
    rw [width]
    exact (originalChargedGridRowCap_spec par C).2.2 state.amplitude state.positive cap Δ x reserve band
  have leΔ:ell≤Δ:=by
    have first:= (div_le_iff₀ w.property).mp limits.2.2.2
    exact first.trans ((mul_le_of_le_one_right (div_nonneg hpΔ.le zero_le_two) limits.2.1).trans
      (half_le_self hpΔ.le))
  obtain ⟨O,op,entry,domain,_,_,slope,full⟩:=geo c s small blocks stage g₁ F regular μ L₀ α₀ low hμ one
    α₀.property par.β par.beta_pos.le par.fine_width state source ph wv h owner H laws bodies r R E₀ U
    phase waves cover src geometry room layout w bumps wide δ B hB compare carried origins b o idx collar mesh
    a hit occupied seen t R₀ K ht prices w ell (Δ/2) limits.2.1 fit (Real.sqrt_nonneg _) limits.2.2.1
    limits.2.2.2 windows₀.2.2.1
  obtain ⟨p₁,p₂,pN,pθ,pr,physical⟩:=measured_grid_carrier_rates tensor site.slope
    (site.G ∘ (obs.symm:Model→M)) frame ident O (Metric.closedBall center (materialGridRadius n b))
    ell Δ hpΔ.le J degree α₀ L₀ (cost 1) (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) value T full slope
  have actual:=E₀.charged_material_grid_source_at_reference R src geometry room other later d cover
    layout named w bumps wide δ B hB compare carried origins b o idx collar mesh degree J m occupied seen
    value nonneg bounded dual basis rates budget orderPos x Δ O frame ident admitted op entry domain
    (limits.2.2.1.trans limits.2.1) leΔ widthBand p₁ p₂ pN pθ
  obtain ⟨same,data,nom,frm,str,_,basisRead⟩:=actual.2 ref refCap close e det pr physical
  exact ⟨same,data,nom,frm,str,basisRead⟩

end FixedSiteMomentPacket
end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
