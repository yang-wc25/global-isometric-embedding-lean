import CriticalEmbedding.Feedback.RegisteredPaidPulseChart

noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 9000
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily
open scoped Manifold
open Installation.PolarGap GlobalEmbedding.NormalPolar SignedPencils.P04
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed weight weak fields B spray q}
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
variable {rawSmooth}
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
local notation "bCount" => «D».beforePulse
local notation "Nrm" => normalSpace (I := IM) f
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "qFrame" => (criticalDim n-n)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "ObsSize" => CriticalEmbedding.E (bCount+1)
local notation "axisWidth" => ((2*n-1)-n)
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "slowΦ" => masterSlowMap (fundedTorusAxis n) raw
open NativeStress.ElectedRows CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

/-- The old reference frames are local.  Their complete output orbit is compact,
including every permutation of the measured slots, so a single operator norm
radius works for arbitrary frames chosen after the material packet. -/
private theorem registered_rank_orbit {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [CompleteSpace A] {N h m₀ : ℕ} {F₀ : M → CriticalEmbedding.E N}
    (href : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E N) ∞ F₀)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E N) F₀ x))
    (c : M) (point : A → Model) (cp : ContDiff ℝ ∞ point)
    (core : Set A) (compact : IsCompact core) (insideChart : MapsTo point core (extChartAt IM c).target)
    (A₀ : A → Fibre →L[ℝ] (CriticalEmbedding.E (m₀+1) × CriticalEmbedding.E N))
    (cA : ContinuousOn A₀ core)
    (full : ∀ w∈core, ∀ x, (extChartAt IM c).symm (point w) = x →
      ∀ names : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin (N-n)),
      ∀ frame : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM) F₀ x,
      Surjective ((completeObservationMap names (normalSpace (I:=IM) F₀ x) frame).comp (A₀ w))) :
    ∃ radius>0, ∀ w∈core, ∀ x, (extChartAt IM c).symm (point w) = x →
      ∀ late : Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin (N-n)),
      ∀ frame : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM) F₀ x,
      ∀ T : Fibre →L[ℝ] CriticalEmbedding.E h,
      ‖T-(completeObservationMap late (normalSpace (I:=IM) F₀ x) frame).comp (A₀ w)‖≤radius → Surjective T := by
  by_cases available : Nonempty (Fin h ≃ Fin m₀ ⊕ (Unit ⊕ Fin (N-n)))
  · let labels := Classical.choice available
    let mat := (extChartAt IM c).symm ∘ point
    let Room := ReferenceOutputRoom F₀ core mat labels
    let Y := CriticalEmbedding.E h
    let D₂ : A → Model →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E (m₀+1) × CriticalEmbedding.E N) :=
      fun _ => 0
    let orbit (room : Room) : Set (Fibre→L[ℝ] Y) :=
      outputOrbitShape (room.shape A₀) '' (room.core ×ˢ orthogonalOutputActions Y)
    have each (room : Room) : IsCompact (orbit room) ∧ ∀ C∈orbit room,Surjective C := by
      let O := room.core ×ˢ orthogonalOutputActions Y
      let op := outputOrbitShape (room.shape A₀)
      have co : ContinuousOn (room.shape A₀) room.core :=
        room.continuousCarrier.clm_comp (cA.mono room.subset)
      have coc : ContinuousOn op O := continuous_snd.continuousOn.clm_comp
        (co.comp continuous_fst.continuousOn (fun p hp => hp.1))
      have kc : IsCompact (op '' O) := (room.compact.prod (isCompact_orthogonalOutputActions (N:=Y))).image_of_continuousOn coc
      have ko : ∀ T∈op '' O,Surjective T := by
        rintro _ ⟨⟨w,T⟩,⟨hw,hT⟩,rfl⟩
        have same := room.same w hw w (by simpa only [dist_self] using room.positive.le)
        have onto : Surjective (room.shape A₀ w) :=
          full w (room.subset hw) (room.base w) same.symm labels (room.frame (room.base w))
        let iso : Y→ₗᵢ[ℝ] Y := ⟨T.toLinearMap,hT⟩
        exact ((LinearMap.injective_iff_surjective (f:=T.toLinearMap)).mp iso.injective).comp onto
      exact ⟨kc,ko⟩
    obtain ⟨I,cover⟩ := finite_actual_reference_rooms (f:=F₀) href imm c point cp core compact insideChart labels
    let family := ⋃ s : I,orbit s.val
    have kc : IsCompact family := isCompact_iUnion (fun s : I => (each s.val).1)
    let U : Set (Fibre →L[ℝ] Y) := {T | Surjective T}
    have op : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
    have sub : family ⊆ U := by
      intro T hT
      obtain ⟨s,inside⟩ := mem_iUnion.mp hT
      exact (each s.val).2 T inside
    obtain ⟨r,hr,keep⟩ := kc.exists_cthickening_subset_open op sub
    refine ⟨r,hr,?_⟩
    intro w hw x hx late frame T close
    subst x
    obtain ⟨room,member,hit⟩ := cover w hw
    obtain ⟨L,hL,same,_⟩ := room.late_pair A₀ D₂ w hit late frame
    have included : (completeObservationMap late (normalSpace (I:=IM) F₀ (mat w)) frame).comp (A₀ w) ∈ family := by
      apply mem_iUnion.mpr
      exact ⟨⟨room,member⟩,⟨(w,L),⟨hit,hL⟩,same⟩⟩
    exact keep (Metric.mem_cthickening_of_dist_le T _ _ _ included (by simpa only [dist_eq_norm] using close))
  · refine ⟨1,zero_lt_one,?_⟩
    intro w hw x hx late
    exact (available ⟨late⟩).elim

include rawSmooth in
/-- At *every* point of the original chart and every pair of angular and
pulse parameters the complete packet is onto.  We first solve the held
coordinates, then use the elected physical residual on precisely their kernel. -/
theorem registered_packet_full_rank
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : ElectedFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (c x : M) (hx : x∈(extChartAt IM c).source) (a : Fin (n/20) → ℝ) (t : ℝ)
    (names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Fin axisWidth))
    (unit : CriticalEmbedding.E axisWidth ≃ₗᵢ[ℝ] Nrm x) :
    let packet := freeMaterialPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h y => (fields.2.1 h y).2) radius₁ B spray q c
    let join := joinPacketOperators (P₀:=ObsSize) (W₀:=Amb)
      (chartMaterialStressFrame tensor basis₀ c).symm.toContinuousLinearMap
    Surjective ((completeObservationMap names (Nrm x) unit).comp
      (join (packet (extChartAt IM c x,a,t)))) := by
  intro packet join
  let e := extChartAt IM c
  let bounded := fun h y => (fields.2.1 h y).2
  let pulse := fun y : M => weightPulseMark (fun i => weight i y) (fun i => bounded i y) t
  let time := fun y : M => freePacketTime weight bounded (y,t)
  let decode := frameRawDecode (n:=n) q
  let φ := fun i => (a i : Real.Angle)
  let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (x,φ,pulse x)
  let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
  let cols := fun l => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
    orderₚ radius₁ B spray decode time l x
  let R := originalFourierResidual (I:=IM) «D» raw z sf ds x (fun l => (cols l).toLinearMap) φ
  have held : ExactHeldMap n G := ((geom.choose_spec.2.2.1 mark).1).1
  have agree : R.domRestrict G.ker =
      (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B decode mark).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1
      radius₁ B spray decode pulse x φ
  have onto : Surjective (R.domRestrict G.ker) := by
    rw [agree]
    exact (rot.2.1 mark).2
  have row := packetStratumRows_onto names unit G R held.1 onto
  let H₁ := nativeIntegerHeldChart basis₀ c «D» raw z m ρ θ d ds δ C code ε
  let H₂ := rotatedChartResidual «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray decode time basis₀ c
  have original : packet (e x,a,t) = (H₁ (e x,a,(pulse x).val),H₂ (e x,a,0)) := by
    apply Prod.ext
    · change H₁ (e x,a,(pulse (e.symm (e x))).val)=_
      rw [e.left_inv hx]
    · apply Finset.sum_congr rfl
      intro l _
      rfl
  have pair (Q : Fibre) :
      let T := (originalChartTensorEquiv tensor hx).symm Q
      join (packet (e x,a,t)) Q = ((EuclideanSpace.equiv (Fin (bCount+1)) ℝ).symm (G T),(R T).val) := by
    intro T
    let y := (chartMaterialStressFrame tensor basis₀ c).symm Q
    have co : T=originalStressFrame basis₀ c x hx y := chartMaterialStressFrame_inverse tensor basis₀ hx Q
    rw [original,co]
    apply Prod.ext
    · ext i
      exact nativeIntegerHeldChart_original basis₀ c «D» raw z m ρ θ d ds δ C code ε rawSmooth solved.2.1 x hx a (pulse x) y i
    · exact rotatedChartResidual_original «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray decode
        time basis₀ c rawSmooth x hx a 0 y
  intro v
  obtain ⟨Q,hQ⟩ := row ((EuclideanSpace.equiv (Fin qFrame) ℝ) v)
  refine ⟨originalChartTensorEquiv tensor hx Q,?_⟩
  change completeObservationMap names (Nrm x) unit (join (packet (e x,a,t)) _) = v
  rw [pair,(originalChartTensorEquiv tensor hx).symm_apply_apply,completeObservationMap_on_packet,hQ,
    (EuclideanSpace.equiv (Fin qFrame) ℝ).symm_apply_apply]

include rawSmooth in
/-- This allowance precedes all scales and the terminal held price.  It applies
in particular to pulse = (p:ℝ)⁻¹ * (recipe held).pulsePhase x for every p
and held.  The names and the reference normal coordinates are also late. -/
theorem registered_pulse_full_rank (ag : BufferedScalarAtlas «ι» n M)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (basis₀ : Module.Basis (Fin n) ℝ Model)
    (chart : «ι»→M) (charts : ∀ i,(ag.chart i).toPartialEquiv=extChartAt IM (chart i))
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : ElectedFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (smoothWeight : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    ∃ tol>0,∀ i x,x∈originalCutoffBody ag chart i → ∀ (e₀:FiniteInstallationFamily.Scale) (pulse : ℝ)
      (names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Fin axisWidth))
      (unit : CriticalEmbedding.E axisWidth ≃ₗᵢ[ℝ] Nrm x),
      let e := extChartAt IM (chart i)
      let u₀ := e x
      let mark := (u₀,centeredMaterialAngle slowΦ (e₀:ℝ) x,pulse)
      let packet := freeMaterialPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i)
      let join := joinPacketOperators (P₀:=ObsSize) (W₀:=Amb)
        (chartMaterialStressFrame tensor basis₀ (chart i)).symm.toContinuousLinearMap
      let carrier := completeObservationMap names (Nrm x) unit
      let row := carrier.comp (join (packet mark))
      ∀ T : Fibre→L[ℝ] ObsOut,‖T-row‖≤tol → Surjective T := by
  let packet (i:«ι») := freeMaterialPacket basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i)
  let join (i:«ι») := joinPacketOperators (P₀:=ObsSize) (W₀:=Amb)
        (chartMaterialStressFrame tensor basis₀ (chart i)).symm.toContinuousLinearMap
  have valid (i:«ι») : tsupport (ag.cutoff i) ⊆ (extChartAt IM (chart i)).target := by
    simpa only [←charts i] using ag.supportCutoff i
  have room (i:«ι») : ∃ r>0,∀ x∈originalCutoffBody ag chart i,
      ∀ (e₀:FiniteInstallationFamily.Scale) (pulse:ℝ)
        (names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Fin axisWidth))
        (unit : CriticalEmbedding.E axisWidth ≃ₗᵢ[ℝ] Nrm x),
      let mark := (extChartAt IM (chart i) x,centeredMaterialAngle slowΦ (e₀:ℝ) x,pulse)
      let row := (completeObservationMap names (Nrm x) unit).comp (join i (packet i mark))
      ∀ T : Fibre→L[ℝ] ObsOut,‖T-row‖≤r → Surjective T := by
    let e := extChartAt IM (chart i)
    have compact := originalCutoffBody_compact ag chart i (valid i)
    have inside := originalCutoffBody_source ag chart i (valid i)
    have core := compact.image_of_continuousOn
      ((continuousOn_extChartAt (I:=IM) (chart i)).mono inside)
    have sub : e '' originalCutoffBody ag chart i ⊆ e.target := by
      rintro _ ⟨x,hx,rfl⟩
      exact e.map_source (inside hx)
    have smooth := freeMaterialPacket_smooth basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i)
      smoothWeight rawSmooth hd hsf hds solved.2.1
    have per := freeMaterialPacket_periodic basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun h x => (fields.2.1 h x).2) radius₁ B spray q (chart i)
    let V := (Fin (n/20)→ℝ)
    let H := Model×V×ℝ
    let K := (e '' originalCutoffBody ag chart i) ×ˢ (Metric.closedBall (0:V) Real.pi ×ˢ Icc (-Real.pi) Real.pi)
    have hk : IsCompact K := core.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
    let P := fun w : H => join i (packet i w)
    have co : ContinuousOn P K :=
      ((join i).continuous.comp_continuousOn smooth.continuousOn).mono (fun _ h => ⟨sub h.1,mem_univ _⟩)
    have full : ∀ w∈K, ∀ x,e.symm w.1=x →
        ∀ names : Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Fin axisWidth),
        ∀ unit : CriticalEmbedding.E axisWidth ≃ₗᵢ[ℝ] Nrm x,
        Surjective ((completeObservationMap names (Nrm x) unit).comp (P w)) := by
      rintro ⟨u,a,t⟩ ⟨⟨x₀,hx₀,rfl⟩,_⟩ x hx names unit
      change e.symm (e x₀) = x at hx
      rw [e.left_inv (inside hx₀)] at hx
      subst x
      exact registered_packet_full_rank (spray:=spray) (fields:=fields) (rawSmooth:=rawSmooth)
        tensor basis₀ g refImm rad geom rot solved (chart i) x₀ (inside hx₀) a t names unit
    obtain ⟨price,hprice,pay⟩ := registered_rank_orbit (h:=qFrame) refSmooth refImm
      (chart i) (Prod.fst : H→Model) contDiff_fst K hk (fun _ hy => sub hy.1) P co full
    refine ⟨price,hprice,?_⟩
    intro x hx e₀ pulse names unit mark row T close
    have angles : centeredMaterialAngle slowΦ (e₀:ℝ) x∈Metric.closedBall (0 : Fin (n/20) → ℝ) Real.pi := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound slowΦ (e₀:ℝ) x
    let a := centeredMaterialAngle slowΦ (e₀:ℝ) x
    let s := (pulse:Real.Angle).toReal
    obtain ⟨k,hk₁⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (show (pulse:Real.Angle)=(s:Real.Angle) from (Real.Angle.coe_toReal _).symm)
    have eq : pulse = s + (k:ℝ)*(2*Real.pi) := by
      rw [mul_comm (k:ℝ)]
      linarith only [hk₁]
    have small : (e x,a,s)∈K :=
      ⟨⟨x,hx,rfl⟩,angles,(Real.Angle.neg_pi_lt_toReal (pulse:Real.Angle)).le,
        Real.Angle.toReal_le_pi (pulse:Real.Angle)⟩
    have shift : packet i mark = packet i (e x,a,s) := by
      change packet i (e x,a,pulse) = _
      rw [eq]
      exact (per (e x) a).int_mul k s
    apply pay (e x,a,s) small x (e.left_inv (inside hx)) names unit T
    change ‖T-(completeObservationMap names (Nrm x) unit).comp (join i (packet i (e x,a,s)))‖≤price
    rw [←shift]
    exact close
  choose price posPrice pay using room
  obtain ⟨tol,htol,payAll⟩ := positive_floor_on_finset price posPrice Finset.univ
  refine ⟨tol,htol,?_⟩
  intro i x hx e₀ pulse names unit e u₀ mark packet₀ join₀ carrier row T close
  exact pay i x hx e₀ pulse names unit T (close.trans (payAll i (Finset.mem_univ i)))

#print axioms registered_packet_full_rank
#print axioms registered_pulse_full_rank
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
