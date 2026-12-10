import CriticalEmbedding.Coefficients.NativeElectedFourierDebit
import CriticalEmbedding.Coefficients.OriginalPulsePacketElection

/-! The terminal table is pulled to each actual material chart with the
same coefficients and phase readings as its global version. The
installed acceleration separates there into the original masked
normal residual and all measured master rows. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f


open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "Label" => Fin (4*n)


local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

variable (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)

variable (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) (pulse : M → Icc (0:ℝ) 1)
local notation "cols" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray q pulse
local notation "Tmat" => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray q pulse
local notation "angles" s:arg x:arg => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x
local notation "res" x:arg s:arg => originalFourierResidual (I := IM) «D» raw z sf ds x
  (fun l => ContinuousLinearMap.toLinearMap (cols l x)) (angles s x)

/-- Pull back the elected table along the chart itself. Its row vectors
and real slow phases agree as functions on the entire chart model. -/
def electedChartFourier {X : Type*} (point : X → M) :
    TerminalFourierData (Register n) (OldLabel n) (PublicMode n) X (fun x => Nrm (point x)) :=
  {nativeFourierTable «D» raw z seed point with
    cosAccel := fun i x => (Tmat).cosAccel i (point x)
    sinAccel := fun i x => (Tmat).sinAccel i (point x)}

local notation "chartTable" chartPoint:arg => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray q pulse chartPoint

/-- Both harmonic accelerations of the elected table at positive or
negative phase on the original material point. -/
def electedPacketWave (s : ℝ) (x : M) (l : OldLine n) : Nrm x :=
  trigWave Finset.univ TerminalFourierData.harmonicOrder ((Tmat).cosAccel l x) ((Tmat).sinAccel l x)
    (fun k => (k : ℝ)*((Tmat).read ((Tmat).residualRow l) x/s))

local notation "wave" s:arg x:arg l:arg => electedPacketWave «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray q pulse s x l

theorem electedPacketWave_original (s : ℝ) (x : M) (l : OldLine n) :
    wave s x l=terminalFourierVector z (fun j => (cols j x).toLinearMap) (angles s x) l :=
  electedFourierTable_wave «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray q pulse x s l

set_option backward.isDefEq.respectTransparency false in
theorem electedPacket_primitive (s : ℝ) {c x : M} (hx : x∈(extChartAt IM c).source)
    (h : Fin ((n+1).choose 2)) :
    (res x s) (originalPrimitiveStress (I := IM) b hx h)=
      ∑ l,(installedOptionalMask «D» sf ds l x *
        materialSquareRow ((materialCoframe (I := IM) b hx).equivFun (terminalCovector «D» raw z x l)) h) • wave s x l := by
  rw [originalPrimitive_residual]
  simp only [residualPrimitiveColumn,electedPacketWave_original] <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem electedPacket_products (s : ℝ) (x : M) (v w : TangentSpace IM x) :
    (res x s) (stressProductProbe (I := IM) x v w)=∑ l,
      (terminalCovector «D» raw z x l v*terminalCovector «D» raw z x l w*installedOptionalMask «D» sf ds l x) •
        wave s x l := by
  rw [originalFourierResidual_apply]
  simp only [originalSquare_product,electedPacketWave_original]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (installedOptionalMask «D» sf ds i x)]

variable (ordinaryRatio : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio strength : ℝ) (pulseAmp pulseEnergy : M → ℝ)
local notation "fourParts" => electedSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord radius ordinaryRatio
  pulseRatio terminalRatio strength pulseAmp pulseEnergy pulse
local notation "layout₀" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "recv" => fundedReceiver «D».name
local notation "detector" => restoredMasterCode z «D».name recv (rowCode code)

private theorem electedUnivSubtypeSum {ι V : Type*} [Fintype ι] [AddCommMonoid V]
    (s : Finset ι) (hs : s = Finset.univ) (v : ι → V) :
    (∑ i : ↥s, v i.val) = ∑ i, v i := by
  subst s
  exact Finset.sum_coe_sort Finset.univ v

private theorem electedWeightedMasterSum {I S E K V : Type*}
    [Fintype I] [Fintype E] [Fintype K] [AddCommMonoid V] [Module ℝ V]
    (sites : I → Finset S) (m : I → S → E → K → ℝ) (a : I → V) (t : I → ℝ)
    (h : ∀ i, (∑ j ∈ sites i, ∑ e, ∑ k, m i j e k) = t i) :
    (∑ i, ∑ j ∈ sites i, ∑ e, ∑ k, m i j e k • a i) = ∑ i, t i • a i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← h i]
  simp only [Finset.sum_smul]

private theorem electedPlacedSum {ι V W : Type*} [Fintype ι]
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]
    (A : V →ₗ[ℝ] W) (c : ι → ℝ) (v : ι → V) (t : V)
    (h : t = ∑ i, c i • v i) : (∑ i, c i • A (v i)) = A t := by
  rw [h, map_sum]
  simp only [map_smul]

private theorem electedMasterScalar (a₁ a₂ cutoff co detectorGain : ℝ) :
    a₁ * a₂ * cutoff * co * (-detectorGain) =
      cutoff * detectorGain * (-co * (a₁ * a₂)) := by
  ring

private def packetColumnsChart
    (W : OldLine n → (x : M) → FourEnergy →L[ℝ] Nrm x) {X : Type*} (point : X → M) :
    TerminalFourierData (Register n) (OldLabel n) (PublicMode n) X (fun x => Nrm (point x)) :=
  {nativeFourierTable «D» raw z seed point with
    cosAccel := fun i x => pairCos (W i (point x))
    sinAccel := fun i x => pairSin (W i (point x))}

local notation "chartOf" W:arg pt:arg => packetColumnsChart «D» raw z seed W pt

private def packetColumnsWave
    (W : OldLine n → (x : M) → FourEnergy →L[ℝ] Nrm x)
    (s : ℝ) (x : M) (l : OldLine n) : Nrm x :=
  trigWave Finset.univ TerminalFourierData.harmonicOrder (pairCos (W l x)) (pairSin (W l x))
    (fun k => (k : ℝ)*((chartOf W id).read ((chartOf W id).residualRow l) x/s))

local notation "fieldWave" W:arg s:arg x:arg l:arg => packetColumnsWave «D» raw z seed W s x l

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem packet_acceleration_of_columns
    (W : OldLine n → (x : M) → FourEnergy →L[ℝ] Nrm x)
    (hW : ∀ (s : ℝ) (x : M) (v w : TangentSpace IM x),
      originalFourierResidual (I := IM) «D» raw z sf ds x
        (fun l => (W l x).toLinearMap) (angles s x) (stressProductProbe (I := IM) x v w) =
        ∑ l, (terminalCovector «D» raw z x l v * terminalCovector «D» raw z x l w *
          installedOptionalMask «D» sf ds l x) • fieldWave W s x l)
    {N : ℕ} (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (c : M) (center : Model) (s : {r : ℝ // 0<r}) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (p : Icc lo hi)
    (place : (r : Model) → Nrm ((extChartAt IM c).symm r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (axis : Fin («D».beforePulse+1) → Model → EuclideanSpace ℝ (Fin N)) :
    let point := (extChartAt IM c).symm
    let r := center+(s:ℝ) • y
    let x := point r
    let hx : x∈(extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe (I := IM) x (tangent v) (tangent w)
    let T := chartOf W point
    let H := materialChartDebit fourParts point
    let mark : PaidMark n M lo hi := (x,angles s x,p)
    let L := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let coeff : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (W l x).toLinearMap
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x coeff mark.2.1
    let solved (i : Fin («D».beforePulse+1)) (u : M) := solvedScalarFamily layout₀ ds base₀ ε u i
    installedAcceleration T H place axis center s y v w = place r (R Q) +
      ∑ i, (L Q i - pulseDiagonal (Fin.last «D».beforePulse) p.val i *
        originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q) • axis i r := by
  classical
  intro point r x hx tangent Q T H mark L coeff R solved
  let α (l : OldLine n) := installedOptionalScalar «D» raw z l
  let φ (e : PublicMode n) (k : Fin 3) := (chartOf W id).read ((chartOf W id).masterRow (e,k))
  have oldPhase (l : OldLine n) : T.read (T.residualRow l) = α l ∘ point :=
    funext fun t => nativeFourierTable_old_phase «D» raw z seed point l t
  have masterPhase (e : PublicMode n) (k : Fin 3) :
      T.read (T.masterRow (e,k))=φ e k ∘ point := rfl
  have oldRead (l : OldLine n) (u : Model) : fderiv ℝ (T.read (T.residualRow l)) r u =
      terminalCovector «D» raw z x l (tangent u) := by
    rw [oldPhase]
    exact material_chart_read c hy _ (installedOptionalScalar_smooth «D» raw z hf l) u
  have masterRead (e : PublicMode n) (k : Fin 3) (u : Model) : fderiv ℝ (T.read (T.masterRow (e,k))) r u =
      mvfderiv IM (φ e k) x (tangent u) := by
    rw [masterPhase]
    exact material_chart_read c hy _ (primitive_master_provider_smooth «D» raw z seed pulse 0 hf e k) u
  let weak (l : OldLine n) := (terminalCovector «D» raw z x l (tangent v) * terminalCovector «D» raw z x l (tangent w) *
    installedOptionalMask «D» sf ds l x) • place r (fieldWave W s x l)
  have weakSum : (∑ l, weak l) = place r (R Q) :=
    electedPlacedSum (place r).toLinearMap
      (fun l => terminalCovector «D» raw z x l (tangent v) *
        terminalCovector «D» raw z x l (tangent w) * installedOptionalMask «D» sf ds l x)
      (fun l => fieldWave W s x l) (R Q)
      (hW s x (tangent v) (tangent w))
  let master (i : Fin («D».beforePulse+1)) (site : RetainedSite n («D».beforePulse+1)) (e : PublicMode n) (k : Fin 3) :=
    d site x * (δ * (if recv i=e.1 then C.mulVec (detector i) e.2 else 0)) *
      packetMasterStress «D» raw z seed pulse 0 s x e k Q
  have masterSum (i : Fin («D».beforePulse+1)) :
      (∑ site ∈ Finset.univ.filter (fun t => upperSiteLabel t=i), ∑ e : PublicMode n, ∑ k, master i site e k) =
      L Q i - pulseDiagonal (Fin.last «D».beforePulse) p.val i * originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q := by
    have hi := original_held_packet_columns «D» raw z seed ds pulse 0 m ρ θ d δ C code ε s x p i Q
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hi.symm))
  have regroup (F : Fin («D».beforePulse+1) → RetainedSite n («D».beforePulse+1) →
      PublicMode n → Fin 3 → EuclideanSpace ℝ (Fin N)) :
      (∑ e : InstalledPacket.MasterEntry H, F e.1 e.2.1 e.2.2.1 e.2.2.2) =
        ∑ i, ∑ site ∈ Finset.univ.filter (fun t => upperSiteLabel t=i),
          ∑ md : PublicMode n, ∑ k, F i site md k := by
    as_aux_lemma => exact sum_master_entries H F
  unfold installedAcceleration
  apply congrArg₂ (·+·)
  · as_aux_lemma =>
      calc
        _ = ∑ l : ↥H.residual, weak l := by
          apply Finset.sum_congr rfl
          intro l _
          change ((fderiv ℝ (T.read (T.residualRow ↑l)) r) v * (fderiv ℝ (T.read (T.residualRow ↑l)) r) w *
            H.residualMask ↑l r) • place r (fieldWave W s x ↑l) = weak ↑l
          exact congrArg₂ (fun a b : ℝ => (a*b*installedOptionalMask «D» sf ds (l : OldLine n) x) •
            place r (fieldWave W s x (l : OldLine n))) (oldRead l v) (oldRead l w)
        _ = ∑ l, weak l := electedUnivSubtypeSum H.residual rfl weak
        _ = _ := weakSum
  · as_aux_lemma =>
      calc
        _ = ∑ e : InstalledPacket.MasterEntry H, master e.1 e.2.1 e.2.2.1 e.2.2.2 • axis e.1 r := by
          apply Finset.sum_congr rfl
          intro e _
          let i : Fin («D».beforePulse+1) := e.1
          let site : RetainedSite n («D».beforePulse+1) := e.2.1
          let mode : PublicMode n := e.2.2.1
          let k : Fin 3 := e.2.2.2
          apply congrArg (fun t : ℝ => t • axis i r)
          change fderiv ℝ (T.read (T.masterRow (mode,k))) r v * fderiv ℝ (T.read (T.masterRow (mode,k))) r w *
            d site x * Real.cos (T.read (T.masterRow (mode,k)) r / (s:ℝ)) *
            (-(δ*(if recv i=mode.1 then C.mulVec (detector i) mode.2 else 0))) = master i site mode k
          rw [masterRead,masterRead,masterPhase]
          change _ = d site x * (δ*(if recv i=mode.1 then C.mulVec (detector i) mode.2 else 0)) *
            (-Real.cos (φ mode k x/(s:ℝ)) * originalSquare (I := IM) x (mvfderiv IM (φ mode k) x)
              (stressProductProbe (I := IM) x (tangent v) (tangent w)))
          rw [originalSquare_product]
          dsimp only [Function.comp_apply]
          exact electedMasterScalar _ _ _ _ _
        _ = ∑ i, ∑ site ∈ Finset.univ.filter (fun t => upperSiteLabel t=i),
            ∑ e : PublicMode n, ∑ k, master i site e k • axis i r :=
          regroup (fun i site e k => master i site e k • axis i r)
        _ = _ := electedWeightedMasterSum
          (fun i => Finset.univ.filter (fun t => upperSiteLabel t=i)) master
          (fun i => axis i r) _ masterSum

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every original chart product reads the four modes on the newly
selected base field, with the two held primary differentials and
their sum carrying the actual restored detector code. -/
theorem electedAcceleration_original_products {N : ℕ} (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (c : M) (center : Model) (s : {r : ℝ // 0<r}) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (p : Icc lo hi)
    (place : (r : Model) → Nrm ((extChartAt IM c).symm r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (axis : Fin («D».beforePulse+1) → Model → EuclideanSpace ℝ (Fin N)) :
    let point := (extChartAt IM c).symm
    let r := center+(s:ℝ) • y
    let x := point r
    let hx : x∈(extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe (I := IM) x (tangent v) (tangent w)
    let T := chartTable point
    let H := materialChartDebit fourParts point
    let mark : PaidMark n M lo hi := (x,angles s x,p)
    let L := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let coeff : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (cols l x).toLinearMap
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x coeff mark.2.1
    let solved (i : Fin («D».beforePulse+1)) (u : M) := solvedScalarFamily layout₀ ds base₀ ε u i
    installedAcceleration T H place axis center s y v w = place r (R Q) +
      ∑ i, (L Q i - pulseDiagonal (Fin.last «D».beforePulse) p.val i *
        originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q) • axis i r := by
  exact packet_acceleration_of_columns («D» := «D») (raw := raw) (z := z) (m := m)
    (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ)
    (C := C) (code := code) (seed := seed) (ord := ord) (radius := radius)
    (pulse := pulse) (ordinaryRatio := ordinaryRatio) (pulseRatio := pulseRatio)
    (terminalRatio := terminalRatio) (strength := strength)
    (pulseAmp := pulseAmp) (pulseEnergy := pulseEnergy) cols
    (electedPacket_products «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray q pulse)
    hf c center s y v w hy p place axis

set_option maxHeartbeats 900000 in
/-- Restoring the preceding solved diagonal to the genuine terminal
packet gives the original measured tensor family Γ and the selected
four-harmonic residual in their respective target placements. -/
theorem electedAcceleration_gamma {N : ℕ} (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (c : M) (center : Model) (s : {r : ℝ // 0<r}) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (p : Icc lo hi)
    (place : (r : Model) → Nrm ((extChartAt IM c).symm r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (axis : Fin («D».beforePulse+1) → Model → EuclideanSpace ℝ (Fin N)) :
    let point := (extChartAt IM c).symm
    let r := center+(s:ℝ) • y
    let x := point r
    let hx : x∈(extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe (I := IM) x (tangent v) (tangent w)
    let T := chartTable point
    let H := materialChartDebit fourParts point
    let mark : PaidMark n M lo hi := (x,angles s x,p)
    let Γ := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark
    let coeff : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun l => (cols l x).toLinearMap
    let R := originalFourierResidual (I := IM) «D» raw z sf ds x coeff mark.2.1
    let solved (i : Fin («D».beforePulse+1)) (u : M) := solvedScalarFamily layout₀ ds base₀ ε u i
    let diagonal (i : Fin («D».beforePulse+1)) := pulseDiagonal (Fin.last «D».beforePulse) p.val i *
      originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q
    installedAcceleration T H place axis center s y v w + (∑ i, diagonal i • axis i r) =
      place r (R Q) + ∑ i, Γ i (tangent v) (tangent w) • axis i r := by
  intro point r x hx tangent Q T H mark Γ coeff R solved diagonal
  let L := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
  have h := electedAcceleration_original_products «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray q pulse
    ordinaryRatio pulseRatio terminalRatio strength pulseAmp pulseEnergy hf c center s y v w hy p place axis
  have idn : installedAcceleration T H place axis center s y v w =
      place r (R Q) + ∑ i, (L Q i - diagonal i) • axis i r := h
  rw [idn,add_assoc,← Finset.sum_add_distrib]
  apply congrArg (place r (R Q) + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_smul,sub_add_cancel]
  exact congrArg (fun t : ℝ => t • axis i r)
    (native_original_products «D» raw hf z m ρ θ d ds δ C code ε mark (tangent v) (tangent w) i)

#print axioms electedPacket_primitive
#print axioms electedAcceleration_gamma

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
