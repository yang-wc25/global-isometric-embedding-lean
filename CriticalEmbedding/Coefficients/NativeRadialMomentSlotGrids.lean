import CriticalEmbedding.Coefficients.NativeFixedSiteMomentAtoms
import CriticalEmbedding.Coefficients.NativeChargedPhaseObservation

/-!
# Unit Radial Moment Slots & Joint Radial Moment Grids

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
open scoped NativeRadialOperators
open IsManifold

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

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

/-- At one charged site the actual radial cubature and its original Gaussian family
have the same angular law. All observation derivatives keep the selected nodes fixed. -/
theorem ReachedGaussianPartition.unit_radial_moment_slot
    (order:ℕ) (i:↥Eᵣ.labels) (a:Fin (Rᵣ i.val).packet.count)
    (cut:(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:(Rᵣ i.val).packet.PolynomialGaussianBounds (Rᵣ i.val).packet.samplingRadius rate value)
    (arity:Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:(Rᵣ i.val).packet.arity=fun j=>arity j+1)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:Eᵣ.admitsBand Rᵣ order par x h i a) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (degree slots m:ℕ) (cost coord:ℝ)
    (paid:(Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (one:1≤coord)
    (forward:‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖≤coord)
    (rule:RadialFixedMomentPacket arity degree slots) :
    let P:=(Rᵣ i.val).packet
    let read:=radialMomentCommonRead P.sheet P.arity arity selected
    let G:=Eᵣ.gaussian Rᵣ order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (Eᵣ.unitPacket Rᵣ order i a)
    let actual:=originalPositionMenu Q a unit
    let d:=Real.sqrt (h^x)
    let J:=degree+1+m
    let gain:=max 1 (P.density a:ℝ)
    let profile:=2*gain*groundParameterPrice rate value positive ν (physical_band_radius par band).1 test slot J 0
    let fee:=(radialMomentHaar arity).real univ*
      (2*(m.factorial:ℝ)*((J.factorial:ℝ)*profile*(max 1 cost)^J*coord^J)*
        coord^(degree+1)/(degree.factorial:ℝ))
    ∀c∈(Eᵣ.equation Rᵣ i).domain,∀Y:Model,
      let observed:=fun θ:P.commonBody=>iteratedFDeriv ℝ m
        (fun z:Model=>cutTranslatedPacketSlot actual slot (h^par.β) ((θ.val,(d,c)),d⁻¹ • (z-c))) (c+d • Y)
      (h^x)^m*‖rule.atoms.read (fun θ=>observed (read θ))-∫θ,observed θ ∂G.law₀‖≤
        d^m*(fee*P.samplingRadius^(degree+1)*Real.exp (-(rate/2)*‖Y‖^2)) := by
  classical
  intro P read G ν Q unit actual d J gain profile fee c hc Y observed
  have sameLaw:MeasurePreserving read (radialMomentHaar arity) G.law₀ :=
    radialMomentCommonRead_law P.sheet P.arity arity selected
  have coordinate (θ:radialMomentBody arity) :
      radialMomentSheetProjection a (congrFun selected a) θ.val=(read θ).val a :=
    (radialMomentSheet_cast a (congrFun selected a) θ.val).trans
      (radialMomentCommonRead_coordinate P.sheet P.arity arity selected θ a).symm
  let jets:=fun θ:radialMomentBody arity=>observed (read θ)
  rw [←sameLaw.integral_comp' observed]
  change (h^x)^m*‖rule.atoms.read jets-∫θ,jets θ ∂(radialMomentHaar arity)‖≤_
  let density:ℝ:=P.density a
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have legal:d∈Ioc (0:ℝ) 1:=⟨dd,admitted.1⟩
  have window:c∈P.window:=(Rᵣ i.val).subset hc
  let response:=groundFixedWidthSlot rate value positive slot (d^ν) d density gain
  obtain ⟨smooth,pricePos,charged⟩:=groundFixedWidthSlot_prices rate value positive
    ν (physical_band_radius par band).1 test slot J d legal density gain gp
  let tail:=Real.exp (-(rate/2)*‖Y‖^2)
  have densityBound:|density|≤gain:=by dsimp only [density]; rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact le_max_right _ _
  have price (θ:radialMomentBody arity) (t:ℝ) (ht:t∈Icc (0:ℝ) P.samplingRadius) (k:ℕ) (hk:k≤J):
      let mark:=P.sheetPolynomial a 1 (c,(P.original a).offset c+t • (read θ).val a) d
      ‖iteratedFDeriv ℝ k response ((mark.frequency,(mark.damping,(mark.chirp,
        (mark.realCoeff 0,mark.imagCoeff 0)))),Y)‖≤profile*tail:=by
    intro mark
    obtain ⟨floor,size⟩:=early c window a t ht ⟨(read θ).val a,(read θ).property a (mem_univ a)⟩ d
    let marked:PolynomialMark (Fin 1) n (criticalDim n):={mark with weight:=density}
    have member:=normalizedGroundParameter_mem gain rate value marked gp
      (by change |d|≤1;rw [abs_of_pos dd];exact legal.2) densityBound size floor
    exact charged _ member Y k hk
  let marked:=fun θ:radialMomentBody arity=>P.sheetPolynomial a 1
    (c,(P.original a).offset c+P.samplingRadius • (read θ).val a) d
  let offsetJets:=fun θ:radialMomentBody arity=>
    let g:=marked θ
    iteratedFDeriv ℝ m (fun u:Model=>response ((g.frequency,(g.damping,(g.chirp,
      (g.realCoeff 0,g.imagCoeff 0)))),u)) Y
  have cubature:=paid.radial_moment_response rule a (congrFun selected a)
    (fun _ hθ=>hθ) c window d coord one forward backward response smooth Y (profile*tail)
    (mul_nonneg pricePos.le (Real.exp_pos _).le)
    (fun θ t ht k hk=>by simpa only [coordinate] using price θ t ht k hk)
  simp only [coordinate] at cubature
  change ‖rule.atoms.read offsetJets-∫θ,offsetJets θ ∂(radialMomentHaar arity)‖≤_ at cubature
  have step:=Eᵣ.sharedTargets Rᵣ order 0 0
  let row:=step.coefficient Rᵣ Eᵣ order 0 0 i a
  have thick:c∈row.compactCenters:=interior_subset ((step.thick Rᵣ Eᵣ order 0 0 i a) (subset_closure hc))
  have rad:d^ν=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have equal (θ:radialMomentBody arity) :
      (fun u:Model=>cutTranslatedPacketSlot actual slot (h^par.β) (((read θ).val,(d,c)),u)) =
        fun u:Model=>let g:=marked θ
          response ((g.frequency,(g.damping,(g.chirp,(g.realCoeff 0,g.imagCoeff 0)))),u) := by
    let p:=((read θ).val,(d,c))
    let name:=actual.mark p
    have raw:=((step.coefficient_original_parameters Rᵣ Eᵣ order 0 0 i a).1 (read θ) c thick d).eq_of_nhds
    have wid:name.width=d:=congrArg PolynomialMark.width raw
    have wt₀:(unit.raw p).weight=1:=congrArg PolynomialMark.weight raw
    have wt:name.weight=density:=by
      change (Eᵣ.unitPacket Rᵣ order i a).density p*(unit.raw p).weight=density
      rw [(Eᵣ.unitPacket_cylinder Rᵣ order i a).2,wt₀,mul_one]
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
  have move (θ:radialMomentBody arity):jets θ=(d⁻¹)^m • offsetJets θ:=by
    let f:=fun u:Model=>cutTranslatedPacketSlot actual slot (h^par.β) (((read θ).val,(d,c)),u)
    have regular:ContDiff ℝ ∞ f:=(cutTranslatedPacketSlot_regular actual test slot _).comp
      (contDiff_const.prodMk contDiff_id)
    change iteratedFDeriv ℝ m (fun z:Model=>f (d⁻¹ • (z-c))) (c+d • Y)=_
    rw [fixed_center_observer_jet_eq f regular c Y d dd m,show f=_ from equal θ]
  have moveAll:rule.atoms.read jets-∫θ,jets θ ∂(radialMomentHaar arity)=
      (d⁻¹)^m • (rule.atoms.read offsetJets-∫θ,offsetJets θ ∂(radialMomentHaar arity)):=by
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

/-- The four masked Hermitian terms of the original physical pair use the corrected
radial nodes of this center and the full product law of its first Gaussian family. -/
theorem ReachedGaussianPartition.charged_site_radial_moment_error
    (order p:ℕ) (C:ℝ) (i:↥Eᵣ.labels) (a:Fin (Rᵣ i.val).packet.count)
    (cut:(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:(Rᵣ i.val).packet.PolynomialGaussianBounds (Rᵣ i.val).packet.samplingRadius rate value)
    (arity:Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:(Rᵣ i.val).packet.arity=fun j=>arity j+1)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:Eᵣ.admitsBand Rᵣ order par x h i a) (test:Fin n) (u v:Model)
    (degree slots N:ℕ) (cost coord:ℝ) (paid:∀m≤N,(Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (one:1≤coord)
    (forward:‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖≤coord)
    (rule:RadialFixedMomentPacket arity degree slots)
    (w:{t:ℝ//0<t}) (within:Real.sqrt (h^x)≤(w:ℝ))
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (siteSmall:(site.scale:ℝ)≤1) (space:ℝ) (snn:0≤space) :
    let P:=(Rᵣ i.val).packet
    let read:=radialMomentCommonRead P.sheet P.arity arity selected
    let d:=Real.sqrt (h^x)
    let ν:=2*par.β/x
    let strength:=Eᵣ.actualStrength Rᵣ order p C i a d
    let amplitude:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amplitude*amplitude)
    let μ:=radialMomentHaar arity
    let per:=fun (s:Fin 4)(k:ℕ)=>groundAngularSlotFee rate value positive ν (physical_band_radius par band).1
      test (maskedMomentSlot u v s) degree k (μ.real univ) (max 1 (P.density a:ℝ)) cost coord
    let B:=∑s:Fin 4,2^N*mask*(∑k:Fin (N+1),|per s k.val|)
    ∀c∈(Eᵣ.equation Rᵣ i).domain,∀Y:Model,c+d • Y∈(site.chart (owner i.val)).target →
      let U:=Eᵣ.chargedBandPrimary Rᵣ order p C par band i a d space c
      let e:=site.chart (owner i.val)
      let error:=fun z:Model=>rule.atoms.read (fun θ=>U.chartMean e (read θ) z u v)-
        ∫θ:P.commonBody,U.chartMean e θ z u v ∂(Eᵣ.gaussian Rᵣ order i).law₀
      ∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k error (c+d • Y)‖≤
        d^k*(space*max 0 (strength c)*B*P.samplingRadius^(degree+1)*Real.exp (-(rate/2)*‖Y‖^2)) := by
  classical
  let P:=(Rᵣ i.val).packet
  let read:=radialMomentCommonRead P.sheet P.arity arity selected
  let μ:=radialMomentHaar arity
  have compactBody:IsCompact (radialMomentBody arity):=isCompact_univ_pi
    (fun j=>nativeRadialBody_compact (nativeSamplingUnitBall_compact (arity j)))
  letI : CompactSpace (radialMomentBody arity):=isCompact_iff_compactSpace.mp compactBody
  letI : IsFiniteMeasure μ:=(compactMaterialHaar_spec _ _ compactBody).1
  have sameLaw:MeasurePreserving read μ (Eᵣ.gaussian Rᵣ order i).law₀ :=
    radialMomentCommonRead_law P.sheet P.arity arity selected
  have keyContinuous:Continuous (fun θ:radialMomentBody arity=>(read θ).val) := by
    apply continuous_pi
    intro j
    have equal:(fun θ:radialMomentBody arity=>(read θ).val j)=
        (fun θ=>radialMomentSheetProjection j (congrFun selected j) θ.val) := by
      funext θ
      exact (radialMomentCommonRead_coordinate P.sheet P.arity arity selected θ j).trans
        (radialMomentSheet_cast j (congrFun selected j) θ.val).symm
    rw [equal]
    exact (radialMomentSheetProjection j (congrFun selected j)).continuous.comp continuous_subtype_val
  have four:=Eᵣ.charged_site_error_of_slot_prices Rᵣ order p C i a rate value positive
    μ rule.atoms read keyContinuous par band hp admitted test u v degree N cost coord
    (by
      dsimp only
      intro c hc Y s k hk
      have slot:=Eᵣ.unit_radial_moment_slot Rᵣ order i a cut rate value positive early arity selected
        par band hp admitted test (maskedMomentSlot u v s) degree slots k cost coord (paid k hk)
        one forward backward rule c hc Y
      dsimp only at slot ⊢
      rw [←sameLaw.integral_comp'] at slot
      exact slot) w within bumps siteSmall space snn
  intro P' read' d ν strength amplitude mask measure per B c hc Y point U e error
  have center:=four c hc Y point
  have integrals (z:Model) :
      (∫θ:radialMomentBody arity,U.chartMean e (read θ) z u v ∂μ)=
        ∫θ:P.commonBody,U.chartMean e θ z u v ∂(Eᵣ.gaussian Rᵣ order i).law₀ :=
    sameLaw.integral_comp' (fun θ=>U.chartMean e θ z u v)
  have identical:error=(fun z:Model=>rule.atoms.read (fun θ=>U.chartMean e (read θ) z u v)-
      ∫θ:radialMomentBody arity,U.chartMean e (read θ) z u v ∂μ):=by
    funext z
    exact congrArg (fun x:ℝ=>rule.atoms.read (fun θ=>U.chartMean e (read θ) z u v)-x) (integrals z).symm
  rw [identical]
  exact center

/-- The actual radial nodes as labels of the elected sheet-product law.
The arity equality changes only how the angular vectors are indexed. -/
def ReachedGaussianPartition.radialSiteMomentAtoms
    (order:ℕ) (i:↥Eᵣ.labels) (arity:Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:(Rᵣ i.val).packet.arity=fun j=>arity j+1) {degree slots:ℕ}
    (packet:RadialFixedMomentPacket arity degree slots) :
    OriginalAngularAtoms (Eᵣ.gaussian Rᵣ order i).law₀ where
  count := packet.atoms.count
  point := fun l => radialMomentCommonRead (Rᵣ i.val).packet.sheet (Rᵣ i.val).packet.arity arity selected (packet.atoms.point l)
  weight := packet.atoms.weight
  positive := packet.atoms.positive
  mass := packet.atoms.mass.trans (by
    let P := (Rᵣ i.val).packet
    let read := radialMomentCommonRead P.sheet P.arity arity selected
    have same : MeasurePreserving read (radialMomentHaar arity) (Eᵣ.gaussian Rᵣ order i).law₀ :=
      radialMomentCommonRead_law P.sheet P.arity arity selected
    change ((radialMomentHaar arity) univ).toReal = (((Eᵣ.gaussian Rᵣ order i).law₀) univ).toReal
    rw [← same.map_eq, Measure.map_apply same.measurable MeasurableSet.univ, Set.preimage_univ])

private lemma equivFin_symm_eq_of_val {α : Type*} (i₁ i₂ : Fintype α)
    (ℓ₁ : Fin (@Fintype.card α i₁)) (ℓ₂ : Fin (@Fintype.card α i₂))
    (hVal : ℓ₁.val = ℓ₂.val) :
    (@Fintype.equivFin α i₁).symm ℓ₁ = (@Fintype.equivFin α i₂).symm ℓ₂ := by
  have hI : i₁ = i₂ := Subsingleton.elim i₁ i₂
  subst hI
  exact congrArg (@Fintype.equivFin α i₁).symm (Fin.ext hVal)

/-- The finite register of a chosen band embeds into the very product on
which the two-mesh tests were made. The Gaussian menu and the physical
letter read exactly the corrected node in that product. -/
theorem ReachedGaussianPartition.radial_grid_register_keys
    (order:ℕ) (step:Fin 2→{u:ℝ//0<u}) (band:Fin 2)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    {degree slots:ℕ} (d:ℝ)
    (packets:∀t:Fin 2,∀p:Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t),
      RadialFixedMomentPacket (arity p.1) degree slots) :
    let index:=fun (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step band))).symm
    let atoms:=fun i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i)
      (packets band ⟨i,index i l⟩)
    let layout:=Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step band)))),
      Fin 1×Fin slots
    let key:=fun ℓ:Fin (Fintype.card layout)=>
      let e:layout:=(Fintype.equivFin layout).symm ℓ
      (⟨band,e.1.1,(index e.1.1 e.1.2,e.2.2)⟩:
        Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots)
    Function.Injective key ∧ ∀ℓ:Fin (Fintype.card layout),
      let e:layout:=(Fintype.equivFin layout).symm ℓ
      let i:=e.1.1
      let k:=key ℓ
      let node:radialMomentBody (arity i):=(packets band ⟨i,index i e.1.2⟩).rule.node k.2.2.2
      let P:=(Rᵣ i.val).packet
      let θ:=radialMomentCommonRead P.sheet P.arity (arity i) (selected i) node
      let c:=physicalLatticeSite (step band:ℝ) (index i e.1.2).2.val
      Eᵣ.chargedGridPhaseData Rᵣ order (step band) d atoms ℓ=
        (owner i.val,c,(((Eᵣ.gaussian Rᵣ order i).menu (index i e.1.2).1).mark θ (d,c)).frequency) ∧
      (atoms i e.1.2).weight k.2.2.2=
        (radialMomentHaar (arity i)).real univ*(packets band ⟨i,index i e.1.2⟩).rule.weight k.2.2.2 := by
  classical
  intro index atoms layout key
  constructor
  · let decode: (Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots) →
        Option (Fin (Fintype.card layout)) := fun ⟨t,i,p,j⟩=>by
      by_cases eq:t=band
      · subst t
        exact some (Fintype.equivFin layout ⟨⟨i,Fintype.equivFin _ p⟩,0,j⟩)
      · exact none
    have recover (l:Fin (Fintype.card layout)):decode (key l)=some l:=by
      obtain ⟨⟨⟨i,k⟩,z,a⟩,rfl⟩:=(Fintype.equivFin layout).surjective l
      have hz:z=0:=Subsingleton.elim _ _
      subst z
      simp [decode,key,index]
    intro l m same
    exact Option.some.inj ((recover l).symm.trans ((congrArg decode same).trans (recover m)))
  · intro ℓ e i k node P θ c
    have hAt : ∀ nd : layout,
        Eᵣ.chargedGridPhaseAt Rᵣ order (step band) d atoms nd =
          (owner nd.1.1.val,
            physicalLatticeSite (step band : ℝ) (index nd.1.1 nd.1.2).2.val,
            (((Eᵣ.gaussian Rᵣ order nd.1.1).menu (index nd.1.1 nd.1.2).1).mark
              (radialMomentCommonRead (Rᵣ nd.1.1.val).packet.sheet (Rᵣ nd.1.1.val).packet.arity
                (arity nd.1.1) (selected nd.1.1)
                ((packets band ⟨nd.1.1, index nd.1.1 nd.1.2⟩).rule.node nd.2.2))
              (d, physicalLatticeSite (step band : ℝ) (index nd.1.1 nd.1.2).2.val)).frequency) :=
      fun _ => rfl
    have hNode : Eᵣ.chargedGridPhaseData Rᵣ order (step band) d atoms ℓ =
        Eᵣ.chargedGridPhaseAt Rᵣ order (step band) d atoms e :=
      congrArg (Eᵣ.chargedGridPhaseAt Rᵣ order (step band) d atoms)
        (equivFin_symm_eq_of_val (α := layout) _ _ ℓ ℓ rfl)
    have hWt : ∀ nd : layout,
        (atoms nd.1.1 nd.1.2).weight nd.2.2 =
          (radialMomentHaar (arity nd.1.1)).real univ *
            (packets band ⟨nd.1.1, index nd.1.1 nd.1.2⟩).rule.weight nd.2.2 :=
      fun _ => rfl
    exact ⟨hNode.trans (hAt e), hWt e⟩



/-- Every observation chart reads the same corrected radial rule at each site.
The original overlap and Gaussian lattice mass pay for the finite spatial sums. -/
theorem ReachedGaussianPartition.radial_site_moment_observer_error
    (order p N J degree slots count:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀)
    (rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤r)
    (counted:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤count)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (lawMass:∀i:↥Eᵣ.labels,(Eᵣ.gaussian Rᵣ order i).law₀.real univ≤mass)
    (sheetMass:∀i:↥Eᵣ.labels,∀a,((Rᵣ i.val).packet.density a:ℝ)≤mass)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (responses:∀i:↥Eᵣ.labels,∀m≤N,(Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (oneCoord:1≤coord)
    (forward:∀i,‖(nativeMomentEuclidean (fun j=>arity i j+1)).toContinuousLinearMap‖≤coord)
    (backward:∀i,‖(nativeMomentEuclidean (fun j=>arity i j+1)).symm.toContinuousLinearMap‖≤coord)
    (w:{t:ℝ//0<t}) (bumps:Eᵣ.PhysicalBumps Rᵣ w) (siteSmall:(site.scale:ℝ)≤1)
    (step:{s:ℝ//0<s}) (within:Real.sqrt (h₀^x)≤(w:ℝ)) (one:(w:ℝ)≤1)
    (fine:(step:ℝ)≤Real.sqrt (h₀^x)) (admitted:∀i a,Eᵣ.admitsBand Rᵣ order par x h₀ i a)
    (fee:ℕ→ℝ×ℝ) (source:∀i:↥Eᵣ.labels,∀a,∀k≤p,WeightedJetBound (J-k) w (Eᵣ.equation Rᵣ i).domain
      (fun z=>(w:ℝ)^k • (Eᵣ.sharedTargets Rᵣ order C k).densityRead Rᵣ Eᵣ order k C i a z) (fee k).2)
    (floor:∀i:↥Eᵣ.labels,∀a,∀z:(Eᵣ.equation Rᵣ i).domain,
      (1/2:ℝ)≤Eᵣ.actualStrength Rᵣ order p C i a (Real.sqrt (h₀^x)) z.val)
    (packets:∀i:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i step))→
      RadialFixedMomentPacket (arity i) degree slots) :
    let d:=Real.sqrt (h₀^x)
    let δ:{t:ℝ//0<t}:=⟨h₀^x,Real.rpow_pos_of_pos hp _⟩
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let lattice:=(exists_original_physical_gaussian_lattice_mass n (rate/2) (half_pos positive)).choose
    let basisFee:=physicalMomentBasisFee degree N rate value (2*par.β/x) amp mass cost coord positive (physical_band_radius par band).1
    let localFee:=physicalDensityPolynomialFee p 0 fee*(‖materialSlotAssembler (n:=n)‖*∑b:Fin n×Fin n,|basisFee b|)
    let total:=(physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*((count:ℝ)*localFee*lattice))
    let prim:=fun i:↥Eᵣ.labels=>Eᵣ.chargedGridPrimary Rᵣ order p C par band i d step
    let atoms:=fun i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets i l)
    ∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥Eᵣ.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥Eᵣ.labels,Eᵣ.chargedGridObserverMean Rᵣ order p C par band i d step ob z
      WeightedJetBound N δ (CenteredGaussianMenu.sourceInterior site o) (sampled-grid) (r^(degree+1)*total) := by
  classical
  let atoms:=fun i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets i l)
  refine Eᵣ.observer_moment_price_from_charged_sites Rᵣ order p N J degree count fit C par band hp
    rate value mass cost coord positive rr counted lawMass sheetMass w bumps siteSmall step within one
    fine admitted fee source floor atoms ?_
  dsimp only
  intro i l hc b Y target k hk
  let P:=(Rᵣ i.val).packet
  let read:=radialMomentCommonRead P.sheet P.arity (arity i) (selected i)
  let G:=Eᵣ.gaussian Rᵣ order i
  have same:MeasurePreserving read (radialMomentHaar (arity i)) G.law₀ :=
    radialMomentCommonRead_law P.sheet P.arity (arity i) (selected i)
  have massEq:(radialMomentHaar (arity i)).real univ=G.law₀.real univ := by
    change ((radialMomentHaar (arity i)) univ).toReal=(G.law₀ univ).toReal
    rw [←same.map_eq,Measure.map_apply same.measurable MeasurableSet.univ,Set.preimage_univ]
  let key:=(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i step)).symm l
  let c:=physicalLatticeSite (step:ℝ) key.2.val
  let d:=Real.sqrt (h₀^x)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have actual:=Eᵣ.charged_site_radial_moment_error Rᵣ order p C i key.1 (cut i) rate value positive
    (by simpa only [(Rᵣ i.val).sample_eq] using early i) (arity i) (selected i)
    par band hp (admitted i key.1) b.1 (nativeSlotBasis n b.1) (nativeSlotBasis n b.2)
    degree slots N cost coord (responses i) oneCoord (forward i) (backward i) (packets i l)
    w within bumps siteSmall (((step:ℝ)/d)^n) (pow_nonneg (div_nonneg step.property.le dd.le) _)
    c hc Y target k hk
  have hread_eq : ∀ f : ↑(Rᵣ i.val).packet.commonBody → ℝ,
      (atoms i l).read f = (packets i l).atoms.read (fun θ => f (read θ)) := fun _ => rfl
  simpa only [hread_eq, (Rᵣ i.val).sample_eq, massEq] using actual

/-- Both physical return components use the same radial atoms and the same charged grid. -/
theorem ReachedGaussianPartition.radial_site_moment_primary_return
    (order p N J degree slots count:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀)
    (rate value mass cost coord:ℝ) (positive:0<rate) (rr:0≤r)
    (counted:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤count)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (lawMass:∀i:↥Eᵣ.labels,(Eᵣ.gaussian Rᵣ order i).law₀.real univ≤mass)
    (sheetMass:∀i:↥Eᵣ.labels,∀a,((Rᵣ i.val).packet.density a:ℝ)≤mass)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (responses:∀i:↥Eᵣ.labels,∀m≤N,(Rᵣ i.val).packet.FrozenAngularJets (degree+1+m) cost)
    (oneCoord:1≤coord)
    (forward:∀i,‖(nativeMomentEuclidean (fun j=>arity i j+1)).toContinuousLinearMap‖≤coord)
    (backward:∀i,‖(nativeMomentEuclidean (fun j=>arity i j+1)).symm.toContinuousLinearMap‖≤coord)
    (w:{t:ℝ//0<t}) (bumps:Eᵣ.PhysicalBumps Rᵣ w) (siteSmall:(site.scale:ℝ)≤1)
    (step:{s:ℝ//0<s}) (within:Real.sqrt (h₀^x)≤(w:ℝ)) (one:(w:ℝ)≤1)
    (fine:(step:ℝ)≤Real.sqrt (h₀^x)) (admitted:∀i a,Eᵣ.admitsBand Rᵣ order par x h₀ i a)
    (fee:ℕ→ℝ×ℝ) (source:∀i:↥Eᵣ.labels,∀a,∀k≤p,WeightedJetBound (J-k) w (Eᵣ.equation Rᵣ i).domain
      (fun z=>(w:ℝ)^k • (Eᵣ.sharedTargets Rᵣ order C k).densityRead Rᵣ Eᵣ order k C i a z) (fee k).2)
    (floor:∀i:↥Eᵣ.labels,∀a,∀z:(Eᵣ.equation Rᵣ i).domain,
      (1/2:ℝ)≤Eᵣ.actualStrength Rᵣ order p C i a (Real.sqrt (h₀^x)) z.val)
    (observed:∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o)
    (angular leftFee rightFee:ℝ)
    (reserve:r^(degree+1)*physicalMomentPairFee site.atlas ⟨site.window,site.closed,site.inside⟩
      p N degree count par rate value mass cost coord positive fee≤angular)
    (transfer:Eᵣ.SitewisePrimaryReturn Rᵣ order p N C par band h₀ (Real.sqrt (h₀^x)) step angular leftFee rightFee)
    (packets:∀i:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i step))→
      RadialFixedMomentPacket (arity i) degree slots) :
    let d:=Real.sqrt (h₀^x)
    let prim:=fun i:↥Eᵣ.labels=>Eᵣ.chargedGridPrimary Rᵣ order p C par band i d step
    let atoms:=fun i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets i l)
    ∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥Eᵣ.labels,chartTensorField ob (Eᵣ.integratedRoomTensor Rᵣ order p C par band i d).val z
      let sampled:=fun z=>∑i:↥Eᵣ.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (Eᵣ.triangleMean Rᵣ order p C d).field)
      ∀z∈site.obs o,∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h₀^x) (leftFee*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h₀^x) (rightFee*(‖u‖*‖v‖))) := by
  classical
  intro d prim atoms
  apply transfer atoms
  intro o ob sampled grid z hz k hk
  have row:=Eᵣ.radial_site_moment_observer_error Rᵣ order p N J degree slots count fit C par band hp rate value mass
    cost coord positive rr counted cut early lawMass sheetMass arity selected responses oneCoord forward backward w bumps siteSmall step within one fine admitted fee source floor packets o
  apply (row.2 k hk z (observed o hz)).trans
  apply le_trans _ reserve
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg rr _)
  change physicalMomentObserverFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N degree count rate value (2*par.β/x)
    mass cost coord positive (physical_band_radius par band).1 fee≤_
  unfold physicalMomentPairFee
  rcases band with h|h <;> subst x
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The two physical grids use the conditioned angular-radial product laws of the
first elected rooms. The positive moment rules retain the actual successful draws. -/
theorem ReachedGaussianPartition.joint_radial_moment_grids [DecidableEq L]
    (w : ℝ) (bumps : Eᵣ.PhysicalBumps Rᵣ w) (widths:∀x,Eᵣ.width x≤16*w)
    (step : Fin 2 → {s:ℝ//0<s}) (degree slots sheets:ℕ) {rejection:ℝ}
    (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count → ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1) (positive:0<rejection)
    (strata:∀i:↥Eᵣ.labels,RadialMomentStrata (arity i) degree slots rejection) :
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Bank:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t) × Fin slots
    let Key:=Σt:Fin 2,Bank t
    let Θ:=fun (a:Key)=>radialMomentBody (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    (∀i:↥Eᵣ.labels,∃read:radialMomentBody (arity i)≃ᵐ(Rᵣ i.val).packet.commonBody,
      MeasurePreserving read (radialMomentHaar (arity i)) (Eᵣ.gaussian Rᵣ 0 i).law₀) ∧
    ∃ windows:∀a:Key,Set (Θ a),
      (∀a,IsOpen (windows a) ∧ 0 < radialMomentHaar (arity a.2.1) (windows a) ∧
        ENNReal.ofReal rejection≤radialMomentHaar (arity a.2.1) (windows a)) ∧
      (∀a,IsProbabilityMeasure (radialMomentStratumLaw (arity a.2.1) (windows a))) ∧
      ∀(origin:Key→L→Model) (halo:ℝ),0≤halo→ halo≤w →
      let centers:=fun a:Key=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
      let zone:=fun a:Key=>Finset.univ.filter (fun b:Key =>
        dist (centers b) (origin a (owner b.2.1.val))≤halo)
      let localBound:=∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n
      let m:=⌈localBound⌉₊
      (∀a,(zone a).card≤m) ∧
      ∀tests:Finset (QuarticStratumTest Key),
      (∀e∈tests,∀j k, e.2 k∈zone (e.2 j)) →
      let law:=fun a:Key=>radialMomentStratumLaw (arity a.2.1) (windows a)
      ∀ (bad:(e:QuarticStratumTest Key)→Set ((j:Fin 4)→↥(windows (e.2 j)))),
        (∀e∈tests,MeasurableSet (bad e)) → ∀ p:ℝ,
        (∀e∈tests,(Measure.pi law).real {x : (a : Key) → ↥(windows a) | (fun j => x (e.2 j)) ∈ bad e} ≤ p) →
        Real.exp 1*p*((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 →
        ∃packet:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
          ∃raw:∀a:Key,↥(windows a),
          (∀a,(packet a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2=(raw a).val) ∧
          ∀e∈tests,(fun j=>raw (e.2 j))∉bad e := by
  classical
  intro Sites Bank Key Θ roomCap
  have grid:=Eᵣ.enlarged_cluster_grid_count Rᵣ
  refine ⟨fun i=>radial_product_law_read (Rᵣ i.val).packet.sheet _ _ (selected i),?_⟩
  choose U lower correct using strata
  let windows (a:Key):Set (Θ a):=U a.2.1 a.2.2.2
  have win (a:Key):IsOpen (windows a) ∧
      0<radialMomentHaar (arity a.2.1) (windows a) ∧
      ENNReal.ofReal rejection≤radialMomentHaar (arity a.2.1) (windows a) := by
    have room:=lower a.2.1 a.2.2.2
    exact ⟨room.1,(ENNReal.ofReal_pos.mpr positive).trans_le room.2,room.2⟩
  let law (a:Key):Measure ↥(windows a):=radialMomentStratumLaw _ (windows a)
  letI prob : ∀a:Key,IsProbabilityMeasure (law a) := fun a=>
    radialMomentStratumLaw_probability _ (windows a) (win a).1 (win a).2.1
  refine ⟨windows,win,prob,?_⟩
  intro origin halo nonneg small centers zone localBound m
  have bound (a:Key):(zone a).card≤m := by
    let row (t:Fin 2):Finset (Bank t):=Finset.univ.filter (fun b:Bank t=>
      dist (centers ⟨t,b⟩) (origin a (owner b.1.val))≤halo)
    have equal : zone a = (Finset.univ:Finset (Fin 2)).sigma row := by
      ext ⟨t, b⟩
      simp only [zone, Finset.mem_filter, Finset.mem_univ, true_and]
      change dist (centers ⟨t, b⟩) (origin a (owner b.1.val)) ≤ halo ↔
        (⟨t, b⟩ : Σ t : Fin 2, Bank t) ∈ Finset.univ.sigma row
      rw [Finset.mem_sigma]
      simp only [Finset.mem_univ, true_and, row, Finset.mem_filter]
    have count (t:Fin 2) : ((row t).card:ℝ)≤
        ((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n :=
      grid w bumps widths sheets slots sheetBound (step t) (origin a) halo nonneg small
    exact (Nat.cast_le (α := ℝ)).mp (by
      calc
        ((zone a).card : ℝ) = ∑t:Fin 2,((row t).card:ℝ) := by
          rw [equal, show (Finset.univ.sigma row).card = ∑ t : Fin 2, (row t).card from Finset.card_sigma _ _, Nat.cast_sum]
        _ ≤ localBound := Finset.sum_le_sum (fun t _=>count t)
        _ ≤ (m:ℝ) := Nat.le_ceil _)
  refine ⟨bound,?_⟩
  intro tests within laws bad meas p marginal numeric
  obtain ⟨x, avoids⟩:=quartic_stratum_joint_avoidance (fun a:Key=>↥(windows a)) law
    tests zone within m bound bad meas p marginal numeric
  have solve (t:Fin 2) (v:Sites t):∃Q:RadialFixedMomentPacket (arity v.1) degree slots,
      Q.rule.node=(fun j=>(x ⟨t,⟨v.1,v.2,j⟩⟩).val) :=
    correct v.1 _ (fun j=>(x ⟨t,⟨v.1,v.2,j⟩⟩).property)
  choose packet points using solve
  refine ⟨packet,x,?_,avoids⟩
  rintro ⟨t,i,l,j⟩
  exact congrFun (points t ⟨i,l⟩) j


/-- The enlarged cluster and the two physical meshes share one amplitude ceiling.
The spatial packing and all rounded incidence counts are paid before choosing
any of the grid points. -/
theorem exists_quartic_cluster_sampling_entry {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (c:ℝ) (dv roomCap sheets slots:ℕ) (span ordinary mixed:ℝ≥0)
    (gap:12*(n:ℝ)*(par.β+par.β+par.β)<min (par.η-par.β) (c*par.η-2*(dv:ℝ)*par.β)) :
    let e:=blockExponent stage
    ∃ entry>0,entry≤1 ∧ ∀h:ℝ,0<h→ h≤entry→
      let halo:=(span:ℝ)*h^(e/2-par.β)
      let w:=33*h^(e/2-e/640)/128
      let exponent:=fun t:Fin 2=>if t=0 then e else e+2*par.β
      let step:=fun t:Fin 2=>Real.sqrt (h^(exponent t))*h^par.β
      let localBound:=∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/step t)+5)^n
      let m:=⌈localBound⌉₊
      let p:=(ordinary:ℝ)*h^(par.η-par.β)+(mixed:ℝ)*h^(c*par.η-2*(dv:ℝ)*par.β)
      0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧ Real.exp 1*p*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 := by
  intro e
  let tags:ℕ:=roomCap*sheets*slots
  let shapes:ℕ:=Fintype.card (Option (Fin 4→Fin 3))
  let C₀:ℝ≥0:=2*(tags:ℝ≥0)*(2*span+5)^n+1
  let dep:ℝ≥0:=4*shapes*C₀^4
  let weight:ℝ≥0:=⟨Real.exp 1,(Real.exp_pos _).le⟩
  obtain ⟨cap,pos,small,paid⟩:=exists_sampling_power_cap par c dv gap (weight*ordinary) (weight*mixed) dep
  have gain:0<e/640-par.β:=by
    have bounds:=par.fine_width
    have ep:=blockExponent_pos stage
    dsimp only [e]
    linarith only [bounds,ep]
  let flight:=fixedSourceThreshold (128*(span:ℝ)) (e/640-par.β) 33
  have bought:=fixedSourceThreshold_spec (show 0≤128*(span:ℝ) by positivity) gain (by norm_num:(0:ℝ)<33)
  refine ⟨min cap flight,lt_min pos bought.1,(min_le_left _ _).trans small.le,?_⟩
  intro h hp under halo w exponent step localBound m p
  have h1:h≤1 := (under.trans (min_le_left _ _)).trans small.le
  have first:=bought.2.2 h 1 hp (under.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    (128*(span:ℝ)) (by positivity) le_rfl
  have absorb:h^(e/640-par.β)*(128*(span:ℝ))≤33:=by simpa only [mul_one,one_mul,pow_one] using first
  have hpartial:h^(e/2-par.β)=h^(e/640-par.β)*h^(e/2-e/640):=by
    rw [←Real.rpow_add hp];congr 1;ring
  have haloSmall:halo≤w:=by
    dsimp only [halo,w]
    rw [hpartial]
    nlinarith only [mul_le_mul_of_nonneg_right absorb (Real.rpow_nonneg hp.le (e/2-e/640))]
  have stepEq(t:Fin 2):step t=h^(exponent t/2+par.β):=by
    dsimp only [step]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,←Real.rpow_add hp]
    congr 1
    ring
  have stepPos(t:Fin 2):0<step t:=by rw [stepEq];exact Real.rpow_pos_of_pos hp _
  let A:=h^(-(par.β+par.β+par.β))
  have Aone:1≤A:=by
    simpa only [A,Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -(par.β+par.β+par.β)≤0 by linarith only [par.beta_pos])
  have ratio (t:Fin 2):halo/step t≤(span:ℝ)*A:=by
    rw [stepEq]
    change (span:ℝ)*h^(e/2-par.β)/h^(exponent t/2+par.β)≤_
    rw [mul_div_assoc,←Real.rpow_sub hp]
    apply mul_le_mul_of_nonneg_left _ span.property
    apply Real.rpow_le_rpow_of_exponent_ge hp h1
    by_cases ht:t=0 <;> dsimp only [exponent] <;> simp only [ht,if_true,if_false] <;> linarith only [par.beta_pos]
  have sNN(t:Fin 2):0≤2*(halo/step t)+5:=by
    have hp₀:0≤halo:=mul_nonneg span.property (Real.rpow_nonneg hp.le _)
    positivity
  have size:localBound≤2*(tags:ℝ)*(2*(span:ℝ)+5)^n*A^n:=by
    calc
      _ ≤ ∑ _t:Fin 2,(tags:ℝ)*((2*(span:ℝ)+5)*A)^n := Finset.sum_le_sum (by
        intro t _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg tags)
        apply pow_le_pow_left₀ (sNN t) _ n
        nlinarith only [ratio t,Aone])
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow];ring
  have localNN:0≤localBound:=Finset.sum_nonneg (fun t _=>mul_nonneg (Nat.cast_nonneg tags) (pow_nonneg (sNN t) n))
  have An:1≤A^n:=one_le_pow₀ Aone
  have integer:(m:ℝ)≤(C₀:ℝ)*A^n:=by
    have upper: (m:ℝ)<localBound+1:=Nat.ceil_lt_add_one localNN
    dsimp only [C₀]
    push_cast
    linarith only [upper.le,size,An]
  have coarse:(A^n)^4≤(A^n)^12:=pow_le_pow_right₀ An (by norm_num)
  have power:(A^n)^12=h^(-(12*(n:ℝ)*(par.β+par.β+par.β))):=by
    dsimp only [A]
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le];congr 1;push_cast;ring
  have neighbor:((4*(shapes*m^4):ℕ):ℝ)≤(dep:ℝ)*h^(-(12*(n:ℝ)*(par.β+par.β+par.β))):=by
    have lift:=pow_le_pow_left₀ (Nat.cast_nonneg m) integer 4
    rw [mul_pow] at lift
    rw [←power]
    dsimp only [dep]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left
      (lift.trans (mul_le_mul_of_nonneg_left coarse (pow_nonneg C₀.property _)))
      (show 0≤4*(shapes:ℝ) by positivity)]
  refine ⟨mul_nonneg span.property (Real.rpow_nonneg hp.le _),haloSmall,stepPos,?_⟩
  have nonneg:0≤p:=add_nonneg (mul_nonneg ordinary.property (Real.rpow_nonneg hp.le _))
    (mul_nonneg mixed.property (Real.rpow_nonneg hp.le _))
  have reserve:=paid h hp (under.trans (min_le_left _ _))
  have spend : Real.exp 1*p*(1+(dep:ℝ)*h^(-(12*(n:ℝ)*(par.β+par.β+par.β))))≤1/4:=by
    calc
      _ = (((weight*ordinary:ℝ≥0):ℝ)*h^(par.η-par.β)+
          ((weight*mixed:ℝ≥0):ℝ)*h^(c*par.η-2*(dv:ℝ)*par.β))*
          (1+(dep:ℝ)*h^(-(12*(n:ℝ)*(par.β+par.β+par.β)))) := by
        have hw : (weight : ℝ) = Real.exp 1 := rfl
        dsimp only [p]
        rw [NNReal.coe_mul weight ordinary, NNReal.coe_mul weight mixed, hw]
        ring
      _ ≤ 1/4 := reserve
  apply lt_of_le_of_lt _ (by norm_num:(1/4:ℝ)<1)
  refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le nonneg)).trans spend
  simpa only [add_comm] using add_le_add neighbor le_rfl

/-- On the distinguished coordinates, undoing the normalization of the
chosen strata recovers precisely the restriction of the original product law. -/
theorem raw_stratum_product_measure {I:Type*} [Fintype I]
    (X:I→Type*) [∀i,MeasurableSpace (X i)] (μ:∀i,Measure (X i)) [∀i,IsFiniteMeasure (μ i)]
    (U:∀i,Set (X i)) (meas:∀i,MeasurableSet (U i)) (positive:∀i,0<μ i (U i)) :
    let fiber:=fun i=>(μ i).comap (Subtype.val : U i→X i)
    let law:=fun i=>samplingProbability (fiber i)
    let read:((i:I)→↥(U i))→((i:I)→X i):=fun x i=>(x i).val
    (∏i,μ i (U i)) • (Measure.pi law).map read =
      (Measure.pi μ).restrict (Set.univ.pi U) := by
  classical
  intro fiber law read
  have total (i:I):fiber i univ=μ i (U i) := by
    rw [show fiber i univ=μ i (Subtype.val '' (univ:Set (U i))) from
      comap_subtype_coe_apply (meas i) (μ i) univ]
    simp
  letI (i:I):IsFiniteMeasure (fiber i):=⟨(total i).trans_lt (measure_lt_top (μ i) (U i))⟩
  letI (i:I):IsProbabilityMeasure (law i):=samplingProbability_univ (fiber i) ((total i).trans_ne (positive i).ne')
  have hread:Measurable read:=measurable_pi_iff.mpr (fun i=>measurable_subtype_coe.comp (measurable_pi_apply i))
  rw [Measure.restrict_pi_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hread (MeasurableSet.univ_pi hs)]
  have pre:read ⁻¹' (Set.univ.pi s)=Set.univ.pi (fun i=>(Subtype.val : U i→X i) ⁻¹' s i) := rfl
  rw [pre,Measure.pi_pi,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change μ i (U i)*(((fiber i univ)⁻¹ • fiber i) ((Subtype.val : U i→X i) ⁻¹' s i))=_
  rw [Measure.smul_apply,smul_eq_mul,total i,←mul_assoc,ENNReal.mul_inv_cancel (positive i).ne'
    (measure_ne_top _ _),one_mul,Measure.restrict_apply (hs i)]
  simpa only [fiber,Subtype.range_coe] using (MeasurableEmbedding.subtype_coe (meas i)).comap_preimage (μ i) (s i)

/-- A stratum intersected with a bad section can lose its full mass once per
distinguished coordinate. Dependence between the angular and radial entries
of any single sampled point is allowed. -/
theorem raw_stratum_rectangle_bound {I:Type*} [Fintype I] (X:I→Type*) [∀i,MeasurableSpace (X i)]
    (μ:∀i,Measure (X i)) [∀i,IsFiniteMeasure (μ i)] (U:∀i,Set (X i))
    (meas:∀i,MeasurableSet (U i)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀i,(reserve:ℝ≥0∞)≤μ i (U i)) (A:Set ((i:I)→X i)) (ha:MeasurableSet A) :
    let law:=fun i=>samplingProbability ((μ i).comap (Subtype.val : U i→X i))
    let read:((i:I)→↥(U i))→((i:I)→X i):=fun x i=>(x i).val
    (Measure.pi law).real (read ⁻¹' A) ≤ (Measure.pi μ).real A/(reserve:ℝ)^Fintype.card I := by
  classical
  intro law read
  have hr:(0:ℝ≥0∞)<reserve:=by exact_mod_cast rp
  have hp (i:I):0<μ i (U i):=hr.trans_le (floor i)
  have eqn:=raw_stratum_product_measure X μ U meas hp
  have hread:Measurable read:=measurable_pi_iff.mpr (fun i=>measurable_subtype_coe.comp (measurable_pi_apply i))
  have price:(reserve:ℝ≥0∞)^Fintype.card I*(Measure.pi law) (read ⁻¹' A) ≤ (Measure.pi μ) A := by
    have counted:(reserve:ℝ≥0∞)^Fintype.card I ≤∏i,μ i (U i) := by
      simpa only [Finset.prod_const,Finset.card_univ] using
        (Finset.prod_le_prod' (s:=Finset.univ) (fun i _=>floor i))
    calc
      _ ≤ (∏i,μ i (U i))*(Measure.pi law) (read ⁻¹' A) := mul_le_mul' counted le_rfl
      _ = ((∏i,μ i (U i)) • (Measure.pi law).map read) A := by
        rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hread ha]
      _ = ((Measure.pi μ).restrict (Set.univ.pi U)) A := congrArg (fun ν:Measure ((i:I)→X i)=>ν A) eqn
      _ ≤ (Measure.pi μ) A := by rw [Measure.restrict_apply ha]; exact measure_mono inter_subset_left
  have realPrice:=ENNReal.toReal_mono (measure_ne_top (Measure.pi μ) A) price
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast rp) _)]
  simpa only [MeasureTheory.measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,mul_comm]
    using realPrice

/-- Integrate over every untouched original stratum. Only the nominated raw
coordinates enter the section estimate, also when several tree leaves use one draw. -/
theorem joint_sampled_section_bound {Key:Type*} [Fintype Key]
    (X:Key→Type*) [∀i,MeasurableSpace (X i)] (law:∀i,Measure (X i)) [∀i,IsProbabilityMeasure (law i)]
    (S:Finset Key) [DecidablePred (·∈S)] (bad:Set ((i:Key)→X i)) (meas:MeasurableSet bad) (price:ℝ≥0)
    (bound:let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
      ∀y:(i:{j:Key//j∉S})→X i.val,(Measure.pi (fun i:↥S=>law i.val)).real
        {x | e.symm (x,y)∈bad} ≤ (price:ℝ)) :
    (Measure.pi law).real bad≤price := by
  let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
  let inner:=Measure.pi (fun i:{j:Key//j∈S}=>law i.val)
  let outer:=Measure.pi (fun i:{j:Key//¬j∈S}=>law i.val)
  let event:=e.symm ⁻¹' bad
  have eventMeas:MeasurableSet event:=e.symm.measurable meas
  have map:MeasurePreserving e (Measure.pi law) (inner.prod outer):= by
    convert measurePreserving_piEquivPiSubtypeProd law (·∈S)
  have pair:(Measure.pi law) bad=(inner.prod outer) event:=by
    rw [←map.map_eq,Measure.map_apply e.measurable eventMeas]
    congr 1
    ext x
    simp only [event,Set.mem_preimage,e.symm_apply_apply]
  have priceBound:(Measure.pi law) bad≤(price:ℝ≥0∞):=by
    rw [pair,Measure.prod_apply_symm eventMeas]
    calc
      _ ≤ ∫⁻ _y, (price:ℝ≥0∞) ∂outer := lintegral_mono (fun y=>by
        have cost:=ENNReal.ofReal_le_ofReal (bound y)
        rwa [ofReal_measureReal,ENNReal.ofReal_coe_nnreal] at cost)
      _ = _ := by simp [outer]
  simpa only [measureReal_def,ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top priceBound

/-- Pay an ordinary or a mixed test from its unconditioned physical section
bound. The remaining nodes retain their actual independent stratum laws. -/
theorem actual_raw_strata_sections {Key:Type*} [Fintype Key] (X:Key→Type*) [∀i,MeasurableSpace (X i)]
    (μ:∀i,Measure (X i)) [∀i,IsFiniteMeasure (μ i)] (U:∀i,Set (X i))
    (meas:∀i,MeasurableSet (U i)) (reserve:ℝ≥0) (rp:0<reserve)
    (floor:∀i,(reserve:ℝ≥0∞)≤μ i (U i)) (S:Finset Key) [DecidablePred (·∈S)]
    (B:Set ((i:Key)→X i)) (badMeas:MeasurableSet B) (price:ℝ≥0)
    (sections:let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
      ∀y:(i:{j:Key//j∉S})→↥(U i.val), (Measure.pi (fun i:↥S=>μ i.val)).real
        {x | e.symm (x,fun i=>(y i).val)∈B}≤price) :
    let law:=fun i=>samplingProbability ((μ i).comap (Subtype.val : U i→X i))
    (Measure.pi law).real {x|(fun i=>(x i).val)∈B}≤(price:ℝ)/(reserve:ℝ)^S.card := by
  classical
  intro law
  let fiber (i:Key):=(μ i).comap (Subtype.val : U i→X i)
  have total (i:Key):fiber i univ=μ i (U i) := by
    rw [show fiber i univ=μ i (Subtype.val '' (univ:Set (U i))) from
      comap_subtype_coe_apply (meas i) (μ i) univ]
    simp
  letI (i:Key):IsFiniteMeasure (fiber i):=⟨(total i).trans_lt (measure_lt_top (μ i) (U i))⟩
  have hr:(0:ℝ≥0∞)<reserve:=by exact_mod_cast rp
  letI (i:Key):IsProbabilityMeasure (law i):=samplingProbability_univ (fiber i)
    ((total i).trans_ne ((hr.trans_le (floor i)).ne'))
  let e:=MeasurableEquiv.piEquivPiSubtypeProd X (·∈S)
  let eU:=MeasurableEquiv.piEquivPiSubtypeProd (fun i=>↥(U i)) (·∈S)
  let read:((i:Key)→↥(U i))→((i:Key)→X i):=fun x i=>(x i).val
  have hread:Measurable read:=measurable_pi_iff.mpr (fun i=>measurable_subtype_coe.comp (measurable_pi_apply i))
  have bound := joint_sampled_section_bound (fun i=>↥(U i)) law S (read ⁻¹' B)
    (hread badMeas) (price/reserve^S.card)
  apply bound
  intro _eU y
  let test:Set ((i:↥S)→X i.val):={x | e.symm (x,fun i=>(y i).val)∈B}
  have testMeas:MeasurableSet test:=(e.symm.measurable.comp (measurable_id.prodMk measurable_const)) badMeas
  have fromRaw:=raw_stratum_rectangle_bound (fun i:↥S=>X i.val) (fun i=>μ i.val)
    (fun i=>U i.val) (fun i=>meas i.val) reserve rp (fun i=>floor i.val) test testMeas
  have rule:(fun x:(i:↥S)→↥(U i.val)=>read (eU.symm (x,y))) =
      (fun x=>(e.symm (fun i=>(x i).val,fun i=>(y i).val))) := by
    funext x j
    by_cases hj:j∈S <;> simp [read,eU,e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,hj]
  change (Measure.pi (fun i:↥S=>law i.val)).real ((fun x=>read (eU.symm (x,y))) ⁻¹' B)≤_
  rw [rule]
  change (Measure.pi (fun i:↥S=>law i.val)).real
      ((fun x=>e.symm (fun i=>(x i).val,fun i=>(y i).val)) ⁻¹' B) ≤ _ at fromRaw
  simpa only [NNReal.coe_div,NNReal.coe_pow,Fintype.card_coe] using
    fromRaw.trans (div_le_div_of_nonneg_right (sections y) (pow_nonneg reserve.property _))

/-- The two independent radii lie in the augmented first-purchase intervals.
The full degree of the determinant removes all tail variables from its top
coefficient, and the fastest wavelength factor cancels before taking powers. -/
theorem genuine_radial_pair_remez {k n i j:ℕ} (Q:MvPolynomial (Fin (k+2)) ℝ)
    (degree:Q.totalDegree≤n) (top:j+i=n) (dim:0<n) {h η ρ a r κ gain:ℝ}
    (hp:0<h) (scale:0<ρ) (positive:0<a) (small:a≤r)
    (floor:0<κ) (nonneg:0≤gain)
    (coefficient:κ*ρ^n*h^(η/2)≤
      |((CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate Q (RingHom.id ℝ)
        (0:Fin k→ℝ)).coeff j).coeff i|) (tail:Fin k→ℝ) :
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let ν:Measure ℝ:=volume.restrict nativeRadialInterval
    let C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    let t:=gain*ρ^n*h^η
    (ν.prod ν) {z:ℝ×ℝ| |MvPolynomial.eval (Fin.cons (α z.2) (Fin.cons (α z.1) tail)) Q|≤t} ≤
      ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  classical
  intro α ν C t
  let R:=1+r
  let u:=(((2*n:ℕ):ℝ)⁻¹)
  let mass:=(volume:Measure ℝ).prod (volume:Measure ℝ)
  let box:=nativeRadialInterval ×ˢ nativeRadialInterval
  let F:=fun z:ℝ×ℝ=>MvPolynomial.eval (Fin.cons z.2 (Fin.cons z.1 tail)) Q
  let event: Set (ℝ×ℝ):={z|z∈Icc (-R) R ×ˢ Icc (-R) R ∧ |F z|≤t}
  have rPos:0<R:=by dsimp [R];linarith
  have coeffPos:0<κ*ρ^n*h^(η/2):=mul_pos (mul_pos floor (pow_pos scale _)) (Real.rpow_pos_of_pos hp _)
  have tnn:0≤t:=mul_nonneg (mul_nonneg nonneg (pow_nonneg scale.le _)) (Real.rpow_nonneg hp.le _)
  have broad:=CriticalEmbedding.NewBatch07.Sublevel.volume_partialEvalBivariate_sublevel_le_uniform
    Q degree top dim rPos rPos coeffPos coefficient tail t tnn
  have cpos:0<C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant_pos n rPos rPos
  have factor:(C/(κ*ρ^n*h^(η/2)))^u*t^u=(C*gain/κ)^u*h^(η/(4*(n:ℝ))):=by
    have split:h^η=h^(η/2)*h^(η/2):=by rw [←Real.rpow_add hp];congr 1;ring
    rw [←Real.mul_rpow (div_nonneg cpos.le coeffPos.le) tnn]
    have ratio:C/(κ*ρ^n*h^(η/2))*t=(C*gain/κ)*h^(η/2):=by
      dsimp only [t]
      rw [split]
      field_simp [floor.ne',(pow_pos scale n).ne',(Real.rpow_pos_of_pos hp (η/2)).ne']
      <;> ring
    rw [ratio,Real.mul_rpow (div_nonneg (mul_nonneg cpos.le nonneg) floor.le) (Real.rpow_nonneg hp.le _),
      ←Real.rpow_mul hp.le]
    congr 2
    dsimp [u]
    push_cast
    field_simp [(by exact_mod_cast dim.ne':(n:ℝ)≠0)]
    <;> ring
  have bound:mass event≤ENNReal.ofReal ((C*gain/κ)^u*h^(η/(4*(n:ℝ)))):=by
    change mass event≤_
    simpa only [←factor] using broad
  let shift:ℝ×ℝ:=(1+a/2,1+a/2)
  let move:=fun t:ℝ×ℝ=>shift+a • t
  have value(z:ℝ×ℝ):move z=(α z.1,α z.2):=by apply Prod.ext <;> change 1+a/2+a*_=1+a*(_+1/2) <;> ring
  have hF:Continuous F:=by
    let P:=CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate Q (RingHom.id ℝ) tail
    exact (CriticalEmbedding.NewBatch07.Sublevel.continuous_bivariatePolynomialEval P).congr
      (fun z=>CriticalEmbedding.NewBatch07.Sublevel.eval_partialEvalBivariate Q (RingHom.id ℝ) tail z.1 z.2)
  have me:MeasurableSet event:=(measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_le hF.abs.measurable measurable_const)
  have moveMeas:Measurable move:=by dsimp [move];fun_prop
  have reg : (mass.restrict box).map move≤(ENNReal.ofReal (a⁻¹^2)) • mass:=by
    have price:=CriticalEmbedding.NewBatch07.Sublevel.map_restrict_withDensity_affine_le mass box
      (fun _=>1) (1:ℝ≥0) (by exact Filter.Eventually.of_forall (fun _=>by simp)) shift positive.ne'
    have dimension:Module.finrank ℝ (ℝ×ℝ)=2:=by simp
    simpa [move,dimension,abs_of_pos (inv_pos.mpr (pow_pos positive 2)),inv_pow] using price
  let smallSet:Set (ℝ×ℝ):={z| |F (move z)|≤t}
  have ms:MeasurableSet smallSet:=measurableSet_le (hF.abs.measurable.comp moveMeas) measurable_const
  have range (b:ℝ) (hb:b∈nativeRadialInterval):α b∈Icc (-R) R:=by
    have lower:=hb.1
    have upper:=hb.2
    change -(1/2:ℝ)≤b at lower
    change b≤(1/2:ℝ) at upper
    dsimp only [R,α]
    constructor <;> nlinarith only [small,positive,mul_le_mul_of_nonneg_left lower positive.le,
      mul_le_mul_of_nonneg_left upper positive.le]
  have same:smallSet∩box=(move ⁻¹' event)∩box:=by
    ext z
    constructor
    · intro hz
      exact ⟨⟨by rw [value];exact ⟨range _ hz.2.1,range _ hz.2.2⟩,hz.1⟩,hz.2⟩
    · intro hz
      exact ⟨hz.1.2,hz.2⟩
  have recast:{z:ℝ×ℝ| |MvPolynomial.eval (Fin.cons (α z.2) (Fin.cons (α z.1) tail)) Q|≤t}=smallSet:=by
    ext z; change _ ↔ |F (move z)|≤t; rw [value]; rfl
  change _≤_
  rw [recast,show ν.prod ν=mass.restrict box from Measure.prod_restrict _ _,
    Measure.restrict_apply ms,same,←Measure.restrict_apply (moveMeas me),←Measure.map_apply moveMeas me]
  calc
    _ ≤ ((ENNReal.ofReal (a⁻¹^2)) • mass) event := reg event
    _ ≤ ENNReal.ofReal (a⁻¹^2) * ENNReal.ofReal ((C*gain/κ)^u*h^(η/(4*(n:ℝ)))) :=
      mul_le_mul_right bound _
    _ = _ := by rw [←ENNReal.ofReal_mul (sq_nonneg _)];congr 1;ring

/-- The radial test in the actual registered material determinant has the same
bound for every fixed interference covector. The two surviving letter coefficients
may have distinct wavelengths and signs. -/
theorem registered_radial_determinant_price {I V S:Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j:S ≃ₗ[ℝ] SymmetricSquare V) (β:I→StrongDual ℝ V) (rows:I→S)
    (two:2≤Fintype.card I) (u v shift:StrongDual ℝ V) (c₁ c₂:ℝ)
    {h η ρ a r κ gain:ℝ} (hp:0<h) (scale:0<ρ) (positive:0<a) (small:a≤r)
    (floor:0<κ) (nonneg:0≤gain) (first:ρ≤|c₁|) (second:ρ≤|c₂|) :
    let n:=Fintype.card I
    let p:=fun ξ=>(nativeRegisteredPencilMatrix j β rows ξ).det
    2*κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) u v) v| →
    let α:=fun t:ℝ=>1+a*(t+1/2)
    let law:Measure ℝ:=volume.restrict nativeRadialInterval
    let C:=CriticalEmbedding.NewBatch07.Sublevel.bivariateCoefficientLengthConstant n (1+r) (1+r)
    (law.prod law) {z:ℝ×ℝ | |p (shift+(α z.1*c₁) • u+(α z.2*c₂) • v)|≤gain*ρ^n*h^η} ≤
      ENNReal.ofReal (a⁻¹^2*(C*gain/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(η/(4*(n:ℝ)))) := by
  classical
  intro n p hessian α law C
  let mat:=nativeRegisteredPencilMatrix j β rows
  let Q:=nativeRadialDetPolynomial (c₁ • mat u) (c₂ • mat v) (mat shift)
  have nz:c₁≠0:=abs_pos.mp (scale.trans_le first)
  obtain ⟨degree,read,top⟩:=nativeRegisteredPencilMatrix_two_radii j β rows two u v shift c₁ c₂ nz
  have coeff:κ*ρ^n*h^(η/2)≤
      |((CriticalEmbedding.NewBatch07.Sublevel.partialEvalBivariate Q (RingHom.id ℝ)
        (0:Fin 1→ℝ)).coeff 2).coeff (n-2)| := by
    rw [top (0:Fin 1→ℝ),abs_mul,abs_mul,abs_div,abs_pow,abs_pow]
    rw [show |(2:ℝ)|=2 by norm_num]
    have products:ρ^n≤|c₁|^(n-2)*|c₂|^2:=by
      calc
        _ = ρ^(n-2)*ρ^2 := by rw [←pow_add,Nat.sub_add_cancel two]
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ scale.le first _) (pow_le_pow_left₀ scale.le second _)
          (sq_nonneg _) (pow_nonneg (abs_nonneg _) _)
    have lower:κ*h^(η/2)≤|(fderiv ℝ (fderiv ℝ p) u v) v|/2:=by linarith only [hessian]
    calc
      _ = ρ^n*(κ*h^(η/2)) := by ring
      _ ≤ _ := mul_le_mul products lower (mul_nonneg floor.le (Real.rpow_nonneg hp.le _))
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _))
  have test:=genuine_radial_pair_remez (n:=n) (i:=n-2) (j:=2) Q degree
    (by omega) (by omega) hp scale positive small floor nonneg coeff (fun _:Fin 1=>1)
  have eval (x y:ℝ):MvPolynomial.eval (Fin.cons y (Fin.cons x (fun _:Fin 1=>1))) Q=
      p (shift+(x*c₁) • u+(y*c₂) • v):=by
    refine (congrArg (fun v => MvPolynomial.eval v Q) ?_).trans (read x y)
    funext a
    fin_cases a <;> rfl
  simpa only [eval] using test

/-- Choose the exponent from the determinant calibration, then the augmented
Haar layouts. The same exponent and first amplitude ceiling pay the finite
local graph after the true number of nodes and first-mean costs are inserted. -/
theorem calibrated_joint_radial_stage_entry {Test BIdx F₁:Type*}
    [Fintype Test] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {codim₁:ℕ} (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal:Module.Basis BIdx ℝ F₁)
    (base:BufferedScalarAtlas L n M) (geometry:MixedPriceGeometry base)
    (stage grade sheets arityCap:ℕ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s}) (required:ℝ) :
    let early:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry stage grade rates
      (calibratedSpatialMomentGaussianSeedCosts costs base geometry stage grade 1 1 dimension exponent 1 1 1 1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∃degree>0,required<((degree+1:ℕ):ℝ)*early.β ∧ ∃slots>0,∃reserve>0,∃velocity>0,
      (∀k≤sheets,∀arity:Fin k→ℕ,(∀j,arity j≤arityCap)→RadialMomentStrata arity degree slots reserve ∧
       Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt slots≤velocity) ∧
      ∀(order:ℕ) (source position speed mass intensity shape frequency span:ℝ≥0)
        (fraction:{s:ℝ//0<s}) (oneDraw twoDraw:Test→ℝ≥0),
      let charged:=originalFirstMeanSeedCosts costs order source position speed
      let raw:=calibratedSpatialMomentGaussianSeedCosts charged base geometry stage grade
        (physicalMaterialOverlap (n:=n) M L*sheets) slots dimension exponent mass intensity shape frequency
      let par:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry stage grade rates raw
      par=early ∧ ∃cap>0,cap≤pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=codim₁)
        tensor dual normal base geometry stage grade rates raw fraction ∧ cap≤1 ∧
        ∀h:ℝ,0<h→ h≤cap→∀j:Test,
        let e:=blockExponent stage
        let halo:=(span:ℝ)*h^(e/2-par.β)
        let w:=33*h^(e/2-e/640)/128
        let x:=fun t:Fin 2=>if t=0 then e else e+2*par.β
        let step:=fun t:Fin 2=>Real.sqrt (h^(x t))*h^par.β
        let m:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
        let p:=(oneDraw j:ℝ)/reserve*h^(par.η-par.β)+(twoDraw j:ℝ)/reserve^2*
          h^((exponent j:ℝ)*par.η-2*(dimension j:ℝ)*par.β)
        0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧ Real.exp 1*p*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 := by
  classical
  intro early roomCap
  obtain ⟨degree,positive,enough,same⟩:=original_calibrated_moment_degree_before_count
    (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁) tensor dual normal base geometry stage grade rates costs dimension exponent required
  obtain ⟨slots,slotsPos,reserve,room,velocity,velocityPos,layouts⟩:=
    finite_radial_moment_layouts sheets arityCap degree
  refine ⟨degree,positive,enough,slots,slotsPos,reserve,room,velocity,velocityPos,layouts,?_⟩
  intro order source position speed mass intensity shape frequency span fraction oneDraw twoDraw charged raw par
  let count:=physicalMaterialOverlap (n:=n) M L*sheets
  let baseCap:=pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=codim₁)
    tensor dual normal base geometry stage grade rates raw fraction
  have bp:=pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=codim₁)
    tensor dual normal base geometry stage grade rates raw fraction
  have gap:=original_calibrated_spatial_moment_window (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁)
    tensor dual normal base geometry stage grade rates charged count slots dimension exponent mass intensity shape frequency
  let denom:ℝ≥0:=⟨reserve,room.le⟩
  choose entry hEntry small spend using fun j:Test=>
    exists_quartic_cluster_sampling_entry par (exponent j) (dimension j) roomCap sheets slots
      span (oneDraw j/denom) (twoDraw j/denom^2) (gap.2.2.2.2 j)
  obtain ⟨joint,jpos,below⟩:=positive_floor_on_finset entry hEntry Finset.univ
  refine ⟨same order count slots source position speed mass intensity shape frequency,
    min baseCap (min 1 joint),lt_min bp.1 (lt_min one_pos jpos),min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),?_⟩
  intro h hp within j
  have hdenom : (denom : ℝ) = reserve := rfl
  simpa only [NNReal.coe_div, NNReal.coe_pow, hdenom] using
    spend j h hp (((within.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (below j (Finset.mem_univ j)))

theorem calibrated_joint_radial_cell_entry {Test BIdx F₁:Type*}
    [Fintype Test] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {codim₁:ℕ} (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal:Module.Basis BIdx ℝ F₁)
    (base:BufferedScalarAtlas L n M) (geometry:MixedPriceGeometry base)
    (stage grade sheets arityCap:ℕ) (inverse:Fin 3→MixedInverseRates) (kernel:Fin 3→MaterialGridKernelCosts)
    (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s}) (required:ℝ) :
    let rates:=fun i=>MaterialGridKernelCosts.rates normal (inverse i)
    let spectral:=commonMaterialSpectralFraction (fun i=>(kernel i).spectralFraction tensor dual normal (inverse i))
    let early:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry stage grade rates
      (calibratedSpatialMomentGaussianSeedCosts costs base geometry stage grade 1 1 dimension exponent 1 1 1 1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    ∃degree>0,required<((degree+1:ℕ):ℝ)*early.β ∧ ∃slots>0,∃reserve>0,∃velocity>0,
      (∀k≤sheets,∀arity:Fin k→ℕ,(∀j,arity j≤arityCap)→RadialMomentStrata arity degree slots reserve ∧
       Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt slots≤velocity) ∧
      ∀(order:ℕ) (source position speed mass intensity shape frequency span:ℝ≥0)
        (fraction:{s:ℝ//0<s}) (oneDraw twoDraw:Test→ℝ≥0),
      let charged:=originalFirstMeanSeedCosts costs order source position speed
      let raw:=calibratedSpatialMomentGaussianSeedCosts charged base geometry stage grade
        (physicalMaterialOverlap (n:=n) M L*sheets) slots dimension exponent mass intensity shape frequency
      let par:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal base geometry stage grade rates raw
      par=early ∧ ∃cap>0,cap≤pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=codim₁)
        tensor dual normal base geometry stage grade rates raw fraction ∧ cap≤1 ∧
        ∀h:ℝ,∀hp:0<h,h≤cap→
        OriginalChargedRadialMeshAt base geometry par spectral (commonMaterialDeterminantPrice raw.determinant) h hp ∧
        ∀j:Test,
        let e:=blockExponent stage
        let halo:=(span:ℝ)*h^(e/2-par.β)
        let w:=33*h^(e/2-e/640)/128
        let x:=fun t:Fin 2=>if t=0 then e else e+2*par.β
        let step:=fun t:Fin 2=>Real.sqrt (h^(x t))*h^par.β
        let m:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
        let p:=(oneDraw j:ℝ)/reserve*h^(par.η-par.β)+(twoDraw j:ℝ)/reserve^2*
          h^((exponent j:ℝ)*par.η-2*(dimension j:ℝ)*par.β)
        0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧ Real.exp 1*p*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*m^4):ℕ)+1:ℝ)<1 := by
  classical
  intro rates spectral early roomCap
  obtain ⟨degree,hd,enough,slots,hs,reserve,hr,velocity,hv,layout,buy⟩:=
    calibrated_joint_radial_stage_entry (tensor:=tensor) (codim₁:=codim₁) dual normal base geometry
      stage grade sheets arityCap rates costs dimension exponent required
  refine ⟨degree,hd,enough,slots,hs,reserve,hr,velocity,hv,layout,?_⟩
  intro order source position speed mass intensity shape frequency span fraction oneDraw twoDraw charged raw par
  obtain ⟨same,joint,positive,rawCap,one,use⟩:=
    buy order source position speed mass intensity shape frequency span fraction oneDraw twoDraw
  obtain ⟨entry,ep,_,mesh⟩:=exists_original_charged_radial_mesh_entry base geometry par spectral
    (commonMaterialDeterminantPrice raw.determinant)
  refine ⟨same,min joint entry,lt_min positive ep,(min_le_left _ _).trans rawCap,(min_le_left _ _).trans one,?_⟩
  intro h hp bounded
  exact ⟨mesh h hp (bounded.trans (min_le_right _ _)),use h hp (bounded.trans (min_le_left _ _))⟩

end FixedSiteMomentPacket
end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
