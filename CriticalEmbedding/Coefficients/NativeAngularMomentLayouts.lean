import CriticalEmbedding.Coefficients.NativeRadialFieldRoom
import CriticalEmbedding.Coefficients.NativeFixedMomentAngularRemainder

/-!
# Native Angular & Radial Moment Layouts and Frozen Angular Jets

Extracted cleanly from `NativeMeasuredSmoothedShape.lean` (zero dependence on
`NativePurchasedShapeHistory`, `NativeOriginalMaterialSpectralRoom`, or `OriginalTerminalTemplates`),
preserving exact namespaces and signatures.
-/

noncomputable section

set_option quotPrecheck false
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
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.SignedPencils.P04

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section NativeAngularMomentLayouts

open MeasureTheory _root_.CriticalEmbedding.Endpoint Metric
open scoped ENNReal

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

/-- The finite labels for angular moments live on the product of the original
unit bodies. The product includes the one-point source of an empty layout. -/
abbrev nativeMomentBody {k : ℕ} (arity : Fin k → ℕ) :=
  Set.univ.pi (fun j : Fin k => nativeSamplingUnitBall (arity j))

def nativeMomentHaar {k : ℕ} (arity : Fin k → ℕ) : Measure (nativeMomentBody arity) :=
  compactMaterialHaar (nativeMomentBody arity)
    (Measure.pi (fun j : Fin k => (volume : Measure (NativeMarkSource 96 (arity j)))))

abbrev nativeMomentCoordinate {k : ℕ} (arity : Fin k → ℕ) (t : nativeMomentBody arity) :=
  (Module.finBasis ℝ ((j : Fin k) → NativeMarkSource 96 (arity j))).equivFun t.val

private theorem native_moment_body_eq_ball {k : ℕ} (arity : Fin k → ℕ) :
    nativeMomentBody arity = closedBall 0 1 := by
  ext θ
  simp only [nativeMomentBody,mem_univ_pi,nativeSamplingUnitBall,mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).symm

private theorem native_unit_haar_open_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (K : Set V) (same : K=closedBall 0 1) :
    (compactMaterialHaar K μ).IsOpenPosMeasure := by
  subst K
  let K : Set V := closedBall 0 1
  have ck : IsCompact K := isCompact_closedBall _ _
  refine ⟨?_⟩
  intro U op occupied
  obtain ⟨W,opened,rfl⟩ := isOpen_induced_iff.mp op
  obtain ⟨x,hx⟩ := occupied
  have limit : x.val∈closure (ball (0:V) 1) := by
    rw [closure_ball (0:V) one_ne_zero]
    exact x.property
  have meets := (_root_.mem_closure_iff.mp limit) W opened hx
  have mass := (opened.inter isOpen_ball).measure_pos μ meets
  have pull := congrArg (fun ν : Measure V => ν W) (compactMaterialHaar_spec K μ ck).2
  rw [Measure.map_apply measurable_subtype_coe opened.measurableSet,
    Measure.restrict_apply opened.measurableSet] at pull
  rw [pull]
  have hsub : W ∩ ball (0 : V) 1 ⊆ W ∩ K := fun _ h => ⟨h.1, ball_subset_closedBall h.2⟩
  exact (mass.trans_le (measure_mono hsub)).ne'

private theorem native_moment_coordinate_box {k : ℕ} (arity : Fin k → ℕ) :
    ∃ ε>0, Set.univ.pi (fun _ => Ioo (-ε) ε) ⊆ Set.range (nativeMomentCoordinate arity) := by
  let V := (j : Fin k) → NativeMarkSource 96 (arity j)
  let L := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let ε : ℝ := 1/(1+‖L.symm.toContinuousLinearMap‖)
  have den : 0<1+‖L.symm.toContinuousLinearMap‖ := by positivity
  have ep : 0<ε := div_pos one_pos den
  refine ⟨ε,ep,?_⟩
  intro u hu
  have bound : ‖u‖≤ε := (pi_norm_le_iff_of_nonneg ep.le).mpr (fun j => by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(hu j (mem_univ j)).1.le,(hu j (mem_univ j)).2.le⟩)
  have inBody : L.symm u ∈ nativeMomentBody arity := by
    rw [native_moment_body_eq_ball,mem_closedBall_zero_iff]
    calc
      ‖L.symm u‖ ≤ ‖L.symm.toContinuousLinearMap‖*‖u‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ (1+‖L.symm.toContinuousLinearMap‖)*ε :=
        mul_le_mul (by linarith) bound (norm_nonneg _) den.le
      _ = 1 := by dsimp [ε]; field_simp [den.ne']
  exact ⟨⟨L.symm u,inBody⟩,L.apply_symm_apply _⟩

/-- A layout can use every sufficiently large common slot count. All the
extra slots may move independently in open strata and get strictly positive
weights. The first slots already positively span the centered moment space. -/
private theorem material_moment_strata_eventually
    {Θ V : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [Nonempty Θ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : Measure Θ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (φ : Θ → V) (regular : Continuous φ) (integrable : Integrable φ μ)
    (faithful : AffineMomentFaithful φ) :
    ∃ n₀>0,∀ N:ℕ,n₀≤N →
      ∃ U:Fin N→Set Θ,(∀ i,IsOpen (U i) ∧ (U i).Nonempty) ∧
        ∀ node:Fin N→Θ,(∀ i,node i∈U i) →
          ∃ R:PositiveMomentRule μ φ N,R.node=node ∧
            Function.Surjective (fun a:Fin N→ℝ => (∑ i,a i,∑ i,a i • φ (node i))) := by
  classical
  let m := ∫ θ,φ θ ∂μ
  let v := fun θ => φ θ-m
  obtain ⟨n₀,hn,center,spans⟩ := exists_finite_centered_moment_menu v
    (centered_moments_positive μ φ regular integrable faithful)
  haveI : Nonempty (Fin n₀) := ⟨⟨0,hn⟩⟩
  obtain ⟨ε,r,hε,hr,stable⟩ := finite_positive_span_stable (v ∘ center)
    (fun u hu => by simpa only [Function.comp_apply,real_inner_comm] using spans u hu)
  refine ⟨n₀,hn,?_⟩
  intro N enough
  haveI : Nonempty (Fin N) := ⟨⟨0,hn.trans_le enough⟩⟩
  let U : Fin N→Set Θ := fun i => if hi:i.val<n₀ then
    {θ | ‖φ θ-φ (center ⟨i.val,hi⟩)‖<ε} else univ
  have each (i:Fin N) : IsOpen (U i) ∧ (U i).Nonempty := by
    dsimp only [U]
    split_ifs with hi
    · exact ⟨isOpen_lt (regular.sub continuous_const).norm continuous_const,
        center ⟨i.val,hi⟩,by simpa using hε⟩
    · exact ⟨isOpen_univ,univ_nonempty⟩
  refine ⟨U,each,?_⟩
  intro node inside
  let first : Fin n₀→Fin N := fun i => ⟨i.val,i.isLt.trans_le enough⟩
  have «near» (i:Fin n₀) : ‖v (node (first i))-(v ∘ center) i‖≤ε := by
    have h : ‖φ (node (first i))-φ (center i)‖<ε := by simpa [U,first,i.isLt] using inside (first i)
    have equal : v (node (first i))-(v ∘ center) i=φ (node (first i))-φ (center i) := by
      dsimp [v]; abel
    rw [equal]
    exact h.le
  have margin := (stable (fun i => v (node (first i))) «near»).1
  have sign (u:V) (hu:u≠0) : ∃ i, 0 < inner ℝ (v (node i)) u := by
    have hn := norm_pos_iff.mpr hu
    have unit : ‖(‖u‖⁻¹:ℝ) • u‖=1 := by
      simp [norm_smul, hn.ne']
    obtain ⟨i,hi⟩ := margin _ unit
    have pos : 0 < inner ℝ ((‖u‖⁻¹:ℝ) • u) (v (node (first i))) := hr.trans_le hi
    rw [real_inner_smul_left,real_inner_comm] at pos
    exact ⟨first i,(mul_pos_iff_of_pos_left (inv_pos.mpr hn)).mp pos⟩
  refine ⟨positiveMomentRule μ φ (hn.trans_le enough) node sign,rfl,?_⟩
  rintro ⟨mass,y⟩
  obtain ⟨a,same⟩ := centered_augmented_moments_surjective (v ∘ node) sign (mass,y-mass • m)
  have hmass : (∑ i,a i)=mass := congrArg Prod.fst same
  have hrow : (∑ i,a i • (φ (node i)-m))=y-mass • m := congrArg Prod.snd same
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hmass] at hrow
  refine ⟨a,Prod.ext hmass ?_⟩
  simpa only [sub_add_cancel] using congrArg (fun z:V => z+mass • m) hrow

abbrev nativeMomentRows {k : ℕ} (arity : Fin k → ℕ) (degree : ℕ) :=
  polynomialMoments (polynomialMomentExponent (σ:=Fin (Module.finrank ℝ
    ((j:Fin k)→NativeMarkSource 96 (arity j)))) degree) (nativeMomentCoordinate arity)

/-- The slots and open strata refer to the original product measure. Each
admissible tuple restores that measure's mass and polynomial integrals;
its square-root amplitudes have a uniform sum. -/
def NativeMomentStrata {k : ℕ} (arity : Fin k → ℕ) (degree count₁ : ℕ) : Prop :=
  let μ := nativeMomentHaar arity
  let φ := nativeMomentRows arity degree
  ∃ U:Fin count₁→Set (nativeMomentBody arity),
    (∀ i,IsOpen (U i) ∧ 0<μ (U i)) ∧
    ∃ rejection>0,∀ bad:Set (nativeMomentBody arity),μ bad≤ENNReal.ofReal rejection →
      (∃ node:Fin count₁→nativeMomentBody arity,∀ i,node i∈U i ∧ node i∉bad) ∧
      ∀ node:Fin count₁→nativeMomentBody arity,(∀ i,node i∈U i) →
        ∃ R:PositiveMomentRule (samplingProbability μ) φ count₁,R.node=node ∧
          Function.Surjective (fun a:Fin count₁→ℝ => (∑ i,a i,∑ i,a i • φ (node i))) ∧
          (∀ i,0<μ.real univ*R.weight i) ∧
          (∑ i,μ.real univ*R.weight i)=μ.real univ ∧
          (∀ p : MvPolynomial (Fin (Module.finrank ℝ ((j:Fin k)→NativeMarkSource 96 (arity j)))) ℝ,
            p.totalDegree≤degree →
              (∑ i,(μ.real univ*R.weight i)*MvPolynomial.eval (nativeMomentCoordinate arity (node i)) p)=
                ∫ θ,MvPolynomial.eval (nativeMomentCoordinate arity θ) p ∂μ) ∧
          ∀ (charge:Fin count₁→ℝ) (cap:ℝ),0≤cap → (∀ i,charge i≤cap) →
            (∑ i,Real.sqrt (μ.real univ*R.weight i)*charge i)≤
              Real.sqrt (μ.real univ)*Real.sqrt count₁*cap

private theorem native_moment_strata_at_large_count {k : ℕ} (arity : Fin k → ℕ) (degree : ℕ) :
    ∃ threshold>0,∀ N:ℕ,threshold≤N → NativeMomentStrata arity degree N := by
  classical
  let V := (j:Fin k)→NativeMarkSource 96 (arity j)
  let K := nativeMomentBody arity
  let μ := nativeMomentHaar arity
  let ν := samplingProbability μ
  have compact : IsCompact K := isCompact_univ_pi (fun j => nativeSamplingUnitBall_compact (arity j))
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have h0K : (0 : V) ∈ K := by
    change (0 : V) ∈ nativeMomentBody arity
    rw [native_moment_body_eq_ball]
    simp
  haveI : Nonempty K := ⟨⟨0, h0K⟩⟩
  haveI : IsFiniteMeasure μ := (compactMaterialHaar_spec K _ compact).1
  haveI : μ.IsOpenPosMeasure := native_unit_haar_open_pos _ K (native_moment_body_eq_ball arity)
  have nz : μ univ≠0 := isOpen_univ.measure_ne_zero μ univ_nonempty
  haveI : IsProbabilityMeasure ν := samplingProbability_univ μ nz
  haveI : ν.IsOpenPosMeasure := samplingProbability_openPos μ
  let coords : K→Fin (Module.finrank ℝ V)→ℝ := nativeMomentCoordinate arity
  have smoothCoords : Continuous coords :=
    (Module.finBasis ℝ V).equivFun.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  obtain ⟨ε,positive,contains⟩ := native_moment_coordinate_box arity
  let powers := polynomialMomentExponent (σ:=Fin (Module.finrank ℝ V)) degree
  have full := polynomialMoments_faithful_openBox powers
    (polynomialMomentExponent_injective degree) (polynomialMomentExponent_ne_zero degree) coords
    (fun _ => -ε) (fun _ => ε) (fun _ => neg_lt_self positive) contains
  have reg := polynomialMoments_continuous powers coords smoothCoords
  have hi := polynomialMoments_integrable ν powers coords smoothCoords
  obtain ⟨threshold,hthreshold,large⟩ := material_moment_strata_eventually ν _ reg hi full
  refine ⟨threshold,hthreshold,?_⟩
  intro N enough
  obtain ⟨U,op,read⟩ := large N enough
  obtain ⟨rej,posRej,sample⟩ := fixed_strata_good_nodes μ U (fun j => (op j).1) (fun j => (op j).2)
  refine ⟨U,fun j => ⟨(op j).1,(op j).1.measure_pos μ (op j).2⟩,rej,posRej,?_⟩
  intro bad small
  refine ⟨sample bad small,?_⟩
  intro node member
  obtain ⟨R,equal,onto⟩ := read node member
  have mass : 0<μ.real univ := ENNReal.toReal_pos nz (measure_ne_top μ _)
  refine ⟨R,equal,onto,fun j => mul_pos mass (R.positive j),
    by rw [← Finset.mul_sum,R.total,mul_one],?_,?_⟩
  · intro p deg
    rw [← equal]
    calc
      (∑ i,(μ.real univ*R.weight i)*MvPolynomial.eval (coords (R.node i)) p) =
          μ.real univ*(∑ i,R.weight i*MvPolynomial.eval (coords (R.node i)) p) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = μ.real univ*(∫ θ,MvPolynomial.eval (coords θ) p ∂ν) :=
        congrArg (μ.real univ * ·) (R.totalDegree_exact hi p deg)
      _ = _ := samplingProbability_integral μ _
  · intro charge cap hcap prices
    calc
      (∑ i,Real.sqrt (μ.real univ*R.weight i)*charge i) =
          Real.sqrt (μ.real univ)*(∑ i,Real.sqrt (R.weight i)*charge i) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            rw [Real.sqrt_mul mass.le,mul_assoc]
      _ ≤ Real.sqrt (μ.real univ)*(Real.sqrt N*cap) :=
        mul_le_mul_of_nonneg_left (R.sqrt_weight_budget hcap prices) (Real.sqrt_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm


section RadialMomentLayouts

private theorem radial_moment_coordinate_box {k : ℕ} (arity : Fin k → ℕ) :
    ∃ ε>0,Set.univ.pi (fun _ => Ioo (-ε) ε)⊆Set.range (radialMomentCoordinate arity) := by
  let V := radialMomentAmbient arity
  let K := radialMomentBody arity
  let L := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  have nb : L.symm ⁻¹' K∈𝓝 0 := by
    have atZero := mem_interior_iff_mem_nhds.mp (radial_moment_body_geometry arity).2.2
    exact L.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using atZero)
  obtain ⟨ε,hε,fit⟩ := Metric.mem_nhds_iff.mp nb
  refine ⟨ε/2,half_pos hε,?_⟩
  intro x hx
  have norm : ‖x‖≤ε/2 := (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i => by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(hx i (mem_univ _)).1.le,(hx i (mem_univ _)).2.le⟩
  have mem : L.symm x∈K := fit (Metric.mem_ball.mpr (by simpa using norm.trans_lt (half_lt_self hε)))
  exact ⟨⟨L.symm x,mem⟩,L.apply_symm_apply _⟩

def RadialFixedMomentPacket.atoms {k degree slots : ℕ} {arity : Fin k→ℕ}
    (packet : RadialFixedMomentPacket arity degree slots) : OriginalAngularAtoms (radialMomentHaar arity) where
  count := slots
  point := packet.rule.node
  weight := fun j => (radialMomentHaar arity).real univ*packet.rule.weight j
  positive := fun j => mul_pos packet.positive (packet.rule.positive j)
  mass := by rw [←Finset.mul_sum,packet.rule.total,mul_one]

def RadialMomentStrata {k : ℕ} (arity : Fin k → ℕ) (degree slots : ℕ) (reserve : ℝ) : Prop :=
  ∃ U : Fin slots → Set (radialMomentBody arity),
    (∀ j, IsOpen (U j) ∧ ENNReal.ofReal reserve ≤ radialMomentHaar arity (U j)) ∧
    ∀ node : Fin slots → radialMomentBody arity, (∀ j, node j ∈ U j) →
      ∃ packet : RadialFixedMomentPacket arity degree slots, packet.rule.node = node

private theorem radial_moment_strata_eventually {k : ℕ} (arity : Fin k→ℕ) (degree : ℕ) :
    ∃ n₀>0,∀slots:ℕ,n₀≤slots→∃reserve>0,RadialMomentStrata arity degree slots reserve := by
  classical
  let K := radialMomentBody arity
  let μ := radialMomentHaar arity
  let ν := samplingProbability μ
  let laws := fun j : Fin k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j)))
  haveI (j : Fin k) : (laws j).IsAddHaarMeasure := nativeRadialLaw_haar _
  obtain ⟨compact,_,zero⟩ := radial_moment_body_geometry arity
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  haveI : Nonempty K := ⟨⟨0,interior_subset zero⟩⟩
  haveI : IsFiniteMeasure μ := (compactMaterialHaar_spec K (Measure.pi laws) compact).1
  haveI : μ.IsOpenPosMeasure := radial_moment_open_pos arity
  have nz := isOpen_univ.measure_ne_zero μ univ_nonempty
  haveI : IsProbabilityMeasure ν := samplingProbability_univ μ nz
  haveI : ν.IsOpenPosMeasure := samplingProbability_openPos μ
  let V := radialMomentAmbient arity
  let coords := radialMomentCoordinate arity
  let powers := polynomialMomentExponent (σ:=Fin (finrank ℝ V)) degree
  have smooth : Continuous coords :=
    (Module.finBasis ℝ V).equivFun.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  obtain ⟨ε,hε,box⟩ := radial_moment_coordinate_box arity
  have full := polynomialMoments_faithful_openBox powers
    (polynomialMomentExponent_injective degree) (polynomialMomentExponent_ne_zero degree) coords
    (fun _ => -ε) (fun _ => ε) (fun _ => neg_lt_self hε) box
  have reg := polynomialMoments_continuous powers coords smooth
  have hi := polynomialMoments_integrable ν powers coords smooth
  obtain ⟨n₀,hn,large⟩ := material_moment_strata_eventually ν _ reg hi full
  refine ⟨n₀,hn,?_⟩
  intro slots enough
  obtain ⟨U,op,read⟩ := large slots enough
  have posU (j) : 0<μ.real (U j) := ENNReal.toReal_pos ((op j).1.measure_ne_zero μ (op j).2) (measure_ne_top _ _)
  obtain ⟨reserve,positive,small⟩ := positive_floor_on_finset (fun j => μ.real (U j)) posU Finset.univ
  refine ⟨reserve,positive,U,fun j => ⟨(op j).1,?_⟩,?_⟩
  · exact (ENNReal.ofReal_le_ofReal (small j (Finset.mem_univ _))).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  · intro node member
    obtain ⟨R,eqn,rank⟩ := read node member
    subst node
    refine ⟨⟨R,rank,?_,ENNReal.toReal_pos nz (measure_ne_top μ _)⟩,rfl⟩
    intro p deg
    calc
      (∑i,(μ.real univ*R.weight i)*MvPolynomial.eval (coords (R.node i)) p) =
          μ.real univ*(∑i,R.weight i*MvPolynomial.eval (coords (R.node i)) p) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = μ.real univ*(∫ θ,MvPolynomial.eval (coords θ) p ∂ν) :=
        congrArg (μ.real univ * ·) (R.totalDegree_exact hi p deg)
      _ = _ := samplingProbability_integral μ _

/-- The slot count, stratum mass and square-root mass allowance precede
all material grids and labels. The layout index here is the old angular
arity. Its radial extension is included in the ambient moment dimension. -/
theorem finite_radial_moment_layouts (countCap arityCap degree : ℕ) :
    ∃ slots>0,∃ reserve>0,∃ velocity>0,∀ k≤countCap,∀arity : Fin k→ℕ,(∀j,arity j≤arityCap) →
      RadialMomentStrata arity degree slots reserve ∧
      Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt slots≤velocity := by
  classical
  let Layout := Σ k:Fin (countCap+1),Fin k.val→Fin (arityCap+1)
  let dims (t:Layout) : Fin t.1.val→ℕ := fun j => (t.2 j).val
  choose need pos works using fun t:Layout => radial_moment_strata_eventually (dims t) degree
  let slots := 1+∑t:Layout,need t
  have enough (t:Layout) : need t≤slots := by
    have one := Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset Layout))=>Nat.zero_le (need j)) (Finset.mem_univ t)
    dsimp [slots]; omega
  choose lim positive paid using fun t:Layout => works t slots (enough t)
  obtain ⟨reserve,rpos,small⟩ := positive_floor_on_finset lim positive Finset.univ
  let cost (t:Layout) := Real.sqrt ((radialMomentHaar (dims t)).real univ)*Real.sqrt slots
  have nc (t:Layout) : 0≤cost t := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨slots,by dsimp [slots]; omega,reserve,rpos,1+∑t:Layout,cost t,
    by have := Finset.sum_nonneg (s:=Finset.univ) (fun t _ => nc t); linarith,?_⟩
  intro k hk arity ha
  let t : Layout := ⟨⟨k,Nat.lt_succ_of_le hk⟩,fun j => ⟨arity j,Nat.lt_succ_of_le (ha j)⟩⟩
  obtain ⟨U,opened,correct⟩ := paid t
  have bd := Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset Layout))=>nc j) (Finset.mem_univ t)
  exact ⟨⟨U,fun j => ⟨(opened j).1,(ENNReal.ofReal_le_ofReal (small t (Finset.mem_univ _))).trans (opened j).2⟩,
    correct⟩,show cost t≤1+∑u:Layout,cost u by linarith⟩

end RadialMomentLayouts

/-- A single count works for every finite layout allowed by the early label
and arity bounds. No room, amplitude, mesh, or family of spectral failures
has been chosen when the count is fixed. -/
theorem finite_native_moment_layouts (countCap arityCap degree : ℕ) :
    ∃ N>0,∃ amplitude>0,∀ k:ℕ,k≤countCap → ∀ arity:Fin k→ℕ,(∀ j,arity j≤arityCap) →
      NativeMomentStrata arity degree N ∧
        Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt N≤amplitude := by
  classical
  let Layout := Σ k:Fin (countCap+1),Fin k.val→Fin (arityCap+1)
  let dims (t:Layout) : Fin t.1.val→ℕ := fun j => (t.2 j).val
  choose need pos works using fun t:Layout => native_moment_strata_at_large_count (dims t) degree
  let N := 1+∑ t:Layout,need t
  let cost (t:Layout) := Real.sqrt ((nativeMomentHaar (dims t)).real univ)*Real.sqrt N
  have nn (t:Layout) : 0≤cost t := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have total : 0≤∑ t:Layout,cost t := Finset.sum_nonneg (fun j _ => nn j)
  refine ⟨N,by dsimp [N]; omega,1+∑ t:Layout,cost t,by linarith,?_⟩
  intro k hk arity ha
  let t : Layout := ⟨⟨k,Nat.lt_succ_of_le hk⟩,fun j => ⟨arity j,Nat.lt_succ_of_le (ha j)⟩⟩
  have hn₀ := Finset.single_le_sum (fun j _ => Nat.zero_le (need j)) (Finset.mem_univ t)
  have hn : need t≤N := by dsimp [N]; omega
  have hc := Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ t)
  exact ⟨works t N hn,show cost t≤_ by linarith⟩

/-- An admissible choice in the early strata carries both the raw Haar masses
and its normalized polynomial moment rule on exactly the same slots. -/
structure NativeFixedMomentPacket {k:ℕ} (arity:Fin k→ℕ) (degree slots:ℕ) where
  rule : PositiveMomentRule (samplingProbability (nativeMomentHaar arity))
    (nativeMomentRows arity degree) slots
  full : Function.Surjective (fun a:Fin slots→ℝ =>
    (∑ i,a i,∑ i,a i • nativeMomentRows arity degree (rule.node i)))
  positive : ∀ i,0<(nativeMomentHaar arity).real univ*rule.weight i
  mass : (∑ i,(nativeMomentHaar arity).real univ*rule.weight i)=(nativeMomentHaar arity).real univ
  exact_polynomial : ∀ p:MvPolynomial
    (Fin (Module.finrank ℝ ((j:Fin k)→NativeMarkSource 96 (arity j)))) ℝ,p.totalDegree≤degree →
    (∑ i,((nativeMomentHaar arity).real univ*rule.weight i)*
      MvPolynomial.eval (nativeMomentCoordinate arity (rule.node i)) p)=
      ∫ θ,MvPolynomial.eval (nativeMomentCoordinate arity θ) p ∂(nativeMomentHaar arity)
  sqrt_charge : ∀ (cost:Fin slots→ℝ) (bound:ℝ),0≤bound → (∀ i,cost i≤bound) →
    (∑ i,Real.sqrt ((nativeMomentHaar arity).real univ*rule.weight i)*cost i)≤
      Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots*bound

/-- The rejected set and its mass are measured on the original angular body;
the number of positions is the one already fixed by the early layout. -/
theorem NativeMomentStrata.select {k degree slots:ℕ} {arity:Fin k→ℕ}
    (paid:NativeMomentStrata arity degree slots) :
    ∃ U:Fin slots→Set (nativeMomentBody arity),
      (∀ i,IsOpen (U i) ∧ 0<nativeMomentHaar arity (U i)) ∧
      ∃ rejection>0,∀ bad:Set (nativeMomentBody arity),
        nativeMomentHaar arity bad≤ENNReal.ofReal rejection →
        ∃ packet:NativeFixedMomentPacket arity degree slots,
          ∀ i,packet.rule.node i∈U i ∧ packet.rule.node i∉bad := by
  obtain ⟨U,opened,rejection,positive,select⟩:=paid
  refine ⟨U,opened,rejection,positive,?_⟩
  intro bad limit
  obtain ⟨available,correct⟩:=select bad limit
  obtain ⟨node,hits⟩:=available
  obtain ⟨rule,same,rank,positive,mass,exactness,sqrtFee⟩:=correct node (fun i=>(hits i).1)
  subst node
  exact ⟨⟨rule,rank,positive,mass,exactness,sqrtFee⟩,hits⟩

/-- A sampler may reject a different small set when choosing each slot.
The correction applies to every resulting tuple in these same strata. -/
def NativeMomentStrataAt {k:ℕ} (arity:Fin k→ℕ) (degree slots:ℕ) (rejection:ℝ) : Prop :=
  ∃ U:Fin slots→Set (nativeMomentBody arity),
    (∀ i,IsOpen (U i) ∧ 0<nativeMomentHaar arity (U i)) ∧
    (∀ i (bad:Set (nativeMomentBody arity)),nativeMomentHaar arity bad≤ENNReal.ofReal rejection →
      ∃ t∈U i,t∉bad) ∧
    ∀ node:Fin slots→nativeMomentBody arity,(∀ i,node i∈U i) →
      ∃ packet:NativeFixedMomentPacket arity degree slots,packet.rule.node=node

theorem NativeMomentStrata.rejection_window {k degree slots:ℕ} {arity:Fin k→ℕ}
    (paid:NativeMomentStrata arity degree slots) :
    ∃ rejection>0,NativeMomentStrataAt arity degree slots rejection := by
  obtain ⟨U,openU,size,hsize,select⟩:=paid
  refine ⟨size,hsize,U,openU,?_,?_⟩
  · intro j bad limit
    obtain ⟨node,pick⟩:=(select bad limit).1
    exact ⟨node j,pick j⟩
  · intro node inside
    have small:nativeMomentHaar arity (∅:Set (nativeMomentBody arity))≤ENNReal.ofReal size:=by simp
    obtain ⟨rule,same,rank,positive,mass,exactness,sqrtFee⟩:=(select ∅ small).2 node inside
    subst node
    exact ⟨⟨rule,rank,positive,mass,exactness,sqrtFee⟩,rfl⟩

theorem finite_native_moment_rejection (countCap arityCap degree slots:ℕ)
    (layouts:∀ k≤countCap,∀ arity:Fin k→ℕ,(∀ j,arity j≤arityCap) → NativeMomentStrata arity degree slots) :
    ∃ rejection>0,∀ k≤countCap,∀ arity:Fin k→ℕ,(∀ j,arity j≤arityCap) →
      NativeMomentStrataAt arity degree slots rejection := by
  classical
  let Layout:=Σ k:Fin (countCap+1),Fin k.val→Fin (arityCap+1)
  let arities:=fun t:Layout=>(fun j:Fin t.1.val=>(t.2 j).val)
  have selected (t:Layout) := (layouts t.1.val (Nat.le_of_lt_succ t.1.isLt) (arities t)
    (fun j=>Nat.le_of_lt_succ (t.2 j).isLt)).rejection_window
  choose size positive fits using selected
  let total:=1+∑ t:Layout,(size t)⁻¹
  have inverse (t:Layout):0≤(size t)⁻¹:=inv_nonneg.mpr (positive t).le
  have htotal:0<total:=lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg (fun t _=>inverse t)))
  refine ⟨1/total,div_pos one_pos htotal,?_⟩
  intro k hk arity ha
  let t:Layout:=⟨⟨k,Nat.lt_succ_of_le hk⟩,fun j=>⟨arity j,Nat.lt_succ_of_le (ha j)⟩⟩
  have le:(size t)⁻¹≤total:=by
    have single:=Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset Layout))=>inverse j) (Finset.mem_univ t)
    dsimp only [total]
    linarith
  have small:1/total≤size t:=(div_le_iff₀ htotal).mpr (calc
    1=size t*(size t)⁻¹:=(mul_inv_cancel₀ (positive t).ne').symm
    _≤size t*total:=mul_le_mul_of_nonneg_left le (positive t).le)
  obtain ⟨U,hU,pick,correct⟩:=fits t
  exact ⟨U,hU,fun j bad b=>pick j bad (b.trans (ENNReal.ofReal_le_ofReal small)),correct⟩

def NativeFixedMomentPacket.atoms {k degree slots:ℕ} {arity:Fin k→ℕ}
    (P:NativeFixedMomentPacket arity degree slots) : OriginalAngularAtoms (nativeMomentHaar arity) where
  count:=slots
  point:=P.rule.node
  weight:=fun i=>(nativeMomentHaar arity).real univ*P.rule.weight i
  positive:=P.positive
  mass:=P.mass

open Convergence Convergence.Smoothing Correction.Phase1 in
/-- The true physical velocity, including the derivative of a spatial mask
already present in either position, is charged at the same positive masses
as the selected polynomial rule. -/
theorem NativeFixedMomentPacket.physical_velocity {k degree slots:ℕ} {arity:Fin k→ℕ}
    (P:NativeFixedMomentPacket arity degree slots)
    (G:GlobalSamplingPrimary (nativeMomentBody arity) n M)
    (x:M) (v:TangentSpace IM x) (cap:ℝ) (hcap:0≤cap)
    (raw:∀ i,‖actualVelocity (I:=IM) (G.realPosition (P.rule.node i)) x v‖+
      ‖actualVelocity (I:=IM) (G.imagPosition (P.rule.node i)) x v‖≤cap) :
    (∑ i:Fin slots,(‖actualVelocity (I:=IM) ((P.atoms.positions G).realPosition i) x v‖+
      ‖actualVelocity (I:=IM) ((P.atoms.positions G).imagPosition i) x v‖))≤
      Real.sqrt ((nativeMomentHaar arity).real univ)*Real.sqrt slots*cap := by
  let cost:=fun i:Fin slots=>‖actualVelocity (I:=IM) (G.realPosition (P.rule.node i)) x v‖+
    ‖actualVelocity (I:=IM) (G.imagPosition (P.rule.node i)) x v‖
  have equal (i:Fin slots) (V:M→CriticalEmbedding.E (criticalDim n))
      (smooth:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ V) :
      ‖actualVelocity (I:=IM) (Real.sqrt (P.atoms.weight i) • V) x v‖=
        Real.sqrt (P.atoms.weight i)*‖actualVelocity (I:=IM) V x v‖ := by
    rw [show actualVelocity (I:=IM) (Real.sqrt (P.atoms.weight i) • V) x =
      Real.sqrt (P.atoms.weight i) • actualVelocity (I:=IM) V x from
        ambientDerivative_const_rescale V smooth (Real.sqrt (P.atoms.weight i)) x]
    simp only [_root_.smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _=∑ i:Fin slots,Real.sqrt (P.atoms.weight i)*cost i:=by
      apply Finset.sum_congr rfl
      intro i _
      change ‖actualVelocity (I:=IM) (Real.sqrt (P.atoms.weight i) • G.realPosition (P.rule.node i)) x v‖+
        ‖actualVelocity (I:=IM) (Real.sqrt (P.atoms.weight i) • G.imagPosition (P.rule.node i)) x v‖=_
      dsimp only [cost]
      rw [equal i _ (G.realSmooth _),equal i _ (G.imagSmooth _),mul_add]
    _≤_:=P.sqrt_charge cost cap hcap raw


abbrev NativeMomentSpace {k:ℕ} (arity:Fin k→ℕ) :=
  (j:Fin k)→NativeMarkSource 96 (arity j)

def nativeMomentEuclidean {k:ℕ} (arity:Fin k→ℕ) :
    NativeMomentSpace arity ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (NativeMomentSpace arity))) :=
  (Module.finBasis ℝ (NativeMomentSpace arity)).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv _ ℝ).symm

theorem nativeMomentEuclidean_vector {k:ℕ} (arity:Fin k→ℕ) (θ:nativeMomentBody arity) :
    nativeMomentEuclidean arity θ.val=angularVector (nativeMomentCoordinate arity) θ := rfl

/-- A cutoff is only used to apply a whole-space calculus identity. All
charged derivatives are evaluated where the extended field has its original germ. -/
private theorem native_compact_smooth_germs {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f:X→Y) {Ω K:Set X} (opened:IsOpen Ω) (smooth:ContDiffOn ℝ ∞ f Ω)
    (compact:IsCompact K) (inside:K⊆Ω) :
    ∃ g:X→Y,ContDiff ℝ ∞ g ∧ ∀ x∈K,g=ᶠ[𝓝 x] f := by
  obtain ⟨cut,off,hOn,_⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ,X) (n:=(⊤ : ℕ∞)) opened.isClosed_compl compact.isClosed
      (Set.disjoint_left.mpr (fun _ hx hk=>hx (inside hk)))
  let g:=fun x=>cut x • f x
  have sc:ContDiff ℝ ∞ (fun x:X=>cut x):=contMDiff_iff_contDiff.mp cut.contMDiff
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun x=>?_),?_⟩
  · by_cases hx:x∈Ω
    · exact sc.contDiffAt.smul (smooth.contDiffAt (opened.mem_nhds hx))
    · have zero:∀ᶠ z in 𝓝 x,cut z=0:=off.filter_mono (nhds_le_nhdsSet hx)
      apply (contDiffAt_const (c:=(0:Y))).congr_of_eventuallyEq
      filter_upwards [zero] with z hz
      simp [g,hz]
  · intro x hx
    have one:∀ᶠ z in 𝓝 x,cut z=1:=hOn.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [one] with z hz
    simp [g,hz]

private theorem native_linear_pullback_jet_bound {X Y V:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L:X→L[ℝ]Y) (f:Y→V)
    (reg:ContDiff ℝ ∞ f) (x:X) (order:ℕ) :
    ‖iteratedFDeriv ℝ order (f ∘ L) x‖≤‖iteratedFDeriv ℝ order f (L x)‖*‖L‖^order := by
  rw [L.iteratedFDeriv_comp_right reg x (by simp : (order : ℕ∞ω) ≤ (∞ : ℕ∞ω))]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ order f (L x)).norm_compContinuousLinearMap_le (fun _:Fin order=>L)

private theorem native_moment_transform_bound {k:ℕ} {arity:Fin k→ℕ} (Host:Type*)
    [NormedAddCommGroup Host] [NormedSpace ℝ Host]
    {Angle:Type*} [NormedAddCommGroup Angle] [NormedSpace ℝ Angle]
    (read:NativeMomentSpace arity→L[ℝ]Angle) (contract:‖read‖≤1) {B:ℝ}
    (one:1≤B) (coordinate:‖(nativeMomentEuclidean arity).symm.toContinuousLinearMap‖≤B) :
    let e:=nativeMomentEuclidean arity
    let op:=((read.comp e.symm.toContinuousLinearMap).comp (ContinuousLinearMap.snd ℝ Host _)).prod
      (ContinuousLinearMap.fst ℝ Host _)
    max 1 ‖op‖≤B := by
  intro e op
  apply max_le one
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans one)
  intro u
  change max ‖read (e.symm u.2)‖ ‖u.1‖≤B*‖u‖
  apply max_le
  · calc
      _≤‖read‖*‖e.symm u.2‖:=read.le_opNorm _
      _≤‖e.symm u.2‖:=by simpa using mul_le_mul_of_nonneg_right contract (norm_nonneg _)
      _≤‖e.symm.toContinuousLinearMap‖*‖u.2‖:=e.symm.toContinuousLinearMap.le_opNorm _
      _≤B*‖u‖:=mul_le_mul coordinate (le_max_right _ _) (norm_nonneg _) (zero_le_one.trans one)
  · change ‖u.1‖ ≤ B * ‖u‖
    exact (le_max_left ‖u.1‖ ‖u.2‖).trans (by
      change ‖u‖ ≤ B * ‖u‖
      simpa only [one_mul] using mul_le_mul_of_nonneg_right one (norm_nonneg u))

theorem finite_native_moment_coordinate_price (countCap arityCap:ℕ) :
    ∃ B:ℝ,1≤B ∧ ∀ k≤countCap,∀ arity:Fin k→ℕ,(∀ j,arity j≤arityCap) →
      ‖(nativeMomentEuclidean arity).toContinuousLinearMap‖≤B ∧
      ‖(nativeMomentEuclidean arity).symm.toContinuousLinearMap‖≤B := by
  classical
  let Layout:=Σ k:Fin (countCap+1),Fin k.val→Fin (arityCap+1)
  let amount:=fun t:Layout=>
    let e:=nativeMomentEuclidean (fun j:Fin t.1.val=>(t.2 j).val)
    max ‖e.toContinuousLinearMap‖ ‖e.symm.toContinuousLinearMap‖
  have nn (t:Layout):0≤amount t:=(norm_nonneg _).trans (le_max_left _ _)
  refine ⟨1+∑t:Layout,amount t,le_add_of_nonneg_right (Finset.sum_nonneg (fun t _=>nn t)),?_⟩
  intro k hk arity ha
  let t:Layout:=⟨⟨k,Nat.lt_succ_of_le hk⟩,fun j=>⟨arity j,Nat.lt_succ_of_le (ha j)⟩⟩
  have sum:amount t≤∑u:Layout,amount u:=Finset.single_le_sum (fun u _=>nn u) (Finset.mem_univ t)
  have all:amount t≤1+∑u:Layout,amount u:=by linarith
  exact ⟨(le_max_left _ _).trans all,(le_max_right _ _).trans all⟩

private theorem native_shifted_pullback_jet {X Y V:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L:X→L[ℝ]Y) (contract:‖L‖≤1) (b:Y) (f:Y→V) {U:Set Y}
    (opened:IsOpen U) (smooth:ContDiffOn ℝ ∞ f U) (x:X) (member:b+L x∈U) (k:ℕ) :
    ‖iteratedFDeriv ℝ k (fun u=>f (b+L u)) x‖≤‖iteratedFDeriv ℝ k f (b+L x)‖ := by
  obtain ⟨g,reg,germs⟩:=native_compact_smooth_germs f opened smooth
    (isCompact_singleton (x:=b+L x)) (singleton_subset_iff.mpr member)
  have eqn:=germs (b+L x) (mem_singleton _)
  have lift : (fun u => g (b + L u)) =ᶠ[𝓝 x] (fun u => f (b + L u)) :=
    eqn.comp_tendsto (continuous_const.add L.continuous).continuousAt
  rw [←(lift.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,←(eqn.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
  apply (native_linear_pullback_jet_bound L (fun t=>g (b+t))
    (reg.comp (contDiff_const.add contDiff_id)) x k).trans
  rw [iteratedFDeriv_comp_add_left]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) contract)

/-- Only the outer field is differentiated in the high angular slots.
The assigned raw original Haar measure and the actual corrected nodes
occur on the two sides of the material jet comparison. -/
private abbrev registeredMomentCoordinate {k:ℕ} {arity:Fin k→ℕ}
    (K:Set (NativeMomentSpace arity)) (θ:K) :=
  (Module.finBasis ℝ (NativeMomentSpace arity)).equivFun θ.val

private theorem radial_moment_norm_le_one {k:ℕ} (arity:Fin k→ℕ) (θ:radialMomentBody arity) :
    ‖θ.val‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  have member:=θ.property j (mem_univ _)
  have old:‖(nativeRadialSourceSplit (arity j) (θ.val j)).1‖≤1:=
    mem_closedBall_zero_iff.mp member.1
  have rad:‖(nativeRadialSourceSplit (arity j) (θ.val j)).2‖≤1 := by
    rw [Real.norm_eq_abs,abs_le]
    have h := member.2
    exact ⟨(show -(1:ℝ)≤ -(1/2:ℝ) by norm_num).trans h.1,
      h.2.trans (by norm_num : (1/2:ℝ)≤1)⟩
  apply max_le ((le_max_left _ _).trans old)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro u
  refine Fin.cases rad (fun v=>?_) u
  exact (norm_le_pi_norm (fun w:Fin (arity j)=>(θ.val j).2 w.succ) v).trans
    ((le_max_right _ _).trans old)

private theorem registered_material_remainder
    {k degree slots:ℕ} {arity:Fin k→ℕ} (K:Set (NativeMomentSpace arity))
    (ck:IsCompact K) (inBall:∀θ:K,‖θ.val‖≤1) (μ:Measure K) [IsFiniteMeasure μ] (mass:μ univ≠0)
    (rule:PositiveMomentRule (samplingProbability μ)
      (polynomialMoments (polynomialMomentExponent (σ:=Fin (finrank ℝ (NativeMomentSpace arity))) degree)
        (registeredMomentCoordinate K)) slots)
    {Space:Type} {Host Angle Out:Type*}
    [NormedAddCommGroup Space] [NormedSpace ℝ Space] [FiniteDimensional ℝ Space]
    [NormedAddCommGroup Host] [NormedSpace ℝ Host] [FiniteDimensional ℝ Host]
    [NormedAddCommGroup Angle] [NormedSpace ℝ Angle] [FiniteDimensional ℝ Angle]
    [NormedAddCommGroup Out] [NormedSpace ℝ Out] [CompleteSpace Out]
    (raw:Angle×Host→Out) (read:NativeMomentSpace arity→L[ℝ]Angle)
    (host:Space→Host) (z:Space) (m:ℕ) (scale radius fee hostFee:ℝ)
    (positive:0<scale) (small:0≤radius) (nonneg:0≤fee) (one:1≤hostFee)
    {U:Set (Angle×Host)} (openU:IsOpen U) (rawSmooth:ContDiffOn ℝ ∞ raw U)
    (path:∀ θ:K,∀t∈Icc (0:ℝ) 1,(t • (radius • read θ.val),host z)∈U)
    {V:Set Space} (openV:IsOpen V) (hz:z∈V) (hostSmooth:ContDiffOn ℝ ∞ host V)
    (outer:∀ θ:K,∀t∈Icc (0:ℝ) 1,∀ l≤m,
      ‖iteratedFDeriv ℝ (degree+1+l) raw (t • (radius • read θ.val),host z)‖≤fee)
    (inner:∀ l,1≤l→l≤m→scale^l*‖iteratedFDeriv ℝ l host z‖≤hostFee) :
    let e:=nativeMomentEuclidean arity
    let transform:=((read.comp e.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.snd ℝ Host _)).prod (ContinuousLinearMap.fst ℝ Host _)
    let price:=fee*(max 1 ‖transform‖)^(degree+1+m)
    let jets:=fun θ:K=>iteratedFDeriv ℝ m
      (fun u=>raw (radius • read θ.val,host u)) z
    scale^m*‖(∑i,(μ.real univ*rule.weight i) • jets (rule.node i))-∫ θ,jets θ ∂μ‖≤
      μ.real univ*
      ((2*(m.factorial:ℝ)*price*hostFee^m*‖e.toContinuousLinearMap‖^(degree+1)/
        (degree.factorial:ℝ))*radius^(degree+1)) := by
  classical
  intro e transform price jets
  let ν:=samplingProbability μ
  haveI : CompactSpace K:=isCompact_iff_compactSpace.mp ck
  haveI : IsProbabilityMeasure ν:=samplingProbability_univ μ mass
  let xy:=fun p:ℝ×K=>(p.1 • (radius • read p.2.val),host z)
  let body:=xy '' (Icc (0:ℝ) 1 ×ˢ (univ:Set K))
  have cb:IsCompact body:=(isCompact_Icc.prod isCompact_univ).image
    ((continuous_fst.smul ((read.continuous.comp (continuous_subtype_val.comp continuous_snd)).const_smul radius)).prodMk continuous_const)
  obtain ⟨R,sR,germR⟩:=native_compact_smooth_germs raw openU rawSmooth cb
    (fun _ ⟨p,mem,equal⟩=>equal ▸ path p.2 p.1 mem.1)
  obtain ⟨H,sH,germH⟩:=native_compact_smooth_germs host openV hostSmooth
    (isCompact_singleton (x:=z)) (singleton_subset_iff.mpr hz)
  have atH:=germH z (mem_singleton _)
  have atR (θ:K) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):R=ᶠ[𝓝 (t • (radius • read θ.val),host z)] raw:=
    germR _ ⟨(t,θ),⟨ht,mem_univ _⟩,rfl⟩
  have coord (θ:K):e.symm (angularVector (registeredMomentCoordinate K) θ)=θ.val:=e.symm_apply_apply θ.val
  have size (θ:K):‖angularVector (registeredMomentCoordinate K) θ‖≤‖e.toContinuousLinearMap‖:=by
    have hbody:=inBall θ
    exact (e.toContinuousLinearMap.le_opNorm θ.val).trans (mul_le_of_le_one_right (norm_nonneg _) hbody)
  have decode (θ:K) (t:ℝ):transform (H z,0+t • (radius • angularVector (registeredMomentCoordinate K) θ))=
      (t • (radius • read θ.val),host z):=by
    simp [transform,coord,atH.eq_of_nhds]
  have priced (θ:K) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (l:ℕ) (hl:l≤m):
      ‖iteratedFDeriv ℝ (degree+1+l) (R ∘ transform)
        (H z,0+t • (radius • angularVector (registeredMomentCoordinate K) θ))‖≤price:=by
    apply (native_linear_pullback_jet_bound transform R sR _ _).trans
    rw [decode,((atR θ t ht).iteratedFDeriv (𝕜:=ℝ) _).self_of_nhds]
    exact mul_le_mul (outer θ t ht l hl)
      ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
        (pow_le_pow_right₀ (le_max_left 1 _) (by omega)))
      (pow_nonneg (norm_nonneg _) _) nonneg
  have hInner (l:ℕ) (hp:1≤l) (hl:l≤m):scale^l*‖iteratedFDeriv ℝ l H z‖≤hostFee:=by
    rw [(atH.iteratedFDeriv (𝕜:=ℝ) l).self_of_nhds]
    exact inner l hp hl
  have cc:Continuous (registeredMomentCoordinate K):=
    (Module.finBasis ℝ (NativeMomentSpace arity)).equivFun.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  have bound:=original_fixed_moment_angular_remainder rule cc (R ∘ transform)
    (sR.comp transform.contDiff) H sH z 0 m positive one (mul_nonneg nonneg (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _))
    small size priced hInner
  have ident (θ:K):originalMaterialAngularJet (R ∘ transform) H z m
      (0+radius • angularVector (registeredMomentCoordinate K) θ)=jets θ:=by
    suffices eq:(fun u:Space=>(R ∘ transform) (H u,0+radius • angularVector (registeredMomentCoordinate K) θ))=ᶠ[𝓝 z]
        (fun u:Space=>raw (radius • read θ.val,host u)) from
      (eq.iteratedFDeriv (𝕜:=ℝ) m).self_of_nhds
    have go:Tendsto (fun u:Space=>(radius • read θ.val,H u)) (𝓝 z) (𝓝 (radius • read θ.val,host z)):=by
      rw [←atH.eq_of_nhds]
      exact continuousAt_const.prodMk sH.continuous.continuousAt
    have nearby:=((by simpa only [one_smul] using atR θ 1 (right_mem_Icc.mpr zero_le_one))
      : R=ᶠ[𝓝 (radius • read θ.val,host z)] raw).comp_tendsto go
    filter_upwards [nearby,atH] with u h g
    simpa [Function.comp_apply,transform,coord,g] using h
  change scale^m*‖(∑ i,rule.weight i • originalMaterialAngularJet (R ∘ transform) H z m
    (0+radius • angularVector (registeredMomentCoordinate K) (rule.node i)))-
    ∫ θ,originalMaterialAngularJet (R ∘ transform) H z m
      (0+radius • angularVector (registeredMomentCoordinate K) θ) ∂ν‖≤_ at bound
  simp only [ident] at bound
  have identity:(∑i,(μ.real univ*rule.weight i) • jets (rule.node i))-∫ θ,jets θ ∂μ=
      μ.real univ • ((∑ i,rule.weight i • jets (rule.node i))-∫ θ,jets θ ∂ν):=by
    rw [smul_sub,Finset.smul_sum,samplingProbability_integral]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (smul_smul (μ.real univ) (rule.weight i) (jets (rule.node i))).symm
  rw [identity,norm_smul,Real.norm_eq_abs,abs_of_nonneg MeasureTheory.measureReal_nonneg,←mul_assoc,
    mul_comm (scale^m) (μ.real univ),mul_assoc]
  exact mul_le_mul_of_nonneg_left bound MeasureTheory.measureReal_nonneg

theorem NativeFixedMomentPacket.material_remainder
    {k degree slots:ℕ} {arity:Fin k→ℕ} (P:NativeFixedMomentPacket arity degree slots)
    {Space:Type} {Host Angle Out:Type*}
    [NormedAddCommGroup Space] [NormedSpace ℝ Space] [FiniteDimensional ℝ Space]
    [NormedAddCommGroup Host] [NormedSpace ℝ Host] [FiniteDimensional ℝ Host]
    [NormedAddCommGroup Angle] [NormedSpace ℝ Angle] [FiniteDimensional ℝ Angle]
    [NormedAddCommGroup Out] [NormedSpace ℝ Out] [CompleteSpace Out]
    (raw:Angle×Host→Out) (read:NativeMomentSpace arity→L[ℝ]Angle)
    (host:Space→Host) (z:Space) (m:ℕ) (scale radius fee hostFee:ℝ)
    (positive:0<scale) (small:0≤radius) (nonneg:0≤fee) (one:1≤hostFee)
    {U:Set (Angle×Host)} (openU:IsOpen U) (rawSmooth:ContDiffOn ℝ ∞ raw U)
    (path:∀ θ:nativeMomentBody arity,∀t∈Icc (0:ℝ) 1,(t • (radius • read θ.val),host z)∈U)
    {V:Set Space} (openV:IsOpen V) (hz:z∈V) (hostSmooth:ContDiffOn ℝ ∞ host V)
    (outer:∀ θ:nativeMomentBody arity,∀t∈Icc (0:ℝ) 1,∀ l≤m,
      ‖iteratedFDeriv ℝ (degree+1+l) raw (t • (radius • read θ.val),host z)‖≤fee)
    (inner:∀ l,1≤l→l≤m→scale^l*‖iteratedFDeriv ℝ l host z‖≤hostFee) :
    let e:=nativeMomentEuclidean arity
    let transform:=((read.comp e.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.snd ℝ Host _)).prod (ContinuousLinearMap.fst ℝ Host _)
    let price:=fee*(max 1 ‖transform‖)^(degree+1+m)
    let jets:=fun θ:nativeMomentBody arity=>iteratedFDeriv ℝ m
      (fun u=>raw (radius • read θ.val,host u)) z
    scale^m*‖P.atoms.read jets-∫ θ,jets θ ∂(nativeMomentHaar arity)‖≤
      (nativeMomentHaar arity).real univ*
      ((2*(m.factorial:ℝ)*price*hostFee^m*‖e.toContinuousLinearMap‖^(degree+1)/
        (degree.factorial:ℝ))*radius^(degree+1)) := by
  have ck:=isCompact_univ_pi (fun j=>nativeSamplingUnitBall_compact (arity j))
  haveI : IsFiniteMeasure (nativeMomentHaar arity):=(compactMaterialHaar_spec (nativeMomentBody arity) _ ck).1
  haveI : (nativeMomentHaar arity).IsOpenPosMeasure:=native_unit_haar_open_pos _ _ (native_moment_body_eq_ball arity)
  have h0B : (0 : NativeMomentSpace arity) ∈ nativeMomentBody arity := by
    rw [native_moment_body_eq_ball]; simp
  haveI : Nonempty (nativeMomentBody arity):=⟨⟨0, h0B⟩⟩
  have fit (θ:nativeMomentBody arity):‖θ.val‖≤1:=by
    have h : θ.val ∈ closedBall (0 : NativeMomentSpace arity) 1 := by
      simpa only [native_moment_body_eq_ball] using θ.property
    exact mem_closedBall_zero_iff.mp h
  exact registered_material_remainder (nativeMomentBody arity) ck fit (nativeMomentHaar arity)
    (isOpen_univ.measure_ne_zero (nativeMomentHaar arity) univ_nonempty) P.rule raw read host z m scale radius fee hostFee positive small nonneg one
    openU rawSmooth path openV hz hostSmooth outer inner

theorem RadialFixedMomentPacket.material_remainder
    {k degree slots:ℕ} {arity:Fin k→ℕ} (P:RadialFixedMomentPacket arity degree slots)
    {Space:Type} {Host Angle Out:Type*}
    [NormedAddCommGroup Space] [NormedSpace ℝ Space] [FiniteDimensional ℝ Space]
    [NormedAddCommGroup Host] [NormedSpace ℝ Host] [FiniteDimensional ℝ Host]
    [NormedAddCommGroup Angle] [NormedSpace ℝ Angle] [FiniteDimensional ℝ Angle]
    [NormedAddCommGroup Out] [NormedSpace ℝ Out] [CompleteSpace Out]
    (raw:Angle×Host→Out) (read:radialMomentAmbient arity→L[ℝ]Angle)
    (host:Space→Host) (z:Space) (m:ℕ) (scale radius fee hostFee:ℝ)
    (positive:0<scale) (small:0≤radius) (nonneg:0≤fee) (one:1≤hostFee)
    {U:Set (Angle×Host)} (openU:IsOpen U) (rawSmooth:ContDiffOn ℝ ∞ raw U)
    (path:∀ θ:radialMomentBody arity,∀t∈Icc (0:ℝ) 1,(t • (radius • read θ.val),host z)∈U)
    {V:Set Space} (openV:IsOpen V) (hz:z∈V) (hostSmooth:ContDiffOn ℝ ∞ host V)
    (outer:∀ θ:radialMomentBody arity,∀t∈Icc (0:ℝ) 1,∀ l≤m,
      ‖iteratedFDeriv ℝ (degree+1+l) raw (t • (radius • read θ.val),host z)‖≤fee)
    (inner:∀ l,1≤l→l≤m→scale^l*‖iteratedFDeriv ℝ l host z‖≤hostFee) :
    let e:=nativeMomentEuclidean (fun j=>arity j+1)
    let transform:=((read.comp e.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.snd ℝ Host _)).prod (ContinuousLinearMap.fst ℝ Host _)
    let price:=fee*(max 1 ‖transform‖)^(degree+1+m)
    let jets:=fun θ:radialMomentBody arity=>iteratedFDeriv ℝ m
      (fun u=>raw (radius • read θ.val,host u)) z
    scale^m*‖P.atoms.read jets-∫ θ,jets θ ∂(radialMomentHaar arity)‖≤
      (radialMomentHaar arity).real univ*
      ((2*(m.factorial:ℝ)*price*hostFee^m*‖e.toContinuousLinearMap‖^(degree+1)/
        (degree.factorial:ℝ))*radius^(degree+1)) := by
  have ck:=(radial_moment_body_geometry arity).1
  haveI : IsFiniteMeasure (radialMomentHaar arity):=(compactMaterialHaar_spec (radialMomentBody arity) _ ck).1
  have nz:radialMomentHaar arity univ≠0:=fun zero=>by
    have pos:=P.positive
    simp [Measure.real,zero] at pos
  exact registered_material_remainder (arity:=fun j=>arity j+1) (radialMomentBody arity) ck
    (radial_moment_norm_le_one arity) (radialMomentHaar arity) nz P.rule raw read host z m scale radius fee hostFee positive small nonneg one
    openU rawSmooth path openV hz hostSmooth outer inner


private theorem native_contract_higher_jet {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L:X→L[ℝ]Y) (contract:‖L‖≤1) (x:X) (j:ℕ) (positive:1≤j) :
    ‖iteratedFDeriv ℝ j (L:X→Y) x‖≤1 := by
  cases j with
  | zero=>omega
  | succ j=>cases j with
    | zero=>
      change ‖iteratedFDeriv ℝ 1 (L : X → Y) x‖ ≤ 1
      simpa only [norm_iteratedFDeriv_one,L.fderiv] using contract
    | succ j=>
      have fixed:fderiv ℝ (L:X→Y)=fun _=>L:=funext fun _=>L.fderiv
      rw [←norm_iteratedFDeriv_fderiv,fixed,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      exact zero_le_one

/-- Evaluate the response at the selected coefficient and at the observation
offset before taking either angular average. The coefficient is frozen in
the material center. Only positive derivatives of the map that inserts the
offset are charged, so the bound preserves any decay in the response. -/
private theorem registered_frozen_response
    {k degree slots:ℕ} {arity:Fin k→ℕ} (K:Set (NativeMomentSpace arity))
    (ck:IsCompact K) (inBall:∀θ:K,‖θ.val‖≤1) (μ:Measure K) [IsFiniteMeasure μ] (mass:μ univ≠0)
    (rule:PositiveMomentRule (samplingProbability μ)
      (polynomialMoments (polynomialMomentExponent (σ:=Fin (finrank ℝ (NativeMomentSpace arity))) degree)
        (registeredMomentCoordinate K)) slots)
    {Space:Type} {Angle Host Param Out:Type*}
    [NormedAddCommGroup Space] [NormedSpace ℝ Space] [FiniteDimensional ℝ Space]
    [NormedAddCommGroup Angle] [NormedSpace ℝ Angle] [FiniteDimensional ℝ Angle]
    [NormedAddCommGroup Host] [NormedSpace ℝ Host] [FiniteDimensional ℝ Host]
    [NormedAddCommGroup Param] [NormedSpace ℝ Param]
    [NormedAddCommGroup Out] [NormedSpace ℝ Out] [CompleteSpace Out]
    (raw:Angle×Host→Param) (fixed:Host) (read:NativeMomentSpace arity→L[ℝ]Angle)
    (contract:‖read‖≤1) (response:Param×Space→Out) (reg:ContDiff ℝ ∞ response)
    (z:Space) (m:ℕ) (radius cost profileFee coord:ℝ) (small:0≤radius)
    (priceNonneg:0≤profileFee) (one:1≤coord)
    (forward:‖(nativeMomentEuclidean arity).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean arity).symm.toContinuousLinearMap‖≤coord)
    {U:Set (Angle×Host)} (openU:IsOpen U) (smooth:ContDiffOn ℝ ∞ raw U)
    (path:∀θ:K,∀t∈Icc (0:ℝ) 1,(t • (radius • read θ.val),fixed)∈U)
    (rawPrice:∀θ:K,∀t∈Icc (0:ℝ) 1,∀j≤degree+1+m,
      ‖iteratedFDeriv ℝ j raw (t • (radius • read θ.val),fixed)‖≤cost)
    (responsePrice:∀θ:K,∀t∈Icc (0:ℝ) 1,∀j≤degree+1+m,
      ‖iteratedFDeriv ℝ j response (raw (t • (radius • read θ.val),fixed),z)‖≤profileFee) :
    let J:=degree+1+m
    let jets:=fun θ:K=>iteratedFDeriv ℝ m
      (fun u:Space=>response (raw (radius • read θ.val,fixed),u)) z
    ‖(∑i,(μ.real univ*rule.weight i) • jets (rule.node i))-∫ θ,jets θ ∂μ‖≤
      μ.real univ*
        (2*(m.factorial:ℝ)*((J.factorial:ℝ)*profileFee*(max 1 cost)^J*coord^J)*
          coord^(degree+1)/(degree.factorial:ℝ))*radius^(degree+1) := by
  classical
  intro J jets
  haveI : CompactSpace K:=isCompact_iff_compactSpace.mp ck
  let xy:=fun p:ℝ×K=>(p.1 • (radius • read p.2.val),fixed)
  let C:=xy '' (Icc (0:ℝ) 1 ×ˢ (univ:Set K))
  have compact:IsCompact C:=(isCompact_Icc.prod isCompact_univ).image
    ((continuous_fst.smul ((read.continuous.comp (continuous_subtype_val.comp continuous_snd)).const_smul radius)).prodMk continuous_const)
  obtain ⟨raw₀,regular,agree⟩:=native_compact_smooth_germs raw openU smooth compact
    (fun _ ⟨p,h,eq⟩=>eq ▸ path p.2 p.1 h.1)
  have germ (θ:K) (t:ℝ) (h:t∈Icc (0:ℝ) 1):raw₀=ᶠ[𝓝 (t • (radius • read θ.val),fixed)] raw:=
    agree _ ⟨(t,θ),⟨h,mem_univ _⟩,rfl⟩
  let L:(Angle×Space)→L[ℝ](Angle×Host):=(ContinuousLinearMap.fst ℝ Angle Space).prod 0
  let snd:=ContinuousLinearMap.snd ℝ Angle Space
  let g:=fun p:Angle×Space=>(raw₀ (p.1,fixed),p.2)
  have sleft:ContDiff ℝ ∞ (fun p:Angle×Space=>raw₀ (p.1,fixed)):=
    regular.comp (contDiff_fst.prodMk contDiff_const)
  have sg:ContDiff ℝ ∞ g:=sleft.prodMk contDiff_snd
  have nl:‖L‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    change max ‖p.1‖ ‖(0:Host)‖≤1*max ‖p.1‖ ‖p.2‖
    simp)
  have ns:‖snd‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    change ‖p.2‖ ≤ 1 * max ‖p.1‖ ‖p.2‖
    simpa only [one_mul] using (le_max_right ‖p.1‖ ‖p.2‖))
  have left (p:Angle×Space) (j:ℕ):
      ‖iteratedFDeriv ℝ j (fun q:Angle×Space=>raw₀ (q.1,fixed)) p‖≤
        ‖iteratedFDeriv ℝ j raw₀ (p.1,fixed)‖:=by
    have eqn : (fun q : Angle × Space => raw₀ (q.1, fixed)) = (fun u => raw₀ (((0 : Angle), fixed) + u)) ∘ L := by
      funext q; simp [L]
    rw [eqn]
    apply (native_linear_pullback_jet_bound L _ (regular.comp (contDiff_const.add contDiff_id)) p j).trans
    change ‖iteratedFDeriv ℝ j (fun z => raw₀ (((0 : Angle), fixed) + z)) (L p)‖ * ‖L‖ ^ j ≤ _
    rw [iteratedFDeriv_comp_add_left]
    simpa [L] using mul_le_of_le_one_right (norm_nonneg (iteratedFDeriv ℝ j raw₀ (p.1,fixed)))
      (show ‖L‖^j≤1 from pow_le_one₀ (norm_nonneg L) nl)
  let fee:=(J.factorial:ℝ)*profileFee*(max 1 cost)^J
  have feeNN:0≤fee:=mul_nonneg (mul_nonneg (Nat.cast_nonneg _) priceNonneg)
    (pow_nonneg (zero_le_one.trans (le_max_left 1 cost)) _)
  have pay (θ:K) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (l:ℕ) (hl:l≤m):
      ‖iteratedFDeriv ℝ (degree+1+l) (response∘g) (t • (radius • read θ.val),z)‖≤fee:=by
    let p:Angle×Space:=(t • (radius • read θ.val),z)
    have eq:=germ θ t ht
    have hk:degree+1+l≤J:=by dsimp [J];omega
    have outer(j:ℕ)(hj:j≤degree+1+l):‖iteratedFDeriv ℝ j response (g p)‖≤profileFee:=by
      change ‖iteratedFDeriv ℝ j response (raw₀ (t • (radius • read θ.val),fixed),z)‖≤_
      rw [eq.eq_of_nhds]
      exact responsePrice θ t ht j (hj.trans hk)
    have inner(j:ℕ)(hp:1≤j)(hj:j≤degree+1+l): (1:ℝ)^j*‖iteratedFDeriv ℝ j g p‖≤max 1 cost:=by
      change (1:ℝ)^j*‖iteratedFDeriv ℝ j (fun q:Angle×Space=>(raw₀ (q.1,fixed),snd q)) p‖≤_
      rw [one_pow,one_mul,iteratedFDeriv_prodMk sleft.contDiffAt snd.contDiff.contDiffAt
        (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω)),ContinuousMultilinearMap.opNorm_prod]
      apply max_le
      · apply (left p j).trans
        change ‖iteratedFDeriv ℝ j raw₀ (t • (radius • read θ.val),fixed)‖≤_
        rw [(eq.iteratedFDeriv (𝕜:=ℝ) j).self_of_nhds]
        exact (rawPrice θ t ht j (hj.trans hk)).trans (le_max_right _ _)
      · exact (native_contract_higher_jet snd ns p j hp).trans (le_max_left _ _)
    simpa only [one_pow,one_mul] using ground_composite_jet response g p J _ hk reg sg
      (v:=1) one_pos (le_max_left 1 cost) outer inner
  let ident:=ContinuousLinearMap.id ℝ Space
  have ni:‖ident‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by simp [ident])
  have result:=registered_material_remainder K ck inBall μ mass rule (response∘g) read id z m 1 radius fee 1 one_pos small feeNN le_rfl
    isOpen_univ (reg.comp sg).contDiffOn (fun _ _ _=>mem_univ _) isOpen_univ (mem_univ z)
    contDiff_id.contDiffOn pay (fun j hp _ => by
      simpa only [one_pow, one_mul, ident, ContinuousLinearMap.coe_id'] using
        native_contract_higher_jet ident ni z j hp)
  have same (θ:K):(fun u:Space=>(response∘g) (radius • read θ.val,id u))=
      (fun u:Space=>response (raw (radius • read θ.val,fixed),u)):=by
    have eq:= (germ θ 1 (right_mem_Icc.mpr zero_le_one)).eq_of_nhds
    simp only [one_smul] at eq
    funext u; change response (raw₀ (radius • read θ.val,fixed),u)=_;rw [eq]
  dsimp only at result
  simp only [one_pow,one_mul,mul_one,same] at result
  rw [mul_assoc (μ.real univ) _ (radius^(degree+1))]
  apply result.trans
  gcongr
  exact native_moment_transform_bound _ read contract one backward
theorem NativeFixedMomentPacket.frozen_response
    {k degree slots:ℕ} {arity:Fin k→ℕ} (P:NativeFixedMomentPacket arity degree slots)
    {Space:Type} {Angle Host Param Out:Type*}
    [NormedAddCommGroup Space] [NormedSpace ℝ Space] [FiniteDimensional ℝ Space]
    [NormedAddCommGroup Angle] [NormedSpace ℝ Angle] [FiniteDimensional ℝ Angle]
    [NormedAddCommGroup Host] [NormedSpace ℝ Host] [FiniteDimensional ℝ Host]
    [NormedAddCommGroup Param] [NormedSpace ℝ Param]
    [NormedAddCommGroup Out] [NormedSpace ℝ Out] [CompleteSpace Out]
    (raw:Angle×Host→Param) (fixed:Host) (read:NativeMomentSpace arity→L[ℝ]Angle)
    (contract:‖read‖≤1) (response:Param×Space→Out) (reg:ContDiff ℝ ∞ response)
    (z:Space) (m:ℕ) (radius cost profileFee coord:ℝ) (small:0≤radius)
    (priceNonneg:0≤profileFee) (one:1≤coord)
    (forward:‖(nativeMomentEuclidean arity).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean arity).symm.toContinuousLinearMap‖≤coord)
    {U:Set (Angle×Host)} (openU:IsOpen U) (smooth:ContDiffOn ℝ ∞ raw U)
    (path:∀θ:nativeMomentBody arity,∀t∈Icc (0:ℝ) 1,(t • (radius • read θ.val),fixed)∈U)
    (rawPrice:∀θ:nativeMomentBody arity,∀t∈Icc (0:ℝ) 1,∀j≤degree+1+m,
      ‖iteratedFDeriv ℝ j raw (t • (radius • read θ.val),fixed)‖≤cost)
    (responsePrice:∀θ:nativeMomentBody arity,∀t∈Icc (0:ℝ) 1,∀j≤degree+1+m,
      ‖iteratedFDeriv ℝ j response (raw (t • (radius • read θ.val),fixed),z)‖≤profileFee) :
    let J:=degree+1+m
    let jets:=fun θ:nativeMomentBody arity=>iteratedFDeriv ℝ m
      (fun u:Space=>response (raw (radius • read θ.val,fixed),u)) z
    ‖P.atoms.read jets-∫ θ,jets θ ∂(nativeMomentHaar arity)‖≤
      (nativeMomentHaar arity).real univ*
        (2*(m.factorial:ℝ)*((J.factorial:ℝ)*profileFee*(max 1 cost)^J*coord^J)*
          coord^(degree+1)/(degree.factorial:ℝ))*radius^(degree+1) := by
  have ck:=isCompact_univ_pi (fun j=>nativeSamplingUnitBall_compact (arity j))
  haveI : IsFiniteMeasure (nativeMomentHaar arity):=(compactMaterialHaar_spec (nativeMomentBody arity) _ ck).1
  haveI : (nativeMomentHaar arity).IsOpenPosMeasure:=native_unit_haar_open_pos _ _ (native_moment_body_eq_ball arity)
  have h0B : (0 : NativeMomentSpace arity) ∈ nativeMomentBody arity := by
    rw [native_moment_body_eq_ball]; simp
  haveI : Nonempty (nativeMomentBody arity):=⟨⟨0, h0B⟩⟩
  have fit (θ:nativeMomentBody arity):‖θ.val‖≤1:=by
    have h : θ.val ∈ closedBall (0 : NativeMomentSpace arity) 1 := by
      simpa only [native_moment_body_eq_ball] using θ.property
    exact mem_closedBall_zero_iff.mp h
  exact registered_frozen_response (nativeMomentBody arity) ck fit (nativeMomentHaar arity)
    (isOpen_univ.measure_ne_zero (nativeMomentHaar arity) univ_nonempty) P.rule raw fixed read contract response reg z m
    radius cost profileFee coord small priceNonneg one forward backward openU smooth path rawPrice responsePrice

theorem RadialFixedMomentPacket.frozen_response
    {k degree slots:ℕ} {arity:Fin k→ℕ} (P:RadialFixedMomentPacket arity degree slots)
    {Space:Type} {Angle Host Param Out:Type*}
    [NormedAddCommGroup Space] [NormedSpace ℝ Space] [FiniteDimensional ℝ Space]
    [NormedAddCommGroup Angle] [NormedSpace ℝ Angle] [FiniteDimensional ℝ Angle]
    [NormedAddCommGroup Host] [NormedSpace ℝ Host] [FiniteDimensional ℝ Host]
    [NormedAddCommGroup Param] [NormedSpace ℝ Param]
    [NormedAddCommGroup Out] [NormedSpace ℝ Out] [CompleteSpace Out]
    (raw:Angle×Host→Param) (fixed:Host) (read:radialMomentAmbient arity→L[ℝ]Angle)
    (contract:‖read‖≤1) (response:Param×Space→Out) (reg:ContDiff ℝ ∞ response)
    (z:Space) (m:ℕ) (radius cost profileFee coord:ℝ) (small:0≤radius)
    (priceNonneg:0≤profileFee) (one:1≤coord)
    (forward:‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖≤coord)
    {U:Set (Angle×Host)} (openU:IsOpen U) (smooth:ContDiffOn ℝ ∞ raw U)
    (path:∀θ:radialMomentBody arity,∀t∈Icc (0:ℝ) 1,(t • (radius • read θ.val),fixed)∈U)
    (rawPrice:∀θ:radialMomentBody arity,∀t∈Icc (0:ℝ) 1,∀j≤degree+1+m,
      ‖iteratedFDeriv ℝ j raw (t • (radius • read θ.val),fixed)‖≤cost)
    (responsePrice:∀θ:radialMomentBody arity,∀t∈Icc (0:ℝ) 1,∀j≤degree+1+m,
      ‖iteratedFDeriv ℝ j response (raw (t • (radius • read θ.val),fixed),z)‖≤profileFee) :
    let J:=degree+1+m
    let jets:=fun θ:radialMomentBody arity=>iteratedFDeriv ℝ m
      (fun u:Space=>response (raw (radius • read θ.val,fixed),u)) z
    ‖P.atoms.read jets-∫ θ,jets θ ∂(radialMomentHaar arity)‖≤
      (radialMomentHaar arity).real univ*
        (2*(m.factorial:ℝ)*((J.factorial:ℝ)*profileFee*(max 1 cost)^J*coord^J)*
          coord^(degree+1)/(degree.factorial:ℝ))*radius^(degree+1) := by
  have ck:=(radial_moment_body_geometry arity).1
  haveI : IsFiniteMeasure (radialMomentHaar arity):=(compactMaterialHaar_spec (radialMomentBody arity) _ ck).1
  have nz:radialMomentHaar arity univ≠0:=fun zero=>by
    have pos:=P.positive
    simp [Measure.real,zero] at pos
  exact registered_frozen_response (arity:=fun j=>arity j+1) (radialMomentBody arity) ck
    (radial_moment_norm_le_one arity) (radialMomentHaar arity) nz P.rule raw fixed read contract response reg z m
    radius cost profileFee coord small priceNonneg one forward backward openU smooth path rawPrice responsePrice


end NativeAngularMomentLayouts

section FrozenRoomResponses

open scoped NativeRadialOperators

variable {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
  {scaleₙ : ℝ} {y : CriticalEmbedding.E n}
local notation "ObsOut" => CriticalEmbedding.E qFrame

/-- At each fixed material center the full Gaussian parameter tuple is
smooth on one neighborhood of all booked angular segments. The derivative
order here is purely angular; it does not increase the order of the
material row or frame. -/
def MaterialHaarRoom.FrozenAngularJets {H₀:Type*}
    {law:H₀→∀k,Measure (NativeMarkSource 96 k)} {body:H₀→∀k,Set (NativeMarkSource 96 k)}
    {N₀:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} (P:MaterialHaarRoom law body N₀ y)
    (J:ℕ) (price:ℝ) : Prop :=
  ∀j:Fin P.count,∀c∈P.window,∃U:Set (NativeMarkSource 96 (P.arity j)),IsOpen U ∧
    ContDiffOn ℝ ∞ ((P.original j).gaussianParameters c) U ∧
    ∀θ:body (P.sheet j) (P.arity j),∀a∈Icc (0:ℝ) P.samplingRadius,
      a • θ.val∈U ∧ ∀k≤J,‖iteratedFDeriv ℝ k ((P.original j).gaussianParameters c) (a • θ.val)‖≤price

open MeasureTheory _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Convergence GlobalEmbedding.Offline in
/-- The extra radial variable is differentiated on the unscaled source, with
the material center still fixed. The only differentiated coefficient other
than the original field is the explicit positive radial dilation. -/
theorem MaterialHaarRoom.RadialGaussianReadings.frozen_angular_jets
    {H₀:Type*} {law:H₀→∀k,Measure (NativeMarkSource 96 k)} {body:H₀→∀k,Set (NativeMarkSource 96 k)}
    {N₀:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {P:MaterialHaarRoom law body N₀ y}
    {y':Model} {N':NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P':MaterialHaarRoom (nativeRadialLaws law) (nativeRadialBodies body) N' y'}
    {labels:Fin P.count≃Fin P'.count} (same:P.RadialGaussianReadings P' labels)
    (window:P'.window=P.window) (radii:P'.samplingRadius=P.samplingRadius)
    (J:ℕ) {radius cost outer:ℝ} (cap:P.samplingRadius≤radius) (cn:0≤cost)
    (old:P.FrozenAngularJets J cost)
    (price:∀α∈Icc 1 (1+radius),∀q:RadialGaussianTuple n,‖q‖≤cost→∀k≤J,
      ‖iteratedFDeriv ℝ k (fun p:ℝ×RadialGaussianTuple n=>radialGaussianParameters n p.1 p.2)
        (α,q)‖≤outer) :
    P'.FrozenAngularJets J ((J.factorial:ℝ)*outer*(1+((J:ℝ)+1)*max (1+radius) cost)^J) := by
  intro j' c hc
  obtain ⟨j,rfl⟩:=labels.surjective j'
  obtain ⟨eqv,fit,formula⟩:=same.gaussian j
  obtain ⟨U,opened,oldSmooth,oldPrice⟩:=old j c (by rwa [←window])
  let X:=NativeMarkSource 96 (P'.arity (labels j))
  let split: X→L[ℝ](NativeMarkSource 96 (P.arity j)×ℝ):=
    (nativeRadialSourceSplit (P.arity j)).toContinuousLinearMap.comp eqv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L: X→L[ℝ]NativeMarkSource 96 (P.arity j):=(ContinuousLinearMap.fst ℝ _ _).comp split
  let rad:X→L[ℝ]ℝ:=(ContinuousLinearMap.snd ℝ _ _).comp split
  let α:=fun t:X=>1+P.samplingRadius/2+rad t
  let raw:=(P.original j).gaussianParameters c
  let f:=fun t:X=>(α t,raw (L t))
  let out:=fun p:ℝ×RadialGaussianTuple n=>radialGaussianParameters n p.1 p.2
  let Ω:=(L ⁻¹' U)∩(α ⁻¹' Ioi (0:ℝ))
  have oα:ContDiff ℝ ∞ α:=contDiff_const.add rad.contDiff
  have openΩ:IsOpen Ω:=(opened.preimage L.continuous).inter (isOpen_Ioi.preimage oα.continuous)
  have sc:ContDiffOn ℝ ∞ (raw ∘ L) Ω:=oldSmooth.comp L.contDiff.contDiffOn (fun _ m=>m.1)
  have sf:ContDiffOn ℝ ∞ f Ω:=oα.contDiffOn.prodMk sc
  have eqn:EqOn ((P'.original (labels j)).gaussianParameters c) (out ∘ f) Ω:=
    fun x hx=>formula c x hx.2
  have fresh:ContDiffOn ℝ ∞ ((P'.original (labels j)).gaussianParameters c) Ω:=
    ((radialGaussianParameters_smooth n).comp sf (fun _ h=>⟨h.2,mem_univ _⟩)).congr eqn
  refine ⟨Ω,openΩ,fresh,?_⟩
  intro θ a ha
  have reached:=fit θ
  let dir:body (P.sheet j) (P.arity j):=⟨L θ.val,reached.1⟩
  have ab:a∈Icc (0:ℝ) P.samplingRadius:=by rwa [←radii]
  let x:X:=a • θ.val
  have point:L x=a • dir.val:=L.map_smul _ _
  have atOld:=oldPrice dir a ab
  have bounded:α x∈Icc 1 (1+radius) := by
    have lo:=mul_le_mul_of_nonneg_left reached.2.1 ab.1
    have hi:=mul_le_mul_of_nonneg_left reached.2.2 ab.1
    change 1≤1+P.samplingRadius/2+rad (a • θ.val) ∧ 1+P.samplingRadius/2+rad (a • θ.val)≤1+radius
    simp only [map_smul,smul_eq_mul]
    change 1 ≤ 1 + P.samplingRadius / 2 + a * (split θ.val).2 ∧
      1 + P.samplingRadius / 2 + a * (split θ.val).2 ≤ 1 + radius
    change a * (-(1 / 2 : ℝ)) ≤ a * (split θ.val).2 at lo
    change a * (split θ.val).2 ≤ a * (1 / 2 : ℝ) at hi
    constructor <;> linarith [ab.2, cap]
  have ap:=zero_lt_one.trans_le bounded.1
  have here:x∈Ω:=⟨by change L x ∈ U; rw [point]; exact atOld.1,ap⟩
  refine ⟨here,?_⟩
  have ns(t:X):‖split t‖≤‖t‖:=by
    simpa only [split, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using
      nativeRadialSourceSplit_contracts (P.arity j) (eqv.symm t)
  have Lc:‖L‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t => by
    change ‖(split t).1‖ ≤ 1 * ‖t‖
    simpa only [one_mul] using (le_max_left ‖(split t).1‖ ‖(split t).2‖).trans (ns t))
  have rc:‖rad‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t => by
    change ‖(split t).2‖ ≤ 1 * ‖t‖
    simpa only [one_mul] using (le_max_right ‖(split t).1‖ ‖(split t).2‖).trans (ns t))
  let v:{t:ℝ//0<t}:=⟨1,one_pos⟩
  have left:WeightedJetBound J v {x} α (1+radius):=by
    apply radial_affine_price rad {x} v le_rfl J
    · exact rc.trans (le_add_of_nonneg_right (P.radius_pos.le.trans cap))
    · intro u hu
      obtain rfl:=mem_singleton_iff.mp hu
      change ‖α x‖ ≤ 1 + radius
      simpa only [Real.norm_eq_abs,abs_of_pos ap] using bounded.2
    · linarith only [cap,P.radius_pos]
  have right:WeightedJetBound J v {x} (raw ∘ L) cost := by
    refine ⟨cn,?_⟩
    intro k hk u hu
    obtain rfl:=mem_singleton_iff.mp hu
    have hL:=native_shifted_pullback_jet L Lc 0 raw opened oldSmooth x
      (by simpa [point] using atOld.1) k
    have hL' : ‖iteratedFDeriv ℝ k (raw ∘ L) x‖ ≤ cost := by
      have hEq : (fun t => raw (0 + L t)) = raw ∘ L := funext fun t => by simp
      rw [hEq] at hL
      exact hL.trans (by simpa only [zero_add, point] using atOld.2 k hk)
    simpa only [v, one_pow, one_mul] using hL'
  have pair:=weighted_jet_pair α (raw ∘ L) openΩ oα.contDiffOn sc
    (singleton_subset_iff.mpr here) v J left right
  have value:‖raw (L x)‖≤cost:=by simpa [point] using atOld.2 0 (Nat.zero_le _)
  intro k hk
  have bill:=weighted_spatial_operator_comp_price f out openΩ (isOpen_Ioi.prod isOpen_univ)
    sf (radialGaussianParameters_smooth n) x here (mem_singleton x) ⟨ap,mem_univ _⟩ v J _ outer
    pair (price _ bounded _ value) k hk
  rw [((eqn.eventuallyEq_of_mem (openΩ.mem_nhds here)).iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
  simpa only [v,one_pow,one_mul] using bill

private def matchingAngularSpace {l k : ℕ} (equal : l = k) :
    NativeMarkSource 96 l ≃ₗᵢ[ℝ] NativeMarkSource 96 k := by
  cases equal
  exact LinearIsometryEquiv.refl ℝ _

/-- The actual angular vector read by one successor sheet, with only the
equality of its arities used to identify the two coordinate spaces. -/
def radialMomentSheetProjection {k:ℕ} {arity:Fin k→ℕ} (j:Fin k) {actual:ℕ}
    (same:actual=arity j+1) : radialMomentAmbient arity→L[ℝ]NativeMarkSource 96 actual :=
  (matchingAngularSpace same.symm).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj j)

theorem radialMomentSheet_apply {k:ℕ} {arity:Fin k→ℕ} (j:Fin k) (θ:radialMomentAmbient arity) :
    radialMomentSheetProjection j (rfl:arity j+1=arity j+1) θ=θ j := rfl

theorem radialMomentSheet_cast {k:ℕ} {arity:Fin k→ℕ} (j:Fin k) {actual:ℕ}
    (same:actual=arity j+1) (θ:radialMomentAmbient arity) :
    radialMomentSheetProjection j same θ=cast (congrArg (NativeMarkSource 96) same.symm) (θ j) := by
  subst actual
  rfl

private theorem radialMomentSheet_body {k:ℕ} {arity:Fin k→ℕ} (j:Fin k)
    {actual:ℕ} (same:actual=arity j+1) {H₀:Type*}
    (body:H₀→∀t,Set (NativeMarkSource 96 t)) (i₀:H₀)
    (fits:nativeSamplingUnitBall (arity j)⊆body i₀ (arity j)) (θ:radialMomentBody arity) :
    radialMomentSheetProjection j same θ.val∈nativeRadialBodies body i₀ actual := by
  subst actual
  have h:=θ.property j (mem_univ _)
  exact ⟨fits h.1,h.2⟩

open MeasureTheory _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Convergence GlobalEmbedding.Offline in
/-- Each corrected node and its reference integral evaluate exactly the
same nonlinear response of the actual radial sheet. The center, width,
selected nodes and corrected weights stay fixed in all offset derivatives. -/
theorem MaterialHaarRoom.FrozenAngularJets.radial_moment_response
    {H₀:Type*} {law:H₀→∀k,Measure (NativeMarkSource 96 k)} {body:H₀→∀k,Set (NativeMarkSource 96 k)}
    {N₀:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P:MaterialHaarRoom (nativeRadialLaws law) (nativeRadialBodies body) N₀ y}
    {arity:Fin P.count→ℕ} {degree m slots:ℕ} {cost:ℝ}
    (paid:P.FrozenAngularJets (degree+1+m) cost) (rule:RadialFixedMomentPacket arity degree slots)
    (j:Fin P.count) (same:P.arity j=arity j+1)
    (bodyFit:nativeSamplingUnitBall (arity j)⊆body (P.sheet j) (arity j))
    (c:Model) (hc:c∈P.window) (width:ℝ)
    (coord:ℝ) (one:1≤coord)
    (forward:‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖≤coord)
    {Out:Type*} [NormedAddCommGroup Out] [NormedSpace ℝ Out] [CompleteSpace Out]
    (response:RadialGaussianTuple n×Model→Out) (smooth:ContDiff ℝ ∞ response)
    (Y:Model) (fee:ℝ) (nonneg:0≤fee)
    (profile:∀θ:radialMomentBody arity,∀a∈Icc (0:ℝ) P.samplingRadius,∀j₀≤degree+1+m,
      let g:=P.sheetPolynomial j 1 (c,(P.original j).offset c+a • radialMomentSheetProjection j same θ.val) width
      ‖iteratedFDeriv ℝ j₀ response ((g.frequency,(g.damping,(g.chirp,(g.realCoeff 0,g.imagCoeff 0)))),Y)‖≤fee) :
    let J:=degree+1+m
    let jets:=fun θ:radialMomentBody arity=>
      let g:=P.sheetPolynomial j 1 (c,(P.original j).offset c+P.samplingRadius • radialMomentSheetProjection j same θ.val) width
      iteratedFDeriv ℝ m (fun u:Model=>response ((g.frequency,(g.damping,(g.chirp,(g.realCoeff 0,g.imagCoeff 0)))),u)) Y
    ‖rule.atoms.read jets-∫θ,jets θ ∂(radialMomentHaar arity)‖≤
      (radialMomentHaar arity).real univ*
        (2*(m.factorial:ℝ)*((J.factorial:ℝ)*fee*(max 1 cost)^J*coord^J)*
          coord^(degree+1)/(degree.factorial:ℝ))*P.samplingRadius^(degree+1) := by
  intro J jets
  let read:=radialMomentSheetProjection j same
  let X:=NativeMarkSource 96 (P.arity j)
  let raw:=(P.original j).gaussianParameters c
  let proj:=ContinuousLinearMap.fst ℝ X ℝ
  have rc:‖read‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t=>by
    simpa only [read, radialMomentSheetProjection, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.norm_map, ContinuousLinearMap.proj_apply, one_mul]
      using norm_le_pi_norm t j)
  have projBound:‖proj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    change ‖p.1‖ ≤ 1 * max ‖p.1‖ ‖p.2‖
    simpa only [one_mul] using (le_max_left ‖p.1‖ ‖p.2‖))
  obtain ⟨U,opened,regular,values⟩:=paid j c hc
  let dir:=fun θ:radialMomentBody arity=>
    (⟨read θ.val,radialMomentSheet_body j same body (P.sheet j) bodyFit θ⟩ :
      nativeRadialBodies body (P.sheet j) (P.arity j))
  have mult (t:ℝ) (ht:t∈Icc (0:ℝ) 1):t*P.samplingRadius∈Icc (0:ℝ) P.samplingRadius:=
    ⟨mul_nonneg ht.1 P.radius_pos.le,mul_le_of_le_one_left P.radius_pos.le ht.2⟩
  have path (θ:radialMomentBody arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      (t • (P.samplingRadius • read θ.val),(0:ℝ))∈proj ⁻¹' U:=by
    change t • P.samplingRadius • read θ.val ∈ U
    rw [smul_smul]
    exact (values (dir θ) _ (mult t ht)).1
  have pr (θ:radialMomentBody arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(k:ℕ)(hk:k≤J):
      ‖iteratedFDeriv ℝ k (raw ∘ proj) (t • (P.samplingRadius • read θ.val),(0:ℝ))‖≤cost:=by
    let x:=(t • (P.samplingRadius • read θ.val),(0:ℝ))
    have bound:=native_shifted_pullback_jet proj projBound 0 raw opened regular x
      (by simpa only [zero_add, Set.mem_preimage] using path θ t ht) k
    have hEq : (fun u => raw (0 + proj u)) = raw ∘ proj := funext fun u => by simp
    rw [hEq] at bound
    have hval : ‖iteratedFDeriv ℝ k raw (proj x)‖ ≤ cost := by
      change ‖iteratedFDeriv ℝ k raw (t • P.samplingRadius • read θ.val)‖ ≤ cost
      rw [smul_smul]
      exact (values (dir θ) _ (mult t ht)).2 k hk
    have bound' : ‖iteratedFDeriv ℝ k (raw ∘ proj) x‖ ≤ ‖iteratedFDeriv ℝ k raw (proj x)‖ := by
      simpa only [zero_add] using bound
    exact bound'.trans hval
  have prof (θ:radialMomentBody arity)(t:ℝ)(ht:t∈Icc (0:ℝ) 1)(k:ℕ)(hk:k≤J):
      ‖iteratedFDeriv ℝ k response ((raw ∘ proj) (t • (P.samplingRadius • read θ.val),(0:ℝ)),Y)‖≤fee:=by
    have q:=profile θ _ (mult t ht) k hk
    dsimp only at q
    rw [P.sheetPolynomial_parameters] at q
    change ‖iteratedFDeriv ℝ k response (raw (t • P.samplingRadius • read θ.val), Y)‖ ≤ fee
    rw [smul_smul]
    exact q
  have total:=rule.frozen_response (raw ∘ proj) (0:ℝ) read rc response smooth Y m P.samplingRadius cost
    fee coord P.radius_pos.le nonneg one forward backward (opened.preimage proj.continuous)
    (regular.comp proj.contDiff.contDiffOn fun _ h=>h) path pr prof
  have actual (θ:radialMomentBody arity):
      iteratedFDeriv ℝ m (fun u:Model=>response ((raw ∘ proj) (P.samplingRadius • read θ.val,(0:ℝ)),u)) Y=jets θ := by
    dsimp only [jets]
    rw [P.sheetPolynomial_parameters]; rfl
  simpa only [actual] using total


open MeasureTheory Endpoint in
/-- The nonlinear angular comparison on this same room and on the full
original Haar body, for arbitrary fixed-cardinality exact moment nodes. -/
def MaterialHaarRoom.FrozenMomentResponses {P₀:Type*}
    {law:P₀→∀k,Measure (NativeMarkSource 96 k)} {body:P₀→∀k,Set (NativeMarkSource 96 k)}
    {N₀:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} (P:MaterialHaarRoom law body N₀ y)
    (degree m:ℕ) (price coord:ℝ) : Prop :=
  ∀ (j:Fin P.count) (c:Model),c∈P.window→∀(d:ℝ)(slots:ℕ)
    (rule:NativeFixedMomentPacket P.arity degree slots)
    (response:((StrongDual ℝ Model × ((Model→L[ℝ]Model→L[ℝ]ℝ) ×
      ((Model→L[ℝ]Model→L[ℝ]ℝ) × (Target × Target))))×Model)→ℝ),
    ContDiff ℝ ∞ response→∀ (Y:Model)(profileFee:ℝ),0≤profileFee→
    (∀θ:nativeMomentBody P.arity,∀t∈Icc (0:ℝ) P.samplingRadius,∀k≤degree+1+m,
      let mark:=P.sheetPolynomial j 1 (c,(P.original j).offset c+t • θ.val j) d
      ‖iteratedFDeriv ℝ k response ((mark.frequency,(mark.damping,(mark.chirp,
        (mark.realCoeff 0,mark.imagCoeff 0)))),Y)‖≤profileFee) →
    let J:=degree+1+m
    let jets:=fun θ:nativeMomentBody P.arity=>
      let mark:=P.sheetPolynomial j 1 (c,(P.original j).offset c+P.samplingRadius • θ.val j) d
      iteratedFDeriv ℝ m (fun u:Model=>response ((mark.frequency,(mark.damping,
        (mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0)))),u)) Y
    ‖rule.atoms.read jets-∫θ,jets θ ∂(nativeMomentHaar P.arity)‖≤
      (nativeMomentHaar P.arity).real univ*
        (2*(m.factorial:ℝ)*((J.factorial:ℝ)*profileFee*(max 1 price)^J*coord^J)*
          coord^(degree+1)/(degree.factorial:ℝ))*P.samplingRadius^(degree+1)


end FrozenRoomResponses

#print axioms nativeMomentHaar
#print axioms radialMomentHaar
#print axioms NativeFixedMomentPacket.material_remainder
#print axioms RadialFixedMomentPacket.material_remainder
#print axioms NativeFixedMomentPacket.frozen_response
#print axioms RadialFixedMomentPacket.frozen_response
#print axioms MaterialHaarRoom.RadialGaussianReadings.frozen_angular_jets
#print axioms MaterialHaarRoom.FrozenAngularJets.radial_moment_response

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
