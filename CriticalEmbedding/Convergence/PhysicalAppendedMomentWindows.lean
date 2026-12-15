import CriticalEmbedding.Convergence.PhysicalAppendedClusterDraw
import CriticalEmbedding.Endpoint.AngularTaylorCubature
import GlobalEmbedding.Paper.FinitePositiveSpanStability

/-! Open positive strata for a *bounded sheet layout*, not for a
postselected cloud of all lattice points.  Every window pays the full
original angular-radial mass, including the joint directions. -/
noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module MeasureTheory MeasureTheory.Measure
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
namespace MeasuredCluster
open scoped MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] mixedMarkHaar
open Metric
private theorem joint_min {A : Type*} [Fintype A] (f : A → ℝ)
    (hf : ∀ a, 0 < f a) (s : Finset A) : ∃ c > 0, ∀ a ∈ s, c ≤ f a := by
  by_cases e : s.Nonempty
  · obtain ⟨a,ha,best⟩ := s.exists_min_image f e
    exact ⟨f a,hf a,best⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp e]
    exact ⟨1,one_pos,by simp⟩

/-- A layout can use every sufficiently large common slot count. All the
extra slots may move independently in open strata and get strictly positive
weights. The first slots already positively span the centered moment space. -/
private theorem joint_strata_eventually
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
  letI : Nonempty (Fin n₀) := ⟨⟨0,hn⟩⟩
  obtain ⟨ε,r,hε,hr,stable⟩ := finite_positive_span_stable (v ∘ center)
    (fun u hu => by simpa only [Function.comp_apply,real_inner_comm] using spans u hu)
  refine ⟨n₀,hn,?_⟩
  intro N enough
  letI : Nonempty (Fin N) := ⟨⟨0,hn.trans_le enough⟩⟩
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
  have sign (u:V) (hu:u≠0) : ∃ i,0 < inner ℝ (v (node i)) u := by
    have hn := norm_pos_iff.mpr hu
    have unit : ‖(‖u‖⁻¹:ℝ) • u‖=1 := by
      simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),hn.ne']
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

variable (drawing : ∀ k, NativeMarkSource 96 (k+1) ≃L[ℝ] NativeMarkSource 96 k × ℝ)

abbrev jointMomentAmbient {k : ℕ} (arity : Fin k → ℕ) :=
  (j : Fin k) → NativeMarkSource 96 (arity j+1)

abbrev jointMomentCoordinate {k : ℕ} (arity : Fin k → ℕ) (t : mixedClusterBody drawing arity) :=
  (Module.finBasis ℝ (jointMomentAmbient arity)).equivFun t.val

abbrev jointMomentRows {k : ℕ} (arity : Fin k → ℕ) (degree : ℕ) :=
  polynomialMoments (polynomialMomentExponent (σ:=Fin (finrank ℝ (jointMomentAmbient arity))) degree)
    (jointMomentCoordinate drawing arity)

private theorem joint_body_geometry {k : ℕ} (arity : Fin k → ℕ) :
    IsCompact (mixedClusterBody drawing arity) ∧ Convex ℝ (mixedClusterBody drawing arity) ∧
    (0 : jointMomentAmbient arity)∈interior (mixedClusterBody drawing arity) := by
  refine ⟨isCompact_univ_pi (fun j => mixedSheetBody_compact drawing (nativeSamplingUnitBall_compact _)),
    convex_pi (fun j _ => ((convex_closedBall (0 : NativeMarkSource 96 (arity j)) 1).prod
      (convex_Icc (-(1/2:ℝ)) (1/2:ℝ))).linear_preimage (drawing (arity j)).toLinearMap),?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have sheet (j : Fin k) : ∀ᶠ t : jointMomentAmbient arity in 𝓝 0,
      t j∈mixedSheetBody drawing (nativeSamplingUnitBall (arity j)) := by
    let f := fun t : jointMomentAmbient arity => drawing (arity j) (t j)
    have cont : Continuous f := (drawing _).continuous.comp (continuous_apply j)
    have op := (isOpen_ball (x:=(0:NativeMarkSource 96 (arity j))) (ε:=1)).prod
      (isOpen_Ioo (a:=(-(1/2:ℝ))) (b:=(1/2:ℝ)))
    have zero : f 0∈ball (0:NativeMarkSource 96 (arity j)) 1 ×ˢ Ioo (-(1/2:ℝ)) (1/2:ℝ) := by
      norm_num [f]
    filter_upwards [cont.continuousAt.eventually (op.mem_nhds zero)] with t h
    exact ⟨ball_subset_closedBall h.1,le_of_lt h.2.1,le_of_lt h.2.2⟩
  exact (Filter.eventually_all.mpr sheet).mono fun t h j _ => h j

private theorem joint_open_pos {k : ℕ} (arity : Fin k → ℕ) :
    (mixedClusterHaar drawing arity).IsOpenPosMeasure := by
  let K := mixedClusterBody drawing arity
  let V := jointMomentAmbient arity
  let law := fun j : Fin k => mixedSheetLaw drawing (volume : Measure (NativeMarkSource 96 (arity j)))
  letI (j : Fin k) : (law j).IsAddHaarMeasure := mixedSheetLaw_haar drawing volume
  obtain ⟨compact,convex,atZero⟩ := joint_body_geometry drawing arity
  have dense : closure (interior K)=K :=
    (convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,atZero⟩).trans compact.isClosed.closure_eq
  refine ⟨?_⟩
  intro U opened occupied
  obtain ⟨W,op,rfl⟩ := isOpen_induced_iff.mp opened
  obtain ⟨x,hx⟩ := occupied
  have limit : x.val∈closure (interior K) := dense.symm ▸ x.property
  have intersects := (_root_.mem_closure_iff.mp limit) W op hx
  have mass := (op.inter isOpen_interior).measure_pos (Measure.pi law) intersects
  have push := congrArg (fun ν : Measure V => ν W) (compactMaterialHaar_spec K (Measure.pi law) compact).2
  rw [Measure.map_apply measurable_subtype_coe op.measurableSet,Measure.restrict_apply op.measurableSet] at push
  change compactMaterialHaar K (Measure.pi law) (Subtype.val ⁻¹' W) ≠ 0
  rw [push]
  have sub : W ∩ interior K ⊆ W ∩ K := fun _ h => ⟨h.1,interior_subset h.2⟩
  exact (mass.trans_le (measure_mono sub)).ne'

private theorem joint_coordinate_box {k : ℕ} (arity : Fin k → ℕ) :
    ∃ ε>0,Set.univ.pi (fun _ => Ioo (-ε) ε)⊆Set.range (jointMomentCoordinate drawing arity) := by
  let V := jointMomentAmbient arity
  let K := mixedClusterBody drawing arity
  let L := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  have nb : L.symm ⁻¹' K∈𝓝 0 := by
    have atZero := mem_interior_iff_mem_nhds.mp (joint_body_geometry drawing arity).2.2
    exact L.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using atZero)
  obtain ⟨ε,hε,fit⟩ := Metric.mem_nhds_iff.mp nb
  refine ⟨ε/2,half_pos hε,?_⟩
  intro x hx
  have norm : ‖x‖≤ε/2 := (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i => by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(hx i (mem_univ _)).1.le,(hx i (mem_univ _)).2.le⟩
  have mem : L.symm x∈K := fit (Metric.mem_ball.mpr (by simpa using norm.trans_lt (half_lt_self hε)))
  exact ⟨⟨L.symm x,mem⟩,L.apply_symm_apply _⟩


/-- A fixed exact rule for the true enlarged measure. Each selected point
is the joint direction and radial coordinate that entered its own plan. -/
structure JointMomentPacket {k : ℕ} (arity : Fin k→ℕ) (degree slots : ℕ) where
  rule : PositiveMomentRule (samplingProbability (mixedClusterHaar drawing arity)) (jointMomentRows drawing arity degree) slots
  full : Surjective (fun a : Fin slots→ℝ => (∑i,a i,∑i,a i • jointMomentRows drawing arity degree (rule.node i)))
  exact_polynomial : ∀p : MvPolynomial (Fin (finrank ℝ (jointMomentAmbient arity))) ℝ,p.totalDegree≤degree →
    (∑i,((mixedClusterHaar drawing arity).real univ*rule.weight i)*MvPolynomial.eval (jointMomentCoordinate drawing arity (rule.node i)) p)=
      ∫ θ,MvPolynomial.eval (jointMomentCoordinate drawing arity θ) p ∂(mixedClusterHaar drawing arity)
  positive : 0<(mixedClusterHaar drawing arity).real univ

def JointWindows {k : ℕ} (arity : Fin k→ℕ) (degree slots : ℕ) (reserve : ℝ) : Prop :=
  ∃ U : Fin slots→Set (mixedClusterBody drawing arity),
    (∀j,IsOpen (U j) ∧ ENNReal.ofReal reserve ≤ mixedClusterHaar drawing arity (U j)) ∧
    ∀node : Fin slots→mixedClusterBody drawing arity,(∀j,node j∈U j) →
      ∃ packet : JointMomentPacket drawing arity degree slots,packet.rule.node=node

private theorem joint_eventually {k : ℕ} (arity : Fin k→ℕ) (degree : ℕ) :
    ∃ n₀>0,∀slots:ℕ,n₀≤slots→∃reserve>0,JointWindows drawing arity degree slots reserve := by
  classical
  let K := mixedClusterBody drawing arity
  let μ := mixedClusterHaar drawing arity
  let ν := samplingProbability μ
  let laws := fun j : Fin k => mixedSheetLaw drawing (volume : Measure (NativeMarkSource 96 (arity j)))
  letI (j : Fin k) : (laws j).IsAddHaarMeasure := mixedSheetLaw_haar drawing volume
  obtain ⟨compact,_,zero⟩ := joint_body_geometry drawing arity
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  letI : Nonempty K := ⟨⟨0,interior_subset zero⟩⟩
  letI : IsFiniteMeasure μ := (compactMaterialHaar_spec K (Measure.pi laws) compact).1
  letI : μ.IsOpenPosMeasure := joint_open_pos drawing arity
  have nz := isOpen_univ.measure_ne_zero μ univ_nonempty
  letI : IsProbabilityMeasure ν := samplingProbability_univ μ nz
  letI : ν.IsOpenPosMeasure := samplingProbability_openPos μ
  let V := jointMomentAmbient arity
  let coords := jointMomentCoordinate drawing arity
  let powers := polynomialMomentExponent (σ:=Fin (finrank ℝ V)) degree
  have smooth : Continuous coords :=
    (Module.finBasis ℝ V).equivFun.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val
  obtain ⟨ε,hε,box⟩ := joint_coordinate_box drawing arity
  have full := polynomialMoments_faithful_openBox powers
    (polynomialMomentExponent_injective degree) (polynomialMomentExponent_ne_zero degree) coords
    (fun _ => -ε) (fun _ => ε) (fun _ => neg_lt_self hε) box
  have reg := polynomialMoments_continuous powers coords smooth
  have hi := polynomialMoments_integrable ν powers coords smooth
  obtain ⟨n₀,hn,large⟩ := joint_strata_eventually ν _ reg hi full
  refine ⟨n₀,hn,?_⟩
  intro slots enough
  obtain ⟨U,op,read⟩ := large slots enough
  have posU (j) : 0<μ.real (U j) := ENNReal.toReal_pos ((op j).1.measure_ne_zero μ (op j).2) (measure_ne_top _ _)
  obtain ⟨reserve,positive,small⟩ := joint_min (fun j => μ.real (U j)) posU Finset.univ
  refine ⟨reserve,positive,U,fun j => ⟨(op j).1,?_⟩,?_⟩
  · exact (ENNReal.ofReal_le_ofReal (small j (Finset.mem_univ _))).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  · intro node member
    obtain ⟨R,eqn,rank⟩ := read node member
    refine ⟨⟨R,by rw [eqn]; exact rank,?_,ENNReal.toReal_pos nz (measure_ne_top μ _)⟩,eqn⟩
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
theorem joint_moment_layouts (countCap arityCap degree : ℕ) :
    ∃ slots>0,∃ reserve>0,∃ velocity>0,∀ k≤countCap,∀arity : Fin k→ℕ,(∀j,arity j≤arityCap) →
      JointWindows drawing arity degree slots reserve ∧
      Real.sqrt ((mixedClusterHaar drawing arity).real univ)*Real.sqrt slots≤velocity := by
  classical
  let Layout := Σ k:Fin (countCap+1),Fin k.val→Fin (arityCap+1)
  let dims (t:Layout) : Fin t.1.val→ℕ := fun j => (t.2 j).val
  choose need pos works using fun t:Layout => joint_eventually drawing (dims t) degree
  let slots := 1+∑t:Layout,need t
  have enough (t:Layout) : need t≤slots := by
    have one := Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset Layout))=>Nat.zero_le (need j)) (Finset.mem_univ t)
    dsimp [slots]; omega
  choose lim positive paid using fun t:Layout => works t slots (enough t)
  obtain ⟨reserve,rpos,small⟩ := joint_min lim positive Finset.univ
  let cost (t:Layout) := Real.sqrt ((mixedClusterHaar drawing (dims t)).real univ)*Real.sqrt slots
  have nc (t:Layout) : 0≤cost t := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨slots,by dsimp [slots]; omega,reserve,rpos,1+∑t:Layout,cost t,
    by have := Finset.sum_nonneg (s:=Finset.univ) (fun t _ => nc t); linarith,?_⟩
  intro k hk arity ha
  let t : Layout := ⟨⟨k,Nat.lt_succ_of_le hk⟩,fun j => ⟨arity j,Nat.lt_succ_of_le (ha j)⟩⟩
  obtain ⟨U,opened,correct⟩ := paid t
  have bd := Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset Layout))=>nc j) (Finset.mem_univ t)
  exact ⟨⟨U,fun j => ⟨(opened j).1,(ENNReal.ofReal_le_ofReal (small t (Finset.mem_univ _))).trans (opened j).2⟩,
    correct⟩,show cost t≤1+∑u:Layout,cost u by linarith⟩

/-- The purchased coordinates are exactly those used by the polynomial
moment rule, not a second choice of chart after the angular draw. -/
def jointMomentEuclidean {k : ℕ} (arity : Fin k → ℕ) :
    jointMomentAmbient arity ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (jointMomentAmbient arity))) :=
  (Module.finBasis ℝ (jointMomentAmbient arity)).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv _ ℝ).symm

def jointMomentRead {k : ℕ} (arity : Fin k → ℕ) (j : Fin k) :
    jointMomentAmbient arity →L[ℝ] NativeMarkSource 96 (arity j) × ℝ :=
  (drawing (arity j)).toContinuousLinearMap.comp (ContinuousLinearMap.proj j)

theorem jointMoment_readback {k : ℕ} (arity : Fin k → ℕ) (θ : mixedClusterBody drawing arity) :
    jointMomentEuclidean arity θ.val = angularVector (jointMomentCoordinate drawing arity) θ ∧
    ∀ j, jointMomentRead drawing arity j
      ((jointMomentEuclidean arity).symm (angularVector (jointMomentCoordinate drawing arity) θ)) =
      drawing (arity j) (mixedClusterSheet drawing arity j θ).val := by
  refine ⟨rfl,?_⟩
  intro j
  change jointMomentRead drawing arity j
    ((jointMomentEuclidean arity).symm (jointMomentEuclidean arity θ.val)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- Only the finite, predeclared sheet/arity layouts enter this price.
Neither the number of physical stations nor the ultimate rule is used. -/
theorem joint_layout_price (countCap arityCap : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k ≤ countCap, ∀ arity : Fin k → ℕ, (∀ j, arity j ≤ arityCap) →
      ‖(jointMomentEuclidean arity).toContinuousLinearMap‖ ≤ A ∧
      ‖(jointMomentEuclidean arity).symm.toContinuousLinearMap‖ ≤ A ∧
      ∀ j, ‖jointMomentRead drawing arity j‖ ≤ A ∧
        ‖(ContinuousLinearMap.proj j : jointMomentAmbient arity →L[ℝ] NativeMarkSource 96 (arity j+1))‖ ≤ A := by
  classical
  let Layout := Σ k : Fin (countCap+1), Fin k.val → Fin (arityCap+1)
  let dims (t : Layout) : Fin t.1.val → ℕ := fun j => (t.2 j).val
  let cost (t : Layout) (j : Fin t.1.val) :=
    ‖jointMomentRead drawing (dims t) j‖ +
    ‖(ContinuousLinearMap.proj j : jointMomentAmbient (dims t) →L[ℝ] NativeMarkSource 96 (dims t j+1))‖
  let cap (t : Layout) := ‖(jointMomentEuclidean (dims t)).toContinuousLinearMap‖ +
    ‖(jointMomentEuclidean (dims t)).symm.toContinuousLinearMap‖ + ∑ j, cost t j
  have nc (t : Layout) (j : Fin t.1.val) : 0 ≤ cost t j := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have np (t : Layout) : 0 ≤ cap t :=
    add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.sum_nonneg fun j _ => nc t j)
  refine ⟨1+∑ t : Layout, cap t, le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => np t),?_⟩
  intro k hk arity ha
  let t : Layout := ⟨⟨k,Nat.lt_succ_of_le hk⟩,fun j => ⟨arity j,Nat.lt_succ_of_le (ha j)⟩⟩
  have full : cap t ≤ 1 + ∑ u : Layout, cap u :=
    (Finset.single_le_sum (fun u _ => np u) (Finset.mem_univ t)).trans (le_add_of_nonneg_left zero_le_one)
  have first := (le_add_of_nonneg_right (Finset.sum_nonneg (s:=Finset.univ) (fun j _ => nc t j))).trans full
  refine ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans first,
    (le_add_of_nonneg_left (norm_nonneg _)).trans first,?_⟩
  intro j
  have row : cost t j ≤ cap t := (Finset.single_le_sum (fun l _ => nc t l) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (row.trans full),
    (le_add_of_nonneg_left (norm_nonneg _)).trans (row.trans full)⟩

def jointAccepted {k : ℕ} (arity : Fin k → ℕ) (degree slots : ℕ)
    (Q : PositiveMomentRule (samplingProbability (mixedClusterHaar drawing arity))
      (jointMomentRows drawing arity degree) slots) : Prop :=
  ∃ P : JointMomentPacket drawing arity degree slots, P.rule = Q

theorem jointAccepted_unwrap {k degree slots : ℕ} {arity : Fin k → ℕ}
    {Q : PositiveMomentRule (samplingProbability (mixedClusterHaar drawing arity))
      (jointMomentRows drawing arity degree) slots}
    (paid : jointAccepted drawing arity degree slots Q) :
    let μ := mixedClusterHaar drawing arity
    0 < μ.real univ ∧
    Surjective (fun a : Fin slots → ℝ => (∑ i, a i, ∑ i, a i • jointMomentRows drawing arity degree (Q.node i))) ∧
    ∀ p : MvPolynomial (Fin (finrank ℝ (jointMomentAmbient arity))) ℝ, p.totalDegree ≤ degree →
      (∑ i, (μ.real univ*Q.weight i)*MvPolynomial.eval (jointMomentCoordinate drawing arity (Q.node i)) p) =
        ∫ θ, MvPolynomial.eval (jointMomentCoordinate drawing arity θ) p ∂μ := by
  obtain ⟨P,rfl⟩ := paid
  exact ⟨P.positive,P.full,P.exact_polynomial⟩

/-- The same fixed node has room for ordinary exclusions of one reserve
*before* any two-label conditioning takes place. -/
theorem mixed_moment_windows (countCap arityCap degree : ℕ) :
    ∃ slots : ℕ, 0 < slots ∧ ∃ reserve : ℝ≥0, 0 < reserve ∧ ∃ velocity : ℝ, 0 < velocity ∧
    ∀ k ≤ countCap, ∀ arity : Fin k → ℕ, (∀ j, arity j ≤ arityCap) →
    let μ := mixedClusterHaar drawing arity
    Real.sqrt (μ.real univ)*Real.sqrt slots ≤ velocity ∧
    ∃ window : Fin slots → Set (mixedClusterBody drawing arity),
      (∀ j, IsOpen (window j) ∧ (reserve:ℝ≥0∞)+(reserve:ℝ≥0∞) ≤ μ (window j)) ∧
      ∀ node : Fin slots → mixedClusterBody drawing arity,(∀ j,node j ∈ window j) →
        ∃ Q : PositiveMomentRule (samplingProbability μ) (jointMomentRows drawing arity degree) slots,
          Q.node = node ∧ jointAccepted drawing arity degree slots Q := by
  obtain ⟨slots,hslots,R,pos,v,vp,work⟩ := joint_moment_layouts drawing countCap arityCap degree
  let r : ℝ≥0 := ⟨R/2,(half_pos pos).le⟩
  have rr : (r:ℝ≥0∞)+(r:ℝ≥0∞) = ENNReal.ofReal R := by
    rw [← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal]
    rw [NNReal.coe_add]
    change ENNReal.ofReal (R/2+R/2) = ENNReal.ofReal R
    rw [add_halves]
  refine ⟨slots,hslots,r,show (0:ℝ) < R/2 from half_pos pos,v,vp,?_⟩
  intro k hk arity ha
  obtain ⟨⟨U,good,take⟩,price⟩ := work k hk arity ha
  refine ⟨price,U,fun j => ⟨(good j).1,rr.le.trans (good j).2⟩,?_⟩
  intro node hit
  obtain ⟨P,same⟩ := take node hit
  exact ⟨P.rule,same,P,rfl⟩

#print axioms jointMoment_readback
#print axioms joint_layout_price
#print axioms jointAccepted_unwrap
#print axioms mixed_moment_windows
end MeasuredCluster
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
