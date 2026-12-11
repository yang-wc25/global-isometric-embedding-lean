import CriticalEmbedding.Endpoint.NativeInvoiceCoefficients

/-!
# Material derivatives of the last physical packet

The weak transport is projection onto the part of the post-pulse
normal perpendicular to all measured axes and the spare axis. In
particular differentiating the full weak projector does not require
a smooth basis for the original reference normal bundle.
-/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Endpoint

open Function Set Metric Manifold Module GlobalEmbedding.Paper
open Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
open Installation.FirstJetClass Installation.NativeJointFrameJets
open Convergence Convergence.Smoothing GlobalEmbedding.NormalPolar CriticalEmbedding.NewBatch09
open Installation.PolarGap Installation.NativeAccelerationJets Installation.NativeCircleJets
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
private abbrev PacketWidth := {s : ℝ // 0<s}

section Split

variable {q N : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The bilinear price for the real one-dimensional projector is
independent of the size of the surrounding ambient space. -/
def packetDyad : Eu N →L[ℝ] Eu N →L[ℝ] (Eu N →L[ℝ] Eu N) :=
  (ContinuousLinearMap.smulRightL ℝ (Eu N) (Eu N)).comp (innerSL ℝ)

theorem packetDyad_apply (u v w : Eu N) : packetDyad u v w=inner ℝ u w • v := rfl

set_option synthInstance.maxSize 2048 in
private local instance packetBiSemi (j : ℕ) :
    SeminormedAddCommGroup (Eu j →L[ℝ] Eu j →L[ℝ] Eu j) := inferInstance

set_option synthInstance.maxSize 2048 in
private local instance packetBiSpace (j : ℕ) :
    NormedSpace ℝ (Eu j →L[ℝ] Eu j →L[ℝ] Eu j) := inferInstance

set_option synthInstance.maxSize 2048 in
theorem packetDyad_norm : ‖packetDyad (N:=N)‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [packetDyad_apply,norm_smul]
  calc
    _ ≤ (‖u‖*‖w‖)*‖v‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm u w) (norm_nonneg _)
    _ = _ := by ring

/-- The full split image equals the physical normal as soon as the
horizontal and final differentials have the same domain and are
injective. The total target is the horizontal ambient plus q axes. -/
theorem packetSplit_range {n d : ℕ} (P : Eu n →L[ℝ] Eu d) (A : Eu n →L[ℝ] Eu N)
    (L : WithLp 2 (Eu q × firstJetNormal P) →ₗᵢ[ℝ] Eu N)
    (hP : Injective P) (hA : Injective A) (dim : d+q=N)
    (normal : ∀ v, L v∈firstJetNormal A) :
    LinearMap.range L.toLinearMap=firstJetNormal A := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨z,rfl⟩
    exact normal z
  · have p := LinearMap.finrank_range_of_inj (f:=P.toLinearMap) hP
    have a := LinearMap.finrank_range_of_inj (f:=A.toLinearMap) hA
    have dp := (LinearMap.range P.toLinearMap).finrank_add_finrank_orthogonal
    have da := (LinearMap.range A.toLinearMap).finrank_add_finrank_orthogonal
    have dl := LinearMap.finrank_range_of_inj (f:=L.toLinearMap) L.injective
    have sigma := (WithLp.linearEquiv 2 ℝ (Eu q × firstJetNormal P)).finrank_eq
    rw [Module.finrank_prod,finrank_euclideanSpace_fin] at sigma
    simp only [finrank_euclideanSpace_fin] at p a dp da
    change finrank ℝ (LinearMap.range A.toLinearMap)ᗮ≤_
    change finrank ℝ (WithLp 2 (Eu q × firstJetNormal P))=q+finrank ℝ (LinearMap.range P.toLinearMap)ᗮ at sigma
    omega

private theorem vector_eq_by_tests {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) (eqn : ∀ w, inner ℝ u w=inner ℝ v w) : u=v := by
  have hz : inner ℝ (u-v) (u-v)=0 := by rw [inner_sub_left,eqn,sub_self]
  rw [real_inner_self_eq_norm_sq] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u-v)]))

/-- Physical weak projector written using the actual post normal and
every named axis. This identity also works for a zero-dimensional
weak space or an empty named menu. -/
theorem packetWeakProjection_from_normal
    (L : WithLp 2 (Eu q × W) →ₗᵢ[ℝ] Eu N) (S : Submodule ℝ (Eu N))
    (onto : LinearMap.range L.toLinearMap=S) :
    (terminalWeakReader L).toContinuousLinearMap.comp (terminalWeakReader L).toContinuousLinearMap.adjoint =
      S.starProjection - ∑ i : Fin q, packetDyad (terminalNamedAxis L i) (terminalNamedAxis L i) := by
  let Q := terminalWeakReader L
  let axis := terminalNamedAxis L
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  ext y : 1
  have memL (u : WithLp 2 (Eu q × W)) : L u∈S := by
    rw [← onto]
    exact LinearMap.mem_range_self _ u
  have memP : S.starProjection y∈S := (S.orthogonalProjectionOnto y).property
  have image : S.starProjection y∈LinearMap.range L.toLinearMap := by rw [onto]; exact memP
  obtain ⟨z,hit⟩ := image
  change L z = S.starProjection y at hit
  let a := z.ofLp.1
  let b := z.ofLp.2
  have test (u : WithLp 2 (Eu q × W)) : inner ℝ y (L u)=inner ℝ (L z) (L u) := by
    rw [hit]
    have orth := Submodule.starProjection_inner_eq_zero y (L u) (memL u)
    rwa [inner_sub_left,sub_eq_zero] at orth
  have weak : Q.toContinuousLinearMap.adjoint y=b := by
    apply vector_eq_by_tests
    intro v
    calc
      _ = inner ℝ y (Q v) := Q.toContinuousLinearMap.adjoint_inner_left v y
      _ = inner ℝ (L z) (L (WithLp.toLp 2 ((0:Eu q),v))) := test _
      _ = inner ℝ b v := by rw [L.inner_map_map,WithLp.prod_inner_apply]; simp [b]
  have coord (i : Fin q) : inner ℝ (axis i) y=inner ℝ (e i) a := by
    calc
      _ = inner ℝ y (axis i) := real_inner_comm _ _
      _ = inner ℝ (L z) (L (WithLp.toLp 2 (e i,(0:W)))) := test _
      _ = inner ℝ a (e i) := by rw [L.inner_map_map,WithLp.prod_inner_apply]; simp [a]
      _ = _ := real_inner_comm _ _
  let V := L.toLinearMap.comp (((WithLp.linearEquiv 2 ℝ (Eu q × W)).symm.toLinearMap).comp (LinearMap.inl ℝ (Eu q) W))
  have named : (∑ i : Fin q, packetDyad (axis i) (axis i)) y=V a := by
    change (∑ i : Fin q, packetDyad (axis i) (axis i)) y=_
    rw [ContinuousLinearMap.sum_apply]
    simp only [packetDyad_apply,coord]
    have expansion := congrArg V (e.sum_repr a)
    have unpack (i : Fin q) : V (e i) = axis i := rfl
    simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply,unpack] at expansion
    exact expansion
  have all : L z=V a+Q b := by
    change L z=L (WithLp.toLp 2 (a,(0:W)))+L (WithLp.toLp 2 ((0:Eu q),b))
    rw [← map_add]
    congr 1
    apply (WithLp.linearEquiv 2 ℝ (Eu q × W)).injective
    change (a,b)=(a,0)+(0,b)
    simp
  change Q (Q.toContinuousLinearMap.adjoint y)=S.starProjection y-(∑ i : Fin q, packetDyad (axis i) (axis i)) y
  rw [weak,named,← hit,all]
  abel

end Split

section Pricing

variable {n p J : ℕ}

set_option maxHeartbeats 900000 in
/-- The final normal projection costs only the last differential and
its existing lower first-jet reserve. The price precedes every chart
state and every positive physical width. -/
theorem exists_native_normal_projection_price (J n p : ℕ) (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ C>0, ∀ (r : PacketWidth) (U S : Set (Eu n)), IsOpen U → S⊆U →
      ∀ A : Eu n → Eu n →L[ℝ] Eu p, ContDiffOn ℝ ∞ A U →
      (∀ x∈U, A x∈firstJets B a) → WeightedJetBound J r S A R →
      JetBudget J r U S (fun x => (firstJetNormal (A x)).starProjection) C := by
  classical
  let proj (A : Eu n →L[ℝ] Eu p) := (firstJetNormal A).starProjection
  have each (j : ℕ) : ∃ c>0, ∀ A∈firstJets B a, ‖iteratedFDeriv ℝ j proj A‖≤c := by
    have reg : ContinuousOn (iteratedFDeriv ℝ j proj) (firstJets B a) := by
      intro A hA
      exact ((UniformPolar.contDiffAt_normalProjection A a ha hA.2).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨«D»,hd⟩ := (isCompact_firstJets B a).exists_bound_of_continuousOn reg
    exact ⟨max 1 «D»,zero_lt_one.trans_le (le_max_left _ _),fun A hA => (hd A hA).trans (le_max_right _ _)⟩
  choose c hc price using each
  let K := ∑ j∈Finset.range (J+1), c j
  let «D» := 1+R
  have hK : 0≤K := Finset.sum_nonneg fun j _ => (hc j).le
  have hD : 1≤«D» := le_add_of_nonneg_right hR
  let C := 1+(J.factorial:ℝ)*K*«D»^J
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro r U S opened inside A smooth gap paid
  have regular (x : Eu n) (hx : x∈U) := UniformPolar.contDiffAt_normalProjection (A x) a ha (gap x hx).2
  refine ⟨(show ContDiffOn ℝ ∞ (proj ∘ A) U from
    fun x hx => (regular x hx).comp_contDiffWithinAt x (smooth x hx)).of_le (by simp),hC.le,?_⟩
  intro j hj x hx
  let pull (z : Eu n) := x+(r:ℝ) • z
  have pullSm : ContDiff ℝ ∞ pull := contDiff_const.add (contDiff_id.const_smul (r : ℝ))
  have origin : pull 0=x := by simp [pull]
  have source := smooth.contDiffAt (opened.mem_nhds (inside hx))
  have shifted {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Eu n → V) (i : ℕ) :
      ‖iteratedFDeriv ℝ i (g ∘ pull) 0‖=(r:ℝ)^i*‖iteratedFDeriv ℝ i g x‖ := by
    have h := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling g x (inv_ne_zero r.property.ne') i (0:Eu n)
    simp only [inv_inv,smul_zero,add_zero] at h
    rw [show iteratedFDeriv ℝ i (g ∘ pull) 0=(r:ℝ)^i • iteratedFDeriv ℝ i g x from h,
      norm_smul,Real.norm_of_nonneg (pow_nonneg r.property.le _)]
  have pulledSm : ContDiffAt ℝ ∞ (A ∘ pull) 0 := (origin.symm ▸ source).comp _ pullSm.contDiffAt
  have composite := local_comp_bound j proj (A ∘ pull) 0 K «D»
    ((show ContDiffAt ℝ ∞ proj ((A ∘ pull) 0) by simpa only [Function.comp_apply,origin] using regular x (inside hx)).of_le (by simp))
    (pulledSm.of_le (by simp))
    (fun i hi => by
      simp only [Function.comp_apply,origin]
      exact (price i (A x) (gap x (inside hx))).trans
        (Finset.single_le_sum (fun l _ => (hc l).le) (Finset.mem_range.mpr (by omega : i<J+1))))
    (fun i hi hij => by
      refine (shifted A i).le.trans ?_
      exact (paid.2 i (hij.trans hj) x hx).trans
        ((show R≤«D» from le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hD (by omega))))
  refine (shifted (proj ∘ A) j).symm.le.trans ?_
  have fac : (j.factorial:ℝ)≤J.factorial := by exact_mod_cast Nat.factorial_le hj
  exact composite.trans ((mul_le_mul (mul_le_mul_of_nonneg_right fac hK) (pow_le_pow_right₀ hD hj)
    (pow_nonneg (zero_le_one.trans hD) _) (by positivity)).trans (le_add_of_nonneg_left zero_le_one))

end Pricing

section ChartRead

variable {n d m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]

/-- All earlier measured axes and the spare occupy their original
slots in the single material reader. -/
def packetNamedSeed {N : ℕ} (cols : InitialColumns M N m k) (i : Fin (m+1)) : M → Eu N :=
  Fin.lastCases cols.spare cols.measured i

/-- Coordinate identity on the final in-chart state. The weak operator
is the actual differential's normal projector minus its true named
dyads. Each actual weak slot reads the polar transport of its own
original reference vector, before any material cutoff or angular sum. -/
theorem realizedPacket_material_readings (recipe : Recipe M m k)
    (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff (IM n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff (IM n) 𝓘(ℝ,Eu (m+1)) ∞ b)
    (imm : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) u x))
    (refImm : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) P x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (normal : ∀ i x, recipe.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (weights : ∀ i x, |recipe.weight i x|≤1) (unit : ∀ i x, recipe.weight i x≠0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → PacketWidth) (μ : Fin m → ℝ) (rp : PacketWidth) (up : ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (opened : IsOpen U) (inside : U⊆e.target)
    (loc : State (Eu n) (d+(m+1))) (smooth : ContDiffOn ℝ ∞ loc.F U)
    (B a : ℝ) (ha : 0<a) (gap : ∀ x∈U, fderiv ℝ loc.F x∈firstJets B a) :
    let cols := actualGraphColumns recipe P u b δ imm door weak normal
    let F := Reference.referenceGraph u b δ
    let st := realize (n:=n) recipe cols F r μ rp up
    ∀ doors : ∀ j≤m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F,
      (st (m+1)).InChart loc e U →
      let inv := (e.symm : Eu n → M)
      let L := fun x => realizedTerminalSplit recipe P u b δ hu hb imm door weak normal weights unit r μ rp up doors (inv x)
      let axes (i : Fin (m+1)) := loc.read (packetNamedSeed cols i ∘ inv)
      (∀ i, EqOn (fun x => terminalNamedAxis (L x) i) (axes i) U) ∧
      (∀ x∈U, LinearMap.range (L x).toLinearMap=firstJetNormal (fderiv ℝ loc.F x)) ∧
      (∀ x∈U, (terminalWeakReader (L x)).toContinuousLinearMap.comp (terminalWeakReader (L x)).toContinuousLinearMap.adjoint=
        (firstJetNormal (fderiv ℝ loc.F x)).starProjection-∑ i, packetDyad (axes i x) (axes i x)) ∧
      ∀ v : (x : Eu n) → normalSpace (I:=IM n) P (inv x),
        EqOn (fun x => terminalWeakReader (L x) (v x))
          (loc.read (fun x => graphHorizontalReader (m+1) (horizontalPolarReader P u door (inv x)) (v x))) U := by
  intro cols F st doors chart inv L axes
  have moved (v : M → Eu (d+(m+1))) (x : Eu n) (hx : x∈U) :
      (st (m+1)).read v (inv x)=loc.read (v ∘ inv) x :=
    congrArg (fun A : Eu (d+(m+1)) →L[ℝ] Eu (d+(m+1)) => A (v (inv x))) (chart.operator_eq hx)
  have axis (i : Fin (m+1)) : EqOn (fun x => terminalNamedAxis (L x) i) (axes i) U := by
    intro x hx
    have old := (realizedTerminalSplit_registeredWeak recipe P u b δ hu hb imm door weak normal weights unit r μ rp up doors (inv x)).2
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine (old none).trans ?_
      change (st (m+1)).read cols.spare (inv x) = loc.read (packetNamedSeed cols (Fin.last m) ∘ inv) x
      simpa only [packetNamedSeed,Fin.lastCases_last] using moved cols.spare x hx
    · refine (old (some j)).trans ?_
      change (st (m+1)).read (cols.measured j) (inv x) = loc.read (packetNamedSeed cols j.castSucc ∘ inv) x
      simpa only [packetNamedSeed,Fin.lastCases_castSucc] using moved (cols.measured j) x hx
  have onto (x : Eu n) (hx : x∈U) : LinearMap.range (L x).toLinearMap=firstJetNormal (fderiv ℝ loc.F x) := by
    have placed (v) : L x v∈firstJetNormal (fderiv ℝ loc.F x) := by
      rw [← (inChart_final_differential (st (m+1)) loc e he U opened inside chart smooth x hx).2.2]
      exact realizedTerminalSplit_mem recipe P u b δ hu hb imm door weak normal weights unit r μ rp up doors (inv x) v
    have inject := UniformPolar.injective_of_lower _ a ha (gap x hx).2
    exact packetSplit_range (mfderiv (IM n) 𝓘(ℝ,Eu d) P (inv x)) (fderiv ℝ loc.F x)
      (L x) (refImm (inv x)) inject rfl placed
  refine ⟨axis,onto,?_,?_⟩
  · intro x hx
    rw [packetWeakProjection_from_normal (L x) _ (onto x hx)]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun v => packetDyad v v) (axis i hx))
  · intro v x hx
    change realizedTerminalSplit recipe P u b δ hu hb imm door weak normal weights unit r μ rp up doors _
      (WithLp.toLp 2 ((0:Eu (m+1)),v x))=_
    rw [realizedTerminalSplit_apply,map_zero,zero_add]
    exact congrArg (fun A : Eu (d+(m+1)) →L[ℝ] Eu (d+(m+1)) =>
      A (graphHorizontalReader (m+1) (horizontalPolarReader P u door (inv x)) (v x))) (chart.operator_eq hx)

end ChartRead

section FinitePrices

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem packet_price_congr {J : ℕ} {r : PacketWidth} {U S : Set X} (opened : IsOpen U)
    (inside : S⊆U) {f g : X → Y} (read : EqOn f g U) {R : ℝ} (paid : JetBudget J r U S g R) :
    JetBudget J r U S f R := by
  refine ⟨paid.1.congr (fun _ h => read h),paid.2.1,?_⟩
  intro j hj x hx
  rw [((read.eventuallyEq_of_mem (opened.mem_nhds (inside hx))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact paid.2.2 j hj x hx

private theorem packet_linear_price {J : ℕ} {r : PacketWidth} {U S : Set X} (opened : IsOpen U)
    (inside : S⊆U) {f : X → Y} (L : Y →L[ℝ] Z) {R : ℝ} (paid : JetBudget J r U S f R) :
    JetBudget J r U S (L ∘ f) (‖L‖*R) := by
  refine ⟨L.contDiff.comp_contDiffOn paid.1,mul_nonneg (norm_nonneg _) paid.2.1,?_⟩
  intro j hj x hx
  have h := L.norm_iteratedFDeriv_comp_left (paid.1.contDiffAt (opened.mem_nhds (inside hx)))
    (show (j:ℕ∞ω)≤J by exact_mod_cast hj)
  calc
    _ ≤ (r:ℝ)^j*(‖L‖*‖iteratedFDeriv ℝ j f x‖) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg r.property.le _)
    _ = ‖L‖*((r:ℝ)^j*‖iteratedFDeriv ℝ j f x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (paid.2.2 j hj x hx) (norm_nonneg _)

private theorem packet_sum_price {I : Type*} [Fintype I] {J : ℕ} {r : PacketWidth} {U S : Set X}
    (opened : IsOpen U) (inside : S⊆U) (f : I → X → Y) (R : I → ℝ)
    (paid : ∀ i, JetBudget J r U S (f i) (R i)) :
    JetBudget J r U S (fun x => ∑ i, f i x) (∑ i, R i) := by
  refine ⟨ContDiffOn.sum fun i _ => (paid i).1,Finset.sum_nonneg fun i _ => (paid i).2.1,?_⟩
  intro j hj x hx
  rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
    ((paid i).1.contDiffAt (opened.mem_nhds (inside hx))).of_le (by exact_mod_cast hj))]
  calc
    _ ≤ (r:ℝ)^j*∑ i, ‖iteratedFDeriv ℝ j (f i) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg r.property.le _)
    _ = ∑ i, (r:ℝ)^j*‖iteratedFDeriv ℝ j (f i) x‖ := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum fun i _ => (paid i).2.2 j hj x hx

private theorem packet_diff_price {J : ℕ} {r : PacketWidth} {U S : Set X}
    (opened : IsOpen U) (inside : S⊆U) {f g : X → Y} {A B : ℝ}
    (first : JetBudget J r U S f A) (second : JetBudget J r U S g B) :
    JetBudget J r U S (f-g) (A+B) := by
  refine ⟨first.1.sub second.1,add_nonneg first.2.1 second.2.1,?_⟩
  intro j hj x hx
  have le : (j:ℕ∞ω)≤J := by exact_mod_cast hj
  rw [iteratedFDeriv_sub_apply ((first.1.contDiffAt (opened.mem_nhds (inside hx))).of_le le)
    ((second.1.contDiffAt (opened.mem_nhds (inside hx))).of_le le)]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg r.property.le _)).trans
    (by rw [mul_add]; exact add_le_add (first.2.2 j hj x hx) (second.2.2 j hj x hx))

end FinitePrices

section MasterPrices

variable {n N q m k J : ℕ} {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
  {Reg Ord Res Ax Mode Site : Type*} [Fintype Reg]

/-- Exactly the named tuple returned by the preterminal family pays
these axes at its own pulse width. No budget for the full transport
operator on the ambient tangent space is requested. -/
theorem native_named_inventory_price {I : Type*}
    (loc : State (Eu n) N) (cols : InitialColumns (Eu n) N m k) (extra : I → Eu n → Eu N)
    (r : PacketWidth) (U S : Set (Eu n)) (inside : S⊆U) (R : ℝ)
    (rows : ∀ i, ContDiffOn ℝ ∞ (loc.read (ordinaryInventory cols extra i)) U ∧
      WeightedJetBound J r U (loc.read (ordinaryInventory cols extra i)) R ∧
      ∀ x∈U, loc.read (ordinaryInventory cols extra i) x∈firstJetNormal (fderiv ℝ loc.F x)) :
    ∀ i : Fin (m+1), JetBudget J r U S (loc.read (packetNamedSeed cols i)) R := by
  have buy (i : Fin m ⊕ (Unit ⊕ I)) :
      JetBudget J r U S (loc.read (ordinaryInventory cols extra i)) R :=
    ⟨(rows i).1.of_le (by simp),(rows i).2.1.1,fun j hj x hx => (rows i).2.1.2 j hj x (inside hx)⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [packetNamedSeed,Fin.lastCases_last,ordinaryInventory] using buy (.inr (.inl ()))
  · simpa only [packetNamedSeed,Fin.lastCases_castSucc,ordinaryInventory] using buy (.inl j)

/-- The complete main transport table is paid by one final differential
and all of the actual named columns. A weak label reads a single
complement for every original residual mode. -/
theorem native_main_transport_price
    (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (A : Eu n → Eu n →L[ℝ] Eu N) (r : PacketWidth) (U S : Set (Eu n))
    (opened : IsOpen U) (inside : S⊆U)
    (onto : ∀ x∈U, LinearMap.range (L x).toLinearMap=firstJetNormal (A x))
    (rows : Fin (m+1) → Eu n → Eu N) (same : ∀ i, EqOn (fun x => terminalNamedAxis (L x) i) (rows i) U)
    (axisBill projBill : ℝ) (ha : 0≤axisBill) (hp : 0≤projBill)
    (axis : ∀ i, JetBudget J r U S (rows i) axisBill)
    (project : JetBudget J r U S (fun x => (firstJetNormal (A x)).starProjection) projBill) :
    let p := carriedMainPacket T H L receive
    let named := (2:ℝ)^J*axisBill*axisBill
    ∀ i, JetBudget J r U S (p.transport i) (Sum.elim (fun _ => projBill+((m+1:ℕ):ℝ)*named) (fun _ => named) i) := by
  intro p named
  have priced (i : Fin (m+1)) : JetBudget J r U S (fun x => packetDyad (rows i x) (rows i x)) named :=
    JetBudget.bilinear opened inside packetDyad packetDyad_norm (axis i) (axis i)
  have total : JetBudget J r U S (fun x => ∑ i, packetDyad (rows i x) (rows i x)) (((m+1:ℕ):ℝ)*named) := by
    simpa [nsmul_eq_mul] using packet_sum_price opened inside
      (fun i x => packetDyad (rows i x) (rows i x)) (fun _ => named) priced
  intro i
  cases i with
  | inl i =>
    apply packet_price_congr opened inside _ (packet_diff_price opened inside project total)
    intro x hx
    change (terminalWeakReader (L x)).toContinuousLinearMap.comp (terminalWeakReader (L x)).toContinuousLinearMap.adjoint=
      (firstJetNormal (A x)).starProjection-∑ j, packetDyad (rows j x) (rows j x)
    rw [packetWeakProjection_from_normal _ _ (onto x hx)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => congrArg (fun v => packetDyad v v) (same j hx)
  | inr i =>
    apply packet_price_congr opened inside _ (priced (receive i.1))
    intro x hx
    change packetDyad (terminalNamedAxis (L x) (receive i.1)) (terminalNamedAxis (L x) (receive i.1))=_
    exact congrArg (fun v : Eu N => packetDyad v v) (same (receive i.1) hx)

/-- Buy a finite family of fixed chart masks once, before any physical
width or observation set. The zeroth order is included. -/
theorem fixed_packet_field_prices {I Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : I → Eu n → Y) (K U : Set (Eu n))
    (compact : IsCompact K) (opened : IsOpen U) (inside : K⊆U)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (f i) U) (J : ℕ) :
    ∃ B : I → ℝ, (∀ i, 0≤B i) ∧ ∀ (r : PacketWidth), (r:ℝ)≤1 →
      ∀ (O S : Set (Eu n)), O⊆U → S⊆K → ∀ i, JetBudget J r O S (f i) (B i) := by
  choose R nn bound using fun i => GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    compact opened inside (f i) (smooth i)
  let B (i : I) := ∑ j∈Finset.range (J+1), R i j
  have b (i : I) : 0≤B i := Finset.sum_nonneg fun j _ => nn i j
  refine ⟨B,b,?_⟩
  intro r small O S sub obs i
  refine ⟨((smooth i).mono sub).of_le (by simp),b i,?_⟩
  intro j hj x hx
  have h := Finset.single_le_sum (s:=Finset.range (J+1)) (f:=R i) (fun j _ => nn i j)
    (Finset.mem_range.mpr (by omega : j<J+1))
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r.property.le small)).trans
    ((bound i j x (obs hx)).trans h)

end MasterPrices

section SlotPrices

variable {n N J : ℕ}
private abbrev Slots (N : ℕ) := (Fin 2 → Eu N) × (Fin 2 → Eu N)

/-- Fixed insertion into a cosine or sine slot. The right hand side
of every budget retains the operator norm of the actual insertion. -/
def packetSlotInsertion (side : Bool) (h : Fin 2) : Eu N →L[ℝ] Slots N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => if side then (0,fun k => if h=k then v else 0) else (fun k => if h=k then v else 0,0)
    map_add' := by
      intro u v
      cases side <;> apply Prod.ext <;> funext k <;> by_cases eqn : h=k <;> simp [eqn]
    map_smul' := by
      intro c v
      cases side <;> apply Prod.ext <;> funext k <;> by_cases eqn : h=k <;> simp [eqn] }

def packetSlot (A : Slots N) (side : Bool) (h : Fin 2) := if side then A.2 h else A.1 h

theorem packetSlot_reconstruct (A : Slots N) :
    A=∑ i : Bool × Fin 2, packetSlotInsertion i.1 i.2 (packetSlot A i.1 i.2) := by
  apply Prod.ext <;> funext h <;> fin_cases h <;>
    simp [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,packetSlotInsertion,packetSlot]

theorem packet_slot_budget (A : Eu n → Slots N) (r : PacketWidth) (U S : Set (Eu n))
    (opened : IsOpen U) (inside : S⊆U) (R : Bool × Fin 2 → ℝ)
    (paid : ∀ i : Bool × Fin 2, JetBudget J r U S (fun x => packetSlot (A x) i.1 i.2) (R i)) :
    JetBudget J r U S A (∑ i : Bool × Fin 2, ‖packetSlotInsertion (N:=N) i.1 i.2‖*R i) := by
  have bought (i : Bool × Fin 2) := packet_linear_price opened inside
    (packetSlotInsertion i.1 i.2) (paid i)
  exact packet_price_congr opened inside (fun x _ => packetSlot_reconstruct (A x))
    (packet_sum_price opened inside _ _ bought)

private theorem packet_zero_budget {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (r : PacketWidth) (U S : Set (Eu n)) :
    JetBudget J r U S (fun _ => (0:V)) 0 := by
  refine ⟨contDiffOn_const,le_rfl,?_⟩
  intro j _ x _
  cases j with
  | zero => simp
  | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]

end SlotPrices

section WholePacket

variable {n N m J : ℕ} {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
  {Reg Ord Res Ax Mode Site : Type*} [Fintype Reg]

/-- Read both orders and both quadratures of a residual from the same
preterminal state; master accelerations need only its named axis. -/
theorem native_main_acceleration_price
    (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (r : PacketWidth) (U S : Set (Eu n)) (opened : IsOpen U) (inside : S⊆U)
    (loc : State (Eu n) N) (horizontal : ∀ x, W x →L[ℝ] Eu N)
    (weak : ∀ v : (x : Eu n) → W x,
      EqOn (fun x => terminalWeakReader (L x) (v x)) (loc.read (fun x => horizontal x (v x))) U)
    (rows : Fin (m+1) → Eu n → Eu N) (named : ∀ i, EqOn (fun x => terminalNamedAxis (L x) i) (rows i) U)
    (C : ℝ) (axis : ∀ i, JetBudget J r U S (rows i) C)
    (P : ↥H.residual → Bool × Fin 2 → ℝ)
    (paid : ∀ (i : ↥H.residual) (c : Bool × Fin 2), JetBudget J r U S
      (loc.read (fun x => horizontal x (if c.1 then T.sinAccel i x c.2 else T.cosAccel i x c.2))) (P i c)) :
    let p := carriedMainPacket T H L receive
    let slot : Label H → Bool × Fin 2 → ℝ := Sum.elim P (fun i c =>
      if c.1=false ∧ c.2=0 then |-(H.masterAmplitude*H.code i.1 i.2.2.1)| *C else 0)
    ∀ i, JetBudget J r U S (p.accel i)
      (∑ c : Bool × Fin 2, ‖packetSlotInsertion (N:=N) c.1 c.2‖*slot i c) := by
  intro p slot i
  apply packet_slot_budget _ r U S opened inside
  rintro ⟨tag,h⟩
  cases i with
  | inl i =>
    apply packet_price_congr opened inside _ (paid i (tag,h))
    intro x hx
    cases tag
    · exact weak (fun y => T.cosAccel i y h) hx
    · exact weak (fun y => T.sinAccel i y h) hx
  | inr i =>
    cases tag
    · by_cases zero : h=0
      · have b := JetBudget.const_smul opened inside (-(H.masterAmplitude*H.code i.1 i.2.2.1)) (axis (receive i.1))
        have mat : JetBudget J r U S (fun x => (-(H.masterAmplitude*H.code i.1 i.2.2.1)) •
            terminalNamedAxis (L x) (receive i.1)) (|-(H.masterAmplitude*H.code i.1 i.2.2.1)| *C) :=
          packet_price_congr opened inside (fun x hx => congrArg
            (fun v => (-(H.masterAmplitude*H.code i.1 i.2.2.1)) • v) (named (receive i.1) hx)) b
        simpa only [p,slot,Sum.elim_inr,carriedMainPacket,packet,packetSlot,if_pos zero,if_true,
          Bool.false_eq_true,if_false,true_and] using mat
      · simpa [p,slot,carriedMainPacket,packet,packetSlot,zero] using (packet_zero_budget (V:=Eu N) J r U S)
    · simpa [p,slot,carriedMainPacket,packet,packetSlot] using (packet_zero_budget (V:=Eu N) J r U S)

/-- Choice of all three prices and widths of each true main label.
The geometric inputs are the old slice and its registered weak
accelerations. No jet of an unspecified matrix family appears. -/
def nativeMainPrices (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (r : PacketWidth)
    (mask : Label H → ℝ) (weakSlot : ↥H.residual → Bool × Fin 2 → ℝ) (C P : ℝ) (J N m : ℕ) :
    PacketPrices (Label H) where
  mask := mask
  transport := let «D» := (2:ℝ)^(J+1)*C*C
    Sum.elim (fun _ => P+((m+1:ℕ):ℝ)*«D») (fun _ => «D»)
  accel := fun i => ∑ c : Bool × Fin 2, ‖packetSlotInsertion (N:=N) c.1 c.2‖*
    Sum.elim weakSlot (fun j c => if c.1=false ∧ c.2=0 then
      |-(H.masterAmplitude*H.code j.1 j.2.2.1)| *C else 0) i c
  rMask := fun _ => r
  rTransport := fun _ => r
  rAccel := fun _ => r

theorem nativeMainPrices_valid (J : ℕ) (B a C : ℝ) (ha : 0<a) (hC : 0≤C) :
    ∃ P>0, ∀ (r : PacketWidth) (U : Set (Eu n)), IsOpen U →
      ∀ (center : Eu n) (s : PacketWidth) (obs : Set (Eu n)) (t : ℝ), (s:ℝ)/(r:ℝ)≤t →
      let S := (fun y : Eu n => center+(s:ℝ) • y) '' obs
      S⊆U →
      ∀ (T : TerminalFourierData Reg Res Mode (Eu n) W)
        (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
        (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
        (loc : State (Eu n) N), ContDiffOn ℝ ∞ loc.F U →
        (∀ x∈U, fderiv ℝ loc.F x∈firstJets B a) →
        WeightedJetBound (J+2) r U (fderiv ℝ loc.F) C →
        (∀ x∈U, LinearMap.range (L x).toLinearMap=firstJetNormal (fderiv ℝ loc.F x)) →
      ∀ (rows : Fin (m+1) → Eu n → Eu N),
        (∀ i, EqOn (fun x => terminalNamedAxis (L x) i) (rows i) U) →
        (∀ i, JetBudget (J+1) r U S (rows i) C) →
      ∀ horizontal : (x : Eu n) → W x →L[ℝ] Eu N,
        (∀ v : (x : Eu n) → W x,
          EqOn (fun x => terminalWeakReader (L x) (v x)) (loc.read (fun x => horizontal x (v x))) U) →
      ∀ (mask : Label H → ℝ) (weakSlot : ↥H.residual → Bool × Fin 2 → ℝ),
        (∀ i : Label H, JetBudget (J+1) r U S (Sum.elim (fun j : ↥H.residual => H.residualMask j)
          (fun j : MasterEntry H => H.cutoff j.2.1) i) (mask i)) →
        (∀ (i : ↥H.residual) (c : Bool × Fin 2), JetBudget (J+1) r U S
          (loc.read (fun x => horizontal x (if c.1 then T.sinAccel i x c.2 else T.cosAccel i x c.2))) (weakSlot i c)) →
      (nativeMainPrices H r mask weakSlot C P J N m).Valid (carriedMainPacket T H L receive) J U obs center s t := by
  obtain ⟨P,hP,project⟩ := exists_native_normal_projection_price (J+1) n N B a C ha hC
  refine ⟨P,hP,?_⟩
  intro r U opened center s obs t ratio S inside T H L receive loc smooth gap deriv onto rows named axes
    horizontal weak mask weakSlot maskPaid slots
  have regular := smooth.fderiv_of_isOpen (m:=∞) opened (by simp)
  have lower : WeightedJetBound (J+1) r S (fderiv ℝ loc.F) C :=
    ⟨deriv.1,fun j hj x hx => deriv.2 j (by omega) x (inside hx)⟩
  have whole := project r U S opened inside (fderiv ℝ loc.F) regular gap lower
  refine ⟨fun _ => ⟨ratio,ratio,ratio⟩,?_,?_,?_⟩
  · intro i
    cases i with
    | inl j => exact maskPaid (.inl j)
    | inr j => exact maskPaid (.inr j)
  · exact native_main_transport_price T H L receive (fderiv ℝ loc.F) r U S opened inside onto rows
      named C P hC hP.le axes whole
  · exact native_main_acceleration_price T H L receive r U S opened inside loc horizontal weak rows
      named C axes weakSlot slots

end WholePacket

section TangentMaterial

variable {n N m : ℕ} {Reg Ord Res Mode Site Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
local notation "Cov" => StrongDual ℝ (Eu n)

private theorem packet_scale_two_readings {a s z u t : ℝ} (c : ℝ)
    (h : a*s = a*z+(a*u-a*z)*t) :
    c*a*s=c*a*z+(c*a*u-c*a*z)*t := by
  rw [mul_assoc c a s, h]
  ring

private theorem packet_affine_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b t : ℝ) (y : V) :
    (a + (b-a)*t) • y = a • y + t • (b • y - a • y) := by
  rw [add_smul, mul_comm (b-a) t, mul_smul, sub_smul]

/-- The unallocated event, including every diagonal with zero paid
positions, has the same two-point reconstruction as its eligible
charges. This preserves the diagonal's nonzero tangent remainder. -/
theorem packet_event_two_readings
    (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (ref : ∀ x, W x →ₗᵢ[ℝ] Y) (base L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (strength zero one : Fin (m+1) → Eu n → ℝ) (radial : Eu n → ℝ)
    (onSite : ∀ (i : MasterEntry H) x, H.cutoff i.2.1 x*strength i.1 x =
      H.cutoff i.2.1 x*zero i.1 x+(H.cutoff i.2.1 x*one i.1 x-H.cutoff i.2.1 x*zero i.1 x)*radial x) :
    let amp (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (v : Fin (m+1) → Eu n → ℝ) :=
      (carriedMainPacket T H L id).amplitude (receivingScale H (fun i x => terminalNamedAxis (L x) i) v)
    ∀ o x, amp L strength o x=amp base zero o x+(amp base one o x-amp base zero o x)*radial x := by
  intro amp o x
  cases o with
  | inr r =>
    rcases r with ⟨⟨i,h⟩,side⟩
    cases i with
    | inl i => simp [amp,MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,receivingScale]
    | inr i =>
      have val (F : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (u : Fin (m+1) → Eu n → ℝ) :
          (carriedMainPacket T H F id).receiverCoeff
            (receivingScale H (fun a x => terminalNamedAxis (F x) a) u) ((.inr i,h),side) x =
          (if h=0 ∧ side=false then -2*H.masterAmplitude*H.code i.1 i.2.2.1*H.cutoff i.2.1 x*u i.1 x else 0) :=
        receiver_signed_scalar T H F id u i h side x
      by_cases active : h=0 ∧ side=false
      · simp only [amp,MainPacket.amplitude,val,if_pos active]
        exact packet_scale_two_readings (-2*H.masterAmplitude*H.code i.1 i.2.2.1) (onSite i x)
      · simp only [amp,MainPacket.amplitude,val,if_neg active,sub_self,zero_mul,add_zero]
  | inl e =>
    have eqn : (carriedMainPacket T H L id).quadCoeff e x=(carriedMainPacket T H base id).quadCoeff e x := by
      rcases e with ⟨⟨⟨i,h⟩,⟨j,k⟩⟩,c⟩
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          exact (residual_pair_signed_gram T H L id ref i j h k c x).trans
            (residual_pair_signed_gram T H base id ref i j h k c x).symm
        | inr j =>
          exact (mixed_pair_invoices_zero T H L id i j h k c x).1.trans
            (mixed_pair_invoices_zero T H base id i j h k c x).1.symm
      | inr i =>
        cases j with
        | inr j =>
          exact (master_pair_signed_gram T H L id i j h k c x).trans
            (master_pair_signed_gram T H base id i j h k c x).symm
        | inl j =>
          exact (mixed_pair_invoices_zero T H L id j i k h c x).2.trans
            (mixed_pair_invoices_zero T H base id j i k h c x).2.symm
    have row : (carriedMainPacket T H L id).eventRow (.inl e)=(carriedMainPacket T H base id).eventRow (.inl e) := rfl
    simp only [amp,MainPacket.amplitude,row,eqn,sub_self,zero_mul,add_zero]
    by_cases hz : (carriedMainPacket T H base id).eventRow (.inl e)=0
    · simp only [if_pos hz]
    · simp only [if_neg hz]

/-- Each remainder is a fixed linear combination of the actual first
rows. The measuring branch retains its full inverse coupling and its
two distinct shifts. The diagonal branch has an independent bill. -/
theorem packet_funding_remainder_smooth (s : Funding Donor) (a b k shift step : Eu n → Cov)
    (U : Set (Eu n)) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hk : ContDiffOn ℝ ∞ k U) (hs : ContDiffOn ℝ ∞ shift U) (ht : ContDiffOn ℝ ∞ step U) :
    ContDiffOn ℝ ∞ (fun x => s.remainder (a x) (b x) (k x) (shift x) (step x)) U := by
  cases s with
  | unused => exact contDiffOn_const
  | diagonal t => exact ha.const_smul _
  | ordinary l j v w name => exact (((ha.const_smul w).add (hb.const_smul v)).sub (hs.const_smul _)).const_smul _
  | measuring t name => exact (((ht.const_smul (2:ℝ)).add (ha.const_smul _)).add (hk.const_smul (65:ℝ))).const_smul _

private theorem packet_plan_affine {Ev : Type*}
    (plan : CopyPlan Ev Donor Copy n) (u v k : Ev → Eu n → Cov)
    (a b c : Ev → Eu n → ℝ) (o : Ev) (x : Eu n) (r : ℝ)
    (amount : a o x = b o x + (c o x - b o x) * r) :
    plan.tangentCovector a u v k o x =
      plan.tangentCovector b u v k o x +
        r • (plan.tangentCovector c u v k o x - plan.tangentCovector b u v k o x) := by
  let shift (i : Copy) := (plan.scheme o i).remainder (u o x) (v o x) (k o x)
    (plan.shiftFirst o i x) (plan.stepFirst o i x)
  let factor := ∑ i : Copy, plan.partition o i x • shift i
  have lin (g : Ev → Eu n → ℝ) : plan.tangentCovector g u v k o x = g o x • factor := by
    unfold factor CopyPlan.tangentCovector
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (plan.partition o i x * g o x) • shift i = g o x • plan.partition o i x • shift i
    rw [smul_smul,mul_comm]
  rw [lin a, lin b, lin c, amount]
  exact packet_affine_smul _ _ _ factor

private theorem packet_readings_from_rows {Lab : Type*} {d : ℕ}
    (p q : MainPacket Reg Lab n d N) (hp : p.slow = q.slow) (hr : p.row = q.row)
    (plan : CopyPlan (MainPacket.Event Lab d) Donor Copy n)
    (v : Lab → Eu n → Cov) (a b c : Lab × Fin d → Eu n → ℝ)
    (o : MainPacket.Event Lab d) (x : Eu n) (r : ℝ)
    (amount : p.amplitude a o x = q.amplitude b o x +
       (q.amplitude c o x - q.amplitude b o x) * r) :
    p.paidCovector plan a v o x = q.paidCovector plan b v o x +
      r • (q.paidCovector plan c v o x - q.paidCovector plan b v o x) := by
  have phase : p.phase = q.phase := by
    funext i y
    exact congrArg₂ (fun (s : Eu n → (Reg → ℤ) →+ ℝ) (l : Lab → Reg → ℤ) => s y (l i)) hp hr
  have atom : p.atomFirst = q.atomFirst := by
    funext i y
    exact congrArg (fun f : Lab → Eu n → ℝ => fderiv ℝ (f i.1) y) phase
  have left : p.firstLeft v = q.firstLeft v := by
    funext e
    cases e with
    | inl z => exact congrFun atom z.1.1
    | inr _ => rfl
  have right : p.firstRight v = q.firstRight v := by
    funext e
    cases e with
    | inl z => exact congrFun atom z.1.2
    | inr _ => rfl
  have rows : p.eventRow = q.eventRow := by
    funext e
    cases e <;> simp only [MainPacket.eventRow,MainPacket.atomRow,hr]
  have angular : p.angularFirst = q.angularFirst := by
    funext e y
    unfold MainPacket.angularFirst
    have ev : p.eventPhase e = q.eventPhase e := by
      funext t
      simp only [MainPacket.eventPhase,hp,rows]
    rw [ev]
  unfold MainPacket.paidCovector
  rw [left, right, angular]
  exact packet_plan_affine plan (q.firstLeft v) (q.firstRight v) q.angularFirst
    (p.amplitude a) (q.amplitude b) (q.amplitude c) o x r amount

set_option maxHeartbeats 900000 in
/-- On the original site-coded recipe the zero and unit scalar samples
give the true tangent covector, even for zero-length diagonal funding
programs. All material firsts stay those of the original plan. -/
theorem packet_tangent_covector_two_readings
    (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plan : CopyPlan (MainPacket.Event (Label H) N) Donor Copy n) (v : Label H → Eu n → Cov)
    (ref : ∀ x, W x →ₗᵢ[ℝ] Y) (base L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (strength zero one : Fin (m+1) → Eu n → ℝ) (radial : Eu n → ℝ)
    (onSite : ∀ (i : MasterEntry H) x, H.cutoff i.2.1 x*strength i.1 x =
      H.cutoff i.2.1 x*zero i.1 x+(H.cutoff i.2.1 x*one i.1 x-H.cutoff i.2.1 x*zero i.1 x)*radial x) :
    let cov (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (u : Fin (m+1) → Eu n → ℝ) :=
      (carriedMainPacket T H L id).paidCovector plan (receivingScale H (fun i x => terminalNamedAxis (L x) i) u) v
    ∀ o x, cov L strength o x=cov base zero o x+radial x • (cov base one o x-cov base zero o x) := by
  intro cov o x
  let size (F : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) :=
    receivingScale H (fun i x => terminalNamedAxis (F x) i)
  exact packet_readings_from_rows (carriedMainPacket T H L id) (carriedMainPacket T H base id)
    rfl rfl plan v (size L strength) (size base zero) (size base one) o x (radial x)
    (packet_event_two_readings T H ref base L strength zero one radial onSite o x)

end TangentMaterial

section MaterialWidth

variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Vector-valued counterpart of the scalar pulse price. This applies
to the actual funded one-form just reconstructed, without choosing a
coordinate list of derivatives on the parameter space. -/
theorem native_affine_oneform_price (recipe : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Eu N) (valid : cols.Valid (n:=n) recipe F)
    (spare : ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ cols.spare)
    (weights : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.weight j))
    (weak : ∀ j, ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ (fun x => recipe.weight j x • cols.weak j x))
    (phase : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ recipe.pulsePhase)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U K : Set (Eu n)) (opened : IsOpen U) (compact : IsCompact K) (inside : K⊆U) (chart : U⊆e.target)
    (A B : Eu n → V) (ha : ContDiffOn ℝ ∞ A U) (hb : ContDiffOn ℝ ∞ B U) (J : ℕ) :
    ∃ R>0, ∀ (st : State M N), Carries (n:=n) F st → ∀ r : PacketWidth, (r:ℝ)≤1 →
      let inv := (e.symm : Eu n → M)
      let radial (x : Eu n) := ‖pulseK recipe cols st (inv x,(r:ℝ)⁻¹*recipe.pulsePhase (inv x))‖
      JetBudget J r U K (fun x => A x+radial x • (B x-A x)) R := by
  let inv := (e.symm : Eu n → M)
  let pulse (z : Eu n × ℝ) := ‖pulseK recipe cols (start F) (inv z.1,z.2)‖
  obtain ⟨ps,per⟩ := initial_invoice_radial_profile recipe cols F valid spare weights weak e he U chart
  let field (z : Eu n × ℝ) := A z.1+pulse z • (B z.1-A z.1)
  have fstMap : MapsTo (Prod.fst : Eu n × ℝ → Eu n) (U ×ˢ univ) U := fun _ h => h.1
  have smooth : ContDiffOn ℝ ∞ field (U ×ˢ univ) :=
    (ha.comp contDiff_fst.contDiffOn fstMap).add (ps.smul ((hb.sub ha).comp contDiff_fst.contDiffOn fstMap))
  have periodic (x : Eu n) : Periodic (fun t => field (x,t)) (2*Real.pi) := by
    intro t
    dsimp only [field]
    rw [show pulse (x,t+2*Real.pi)=pulse (x,t) from per x t]
  have phi : ContDiffOn ℝ ∞ (recipe.pulsePhase ∘ inv) U :=
    ((phase.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono chart
  obtain ⟨R,hR,bill⟩ := invoice_periodic_material_price field _ U K opened compact inside smooth periodic phi J
  refine ⟨R,hR,?_⟩
  intro st carry r small inv' radial
  have read : (fun x => A x+radial x • (B x-A x))=fun x => field (x,(r:ℝ)⁻¹*recipe.pulsePhase (inv x)) := by
    funext x
    dsimp only [field,pulse,radial,inv']
    rw [pulseK_carried_norm recipe cols F valid st carry] <;> rfl
  rw [read]
  exact ⟨(smooth.comp (contDiffOn_id.prodMk (contDiffOn_const.mul phi)) (fun _ h => ⟨h,mem_univ _⟩)).of_le (by simp),
    hR.le,bill r small⟩

end MaterialWidth

section TangentPrice

variable {n N d m k J : ℕ} {Reg Lab Donor Copy Ord Res Mode Site : Type*}
  [Fintype Reg] [Fintype Lab] [Fintype Donor] [Fintype Copy]
local notation "Cov" => StrongDual ℝ (Eu n)

theorem packet_event_phase_regular (p : MainPacket Reg Lab n d N) (U : Set (Eu n))
    (phase : ∀ i, ContDiffOn ℝ ∞ (p.phase i) U) : ∀ o, ContDiffOn ℝ ∞ (p.eventPhase o) U := by
  have slowMul (y : Eu n) (z : ℤ) (i : Lab) :
      p.slow y ((z : Reg → ℤ) * p.row i) = (z : ℝ) * p.slow y (p.row i) := by
    simpa only [zsmul_eq_mul] using
      (show p.slow y (z • p.row i) = z • p.slow y (p.row i) by rw [map_zsmul])
  rintro (⟨⟨⟨i,h⟩,⟨j,k⟩⟩,ch⟩|⟨⟨i,h⟩,side⟩)
  · let a : ℝ := TerminalFourierData.harmonicOrder h
    let b : ℝ := (rightChannelSign ch * TerminalFourierData.harmonicOrder k : ℤ)
    have eqn : p.eventPhase (.inl (((i,h),(j,k)),ch))=a • p.phase i+b • p.phase j := by
      funext y
      change p.slow y (![TerminalFourierData.harmonicOrder h • p.row i-TerminalFourierData.harmonicOrder k • p.row j,
        TerminalFourierData.harmonicOrder h • p.row i+TerminalFourierData.harmonicOrder k • p.row j,
        TerminalFourierData.harmonicOrder h • p.row i-TerminalFourierData.harmonicOrder k • p.row j,
        TerminalFourierData.harmonicOrder h • p.row i+TerminalFourierData.harmonicOrder k • p.row j] ch)=_
      fin_cases ch <;> simp [MainPacket.phase,a,b,rightChannelSign,Pi.smul_apply,zsmul_eq_mul,sub_eq_add_neg,slowMul]
    rw [eqn]
    exact ((phase i).const_smul a).add ((phase j).const_smul b)
  · have eqn : p.eventPhase (.inr ((i,h),side))=(TerminalFourierData.harmonicOrder h : ℝ) • p.phase i := by
      funext x
      change p.slow x (TerminalFourierData.harmonicOrder h • p.row i)=_
      rw [map_zsmul]
      simp only [MainPacket.phase,zsmul_eq_mul,Pi.smul_apply,smul_eq_mul]
    rw [eqn]
    change ContDiffOn ℝ ∞ (fun y => (TerminalFourierData.harmonicOrder h : ℝ) • p.phase i y) U
    exact (phase i).const_smul (TerminalFourierData.harmonicOrder h : ℝ)

theorem packet_paidCovector_regular (p : MainPacket Reg Lab n d N)
    (plan : CopyPlan (MainPacket.Event Lab d) Donor Copy n) (size : Lab × Fin d → Eu n → ℝ)
    (recv : Lab → Eu n → Cov) (U : Set (Eu n)) (opened : IsOpen U)
    (charge : ∀ o, ContDiffOn ℝ ∞ (p.amplitude size o) U)
    (piece : ∀ o c, ContDiffOn ℝ ∞ (plan.partition o c) U)
    (phase : ∀ i, ContDiffOn ℝ ∞ (p.phase i) U)
    (angular : ∀ o, ContDiffOn ℝ ∞ (p.eventPhase o) U)
    (received : ∀ i, ContDiffOn ℝ ∞ (recv i) U)
    (shift : ∀ o c, ContDiffOn ℝ ∞ (plan.shiftFirst o c) U)
    (step : ∀ o c, ContDiffOn ℝ ∞ (plan.stepFirst o c) U) :
    ∀ o, ContDiffOn ℝ ∞ (p.paidCovector plan size recv o) U := by
  have first (o : MainPacket.Event Lab d) :
      ContDiffOn ℝ ∞ (p.firstLeft recv o) U ∧ ContDiffOn ℝ ∞ (p.firstRight recv o) U := by
    cases o with
    | inl e => exact ⟨(phase e.1.1.1).fderiv_of_isOpen (m:=∞) opened (by simp),
        (phase e.1.2.1).fderiv_of_isOpen (m:=∞) opened (by simp)⟩
    | inr e => exact ⟨received e.1.1,received e.1.1⟩
  intro o
  apply ContDiffOn.sum
  intro c _
  exact ((piece o c).mul (charge o)).smul
    (packet_funding_remainder_smooth (plan.scheme o c) _ _ _ _ _ U (first o).1 (first o).2
      ((angular o).fderiv_of_isOpen (m:=∞) opened (by simp)) (shift o c) (step o c))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Original copy remainder and uniform pulse derivative prices on the
source buffer. The frozen scalar samples are required only for the
cutoff times the individual ordinary or pulse size. They follow from
the support identity on the same paid native menu. -/
theorem native_tangent_covector_prices
    (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plan : CopyPlan (MainPacket.Event (Label H) N) Donor Copy n) (v : Label H → Eu n → Cov)
    (ref : ∀ x, W x →ₗᵢ[ℝ] Y) (base : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (zero one : Fin (m+1) → Eu n → ℝ)
    (recipe : Recipe M m k) (cols : InitialColumns M N m k) (F : M → Eu N) (valid : cols.Valid (n:=n) recipe F)
    (spare : ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ cols.spare)
    (weights : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.weight j))
    (weak : ∀ j, ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ (fun x => recipe.weight j x • cols.weak j x))
    (pulse : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ recipe.pulsePhase)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U K : Set (Eu n)) (opened : IsOpen U) (compact : IsCompact K) (inside : K⊆U) (chart : U⊆e.target)
    (reg : ∀ i h tag, ContDiffOn ℝ ∞ (weakInvoiceAtom T H ref i h tag) U)
    (cut : ∀ i : MasterEntry H, ContDiffOn ℝ ∞ (H.cutoff i.2.1) U)
    (c0 : ∀ i : MasterEntry H, ContDiffOn ℝ ∞ (fun x => H.cutoff i.2.1 x*zero i.1 x) U)
    (c1 : ∀ i : MasterEntry H, ContDiffOn ℝ ∞ (fun x => H.cutoff i.2.1 x*one i.1 x) U)
    (part : ∀ o c, ContDiffOn ℝ ∞ (plan.partition o c) U)
    (shift : ∀ o c, ContDiffOn ℝ ∞ (plan.shiftFirst o c) U)
    (step : ∀ o c, ContDiffOn ℝ ∞ (plan.stepFirst o c) U)
    (recv : ∀ i, ContDiffOn ℝ ∞ (v i) U) (J : ℕ) :
    let p := carriedMainPacket T H base id
    (∀ i, ContDiffOn ℝ ∞ (p.phase i) U) →
    ∃ R : MainPacket.Event (Label H) N → ℝ, (∀ o, 0<R o) ∧
      ∀ (st : State M N), Carries (n:=n) F st → ∀ r : PacketWidth, (r:ℝ)≤1 →
      let inv := (e.symm : Eu n → M)
      let radial (x : Eu n) := ‖pulseK recipe cols st (inv x,(r:ℝ)⁻¹*recipe.pulsePhase (inv x))‖
      ∀ (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (strength : Fin (m+1) → Eu n → ℝ),
        (∀ (i : MasterEntry H) x, H.cutoff i.2.1 x*strength i.1 x=H.cutoff i.2.1 x*zero i.1 x+
          (H.cutoff i.2.1 x*one i.1 x-H.cutoff i.2.1 x*zero i.1 x)*radial x) →
        let actual := carriedMainPacket T H L id
        let size := receivingScale H (fun i x => terminalNamedAxis (L x) i) strength
        ∀ o, JetBudget (J+1) r U K (actual.paidCovector plan size v o) (R o) := by
  intro p phase
  have angular := packet_event_phase_regular p U phase
  let size (u : Fin (m+1) → Eu n → ℝ) := receivingScale H (fun i x => terminalNamedAxis (base x) i) u
  have sm0 := amplitude_smooth_from_material T H base id ref zero U reg cut c0
  have sm1 := amplitude_smooth_from_material T H base id ref one U reg cut c1
  have zeroJet := packet_paidCovector_regular p plan (size zero) v U opened sm0 part phase angular recv shift step
  have oneJet := packet_paidCovector_regular p plan (size one) v U opened sm1 part phase angular recv shift step
  have buy (o : MainPacket.Event (Label H) N) := native_affine_oneform_price recipe cols F valid spare weights weak pulse
    e he U K opened compact inside chart (p.paidCovector plan (size zero) v o) (p.paidCovector plan (size one) v o)
    (zeroJet o) (oneJet o) (J+1)
  choose R pos bound using buy
  refine ⟨R,pos,?_⟩
  intro st carry r small inv radial L strength band actual actualSize o
  let sample₀ := p.paidCovector plan (size zero) v o
  let sample₁ := p.paidCovector plan (size one) v o
  refine packet_price_congr (f := actual.paidCovector plan actualSize v o)
    (g := fun x => sample₀ x + radial x • (sample₁ x - sample₀ x))
    opened inside ?_ (bound o st carry r small)
  intro x _
  exact packet_tangent_covector_two_readings T H plan v ref base L strength zero one radial band o x

/-- Signed half-slot used by the genuine tangent packet. The norm
belongs to a fixed coordinate map selected by the event sign. -/
def tangentHalfSlot (sine : Bool) : Cov →L[ℝ] Slots n :=
  let sharp := (InnerProductSpace.toDual ℝ (Eu n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  if sine then (-(2:ℝ)⁻¹) • (packetSlotInsertion false 0).comp sharp
  else ((2:ℝ)⁻¹) • (packetSlotInsertion true 0).comp sharp

theorem tangentHalfSlot_reads (p : MainPacket Reg Lab n d N)
    (plan : CopyPlan (MainPacket.Event Lab d) Donor Copy n) (size : Lab × Fin d → Eu n → ℝ)
    (v : Lab → Eu n → Cov) (lift : Eu n → Eu n →L[ℝ] Eu N) (o : MainPacket.Event Lab d) (x : Eu n) :
    (p.tangent plan size v lift).accel o x=tangentHalfSlot (MainPacket.eventSine o) (p.paidCovector plan size v o x) := by
  cases h : MainPacket.eventSine o <;> apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [MainPacket.tangent,h,tangentHalfSlot,packetSlotInsertion]

/-- Actual tangent source data in the terminal metric producer.
The lift reads the original chart differential's Gram inverse. The
remaining per-event price is the one-form uniformly priced above. -/
def nativeTangentPrices (r : PacketWidth) (R : MainPacket.Event Lab d → ℝ) (L : ℝ) :
    PacketPrices (MainPacket.Event Lab d) where
  mask := fun _ => 1
  transport := fun _ => L
  accel := fun o => ‖tangentHalfSlot (n:=n) (MainPacket.eventSine o)‖*R o
  rMask := fun _ => r
  rTransport := fun _ => r
  rAccel := fun _ => r

set_option maxHeartbeats 900000 in
private theorem tangent_packet_price_of_lift (w : Window Reg Lab Donor Copy n d N)
    (r : PacketWidth) (R : MainPacket.Event Lab d → ℝ) (L : ℝ) (U : Set (Eu n))
    (opened : IsOpen U) (obs : w.point '' w.observations ⊆ U)
    (ratio : (w.scale:ℝ)/(r:ℝ)≤w.t)
    (lift : Eu n → Eu n →L[ℝ] Eu N)
    (hlift : JetBudget (J+1) r U (w.point '' w.observations) lift L)
    (cov : ∀ o, JetBudget (J+1) r U (w.point '' w.observations)
      (w.main.paidCovector w.plan w.receiverSize w.receiverFirst o) (R o)) :
    (nativeTangentPrices (n:=n) r R L).Valid
      (w.main.tangent w.plan w.receiverSize w.receiverFirst lift)
      J U w.observations w.center w.scale w.t := by
  refine ⟨fun _ => ⟨ratio,ratio,ratio⟩,?_,fun _ => hlift,?_⟩
  · intro o
    change JetBudget (J+1) r U (w.point '' w.observations) (fun _ : Eu n => (1 : ℝ)) 1
    refine ⟨contDiffOn_const,zero_le_one,?_⟩
    intro j _ x _
    cases j with
    | zero => simp
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  · intro o
    let A := tangentHalfSlot (n:=n) (MainPacket.eventSine o)
    let ξ := w.main.paidCovector w.plan w.receiverSize w.receiverFirst o
    have eq : (w.main.tangent w.plan w.receiverSize w.receiverFirst lift).accel o = A ∘ ξ :=
      funext (tangentHalfSlot_reads w.main w.plan w.receiverSize w.receiverFirst lift o)
    change JetBudget (J+1) r U (w.point '' w.observations)
      ((w.main.tangent w.plan w.receiverSize w.receiverFirst lift).accel o) (‖A‖ * R o)
    rw [eq]
    exact packet_linear_price (J := J+1) (r := r) (f := ξ) opened obs A (cov o)

set_option maxHeartbeats 900000 in
theorem nativeTangentPrices_valid
    (w : Window Reg Lab Donor Copy n d N) (st : State M N) (loc : State (Eu n) N)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (opened : IsOpen U) (inside : U⊆e.target) (read : st.InChart loc e U)
    (reg : ContDiffOn ℝ ∞ loc.F U) (nativeOpen : IsOpen w.domain) (observed : w.observations⊆w.domain)
    (points : MapsTo w.point w.domain U) (r : PacketWidth) (small : (w.scale:ℝ)≤r)
    (ratio : (w.scale:ℝ)/(r:ℝ)≤w.t) (B a C : ℝ) (ha : 0<a) (hC : 0≤C)
    (gap : ∀ x∈U, fderiv ℝ loc.F x∈firstJets B a)
    (paid : WeightedJetBound (J+2) r U (fderiv ℝ loc.F) C) (R : MainPacket.Event Lab d → ℝ)
    (cov : ∀ o, JetBudget (J+1) r U (w.point '' w.observations)
      (w.main.paidCovector w.plan w.receiverSize w.receiverFirst o) (R o)) :
    let L := 2^(J+1)*C*GlobalEmbedding.Continuation.slowInverseMajorant (a^2)⁻¹ (2 ^ (J+1) * (C : ℝ) ^ 2) (J+1)
    let physical := st.F ∘ (e.symm : Eu n → M)
    let v := withNativeTangentLift {w with old:=nativePosition physical w.center w.scale,oldPrice:=C, tangentPrices:=nativeTangentPrices (n:=n) r R L}
    v.tangentPrices.Valid v.tangent J U v.observations v.center v.scale v.t := by
  intro L physical v
  change (nativeTangentPrices (n:=n) r R L).Valid
    (w.main.tangent w.plan w.receiverSize w.receiverFirst v.lift)
    J U w.observations w.center w.scale w.t
  have obs : w.point '' w.observations⊆U := by rintro x ⟨y,hy,rfl⟩; exact points (observed hy)
  have idn := (native_window_old_prices (J:=J) w st loc e he U opened inside read reg nativeOpen observed points
    r small C hC paid).2.2
  have der : WeightedJetBound (J+1) r U (fderiv ℝ loc.F) C :=
    ⟨paid.1,fun j hj x hx => paid.2 j (Nat.le.step hj) x hx⟩
  have actual := actual_lift_material_price (J:=J+1) loc.F U opened reg B a C ha hC gap r der
  have lift : JetBudget (J+1) r U (w.point '' w.observations) v.lift L :=
    packet_price_congr (f := v.lift) (g := fun x => freeGramRightInverse (fderiv ℝ loc.F x))
      opened obs (fun x hx => idn x hx)
      ⟨actual.1.of_le (by simp),actual.2.1,fun j hj x hx => actual.2.2 j hj x (obs hx)⟩
  exact tangent_packet_price_of_lift (J:=J) w r R L U opened obs ratio v.lift lift cov

end TangentPrice

section FundedSource

open Coefficients Coefficients.FlagStarRows Coefficients.Continuation Coefficients.NativeStress
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters Coefficients.DirectedMasterFunding
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline Incidence.ActualCopies
open Installation.ElectedHarmonics Stress
open scoped AtlasParameterInstances

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Ord : Type*} {Nmin : Fin 2 → ℕ}
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

/-- The private shifts and steps belong to the original physical banks.
Coincident old lines, mixed pairs and diagonal primary pairs read zero.
The two directed orientations of a private triple read its one common
donor. The fifth receiver invoice reads the original private step. -/
theorem native_invoice_firsts_regular (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (H : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (ε : ℝ) (ψ : Group → Fin 2 → M → ℝ) (e : OpenPartialHomeomorph M (Eu n))
    (he : e∈IsManifold.maximalAtlas (IM n) ∞ M) (U : Set (Eu n)) (opened : IsOpen U) (inside : U⊆e.target) :
    let inv := (e.symm : Eu n → M)
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε ψ H
    ∀ o c, ContDiffOn ℝ ∞ (plan.shiftFirst o c) U ∧ ContDiffOn ℝ ∞ (plan.stepFirst o c) U := by
  intro inv plan o c
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
  have hg (i : PhysicalVertices n (Fin «D».ordinaryCount)) : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (G i) :=
    linearMaterialPotential_smooth _ _ (fun j => smooth (.inl j))
  have df (g : M → ℝ) (h : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ g) :
      ContDiffOn ℝ ∞ (fderiv ℝ (g ∘ inv)) U :=
    (((h.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono inside).fderiv_of_isOpen
      (m:=∞) opened (by simp)
  cases o with
  | inr o =>
    rcases o with ⟨⟨a,i⟩,sign⟩
    cases a with
    | inl a => exact ⟨contDiffOn_const,contDiffOn_const⟩
    | inr a =>
      refine ⟨contDiffOn_const,df (invoicePrivate «D» G a c 1) ?_⟩
      exact linearMaterialPotential_smooth _ _ (fun j => hg (.inr ((invoiceCopyGroup «D» a).1,j)))
  | inl o =>
    rcases o with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        refine ⟨?_,contDiffOn_const⟩
        change ContDiffOn ℝ ∞ (residualShift «D» G inv i.val j.val) U
        by_cases eqn : i.val=j.val
        · have hzero : residualShift «D» G inv i.val j.val = (fun _ : Eu n => (0 : StrongDual ℝ (Eu n))) := by
            funext x
            simp only [residualShift,dif_pos eqn]
          rw [hzero]
          exact contDiffOn_const
        · let pair : DistinctOldPair (OldLine n) := ⟨(i.val,j.val),eqn⟩
          let vertex : PhysicalVertices n (Fin «D».ordinaryCount) :=
            .inl (.inr (.inl (retainedPairPoint (oldRetainedLines n pos) pair)))
          have hshift : residualShift «D» G inv i.val j.val = fderiv ℝ (G vertex ∘ inv) := by
            funext x
            simp only [residualShift,dif_neg eqn,vertex,pair]
          rw [hshift]
          exact df (G vertex) (hg vertex)
      | inr j => exact ⟨contDiffOn_const,contDiffOn_const⟩
    | inr a =>
      cases b with
      | inl j => exact ⟨contDiffOn_const,contDiffOn_const⟩
      | inr b =>
        refine ⟨?_,contDiffOn_const⟩
        let bank := a.2.2.1.val.1
        let i := invoicePrimary «D» a
        let j := invoicePrimary «D» b
        have priv (t : Triples n) : ContDiffOn ℝ ∞ (registeredPrivate «D» G inv bank t) U :=
          df _ (linearMaterialPotential_smooth _ _ (fun k => hg (.inr (bank,k))))
        change ContDiffOn ℝ ∞ (fun x => primaryPairShift bank i j c (fun s t => registeredPrivate «D» G inv s t x)) U
        by_cases lt : i < j
        · simpa only [primaryPairShift,dif_pos lt] using priv (⟨(i,j),lt⟩,c)
        by_cases gt : j < i
        · simpa only [primaryPairShift,dif_neg lt,dif_pos gt] using priv (⟨(j,i),gt⟩,c)
        simp only [primaryPairShift,dif_neg lt,dif_neg gt]
        exact contDiffOn_const

/-- The material phase of every actually funded label is the elected
old scalar or the public bank scalar of the original raw field. -/
theorem native_registered_phase_regular {W : EuclideanSpace ℝ (Fin n) → Type*}
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) W)
    (H : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu («D».beforePulse+1) × W x) →ₗᵢ[ℝ] Eu N)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (inside : U⊆e.target) :
    let inv := (e.symm : Eu n → M)
    let F := registeredTerminalFourier «D» T z raw inv
    ∀ i, ContDiffOn ℝ ∞ ((carriedMainPacket F H L id).phase i) U := by
  intro inv F i
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j))
  have hg (i : PhysicalVertices n (Fin «D».ordinaryCount)) : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (G i) :=
    linearMaterialPotential_smooth _ _ (fun j => smooth (.inl j))
  have pull (g : M → ℝ) (reg : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ g) : ContDiffOn ℝ ∞ (g ∘ inv) U :=
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono inside
  have read : (carriedMainPacket F H L id).phase i=F.read (baseRow F H i) := by
    rw [carriedMainPacket_phase]
    funext x
    change F.read (baseRow F H i) x/1=_
    rw [div_one]
  rw [read]
  cases i with
  | inl j =>
    change ContDiffOn ℝ ∞ (F.read (F.residualRow j.val)) U
    rw [registeredTerminalFourier_old «D» T z raw inv j.val]
    exact pull _ (hg _)
  | inr j =>
    let bank := j.2.2.1.val.1
    let label := (j.2.2.1.val.2,j.2.2.2)
    change ContDiffOn ℝ ∞ (F.read (F.masterRow (⟨bank,label.1⟩,label.2))) U
    rw [registeredTerminalFourier_public «D» T z raw inv bank label]
    exact pull _ (linearMaterialPotential_smooth _ _ (fun k => hg (.inr (bank,k))))

end FundedSource

#print axioms packetDyad_apply
#print axioms packetDyad_norm
#print axioms packetSplit_range
#print axioms packetWeakProjection_from_normal
#print axioms exists_native_normal_projection_price
#print axioms realizedPacket_material_readings
#print axioms native_named_inventory_price
#print axioms native_main_transport_price
#print axioms fixed_packet_field_prices
#print axioms packetSlot_reconstruct
#print axioms packet_slot_budget
#print axioms native_main_acceleration_price
#print axioms nativeMainPrices_valid
#print axioms packet_event_two_readings
#print axioms packet_funding_remainder_smooth
#print axioms packet_tangent_covector_two_readings
#print axioms native_affine_oneform_price
#print axioms packet_event_phase_regular
#print axioms packet_paidCovector_regular
#print axioms native_tangent_covector_prices
#print axioms tangentHalfSlot_reads
#print axioms nativeTangentPrices_valid
#print axioms native_invoice_firsts_regular
#print axioms native_registered_phase_regular

end CriticalEmbedding.Endpoint
