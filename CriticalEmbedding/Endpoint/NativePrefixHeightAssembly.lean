import CriticalEmbedding.Endpoint.NativeFinalMaterialAssembly

/-!
# One height reserve for the ordinary, pulse and terminal maps

The finite history estimate uses the real ordinary and pulse positions.
Its price precedes the initial horizontal graph and the stage widths.
The scalar amplitudes and weights, whose derivatives can depend on the
elected recipe, only restrict the initial width. They do not increase
the price quoted before the common amplitude is selected.
-/

noncomputable section
namespace CriticalEmbedding.Endpoint

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

open Function Set Filter Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open Installation Installation.FiniteInstallationFamily Installation.FirstJetClass
open Installation.PulseStageMetricBudget Installation.NativeCircleJets
open Installation.TerminalMetricBudget Installation.DonorGramJets
open Convergence Convergence.Smoothing
open scoped Classical ContDiff InnerProductSpace Topology BigOperators NNReal Bundle Manifold

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance 2200] finiteInstallationRiemannianTangentNorm
private abbrev PrefixScale := {r : ℝ // 0<r}

section CompactScalarInputs

variable {n m k : ℕ} {M Patch : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold (IM n) ∞ M] [Finite Patch]

/-- The shrinking width buys the physical first derivative without
changing the zeroth-order ceiling. The smoothness and the values
are on the original open and compact material buffers. -/
theorem prefix_scalar_radius {I : Type*} [Finite I] (K U : I → Set (Eu n))
    (compact : ∀ i, IsCompact (K i)) (opened : ∀ i, IsOpen (U i)) (inside : ∀ i, K i⊆U i)
    (v : I → Eu n → ℝ) (smooth : ∀ i, ContDiffOn ℝ ∞ (v i) (U i)) (R : ℝ) (one : 1≤R)
    (value : ∀ i z, z∈K i → |v i z|≤R) :
    ∃ δ>0, δ≤1 ∧ ∀ r : PrefixScale, (r:ℝ)≤δ → ∀ i, WeightedJetBound 1 r (K i) (v i) R := by
  classical
  letI := Fintype.ofFinite I
  choose B nn priced using fun i => GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    (compact i) (opened i) (inside i) (v i) (smooth i)
  let cost := 1+∑ i, B i 1
  have sumNN : 0≤∑ i,B i 1 := Finset.sum_nonneg fun i _ => nn i 1
  have floor : 1≤cost := le_add_of_nonneg_right sumNN
  have pos : 0<cost := zero_lt_one.trans_le floor
  refine ⟨cost⁻¹,inv_pos.mpr pos,(inv_le_one₀ pos).mpr floor,?_⟩
  intro r small i
  refine ⟨zero_le_one.trans one,?_⟩
  intro j hj z hz
  have oneCase : j=0 ∨ j=1 := by omega
  rcases oneCase with rfl|rfl
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using value i z hz
  · have bound : ‖iteratedFDeriv ℝ 1 (v i) z‖≤cost :=
      (priced i 1 z hz).trans ((Finset.single_le_sum (fun j _ => nn j 1) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one))
    simpa only [pow_one] using (mul_le_mul small bound (norm_nonneg _) (inv_pos.mpr pos).le).trans
      ((inv_mul_cancel₀ pos.ne').le.trans one)

private theorem restrictScalar {r : PrefixScale} {U V : Set (Eu n)} {v : Eu n → ℝ} {R : ℝ}
    (h : WeightedJetBound 1 r U v R) (inside : V⊆U) : WeightedJetBound 1 r V v R :=
  ⟨h.1,fun j hj x hx => h.2 j hj x (inside hx)⟩

/-- The scalar first-jet input in the native prefix estimate is paid
for the entire finite atlas and all three original banks at once.
No norm bound for an unweighted weak direction is used. -/
theorem prefix_recipe_scalar_radius
    (recipe : Recipe M m k) (e : Patch → OpenPartialHomeomorph M (Eu n))
    (K U : Patch → Set (Eu n)) (compact : ∀ i, IsCompact (K i)) (opened : ∀ i, IsOpen (U i))
    (inside : ∀ i, K i⊆U i) (R : ℝ) (one : 1≤R)
    (amp : ∀ l j, ContDiffOn ℝ ∞ ((recipe.inChart (e l)).amplitude j) (U l))
    (weight : ∀ l j, ContDiffOn ℝ ∞ ((recipe.inChart (e l)).weight j) (U l))
    (pulse : ∀ x, recipe.pulseAmplitude x=1)
    (bounded : ∀ l j z, z∈K l → |(recipe.inChart (e l)).amplitude j z|≤R)
    (weak : ∀ j x, |recipe.weight j x|≤1) :
    ∃ δ>0, δ≤1 ∧ ∀ r : PrefixScale, (r:ℝ)≤δ →
      ∀ l, ∀ O⊆K l,
        let data := recipe.inChart (e l)
        (∀ j, ContDiffOn ℝ ∞ (data.amplitude j) O ∧ WeightedJetBound 1 r O (data.amplitude j) R) ∧
        (∀ j, ContDiffOn ℝ ∞ (data.weight j) O ∧ WeightedJetBound 1 r O (data.weight j) R) ∧
        ContDiffOn ℝ ∞ data.pulseAmplitude O ∧ WeightedJetBound 1 r O data.pulseAmplitude R := by
  let I := Patch × (Fin m ⊕ Fin k ⊕ Unit)
  let v (i : I) : Eu n → ℝ := Sum.elim (recipe.inChart (e i.1)).amplitude
    (Sum.elim (recipe.inChart (e i.1)).weight (fun _ => (recipe.inChart (e i.1)).pulseAmplitude)) i.2
  have constant (l : Patch) : (recipe.inChart (e l)).pulseAmplitude=fun _ => (1:ℝ) :=
    funext fun z => pulse ((e l).symm z)
  have smooth (i : I) : ContDiffOn ℝ ∞ (v i) (U i.1) := by
    rcases i with ⟨l,j|j|j⟩
    · exact amp l j
    · exact weight l j
    · change ContDiffOn ℝ ∞ ((recipe.inChart (e l)).pulseAmplitude) (U l)
      rw [constant]
      exact contDiffOn_const
  have value (i : I) (z : Eu n) (hx : z∈K i.1) : |v i z|≤R := by
    rcases i with ⟨l,j|j|j⟩
    · exact bounded l j z hx
    · exact (weak j ((e l).symm z)).trans one
    · change |(recipe.inChart (e l)).pulseAmplitude z|≤R
      simpa only [constant,abs_one] using one
  obtain ⟨δ,pos,small,pay⟩ := prefix_scalar_radius (fun i : I => K i.1) (fun i => U i.1)
    (fun i => compact i.1) (fun i => opened i.1) (fun i => inside i.1) v smooth R one value
  refine ⟨δ,pos,small,?_⟩
  intro r thin l O sub data
  have read (j : Fin m ⊕ Fin k ⊕ Unit) : ContDiffOn ℝ ∞ (v (l,j)) O ∧
      WeightedJetBound 1 r O (v (l,j)) R :=
    ⟨(smooth (l,j)).mono (sub.trans (inside l)),restrictScalar (pay r thin (l,j)) sub⟩
  exact ⟨fun j => read (.inl j),fun j => read (.inr (.inl j)),read (.inr (.inr ()))⟩

end CompactScalarInputs

section History

variable {n N m k : ℕ} {M Patch : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold (IM n) ∞ M] [Finite Patch]

/-- The observation body of the last native pulse is contained in
every earlier material chart for this same finite run. -/
theorem prefix_material_patch_subset (domain : ℕ → Set (Eu n))
    (K : Fin m → Set (Eu n)) (fit : ∀ i, K i⊆domain i.val)
    (next : ∀ i, domain (i.val+1)⊆K i) (patch : Set (Eu n)) (last : patch⊆domain m) :
    ∀ j≤m, patch⊆domain j := by
  have nested (j a : ℕ) (ja : j≤a) (am : a≤m) : domain a⊆domain j := by
    induction a with
    | zero =>
      have eq : j=0 := Nat.eq_zero_of_le_zero ja
      subst j
      exact Subset.rfl
    | succ a ih =>
      rcases eq_or_lt_of_le ja with eq|lt
      · subst j
        exact Subset.rfl
      · let i : Fin m := ⟨a,by omega⟩
        exact ((next i).trans (fit i)).trans (ih (by omega) (by omega))
  exact fun j hj => last.trans (nested j m hj le_rfl)

/-- Read the exported preterminal history of the reference-first H2
family. The zeroth ordinary prefix gives the initial chart floor.
Actual InChart agreements on the nested stages give the window maps
for every ordinary update and for the last pulse. -/
theorem native_prefix_history_price
    (φ : Patch → Fin m → Eu n → ℝ) (ψ : Patch → Eu n → ℝ)
    (e : Patch → OpenPartialHomeomorph M (Eu n)) (domain : Patch → ℕ → Set (Eu n))
    (K : Patch → Fin m → Set (Eu n)) (opened : ∀ l j, IsOpen (domain l j))
    (compact : ∀ l i, IsCompact (K l i)) (fit : ∀ l i, K l i⊆domain l i.val)
    (next : ∀ l i, domain l (i.val+1)⊆K l i) (reg : ∀ l i, ContDiffOn ℝ ∞ (φ l i) (domain l 0))
    (Kp : Patch → Set (Eu n)) (pulseCompact : ∀ l, IsCompact (Kp l))
    (pulseFit : ∀ l, Kp l⊆domain l m) (pulseReg : ∀ l, ContDiffOn ℝ ∞ (ψ l) (domain l m))
    (patch : Patch → Set (Eu n)) (openP : ∀ l, IsOpen (patch l)) (see : ∀ l, patch l⊆Kp l)
    (cover : ∀ x : M, ∃ l, ∃ z∈patch l, (e l).symm z=x)
    (B a R P : ℝ) (ha : 0<a) (one : 1≤R) (hP : 0≤P) :
    ∃ Kpre>0, ∀ (J : ℕ) (A ε : ℝ), 0<A → A≤1 →
      ∀ (recipe : Recipe M m k) (bank : InitialColumns M N m k) (F : M → Eu N),
        (∀ l,(recipe.inChart (e l)).phase=φ l) → (∀ l,(recipe.inChart (e l)).pulsePhase=ψ l) →
        ∀ (r₀ : PrefixScale) (r : Fin m → PrefixScale) (rp : PrefixScale), (r₀:ℝ)≤1 →
        (∀ i,(r i:ℝ)≤previousWidth r₀ r i.val) → (rp:ℝ)≤previousWidth r₀ r m →
        let L := A/(r₀:ℝ)
        let actual := realize (n:=n) recipe bank F r (fun j => L*(r j:ℝ)) rp (L*(rp:ℝ))
        (∀ l,
          let datum := recipe.inChart (e l)
          let cols := bank.inChart (e l)
          let f := F ∘ ((e l).symm : Eu n → M)
          let extra := fun (j : Fin k) x => datum.weight j x • cols.weak j x
          let localState := realize (n:=n) datum cols f r (fun j => L*(r j:ℝ)) rp (L*(rp:ℝ))
          (∀ i, ContDiffOn ℝ ∞ (datum.amplitude i) (domain l 0) ∧
            WeightedJetBound 1 r₀ (domain l 0) (datum.amplitude i) R) ∧
          (∀ i, ContDiffOn ℝ ∞ (datum.weight i) (domain l 0) ∧
            WeightedJetBound 1 r₀ (domain l 0) (datum.weight i) R) ∧
          ContDiffOn ℝ ∞ datum.pulseAmplitude (domain l 0) ∧ WeightedJetBound 1 r₀ (domain l 0) datum.pulseAmplitude R ∧
          (∀ j≤m, OrdinaryPrefixBound J j datum cols extra f (domain l) r₀ r L B a ε P) ∧
          (∀ j≤m,(actual j).InChart (localState j) (e l) (domain l j)) ∧
          (actual (m+1)).InChart (localState (m+1)) (e l) (patch l)) →
        (∀ l z, z∈patch l → ∀ v : Eu n, a*‖v‖≤‖fderiv ℝ (F ∘ ((e l).symm : Eu n → M)) z v‖) ∧
        ∀ j, (∀ x, ‖(actual j).F x-F x‖≤Kpre*A*(r₀:ℝ)) ∧ ∀ l z, z∈patch l →
          ‖fderiv ℝ ((actual j).F ∘ ((e l).symm : Eu n → M)) z -
            fderiv ℝ (F ∘ ((e l).symm : Eu n → M)) z‖≤Kpre*A := by
  obtain ⟨Kpre,pos,use⟩ := exists_finite_history_c1_closeness (dv:=N) (k:=k) φ ψ e domain K
    opened compact fit next reg Kp pulseCompact pulseFit pulseReg patch openP see cover B a R P ha (zero_le_one.trans one) hP
  refine ⟨Kpre,pos,?_⟩
  intro J A ε hA small recipe bank F main pulse r₀ r rp short widths finalWidth L actual certified
  have subset (l : Patch) := prefix_material_patch_subset (domain l) (K l) (fit l) (next l) (patch l)
    ((see l).trans (pulseFit l))
  have price := use J A ε hA small recipe main pulse bank F r₀ r rp short widths finalWidth
  constructor
  · intro l z hz v
    obtain ⟨_,_,_,_,history,_,_⟩ := certified l
    exact ((history 0 (Nat.zero_le m)).first z (subset l 0 (Nat.zero_le m) hz)).2 v
  · apply price
    intro l
    obtain ⟨amp,wgt,pulseReg,pulseBound,history,reads,last⟩ := certified l
    refine ⟨amp,wgt,pulseReg,pulseBound,history,?_⟩
    intro j hj
    by_cases early : j≤m
    · exact ((reads j early).map_eq).mono (subset l j early)
    · have time : j=m+1 := by omega
      subst j
      exact last.map_eq

end History

section HeightReserve

variable {n : ℕ} {M Idx : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]

/-- The exact H2 comparison with the reference debit pays the initial
half-metric bound. The initial datum is the graph of the same horizontal
map picked for that debit. -/
theorem native_initial_half_of_reference_debit
    (hn : 7≤n) (g g' : Reference.Draft.Metric n M) (u : M → Eu (2*n-1)) (b : M → Eu (2*n+1))
    (δ Dmax A η₀ : ℝ) (H : Phase1.CovariantTwoTensorField n M)
    (base : ∀ x z v, g'.inner x z v=g.inner x z v-δ^2*inducedMetric (I:=IM n) b x z v)
    (small : Dmax*A^2+η₀≤1/2) (bound : ∀ x v, |H x v v|≤Dmax*A^2*g'.inner x v v)
    (strict : ∀ x v, v≠0 → 0<originalResidual g (initialCriticalGraph hn δ u b) x v v-H x v v ∧
      originalResidual g (initialCriticalGraph hn δ u b) x v v-H x v v<η₀*g'.inner x v v) :
    ∀ x v, |originalResidual g (initialCriticalGraph hn δ u b) x v v|≤(1/2:ℝ)*g.inner x v v := by
  apply NativeEllipticity.original_residual_half_bound_of_debit g g' _ H (Dmax*A^2) η₀ small _ bound strict
  intro x v
  rw [base]
  apply sub_le_self
  apply mul_nonneg (sq_nonneg δ)
  simp only [inducedMetric_apply,innerₗ_apply_apply]
  exact real_inner_self_nonneg

/-- Transfer a bound for the chart derivative of a *single difference*
to the original tangent norm. The inverse chart lift is priced by the
lower singular value of the starting graph and its original metric
upper bound. In particular the chart need not contain an entire
native ball around the observed point. -/
theorem prefix_intrinsic_difference
    (g : Reference.Draft.Metric n M) (F G : M → Eu (criticalDim n))
    (hF : ContMDiff (IM n) (IM (criticalDim n)) ∞ F) (hG : ContMDiff (IM n) (IM (criticalDim n)) ∞ G)
    (e : Idx → OpenPartialHomeomorph M (Eu n)) (he : ∀ l, e l∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Idx → Set (Eu n)) (target : ∀ l,U l⊆(e l).target) (cover : ∀ x, ∃ l, ∃ z∈U l, (e l).symm z=x)
    (a B : ℝ) (ha : 0<a) (hB : 0≤B)
    (half : ∀ x v, |originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v)
    (floor : ∀ l z, z∈U l → ∀ v : Eu n, a*‖v‖≤‖fderiv ℝ (F ∘ ((e l).symm : Eu n → M)) z v‖)
    (gap : ∀ l z, z∈U l → ‖fderiv ℝ (G ∘ ((e l).symm : Eu n → M)) z -
      fderiv ℝ (F ∘ ((e l).symm : Eu n → M)) z‖≤B) :
    letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ x, ‖mfderiv (IM n) (IM (criticalDim n)) (G-F) x‖≤(2/a)*B := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro x
  obtain ⟨l,z,hz,rfl⟩ := cover x
  let e' := e l
  have zt := target l hz
  have chartD : e'.MDifferentiable (IM n) (IM n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas (he l)).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas (he l)).mdifferentiableOn (by simp)⟩
  let lift := fun v : Eu n => mfderiv (IM n) (IM n) (e'.symm : Eu n → M) z
    ((tangentSpaceCastModel (IM n) z).symm v)
  have onto : Surjective lift := (chartD.symm.mfderiv_bijective zt).surjective.comp
    (tangentSpaceCastModel (IM n) z).symm.surjective
  let inv := (e'.symm : Eu n → M)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (div_nonneg (by norm_num) ha.le) hB)
  intro ξ
  obtain ⟨v,hv⟩ := onto ξ
  have eval (H : M → Eu (criticalDim n)) (h : ContMDiff (IM n) (IM (criticalDim n)) ∞ H) :
      fderiv ℝ (H ∘ inv) z v=mvfderiv (IM n) H (inv z) ξ := by
    rw [fderiv_chart_repr_apply H e' (he l) zt ((h _).mdifferentiableAt (by simp)) v]
    change mvfderiv (IM n) H (inv z) (lift v)=_
    rw [hv]
  have boundF : ‖mvfderiv (IM n) F (inv z) ξ‖≤2*‖ξ‖ := by
    have h := (abs_le.mp (half (inv z) ξ)).1
    change -((1/2:ℝ)*g.inner (inv z) ξ ξ) ≤ g.inner (inv z) ξ ξ-
      inner ℝ (mvfderiv (IM n) F (inv z) ξ) (mvfderiv (IM n) F (inv z) ξ) at h
    have metric : g.inner (inv z) ξ ξ=‖ξ‖^2 := real_inner_self_eq_norm_sq ξ
    rw [metric,real_inner_self_eq_norm_sq] at h
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
    nlinarith [sq_nonneg ‖ξ‖]
  have liftPrice : ‖v‖≤(2/a)*‖ξ‖ := by
    have first := floor l z hz v
    rw [eval F hF] at first
    calc
      ‖v‖ ≤ (2*‖ξ‖)/a := (le_div_iff₀ ha).mpr (by simpa only [mul_comm ‖v‖ a] using first.trans boundF)
      _ = _ := by ring
  let diff := fderiv ℝ (G ∘ inv) z-fderiv ℝ (F ∘ inv) z
  have value : mvfderiv (IM n) (G-F) (inv z) ξ=diff v := by
    simp only [mvfderiv_sub ((hG _).mdifferentiableAt (by simp)) ((hF _).mdifferentiableAt (by simp)),
      diff,ContinuousLinearMap.sub_apply,eval G hG,eval F hF]
  rw [norm_tangentSpace_vectorSpace (v:=mfderiv (IM n) (IM (criticalDim n)) (G-F) (inv z) ξ)]
  change ‖mvfderiv (IM n) (G-F) (inv z) ξ‖≤_
  rw [value]
  exact (diff.le_opNorm v).trans ((mul_le_mul (gap l z hz) liftPrice (norm_nonneg v) hB).trans_eq (by ring))

/-- One pair of chord and component margins and one amplitude
ceiling apply to any number of actual maps. Each map can use a
different observation cover through the same initial graph. -/
theorem native_reference_common_height (hn : 7≤n) (g : Reference.Draft.Metric n M)
    (b : M → Eu (2*n+1)) (hb : ContMDiff (IM n) (IM (2*n+1)) ∞ b) (bi : Injective b)
    (db : ∀ x, Injective (mfderiv (IM n) (IM (2*n+1)) b x)) (δ : ℝ) (δpos : 0<δ) :
    letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distG := fun x y : M => (riemannianEDist (IM n) x y).toReal
    ∃ c>0, ∃ d>0, ∀ a K : ℝ, 0<a → 0≤K → ∃ α>0, α≤1 ∧
      ∀ A : ℝ, 0<A → A<α → ∀ (r₀ : PrefixScale), (r₀:ℝ)≤1 →
      ∀ (u : M → Eu (2*n-1)) (G : M → Eu (criticalDim n)), let F := initialCriticalGraph hn δ u b
      ContMDiff (IM n) (IM (criticalDim n)) ∞ F → ContMDiff (IM n) (IM (criticalDim n)) ∞ G →
      (∀ x v, |originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      (∀ x, ‖G x-F x‖≤K*A*(r₀:ℝ)) →
      (∀ x : M, ∃ e : OpenPartialHomeomorph M (Eu n), ∃ z : Eu n,
        e∈IsManifold.maximalAtlas (IM n) ∞ M ∧ z∈e.target ∧ e.symm z=x ∧
        (∀ v : Eu n, a*‖v‖≤‖fderiv ℝ (F ∘ (e.symm : Eu n → M)) z v‖) ∧
        ‖fderiv ℝ (G ∘ (e.symm : Eu n → M)) z-fderiv ℝ (F ∘ (e.symm : Eu n → M)) z‖≤K*A) →
      Reference.Draft.heightMargins G distG c d ∧ Topology.IsClosedEmbedding G := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distG
  obtain ⟨c,dd,raw⟩ := Reference.exists_heightMargins_of_injective_immersion g b (hb.of_le (by simp)) bi db
  let cb := δ*c
  let db' := δ*dd
  have cpos : 0<cb := mul_pos δpos raw.1
  have dpos : 0<db' := mul_pos δpos raw.2.1
  refine ⟨cb/2,half_pos cpos,db'/2,half_pos dpos,?_⟩
  intro a K ha hK
  let price := (2/a)*K
  have nn : 0≤price := mul_nonneg (div_nonneg (by norm_num) ha.le) hK
  have dc : 0<1+price := by linarith
  have dv : 0<1+K := by linarith
  let α := min 1 (min ((cb/2)/(1+price)) ((db'/4)/(1+K)))
  refine ⟨α,lt_min zero_lt_one (lt_min (div_pos (half_pos cpos) dc) (div_pos (div_pos dpos (by norm_num)) dv)),
    min_le_left _ _,?_⟩
  intro A hA small r₀ width u G F hF hG half value samples
  choose e z he hz atPoint lower gap using samples
  let U (x : M) : Set (Eu n) := {z x}
  have target (x : M) : U x⊆(e x).target := singleton_subset_iff.mpr (hz x)
  have covers (x : M) : ∃ y, ∃ w∈U y,(e y).symm w=x := ⟨x,z x,mem_singleton _,atPoint x⟩
  have active : A<min ((cb/2)/(1+price)) ((db'/4)/(1+K)) := small.trans_le (min_le_right _ _)
  have capD := (lt_div_iff₀ dc).mp (active.trans_le (min_le_left _ _))
  have capV := (lt_div_iff₀ dv).mp (active.trans_le (min_le_right _ _))
  let budget : ℝ≥0 := ⟨cb/2,(half_pos cpos).le⟩
  have intrinsic := prefix_intrinsic_difference g F G hF hG e he U target covers a (K*A) ha
    (mul_nonneg hK hA.le) half
    (fun x w hw => by rcases mem_singleton_iff.mp hw with rfl; exact lower x)
    (fun x w hw => by rcases mem_singleton_iff.mp hw with rfl; exact gap x)
  have deriv (x : M) : ‖mfderiv (IM n) (IM (criticalDim n)) (G-F) x‖≤(budget:ℝ) := by
    have bound : price*A≤cb/2 := by nlinarith only [capD,hA]
    change ‖mfderiv (IM n) (IM (criticalDim n)) (G-F) x‖≤cb/2
    calc
      _ ≤ (2/a)*(K*A) := intrinsic x
      _ = price*A := by dsimp only [price]; ring
      _ ≤ _ := bound
  have val (x : M) : ‖(G-F) x‖≤db'/4 := by
    apply (value x).trans
    exact (mul_le_of_le_one_right (mul_nonneg hK hA.le) width).trans (by nlinarith only [capV,hA])
  have base : Reference.Draft.heightMargins F distG cb db' := initialCriticalGraph_heightMargins hn δpos u raw
  have kept := Reference.heightMargins_add_of_mfderiv_bound g ((hG.sub hF).of_le (by simp)) budget
    (half_lt_self cpos) (show 2*(db'/4)<db' by linarith) val deriv base
  have restore : (fun x => F x+(G-F) x)=G := by funext x; change F x+(G x-F x)=G x; abel
  have chord : cb-(budget:ℝ)=cb/2 := by change cb-cb/2=cb/2; ring
  have separation : db'-2*(db'/4)=db'/2 := by ring
  have retained : Reference.Draft.heightMargins G distG (cb/2) (db'/2) := by
    rw [← restore, ← chord, ← separation]
    exact kept
  exact ⟨retained,hG.continuous.isClosedEmbedding (Reference.injective_of_heightMargins retained)⟩

end HeightReserve

section TerminalAdd

variable {n N m : ℕ} {M I : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]

theorem prefix_last_width_le (r₀ : PrefixScale) (r : Fin m → PrefixScale) (s t : PrefixScale)
    (ord : ∀ j,(r j:ℝ)≤previousWidth r₀ r j.val) (pulse : (s:ℝ)≤previousWidth r₀ r m) (terminal : (t:ℝ)≤s) :
    (t:ℝ)≤r₀ := by
  have prev (j : ℕ) (hj : j≤m) : (previousWidth r₀ r j:ℝ)≤r₀ := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let i : Fin m := ⟨j,by omega⟩
      rw [show j+1=i.val+1 from rfl,previousWidth_succ]
      exact (ord i).trans (ih (by omega))
  exact terminal.trans (pulse.trans (prev m le_rfl))

private theorem fittedHeight {x C : ℝ} (hx : x∈Icc (0:ℝ) 1) (one : 1≤C) :
    |(1-x+x/C)⁻¹|≤C := by
  have p : 0<C := zero_lt_one.trans_le one
  have prod : (1-x+x/C)*C=1+(1-x)*(C-1) := by rw [add_mul,div_mul_cancel₀ _ p.ne']; ring
  have nonneg := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr one)
  have lower : 1≤(1-x+x/C)*C := by rw [prod]; linarith
  have pos : 0<1-x+x/C := (div_pos one_pos p).trans_le ((div_le_iff₀ p).mpr lower)
  rw [abs_of_nonneg (inv_nonneg.mpr pos.le)]
  exact (inv_le_iff_one_le_mul₀' pos).mpr lower

/-- Add the actual last displacement to the actual pulse. The material
width occurs in the value estimate. Its factor cancels in the physical
derivative. The observations may refine the original finite atlas. -/
theorem terminal_prefix_combined_c1 (F pre next : M → Eu N)
    (e : I → OpenPartialHomeomorph M (Eu n)) (he : ∀ l,e l∈IsManifold.maximalAtlas (IM n) ∞ M)
    (S : I → Set (Eu n)) (target : ∀ l,S l⊆(e l).target)
    (hpre : ContMDiff (IM n) (IM N) ∞ pre) (hnext : ContMDiff (IM n) (IM N) ∞ next)
    (Kpre Kterm A μ : ℝ) (kn : 0≤Kterm) (μnn : 0≤μ) (small : μ≤A)
    (r₀ s : PrefixScale) (width : (s:ℝ)≤r₀)
    (pv : ∀ x, ‖pre x-F x‖≤Kpre*A*(r₀:ℝ))
    (pd : ∀ l z, z∈S l → ‖fderiv ℝ (pre ∘ ((e l).symm : Eu n → M)) z-
      fderiv ℝ (F ∘ ((e l).symm : Eu n → M)) z‖≤Kpre*A)
    (tv : ∀ x, ‖(next-pre) x‖≤(s:ℝ)*μ*Kterm)
    (td : ∀ l z, z∈S l → ‖fderiv ℝ ((next-pre) ∘ ((e l).symm : Eu n → M)) z‖≤μ*Kterm) :
    (∀ x, ‖next x-F x‖≤(Kpre+Kterm)*A*(r₀:ℝ)) ∧
    ∀ l z, z∈S l → ‖fderiv ℝ (next ∘ ((e l).symm : Eu n → M)) z-
      fderiv ℝ (F ∘ ((e l).symm : Eu n → M)) z‖≤(Kpre+Kterm)*A := by
  constructor
  · intro x
    have sum : next x-F x=(pre x-F x)+(next-pre) x := by change _=_+(next x-pre x); abel
    have weights := mul_le_mul_of_nonneg_right (mul_le_mul width small μnn r₀.property.le) kn
    rw [sum]
    exact (norm_add_le _ _).trans (((add_le_add (pv x) ((tv x).trans weights))).trans_eq (by ring))
  · intro l z hz
    let inv := ((e l).symm : Eu n → M)
    have differentiable (G : M → Eu N) (reg : ContMDiff (IM n) (IM N) ∞ G) : DifferentiableAt ℝ (G ∘ inv) z :=
      ((reg _).comp z (contMDiffAt_symm_of_mem_maximalAtlas (he l) (target l hz))).contDiffAt.differentiableAt (by simp)
    have diff : fderiv ℝ ((next-pre) ∘ inv) z=fderiv ℝ (next ∘ inv) z-fderiv ℝ (pre ∘ inv) z :=
      fderiv_sub (differentiable next hnext) (differentiable pre hpre)
    have sum : fderiv ℝ (next ∘ inv) z-fderiv ℝ (F ∘ inv) z=
        (fderiv ℝ (pre ∘ inv) z-fderiv ℝ (F ∘ inv) z)+fderiv ℝ ((next-pre) ∘ inv) z := by rw [diff]; abel
    change ‖fderiv ℝ (next ∘ inv) z-fderiv ℝ (F ∘ inv) z‖≤_
    rw [sum]
    exact (norm_add_le _ _).trans ((add_le_add (pd l z hz) ((td l z hz).trans
      (mul_le_mul_of_nonneg_right small kn))).trans_eq (by ring))

end TerminalAdd

section ReferenceFirst

open Installation.SlowDebit Installation.PolarGap Installation.NativeAccelerationJets
open Installation.NativeTangentialLeakageJets Installation.FiniteStageMetricBudget

/-! The reference, phase charts, public ratios, tolerance and four-part
debit are those of the reference-first H2 installation. Its complete
Gram identities and chart outputs are retained. The extra price is
chosen before the common amplitude. The permissible initial radius
can be reduced after the very same horizontal graph has been supplied. -/
theorem native_reference_first_prefix_and_terminal_height.{uM, uMenu, uFiber, uReg, uRes, uAx, uMode, uSite, uObs, uDonor, uCopy}
    {n m k : ℕ} {M : Type uM} [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [CompactSpace M]
    (hn : 7 ≤ n) (room : m+1=(n-2)*(n-1)/2) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (hdb : ∀x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I:=𝓘(ℝ,E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) :
    letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distG := fun x y : M => (riemannianEDist (IM n) x y).toReal
    ∃ c>(0:ℝ), ∃ d>(0:ℝ), ∃ refF : M → E (2*n-1),
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ refF ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) refF x)) ∧
      (∀ x, ‖refF x-f x‖ ≤ (1/12:ℝ)) ∧
      (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) refF x z -
        mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (1/12:ℝ)^2*g'.inner x z z) ∧
      ∀ («ι» : Type uMenu) [Finite «ι»] (chart : «ι» → OpenPartialHomeomorph M (E n)),
      (∀ i, chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
      ∀ (KInit ΩInit : «ι» → Set (E n)), (∀ i, IsCompact (KInit i)) → (∀ i, IsOpen (ΩInit i)) →
      (∀ i, KInit i ⊆ ΩInit i) → (∀ i, ΩInit i ⊆ (chart i).target) →
      ∀ (Reg : Type uReg) (Res : Type uRes) (Ax : Type uAx) (Mode : Type uMode) (Site : Type uSite)
        [Fintype Reg] (W : M → Type uFiber) [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
        (T : TerminalFourierData Reg Res Mode M W) («D» : FourPartData (Fin m) Res Ax Mode Site M),
        «D».ordinary = Finset.univ → T.RowSeparation «D» → (T.install «D»).Smooth (n:=n) →
      let φ := fun l i => «D».ordinaryPhase i ∘ ((chart l).symm : E n → M)
      let ψ := fun l => «D».pulsePhase ∘ ((chart l).symm : E n → M)
      ∀ (domain : «ι» → ℕ → Set (E n)) (K : «ι» → Fin m → Set (E n)),
        (∀ l j, IsOpen (domain l j)) → (∀ l i, IsCompact (K l i)) →
        (∀ l i, K l i ⊆ domain l i.val) → (∀ l i, domain l (i.val+1) ⊆ K l i) →
        (∀ l, domain l 0 ⊆ KInit l) → (∀ l i, ContDiffOn ℝ ∞ (φ l i) (ΩInit l)) →
      ∀ (Kp patch : «ι» → Set (E n)), (∀ l, IsCompact (Kp l)) →
        (∀ l, Kp l ⊆ domain l m) → (∀ l, ContDiffOn ℝ ∞ (ψ l) (domain l m)) →
        (∀ l, IsOpen (patch l)) → (∀ l, patch l ⊆ Kp l) →
        (∀ x : M, ∃ l : «ι», ∃ z ∈ patch l, (chart l).symm z = x) →
      ∀ strength : ℝ, 1 ≤ strength →
      ∃ R : ℝ, 1 ≤ R ∧ strength ≤ R ∧ ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ Dmax > (0:ℝ),
      ∀ η τ : ℝ, 0<η → 0<τ → τ≤1 →
      ∃ C₀ > (0:ℝ), ∃ P > (0:ℝ), ∃ C > (0:ℝ), ∃ Kpre > (0:ℝ),
      ∃ t : Fin (m+1) → ℝ, (∀ i, 0<t i ∧ t i≤1) ∧ ∃ ε > (0:ℝ),
      ∀ (recipe : Recipe M m k) (ell : Fin m → M → ℝ) (v : Fin k → M → E (2*n-1))
        (hv : ∀ j x, recipe.weight j x ≠ 0 → v j x ∈ normalSpace (I:=𝓘(ℝ,E n)) refF x),
        recipe.phase = «D».ordinaryPhase → recipe.pulsePhase = «D».pulsePhase →
        (∀ i x, ell i x ∈ Icc (0:ℝ) 1) →
        (∀ i x, recipe.amplitude i x = (1-ell i x+ell i x/strength)⁻¹) →
        (∀ x, recipe.pulseAmplitude x=1) →
        (∀ l i, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).amplitude i) (ΩInit l)) →
        (∀ l j, ContDiffOn ℝ ∞ ((recipe.inChart (chart l)).weight j) (ΩInit l)) →
        (∀ l j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (fun x => recipe.weight j x • v j x)
          (((chart l).symm : E n → M) '' ΩInit l)) →
        (∀ j x, |recipe.weight j x| ≤ 1) →
        (∀ j x, recipe.weight j x ≠ 0 → inner ℝ (v j x) (v j x)=1) →
        (∀ l x, x∈patch l → ∑ j, recipe.weight j ((chart l).symm x) = 1) →
        let actualData : FourPartData (Fin m) Res Ax Mode Site M := { «D» with
          ordinaryWeight := recipe.amplitude
          pulseAmplitude := recipe.pulseAmplitude
          pulseEnergy := fun x => referencePulseEnergy recipe refF v hv x (2*Real.pi)
          ordinaryRatio := fun i => prefixRatio t i.castSucc
          pulseRatio := prefixRatio t (Fin.last m)
          terminalRatio := totalRatio τ t }
        let H := (T.install actualData).family (n:=n)
        ∀ Kterm : ℝ, 0≤Kterm → ∃ α>(0:ℝ), α≤1 ∧ ∀ A : ℝ, 0<A → A<α →
        let μStar := A*totalRatio τ t
        let η₀ := min (1/4:ℝ) (η*μStar^2/((m:ℝ)+2))
        0<η₀ ∧ η₀≤1/4 ∧ η₀≤η*μStar^2/((m:ℝ)+2) ∧ Dmax*A^2+η₀≤1/2 ∧
        Phase1.IsSmoothSymmetricTensor (H A) ∧ (∀ x z, |H A x z z|≤Dmax*A^2*g'.inner x z z) ∧
          ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u ∧
            ∃ hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x),
              (∀ x, ‖u x-f x‖ ≤ C₀*A) ∧
              (∀ x (z : TangentSpace 𝓘(ℝ,E n) x), ‖mvfderiv 𝓘(ℝ,E n) u x z -
                mvfderiv 𝓘(ℝ,E n) f x z‖^2 ≤ (C₀*A)^2*g'.inner x z z) ∧
            ∃ gap : ∀ x, ‖(normalSpace (I:=𝓘(ℝ,E n)) u x).starProjection -
              (normalSpace (I:=𝓘(ℝ,E n)) refF x).starProjection‖ ≤ (1/2:ℝ),
              let initial : M → E (criticalDim n) := initialCriticalGraph hn δ u b
              let hs := (Reference.Phase1Check.reference_inventory n hn).1
              let hr := (Reference.Phase1Check.reference_inventory n hn).2.2.1
              let hN := (congrArg ((2*n-1)+·) room).trans hs
              let door : ProjectionDoor (n:=n) refF u := fun x => (gap x).trans_lt (by norm_num)
              let bank : InitialColumns M (criticalDim n) m k :=
                actualHeightColumns hN recipe refF u (room.symm ▸ padHeight hr b) δ hi door v hv
              (∀ x z, z ≠ 0 →
                (originalResidual g initial x z z-H A x z z)/μStar^2 ≤
                  (η/((m:ℝ)+2))*g'.inner x z z) ∧
              ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ initial ∧ Topology.IsEmbedding initial ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) initial x)) ∧
              (∀ x z w, originalResidual g initial x z w =
                g'.inner x z w - inducedMetric (I:=𝓘(ℝ,E n)) u x z w) ∧
              (∀ x z, z ≠ 0 → 0 < originalResidual g initial x z z - H A x z z ∧
                originalResidual g initial x z z - H A x z z < η₀*g'.inner x z z) ∧
              bank.Valid (n:=n) recipe initial ∧
              (∀ x τ, PulseCompanion.energy τ (fun θ => pulseK recipe bank (start initial) (x,θ)) =
                referencePulseEnergy recipe refF v hv x τ) ∧
              ∃ radius > (0:ℝ), radius≤1 ∧ ∀ r₀ : PrefixScale, (r₀:ℝ)≤radius →
              ∃ (r : Fin m → PrefixScale) (s sTerm : PrefixScale),
                (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio t i.castSucc) ∧
                (s:ℝ)=(r₀:ℝ)*prefixRatio t (Fin.last m) ∧ (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ t ∧
                (sTerm:ℝ)=(s:ℝ)*τ ∧
                (∀ i, (r i:ℝ)/(previousWidth r₀ r i.val:ℝ)=t i.castSucc ∧
                  (r i:ℝ)≤previousWidth r₀ r i.val) ∧
                (s:ℝ)/(previousWidth r₀ r m:ℝ)=t (Fin.last m) ∧
                (s:ℝ)≤previousWidth r₀ r m ∧ (sTerm:ℝ)≤s ∧
                let L := A/(r₀:ℝ)
                let μ := L*(s:ℝ)
                let μTerm := L*(sTerm:ℝ)
                let actual : ℕ → State M (criticalDim n) :=
                  realize (n:=n) (N:=criticalDim n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                ((∀ j, (∀ x, ‖(actual j).F x-initial x‖≤Kpre*A*(r₀:ℝ)) ∧
                  (∀ l z, z∈patch l → ‖fderiv ℝ ((actual j).F ∘ ((chart l).symm : Eu n → M)) z -
                    fderiv ℝ (initial ∘ ((chart l).symm : Eu n → M)) z‖≤Kpre*A) ∧
                  Reference.Draft.heightMargins (actual j).F distG c d ∧ Topology.IsClosedEmbedding (actual j).F) ∧
                 ∀ (Obs : Type uObs) (select : Obs → «ι») (off : Obs → Set (Eu n)),
                   (∀ i, off i⊆patch (select i)) →
                   (∀ x, ∃ i, ∃ z∈off i,(chart (select i)).symm z=x) →
                   ∀ (Donor : Type uDonor) (Copy : Type uCopy) [Fintype Donor] [Fintype Copy]
                     (layout : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu (criticalDim n))
                     (receive : Ax → Fin (m+1))
                     (mat : TerminalReceiverMaterials (physicalTerminalLabels actualData) Donor Copy M n (criticalDim n) (criticalDim n)),
                   let pre := (actual (m+1)).F
                   let Fnew := terminalInstalledMap T actualData (fun x => terminalWeakReader (layout x))
                     (fun i x => terminalNamedAxis (layout x) (receive i)) mat pre sTerm μTerm strength
                   ContMDiff (IM n) (IM (criticalDim n)) ∞ Fnew →
                   (∀ x, ‖(Fnew-pre) x‖≤(sTerm:ℝ)*μTerm*Kterm) →
                   (∀ i z, z∈off i → ‖fderiv ℝ ((Fnew-pre) ∘ ((chart (select i)).symm : Eu n → M)) z‖≤μTerm*Kterm) →
                   Reference.Draft.heightMargins Fnew distG c d ∧ Topology.IsClosedEmbedding Fnew) ∧
                μTerm=μStar ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  H A x z w -
                    (∑ j ∈ Finset.range (m+1), historyDebit (n:=n) recipe bank initial r
                      (fun i => L*(r i:ℝ)) s μ j x z w) =
                    formalTrigMean (T.residualGram actualData A x z w) +
                      ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w)) ∧
                (∀ x (z w : TangentSpace 𝓘(ℝ,E n) x),
                  let maps := historyMap (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let hd := historyDebit (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ
                  let σ := historySlope (fun i => L*(r i:ℝ)) μ
                  originalResidual g (actual (m+1)).F x z w / μTerm^2 =
                    (originalResidual g initial x z w - H A x z w +
                      (formalTrigMean (T.residualGram actualData A x z w) +
                        ∑ i ∈ actualData.axes, formalTrigMean (T.masterGram actualData A i x z w))) /
                        μTerm^2 -
                      ∑ j ∈ Finset.range (m+1), (σ j/μTerm)^2 *
                        ActualMetricHistory.stageError maps hd σ j x z w) ∧
                (∀ j : ℕ, Topology.IsClosedEmbedding (actual j).F) ∧
                (∀ j : ℕ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (actual j).F ∧
                  ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (actual j).F x)) ∧
                (∀ j≤m, ProjectionDoor (n:=n) (actual j).F (actual (j+1)).F) ∧
                (∀ j, Carries (n:=n) initial (actual j)) ∧
                ∀ l : «ι»,
                let U := patch l
                let e := chart l
                let Ω := domain l
                let data := recipe.inChart e
                let cols := bank.inChart e
                let F := initial ∘ (e.symm : E n → M)
                let startWeak := fun (i : Fin k) x => data.weight i x • cols.weak i x
                let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
                let next := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ (m+1)
                let cap := C*(accumulated r₀ r L ε m+(s:ℝ)/(previousWidth r₀ r m:ℝ)+μ)
                ((∀ j≤m, (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ j).InChart
                  (realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s μ j) e (Ω j)) ∧
                (realize (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) s μ (m+1)).InChart next e U ∧
                (∀ j≤m, OrdinaryPrefixBound J j data cols startWeak F Ω r₀ r L B a ε P) ∧
                JetBudget (J+1) s U U (oldError next.F L (pulseFittedArray data cols st s μ)) cap ∧
                JetBudget (J+1) s U U (fun x => (μ^2)⁻¹ •
                  (nativeChartGramForm (fderiv ℝ next.F x)-nativeChartGramForm (fderiv ℝ st.F x)) -
                  PulseStageMetricBudget.debit (pulseK data cols st) data.pulseAmplitude data.pulsePhase x) cap ∧
                WeightedJetBound (J+2) s U (fderiv ℝ next.F) C ∧ ContDiffOn ℝ ∞ next.F U ∧
                (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖ < (ordinaryReserves B a m).2/6 ∧
                  fderiv ℝ next.F x∈FirstJetClass.firstJets
                    (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2) ∧
                (∀ l, ContDiffOn ℝ ∞ (next.read (ordinaryInventory cols startWeak l)) U ∧
                  WeightedJetBound (J+1) s U (next.read (ordinaryInventory cols startWeak l)) C ∧
                  ∀ x∈U, next.read (ordinaryInventory cols startWeak l) x ∈ firstJetNormal (fderiv ℝ next.F x))) ∧
                cap ≤ τ^2*η/((m:ℝ)+2) ∧
                JetBudget J s U U (fun x =>
                  nativeChartGramForm (fderiv ℝ ((realize (n:=n) recipe bank initial r
                    (fun i => L*(r i:ℝ)) s μ (m+1)).F ∘ (e.symm : E n → M)) x) -
                  nativeChartGramForm (fderiv ℝ F x) -
                  (∑ i, (L*(r i:ℝ))^2 • ordinaryDebit (data.amplitude i) (data.phase i) x) -
                  μ^2 • PulseStageMetricBudget.debit
                    (fun q : E n × ℝ => pulseK recipe bank
                      (ordinaryPrefix (n:=n) recipe bank initial r (fun i => L*(r i:ℝ)) m)
                      (e.symm q.1,q.2)) data.pulseAmplitude data.pulsePhase x)
                  (η*μTerm^2) := by
  classical
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distG
  obtain ⟨c,hc,d,hd,buyHeight⟩ := native_reference_common_height hn g b hb hbInj hdb δ hδ
  obtain ⟨refF,regRef,injRef,valueRef,derRef,menu⟩ :=
    exists_reference_first_h2_actual_four_part_preterminal.{uM,uMenu,uFiber,uReg,uRes,uAx,uMode,uSite}
      (k:=k) hn room J hδ b hb hbInj hdb g g' hbase f hf hH2
  refine ⟨c,hc,d,hd,refF,regRef,injRef,valueRef,derRef,?_⟩
  intro «ι» finiteMenu chart he KInit ΩInit compactInit openInit fitInit targetInit
    Reg Res Ax Mode Site finReg W groups spaces complete T «D» full sep regD φ ψ domain K
    openO compactK fit next inInit regular Kp patch compactPulse pulseFit pulseRegular
    patchOpen patchFit cover strength hstrength
  obtain ⟨R,hR,holds,B,hB,a,ha,Dmax,hD,limits⟩ := menu «ι» chart he KInit ΩInit compactInit openInit fitInit targetInit
    Reg Res Ax Mode Site W T «D» full sep regD domain K openO compactK fit next inInit regular
    Kp patch compactPulse pulseFit pulseRegular patchOpen patchFit cover strength hstrength
  refine ⟨R,hR,holds,B,hB,a,ha,Dmax,hD,?_⟩
  intro η τ hη hτ τsmall
  obtain ⟨C₀,hC₀,P,hP,C,hC,αold,hαold,t,ht,ε,hε,install⟩ := limits η τ hη hτ τsmall
  obtain ⟨Kpre,posPre,preBuy⟩ := native_prefix_history_price (N:=criticalDim n) (k:=k)
    φ ψ chart domain K openO compactK fit next (fun l i => (regular l i).mono ((inInit l).trans (fitInit l)))
    Kp compactPulse pulseFit pulseRegular patch patchOpen patchFit cover B a R P ha hR hP.le
  refine ⟨C₀,hC₀,P,hP,C,hC,Kpre,posPre,t,ht,ε,hε,?_⟩
  intro recipe ell v hv phaseEq pulseEq fraction fitted unitPulse amps weights weak regWeights unit partition
    actualData H Kterm nnTerm
  obtain ⟨αheight,posHeight,shortHeight,retain⟩ := buyHeight a (Kpre+Kterm) ha (add_nonneg posPre.le nnTerm)
  refine ⟨min αold αheight,lt_min hαold posHeight,(min_le_right _ _).trans shortHeight,?_⟩
  intro A hA small μStar η₀
  have hsmall : A<αheight := small.trans_le (min_le_right _ _)
  have smallA : A≤1 := hsmall.le.trans shortHeight
  obtain ⟨posη,quarter,quota,half,regH,boundH,u,hu,hi,uclose,duclose,gap,session⟩ :=
    install recipe ell v hv phaseEq pulseEq fraction fitted unitPulse amps weights weak regWeights unit partition
      A hA (small.trans_le (min_le_left _ _))
  refine ⟨posη,quarter,quota,half,regH,boundH,u,hu,hi,uclose,duclose,gap,?_⟩
  intro initial hs hr hN door bank
  obtain ⟨relative,hInitial,embedding,injective,background,strict,bankValid,energy,rad,hRad,smallRad,stages⟩ := session
  have residual := native_initial_half_of_reference_debit hn g g' u b δ Dmax A η₀ (H A) hbase half boundH strict
  have fixedV (l : «ι») (i : Fin m) (z : Eu n) (_ : z∈KInit l) : |(recipe.inChart (chart l)).amplitude i z|≤R := by
    change |recipe.amplitude i ((chart l).symm z)|≤R
    rw [fitted]
    exact (fittedHeight (fraction i _) hstrength).trans holds
  obtain ⟨δscalar,posScalar,_,scalar⟩ := prefix_recipe_scalar_radius recipe chart KInit ΩInit compactInit openInit
    fitInit R hR amps weights unitPulse fixedV regWeights
  refine ⟨relative,hInitial,embedding,injective,background,strict,bankValid,energy,min rad δscalar,
    lt_min hRad posScalar,(min_le_left _ _).trans smallRad,?_⟩
  intro r₀ rsmall
  have hroot : (r₀:ℝ)≤rad := rsmall.trans (min_le_left _ _)
  have hwidth : (r₀:ℝ)≤1 := hroot.trans smallRad
  have paidScalars := scalar r₀ (rsmall.trans (min_le_right _ _))
  obtain ⟨r,s,sTerm,ord,pulse,term,later,steps,last,down,termDown,receipt⟩ := stages r₀ hroot
  refine ⟨r,s,sTerm,ord,pulse,term,later,steps,last,down,termDown,?_⟩
  intro L μ μTerm actual
  obtain ⟨sameSlope,model,balance,emb,reg,doors,carried,charts⟩ := receipt
  refine ⟨?_,sameSlope,model,balance,emb,reg,doors,carried,charts⟩
  have recipePhase (l : «ι») : (recipe.inChart (chart l)).phase=φ l :=
    funext fun j => funext fun z => congrFun (congrFun phaseEq j) ((chart l).symm z)
  have recipePulse (l : «ι») : (recipe.inChart (chart l)).pulsePhase=ψ l :=
    funext fun z => congrFun pulseEq ((chart l).symm z)
  have price := preBuy J A ε hA smallA recipe bank initial recipePhase recipePulse r₀ r s hwidth
    (fun i => (steps i).2) down
  have visible (l : «ι») : patch l⊆(chart l).target := ((prefix_material_patch_subset (domain l) (K l)
    (fit l) (next l) (patch l) ((patchFit l).trans (pulseFit l)) 0 (Nat.zero_le m)).trans (inInit l)).trans
      ((fitInit l).trans (targetInit l))
  have certified := price (fun l => by
    obtain ⟨am,wt,preg,pbound⟩ := paidScalars l (domain l 0) (inInit l)
    have reading := (charts l).1
    exact ⟨am,wt,preg,pbound,reading.2.2.1,reading.1,reading.2.1⟩)
  have low := certified.1
  have close := certified.2
  have common := retain A hA hsmall r₀ hwidth u
  have cost : Kpre*A≤(Kpre+Kterm)*A := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right nnTerm) hA.le
  constructor
  · intro j
    refine ⟨(close j).1,(close j).2,?_⟩
    apply common (actual j).F hInitial (reg j).1 residual
      (fun x => ((close j).1 x).trans (mul_le_mul_of_nonneg_right cost r₀.property.le))
    intro x
    obtain ⟨l,z,hz,atx⟩ := cover x
    exact ⟨chart l,z,he l,visible l hz,atx,low l z hz,((close j).2 l z hz).trans cost⟩
  · intro Obs select off refineCover covers Donor Copy finiteDonors finiteCopies layout receive mat pre Fnew
      smoothNew valueNew derivativeNew
    have short := prefix_last_width_le r₀ r s sTerm (fun i => (steps i).2) down termDown
    have Lpos : 0<L := div_pos hA r₀.property
    have nnSlope : 0≤μTerm := mul_nonneg Lpos.le sTerm.property.le
    have smallSlope : μTerm≤A := (mul_le_mul_of_nonneg_left short Lpos.le).trans_eq (div_mul_cancel₀ _ r₀.property.ne')
    obtain ⟨hval,hder⟩ := terminal_prefix_combined_c1 initial pre Fnew (fun i => chart (select i))
      (fun i => he _) off (fun i => (refineCover i).trans (visible _)) (reg (m+1)).1 smoothNew
      Kpre Kterm A μTerm nnTerm nnSlope smallSlope r₀ sTerm short (close (m+1)).1
      (fun i z hz => (close (m+1)).2 _ z (refineCover i hz)) valueNew derivativeNew
    apply common Fnew hInitial smoothNew residual hval
    intro x
    obtain ⟨i,z,hz,hx⟩ := covers x
    exact ⟨chart (select i),z,he _,visible _ (refineCover i hz),hx,low _ z (refineCover i hz),hder i z hz⟩

end ReferenceFirst

section AbsoluteRoom

open Coefficients Coefficients.Continuation Coefficients.FlagStarRows Coefficients.NativeStress
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.SharpBaseline
open Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.PhysicalRegister
open Installation.ElectedHarmonics Stress Incidence.DetectorElection
open scoped AtlasParameterInstances

/-- Specialization to the original inventory. The same absolute threshold
supplies both the graph dimension and the exact number of prefix widths
before the reference, atlas, grade, Fourier data or late prices. -/
abbrev absolute_native_reference_first_height.{uM,uMenu,uFiber,uReg,uRes,uAx,uMode,uSite,uObs,uDonor,uCopy}
    {n : ℕ} (tail : absoluteTerminalPaymentThreshold≤n) {M : Type uM}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
    [BoundarylessManifold (IM n) M] [CompactSpace M] {positive : 0<n}
    (inventory : NativeInventory (IM n) M n positive) (k J : ℕ) {δ : ℝ} (hδ : 0<δ)
    (b : M → Eu (2*n+1)) (hb : ContMDiff (IM n) (IM (2*n+1)) ∞ b) (hi : Injective b)
    (hd : ∀ x, Injective (mfderiv (IM n) (IM (2*n+1)) b x)) (g g' : Reference.Draft.Metric n M)
    (base : ∀ x v w, g'.inner x v w=g.inner x v w-δ^2*inducedMetric (I:=IM n) b x v w)
    (f : M → Eu (2*n-1)) (hf : Reference.Draft.c1Realizes g' f) (h₂ : Reference.Draft.approximationContract g' f) :=
  native_reference_first_prefix_and_terminal_height.{uM,uMenu,uFiber,uReg,uRes,uAx,uMode,uSite,uObs,uDonor,uCopy}
    (k:=k) (absolute_native_family_room inventory tail).1 (absolute_native_family_room inventory tail).2.1 J
    hδ b hb hi hd g g' base f hf h₂

end AbsoluteRoom
end CriticalEmbedding.Endpoint
