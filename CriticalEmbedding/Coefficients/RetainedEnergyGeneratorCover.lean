import CriticalEmbedding.Coefficients.RetainedParameterCostalk
import CriticalEmbedding.Coefficients.EnergyOrientationContinuity
import CriticalEmbedding.Coefficients.OrientationChartRefinement
import CriticalEmbedding.Coefficients.NativeEnergyDiscriminant
import CriticalEmbedding.Coefficients.NativeMarkOrientationCover

/-! Integral normal generators throughout the original retained energy
sphere product. Each normal coordinate is transported along the actual
sphere chart and the open inclusion of the exceptional complement. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 48000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Set Function Filter Manifold Module
open scoped Topology Classical ContDiff
open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

section
open IntegralOrientationCover

private theorem retainedNestedProjection {X : Type*} [TopologicalSpace X]
    (W : Set X) (B : Set W) : Continuous (fun t : B => t.val.val) :=
  continuous_subtype_val.comp continuous_subtype_val

private theorem retainedChartNeighborhood {X Y B : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    (q : B → Y) (cq : Continuous q) (e : OpenPartialHomeomorph X Y)
    (U : Set X) (op : IsOpen U) (i : B) (a : X)
    (src : a ∈ e.source) (center : e a = q i) (mem : a ∈ U) :
    let V := {t : B | q t ∈ e.target ∧ e.symm (q t) ∈ U}
    IsOpen V ∧ (∀ t ∈ V, ContinuousAt (fun u => e.symm (q u)) t) ∧ i ∈ V := by
  intro V
  have back : e.symm (q i) = a := (congrArg e.symm center).symm.trans (e.left_inv src)
  exact ⟨(e.symm.continuousOn.isOpen_inter_preimage e.open_target op).preimage cq,
    fun t ht => ContinuousAt.comp (f := q) (g := ⇑e.symm) (x := t)
      (e.symm.continuousAt ht.1) cq.continuousAt,
    center ▸ e.map_source src, back.symm ▸ mem⟩

-- A reading on a neighborhood can be tested on the corresponding open subspace.
private theorem retainedSignOnOpen {X Y : Type*} [TopologicalSpace X]
    {V : Set X} {x : X} (op : IsOpen V) (hx : x ∈ V)
    (read : X → Y) (localRead : V → Y)
    (agree : ∀ v : V, read v.val = localRead v)
    (same : ∀ᶠ v in 𝓝 (⟨x,hx⟩ : V), localRead v = localRead ⟨x,hx⟩) :
    ∀ᶠ y in 𝓝 x, read y = read x := by
  have near : {v : V | localRead v = localRead ⟨x,hx⟩} ∈ 𝓝 (⟨x,hx⟩ : V) := same
  obtain ⟨U,hU,inside⟩ :=
    (mem_nhds_induced (Subtype.val : V → X) (⟨x,hx⟩ : V) _).mp near
  have base : U ∈ 𝓝 x := hU
  filter_upwards [op.mem_nhds hx,base] with y hy hu
  have fixed : localRead ⟨y,hy⟩ = localRead ⟨x,hx⟩ := @inside ⟨y,hy⟩ hu
  exact (agree ⟨y,hy⟩).trans (fixed.trans (agree ⟨x,hx⟩).symm)

-- One overlap supplies two facts: the left point lies in the
-- discriminant and both transports give the very same coefficient.
-- Proof irrelevance permits using these witnesses at every occurrence.
private theorem retainedChartOverlap {Y W T : Type*} [Add W] [Add T]
    {P : Prop} (left : P → W ≃+ T)
    {p q : Y} (eq : p = q)
    (dom atPoint marked bad : Y → Prop)
    (path : ∀ v : Y, dom v → atPoint v → marked v → bad v → W ≃+ T)
    (hq : dom q) (cq : atPoint q) (mq : marked q)
    (compat : ∀ (hv : dom p) (here : atPoint p) (hitv : marked p),
      ∃ (bi : P) (bv : bad p), ∀ w, left bi w = path p hv here hitv bv w) :
    P ∧ ∀ bi bv, path q hq cq mq bv = left bi := by
  subst q
  obtain ⟨bi,bv,same⟩ := compat hq cq mq
  exact ⟨bi,fun _ _ => AddEquiv.ext (fun w => (same w).symm)⟩

-- Transport in the source fiber before specializing its type to a
-- subgroup of the physical orientation group.
private abbrev retainedPullbackPrimitive {B X I : Type*}
    [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type*} [gL : ∀ x, AddCommGroup (L x)]
    (S : Atlas (ι := I) L) (μ : B → X) (a : Atlas.PullbackTotal S μ) : L (μ a.val.1) :=
  Eq.ndrec (motive := L) (S.primitive a.val.2).val a.property.symm

-- The target assertion records only the chart maps and their readings.
-- Retain the same predicate when passing from abstract to selected charts.
private abbrev retainedChartResult {B : Type} {X Y I : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    {P : B → Type*} [topP : ∀ i, TopologicalSpace (P i)]
    {L : X → Type*} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type*} [gN : ∀ t, AddCommGroup (N t)]
    {Local : (i : B) → P i → Type*} [gLocal : ∀ i p, AddCommGroup (Local i p)]
    (S : Atlas (ι := I) L) (μ : B → X)
    (q : B → Y)
    (E : (i : B) → OpenPartialHomeomorph (P i) Y)
    (U : (i : B) → Set (P i))
    (Hit : (i : B) → P i → B → Prop) (Bad : (i : B) → P i → Prop)
    (coeff : ∀ i p, p ∈ U i → ∀ t, Hit i p t → Bad i p → L (μ t) ≃+ Local i p)
    (read : ∀ i p, p ∈ U i → Bad i p → Local i p ≃+ ℤ)
    (lift₀ : ∀ i p t, E i p = q t → Local i p ≃+ N t) : Prop :=
    ∃ (T : Atlas (ι := B) N) (ξ : ∀ t, L (μ t) ≃+ N t)
      (e : Atlas.PullbackTotal S μ ≃ₜ T.Total),
      IsCoveringMap T.proj ∧ (∀ a, T.proj (e a) = a.val.1) ∧
      (∀ a, e (Atlas.pullbackNeg S μ a) = T.deck (e a)) ∧
      (∀ a, (⟨T.proj (e a),(T.primitive (e a)).val⟩ : Σ t : B, N t) =
        ⟨a.val.1,ξ a.val.1 (retainedPullbackPrimitive S μ a)⟩) ∧
      ∀ i t : B,
        let p := (E i).symm (q t)
        ∀ (ht : q t ∈ (E i).target) (hp : p ∈ U i), t ∈ T.domain i ∧
          (∀ (hi : Hit i p t) (bi : Bad i p) w,
            ξ t w = lift₀ i p t ((E i).right_inv ht) (coeff i p hp t hi bi w)) ∧
          ∀ (bi : Bad i p) v,
            T.read i t v = read i p hp bi ((lift₀ i p t ((E i).right_inv ht)).symm v)

-- A continuous local representative determines the chosen root near each
-- center, since every root in that chart agrees with the representative.
private theorem retainedLocalMark {B X P : Type*}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace P]
    {μ : B → X} {p : B → P} {U : Set B} {t : B}
    (op : IsOpen U) (mem : t ∈ U) (cp : ContinuousAt p t)
    (record : P → X) (cr : ContinuousAt record (p t))
    (agrees : ∀ u ∈ U, record (p u) = μ u) : ContinuousAt μ t := by
  have localCont : ContinuousAt (fun u => record (p u)) t :=
    ContinuousAt.comp (f := p) (g := record) (x := t) cr cp
  apply localCont.congr_of_eventuallyEq
  filter_upwards [op.mem_nhds mem] with u hu
  exact (agrees u hu).symm

-- Work directly with chart points. Neither the construction of the relative
-- atlas nor the locally constant sign comparison needs the model of a chart.
private theorem retainedAtlasCover {B Y : Type} {X : Type*}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    {C : B → Type} [topC : ∀ i, TopologicalSpace (C i)]
    {L : X → Type*} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type*} [gN : ∀ t, AddCommGroup (N t)]
    {Local : (i : B) → C i → Type*} [gLocal : ∀ i p, AddCommGroup (Local i p)]
    (S : Atlas (ι := X) L) (μ : B → X) (q : B → Y) (cq : Continuous q)
    (E : (i : B) → OpenPartialHomeomorph (C i) Y)
    (U : (i : B) → Set (C i)) (op : ∀ i, IsOpen (U i))
    (origin : ∀ i, C i) (src : ∀ i, origin i ∈ (E i).source)
    (center : ∀ i, E i (origin i) = q i) (mem : ∀ i, origin i ∈ U i)
    (Hit : (i : B) → C i → B → Prop) (Bad : (i : B) → C i → Prop)
    (hit : ∀ i p t, E i p = q t → Hit i p t)
    (cm : Continuous μ)
    (coeff : ∀ i p, p ∈ U i → ∀ t, Hit i p t → Bad i p → L (μ t) ≃+ Local i p)
    (read : ∀ i p, p ∈ U i → Bad i p → Local i p ≃+ ℤ)
    (lift₀ : ∀ i p t, E i p = q t → Local i p ≃+ N t)
    (aligned : ∀ i t (p : C i) (u : C t) (hp : p ∈ U i) (hu : u ∈ U t)
      (here : E i p = q t) (there : E t u = q t) (hi : Hit i p t) (ht : Hit t u t),
      Bad i p ∧ ∀ (bi : Bad i p) (bt : Bad t u),
        (coeff t u hu t ht bt).trans (lift₀ t u t there) =
        (coeff i p hp t hi bi).trans (lift₀ i p t here))
    (stable : ∀ i (Z : Type) [TopologicalSpace Z] (y : Z → C i) (z₀ : Z)
      (inside : ∀ v, y v ∈ U i) (fail : ∀ v, Bad i (y v)) (_cy : ContinuousAt y z₀)
      (basePoint : Z → B) (hits : ∀ v, Hit i (y v) (basePoint v))
      (j : X), μ (basePoint z₀) ∈ S.domain j →
      let localRead := fun v : Z => (S.read j (μ (basePoint v))).symm.trans
        ((coeff i (y v) (inside v) (basePoint v) (hits v) (fail v)).trans
          (read i (y v) (inside v) (fail v)))
      ∀ᶠ v in 𝓝 z₀, localRead v = localRead z₀) :
    retainedChartResult (P := C) (topP := topC)
      (L := L) (N := N) (Local := Local) (gL := gL) (gN := gN) (gLocal := gLocal)
      S μ q E U Hit Bad coeff read lift₀ := by
  let p (i t : B) := (E i).symm (q t)
  let Ω (i : B) := {t : B | q t ∈ (E i).target ∧ p i t ∈ U i}
  have neighborhoods (i : B) := retainedChartNeighborhood
    q cq (E i) (U i) (op i) i (origin i) (src i) (center i) (mem i)
  have opens (i : B) : IsOpen (Ω i) := (neighborhoods i).1
  have pc (i t : B) (ht : t ∈ Ω i) : ContinuousAt (p i) t := (neighborhoods i).2.1 t ht
  have centers (i : B) : i ∈ Ω i := (neighborhoods i).2.2
  have point (i t : B) (h : t ∈ Ω i) : E i (p i t) = q t := (E i).right_inv h.1
  have mark (i t : B) (h : t ∈ Ω i) := hit i (p i t) t (point i t h)
  let A (i t : B) (h : t ∈ Ω i) := lift₀ i (p i t) t (point i t h)
  let transfer (i t : B) (h : t ∈ Ω i) (bi : Bad i (p i t)) : L (μ t) ≃+ N t :=
    (coeff i (p i t) h.2 t (mark i t h) bi).trans (A i t h)
  -- Compare only with the chart centered at the point t. Its domain
  -- contains t, even when the original discriminant has no other points.
  have overlap (i t : B) (h : t ∈ Ω i) :
      Bad i (p i t) ∧ ∀ bi bt, transfer t t (centers t) bt = transfer i t h bi := by
    exact aligned i t (p i t) (p t t) h.2 (centers t).2 (point i t h)
      (point t t (centers t)) (mark i t h) (mark t t (centers t))
  have fail (i t : B) (h : t ∈ Ω i) : Bad i (p i t) := (overlap i t h).1
  let res (i t : B) (h : t ∈ Ω i) := coeff i (p i t) h.2 t (mark i t h) (fail i t h)
  let ξ (t : B) := transfer t t (centers t) (fail t t (centers t))
  have local_ξ (i t : B) (h : t ∈ Ω i) : ξ t = (res i t h).trans (A i t h) :=
    (overlap i t h).2 (fail i t h) (fail t t (centers t))
  let cr (i t : B) (h : t ∈ Ω i) := read i (p i t) h.2 (fail i t h)
  -- The relative orientation reading is followed by the inverse
  -- ambient transport. Outside the domain any fixed reading suffices.
  let r (i t : B) : N t ≃+ ℤ :=
    if h : t ∈ Ω i then (A i t h).symm.trans (cr i t h)
    else (ξ t).symm.trans (S.read (S.atPoint (μ t)) (μ t))
  have onDomain (i t : B) (h : t ∈ Ω i) : r i t = (A i t h).symm.trans (cr i t h) :=
    dif_pos h
  have agree (i t : B) (h : t ∈ Ω i) :
      (ξ t).trans (r i t) = (res i t h).trans (cr i t h) := by
    rw [local_ξ i t h,onDomain i t h]
    exact AddEquiv.ext (fun w => congrArg (fun u => cr i t h u)
      ((A i t h).symm_apply_apply (res i t h w)))
  have signs (j : X) (i t : B) (hj : μ t ∈ S.domain j) (ht : t ∈ Ω i) :
      ∀ᶠ u in 𝓝 t, Atlas.readIn S μ ξ r j i u = Atlas.readIn S μ ξ r j i t := by
    refine retainedSignOnOpen (opens i) ht (Atlas.readIn S μ ξ r j i)
      (fun v : Ω i => (S.read j (μ v.val)).symm.trans
        ((res i v.val v.property).trans (cr i v.val v.property))) ?_ ?_
    · intro v
      exact congrArg (fun a : L (μ v.val) ≃+ ℤ => (S.read j (μ v.val)).symm.trans a)
        (agree i v.val v.property)
    · exact stable i (↥(Ω i)) (fun v : Ω i => p i v.val) ⟨t,ht⟩
        (fun v => v.property.2) (fun v => fail i v.val v.property)
        (ContinuousAt.comp (f := (Subtype.val : Ω i → B)) (g := p i) (x := (⟨t,ht⟩ : Ω i))
          (pc i t ht) continuous_subtype_val.continuousAt)
        Subtype.val (fun v => mark i v.val v.property) j hj
  let T : Atlas (ι := B) N := Atlas.refined S μ ξ Ω opens id centers r signs
  obtain ⟨e,project,deck,primitive⟩ := Atlas.realized_refinement S μ cm ξ Ω opens id centers r signs
  refine ⟨T,ξ,e,T.isCoveringMap,project,deck,?_,?_⟩
  · rintro ⟨⟨t,⟨v,sheet⟩⟩,eq⟩
    change μ t = v at eq
    subst v
    exact primitive ⟨(t,⟨μ t,sheet⟩),rfl⟩
  · intro i t actualPoint tar hp
    let h : t ∈ Ω i := ⟨tar,hp⟩
    refine ⟨h,fun _ _ w => congrArg (fun F : L (μ t) ≃+ N t => F w) (local_ξ i t h),?_⟩
    intro _ v
    exact congrArg (fun f : N t ≃+ ℤ => f v) (onDomain i t h)

-- Construct the chart and the change of center at the product topology.
-- The polynomial parameter only needs its topology here.
private abbrev retainedProductTopology {I V : Type} [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : I → V) (W : Type) [topW : TopologicalSpace W] :
    TopologicalSpace (EnergyTangentProduct a × W) :=
  @instTopologicalSpaceProd (EnergyTangentProduct a) W Pi.topologicalSpace topW

private abbrev retainedProductChart {I V : Type} [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (R : I → ℝ) (hR : ∀ i, 0 < R i) (a : EnergySphereProduct (V := V) R)
    (W : Type) [topW : TopologicalSpace W] :
    OpenPartialHomeomorph (EnergyTangentProduct a.val × W) (EnergySphereProduct (V := V) R × W) :=
  (energyProductHemisphere R hR a).prod (OpenPartialHomeomorph.refl W)

section Products
variable {I V W B : Type} {X : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [topW : TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace X]
    (R : I → ℝ) (hR : ∀ i, 0 < R i)
    (q : B → EnergySphereProduct (V := V) R × W)

local notation:max "coordsFor" i:max => (EnergyTangentProduct (q i).1.val × W)
local notation:max "chartFor" i:max => retainedProductChart R hR (q i).1 W
local notation:max "imageOf" i:max p:max => energyHemisphereFamily R (q i).1.val (Prod.fst p)

-- Determine the change of coordinates from equality of the forward images.
-- The inverse law here is only for the hemisphere, with no auxiliary factor.
include hR in
private theorem retainedHemisphereShift
    (a b : EnergySphereProduct (V := V) R)
    (x : EnergyTangentProduct a.val) (y : EnergyTangentProduct b.val)
    (same : energyHemisphereFamily R a.val x = energyHemisphereFamily R b.val y) :
    x ∈ hemisphereOverlap R a b ∧ hemisphereChange R a b x = y := by
  let e := energyProductHemisphere R hR b
  have src : y ∈ e.source := mem_univ _
  have pos : energyHemisphereFamily R b.val y ∈ hemispherePositive b.val := e.map_source src
  refine ⟨?_,?_⟩
  · change energyHemisphereFamily R a.val x ∈ hemispherePositive b.val
    exact same.symm ▸ pos
  · calc
      _ = energyProductCoordinates R b.val (energyHemisphereFamily R b.val y) :=
        congrArg (energyProductCoordinates R b.val) same
      _ = y := e.left_inv src

private theorem retainedProductShift
    (a b : EnergySphereProduct (V := V) R)
    (p : EnergyTangentProduct a.val × W) (u : EnergyTangentProduct b.val × W)
    (same : retainedProductChart R hR a W p = retainedProductChart R hR b W u) :
    p.1 ∈ hemisphereOverlap R a b ∧ (hemisphereChange R a b p.1,p.2) = u := by
  have first : energyHemisphereFamily R a.val p.1 = energyHemisphereFamily R b.val u.1 :=
    congrArg (fun v : EnergySphereProduct (V := V) R × W => v.1.val) same
  have second : p.2 = u.2 :=
    congrArg (fun v : EnergySphereProduct (V := V) R × W => v.2) same
  have pair := retainedHemisphereShift R hR a b p.1 u.1 first
  exact ⟨pair.1,Prod.ext pair.2 second⟩

-- Choose the patches, identify the atlas and construct the relative
-- orientation cover before substituting the actual stress coefficients.
private theorem retainedProductCover
    {L : X → Type*} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type*} [gN : ∀ t, AddCommGroup (N t)]
    {Local : (i : B) → coordsFor i → Type*} [gLocal : ∀ i p, AddCommGroup (Local i p)]
    {P : B → Type*} {Frame : X → Type*}
    (S : Atlas (ι := X) L) (μ : B → X) (cq : Continuous q)
    (frames : ∀ v, Nonempty (Frame v))
    (family : ((v : X) → Frame v) → Atlas (ι := X) L)
    (atlas_eq : S = family (fun v => (frames v).some))
    (Hit : (I → V) → W → X → Prop) (Bad : (i : B) → coordsFor i → Prop)
    (root : ∀ t, Hit (q t).1.val (q t).2 (μ t))
    (supply : ∀ i v, Hit (q i).1.val (q i).2 v → Nonempty (P i))
    (domain : ∀ i, P i → Set (coordsFor i))
    (opensAt : ∀ i H, IsOpen (domain i H))
    (contains : ∀ i H, (0,(q i).2) ∈ domain i H)
    (cm : Continuous μ)
    (coefAt : ∀ i H p, p ∈ domain i H → ∀ v, Hit (imageOf i p) p.2 v → Bad i p → L v ≃+ Local i p)
    (readAt : ∀ i H p, p ∈ domain i H → Bad i p → Local i p ≃+ ℤ)
    (lift₀ : ∀ i p t, (chartFor i) p = q t → Local i p ≃+ N t)
    (changeTo : ∀ i t, coordsFor i → coordsFor t)
    (change_eq : ∀ i t p, changeTo i t p = (hemisphereChange R (q i).1 (q t).1 p.1,p.2))
    (compat : ∀ i t (H : P i) (J : P t) (p : coordsFor i), p.1 ∈ hemisphereOverlap R (q i).1 (q t).1 →
      ∀ (hp : p ∈ domain i H) (hv : changeTo i t p ∈ domain t J)
        (here : (chartFor i) p = q t) (there : (chartFor t) (changeTo i t p) = q t)
        (v : X) (hi : Hit (imageOf i p) p.2 v)
        (ht : Hit (imageOf t (changeTo i t p)) (changeTo i t p).2 v),
      ∃ (bi : Bad i p) (bt : Bad t (changeTo i t p)), ∀ w,
        lift₀ i p t here (coefAt i H p hp v hi bi w) =
          lift₀ t (changeTo i t p) t there (coefAt t J (changeTo i t p) hv v ht bt w))
    (stable : ∀ i (H : P i) (Z : Type) [TopologicalSpace Z] (y : Z → coordsFor i) (z₀ : Z)
      (inside : ∀ v, y v ∈ domain i H) (fail : ∀ v, Bad i (y v)) (_cy : ContinuousAt y z₀)
      (marks : Z → X) (hits : ∀ v, Hit (imageOf i (y v)) (y v).2 (marks v))
      (F : ∀ v, Frame v) (j : X), marks z₀ ∈ (family F).domain j →
      let localRead := fun v : Z => ((family F).read j (marks v)).symm.trans
        ((coefAt i H (y v) (inside v) (marks v) (hits v) (fail v)).trans
          (readAt i H (y v) (inside v) (fail v)))
      ∀ᶠ v in 𝓝 z₀, localRead v = localRead z₀) :
    ∃ (patch : ∀ i, P i),
      retainedChartResult (P := fun i => coordsFor i) (topP := fun i => retainedProductTopology (q i).1.val W)
        (L := L) (N := N) (Local := Local) (gL := gL) (gN := gN) (gLocal := gLocal)
        S μ q (fun i => chartFor i) (fun i => domain i (patch i))
        (fun i p t => Hit (imageOf i p) p.2 (μ t)) Bad
        (fun i p hp t => coefAt i (patch i) p hp (μ t))
        (fun i => readAt i (patch i)) lift₀ := by
  subst S
  let F (v : X) : Frame v := (frames v).some
  let S := family F
  let patch (i : B) : P i := (supply i (μ i) (root i)).some
  refine ⟨patch, ?_⟩
  let U (i : B) := domain i (patch i)
  let coeff (i : B) (p : coordsFor i) (hp : p ∈ U i) (t : B) :=
    coefAt i (patch i) p hp (μ t)
  let read (i : B) := readAt i (patch i)
  let E (i : B) := chartFor i
  let origin (i : B) : coordsFor i := (0,(q i).2)
  have src (i : B) : origin i ∈ (E i).source := ⟨mem_univ _,mem_univ _⟩
  have center (i : B) : E i (origin i) = q i :=
    Prod.ext (energyChart_center R hR (q i).1) rfl
  have hit (i : B) (p : coordsFor i) (t : B) (eq : E i p = q t) :
      Hit (imageOf i p) p.2 (μ t) :=
    (congrArg (fun u : EnergySphereProduct (V := V) R × W => Hit u.1.val u.2 (μ t)) eq).mpr (root t)
  have aligned (i t : B) (p : coordsFor i) (u : coordsFor t)
      (hp : p ∈ U i) (hu : u ∈ U t) (here : E i p = q t) (there : E t u = q t)
      (hi : Hit (imageOf i p) p.2 (μ t)) (ht : Hit (imageOf t u) u.2 (μ t)) :
      Bad i p ∧ ∀ (bi : Bad i p) (bt : Bad t u),
        (coeff t u hu t ht bt).trans (lift₀ t u t there) =
        (coeff i p hp t hi bi).trans (lift₀ i p t here) := by
    have pair := retainedProductShift (V := V) (W := W) R hR (q i).1 (q t).1 p u
      (here.trans there.symm)
    have shift : changeTo i t p = u := (change_eq i t p).trans pair.2
    exact retainedChartOverlap (Y := coordsFor t) (W := L (μ t)) (T := N t) (P := Bad i p)
      (fun bi => (coeff i p hp t hi bi).trans (lift₀ i p t here)) shift
      (fun v => v ∈ U t) (fun v => E t v = q t)
      (fun v => Hit (imageOf t v) v.2 (μ t)) (Bad t)
      (fun v hv atv hvHit bv => (coeff t v hv t hvHit bv).trans (lift₀ t v t atv))
      hu there ht
      (fun hv atv hvHit => compat i t (patch i) (patch t) p pair.1 hp hv here atv (μ t) hi hvHit)
  exact retainedAtlasCover (C := fun i => coordsFor i)
    (topC := fun i => retainedProductTopology (q i).1.val W)
    (L := L) (N := N) (Local := Local) (gL := gL) (gN := gN) (gLocal := gLocal)
    S μ q cq E U (fun i => opensAt i (patch i)) origin src center (fun i => contains i (patch i))
    (fun i p t => Hit (imageOf i p) p.2 (μ t)) Bad hit
    cm coeff read lift₀ aligned
    (fun i Z _ y z₀ inside fail cy basePoint hits =>
      stable i (patch i) Z y z₀ inside fail cy (fun v => μ (basePoint v)) hits F)

-- Bind all dependent types and all readings once. The four obligations
-- refer to that same data, including the original relative coefficients.
private structure RetainedProductProblem (Choices : Type*) where
  marks : Prop
  patches : Prop
  compatibility : Prop
  signs : Prop
  result : Choices → Prop
  complete : marks → patches → compatibility → signs → ∃ patch, result patch

private abbrev retainedProblem
    {L : X → Type*} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type*} [gN : ∀ t, AddCommGroup (N t)]
    {Local : (i : B) → coordsFor i → Type*} [gLocal : ∀ i p, AddCommGroup (Local i p)]
    {P : B → Type*} {Frame : X → Type*}
    (S : Atlas (ι := X) L) (μ : B → X)
    (family : ((v : X) → Frame v) → Atlas (ι := X) L)
    (Hit : (I → V) → W → X → Prop) (Bad : (i : B) → coordsFor i → Prop)
    (domain : ∀ i, P i → Set (coordsFor i))
    (coefAt : ∀ i H p, p ∈ domain i H → ∀ v, Hit (imageOf i p) p.2 v → Bad i p → L v ≃+ Local i p)
    (readAt : ∀ i H p, p ∈ domain i H → Bad i p → Local i p ≃+ ℤ)
    (lift₀ : ∀ i p t, (chartFor i) p = q t → Local i p ≃+ N t)
    (changeTo : ∀ i t, coordsFor i → coordsFor t)
    : RetainedProductProblem ((i : B) → P i) where
  marks := Continuous μ ∧ (∀ t, Hit (q t).1.val (q t).2 (μ t)) ∧
    ∃ frames : (∀ v, Nonempty (Frame v)), S = family (fun v => (frames v).some)
  patches := Continuous q ∧
    (∀ i v, Hit (q i).1.val (q i).2 v → Nonempty (P i)) ∧
    (∀ i H, IsOpen (domain i H)) ∧ (∀ i H, (0,(q i).2) ∈ domain i H) ∧
    ∀ i t p, changeTo i t p = (hemisphereChange R (q i).1 (q t).1 p.1,p.2)
  compatibility := ∀ i t (H : P i) (J : P t) (p : coordsFor i), p.1 ∈ hemisphereOverlap R (q i).1 (q t).1 →
      ∀ (hp : p ∈ domain i H) (hv : changeTo i t p ∈ domain t J)
        (here : (chartFor i) p = q t) (there : (chartFor t) (changeTo i t p) = q t)
        (v : X) (hi : Hit (imageOf i p) p.2 v)
        (ht : Hit (imageOf t (changeTo i t p)) (changeTo i t p).2 v),
      ∃ (bi : Bad i p) (bt : Bad t (changeTo i t p)), ∀ w,
        lift₀ i p t here (coefAt i H p hp v hi bi w) =
          lift₀ t (changeTo i t p) t there (coefAt t J (changeTo i t p) hv v ht bt w)
  signs := ∀ i (H : P i) (Z : Type) [TopologicalSpace Z] (y : Z → coordsFor i) (z₀ : Z)
      (inside : ∀ v, y v ∈ domain i H) (fail : ∀ v, Bad i (y v)) (_cy : ContinuousAt y z₀)
      (marks : Z → X) (hits : ∀ v, Hit (imageOf i (y v)) (y v).2 (marks v))
      (F : ∀ v, Frame v) (j : X), marks z₀ ∈ (family F).domain j →
      let localRead := fun v : Z => ((family F).read j (marks v)).symm.trans
        ((coefAt i H (y v) (inside v) (marks v) (hits v) (fail v)).trans
          (readAt i H (y v) (inside v) (fail v)))
      ∀ᶠ v in 𝓝 z₀, localRead v = localRead z₀
  result := fun patch =>
      retainedChartResult (P := fun i => coordsFor i) (topP := fun i => retainedProductTopology (q i).1.val W)
        (L := L) (N := N) (Local := Local) (gL := gL) (gN := gN) (gLocal := gLocal)
        S μ q (fun i => chartFor i) (fun i => domain i (patch i))
        (fun i p t => Hit (imageOf i p) p.2 (μ t)) Bad
        (fun i p hp t => coefAt i (patch i) p hp (μ t))
        (fun i => readAt i (patch i)) lift₀
  complete := by
    rintro ⟨cm,root,frames,atlasEq⟩ ⟨cq,supply,op,center,moveEq⟩ compat stable
    exact retainedProductCover (R := R) (hR := hR) (q := q)
      (L := L) (N := N) (Local := Local) (gL := gL) (gN := gN) (gLocal := gLocal)
      (P := P) (Frame := Frame) S μ cq frames family atlasEq Hit Bad root supply domain op center
      cm coefAt readAt lift₀ changeTo moveEq compat stable

end Products

private abbrev coverTangentNS {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v) := inferInstance

private abbrev coverProductNS {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v × W) := inferInstance

-- Resolve finite dimensionality with an arbitrary inner product space.
-- The product component W need not expose its polynomial coordinates.
private abbrev coverTangentFinite {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (v : ι → V) :
    FiniteDimensional ℝ (EnergyTangentProduct v) := inferInstance

private abbrev coverProductFinite {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (v : ι → V) :
    FiniteDimensional ℝ (EnergyTangentProduct v × W) := inferInstance

section
attribute [local instance 2200] coverTangentNS coverProductNS coverTangentFinite coverProductFinite

-- Resolve the finite Pi and product normed spaces while the column space
-- and the polynomial coefficients are still arbitrary.
private abbrev retainedNormedReading {I J V F Q Y : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (a : I → V) {G : Set (EnergyTangentProduct a × (J → F))}
    {c : EnergyTangentProduct a × (J → F)} {k : ℕ}
    (H : ResidualOrientationCover.Chart Q Y G c k) (pos : 0 < k)
    (p : EnergyTangentProduct a × (J → F))
    (inside : p ∈ H.coordinates.chart.source) (outside : p ∉ G) :
    NormalHomologyCostalk.costalk G p k ≃+ ℤ :=
  H.reading pos p inside outside

-- The smooth mark and the projection to the projective mark space
-- use only continuity on the chosen open set.
private theorem retainedProjectedMark {I J V F Q : Type} {Y : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [TopologicalSpace Y]
    (a : I → V) (mark : EnergyTangentProduct a × (J → F) → Q)
    (U : Set (EnergyTangentProduct a × (J → F))) (op : IsOpen U)
    (sm : ContDiffOn ℝ ∞ mark U) (post : Q → Y) (co : Continuous post)
    (p : EnergyTangentProduct a × (J → F)) (hp : p ∈ U) :
    ContinuousAt (fun u => post (mark u)) p :=
  ContinuousAt.comp (f := mark) (g := post) (x := p)
    co.continuousAt (sm.continuousOn.continuousAt (op.mem_nhds hp))

end

private theorem retainedDegreePos (l : ℕ) : 0 < l+1-l/20 :=
  Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self l 20))

private theorem retainedSize (l : ℕ) (h : 100 ≤ l) :
    (l/20+(l-1-1))+(l+1-l/20) = 2*l-1 := by omega

end

private def generatorRestriction {X : Type*} (W U : Set X) : Set ↥W :=
  (Subtype.val : ↥W → X) ⁻¹' U

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "A₀" => (SparseIntegerCharacters.oldRows z)
local notation "compression" => fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
private abbrev generatorChartGood (a : Sphere) : Set (EnergyTangentProduct a.val × Pol) :=
  {p | ∀ α : Angles,Surjective (compression (energyHemisphereFamily R a.val p.1) p.2 α)}

local notation:max "good" a:max => generatorChartGood
  (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a
local notation "remaining" => remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
private abbrev generatorAmbientGood : Set (Sphere × Pol) :=
  {q | (∀ i, 3 ≤ Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (q.1.val i)).range) ∧
    ∀ angle : Torus (n/20), Surjective (compression q.1.val q.2 angle)}

local notation "ambientGood" => generatorAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (generatorRestriction (X := Sphere × Pol) remaining ambientGood)
local notation:max "hemi" a:max => retainedProductChart (topW := Pi.topologicalSpace) R hR a Pol
local notation "atMark" => fullEnergyMarkedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover ResidualOrientationCover
private abbrev generatorDomain : Set remaining := (trueGood)ᶜ
local notation "Disc" => generatorDomain (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation (E := Nrm x) (V := Old x) (SparseIntegerCharacters.oldRows z) K (Fin mDim) (Fin cDim)
local notation:max "Tangent" a:max => (EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol)
local notation:max "Patch" a:max u:max => EnergyOrientationPatch (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "normalChart" a:max u:max H:max => EnergyOrientationPatch.normChart (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))) ds (fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs
local notation:max "coordinate" a:max u:max H:max => EnergyOrientationPatch.coefficient (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs H
local notation:max "ambient" a:max p:max q:max eq:max op:max => retainedChart (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR a p q eq op cDim
local notation "qAt" => (fun t : Disc => Subtype.val (Subtype.val t))
local notation "centerAt" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "polAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
local notation:max "markAt" basis:max => discriminantMark (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis

section
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

-- Only the chosen normal chart uses the normed-space reading.
private abbrev retainedPatchReading (a : Sphere) (u : Pol) (H : Patch a u)
    (p : Tangent a) (hp : p ∈ H.domain) (bad : p ∉ good a) :
    costalk (good a) p cDim ≃+ ℤ :=
  retainedNormedReading (I := OldLine n) (J := J) (V := EnergyColumnSpace (Nrm x))
    (F := Old x →L[ℝ] Nrm x) (Q := FC) (Y := Mod) a.val
    (G := good a) (c := (0,u)) (k := cDim) (normalChart a u H)
    (retainedDegreePos n) p (H.inside hp) bad

end

local notation:max "patchRead" a:max u:max H:max =>
  retainedPatchReading (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H

local notation "GeneratorAtlas" => @Atlas Mk Mk (inferInstanceAs (TopologicalSpace Mk))
  (fun v : Mk => Orientation v)
  (fun v : Mk => AddSubgroup.toAddCommGroup (Orientation v))
local notation "frameWitness" => NativeOptionalFramesOn.held_mark_frame
  (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s inj η frames hf hs

-- The comparison of the two atlas expressions needs only one unfolding
-- of the native frame construction. It does not inspect a cover witness.
private theorem retainedFrameAtlas_eq :
    let basis : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x)
      (referenceHorizontalNormal_finrank (I := I₀) (n := n) f finrank_euclideanSpace_fin x inj)
    full = markOrientationAtlas (n := n) (h := n-1) (w := 2*n-1) (E := Nrm x) (V := Old x)
      (SparseIntegerCharacters.oldRows z) K basis (fun v : Mk => (frameWitness v).some)
      cDim (retainedSize n hn) := rfl

-- The mark is continuous before a lift or a frame family is chosen.
include hR hf hs frames in
private theorem retainedPatchMark (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) :
    Continuous (markAt basis : Disc → Mk) :=
  mark_continuous (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis
    (energyMarkGraph_closed (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R metric η frames hR hf hs basis)

-- Supply the native domains, readings, lifts and atlas family exactly once.
-- Only the source proof uses the actual choice of frames.
include hR hf hs hn in
private abbrev retainedNativeResult
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (μ : Disc → Mk)
    (S : GeneratorAtlas) (op : IsOpen remaining) :
    RetainedProductProblem ((t : Disc) → Patch (centerAt t) (polAt t)) :=
  retainedProblem (I := OldLine n) (V := EnergyColumnSpace (Nrm x))
    (W := Pol) (topW := Pi.topologicalSpace) (B := ↥(Disc)) (X := Mk)
    (R := R) (hR := hR) (q := qAt)
    (L := fun m₀ : Mk => ↥(Orientation m₀))
    (N := fun t : Disc => ↥(costalk trueGood t.val cDim))
    (Local := fun (i : Disc) (p : Tangent (centerAt i)) => ↥(costalk (good (centerAt i)) p cDim))
    (gL := fun m₀ => AddSubgroup.toAddCommGroup (Orientation m₀))
    (gN := fun t => AddSubgroup.toAddCommGroup (costalk trueGood t.val cDim))
    (gLocal := fun i p => AddSubgroup.toAddCommGroup (costalk (good (centerAt i)) p cDim))
    (P := fun t : Disc => Patch (centerAt t) (polAt t))
    (Frame := fun v : Mk => HeldFrameAt (E := Nrm x) (V := Old x)
      (SparseIntegerCharacters.oldRows z) K v (2*n-1))
    S μ
    (fun F => markOrientationAtlas (n := n) (h := n-1) (w := 2*n-1)
      (E := Nrm x) (V := Old x) (SparseIntegerCharacters.oldRows z) K basis F cDim (retainedSize n hn))
    (fun v w t => atMark v w t) (fun i p => p ∉ good (centerAt i))
    (fun _ H => H.domain)
    (fun i H => coordinate (centerAt i) (polAt i) H)
    (fun i H => patchRead (centerAt i) (polAt i) H)
    (fun i p t eq => ambient (centerAt i) p t.val eq op)
    (fun i t => polynomialChartChange (Z := Pol) R (centerAt i) (centerAt t))

local notation "chartProblem" => retainedNativeResult
  (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs hn

include metric inj η frames in
private theorem retainedNativePatches
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (μ : Disc → Mk)
    (S : GeneratorAtlas) (op : IsOpen remaining) :
    (chartProblem basis μ S op).patches :=
  ⟨retainedNestedProjection (X := Sphere × Pol) remaining Disc,
    (fun t => energy_orientation_patches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
      (centerAt t) (polAt t) hf hs metric hn inj η frames t.val.property),
    (fun _ H => H.opens), (fun _ H => H.contains), (fun _ _ _ => rfl)⟩

private theorem retainedNativeCompatibility
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (μ : Disc → Mk)
    (S : GeneratorAtlas) (op : IsOpen remaining) :
    (chartProblem basis μ S op).compatibility :=
    (fun i t H H' p dom hp hv here there v hitp _ =>
      retained_marked_coefficient_same (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
        t.val op (centerAt i) (centerAt t) hf hs (polAt i) (polAt t) H H' p dom hp hv
        here there v hitp)

private theorem retainedNativeSigns
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (μ : Disc → Mk)
    (S : GeneratorAtlas) (op : IsOpen remaining) :
    (chartProblem basis μ S op).signs :=
    (fun i H Z _ y z₀ inside fail cy marks hits F =>
      EnergyOrientationPatch.sign_locally_constant (X := Z)
        (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R
        (centerAt i) (polAt i) hf hs H y z₀ inside fail cy marks hits basis F (retainedSize n hn))

private theorem retainedNativeMarks :
    let basis : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x)
      (referenceHorizontalNormal_finrank (I := I₀) (n := n) f finrank_euclideanSpace_fin x inj)
    let μ : Disc → Mk := markAt basis
    let S : @Atlas Mk Mk _ (fun m₀ : Mk => Orientation m₀) (fun m₀ : Mk => AddSubgroup.toAddCommGroup (Orientation m₀)) := full
    let op : IsOpen remaining := isOpen_remainingEnergyParameters
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs
    (chartProblem basis μ S op).marks := by
  intro basis μ S op
  exact ⟨retainedPatchMark (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric η frames basis,
    (mark_is_root (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R basis),
    frameWitness,
    (retainedFrameAtlas_eq (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s b hf hs metric hn inj η frames)⟩

/-- A coordinate-free statement of the true change of normal generator
chart. The retained mark is chosen by the original discriminant graph. -/
theorem retained_energy_generator_cover :
    let basis : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x)
      (referenceHorizontalNormal_finrank (I := I₀) (n := n) f finrank_euclideanSpace_fin x inj)
    let μ : Disc → Mk := markAt basis
    let S : @Atlas Mk Mk _ (fun m₀ : Mk => Orientation m₀) (fun m₀ : Mk => AddSubgroup.toAddCommGroup (Orientation m₀)) := full
    let op : IsOpen remaining := isOpen_remainingEnergyParameters
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs
    ∃ (patch : ∀ t : Disc, Patch (centerAt t) (polAt t)), (chartProblem basis μ S op).result patch := by
  intro basis μ S op
  exact (chartProblem basis μ S op).complete
    (retainedNativeMarks (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
    (retainedNativePatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames basis μ S op)
    (retainedNativeCompatibility (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs hn basis μ S op)
    (retainedNativeSigns (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs hn basis μ S op)

#print axioms retainedNestedProjection
#print axioms retainedProjectedMark
#print axioms retainedPatchMark
#print axioms retainedChartNeighborhood
#print axioms retainedSignOnOpen
#print axioms generatorRestriction
#print axioms coverTangentFinite
#print axioms coverProductFinite
#print axioms generatorChartGood
#print axioms generatorAmbientGood
#print axioms generatorDomain
#print axioms retainedDegreePos
#print axioms retainedSize
#print axioms retainedChartOverlap
#print axioms retainedPullbackPrimitive
#print axioms retainedProblem
#print axioms retainedNativeResult
#print axioms retainedNativePatches
#print axioms retainedNativeCompatibility
#print axioms retainedNativeSigns
#print axioms retainedNativeMarks
#print axioms retainedChartResult
#print axioms retainedProductTopology
#print axioms retainedProductChart
#print axioms retainedHemisphereShift
#print axioms retainedProductShift
#print axioms retainedAtlasCover
#print axioms retainedProductCover
#print axioms retainedNormedReading
#print axioms retainedPatchReading
#print axioms retainedLocalMark
#print axioms retainedFrameAtlas_eq
#print axioms retained_energy_generator_cover



end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

