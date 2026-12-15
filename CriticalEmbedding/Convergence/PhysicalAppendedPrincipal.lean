import CriticalEmbedding.Convergence.PhysicalAppendedDoubledSource
import CriticalEmbedding.Convergence.PhysicalSelectedSiteSlot

/-! The fourth single fresh address pays the primary entry with the
same physical positions.  The grid may have folded either sign. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped NNReal Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister


open MeasureTheory
open scoped ComplexConjugate
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1200
set_option Elab.async false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "FRow" => Key →₀ ℤ
open scoped InnerProductSpace


private theorem appended_slot_off {W : QuarticWeight n M} (table : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (z u : X) (j : Fin W.count)
    (realOff : e.symm z ∉ tsupport (W.realField j)) (imagOff : e.symm z ∉ tsupport (W.imagField j)) :
    realVelocityCoefficients table e z u (some j) = 0 := by
  have killed (f : M → Y) (h : e.symm z ∉ tsupport f) : weightChartVelocity e f z u = 0 := by
    have germ : f =ᶠ[nhds (e.symm z)] (fun _ ↦ (0:Y)) := notMem_tsupport_iff_eventuallyEq.mp h
    have eq := germ.mfderiv_eq (I := IM) (I' := IY)
    change (mfderiv IM IY f (e.symm z)) (inverseChartTangent e z u) = 0
    rw [eq]
    simp
  have re := killed _ realOff
  have im := killed _ imagOff
  apply Prod.ext <;> ext c <;>
    simp [realVelocityCoefficients,weightFourierVelocity,weightRealSlot,weightImagSlot,demodulatedVelocity,re,im]

private theorem appended_real_average (a b c : ℂ) (t : ℝ) :
    (a*((t:ℂ)*(b+c)/2)).re = (t*(a*b).re+t*(a*c).re)/2 := by
  have split : a*((t:ℂ)*(b+c)/2) = ((t/2:ℝ):ℂ)*(a*b+a*c) := by push_cast; ring
  rw [split]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero]
  ring


section Support
variable {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
variable {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
variable (Z : ∀ i : I₁, Fin (points i) → angle i → FixedGaussianMaterial (show MixedPhysicalSite (ℕ ⊕ ℕ) L n M from base))
    (jac α : ∀ i, Fin (points i) → ℝ) (intensity : ∀ i, Fin (points i) → angle i → ℝ)

/-- Even for a discarded aperture, both germs vanish off the actual
placed body rather than merely at a single evaluation point. -/
theorem selected_slot_support (width : ℝ)
    (slot : Fin (selectedSiteRegister atoms Z jac α intensity width).weight.count) :
    let B := selectedSiteMaterial atoms Z α slot
    FreshRegister.body (selectedSiteRegister atoms Z jac α intensity width) slot ⊆
      B.chart.symm '' B.body := by
  intro B
  let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm slot
  let i := node.1.1
  let t := node.1.2
  let Q := atoms i t
  let a := node.2.2
  let g := Real.sqrt (Q.weight a)
  let h := Real.sqrt (jac i t*((α i t)^2*intensity i t (Q.point a)))
  have scale (F : M → Y) (hf : tsupport F ⊆ B.chart.symm '' B.body) :
      tsupport (g • (h • F)) ⊆ B.chart.symm '' B.body :=
    (tsupport_smul_subset_right (fun _ : M => g) (h • F)).trans
      ((tsupport_smul_subset_right (fun _ : M => h) F).trans hf)
  exact union_subset (scale _ B.real_spec.2.1) (scale _ B.imag_spec.2.1)


/-- Build the local cover on the actual sampled bodies. The count
argument remains visible so this cover may use a genuine prepaid rank
bound instead of the cardinality of the entire registration. -/
def selected_relay_cover (width : ℝ) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (rate loss : ℝ≥0) (number : ∀ b z, z ∈ base.obs b →
      ((activeIntegerPacketModes base.chart
        (fun a : Fin (Fintype.card (selectedSiteLayout atoms)) ↦ (selectedSiteMaterial atoms Z α a).source)
        (fun a ↦ (selectedSiteMaterial atoms Z α a).body) b z).card:ℝ) ≤
      (rate:ℝ)*base.amplitude^(-(loss:ℝ))) :
    MixedPrimaryCover (base.withMaterialPhases (phase ∘ Sum.swap) (wave ∘ Sum.swap))
      (selectedSiteRegister atoms Z jac α intensity width) where
  source a := (selectedSiteMaterial atoms Z α a).source
  body a := (selectedSiteMaterial atoms Z α a).body
  primary a := .inl a.val
  closed a := (selectedSiteMaterial atoms Z α a).closedBody
  realBody a := Set.subset_union_left.trans (selected_slot_support atoms Z jac α intensity width a)
  imagBody a := Set.subset_union_right.trans (selected_slot_support atoms Z jac α intensity width a)
  label _ := Or.inl rfl
  countRate := rate
  loss := loss
  count := number

/-- This version is local to the observer transport theorem. Its count
N is *not* a width-independent price. -/
def selected_observer_cover (width : ℝ) (phase : Key → M → ℝ) (wave : Key → ℝ) :
    MixedPrimaryCover (base.withMaterialPhases (phase ∘ Sum.swap) (wave ∘ Sum.swap))
      (selectedSiteRegister atoms Z jac α intensity width) :=
  selected_relay_cover atoms Z jac α intensity width phase wave
    (Fintype.card (selectedSiteLayout atoms)) 0 (by
      intro b z _
      let active := activeIntegerPacketModes base.chart
        (fun a : Fin (Fintype.card (selectedSiteLayout atoms)) ↦ (selectedSiteMaterial atoms Z α a).source)
        (fun a ↦ (selectedSiteMaterial atoms Z α a).body) b z
      have le : active.card ≤ Fintype.card (selectedSiteLayout atoms) := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ active
      simpa only [NNReal.coe_zero,neg_zero,Real.rpow_zero,mul_one,NNReal.coe_natCast] using
        (show (active.card:ℝ) ≤ (Fintype.card (selectedSiteLayout atoms):ℝ) from by exact_mod_cast le))

end Support

variable [DecidableEq L] [CompactSpace M] {Cut : Type*} [Fintype Cut]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
local notation "live" => site.withMaterialPhases phase wave

/-- Charge the actual fourth table with the solution of the isolated
primary problem. The phase here is positive even on a retained negative
representative, exactly as in the real fourth grid entry. -/
theorem appended_principal (U V Z A C : Weight)
    (first : ∀ i j, U.label i (.inr j) = 0)
    (second : ∀ i j, V.label i (.inr j) = 0)
    (third : ∀ i j, Z.label i (.inr j) = 0)
    (named : ∀ i, A.label i = Finsupp.single (.inl i.val) 1)
    (uses : (live).uses C ((live).forcing U (secondary A) U 1))
    (G : RegisteredGridSpectrum (live) U (V.appendModes (secondary A)) (Z.appendModes C) 2 Cut)
    (a : Fin G.count) (slot : Fin A.weight.count)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (o : L) (K Ω : Set X) (source : X → ℝ) :
    let c := mixedGridCell G.labels a
    let m := mixedGridLabel G.labels a
    let s := Finsupp.single (Sum.inr slot.val : Key) (2 : ℤ)
    let t := Finsupp.single (Sum.inl slot.val : Key) (2 : ℤ)
    let e := (live).chart o
    let tab := A.carriers ((relayed (live)).phase o) ((relayed (live)).wavelength o)
    let rows := quarticFoldedSourceRows j tab tab tab e e t 0 source
    (m = s ∨ m = -s) →
    FreshRegister.body A slot ⊆ e.symm '' K →
    K ⊆ e.target ∩ Ω →
    (∀ y ∈ K, source y = G.partition c (e.symm y)) →
    ∀ b z, z ∈ ((live).chart b).target → ∀ u v,
      (materialIntegerPhase s ((live).phase b) ((live).wavelength b) z *
        observedIntegerPrincipal e ((live).chart b) Ω (integerReturnPrincipal j rows) u v z).re =
      (G.entry a b z u v + G.entry a b z v u)/2 := by
  classical
  intro c m s t e tab rows orient placed inside mask b z hz u v
  let ob := (live).chart b
  let x := ob.symm z
  let y := e x
  let J := fderiv ℝ ((e : M → X) ∘ (ob.symm : X → M)) z
  let p := materialIntegerPhase s ((live).phase b) ((live).wavelength b) z
  let P := V.appendModes (secondary A)
  let Q := Z.appendModes C
  let f := fun u v ↦ foldedIntegerSource ((live).forcing U P Q 2 b u v z) s
  have entry (u v : X) : G.entry a b z u v = G.partition c x * (p * f u v).re :=
    RegisteredGridSpectrum.oriented_entry site phase wave G a s orient b z u v hz
  have support (u v : X) (nz : f u v ≠ 0) : x ∈ e.source ∧ y ∈ Ω ∧ y ∈ K := by
    have active : x ∈ FreshRegister.body A slot := by
      by_contra off
      have read := (appended_read (live) U V Z A C first second third named uses slot b z u v).trans
        (primary_reading (relayed (live)) A b z u v named slot)
      let T := WeightCarrierTable.integer A.weight A.label ((relayed (live)).phase b)
        ((relayed (live)).wavelength b)
      have kill := appended_slot_off T ob z u slot (fun h ↦ off (Or.inl h)) (fun h ↦ off (Or.inr h))
      apply nz
      refine read.trans ?_
      change squareRead (realVelocityCoefficients T ob z u (some slot)) _ = 0
      rw [kill]
      simp [squareRead]
    obtain ⟨r,hr,eq⟩ := placed active
    have here : r ∈ e.target ∧ r ∈ Ω := inside hr
    have back : e.symm r = x := eq
    have same : y = r := (congrArg e back.symm).trans (e.right_inv here.1)
    rw [same, ← back]
    exact ⟨e.map_target here.1, here.2, hr⟩
  rw [entry u v, entry v u]
  by_cases h : z ∈ integerModeSolveOverlap e ((live).chart b) Ω
  · have hit : x ∈ e.source := h.1.2
    have target : y ∈ e.target := e.map_source hit
    have idNear : ((e : M → X) ∘ (e.symm : X → M)) =ᶠ[𝓝 y] id :=
      (show EqOn ((e : M → X) ∘ (e.symm : X → M)) id e.target from
        fun t ht ↦ e.right_inv ht).eventuallyEq_of_mem (e.open_target.mem_nhds target)
    have idJ (t : X) : fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y t = t := by
      rw [idNear.fderiv_eq, fderiv_id] <;> rfl
    have compare (u v : X) : f u v =
        foldedIntegerSource ((relayed (live)).forcing A A A 0 o (J u) (J v) y) t := by
      have eq : (live).forcing U P Q 2 b u v z =
          (live).forcing U P Q 2 o (J u) (J v) y :=
        (live).forcing_chart_transition U P Q 2 b o z u v hz hit
          (U.materialAgreement_of_pullback site phase wave hz hit)
          (fun _ ↦ P.materialAgreement_of_pullback site phase wave hz hit)
          (fun _ ↦ Q.materialAgreement_of_pullback site phase wave hz hit)
      exact (congrArg (fun k => foldedIntegerSource k s) eq).trans
        (appended_read (live) U V Z A C first second third named uses slot o y (J u) (J v))
    have principal : integerReturnPrincipal j rows (J u) (J v) y =
        (source y : ℂ) * (f u v + f v u) / 2 := by
      rw [compare u v, compare v u]
      have read := quarticFoldedSourceRows_principal j tab tab tab e e t 0 source y (J u) (J v)
      change integerReturnPrincipal j rows (J u) (J v) y = _ at read
      have sameChart : (relayed (live)).chart o = e := rfl
      simpa only [MixedPhysicalSite.forcing, sameChart, idJ, Function.comp_apply,
        e.right_inv target, tab] using read
    have back : e.symm y = x := e.left_inv hit
    have price (u v : X) : source y * (p*f u v).re = G.partition c x * (p*f u v).re := by
      by_cases off : f u v = 0
      · simp [off]
      · rw [mask y (support u v off).2.2, back]
    simp only [observedIntegerPrincipal, if_pos h]
    change (p * integerReturnPrincipal j rows (J u) (J v) y).re = _
    rw [principal, appended_real_average, price u v, price v u]
  · have vanished (u v : X) : f u v = 0 := by
      by_contra active
      obtain ⟨here, there, _⟩ := support u v active
      exact h ⟨⟨hz, here⟩, there⟩
    simp [observedIntegerPrincipal, h, vanished]


/-- Single-site specialization to the very sampler used by the
Schwartz solver, with the unaltered positive representative. -/
theorem appended_selected_read {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}
    {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*} [∀ i, MeasurableSpace (angle i)]
    {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (Z : ∀ i, Fin (points i) → angle i → FixedGaussianMaterial site)
    (jac α : ∀ i, Fin (points i) → ℝ) (power : ℝ)
    (bill : ∀ i, Fin (points i) → angle i → ℝ) (width : ℝ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) («D» : MixedIntegerWord Key L S F n q)
    (U V Z₀ C : Weight)
    (first : ∀ i b, U.label i (.inr b) = 0)
    (second : ∀ i b, V.label i (.inr b) = 0)
    (third : ∀ i b, Z₀.label i (.inr b) = 0) :
    let cost := fun i t θ => power*bill i t θ
    let A := selectedSiteRegister atoms Z jac α cost width
    let W := secondary A
    (live).uses C ((live).forcing U W U 1) →
    ∀ (G : RegisteredGridSpectrum (live) U (V.appendModes W) (Z₀.appendModes C) 2 Cut)
      (a : Fin G.count) (slot : Fin A.weight.count) (mask : X → ℝ)
      (data : QuarticComponentData n L G.count),
    let B := selectedSiteMaterial atoms Z α slot
    let s := Finsupp.single (Sum.inr slot.val : Key) (2 : ℤ)
    let word₀ := «D».withFoldedSource j (live) U (V.appendModes W) (Z₀.appendModes C) 2 mask
    let e := (live).chart «D».source
    «D».source = B.source →
    «D».label = s →
    (mixedGridLabel G.labels a = s ∨ mixedGridLabel G.labels a = -s) →
    (∀ y ∈ B.body, mask y = G.partition (mixedGridCell G.labels a) (e.symm y)) →
    (∀ b, data.carrier b a = materialIntegerPhase s ((live).phase b) ((live).wavelength b)) →
    (∀ b, data.principal b a = observedIntegerPrincipal e ((live).chart b) e.target
      (integerReturnPrincipal j word₀.forcing)) →
    G.reads data a := by
  intro cost A W uses G a slot mask data B s word₀ e owner label orient masked carrier principal
  have named : ∀ i, A.label i = Finsupp.single (.inl i.val) 1 := fun _ => rfl
  have chart : e = B.chart := congrArg site.chart owner
  have placed : FreshRegister.body A slot ⊆ e.symm '' B.body := by
    rw [chart]
    exact selected_slot_support atoms Z jac α cost width slot
  have inside : B.body ⊆ e.target ∩ e.target := by
    rw [chart]
    exact subset_inter B.target B.target
  have read := appended_principal site phase wave U V Z₀ A C first second third named uses
    G a slot j «D».source B.body e.target mask orient placed inside masked
  have paired := (appended_word (F:=F) (q:=q) (live) U V Z₀ A C first second third named
    uses slot j «D» mask (p:=2) (.inl rfl) label).1
  intro b z hz u v
  have link : word₀.forcing =
      ((relayedWord «D» slot.val 2).withFoldedSource j (relayed (live)) A A A 0 mask).forcing :=
    paired
  rw [carrier b,principal b,link]
  exact read b z hz u v

#print axioms selected_slot_support
#print axioms selected_relay_cover
#print axioms selected_observer_cover
#print axioms appended_principal
#print axioms appended_selected_read
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
