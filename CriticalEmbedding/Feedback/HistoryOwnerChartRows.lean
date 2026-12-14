import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-! # The actual grid source in the chart of its retained letter

The cell that counts a letter need not be the chart on which that
letter is affine. Keep its cell, partition, integer label and original
source rows. Pull both slots of those rows to the chosen solving chart,
and return the same strain and field to each original observer.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers CriticalEmbedding.Phase1
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

section Entries
variable {κ idx Cut : Type*} [DecidableEq κ] [Fintype Cut]
  {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum L U V Z i Cut)

/-- Read the same physical partition and source in any solving chart. -/
def RegisteredGridSpectrum.historyOwnerEntry (owner : idx) (a : Fin G.count) (z u v : X) : ℝ :=
  let c := mixedGridCell G.labels a
  let l := mixedGridLabel G.labels a
  G.partition c ((L.chart owner).symm z) *
    (materialIntegerPhase l (L.phase owner) (L.wavelength owner) z *
      foldedIntegerSource (L.forcing U V Z i owner u v z) l).re

/-- The actual original-cell rows, with two Jacobians into the independent solving chart. -/
def RegisteredGridSpectrum.historyOwnerRows
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (owner : idx) (a : Fin G.count) :=
  let c := mixedGridCell G.labels a
  let r := G.origin c
  let e := L.chart owner
  quarticFoldedSourceRows tensor (U.carriers (L.phase r) (L.wavelength r))
    (V.carriers (L.phase r) (L.wavelength r)) (Z.carriers (L.phase r) (L.wavelength r))
    e (L.chart r) (mixedGridLabel G.labels a) i (fun x => G.partition c (e.symm x))
end Entries

section Material
variable {κ idx Cut : Type*} [DecidableEq κ] [Fintype Cut]
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)

private theorem history_material_phase_transport (l : κ →₀ ℤ) (a b : idx) (z : X)
    (hit : (site.chart a).symm z ∈ (site.chart b).source) :
    materialIntegerPhase l ((site.withMaterialPhases phase wave).phase a) ((site.withMaterialPhases phase wave).wavelength a) z =
      materialIntegerPhase l ((site.withMaterialPhases phase wave).phase b) ((site.withMaterialPhases phase wave).wavelength b)
        ((site.chart b) ((site.chart a).symm z)) := by
  unfold materialIntegerPhase
  apply Finset.prod_congr rfl
  intro k _
  change Complex.exp (Complex.I*((phase k ((site.chart a).symm z)/wave k:ℝ):ℂ))^(l k) =
    Complex.exp (Complex.I*((phase k ((site.chart b).symm
      ((site.chart b) ((site.chart a).symm z)))/wave k:ℝ):ℂ))^(l k)
  rw [(site.chart b).left_inv hit]

private theorem history_forcing_transport (a b : idx) (z u v : X)
    (seen : z ∈ (site.chart a).target)
    (hit : (site.chart a).symm z ∈ (site.chart b).source) :
    let R := (site.chart b : M → X) ∘ ((site.chart a).symm : X → M)
    (site.withMaterialPhases phase wave).forcing U V Z i a u v z =
      (site.withMaterialPhases phase wave).forcing U V Z i b (fderiv ℝ R z u) (fderiv ℝ R z v) (R z) := by
  exact (site.withMaterialPhases phase wave).forcing_chart_transition U V Z i a b z u v seen hit
    (U.materialAgreement_of_pullback site phase wave seen hit)
    (fun _ => V.materialAgreement_of_pullback site phase wave seen hit)
    (fun _ => Z.materialAgreement_of_pullback site phase wave seen hit)

/-- The original entry is intrinsic on an observed chart. If its
partition is active, its original source chart is supplied by carries. -/
theorem RegisteredGridSpectrum.history_entry_on_chart (a : Fin G.count)
    (b : idx) (z u v : X) (seen : z ∈ (site.chart b).target) :
    G.entry a b z u v = G.historyOwnerEntry b a z u v := by
  let c := mixedGridCell G.labels a
  let l := mixedGridLabel G.labels a
  let r := G.origin c
  let R := (site.chart r : M → X) ∘ ((site.chart b).symm : X → M)
  let J := fderiv ℝ R z
  change G.partition c ((site.chart b).symm z) *
      (materialIntegerPhase l ((site.withMaterialPhases phase wave).phase r) ((site.withMaterialPhases phase wave).wavelength r) (R z) *
        foldedIntegerSource ((site.withMaterialPhases phase wave).forcing U V Z i r (J u) (J v) (R z)) l).re =
    G.partition c ((site.chart b).symm z) *
      (materialIntegerPhase l ((site.withMaterialPhases phase wave).phase b) ((site.withMaterialPhases phase wave).wavelength b) z *
        foldedIntegerSource ((site.withMaterialPhases phase wave).forcing U V Z i b u v z) l).re
  by_cases off : G.partition c ((site.chart b).symm z) = 0
  · simp only [off,zero_mul]
  have hit : (site.chart b).symm z ∈ (site.chart r).source := (G.carries c _ off).1
  rw [← history_material_phase_transport site phase wave l b r z hit,
    ← history_forcing_transport site phase wave b r z u v seen hit]

/-- An arbitrary solving owner reads the same entry with both actual Jacobians. -/
theorem RegisteredGridSpectrum.history_entry_owner (a : Fin G.count)
    (owner b : idx) (z u v : X) (seen : z ∈ (site.chart b).target)
    (active : (site.chart b).symm z ∈ (site.chart owner).source) :
    let R := (site.chart owner : M → X) ∘ ((site.chart b).symm : X → M)
    let J := fderiv ℝ R z
    G.entry a b z u v = G.historyOwnerEntry owner a (R z) (J u) (J v) := by
  intro R J
  rw [RegisteredGridSpectrum.history_entry_on_chart site phase wave G a b z u v seen]
  dsimp only [RegisteredGridSpectrum.historyOwnerEntry,Function.comp_apply]
  rw [(site.chart owner).left_inv active,
    history_material_phase_transport site phase wave (mixedGridLabel G.labels a) b owner z active,
    history_forcing_transport site phase wave b owner z u v seen active]

/-- The folded original rows give the same symmetric source in the
letter chart. No original-cell chart assumption is added at zero mass. -/
theorem RegisteredGridSpectrum.history_owner_principal
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (owner : idx) (a : Fin G.count)
    (z u v : X) (seen : z ∈ (site.chart owner).target) :
    let p := materialIntegerPhase (mixedGridLabel G.labels a) ((site.withMaterialPhases phase wave).phase owner)
      ((site.withMaterialPhases phase wave).wavelength owner) z
    (p * integerReturnPrincipal tensor (G.historyOwnerRows tensor owner a) u v z).re =
      (G.historyOwnerEntry owner a z u v + G.historyOwnerEntry owner a z v u)/2 := by
  intro p
  let c := mixedGridCell G.labels a
  let l := mixedGridLabel G.labels a
  let r := G.origin c
  let e := site.chart owner
  let ob := site.chart r
  let R := (ob : M → X) ∘ (e.symm : X → M)
  let J := fderiv ℝ R z
  let mask := fun y : X => G.partition c (e.symm y)
  let f := fun s t => foldedIntegerSource ((site.withMaterialPhases phase wave).forcing U V Z i owner s t z) l
  have raw := quarticFoldedSourceRows_principal tensor
    (U.carriers ((site.withMaterialPhases phase wave).phase r) ((site.withMaterialPhases phase wave).wavelength r))
    (V.carriers ((site.withMaterialPhases phase wave).phase r) ((site.withMaterialPhases phase wave).wavelength r))
    (Z.carriers ((site.withMaterialPhases phase wave).phase r) ((site.withMaterialPhases phase wave).wavelength r)) e ob l i mask z u v
  change integerReturnPrincipal tensor (G.historyOwnerRows tensor owner a) u v z =
    (mask z : ℂ) * (foldedIntegerSource ((site.withMaterialPhases phase wave).forcing U V Z i r (J u) (J v) (R z)) l +
      foldedIntegerSource ((site.withMaterialPhases phase wave).forcing U V Z i r (J v) (J u) (R z)) l)/2 at raw
  have actual : integerReturnPrincipal tensor (G.historyOwnerRows tensor owner a) u v z =
      (mask z : ℂ)*(f u v+f v u)/2 := by
    by_cases off : mask z = 0
    · simpa only [off,Complex.ofReal_zero,zero_mul,zero_div] using raw
    have hit : e.symm z ∈ ob.source := (G.carries c _ off).1
    rw [← history_forcing_transport site phase wave owner r z u v seen hit,
      ← history_forcing_transport site phase wave owner r z v u seen hit] at raw
    exact raw
  change _ = (mask z * (p*f u v).re + mask z * (p*f v u).re)/2
  have split : p*((mask z:ℂ)*(f u v+f v u)/2) =
      ((mask z/2:ℝ):ℂ)*(p*f u v+p*f v u) := by push_cast; ring
  rw [actual,split]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero]
  ring

/-- The actual symbols give every observation, including outside the
solving domain. The original partition support supplies that domain;
the exterior conclusion is proved by its zero value. -/
theorem RegisteredGridSpectrum.history_owner_symbols
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (owner : idx) (a : Fin G.count)
    (Ω : Set X) (target : Ω ⊆ (site.chart owner).target)
    (carried : tsupport (G.partition (mixedGridCell G.labels a) : M → ℝ) ⊆
      (site.chart owner).symm '' Ω) :
    let e := site.chart owner
    let carrier := materialIntegerPhase (mixedGridLabel G.labels a)
      ((site.withMaterialPhases phase wave).phase owner) ((site.withMaterialPhases phase wave).wavelength owner)
    let row := integerReturnPrincipal tensor (G.historyOwnerRows tensor owner a)
    (∀ b z, ‖observedIntegerCarrier e (site.chart b) Ω carrier z‖ = 1) ∧
    ∀ b z, z ∈ (site.chart b).target → ∀ u v : X,
      (observedIntegerCarrier e (site.chart b) Ω carrier z *
        observedIntegerPrincipal e (site.chart b) Ω row u v z).re =
      (G.entry a b z u v+G.entry a b z v u)/2 := by
  intro e carrier row
  constructor
  · intro b z
    by_cases hit : z ∈ integerModeSolveOverlap e (site.chart b) Ω
    · simp only [observedIntegerCarrier,if_pos hit]
      exact materialIntegerPhase_unit _ _ _ _
    · simp only [observedIntegerCarrier,if_neg hit,norm_one]
  intro b z seen u v
  let ob := site.chart b
  let R := (e : M → X) ∘ (ob.symm : X → M)
  let J := fderiv ℝ R z
  by_cases hit : z ∈ integerModeSolveOverlap e (site.chart b) Ω
  · simp only [observedIntegerCarrier,observedIntegerPrincipal,if_pos hit]
    rw [RegisteredGridSpectrum.history_entry_owner site phase wave G a owner b z u v seen hit.1.2,
      RegisteredGridSpectrum.history_entry_owner site phase wave G a owner b z v u seen hit.1.2]
    exact RegisteredGridSpectrum.history_owner_principal site phase wave G tensor owner a
      (R z) (J u) (J v) (e.map_source hit.1.2)
  have off : G.partition (mixedGridCell G.labels a) ((site.chart b).symm z) = 0 := by
    by_contra nz
    obtain ⟨x,hx,back⟩ := carried (subset_tsupport
      (G.partition (mixedGridCell G.labels a) : M → ℝ) nz)
    have active : ob.symm z ∈ e.source := by
      rw [← back]
      exact e.map_target (target hx)
    have inside : R z ∈ Ω := by
      change e (ob.symm z) ∈ Ω
      rwa [← back,e.right_inv (target hx)]
    exact hit ⟨⟨seen,active⟩,inside⟩
  have zeroEntry (s t : X) : G.entry a b z s t = 0 := by
    change G.partition (mixedGridCell G.labels a) ((site.chart b).symm z) * _ = 0
    rw [off,zero_mul]
  simp only [observedIntegerCarrier,observedIntegerPrincipal,if_neg hit,
    zeroEntry u v,zeroEntry v u,mul_zero,Complex.zero_re,zero_add,zero_div]

private theorem history_metric_deriv_strain (F W : M → Y)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (sW : ContMDiff IM 𝓘(ℝ,Y) ∞ W)
    (σ : ℝ) (ob : OpenPartialHomeomorph M X) (u v z : X) :
    deriv (fun t : ℝ => quarticPacketComponent ob u v
      (inducedMetric (I:=IM) (fun x => F x+t • W x)) z) 0 / σ =
      quarticPacketComponent ob u v (linearStrain (I:=IM) σ F W) z := by
  change _ = σ⁻¹ * metricCrossTerm (I:=IM) F W (ob.symm z)
    (inverseChartTangent ob z u) (inverseChartTangent ob z v)
  rw [← deriv_actual_metric_path F W sF sW,div_eq_mul_inv,mul_comm]
  <;> rfl

/-- The actual return fields and normalized strain cross the same two
charts. Every differentiated order pays the original transition price
and the original ratio of widths, including the two varying Jacobians. -/
theorem RegisteredGridSpectrum.history_owner_cost (owner : idx)
    (a : Fin G.count) (P : QuarticModeField n M) (m : ℕ)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField)
    (Ω samples : Set X) (op : IsOpen Ω) (sub : samples ⊆ Ω)
    (target : Ω ⊆ (site.chart owner).target)
    (b : idx) (z : X) (hz : z ∈ site.obs b)
    (active : (site.chart b).symm z ∈ (site.chart owner).symm '' samples)
    (d : Pos) (T C D₀ fee price : ℝ) (hT : 1 ≤ T) (nn : 0 ≤ C)
    (transition : ∀ p, 1 ≤ p → p ≤ m+3 →
      ‖iteratedFDeriv ℝ p (((site.chart owner) : M → X) ∘ (site.chart b).symm) z‖ ≤ T^p)
    (err : X → ChartForm X) (regular : ContDiffOn ℝ ∞ err Ω)
    (actual : ∀ x ∈ Ω, ∀ u v : X,
      quarticPacketComponent (site.chart owner) u v
        (linearStrain (I:=IM) site.σ site.reference P.realField) x -
      (G.historyOwnerEntry owner a x u v + G.historyOwnerEntry owner a x v u)/2 = err x u v)
    (jets : ∀ q ≤ m, ∀ u v : X, ForcingJet q d Ω samples (fun x => err x u v) (C*‖u‖*‖v‖))
    (fields : ∀ x ∈ samples, NativePacketBound (site.chart owner) x (m+2) site.δ P.realField D₀ ∧
      NativePacketBound (site.chart owner) x (m+2) site.δ P.imagField D₀)
    (move : packetTransitionPrice T (m+2) * D₀ ≤ fee)
    (pay : ∀ k ≤ m, packetTransportPrice T k * ((max 1 (site.δ/(d:ℝ)))^k*C) ≤ price) :
    NativePacketBound (site.chart b) z (m+2) site.δ P.realField fee ∧
    NativePacketBound (site.chart b) z (m+2) site.δ P.imagField fee ∧
    ∀ k ≤ m, ∀ u v : X, Nonempty (QuarticComponentJet (fun y =>
      deriv (fun t : ℝ => quarticPacketComponent (site.chart b) u v
        (inducedMetric (I:=IM) (fun x => site.reference x+t • P.realField x)) y) 0 / site.σ -
      (G.entry a b y u v+G.entry a b y v u)/2)
        z k site.δ (price*(‖u‖*‖v‖))) := by
  let e := site.chart owner
  let ob := site.chart b
  let R := (e : M → X) ∘ (ob.symm : X → M)
  have he : e ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) _ _
  have ho : ob ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) _ _
  have seen : z ∈ ob.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  obtain ⟨x,hx,back⟩ := active
  have hc : ob.symm z ∈ e.source := by
    change e.symm x = ob.symm z at back
    rw [← back]
    exact e.map_target (target (sub hx))
  have sampled : R z ∈ samples := by
    change e.symm x = ob.symm z at back
    change e (ob.symm z) ∈ samples
    rwa [← back,e.right_inv (target (sub hx))]
  have hd : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have small : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have transfer (f : M → Y) (hf : ContMDiff IM 𝓘(ℝ,Y) ∞ f)
      (src : NativePacketBound e (R z) (m+2) site.δ f D₀) :
      NativePacketBound ob z (m+2) site.δ f fee := by
    have h := nativePacketBound_chart_transition e ob he ho f hf z seen hc (m+2) site.δ hd.le
      small T D₀ hT transition src
    exact ⟨h.1.trans move,fun j hj => (h.2 j hj).trans move⟩
  obtain ⟨left,right⟩ := fields _ sampled
  refine ⟨transfer _ P.realSmooth left,transfer _ smooth right,?_⟩
  intro k hk u v
  let A := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  have opened : IsOpen A := ob.isOpen_inter_preimage_symm e.open_source
  have reg : ContDiffOn ℝ ∞ R A := maximalTransition_contDiffOn he ho
  let O := A ∩ R ⁻¹' Ω
  have openO : IsOpen O := reg.continuousOn.isOpen_inter_preimage opened op
  have mem : z ∈ O := ⟨⟨seen,hc⟩,sub sampled⟩
  have inc : O ⊆ A := inter_subset_left
  have maps : MapsTo R O Ω := fun _ hy => hy.2
  let B := fun y => (err (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y)
  have regB := chartForm_pullback_contDiffOn (regular.comp (reg.mono inc) maps)
    (((contDiffOn_infty_iff_fderiv_of_isOpen opened).mp reg).2.mono inc)
  have eq : EqOn (fun y => deriv (fun t : ℝ => quarticPacketComponent ob u v
      (inducedMetric (I:=IM) (fun x => site.reference x+t • P.realField x)) y) 0 / site.σ -
      (G.entry a b y u v+G.entry a b y v u)/2) (fun y => B y u v) O := by
    intro y hy
    dsimp only
    rw [history_metric_deriv_strain site.reference P.realField site.smooth P.realSmooth,
      quarticPacketComponent_chart_transition e ob he ho _ y u v hy.1.1 hy.1.2,
      RegisteredGridSpectrum.history_entry_owner site phase wave G a owner b y u v hy.1.1 hy.1.2,
      RegisteredGridSpectrum.history_entry_owner site phase wave G a owner b y v u hy.1.1 hy.1.2]
    exact actual _ (maps hy) _ _
  refine ⟨⟨O,openO,mem,?_,?_⟩⟩
  · exact ((((regB.clm_apply contDiffOn_const).clm_apply contDiffOn_const).congr eq).of_le
      (by simp)) z mem
  · rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k mem,iteratedFDerivWithin_of_isOpen k openO mem]
    let r := max 1 (site.δ/(d:ℝ))
    have hr : 0 ≤ r := le_trans zero_le_one (le_max_left _ _)
    have source (q : ℕ) (hq : q ≤ k) (s t : X) :
        site.δ^q * ‖iteratedFDeriv ℝ q (fun y => err y s t) (R z)‖ ≤ r^k*C*‖s‖*‖t‖ := by
      have h := ForcingJet.change_width (v:=⟨site.δ,hd⟩) (jets q (hq.trans hk) s t) le_rfl
        (Subset.refl Ω) (Subset.refl samples)
      have bound := h.budget.2.2 q le_rfl (R z) sampled
      change _ ≤ r^q*(C*‖s‖*‖t‖) at bound
      exact bound.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (show 1 ≤ r from le_max_left _ _) hq) (by positivity)).trans_eq (by ring))
    exact (packetTransport_chart_jet op openO R (reg.mono inc) maps err regular z mem
      k site.δ T (r^k*C) hd small (zero_le_one.trans hT) (by positivity)
      (fun p hp hpk => transition p hp (by omega)) source u v).trans
        (mul_le_mul_of_nonneg_right (pay k hk) (mul_nonneg (norm_nonneg u) (norm_nonneg v)))

#print axioms RegisteredGridSpectrum.history_entry_on_chart
#print axioms RegisteredGridSpectrum.history_entry_owner
#print axioms RegisteredGridSpectrum.history_owner_principal
#print axioms RegisteredGridSpectrum.history_owner_symbols
#print axioms RegisteredGridSpectrum.history_owner_cost
end Material
end CriticalEmbedding.Convergence
