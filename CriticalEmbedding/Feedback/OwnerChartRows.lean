import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-! Transport the exact signed row and its strain error from the owner chart. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers CriticalEmbedding.Phase1
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

/-- The physical path used by ModeReady differentiates to the same
normalized strain that the ordinary solver reads. -/
theorem registered_metric_deriv_strain (F U : M → Y)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (σ : ℝ) (ob : OpenPartialHomeomorph M X) (u v z : X) :
    deriv (fun t : ℝ => quarticPacketComponent ob u v
      (inducedMetric (I:=IM) (fun x => F x + t • U x)) z) 0 / σ =
      quarticPacketComponent ob u v (linearStrain (I:=IM) σ F U) z := by
  change _ = σ⁻¹ * metricCrossTerm (I:=IM) F U (ob.symm z)
    (inverseChartTangent ob z u) (inverseChartTangent ob z v)
  rw [← deriv_actual_metric_path F U sF sU,div_eq_mul_inv,mul_comm]
  <;> rfl

section
variable {κ idx Cut : Type*} [DecidableEq κ] [Fintype Cut]
  {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum L U V Z i Cut)

local notation:max "ownerAt" a:arg => G.origin (mixedGridCell G.labels a)

/-- The very same partition and folded coefficient as in the observed
entry, evaluated before applying either transition vector. -/
def RegisteredGridSpectrum.registeredOwnerEntry (a : Fin G.count) (z u v : X) : ℝ :=
  let c := mixedGridCell G.labels a
  let l := mixedGridLabel G.labels a
  let r := G.origin c
  G.partition c ((L.chart r).symm z) *
    (materialIntegerPhase l (L.phase r) (L.wavelength r) z *
      foldedIntegerSource (L.forcing U V Z i r u v z) l).re

/-- The two rows used in the integer return problem. The cutoff is
the original partition in the coordinates that carry this letter. -/
def RegisteredGridSpectrum.registeredOwnerRows
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (a : Fin G.count) :=
  let c := mixedGridCell G.labels a
  let r := G.origin c
  let e := L.chart r
  quarticFoldedSourceRows j (U.carriers (L.phase r) (L.wavelength r))
    (V.carriers (L.phase r) (L.wavelength r)) (Z.carriers (L.phase r) (L.wavelength r))
    e e (mixedGridLabel G.labels a) i (fun x => G.partition c (e.symm x))

/-- No chart change, phase or factor of two is missing when the
ordinary solver reads the stress dual in the owning coordinates. -/
theorem RegisteredGridSpectrum.registered_owner_principal
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (a : Fin G.count) (z : X)
    (hz : z ∈ (L.chart (ownerAt a)).target) (u v : X) :
    let r := ownerAt a
    let p := materialIntegerPhase (mixedGridLabel G.labels a) (L.phase r) (L.wavelength r) z
    (p * integerReturnPrincipal j (G.registeredOwnerRows j a) u v z).re =
      (G.registeredOwnerEntry a z u v + G.registeredOwnerEntry a z v u)/2 := by
  intro r p
  let e := L.chart r
  let c := mixedGridCell G.labels a
  let l := mixedGridLabel G.labels a
  let mask := fun y : X => G.partition c (e.symm y)
  let f := fun s t => foldedIntegerSource (L.forcing U V Z i r s t z) l
  have idNear : ((e : M → X) ∘ (e.symm : X → M)) =ᶠ[𝓝 z] id :=
    (show EqOn ((e : M → X) ∘ (e.symm : X → M)) id e.target from
      fun x hx => e.right_inv hx).eventuallyEq_of_mem (e.open_target.mem_nhds hz)
  have idJ (t : X) : fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) z t = t := by
    rw [idNear.fderiv_eq,fderiv_id] <;> rfl
  have actual : integerReturnPrincipal j (G.registeredOwnerRows j a) u v z =
      (mask z : ℂ) * (f u v + f v u) / 2 := by
    have read := quarticFoldedSourceRows_principal j (U.carriers (L.phase r) (L.wavelength r))
      (V.carriers (L.phase r) (L.wavelength r)) (Z.carriers (L.phase r) (L.wavelength r))
      e e l i mask z u v
    change integerReturnPrincipal j (G.registeredOwnerRows j a) u v z = _ at read
    simpa only [f,MixedPhysicalSite.forcing,idJ,Function.comp_apply,e.right_inv hz] using read
  change _ = (mask z * (p * f u v).re + mask z * (p * f v u).re)/2
  have split : p*((mask z:ℂ)*(f u v+f v u)/2) =
      ((mask z/2:ℝ):ℂ)*(p*f u v+p*f v u) := by push_cast; ring
  rw [actual,split]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero]
  ring

#print axioms RegisteredGridSpectrum.registered_owner_principal

theorem RegisteredGridSpectrum.entry_registered_owner (a : Fin G.count)
    (b : idx) (z u v : X) (active : (L.chart b).symm z ∈ (L.chart (ownerAt a)).source) :
    let e := L.chart (ownerAt a)
    let R := (e : M → X) ∘ ((L.chart b).symm : X → M)
    let J := fderiv ℝ R z
    G.entry a b z u v = G.registeredOwnerEntry a (R z) (J u) (J v) := by
  intro e R J
  dsimp only [RegisteredGridSpectrum.entry, RegisteredGridSpectrum.registeredOwnerEntry,
    J, R, e, Function.comp_apply]
  rw [(L.chart (ownerAt a)).left_inv active]

/-- Transfer both fields and the actual normalized discrepancy at a
sampled point. Only fixed-slot jets in the owning chart are needed.
The error pays for two varying Jacobians, including at order zero. -/
theorem RegisteredGridSpectrum.registered_owner_cost
    (a : Fin G.count) (P : QuarticModeField n M) (m : ℕ)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField)
    (Ω samples : Set X) (op : IsOpen Ω) (sub : samples ⊆ Ω)
    (target : Ω ⊆ (L.chart (ownerAt a)).target)
    (b : idx) (z : X) (hz : z ∈ L.obs b)
    (active : (L.chart b).symm z ∈ (L.chart (ownerAt a)).symm '' samples)
    (d : Pos) (T C D₀ fee price : ℝ) (hT : 1 ≤ T) (nn : 0 ≤ C)
    (transition : ∀ p, 1 ≤ p → p ≤ m+3 →
      ‖iteratedFDeriv ℝ p (((L.chart (ownerAt a)) : M → X) ∘ (L.chart b).symm) z‖ ≤ T^p)
    (err : X → ChartForm X) (regular : ContDiffOn ℝ ∞ err Ω)
    (actual : ∀ x ∈ Ω, ∀ u v : X,
      quarticPacketComponent (L.chart (ownerAt a)) u v
        (linearStrain (I:=IM) L.σ L.reference P.realField) x -
      (G.registeredOwnerEntry a x u v + G.registeredOwnerEntry a x v u)/2 = err x u v)
    (jets : ∀ q ≤ m, ∀ u v : X, ForcingJet q d Ω samples (fun x => err x u v) (C*‖u‖*‖v‖))
    (fields : ∀ x ∈ samples, NativePacketBound (L.chart (ownerAt a)) x (m+2) L.δ P.realField D₀ ∧
      NativePacketBound (L.chart (ownerAt a)) x (m+2) L.δ P.imagField D₀)
    (move : packetTransitionPrice T (m+2) * D₀ ≤ fee)
    (pay : ∀ k ≤ m, packetTransportPrice T k * ((max 1 (L.δ/(d:ℝ)))^k*C) ≤ price) :
    NativePacketBound (L.chart b) z (m+2) L.δ P.realField fee ∧
    NativePacketBound (L.chart b) z (m+2) L.δ P.imagField fee ∧
    ∀ k ≤ m, ∀ u v : X, Nonempty (QuarticComponentJet (fun y =>
      deriv (fun t : ℝ => quarticPacketComponent (L.chart b) u v
        (inducedMetric (I:=IM) (fun x => L.reference x + t • P.realField x)) y) 0 / L.σ -
      (G.entry a b y u v + G.entry a b y v u)/2)
        z k L.δ (price * (‖u‖*‖v‖))) := by
  let e := L.chart (ownerAt a)
  let ob := L.chart b
  let R := (e : M → X) ∘ (ob.symm : X → M)
  have he : e ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _
  have ho : ob ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _
  have seen : z ∈ ob.target := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  obtain ⟨x,hx,back⟩ := active
  have hc : ob.symm z ∈ e.source := by
    change e.symm x = ob.symm z at back
    rw [← back]
    exact e.map_target (target (sub hx))
  have sampled : R z ∈ samples := by
    change e.symm x = ob.symm z at back
    change e (ob.symm z) ∈ samples
    rwa [← back,e.right_inv (target (sub hx))]
  have hd : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have small : L.δ ≤ 1 := Real.rpow_le_one L.positive.le L.small L.exponent_nonneg
  have transfer (f : M → Y) (hf : ContMDiff IM 𝓘(ℝ,Y) ∞ f)
      (src : NativePacketBound e (R z) (m+2) L.δ f D₀) :
      NativePacketBound ob z (m+2) L.δ f fee := by
    have h := nativePacketBound_chart_transition e ob he ho f hf z seen hc (m+2) L.δ hd.le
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
      (inducedMetric (I:=IM) (fun x => L.reference x + t • P.realField x)) y) 0 / L.σ -
      (G.entry a b y u v + G.entry a b y v u)/2) (fun y => B y u v) O := by
    intro y hy
    dsimp only
    rw [registered_metric_deriv_strain L.reference P.realField L.smooth P.realSmooth,
      quarticPacketComponent_chart_transition e ob he ho _ y u v hy.1.1 hy.1.2,
      G.entry_registered_owner a b y u v hy.1.2,G.entry_registered_owner a b y v u hy.1.2]
    exact actual _ (maps hy) _ _
  refine ⟨⟨O,openO,mem,?_,?_⟩⟩
  · exact ((((regB.clm_apply contDiffOn_const).clm_apply contDiffOn_const).congr eq).of_le
      (by simp)) z mem
  · rw [eq.iteratedFDerivWithin (𝕜 := ℝ) k mem,iteratedFDerivWithin_of_isOpen k openO mem]
    let r := max 1 (L.δ/(d:ℝ))
    have hr : 0 ≤ r := le_trans zero_le_one (le_max_left _ _)
    have source (q : ℕ) (hq : q ≤ k) (s t : X) :
        L.δ^q * ‖iteratedFDeriv ℝ q (fun y => err y s t) (R z)‖ ≤ r^k*C*‖s‖*‖t‖ := by
      have h := ForcingJet.change_width (v:=⟨L.δ,hd⟩) (jets q (hq.trans hk) s t) le_rfl
        (Subset.refl Ω) (Subset.refl samples)
      have bound := h.budget.2.2 q le_rfl (R z) sampled
      change _ ≤ r^q*(C*‖s‖*‖t‖) at bound
      exact bound.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (show 1 ≤ r from le_max_left _ _) hq) (by positivity)).trans_eq (by ring))
    exact (packetTransport_chart_jet op openO R (reg.mono inc) maps err regular z mem
      k L.δ T (r^k*C) hd small (zero_le_one.trans hT) (by positivity)
      (fun p hp hpk => transition p hp (by omega)) source u v).trans
        (mul_le_mul_of_nonneg_right (pay k hk) (mul_nonneg (norm_nonneg u) (norm_nonneg v)))

#print axioms RegisteredGridSpectrum.entry_registered_owner
#print axioms RegisteredGridSpectrum.registered_owner_cost
end

/-- The ordinary solver uses x = c + d y. Return to the chart variable
without dropping the factor two or the homogeneous drift. -/
theorem registered_harmonic_offset_parts (F U V : M → Y) (σ : ℝ)
    (e : OpenPartialHomeomorph M X) (Ω : Set X) (c : X) {d : ℝ} (hd : 0 < d)
    (carrier : X → ℂ) (row rem rowDrift homDrift : X → X → X → ℂ)
    (residual : ∀ y u v : X,
      let x := c+d • y
      x ∈ Ω →
      let strain := fun f => quarticPacketComponent e u v (linearStrain (I:=IM) σ F f) x
      (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row u v x =
        2*carrier x*rem u v y + carrier x*rowDrift u v x - 2*homDrift u v x) :
    let kernel := fun u v x => 2*carrier x*rem u v (d⁻¹ • (x-c))
    let drift := fun u v x => carrier x*rowDrift u v x - 2*homDrift u v x
    ∀ x ∈ Ω, ∀ u v : X,
      let strain := fun f => quarticPacketComponent e u v (linearStrain (I:=IM) σ F f) x
      (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row u v x =
        kernel u v x + drift u v x := by
  intro kernel drift x hx u v strain
  let y := d⁻¹ • (x-c)
  have back : c+d • y = x := by
    dsimp only [y]
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    abel
  have got := residual y u v (by rwa [back])
  rw [back] at got
  exact got.trans (add_sub_assoc _ _ _)

/-- Transport both slots by the derivative of the owner chart composed
with the observer inverse. Off the overlap the actual metric path has
zero derivative, by the support of its real field. -/
theorem registered_observed_harmonic_parts
    (F U V : M → Y) (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (σ : ℝ) (e ob : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (ho : ob ∈ maximalAtlas IM ∞ M)
    (Ω : Set X) (inside : Ω ⊆ e.target) (placed : tsupport U ⊆ e.symm '' Ω)
    (carrier : X → ℂ) (row kernel drift : X → X → X → ℂ)
    (actual : ∀ x ∈ Ω, ∀ u v : X,
      let strain := fun f => quarticPacketComponent e u v (linearStrain (I:=IM) σ F f) x
      (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row u v x =
        kernel u v x + drift u v x)
    (u v z : X) (hz : z ∈ ob.target) :
    deriv (fun t : ℝ => quarticPacketComponent ob u v
      (inducedMetric (I:=IM) (fun x => F x + t • U x)) z) 0 / σ -
      (observedIntegerCarrier e ob Ω carrier z * observedIntegerPrincipal e ob Ω row u v z).re =
      (observedIntegerPrincipal e ob Ω kernel u v z +
        observedIntegerPrincipal e ob Ω drift u v z).re := by
  by_cases hit : z ∈ integerModeSolveOverlap e ob Ω
  · let x := e (ob.symm z)
    let J := fderiv ℝ ((e : M → X) ∘ (ob.symm : X → M)) z
    have move : quarticPacketComponent ob u v (linearStrain (I:=IM) σ F U) z =
        quarticPacketComponent e (J u) (J v) (linearStrain (I:=IM) σ F U) x :=
      quarticPacketComponent_chart_transition e ob he ho (linearStrain (I:=IM) σ F U)
        z u v hz hit.1.2
    rw [registered_metric_deriv_strain F U sF sU,move]
    simp only [observedIntegerCarrier,observedIntegerPrincipal,if_pos hit]
    change quarticPacketComponent e (J u) (J v) (linearStrain (I:=IM) σ F U) x -
      (carrier x*row (J u) (J v) x).re = (kernel (J u) (J v) x + drift (J u) (J v) x).re
    have real := congrArg Complex.re (actual x hit.2 (J u) (J v))
    simpa only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero] using real
  · have outside : ob.symm z ∉ tsupport U := by
      intro active
      obtain ⟨x,hx,back⟩ := placed active
      have seen : ob.symm z ∈ e.source := by rw [← back]; exact e.map_target (inside hx)
      have here : e (ob.symm z) ∈ Ω := by rw [← back,e.right_inv (inside hx)]; exact hx
      exact hit ⟨⟨hz,seen⟩,here⟩
    have dead : deriv (fun t : ℝ => quarticPacketComponent ob u v
        (inducedMetric (I:=IM) (fun x => F x + t • U x)) z) 0 = 0 :=
      quarticMetricPath_off_support F U (ob.symm z) outside
        (inverseChartTangent ob z u) (inverseChartTangent ob z v)
    rw [dead]
    simp [observedIntegerCarrier,observedIntegerPrincipal,hit]

/-- Only the two transported complex jets and the movement estimate
remain to be priced. The real residual identity is derived on every
observer, including points outside the solving overlap. -/
theorem RegisteredGridSpectrum.modeReady_of_owner_parts
    {κ idx Cut : Type*} [DecidableEq κ] [Fintype Cut]
    {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (a : Fin G.count)
    (P : QuarticModeField n M) (m : ℕ) (hw : data.wavelength a ≠ 0)
    (hc : ∀ b y, data.carrier b a y ≠ 0)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (Ω : Set X) (inside : Ω ⊆ e.target) (placed : tsupport P.realField ⊆ e.symm '' Ω)
    (carrier : X → ℂ) (row kernel drift : X → X → X → ℂ)
    (matched : ∀ b y, y ∈ (L.chart b).target → ∀ u v,
      (data.carrier b a y * data.principal b a u v y).re =
        (observedIntegerCarrier e (L.chart b) Ω carrier y *
          observedIntegerPrincipal e (L.chart b) Ω row u v y).re)
    (actual : ∀ x ∈ Ω, ∀ u v : X,
      let strain := fun f => quarticPacketComponent e u v
        (linearStrain (I:=IM) L.σ L.reference f) x
      (strain P.realField : ℂ)+Complex.I*(strain P.imagField : ℂ)-carrier x*row u v x =
        kernel u v x + drift u v x)
    (move : ∀ b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z (m+2) L.δ P.realField (data.packetValue b z a))
    (jets : ∀ b z, z ∈ L.obs b → ∀ k ≤ m, ∀ u v : X,
      ∃ (O : Set X) (d₁ d₂ : Pos) (p q : ℝ),
        IsOpen O ∧ z ∈ O ∧
        ForcingJet k d₁ O {z} (observedIntegerPrincipal e (L.chart b) Ω kernel u v) p ∧
        ForcingJet k d₂ O {z} (observedIntegerPrincipal e (L.chart b) Ω drift u v) q ∧
        (max 1 (L.δ/(d₁:ℝ)))^k * (‖Complex.reCLM‖*p) +
          (max 1 (L.δ/(d₂:ℝ)))^k * (‖Complex.reCLM‖*q) ≤
            data.packetError b z k a * (‖u‖*‖v‖)) :
    data.ModeReady L.chart L.obs L.reference L.σ L.δ m a P := by
  apply G.modeReady_of_harmonic_parts data a P m hw hc move
  intro b z hz k hk u v
  let ob := L.chart b
  have ho : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have seen : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
  obtain ⟨O,d₁,d₂,p,q,op,hit,left,right,pay⟩ := jets b z hz k hk u v
  have trim {d : Pos} {f : X → ℂ} {C : ℝ} (jet : ForcingJet k d O {z} f C) :
      ForcingJet k d (O ∩ ob.target) {z} f C :=
    ⟨jet.smooth.mono inter_subset_left,jet.budget.1.mono inter_subset_left,jet.budget.2.1,
      fun j hj y hy => jet.budget.2.2 j hj y hy⟩
  refine ⟨O ∩ ob.target,observedIntegerPrincipal e ob Ω kernel u v,
    observedIntegerPrincipal e ob Ω drift u v,d₁,d₂,p,q,op.inter ob.open_target,
    ⟨hit,seen⟩,?_,trim left,trim right,pay⟩
  intro y hy
  rw [matched b y hy.2 u v]
  exact registered_observed_harmonic_parts L.reference P.realField P.imagField
    L.smooth P.realSmooth L.σ e ob he ho Ω inside placed carrier row kernel drift actual u v y hy.2

#print axioms registered_metric_deriv_strain
#print axioms registered_harmonic_offset_parts
#print axioms registered_observed_harmonic_parts
#print axioms RegisteredGridSpectrum.modeReady_of_owner_parts
end CriticalEmbedding.Convergence
end
