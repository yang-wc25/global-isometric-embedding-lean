import CriticalEmbedding.Convergence.PhysicalGaussianSelectorPrice
import CriticalEmbedding.Convergence.PhysicalMissingRectangle
import CriticalEmbedding.Convergence.PhysicalGridCutoffJets

/-! Pull the measured rectangles back to one selected, masked Gaussian occurrence. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped NNReal Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] {Θ J : Type*}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1200


local notation "Pos" => {s : ℝ // 0 < s}
local notation "UnitWidth" => (⟨1,one_pos⟩ : Pos)
set_option Elab.async false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The true cell masks at both charged bands share one early price.
The mask spacing b is √(h^e), NOT the smaller centre-to-centre spacing
d·h^β. On each individual grid its packet width d is at most b. -/
theorem selected_owner_mask [CompactSpace M] [DecidableEq L]
    (atlas : BufferedScalarAtlas L n M) (N : ℕ) :
    ∃ C₀ : ℝ≥0, ∀ (h e β : ℝ), 0 < h → h ≤ 1 → 0 ≤ e → 0 ≤ β →
      ∀ (x : Fin 2 → ℝ), (∀ t, x t = e ∨ x t = e+2*β) →
      ∀ (c : L → X) (s : Pos), (s:ℝ) ≤ 1 →
      ∀ (o : L → X) (b : Pos), (b:ℝ) = Real.sqrt (h^e) →
      ∀ (t : Fin 2) (d : Pos), (d:ℝ) = Real.sqrt (h^(x t)) →
      ∀ (i : L) (m : Fin n → ℤ) (Ω : Set X),
      let chart := atlas.nativeCharts c s i
      let B := physicalGridSourceBody atlas c s o b i m
      let χ := nativeGridMaskExtension atlas c s o b i m
      IsOpen Ω → Ω ⊆ chart.target → B ⊆ Ω →
      (d:ℝ) ≤ b ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ B ∧
        ForcingJet N d Ω (tsupport χ) χ (C₀:ℝ) := by
  obtain ⟨C₀,buy⟩ := exists_physicalGridMask_prices atlas N
  refine ⟨C₀,?_⟩
  intro h e β pos small en bn x band c s hs o b wb t d wd i m Ω chart B χ op target sample
  have hb : (b:ℝ) ≤ 1 := by
    rw [wb]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one pos.le small en)).trans_eq Real.sqrt_one
  have ex : e ≤ x t := by rcases band t with a | a <;> linarith
  have hd : (d:ℝ) ≤ b := by
    rw [wd,wb]
    exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge pos small ex)
  obtain ⟨compact,obs,_⟩ := physicalGridSourceBody_spec atlas c s o b i m hs
  obtain ⟨support,smooth,same⟩ := nativeGridMaskExtension_spec atlas c s o b i m hs
  have inside : tsupport χ ⊆ Ω := support.trans sample
  have jet := buy c s hs o b hb d i m Ω (tsupport χ) op target inside (support.trans obs)
  refine ⟨hd,smooth,compact.of_isClosed_subset (isClosed_tsupport _) support,support,?_⟩
  have localJet := ForcingJet.congr (g:=χ) op inside jet (fun z hz ↦ (same z (target hz)).eq_of_nhds)
  simpa only [max_eq_left ((div_le_one b.property).mpr hd),one_pow,one_mul] using localJet
#print axioms selected_owner_mask

/-- The installed phase extension is affine only on the material body.
The equality below uses no extrapolation across the boundary. -/
theorem selected_owner_letter {base : Site} (T : FixedGaussianMaterial base)
    (φ : X → ℝ) (same : φ = T.extension.phase ∘ (T.chart.symm : X → M)) :
    EqOn φ (GaussianPrimary.phase T.frequency T.center) T.body := by
  intro z hz
  rw [same]
  exact T.extension.agrees (T.extension.bodyIn hz)

/-- On a doubled primary label, changing the phase off the actual body
cannot change either quadrature: both original derivatives vanish there. -/
theorem selected_owner_pair {base : Site} (Z : Θ → FixedGaussianMaterial base)
    (jac α : ℝ) (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ) (i : J)
    (hj : 0 ≤ jac) (hi : ∀ θ, 0 ≤ intensity θ) (hw : ∀ l, 0 ≤ weight l)
    {S F : Type*} {q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (site flat : Site) (U : Weight) (named : ∀ l, U.label l = Finsupp.single (.inl l.val) 1)
    (slot : Fin U.weight.count) («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (mask : X → ℝ) :
    let T := Z (pick i)
    let V := freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight
    let o := «D».source
    let k : Key := .inl slot.val
    let W := «D».withFoldedSource j site U U U 0 mask
    let W₀ := «D».withFoldedSource j flat U U U 0 mask
    U.weight.realField slot = V.realPosition i → U.weight.imagField slot = V.imagPosition i →
    tsupport mask ⊆ T.chart.target →
    site.chart o = T.chart → flat.chart o = T.chart →
    (weight i*(jac*(α^2*intensity (pick i))) ≠ 0 → site.wavelength o k = flat.wavelength o k ∧
      EqOn (site.phase o k) (flat.phase o k) T.body) →
    W.forcing = W₀.forcing := by
  intro T V o k W W₀ re im inside owner second matching
  let m : Key →₀ ℤ := Finsupp.single k 1
  let φ := fun (b : Site) ↦ materialIntegerPhase m (b.phase o) (b.wavelength o)
  have support : m.support = {k} := by simp [m]
  have read (z : X) (s : S) :
      ((W.forcing.1 z s:ℂ)+Complex.I*(W.forcing.2 z s:ℂ)) =
       (W₀.forcing.1 z s:ℂ)+Complex.I*(W₀.forcing.2 z s:ℂ) := by
    have a := (selected_primary_joint Z jac α intensity pick weight i hj hi hw j site U named
      slot «D» dbl mask (by change tsupport mask ⊆ (site.chart o).target; rwa [owner]) z s re im owner).2
    have b := (selected_primary_joint Z jac α intensity pick weight i hj hi hw j flat U named
      slot «D» dbl mask (by change tsupport mask ⊆ (flat.chart o).target; rwa [second]) z s re im second).2
    let mass := weight i*(jac*(α^2*intensity (pick i)))
    let val := fun r : Site ↦ (mass:ℂ)*((mask z:ℂ)*
      squareStress j (recoveredPair (φ r z) (fderiv ℝ T.nativeReal z) (fderiv ℝ T.nativeImag z)) s/2)
    have eq : val site = val flat := by
      by_cases paid : mass = 0
      · simp [val,paid]
      obtain ⟨wave,letter⟩ := matching paid
      have symbol : recoveredPair (φ site z) (fderiv ℝ T.nativeReal z) (fderiv ℝ T.nativeImag z) =
          recoveredPair (φ flat z) (fderiv ℝ T.nativeReal z) (fderiv ℝ T.nativeImag z) := by
        by_cases active : z ∈ T.body
        · have ph : φ site z = φ flat z := by
            change (∏ l ∈ m.support,
                Complex.exp (Complex.I*(((site.phase o l z/site.wavelength o l:ℝ):ℂ)))^(m l)) =
              (∏ l ∈ m.support,
                Complex.exp (Complex.I*(((flat.phase o l z/flat.wavelength o l:ℝ):ℂ)))^(m l))
            simp only [support,Finset.prod_singleton,letter active,wave]
          rw [ph]
        · have rr : z ∉ tsupport T.nativeReal := fun hz ↦ active (T.native_support.1 hz)
          have ii : z ∉ tsupport T.nativeImag := fun hz ↦ active (T.native_support.2 hz)
          apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro u <;>
            simp [recoveredPair,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
              (notMem_tsupport_iff_eventuallyEq.mp rr).fderiv_eq (𝕜:=ℝ),
              (notMem_tsupport_iff_eventuallyEq.mp ii).fderiv_eq (𝕜:=ℝ)]
      dsimp only [val]
      rw [symbol]
    have both := a.trans (eq.trans b.symm)
    simpa only [div_mul_cancel₀ _ (show (2:ℂ) ≠ 0 by norm_num)] using
      congrArg (fun v : ℂ ↦ v*2) both
  apply Prod.ext
  · funext z
    ext s
    simpa using congrArg Complex.re (read z s)
  · funext z
    ext s
    simpa using congrArg Complex.im (read z s)
#print axioms selected_owner_pair

/-- Unprojected profiles at all points of the chart, also off the closed
mask support. This is used at one order higher than the projected cost. -/
theorem selected_history_ambient {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (N : ℕ) (B : ℝ≥0) (γ value μ : ℝ) (pos : 0 < γ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {Mbase Lbase Θ₀ J₀ F : Type*} {q : ℕ} [Fintype Lbase] [TopologicalSpace Mbase]
        [ChartedSpace X Mbase] [IsManifold 𝓘(ℝ,X) ∞ Mbase] [T2Space Mbase]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {base : MixedPhysicalSite Key Lbase n Mbase}
        (Z : Θ₀ → FixedGaussianMaterial base)
      (supply : ∀ θ y,
        ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • (Z θ).realShape z)
          ((B:ℝ)*Real.exp (-γ*‖y‖^2)) ∧
        ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • (Z θ).imagShape z)
          ((B:ℝ)*Real.exp (-γ*‖y‖^2)))
      (jac α : ℝ) (intensity : Θ₀ → ℝ) (pick : J₀ → Θ₀) (weight : J₀ → ℝ)
      (hj : 0 ≤ jac) (hi : ∀ t, 0 ≤ intensity t) (hw : ∀ r, 0 ≤ weight r)
      (i : J₀) (site : MixedPhysicalSite Key Lbase n Mbase) (U : MixedPhysicalWeight Key n Mbase) (named : ∀ h, U.label h = Finsupp.single (.inl h.val) 1)
      (slot : Fin U.weight.count) («D» : MixedIntegerWord Key Lbase S F n q)
      (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
      (Ω : Set X) (op : IsOpen Ω) (mask : X → ℝ),
    let T := Z (pick i)
    let center := T.center
    let ξ := T.frequency
    let d := T.width
    let V := freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight
    let mass := weight i * (jac*(α^2*intensity (pick i)))
    let o := «D».source
    let e := site.chart o
    let k : Key := .inl slot.val
    let W := «D».withFoldedSource j site U U U 0 mask
    (d:ℝ) ≤ 1 → ‖ξ‖ ≤ value → Ω ⊆ e.target → e = T.chart →
    (mass ≠ 0 → site.wavelength o k = (d:ℝ)^2 ∧
      EqOn (site.phase o k) (GaussianPrimary.phase ξ center) T.body) →
    ForcingJet N d Ω (tsupport mask) mask μ → tsupport mask ⊆ Ω →
    U.weight.realField slot = V.realPosition i → U.weight.imagField slot = V.imagPosition i →
    ∀ Z₀ ⊆ Ω, ForcingJet N d Ω Z₀ W.forcing.1 (K*mass) ∧
      ForcingJet N d Ω Z₀ W.forcing.2 (K*mass) := by
  let κ := registeredDualPrice j
  let bound := (2:ℝ)^N*μ*(κ*((2:ℝ)^N*(B:ℝ)^2*(1+(2:ℝ)^N*value)^2))
  refine ⟨max 0 bound,le_max_left _ _,?_⟩
  intro Mbase Lbase Θ₀ J₀ F q _ _ _ _ _ _ _ base Z supply jac α intensity pick weight hj hi hw
    i site U named slot «D» dbl Ω op mask T center ξ d V mass o e k W
    width freq target observe matching mprice body realF imagF Z₀ inside
  let ρ := Real.sqrt (weight i) * Real.sqrt (jac*(α^2*intensity (pick i)))
  have positions := selected_history_positions Z jac α intensity pick weight N 0
    pos (B:=B) supply i
  have atlas : e ∈ maximalAtlas 𝓘(ℝ,X) ∞ Mbase :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart «D».source) (site.center _) site.scale
  have hI : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ (U.weight.imagField slot) := by
    rw [imagF]; exact V.imagSmooth i
  have hR : EqOn (U.weight.realField slot ∘ (e.symm : X → Mbase)) (ρ • T.nativeReal) Ω := by
    intro z hz
    have htz : z ∈ T.chart.target := observe ▸ target hz
    rw [realF,observe]
    exact positions.1 htz
  have hImag : EqOn (U.weight.imagField slot ∘ (e.symm : X → Mbase)) (ρ • T.nativeImag) Ω := by
    intro z hz
    have htz : z ∈ T.chart.target := observe ▸ target hz
    rw [imagF,observe]
    exact positions.2.1 htz
  let flat := site.withMaterialPhases (fun _ x ↦ GaussianPrimary.phase ξ center (e x))
    (fun _ ↦ (d:ℝ)^2)
  have linear : EqOn (flat.phase o k) (GaussianPrimary.phase ξ center) e.target := by
    intro z hz
    change GaussianPrimary.phase ξ center (e (e.symm z)) = _
    rw [e.right_inv hz]
  have same : W.forcing = («D».withFoldedSource j flat U U U 0 mask).forcing := by
    refine selected_owner_pair Z jac α intensity pick weight i hj hi hw j site flat U named
      slot «D» dbl mask realF imagF ?_ observe observe ?_
    · rw [←observe]
      exact body.trans target
    · intro paid
      obtain ⟨wave,letter⟩ := matching paid
      refine ⟨wave,?_⟩
      intro z hz
      have h : z ∈ e.target := by rw [observe]; exact T.extension.domainIn (T.extension.bodyIn hz)
      exact (letter hz).trans (linear h).symm
  have jets (v : X → Y)
      (src : ∀ y : X, ForcingJet (N+1) UnitWidth univ {y}
        (fun u ↦ GaussianPrimary.envelope u • v u) ((B:ℝ)*Real.exp (-γ*‖y‖^2))) :
      ForcingJet (N+1) UnitWidth univ (GaussianPrimary.offset center d '' Z₀)
          (fun u ↦ GaussianPrimary.envelope u • v u) (B:ℝ) := by
    refine ⟨(src 0).smooth,(src 0).budget.1,B.property,?_⟩
    intro k' hk y _
    exact ((src y).budget.2.2 k' hk y (mem_singleton y)).trans
      (mul_le_of_le_one_right B.property (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos.le) (sq_nonneg _))))
  have maskjet : ForcingJet N d Ω Z₀ mask μ := by
    refine ⟨mprice.smooth,mprice.budget.1,mprice.budget.2.1,?_⟩
    intro l hl z hz
    by_cases live : z ∈ tsupport mask
    · exact mprice.budget.2.2 l hl z live
    · have dead : mask =ᶠ[𝓝 z] (0 : X → ℝ) := notMem_tsupport_iff_eventuallyEq.mp live
      rw [(dead.iteratedFDeriv ℝ l).eq_of_nhds]
      exact ((show ForcingJet N d Ω Z₀ (0 : X → ℝ) 0 from ForcingJet.zero).budget.2.2 l hl z hz).trans
        mprice.budget.2.1
  have paid := sampled_ambient j flat U named slot «D» dbl N d Ω univ Z₀ op isOpen_univ inside
    center ξ T.realShape T.imagShape ρ (B:ℝ) (fun _ _ ↦ mem_univ _)
    (jets T.realShape (fun y ↦ (supply (pick i) y).1))
    (jets T.imagShape (fun y ↦ (supply (pick i) y).2))
    mask maskjet width hI (body.trans target) atlas target rfl
    (fun _ hz ↦ linear (target hz)) hR hImag
  have live : 0 ≤ mass := mul_nonneg (hw i) (mul_nonneg hj (mul_nonneg (sq_nonneg _) (hi _)))
  have sameMass : |ρ|^2 = mass := by
    dsimp only [ρ,mass]
    rw [sq_abs,mul_pow,Real.sq_sqrt (hw i),Real.sq_sqrt
      (mul_nonneg hj (mul_nonneg (sq_nonneg _) (hi _)))]
  let fee := |ρ| *(B:ℝ)*(1+(2:ℝ)^N*‖ξ‖)
  have price : (2:ℝ)^N*μ*(κ*((2:ℝ)^N*fee*fee)) ≤ max 0 bound*mass := by
    have vp : 0 ≤ value := (norm_nonneg _).trans freq
    have mp := mprice.budget.2.1
    have kp : 0 ≤ κ := registeredDualPrice_nonneg j
    calc
      _ = (2:ℝ)^N*μ*(κ*((2:ℝ)^N* |ρ|^2*(B:ℝ)^2*(1+(2:ℝ)^N*‖ξ‖)^2)) := by unfold fee; ring
      _ ≤ (2:ℝ)^N*μ*(κ*((2:ℝ)^N* |ρ|^2*(B:ℝ)^2*(1+(2:ℝ)^N*value)^2)) := by gcongr
      _ = bound*mass := by rw [sameMass]; unfold bound; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) live
  rw [same]
  exact ⟨⟨paid.2.1,paid.2.1.of_le (by simp),paid.1.trans price,
      fun l hl z hz ↦ (paid.2.2.2.2 l hl z hz).1.trans price⟩,
    ⟨paid.2.2.1,paid.2.2.1.of_le (by simp),paid.1.trans price,
      fun l hl z hz ↦ (paid.2.2.2.2 l hl z hz).2.trans price⟩⟩
#print axioms selected_history_ambient

/-- Same measured source, same recovered pair, and one preselected
charge paid by its literal joint gain. No positive gain floor is used. -/
theorem selected_history_rectangles {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (N p : ℕ) (B : ℝ≥0) (γ value μ A : ℝ) (pos : 0 < γ) :
    ∃ full gain : ℝ, 0 ≤ full ∧ 0 ≤ gain ∧
      ∀ {Mbase Lbase Θ₀ J₀ F : Type*} {q : ℕ} [Fintype Lbase] [TopologicalSpace Mbase]
        [ChartedSpace X Mbase] [IsManifold 𝓘(ℝ,X) ∞ Mbase] [T2Space Mbase]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {base : MixedPhysicalSite Key Lbase n Mbase}
        (Z : Θ₀ → FixedGaussianMaterial base)
      (supply : ∀ θ y,
        ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • (Z θ).realShape z)
          ((B:ℝ)*Real.exp (-γ*‖y‖^2)) ∧
        ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • (Z θ).imagShape z)
          ((B:ℝ)*Real.exp (-γ*‖y‖^2)))
      (jac α : ℝ) (intensity : Θ₀ → ℝ) (pick : J₀ → Θ₀) (weight : J₀ → ℝ)
      (hj : 0 ≤ jac) (hi : ∀ t, 0 ≤ intensity t) (hw : ∀ r, 0 ≤ weight r)
      (i : J₀) (site : MixedPhysicalSite Key Lbase n Mbase) (U : MixedPhysicalWeight Key n Mbase) (named : ∀ h, U.label h = Finsupp.single (.inl h.val) 1)
      (slot : Fin U.weight.count) («D» : MixedIntegerWord Key Lbase S F n q)
      (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
      (w : Pos) (Ω buffer : Set X)
      (op : IsOpen Ω) (inside : buffer ⊆ Ω) (cvx : Convex ℝ buffer)
      (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] E q)
      (mask : X → ℝ),
    let T := Z (pick i)
    let center := T.center
    let ξ := T.frequency
    let d := T.width
    let V := freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight
    let mass := weight i * (jac*(α^2*intensity (pick i)))
    let o := «D».source
    let e := site.chart o
    let k : Key := .inl slot.val
    let W := «D».withFoldedSource j site U U U 0 mask
    let P : X → S →L[ℝ] S := fun z ↦ metricKernelProjection (met z) (row z)
    center ∈ buffer → (d:ℝ) ≤ w → (w:ℝ) ≤ 1 → ‖ξ‖ ≤ value →
    Ω ⊆ e.target → e = T.chart →
    (mass ≠ 0 → site.wavelength o k = (d:ℝ)^2 ∧
      EqOn (site.phase o k) (GaussianPrimary.phase ξ center) T.body) →
    ForcingJet N d Ω (tsupport mask) mask μ → tsupport mask ⊆ buffer →
    U.weight.realField slot = V.realPosition i → U.weight.imagField slot = V.imagPosition i →
    ContDiffOn ℝ ∞ P Ω → ForcingJet N w Ω buffer (fderiv ℝ P) A →
    let R := (row center).ker
    let Full := fun (H : X → StrongDual ℝ S) ↦
      ∀ r : X → StrongDual ℝ R, (∀ y : X, ∀ s : R, let x := center+(d:ℝ) • y
        r y s = H x (P x s)/2) →
      ∀ a ≤ p, ∀ l ≤ N, ∀ y : X,
        ‖y‖^a * ‖iteratedFDeriv ℝ l r y‖ ≤ full*mass
    Full W.forcing.1 ∧ Full W.forcing.2 ∧
      ∀ s ∈ R, (∀ β, mixedStressCovector j ξ β s = 0) →
      ∀ g : X → ℂ, (∀ y : X, let x := center+(d:ℝ) • y
        g y = ((W.forcing.1 x (P x s):ℂ)+Complex.I*(W.forcing.2 x (P x s):ℂ))/2) →
      ∀ a ≤ p, ∀ l ≤ N, ∀ y : X,
      ‖y‖^a * ‖iteratedFDeriv ℝ l g y‖ ≤ gain*mass*‖s‖*(d:ℝ) := by
  obtain ⟨K,hK,pay⟩ := primary_schwartz_rectangles j
  let κ := registeredDualPrice j
  let Cstar := (B:ℝ)^2*(((p+1).factorial:ℝ)*Real.exp (1+1/(2*γ)))
  have hC : 0 ≤ Cstar := by unfold Cstar; positivity
  let envelope := (2:ℝ)^N*μ*(κ*((2:ℝ)^N*(1+(2:ℝ)^N*value)^2))
  let baseFee := (2:ℝ)^N*μ*((2:ℝ)^N*(2:ℝ)^N*(2:ℝ)^N)/2
  let full := (2:ℝ)^N*envelope*(1+A)*Cstar/2
  let gain := (2:ℝ)^N*envelope*A*Cstar + 2*K*baseFee*Cstar
  refine ⟨max 0 full,max 0 gain,le_max_left _ _,le_max_left _ _,?_⟩
  intro Mbase Lbase Θ₀ J₀ F q _ _ _ _ _ _ _ base Z supply jac α intensity pick weight hj hi hw i site U named slot «D» dbl
    w Ω buffer op inside cvx met row mask T center ξ d V mass o e k W P start width upper freq
    target observe matching mprice body realF imagF hP jet R Full
  let ρ := Real.sqrt (weight i) * Real.sqrt (jac*(α^2*intensity (pick i)))
  have positions := selected_history_positions Z jac α intensity pick weight N (p+1)
    pos (B:=B) supply i
  have atlas : e ∈ maximalAtlas 𝓘(ℝ,X) ∞ Mbase :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart «D».source) (site.center _) site.scale
  have hI : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ (U.weight.imagField slot) := by
    rw [imagF]; exact V.imagSmooth i
  have hR : EqOn (U.weight.realField slot ∘ (e.symm : X → Mbase)) (ρ • T.nativeReal) Ω := by
    intro z hz
    have htz : z ∈ T.chart.target := observe ▸ target hz
    rw [realF,observe]
    exact positions.1 htz
  have hImag : EqOn (U.weight.imagField slot ∘ (e.symm : X → Mbase)) (ρ • T.nativeImag) Ω := by
    intro z hz
    have htz : z ∈ T.chart.target := observe ▸ target hz
    rw [imagF,observe]
    exact positions.2.1 htz
  let flat := site.withMaterialPhases (fun _ x ↦ GaussianPrimary.phase ξ center (e x))
    (fun _ ↦ (d:ℝ)^2)
  have linear : EqOn (flat.phase o k) (GaussianPrimary.phase ξ center) e.target := by
    intro z hz
    change GaussianPrimary.phase ξ center (e (e.symm z)) = _
    rw [e.right_inv hz]
  have same : W.forcing = («D».withFoldedSource j flat U U U 0 mask).forcing := by
    refine selected_owner_pair Z jac α intensity pick weight i hj hi hw j site flat U named
      slot «D» dbl mask realF imagF ?_ observe observe ?_
    · rw [←observe]
      exact body.trans (inside.trans target)
    · intro paid
      obtain ⟨wave,letter⟩ := matching paid
      refine ⟨wave,?_⟩
      intro z hz
      have h : z ∈ e.target := by rw [observe]; exact T.extension.domainIn (T.extension.bodyIn hz)
      exact (letter hz).trans (linear h).symm
  have rows := pay flat U named slot «D» dbl N p d w Ω univ buffer op isOpen_univ inside cvx
    center ξ T.realShape T.imagShape ρ A Cstar hC met row start width upper
    (fun _ _ ↦ mem_univ _) mask mprice body (fun y _ ↦ positions.2.2 y)
    atlas target rfl (fun _ hz ↦ linear (target hz)) hR hImag hI hP jet
  have cost (u : ℝ) (hu : 0 ≤ u) := selected_uniform_mass N κ value K μ A Cstar
    (registeredDualPrice_nonneg j) hK mprice.budget.2.1 jet.budget.2.1 hC jac α (intensity (pick i))
    (weight i) hj (hi _) (hw _) ξ freq d u ⟨d.property.le,width.trans upper⟩ hu
  have live : 0 ≤ mass := mul_nonneg (hw i) (mul_nonneg hj (mul_nonneg (sq_nonneg _) (hi _)))
  have fbound : full*mass ≤ max 0 full*mass := mul_le_mul_of_nonneg_right (le_max_right _ _) live
  have gbound : gain*mass ≤ max 0 gain*mass := mul_le_mul_of_nonneg_right (le_max_right _ _) live
  rw [same]
  refine ⟨?_,?_,?_⟩
  · intro r h a ha l hl y
    exact (rows.1 r h a ha l hl y).trans ((cost 0 le_rfl).1.trans fbound)
  · intro r h a ha l hl y
    exact (rows.2.1 r h a ha l hl y).trans ((cost 0 le_rfl).1.trans fbound)
  · intro s hs miss g h a ha l hl y
    exact (rows.2.2 s hs miss g h a ha l hl y).trans ((cost ‖s‖ (norm_nonneg _)).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right gbound (norm_nonneg _)) d.property.le))
#print axioms selected_history_rectangles

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
