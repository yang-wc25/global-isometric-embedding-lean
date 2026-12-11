import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryFamilies
import CriticalEmbedding.Endpoint.GaussianPacketBounds
import CriticalEmbedding.Convergence.PhysicalPrimaryGrowingProfiles
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import CriticalEmbedding.Convergence.PhysicalSeriesBudgetSchedule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The spatial quadrature and the fixed angular rule charge different
powers of the mesh. Only centers meeting the observation contribute.
The residual charged here is the original primary linear strain. -/
noncomputable section
open Set Filter Function Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance spbChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance spbChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance spbFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])
variable {n : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- At the actual wavelength the affine trigonometric carrier has a
uniform jet price. No derivative of the quadratic chirp is removed:
it still belongs to the two complex amplitude coordinates. -/
theorem spatialPrimary_affine_trig (g : ℝ → ℝ) (smooth : ContDiff ℝ ∞ g)
    (bounded : ∀ k x, |iteratedDeriv k g x| ≤ 1) (ξ : StrongDual ℝ X) (o : X)
    (w : Pos) (N : ℕ) (U Z : Set X) :
    ForcingJet N w U Z (fun x ↦ g (GaussianPrimary.phase ξ o x / w)) ((max 1 ‖ξ‖)^N) := by
  let L : X →L[ℝ] ℝ := (w:ℝ)⁻¹ • ξ
  let f := g ∘ L
  have same : (fun x ↦ g (GaussianPrimary.phase ξ o x / w)) = fun x ↦ f (-o+x) := by
    funext x
    apply congrArg g
    change ξ (x-o) / w = (w:ℝ)⁻¹ * ξ (-o+x)
    rw [show x-o = -o+x by abel,div_eq_inv_mul]
  have full : ContDiff ℝ ∞ (fun x ↦ f (-o+x)) :=
    (smooth.comp L.contDiff).comp (contDiff_const.add contDiff_id)
  rw [same]
  refine ⟨full.contDiffOn,full.contDiffOn.of_le (by simp),pow_nonneg (le_max_of_le_left zero_le_one) _,?_⟩
  intro k hk x _
  rw [show iteratedFDeriv ℝ k (fun z ↦ f (-o+z)) x = iteratedFDeriv ℝ k f (-o+x) from
    iteratedFDeriv_comp_add_left k (-o) x]
  change (w:ℝ)^k * ‖iteratedFDeriv ℝ k (g ∘ L) (-o+x)‖ ≤ _
  rw [L.iteratedFDeriv_comp_right smooth _ (by simp : (k:ℕ∞ω) ≤ ∞)]
  have norm := (iteratedFDeriv ℝ k g (L (-o+x))).norm_compContinuousLinearMap_le (fun _ ↦ L)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at norm
  have outer : ‖iteratedFDeriv ℝ k g (L (-o+x))‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact bounded _ _
  have normL : ‖L‖ = (w:ℝ)⁻¹*‖ξ‖ := by
    rw [show L = (w:ℝ)⁻¹ • ξ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr w.property)]
  calc
    _ ≤ (w:ℝ)^k * (1*‖L‖^k) := mul_le_mul_of_nonneg_left
      (norm.trans (mul_le_mul_of_nonneg_right outer (pow_nonneg (norm_nonneg L) _))) (pow_nonneg w.property.le _)
    _ = ‖ξ‖^k := by rw [one_mul,normL,← mul_pow,← mul_assoc,mul_inv_cancel₀ w.property.ne',one_mul]
    _ ≤ (max 1 ‖ξ‖)^k := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hk

/-- The actual native position costs one wavelength times its velocity
price. This allows the derivative offset in NativePacketBound to be
paid at every order including zero. -/
def spatialPrimaryNativePrice (g : ℕ) (freq shape : ℝ) : ℝ :=
  2*((2:ℝ)^(g+1)*(max 1 freq)^(g+1)*shape)

section Native
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {e : OpenPartialHomeomorph M (E n)} {K : Set (E n)} {R I : M → E (criticalDim n)} {φ : E n → ℝ} {wave : ℝ} {g : ℕ}

theorem SampledGaussianMaterial.native_pair («D» : SampledGaussianMaterial e K R I φ wave g)
    (small : («D».spatial:ℝ) ≤ 1) {v : ℝ} (hv : 0 ≤ v) (band : v ≤ wave)
    (z : X) (hz : z ∈ K) :
    let fee := spatialPrimaryNativePrice g ‖«D».frequency‖ «D».profile
    NativePacketBound e z g v R fee ∧ NativePacketBound e z g v I fee := by
  intro fee
  let d := «D».spatial
  let w : Pos := ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩
  let r := GaussianPrimary.positionAmplitude «D».realShape «D».center d
  let i := GaussianPrimary.positionAmplitude «D».imagShape «D».center d
  let angle := fun x ↦ GaussianPrimary.phase «D».frequency «D».center x / (w:ℝ)
  have wd' : (w:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.property.le small
  have w1 : (w:ℝ) ≤ 1 := wd'.trans small
  have vw : v ≤ w := by simpa only [«D».width] using band
  have pos (a : X → Y) (h : ForcingJet (g+1) (⟨1,one_pos⟩ : Pos) «D».normalized
      (GaussianPrimary.offset «D».center d '' K) (fun y ↦ GaussianPrimary.envelope y • a y) «D».profile) :
      ForcingJet (g+1) w «D».native K (GaussianPrimary.positionAmplitude a «D».center d) ((w:ℝ)*«D».profile) := by
    have full := gaussianPrimary_positionAmplitude_slow (g+1) d «D».center a «D».native «D».normalized K
      «D».openNormalized «D».maps «D».marked _ h
    have changed := full.change_width (v := w) (U' := «D».native) (Z' := K) (le_refl (g+1)) Subset.rfl Subset.rfl
    simpa only [max_eq_left ((div_le_one d.property).2 wd'),one_pow,one_mul,w] using changed
  have re := pos _ «D».realJets
  have im := pos _ «D».imagJets
  have cs := spatialPrimary_affine_trig Real.cos Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
    «D».frequency «D».center w (g+1) «D».native K
  have sn := spatialPrimary_affine_trig Real.sin Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
    «D».frequency «D».center w (g+1) «D».native K
  let rc := fun x ↦ Real.cos (angle x) • r x - Real.sin (angle x) • i x
  let ic := fun x ↦ Real.sin (angle x) • r x + Real.cos (angle x) • i x
  have Rj : ForcingJet (g+1) w «D».native K rc ((w:ℝ)*fee) := by
    have row := ForcingJet.sub «D».openNative «D».marked (ForcingJet.product «D».openNative «D».marked cs re)
      (ForcingJet.product «D».openNative «D».marked sn im)
    apply row.increase
    dsimp [fee,spatialPrimaryNativePrice]
    exact le_of_eq (by ring)
  have Ij : ForcingJet (g+1) w «D».native K ic ((w:ℝ)*fee) := by
    have row := ForcingJet.add «D».openNative «D».marked (ForcingJet.product «D».openNative «D».marked sn re)
      (ForcingJet.product «D».openNative «D».marked cs im)
    apply row.increase
    dsimp [fee,spatialPrimaryNativePrice]
    exact le_of_eq (by ring)
  have real := Rj.congr «D».openNative «D».marked (g := R ∘ (e.symm : X → M)) (by
    intro x hx
    rw [«D».realPosition hx]
    exact (GaussianPrimary.position_rotation _ _ _ _ _ _).1)
  have imag := Ij.congr «D».openNative «D».marked (g := I ∘ (e.symm : X → M)) (by
    intro x hx
    rw [«D».imagPosition hx]
    exact (GaussianPrimary.position_rotation _ _ _ _ _ _).2)
  have convert (f : M → Y) (h : ForcingJet (g+1) w «D».native K (f ∘ (e.symm : X → M)) ((w:ℝ)*fee)) :
      NativePacketBound e z g v f fee := by
    have nonneg : 0 ≤ fee := by dsimp [fee,spatialPrimaryNativePrice]; positivity
    constructor
    · have k0 := h.budget.2.2 0 (Nat.zero_le _) z hz
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero] at k0
      exact k0.trans (mul_le_of_le_one_left nonneg w1)
    · intro k hk
      rw [iteratedFDerivWithin_of_isOpen _ e.open_target («D».target («D».marked hz))]
      have k1 := h.budget.2.2 (k+1) (Nat.add_le_add_right hk 1) z hz
      have div : (w:ℝ)^k * ‖iteratedFDeriv ℝ (k+1) (f ∘ (e.symm : X → M)) z‖ ≤ fee :=
        by
          have factor : (w:ℝ)*((w:ℝ)^k*‖iteratedFDeriv ℝ (k+1) (f ∘ (e.symm : X → M)) z‖) ≤ (w:ℝ)*fee := by
            simpa only [pow_succ',mul_assoc] using k1
          by_contra! bad
          exact (not_lt_of_ge factor) (mul_lt_mul_of_pos_left bad w.property)
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv vw _) (norm_nonneg _)).trans div
  exact ⟨convert R real,convert I imag⟩

end Native

section Observed
variable {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»] [T2Space M]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M

/-- Transfer the actual source fields to an occupied observation. Outside
the closed body both fields and all their derivatives vanish. -/
theorem spatialPrimary_observed_native (site : Site) (B : FixedGaussianMaterial site)
    {φ : X → ℝ} {wave : ℝ} {g : ℕ}
    (raw : SampledGaussianMaterial B.chart B.body (B.onManifold B.nativeReal)
      (B.onManifold B.nativeImag) φ wave g)
    (small : (raw.spatial:ℝ) ≤ 1) (band : site.δ ≤ wave) (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside g
    let P := spatialPrimaryNativePrice g ‖raw.frequency‖ raw.profile
    let budget := if (site.chart b).symm z ∈ B.chart.symm '' B.body then packetTransitionPrice T g*P else 0
    NativePacketBound (site.chart b) z g site.δ (B.onManifold B.nativeReal) budget ∧
      NativePacketBound (site.chart b) z g site.δ (B.onManifold B.nativeImag) budget := by
  classical
  intro T P budget
  have obs := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart B.source) (site.center B.source) site.scale
  have hd := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have hδ : 0 ≤ site.δ := (Real.rpow_pos_of_pos site.positive _).le
  have smallWave : wave ≤ 1 := by rw [raw.width]; exact pow_le_one₀ raw.spatial.property.le small
  by_cases active : (site.chart b).symm z ∈ B.chart.symm '' B.body
  · have mem := B.window active
    obtain ⟨y,hy,eq⟩ := active
    have src := eq ▸ B.chart.map_target (B.target hy)
    have atY : B.chart ((site.chart b).symm z) = y := by rw [← eq,B.chart.right_inv (B.target hy)]
    have localJets := raw.native_pair small hδ band y hy
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside g
    have moved (f : M → Y) (sm : ContMDiff IM IY ∞ f) (bound : NativePacketBound B.chart y g site.δ f P) :=
      nativePacketBound_chart_transition B.chart (site.chart b) he hd f sm z obs src g site.δ hδ
        (band.trans smallWave) T P tr.1
        (fun p hp hpg ↦ tr.2 site.center site.scale site.smallScale B.source b z hz mem p hp (by omega))
        (atY.symm ▸ bound)
    have present : (site.chart b).symm z ∈ B.chart.symm '' B.body := ⟨y,hy,eq⟩
    simpa only [budget,if_pos present] using
      And.intro (moved _ B.real_spec.1 localJets.1) (moved _ B.imag_spec.1 localJets.2)
  · simpa only [budget,if_neg active] using And.intro
      (nativePacketBound_off_support _ (site.chart b) z obs (fun h ↦ active (B.real_spec.2.1 h)) g site.δ)
      (nativePacketBound_off_support _ (site.chart b) z obs (fun h ↦ active (B.imag_spec.2.1 h)) g site.δ)

end Observed

section FiniteSum
variable {Center I Θ V : Type*} [Fintype Center] [Fintype I] [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Center → Measure Θ} {φ : Center → Θ → V} {N : ℕ}

/-- The exact square root in the flattened atomic quadrature; it allows
zero intensity and does not normalize the spatial masses. -/
theorem spatialPrimary_root_factor {h δ t «ω» : ℝ} (hh : 0 < h) (n : ℕ) :
    Real.sqrt (h^((n:ℝ)*δ)*«ω»)*Real.sqrt t =
      h^((n:ℝ)*δ/2)*Real.sqrt «ω»*Real.sqrt t := by
  rw [Real.sqrt_mul (Real.rpow_nonneg hh.le _),Real.sqrt_eq_rpow (h^((n:ℝ)*δ)),
    ← Real.rpow_mul hh.le,show (n:ℝ)*δ*(1/2) = (n:ℝ)*δ/2 by ring]

/-- First take Cauchy–Schwarz over the selected angular samples of
a single occupied center, then count the actual spatial centers at this
observation. There is no cardinality of the global center inventory. -/
theorem spatialPrimary_active_root_sum (index : I ≃ Center × Fin N)
    (R : ∀ c, PositiveMomentRule (μ c) (φ c) N) (active : Finset I) (centers : Finset Center)
    (covers : ∀ i ∈ active, (index i).1 ∈ centers) (t : I → ℝ) (radius P : ℝ≥0)
    (intensity : ∀ i ∈ active, t i ≤ (radius:ℝ)^2) (p : I → ℝ)
    (paid : ∀ i ∈ active, p i ≤ P) {h δ : ℝ} (hh : 0 < h) (n : ℕ) :
    (∑ i ∈ active, Real.sqrt (h^((n:ℝ)*δ)*(R (index i).1).weight (index i).2)*Real.sqrt (t i)*p i) ≤
      (centers.card:ℝ)*h^((n:ℝ)*δ/2)*Real.sqrt N*radius*P := by
  classical
  let A := h^((n:ℝ)*δ/2)
  let q (c : Center) (j : Fin N) := if index.symm (c,j) ∈ active then
    A*Real.sqrt (t (index.symm (c,j)))*p (index.symm (c,j)) else 0
  have hA : 0 ≤ A := Real.rpow_nonneg hh.le _
  have single (c : Center) (j : Fin N) : q c j ≤ A*radius*P := by
    dsimp only [q]
    split_ifs with hit
    · have rt := (Real.sqrt_le_sqrt (intensity _ hit)).trans_eq (Real.sqrt_sq radius.2)
      exact (mul_le_mul_of_nonneg_left (paid _ hit) (mul_nonneg hA (Real.sqrt_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rt hA) P.2)
    · positivity
  have term (i : I) :
      (if i ∈ active then Real.sqrt (h^((n:ℝ)*δ)*(R (index i).1).weight (index i).2)*Real.sqrt (t i)*p i else 0) =
      Real.sqrt ((R (index i).1).weight (index i).2)*q (index i).1 (index i).2 := by
    by_cases hi : i ∈ active
    · simp only [q,Prod.mk.eta,index.symm_apply_apply,hi,if_true,spatialPrimary_root_factor hh n,A]
      ring
    · simp [q,hi]
  have away (c : Center) (out : c ∉ centers) : ∀ j, q c j = 0 := by
    intro j
    have absent : index.symm (c,j) ∉ active := fun hit ↦ out (by simpa using covers _ hit)
    simp [q,absent]
  calc
    _ = ∑ i : I, if i ∈ active then
          Real.sqrt (h^((n:ℝ)*δ)*(R (index i).1).weight (index i).2)*Real.sqrt (t i)*p i else 0 := by simp
    _ = ∑ s : Center × Fin N, Real.sqrt ((R s.1).weight s.2)*q s.1 s.2 :=
      (Finset.sum_congr rfl (fun i _ ↦ term i)).trans
        (index.sum_comp (fun s : Center × Fin N ↦ Real.sqrt ((R s.1).weight s.2)*q s.1 s.2))
    _ = ∑ c : Center, ∑ j : Fin N, Real.sqrt ((R c).weight j)*q c j := Fintype.sum_prod_type _
    _ = ∑ c ∈ centers, ∑ j : Fin N, Real.sqrt ((R c).weight j)*q c j :=
      (Finset.sum_subset (Finset.subset_univ centers) (fun c _ hc ↦ by simp [away c hc])).symm
    _ ≤ ∑ _c ∈ centers, Real.sqrt N*(A*radius*P) :=
      Finset.sum_le_sum (fun c _ ↦ (R c).sqrt_weight_budget (by positivity) (single c))
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,A]; ring

end FiniteSum

/-- A spatial mesh fraction h^δ contributes half its exponent back to
each position. The remaining loss includes the complete growing cutoff
halo h^(-ν), even for packets close to that halo's boundary. -/
def spatialPrimaryLoss (n : ℕ) (δ ν : ℝ) : ℝ := (n:ℝ)*(δ/2+ν)

theorem spatialPrimary_mass_exponents {h δ ν : ℝ} (hh : 0 < h) (n : ℕ) :
    h^(-((n:ℝ)*(δ+ν)))*h^((n:ℝ)*δ/2) = h^(-spatialPrimaryLoss n δ ν) := by
  rw [← Real.rpow_add hh]
  congr 1
  unfold spatialPrimaryLoss
  ring

theorem spatialPrimary_depth_ratio {h w d b γ : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hw : 0 ≤ w) (wsmall : w ≤ 1) (hd : 0 ≤ d) (hb : 0 < b)
    (gap : d/b ≤ h^γ) (S : ℕ) (depth : 2 ≤ γ*S) :
    0 ≤ w*(d/b)^S ∧ w*(d/b)^S ≤ h^(2:ℝ) := by
  have hd0 := div_nonneg hd hb.le
  constructor
  · exact mul_nonneg hw (pow_nonneg hd0 _)
  · calc
      _ ≤ (d/b)^S := mul_le_of_le_one_left (pow_nonneg hd0 _) wsmall
      _ ≤ (h^γ)^S := pow_le_pow_left₀ hd0 gap _
      _ = h^(γ*(S:ℝ)) := (Real.rpow_mul_natCast hh.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hh h1 depth

/-- The attained standard state supplies the margin for both surviving
primary widths, including the coarse one. -/
theorem PhysicalIterationStandard.spatialPrimary_ratio {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold IM ∞ M] [Fintype «ι»] {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : Pos} {hs : (s:ℝ) ≤ 1} {B : ℕ → TransferBlock}
    {metric : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)}
    {Fstar : M → Y} {σ : ℝ} {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard A c s hs B metric Fstar σ r p)
    (reserve : (B r).ε = blockExponent r/2048) {x : ℝ} (coarse : blockExponent r ≤ x) :
    let h := p.amplitude
    let d := Real.sqrt (h^x)
    let b := p.width*h^(B r).ε
    d/b ≤ h^(physicalFeedbackMargin r) ∧
      h^x*(d/b)^(nativeGridFeedbackDepth n r+1) ≤ h^(2:ℝ) := by
  intro h d b
  have ratio : Real.sqrt (p.amplitude^x)/(p.width*p.amplitude^(B r).ε) ≤
      p.amplitude^(physicalFeedbackMargin r) := by
    have buffer : p.width*p.amplitude^(B r).ε = p.amplitude^(p.incomingExponent+(B r).ε) :=
      (Real.rpow_add p.positive _ _).symm
    rw [buffer,Real.sqrt_eq_rpow,←Real.rpow_mul p.positive.le,←Real.rpow_sub p.positive]
    apply Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
    linarith only [std.feedback_margin reserve,coarse]
  exact ⟨ratio,(spatialPrimary_depth_ratio p.positive p.small.le (Real.rpow_nonneg p.positive.le _)
    (Real.rpow_le_one p.positive.le p.small.le ((blockExponent_pos r).le.trans coarse)) (Real.sqrt_nonneg _)
    (mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)) ratio (nativeGridFeedbackDepth n r+1) (by
      linarith only [(nativeGridFeedbackDepth_spec n r).1] )).2⟩

/-- Shrinking the two sampling exponents absorbs the explicit center
loss; this does not require a new cutoff or a new angular sample. -/
theorem spatialPrimary_choose_loss (n r : ℕ) (grid tail : ℝ≥0) :
    ∃ P : PhysicalFeedbackParameters n r,
      spatialPrimaryLoss n ((grid:ℝ)*(P.β+P.η)) ((tail:ℝ)*(P.β+P.η)) ≤ 1/40 := by
  obtain ⟨_,_,_,choose⟩ := exists_physicalFeedback_parameters n r
  obtain ⟨P,paid⟩ := choose ({()} : Finset Unit) (fun _ ↦ (n:ℝ)*((grid:ℝ)/2+tail))
  refine ⟨P,?_⟩
  have loss := paid () (Finset.mem_singleton_self ())
  unfold spatialPrimaryLoss
  calc
    _ = ((n:ℝ)*((grid:ℝ)/2+tail))*(P.β+P.η) := by ring
    _ ≤ 1/160 := loss
    _ ≤ _ := by norm_num

theorem spatialPrimary_two_charges {h loss A P E v e : ℝ} (hh : 0 < h) (small : h ≤ 1)
    (ha : 0 ≤ A) (hp : 0 ≤ P) (he : 0 ≤ E) (reserve : loss ≤ 1/40)
    (value : v ≤ A*P*h^(-loss)) (residual : e ≤ A*(E*h^(2:ℝ))*h^(-loss)) :
    |Real.sqrt h| * v ≤ (A*P)*h^(1/2-1/40:ℝ) ∧
      |Real.sqrt h| * e ≤ (A*E)*h^(2+1/8:ℝ) := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow]
  constructor
  · calc
      _ ≤ h^(1/2:ℝ)*(A*P*h^(-loss)) := mul_le_mul_of_nonneg_left value (Real.rpow_nonneg hh.le _)
      _ = (A*P)*h^(1/2-loss:ℝ) := by rw [sub_eq_add_neg,Real.rpow_add hh]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh small (by linarith)) (mul_nonneg ha hp)
  · calc
      _ ≤ h^(1/2:ℝ)*(A*(E*h^(2:ℝ))*h^(-loss)) := mul_le_mul_of_nonneg_left residual (Real.rpow_nonneg hh.le _)
      _ = (A*E)*h^(1/2+2-loss:ℝ) := by rw [sub_eq_add_neg,Real.rpow_add hh,Real.rpow_add hh]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh small (by linarith)) (mul_nonneg ha he)

section Kernel
variable {C J Θ V : Type*} [Fintype C] [Fintype J] [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {N : ℕ} {μ : C → Measure Θ} {φ : C → Θ → V}
local notation "Slot" => Fin (Fintype.card (C × Fin N))
local notation "ix" => spatialPrimaryIndex C N

/-- A real displacement radius in grid coordinates supplies the early
spatial coefficient. A center is counted once even if several of its
angular rows are occupied. The source predicate can be any actual
closed body, including one meeting the observation only on its boundary. -/
theorem spatialPrimary_grid_fee (R : ∀ c, PositiveMomentRule (μ c) (φ c) N)
    (active : Finset Slot) (tag : C → J) (index : C → Fin n → ℤ)
    (unique : Injective (fun c ↦ (tag c,index c))) (coordinate : J → Fin n → ℝ)
    (h δ ν : ℝ) (hh : 0 < h) (small : h ≤ 1) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (halo radius P : ℝ≥0) (t p : Slot → ℝ)
    (intensity : ∀ a ∈ active, t a ≤ (radius:ℝ)^2)
    (price : ∀ a ∈ active, p a ≤ P)
    («near» : ∀ a ∈ active, ∀ j, |coordinate (tag (ix a).1) j - (index (ix a).1 j:ℝ)| ≤
      (halo:ℝ)*h^(-(δ+ν))) :
    let A := (Fintype.card J:ℝ)*(2*(halo:ℝ)+5)^n*Real.sqrt N*radius
    (∑ a ∈ active, Real.sqrt (spatialPrimaryMass R (fun _ ↦ h^((n:ℝ)*δ)) a)*Real.sqrt (t a)*p a) ≤
      A*P*h^(-spatialPrimaryLoss n δ ν) := by
  classical
  intro A
  let centers := active.image (fun a ↦ (ix a).1)
  have covered (a : Slot) (ha : a ∈ active) : (ix a).1 ∈ centers := Finset.mem_image_of_mem _ ha
  have root := spatialPrimary_active_root_sum (δ := δ) ix R active centers covered t radius P intensity p price hh n
  have count := primary_grid_card_of_real_coordinate_bounds centers tag index unique coordinate
    (mul_nonneg halo.2 (Real.rpow_nonneg hh.le _)) (by
      intro c hc j
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
      exact «near» a ha j)
  have big : 1 ≤ h^(-(δ+ν)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh small (show -(δ+ν) ≤ 0 by linarith)
  have factor : 2*((halo:ℝ)*h^(-(δ+ν)))+5 ≤ (2*(halo:ℝ)+5)*h^(-(δ+ν)) := by nlinarith only [big]
  have hp : (h^(-(δ+ν)))^n = h^(-((n:ℝ)*(δ+ν))) := by
    rw [← Real.rpow_mul_natCast hh.le]
    congr 1
    ring
  have count' : (centers.card:ℝ) ≤ (Fintype.card J:ℝ)*(2*(halo:ℝ)+5)^n*h^(-((n:ℝ)*(δ+ν))) := by
    have bounded := pow_le_pow_left₀ (show 0 ≤ 2*((halo:ℝ)*h^(-(δ+ν)))+5 by positivity) factor n
    exact count.trans ((mul_le_mul_of_nonneg_left bounded (Nat.cast_nonneg _)).trans_eq (by rw [mul_pow,hp]; ring))
  calc
    _ ≤ (centers.card:ℝ)*h^((n:ℝ)*δ/2)*Real.sqrt N*radius*P := root
    _ ≤ ((Fintype.card J:ℝ)*(2*(halo:ℝ)+5)^n*h^(-((n:ℝ)*(δ+ν))))*
        h^((n:ℝ)*δ/2)*Real.sqrt N*radius*P := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right count' (Real.rpow_nonneg hh.le _)) (Real.sqrt_nonneg _)) radius.2) P.2
    _ = A*P*h^(-spatialPrimaryLoss n δ ν) := by
      rw [← spatialPrimary_mass_exponents hh n]
      dsimp only [A]
      ring

end Kernel

section SourceProjection
variable {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M

/-- Read C's projection on the same chart indicator, at the same
positive width and with precisely the growing cutoff of this mark. -/
def FixedGaussianMaterial.spatialSite {L : Site} (B : FixedGaussianMaterial L) : FixedGaussianSite n M where
  chart := B.chart
  maximal := nativeChart_mem_maximalAtlas (L.atlas.smoothChart B.source) (L.center B.source) L.scale
  center := B.center
  width := B.width
  covector := B.frequency
  cutoff := B.cutoff
  smoothCutoff := B.regular
  compactCutoff := B.compact
  reAmplitude := B.cosine
  imAmplitude := B.sine
  smoothReal := B.cosine_regular
  smoothImag := B.sine_regular
  footprintIn := B.target
  observation := B.body
  compactObservation := primaryCutoffBody_compact B.cutoff B.compact B.center B.width
  observationIn := B.target

theorem FixedGaussianMaterial.spatialSite_same_fields {L : Site} (B : FixedGaussianMaterial L) :
    B.spatialSite.realPosition = B.onManifold B.nativeReal ∧
    B.spatialSite.imagPosition = B.onManifold B.nativeImag ∧ B.spatialSite.footprint = B.body :=
  ⟨rfl,rfl,rfl⟩

/-- Apply the actual projection formula before truncating its gain to
the single-rule 13/8. The extra margin pays for the active spatial
centers when the original rules are superposed. -/
theorem spatialPrimary_projection_row {L : Site} (B : FixedGaussianMaterial L)
    (m S : ℕ) (buffer : Pos) (E : ℝ≥0) (row : X → X → X → ℝ)
    (exactRow : ∀ x ∈ B.body, ∀ u v, B.spatialSite.sourceProjection L.reference L.σ u v =ᶠ[𝓝 x]
      (((B.width:ℝ)^2*((B.width:ℝ)/buffer)^S) • row u v))
    (smooth : ∀ x ∈ B.body, ∀ u v, ContDiffAt ℝ m (row u v) x)
    (jets : ∀ x ∈ B.body, ∀ k ≤ m, ∀ u v, L.δ^k*‖iteratedFDeriv ℝ k (row u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (ratio : (B.width:ℝ)^2*((B.width:ℝ)/buffer)^S ≤ L.amplitude^(2:ℝ))
    (b : «ι») (z : X) (hz : z ∈ L.obs b) (k : ℕ) (hk : k ≤ m) (u v : X) :
    let price := gaussianProjectionFactor L.atlas L.window L.closed L.inside m*E*L.amplitude^(2:ℝ)
    let charge := if (L.chart b).symm z ∈ B.chart.symm '' B.body then price else 0
    Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (L.chart b) u v
      (linearStrain (I:=IM) L.σ L.reference (B.onManifold B.nativeReal)) y) z k L.δ (charge*(‖u‖*‖v‖))) := by
  classical
  intro price charge
  let F := B.spatialSite
  let T := gaussianProjectionTransition L.atlas L.window L.closed L.inside m
  let A := gaussianProjectionFactor L.atlas L.window L.closed L.inside m
  have early := gaussianProjectionFactor_spec L.atlas L.window L.closed L.inside m
  have tpos : 0 ≤ T := zero_le_one.trans early.1
  have apos : 0 ≤ A := early.2.1
  have hob := nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have zt := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz
  have pn : 0 ≤ price := mul_nonneg (mul_nonneg apos E.2) (Real.rpow_nonneg L.positive.le _)
  have pay : 0 ≤ charge*(‖u‖*‖v‖) := by
    apply mul_nonneg _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    dsimp only [charge]
    split_ifs <;> first | exact pn | exact le_rfl
  apply F.linearStrain_jet_on_support (L.chart b) hob L.reference L.σ u v z zt k L.δ _ pay
  intro hit
  have active : (L.chart b).symm z ∈ B.chart.symm '' B.body := hit
  have xmem : B.chart ((L.chart b).symm z) ∈ B.body := by
    obtain ⟨x,hx,eq⟩ := active
    rw [← eq,B.chart.right_inv (B.target hx)]
    exact hx
  let gain := (B.width:ℝ)^2*((B.width:ℝ)/buffer)^S
  have gain0 : 0 ≤ gain := mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg B.width.2.le buffer.2.le) _)
  let unit := (E:ℝ)*L.amplitude^(2:ℝ)
  have unit0 : 0 ≤ unit := mul_nonneg E.2 (Real.rpow_nonneg L.positive.le _)
  have read (q : ℕ) (hq : q ≤ k) (a d : X) :
      L.δ^q*‖iteratedFDeriv ℝ q (F.sourceProjection L.reference L.σ a d) (B.chart ((L.chart b).symm z))‖ ≤ unit*‖a‖*‖d‖ := by
    let x := B.chart ((L.chart b).symm z)
    have reg := (smooth x xmem a d).of_le (show (q:ℕ∞ω) ≤ (m:ℕ∞ω) by exact_mod_cast hq.trans hk)
    have germ : B.spatialSite.sourceProjection L.reference L.σ a d =ᶠ[𝓝 x] (fun t ↦ gain • row a d t) := exactRow x xmem a d
    rw [(germ.iteratedFDeriv ℝ q).eq_of_nhds,iteratedFDeriv_const_smul_apply' reg,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg gain0]
    calc
      _ = gain*(L.δ^q*‖iteratedFDeriv ℝ q (row a d) x‖) := by ring
      _ ≤ gain*((E:ℝ)*‖a‖*‖d‖) := mul_le_mul_of_nonneg_left (jets x xmem q (hq.trans hk) a d) gain0
      _ ≤ L.amplitude^(2:ℝ)*((E:ℝ)*‖a‖*‖d‖) := mul_le_mul_of_nonneg_right ratio (by positivity)
      _ = _ := by dsimp only [unit]; ring
  have trans := early.2.2.2 L.center L.scale L.smallScale B.source b z hz (B.window active)
  obtain ⟨p⟩ := F.observed_projection_bound (L.chart b) hob L.reference L.smooth L.σ z zt hit k L.δ T unit
    (Real.rpow_pos_of_pos L.positive _) (Real.rpow_le_one L.positive.le L.small L.exponent_nonneg)
    tpos unit0 (fun j hj hq ↦ trans j hj (by omega)) read u v
  refine ⟨⟨p.window,p.isOpen,p.mem,p.reg,p.bound.trans ?_⟩⟩
  rw [show charge = A*unit by simp only [charge,if_pos active,price,A,unit]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (early.2.2.1 k hk) unit0)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end SourceProjection

section Placed
variable {C J Θ V M «ι» : Type*} [Fintype C] [Fintype J] [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»]
  {N : ℕ} {μ : C → Measure Θ} {φ : C → Θ → V}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Slot" => Fin (Fintype.card (C × Fin N))
local notation "ix" => spatialPrimaryIndex C N
variable (L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (R : ∀ c, PositiveMomentRule (μ c) (φ c) N)
  (original : C → Θ → FixedGaussianMaterial L) (t : C → Θ → ℝ)
local notation "nodeₚ" => (fun a : Slot ↦ (R (ix a).1).node (ix a).2)
local notation "matₚ" => (fun a : Slot ↦ original (ix a).1 (nodeₚ a))
local notation "tₚ" => (fun a : Slot ↦ t (ix a).1 (nodeₚ a))
local notation "Gₚ" => (fun c ↦ (spatialGaussianOriginal original c).reweight (t c))
local notation "waveₚ" => (fun a : Slot ↦ ((matₚ a).width:ℝ)^2)
local notation "cellsₚ" => fixedLabelCells (Fintype.card (C × Fin N))
local notation "occₚ" => (fun b z ↦ activeIntegerPacketModes L.chart (fun a : Slot ↦ (matₚ a).source)
  (fun a ↦ (matₚ a).body) b z)

def spatialPrimaryTotalPrice (n tags N : ℕ) (halo radius : ℝ≥0) : ℝ :=
  (tags:ℝ)*(2*(halo:ℝ)+5)^n*Real.sqrt N*radius

/-- The two budgets use the original selected finite fields. The sole
transport information supplied is the microscopic source row left by
the primary reconstruction. Its original wavelength and its extra
powers of d/b are retained until after the spatial accounting. -/
def spatialPrimaryCosts_of_reconstruction (m depth r S : ℕ)
    (depthPaid : nativeGridFeedbackDepth n r+1 ≤ S)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/40)
    (tag : C → J) (index : C → Fin n → ℤ) (unique : Injective (fun c ↦ (tag c,index c)))
    (coordinate : «ι» → X → J → Fin n → ℝ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Slot, tₚ a ≤ (radius:ℝ)^2)
    («near» : ∀ b z, z ∈ L.obs b → ∀ a ∈ occₚ b z, ∀ j,
      |coordinate b z (tag (ix a).1) j - (index (ix a).1 j:ℝ)| ≤ (halo:ℝ)*L.amplitude^(-(δ+ν)))
    (raw : ∀ a : Slot, SampledGaussianMaterial (matₚ a).chart (matₚ a).body
      ((matₚ a).onManifold (matₚ a).nativeReal) ((matₚ a).onManifold (matₚ a).nativeImag)
      ((matₚ a).extension.phase ∘ ((matₚ a).chart.symm : X → M)) (waveₚ a) (quarticFeedbackOrder m depth))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Slot, ((matₚ a).width:ℝ) ≤ 1) (band : ∀ a, L.δ ≤ waveₚ a)
    (buffer : Pos) (bufferRatio : ∀ a : Slot, ((matₚ a).width:ℝ)/buffer ≤ L.amplitude^(physicalFeedbackMargin r))
    (row : Slot → X → X → X → ℝ)
    (reconstructed : ∀ a : Slot, ∀ x ∈ (matₚ a).body, ∀ u v, (matₚ a).spatialSite.sourceProjection
      L.reference L.σ u v =ᶠ[𝓝 x] ((waveₚ a)*(((matₚ a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Slot, ∀ x ∈ (matₚ a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Slot, ∀ x ∈ (matₚ a).body, ∀ k ≤ m, ∀ u v,
      L.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖) :
    let space := fun _ : C ↦ L.amplitude^((n:ℝ)*δ)
    let A := spatialPrimaryTotalPrice n (Fintype.card J) N halo radius
    let g := quarticFeedbackOrder m depth
    let P := packetTransitionPrice (L.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor L.atlas L.window L.closed L.inside m*E
    SampledPrimaryCosts cellsₚ (spatialPrimaryLaw R space) id (spatialPrimaryRaw R Gₚ) waveₚ L m depth (A*P) (A*Q) := by
  classical
  intro space A g P Q
  let mass := spatialPrimaryMass R space
  let coef (a : Slot) := Real.sqrt (mass a)*Real.sqrt (tₚ a)
  let B := matₚ
  let h := L.amplitude
  let charge (b : «ι») (z : X) (C₀ : ℝ) (a : Slot) := coef a * (if a ∈ occₚ b z then C₀ else 0)
  have c0 (a : Slot) : 0 ≤ coef a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpos := L.positive
  have space0 (c : C) : 0 ≤ space c := Real.rpow_nonneg hpos.le _
  have TR := L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside g
  have tr0 : 0 ≤ packetTransitionPrice (L.transition g) g := by
    have hT : 0 ≤ L.transition g := zero_le_one.trans TR.1
    unfold packetTransitionPrice
    positivity
  have ep0 := (gaussianProjectionFactor_spec L.atlas L.window L.closed L.inside m).2.1
  have Q0 : 0 ≤ Q := mul_nonneg ep0 E.2
  have P0 : 0 ≤ P := mul_nonneg tr0 (by unfold spatialPrimaryNativePrice; positivity)
  have A0 : 0 ≤ A := by dsimp [A,spatialPrimaryTotalPrice]; positivity
  have decomp (a : Slot) :
      ((cellsₚ).positions (spatialPrimaryLaw R space) id (spatialPrimaryRaw R Gₚ)).realPosition a =
          coef a • (B a).onManifold (B a).nativeReal ∧
      ((cellsₚ).positions (spatialPrimaryLaw R space) id (spatialPrimaryRaw R Gₚ)).imagPosition a =
          coef a • (B a).onManifold (B a).nativeImag := by
    rw [spatialPrimary_indexed_positions R space space0]
    exact ⟨(mul_smul _ _ _).symm,(mul_smul _ _ _).symm⟩
  have paid (b : «ι») (z : X) (hz : z ∈ L.obs b) (v : ℝ) (vn : 0 ≤ v) :
      ∑ a, charge b z v a ≤ A*v*h^(-spatialPrimaryLoss n δ ν) := by
    let cap : ℝ≥0 := ⟨v,vn⟩
    have grid := spatialPrimary_grid_fee R (occₚ b z) tag index unique (coordinate b z) h δ ν hpos L.small
      hδ hν halo radius cap tₚ (fun _ ↦ v) (fun a _ ↦ intensity a) (fun _ _ ↦ le_rfl) («near» b z hz)
    have equal : (∑ a, charge b z v a) = ∑ a ∈ occₚ b z, coef a*v := by
      simp only [charge,mul_ite,mul_zero,activeIntegerPacketModes,Finset.sum_filter,Finset.mem_filter,Finset.mem_univ,true_and]
    exact equal.trans_le grid
  have sourceGain (a : Slot) : (waveₚ a)*(((B a).width:ℝ)/buffer)^S ≤ h^(2:ℝ) := by
    have bought : 2 ≤ physicalFeedbackMargin r*(S:ℝ) := by
      have low := (nativeGridFeedbackDepth_spec n r).1
      have high := mul_le_mul_of_nonneg_left (show ((nativeGridFeedbackDepth n r+1:ℕ):ℝ) ≤ S by exact_mod_cast depthPaid)
        (physicalFeedbackMargin_pos r).le
      linarith only [low,high]
    exact (spatialPrimary_depth_ratio hpos L.small (sq_nonneg _) (pow_le_one₀ (B a).width.property.le (small a))
      (B a).width.property.le buffer.property (bufferRatio a) S bought).2
  have realFee0 : 0 ≤ Q*h^(2:ℝ) := mul_nonneg Q0 (Real.rpow_nonneg hpos.le _)
  have totals (b : «ι») (z : X) (hz : z ∈ L.obs b) := spatialPrimary_two_charges hpos L.small A0 P0 Q0 reserve
    (paid b z hz P P0) (paid b z hz (Q*h^(2:ℝ)) realFee0)
  refine { value := fun b z a ↦ charge b z P a
           error := fun b z _ a ↦ charge b z (Q*h^(2:ℝ)) a
           wave_ne := fun a ↦ pow_ne_zero 2 (B a).width.property.ne'
           native := ?_, homogeneous := ?_, movement := ?_, comparison := ?_ }
  · intro b z hz a
    have square : ((raw a).spatial:ℝ)^2 = ((B a).width:ℝ)^2 := (raw a).width.symm
    have sr : ((raw a).spatial:ℝ) ≤ 1 := by
      have eq := (sq_eq_sq₀ (raw a).spatial.property.le (B a).width.property.le).1 square
      exact eq.le.trans (small a)
    have obs := spatialPrimary_observed_native L (B a) (raw a) sr (band a) b z hz
    have cap : spatialPrimaryNativePrice g ‖(raw a).frequency‖ (raw a).profile ≤ spatialPrimaryNativePrice g freq shape := by
      have f := pow_le_pow_left₀ (show 0 ≤ max 1 ‖(raw a).frequency‖ by positivity)
        (max_le_max_left 1 (frequency a)) (g+1)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      exact mul_le_mul (mul_le_mul_of_nonneg_left f (by positivity)) (by exact_mod_cast profile a)
        (raw a).profile.2 (by positivity)
    have cost :
        (if (L.chart b).symm z ∈ (B a).chart.symm '' (B a).body then
          packetTransitionPrice (L.transition g) g*spatialPrimaryNativePrice g ‖(raw a).frequency‖ (raw a).profile else 0) ≤
        (if a ∈ occₚ b z then P else 0) := by
      simp only [activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and]
      split_ifs <;> first | exact mul_le_mul_of_nonneg_left cap tr0 | exact le_rfl
    have he := nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
    have ht := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz
    have widen {f : M → Y} {v w : ℝ} (h : NativePacketBound (L.chart b) z g L.δ f v) (hw : v ≤ w) :
        NativePacketBound (L.chart b) z g L.δ f w := ⟨h.1.trans hw,fun q hq ↦ (h.2 q hq).trans hw⟩
    rw [(decomp a).1,(decomp a).2]
    exact ⟨nativePacketBound_nonnegative_smul (B a).real_spec.1 he ht (c0 a) (widen obs.1 cost),
      nativePacketBound_nonnegative_smul (B a).imag_spec.1 he ht (c0 a) (widen obs.2 cost)⟩
  · intro b z hz a k hk u v
    obtain ⟨p⟩ := spatialPrimary_projection_row (B a) m S buffer E (row a) (reconstructed a)
      (regular a) (jet a) (sourceGain a) b z hz k hk u v
    let f := fun y ↦ quarticPacketComponent (L.chart b) u v
      (linearStrain (I:=IM) L.σ L.reference ((B a).onManifold (B a).nativeReal)) y
    have actual : (fun y ↦ quarticPacketComponent (L.chart b) u v (linearStrain (I:=IM) L.σ L.reference
        (((cellsₚ).positions (spatialPrimaryLaw R space) id (spatialPrimaryRaw R Gₚ)).realPosition a)) y) = coef a • f := by
      rw [(decomp a).1]
      exact funext fun y ↦ primary_strain_smul L.reference _ (B a).real_spec.1 L.σ (coef a) _ _ _ y
    rw [actual]
    have weight := primary_jet_nonnegative_smul (c0 a) p
    simp only [charge,activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and,Q,h,mul_assoc] at weight ⊢
    exact weight
  · intro b z hz
    simp only [pow_one,zero_add,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact (totals b z hz).1
  · intro b z hz k hk
    simp only [pow_one]
    exact (totals b z hz).2

/-- The coordinate argument of the spatial fee follows from the actual
material center, the source chart and the growing compact cutoff. -/
theorem spatialPrimary_active_coordinates (tag : C → J) (chartOf : J → «ι»)
    (origin : J → X) (mesh : J → Pos) (index : C → Fin n → ℤ)
    (sourceEq : ∀ a : Slot, (matₚ a).source = chartOf (tag (ix a).1))
    (centerEq : ∀ a : Slot, (matₚ a).center = nativeGridCenter (origin (tag (ix a).1))
      (mesh (tag (ix a).1)) (index (ix a).1))
    (δ ν : ℝ) (halo : ℝ≥0)
    (spacing : ∀ a : Slot, (mesh (tag (ix a).1):ℝ) = ((matₚ a).width:ℝ)*L.amplitude^δ)
    (cutoff : ∀ a : Slot, ∀ y ∈ tsupport (matₚ a).cutoff, ∀ j,
      |y j| ≤ (halo:ℝ)*L.amplitude^(-ν))
    (b : «ι») (z : X) :
    let coordinate := fun t : J ↦ (mesh t:ℝ)⁻¹ • ((L.chart (chartOf t)) ((L.chart b).symm z)-origin t)
    ∀ a ∈ occₚ b z, ∀ j, |coordinate (tag (ix a).1) j - (index (ix a).1 j:ℝ)| ≤
      (halo:ℝ)*L.amplitude^(-(δ+ν)) := by
  classical
  intro coordinate a ha j
  obtain ⟨y,hy,same⟩ := (Finset.mem_filter.mp ha).2
  have yt := (matₚ a).target hy
  have x : (L.chart (chartOf (tag (ix a).1))) ((L.chart b).symm z) = y := by
    rw [← sourceEq a,← same]
    exact (matₚ a).chart.right_inv yt
  change |((mesh (tag (ix a).1):ℝ)⁻¹ • ((L.chart (chartOf (tag (ix a).1))) ((L.chart b).symm z)-
    origin (tag (ix a).1))) j - (index (ix a).1 j:ℝ)| ≤ _
  rw [x]
  refine primaryGrid_coordinate_bound _ y _ _ ?_ j
  intro l
  have pos := primaryCutoffBody_coordinate_bound (matₚ a).cutoff (matₚ a).center (matₚ a).width (cutoff a) y hy l
  rw [← centerEq a,spacing a]
  apply pos.trans_eq
  calc
    _ = ((matₚ a).width:ℝ)*(halo:ℝ)*(L.amplitude^δ*L.amplitude^(-(δ+ν))) := by
      rw [← Real.rpow_add L.positive,show δ + -(δ+ν) = -ν by ring]
      ring
    _ = _ := by ring

end Placed

/-- Specialize the growing menu at the genuinely chosen mark. This is
the raw pair and both early numerical caps used by the spatial costs
constructor; the displayed radius is also the one in its buffer ratio. -/
theorem GrowingPrimaryMenu.spatial_raw_prices {P J M «ι» : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [Fintype J] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [Fintype «ι»] (A : GrowingPrimaryMenu J P n)
    (L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (source : «ι») (p : P) (hp : p ∈ A.parameters)
    (o : X) (d : Pos) (ν : ℝ) (hn : 0 ≤ ν)
    (fit : primaryCutoffBody (fun y : X ↦ A.cutoff (L.amplitude^ν • y)) o d ⊆ (L.chart source).target)
    (window : (L.chart source).symm '' primaryCutoffBody (fun y : X ↦ A.cutoff (L.amplitude^ν • y))
      o d ⊆ L.window source) (g : ℕ) :
    let ρ : Pos := ⟨L.amplitude^ν,Real.rpow_pos_of_pos L.positive _⟩
    let B := A.material L source p o d ρ fit window
    ∃ raw : SampledGaussianMaterial B.chart B.body (B.onManifold B.nativeReal) (B.onManifold B.nativeImag)
      (B.extension.phase ∘ (B.chart.symm : X → M)) ((B.width:ℝ)^2) g,
      raw.profile = A.positionPrice (g+1) ∧ raw.frequency = (A.mark p).frequency ∧ raw.spatial = d := by
  intro ρ B
  exact ⟨A.sampled L source p o d ρ fit window hp (Real.rpow_le_one L.positive.le L.small hn) g,rfl,rfl,rfl⟩

section Scheduled
variable {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M

/-- The expenditure on one observation of the attained primary. An
empty observation set costs zero; a nonnegative price is unchanged by
the positive part. Both costs refer to the same selected positions. -/
def spatialPrimaryObservedDebit {N m d : ℕ} (site : Site) (law : Measure (Fin N)) [IsFiniteMeasure law]
    (G : GlobalSamplingPrimary (Fin N) n M) (wave : Fin N → ℝ) {K fee : ℝ}
    (cost : SampledPrimaryCosts (fixedLabelCells N) law id G wave site m d K fee)
    (b : «ι») (z : X) (k : ℕ) : ℝ := by
  classical
  exact if z ∈ site.obs b then
    max 0 (|Real.sqrt site.amplitude| * ∑ a, cost.value b z a) +
    max 0 (|Real.sqrt site.amplitude| * ∑ a, cost.error b z k a) else 0

theorem spatialPrimaryObservedDebit_bound {N m d : ℕ} (site : Site) (law : Measure (Fin N)) [IsFiniteMeasure law]
    (G : GlobalSamplingPrimary (Fin N) n M) (wave : Fin N → ℝ) {K fee : ℝ}
    (cost : SampledPrimaryCosts (fixedLabelCells N) law id G wave site m d K fee)
    (kn : 0 ≤ K) (en : 0 ≤ fee) (b : «ι») (z : X) (k : ℕ) (hk : k ≤ m) :
    0 ≤ spatialPrimaryObservedDebit site law G wave cost b z k ∧
      spatialPrimaryObservedDebit site law G wave cost b z k ≤ (K+fee)*site.amplitude^(1/3:ℝ) := by
  classical
  by_cases hz : z ∈ site.obs b
  · rw [spatialPrimaryObservedDebit,if_pos hz]
    have mcap := cost.movement b z hz
    have ecap := cost.comparison b z hz k hk
    have m' : |Real.sqrt site.amplitude| * (∑ a, cost.value b z a) ≤ K*site.amplitude^(1/3:ℝ) := by
      apply (show _ ≤ K*site.amplitude^(1/2-1/40:ℝ) by
        simpa only [zero_add,mul_zero,zero_div,Real.rpow_zero,mul_one,pow_one] using mcap).trans
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by norm_num)) kn
    have e' : |Real.sqrt site.amplitude| * (∑ a, cost.error b z k a) ≤ fee*site.amplitude^(1/3:ℝ) :=
      (show _ ≤ fee*site.amplitude^(2+1/8:ℝ) by simpa only [pow_one] using ecap).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by norm_num)) en)
    rw [add_mul]
    exact ⟨add_nonneg (le_max_left _ _) (le_max_left _ _),
      add_le_add (max_le (mul_nonneg kn (Real.rpow_nonneg site.positive.le _)) m')
        (max_le (mul_nonneg en (Real.rpow_nonneg site.positive.le _)) e')⟩
  · rw [spatialPrimaryObservedDebit,if_neg hz]
    exact ⟨le_rfl,mul_nonneg (add_nonneg kn en) (Real.rpow_nonneg site.positive.le _)⟩

/-- Schedule the actual primitive costs at arbitrary observations of a
single attained run. The late label type, angular nodes and unnormalized
atomic measure can all change with the operation. The thresholds depend
only on the early block coefficients and the prepaid radius. -/
theorem spatialPrimary_scheduled_charges (entry : ℕ → ℕ) (strict : StrictMono entry) (first : entry 0 = 0)
    (site : ℕ → Site) (initial : (site 0).amplitude < 1)
    (next : ∀ j, (site (j+1)).amplitude = (site j).amplitude^(65/32:ℝ))
    (K E₀ : ℕ → ℝ≥0) (ρ : ℝ) (hr : 0 < ρ)
    (entrance : ∀ r, (site (entry r)).amplitude ≤ movementThreshold ((K r:ℝ)+E₀ r) ρ hr r)
    (slots m d : ℕ → ℕ) (law : ∀ j, Measure (Fin (slots j))) [∀ j, IsFiniteMeasure (law j)]
    (G : ∀ j, GlobalSamplingPrimary (Fin (slots j)) n M) (wave : ∀ j, Fin (slots j) → ℝ)
    (cost : ∀ j, SampledPrimaryCosts (fixedLabelCells (slots j)) (law j) id (G j) (wave j)
      (site j) (m j) (d j) (K (stageIndex entry j)) (E₀ (stageIndex entry j)))
    (observe : ℕ → «ι») (point : ℕ → X) (order : ℕ → ℕ) (grade : ∀ j, order j ≤ m j) :
    let q := fun j ↦ spatialPrimaryObservedDebit (site j) (law j) (G j) (wave j) (cost j) (observe j) (point j) (order j)
    (∀ r, ∑ j ∈ Finset.Ico (entry r) (entry (r+1)), q j ≤ movementQuota ρ r) ∧
      Summable q ∧ (∑' j, q j) ≤ ρ/4 := by
  intro q
  have whole := scheduled_movement_budget entry strict first (fun j ↦ (site j).amplitude)
    (fun r ↦ (K r:ℝ)+E₀ r) (site 0).positive initial next (fun r ↦ add_nonneg (K r).2 (E₀ r).2) ρ hr entrance
  have rows (j : ℕ) := spatialPrimaryObservedDebit_bound (site j) (law j) (G j) (wave j) (cost j)
    (K _).2 (E₀ _).2 (observe j) (point j) (order j) (grade j)
  have summ := whole.2.2.1.of_nonneg_of_le (fun j ↦ (rows j).1) (fun j ↦ (rows j).2)
  exact ⟨fun r ↦ (Finset.sum_le_sum (fun j _ ↦ (rows j).2)).trans (whole.2.1 r),
    summ,(summ.tsum_le_tsum (fun j ↦ (rows j).2) whole.2.2.1).trans whole.2.2.2⟩

end Scheduled

section PlacedAtoms
open scoped Classical
variable {«ι» M J : Type*} [Fintype «ι»] [Fintype J] {N : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
variable (L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (B : Fin N → FixedGaussianMaterial L)
  (t : Fin N → ℝ) (law : Measure (Fin N)) [IsFiniteMeasure law]
  (G : GlobalSamplingPrimary (Fin N) n M)
local notation "waveAt" => (fun a : Fin N ↦ ((B a).width:ℝ)^2)
local notation "activeAt" => (fun b z ↦ activeIntegerPacketModes L.chart
  (fun a : Fin N ↦ (B a).source) (fun a ↦ (B a).body) b z)
local notation "readings" => (fixedLabelCells N).positions law id G

/-- Charge the already placed atoms, allowing different angular counts at
different sites. Each atom keeps its own material, weight, and physical
wavelength. The extra singleton is used only for the counting estimate. -/
def spatialPrimaryCosts_of_placed_atoms (m depth r S : ℕ)
    (depthPaid : nativeGridFeedbackDepth n r+1 ≤ S)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/40)
    (tag : Fin N → J) (index : Fin N → Fin n → ℤ) (unique : Injective (fun c ↦ (tag c,index c)))
    (coordinate : «ι» → X → J → Fin n → ℝ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin N, t a ≤ (radius:ℝ)^2)
    («near» : ∀ b z, z ∈ L.obs b → ∀ a ∈ activeAt b z, ∀ j,
      |coordinate b z (tag a) j - (index a j:ℝ)| ≤ (halo:ℝ)*L.amplitude^(-(δ+ν)))
    (raw : ∀ a : Fin N, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (waveAt a) (quarticFeedbackOrder m depth))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin N, ((B a).width:ℝ) ≤ 1) (band : ∀ a, L.δ ≤ waveAt a)
    (buffer : Pos) (bufferRatio : ∀ a : Fin N, ((B a).width:ℝ)/buffer ≤ L.amplitude^(physicalFeedbackMargin r))
    (row : Fin N → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      L.reference L.σ u v =ᶠ[𝓝 x] ((waveAt a)*(((B a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      L.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (realEq : ∀ a, (readings).realPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (imagEq : ∀ a, (readings).imagPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag)) :
    let A := spatialPrimaryTotalPrice n (Fintype.card J) 1 halo radius
    let g := quarticFeedbackOrder m depth
    let P := packetTransitionPrice (L.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor L.atlas L.window L.closed L.inside m*E
    SampledPrimaryCosts (fixedLabelCells N) law id G waveAt L m depth (A*P) (A*Q) := by
  intro A g P Q
  let R : ∀ _ : Fin N, PositiveMomentRule (Measure.dirac ()) (fun _ : Unit ↦ (0:ℝ)) 1 :=
    fun _ ↦ ⟨fun _ ↦ (),fun _ ↦ 1,fun _ ↦ zero_lt_one,by simp,by simp⟩
  let ix := spatialPrimaryIndex (Fin N) 1
  let e : Fin N ≃ Fin (Fintype.card (Fin N × Fin 1)) :=
    (Equiv.prodUnique (Fin N) (Fin 1)).symm.trans ix.symm
  let original := fun a : Fin N ↦ fun _ : Unit ↦ B a
  let strength := fun a : Fin N ↦ fun _ : Unit ↦ t a
  let U := fun a ↦ (spatialGaussianOriginal original a).reweight (strength a)
  let space := fun _ : Fin N ↦ L.amplitude^((n:ℝ)*δ)
  have nn (a : Fin N) : 0 ≤ space a := Real.rpow_nonneg L.positive.le _
  let purchased := spatialPrimaryCosts_of_reconstruction L R original strength m depth r S depthPaid
    δ ν hδ hν reserve tag index unique coordinate halo radius freq shape E
    (fun j ↦ intensity (e.symm j)) (by
      intro b z hz j hj
      apply «near» b z hz (e.symm j)
      simp only [activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
      exact hj)
    (fun j ↦ raw (e.symm j)) (fun j ↦ profile (e.symm j)) (fun j ↦ frequency (e.symm j))
    (fun j ↦ small (e.symm j)) (fun j ↦ band (e.symm j)) buffer (fun j ↦ bufferRatio (e.symm j))
    (fun j ↦ row (e.symm j)) (fun j ↦ reconstructed (e.symm j))
    (fun j ↦ regular (e.symm j)) (fun j ↦ jet (e.symm j))
  let placed := (fixedLabelCells (Fintype.card (Fin N × Fin 1))).positions
    (spatialPrimaryLaw R space) id (spatialPrimaryRaw R U)
  have decomp (a : Fin N) :
      (readings).realPosition a = placed.realPosition (e a) ∧
      (readings).imagPosition a = placed.imagPosition (e a) := by
    dsimp only [placed]
    rw [spatialPrimary_indexed_positions R space nn U]
    change (readings).realPosition a = Real.sqrt (space (e.symm (e a)) * 1) •
      (Real.sqrt (t (e.symm (e a))) • (B (e.symm (e a))).onManifold (B (e.symm (e a))).nativeReal) ∧
      (readings).imagPosition a = Real.sqrt (space (e.symm (e a)) * 1) •
      (Real.sqrt (t (e.symm (e a))) • (B (e.symm (e a))).onManifold (B (e.symm (e a))).nativeImag)
    rw [e.symm_apply_apply,mul_one]
    exact ⟨realEq a,imagEq a⟩
  refine ⟨fun b z a ↦ purchased.value b z (e a),fun b z k a ↦ purchased.error b z k (e a),
    fun a ↦ pow_ne_zero 2 (B a).width.property.ne',?_,?_,?_,?_⟩
  · intro b z hz a
    rw [(decomp a).1,(decomp a).2]
    exact purchased.native b z hz (e a)
  · intro b z hz a k hk u v
    rw [(decomp a).1]
    exact purchased.homogeneous b z hz (e a) k hk u v
  · intro b z hz
    exact (congrArg (fun f : ℝ ↦ |Real.sqrt L.amplitude|^(1:ℕ)*f)
      (e.sum_comp (purchased.value b z))).le.trans (purchased.movement b z hz)
  · intro b z hz k hk
    exact (congrArg (fun f : ℝ ↦ |Real.sqrt L.amplitude|^(1:ℕ)*f)
      (e.sum_comp (purchased.error b z k))).le.trans (purchased.comparison b z hz k hk)

end PlacedAtoms

#print axioms SampledGaussianMaterial.native_pair
#print axioms spatialPrimary_observed_native
#print axioms spatialPrimary_grid_fee
#print axioms PhysicalIterationStandard.spatialPrimary_ratio
#print axioms spatialPrimary_projection_row
#print axioms spatialPrimaryCosts_of_reconstruction
#print axioms spatialPrimaryCosts_of_placed_atoms
#print axioms GrowingPrimaryMenu.spatial_raw_prices
#print axioms spatialPrimary_scheduled_charges

end CriticalEmbedding.Convergence
end
