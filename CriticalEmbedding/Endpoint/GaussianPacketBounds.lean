import CriticalEmbedding.Endpoint.FixedGaussianPlacement
import CriticalEmbedding.Endpoint.PhysicalScaling
import CriticalEmbedding.Convergence.PhysicalPricedGridInputs
import CriticalEmbedding.Convergence.PhysicalPrimaryProfileBudgets

/-!
# Oscillatory position prices for the installed Gaussian primary

At a spatial observation the local variable for the position is the
wavelength `w=d²`. A displacement `w t` changes the envelope variable
by `d t` and the carrier angle by `ξ t`. The current angle enters the
new profile only through its cosine and sine. This gives a compact
family of ordinary derivatives even as the wavelength tends to zero.
-/
noncomputable section

open Set Function Filter Metric MeasureTheory Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal Classical
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open GaussianPrimary

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
variable {n : ℕ} {M P Θ «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {w : ℝ // 0 < w}
local notation "Par" => (ℝ × P) × X
local notation "Mark" => (ℝ × P) × (X × (ℝ × ℝ))

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance packetChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance packetChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance packetFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-- The fixed material family to be placed in the different solving
charts. The compact shape set and upper width are specified before
the quadrature is elected. -/
structure GaussianPacketModel (n : ℕ) (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  cutoff : E n → ℝ
  smoothCutoff : ContDiff ℝ ∞ cutoff
  compactCutoff : HasCompactSupport cutoff
  frequency : P → E n →L[ℝ] ℝ
  smoothFrequency : ContDiff ℝ ∞ frequency
  reAmplitude : (ℝ × P) × E n → E (criticalDim n)
  imAmplitude : (ℝ × P) × E n → E (criticalDim n)
  smoothReal : ContDiff ℝ ∞ reAmplitude
  smoothImag : ContDiff ℝ ∞ imAmplitude
  shapes : Set P
  compactShapes : IsCompact shapes
  cap : ℝ

namespace GaussianPacketModel
variable (G : GaussianPacketModel n P)

def shapeReal (d : ℝ) (p : P) (y : X) : Y := G.cutoff y • G.reAmplitude ((d,p),y)
def shapeImag (d : ℝ) (p : P) (y : X) : Y := G.cutoff y • G.imAmplitude ((d,p),y)

def site (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (z : X) (d : Pos) (p : P) (fit : (fun y ↦ z+(d:ℝ) • y) '' tsupport G.cutoff ⊆ e.target)
    (K : Set X) (compact : IsCompact K) (seen : K ⊆ e.target) : FixedGaussianSite n M :=
  fixedWindowGaussianSite e he z d p G.cutoff G.frequency G.reAmplitude G.imAmplitude G.smoothCutoff
    G.compactCutoff G.smoothReal G.smoothImag fit K compact seen

/-- Read one quadrature on the wavelength scale around the observation.
The phase coordinates are independent real numbers on the compact
square. Evaluating at (cos θ, sin θ) or (sin θ, -cos θ) gives the
real or imaginary position of the same mark. -/
def fastPosition (b : Mark) (v : X) : Y :=
  let d := b.1.1
  let p := b.1.2
  let y := b.2.1 + d • v
  let angle := G.frequency p v
  let c := b.2.2.1
  let s := b.2.2.2
  (c*Real.cos angle-s*Real.sin angle) • (GaussianPrimary.envelope y • G.shapeReal d p y) -
    (s*Real.cos angle+c*Real.sin angle) • (GaussianPrimary.envelope y • G.shapeImag d p y)

theorem fastPosition_smooth : ContDiff ℝ ∞ (Function.uncurry G.fastPosition) := by
  unfold Function.uncurry fastPosition shapeReal shapeImag
  dsimp only
  have cut := G.smoothCutoff
  have re := G.smoothReal
  have im := G.smoothImag
  have freq := G.smoothFrequency
  have env := @GaussianPrimary.envelope_smooth n
  fun_prop

/-- Exact translation about the actual observation; the same affine
phase is used at both positions. -/
theorem fastPosition_recenter (d : Pos) (p : P) (z x v : X) :
    let w := (d:ℝ)^2
    let y := offset z d x
    let θ := GaussianPrimary.phase (G.frequency p) z x/w
    let realMark : Mark := (((d:ℝ),p),(y,(Real.cos θ,Real.sin θ)))
    let imagMark : Mark := (((d:ℝ),p),(y,(Real.sin θ,-Real.cos θ)))
    GaussianPrimary.realPosition (G.frequency p) (G.shapeReal d p) (G.shapeImag d p) z d (x+w • v) =
      w • G.fastPosition realMark v ∧
    GaussianPrimary.imagPosition (G.frequency p) (G.shapeReal d p) (G.shapeImag d p) z d (x+w • v) =
      w • G.fastPosition imagMark v := by
  intro w y θ realMark imagMark
  have hn : w ≠ 0 := pow_ne_zero 2 d.property.ne'
  have translate : x+w • v-z = (x-z)+w • v := by abel
  have phaseShift : GaussianPrimary.phase (G.frequency p) z (x+w • v)/w = θ+G.frequency p v := by
    change G.frequency p (x+w • v-z)/w=G.frequency p (x-z)/w+G.frequency p v
    rw [translate,map_add,map_smul,smul_eq_mul,add_div]
    field_simp [hn] <;> ring
  have offsetShift : offset z d (x+w • v)=y+(d:ℝ) • v := by
    change (d:ℝ)⁻¹ • (x+w • v-z)=(d:ℝ)⁻¹ • (x-z)+(d:ℝ) • v
    rw [translate,smul_add,smul_smul,show (d:ℝ)⁻¹*w=(d:ℝ) by dsimp [w]; field_simp [d.property.ne']]
  obtain ⟨re,im⟩ := GaussianPrimary.position_rotation (G.frequency p) (G.shapeReal d p) (G.shapeImag d p) z d (x+w • v)
  change _=Real.cos (GaussianPrimary.phase (G.frequency p) z (x+w • v)/w) • _ -
      Real.sin (GaussianPrimary.phase (G.frequency p) z (x+w • v)/w) • _ at re
  change _=Real.sin (GaussianPrimary.phase (G.frequency p) z (x+w • v)/w) • _ +
      Real.cos (GaussianPrimary.phase (G.frequency p) z (x+w • v)/w) • _ at im
  simp only [phaseShift,Real.cos_add,Real.sin_add,positionAmplitude,offsetShift] at re im
  constructor
  · rw [re]
    dsimp only [fastPosition,realMark]
    change _=w • _
    dsimp only [w]
    module
  · rw [im]
    dsimp only [fastPosition,imagMark]
    dsimp only [w]
    module

/-- One fixed compact evaluation of the normalized derivatives before
any centers, chart observations, individual widths, or phases exist. -/
theorem exists_fastPosition_fee (m : ℕ) :
    ∃ B > 0, ∀ d ∈ Icc (0:ℝ) G.cap, ∀ p ∈ G.shapes, ∀ y ∈ tsupport G.cutoff,
      ∀ c ∈ Icc (-1:ℝ) 1, ∀ s ∈ Icc (-1:ℝ) 1, ∀ j ≤ m+1,
      ‖iteratedFDeriv ℝ j (G.fastPosition ((d,p),(y,(c,s)))) 0‖ ≤ B := by
  let unit := Icc (-1:ℝ) 1
  let K : Set (Mark × X) := ((Icc (0:ℝ) G.cap ×ˢ G.shapes) ×ˢ
    (tsupport G.cutoff ×ˢ (unit ×ˢ unit))) ×ˢ {0}
  have comp : IsCompact K :=
    ((isCompact_Icc.prod G.compactShapes).prod
      (G.compactCutoff.prod (isCompact_Icc.prod isCompact_Icc))).prod (isCompact_singleton)
  obtain ⟨B,hB,allJets⟩ := exists_normalized_profile_fee G.fastPosition K comp (m+1)
    (fun j _ ↦ (spatial_slice_jet_continuous (Function.uncurry G.fastPosition) G.fastPosition_smooth j).continuousOn)
  refine ⟨B,hB,?_⟩
  intro d hd p hp y hy c hc s hs j hj
  exact allJets _ 0 ⟨⟨⟨hd,hp⟩,hy,hc,hs⟩,mem_singleton _⟩ j hj

end GaussianPacketModel

/-- Native packet bounds compare a separate value and the next weighted
derivative at each order. In a wavelength chart the original amplitude
is exactly the wavelength, hence rate one for the first derivative. -/
private theorem packet_of_wavelength_profile (e : OpenPartialHomeomorph M X) (x : X) (hx : x ∈ e.target)
    (F : M → Y) (w : Pos) (m : ℕ) (ell B : ℝ) (hel : 0 ≤ ell) (hB : 0 ≤ B)
    (f : X → Y) (smooth : ContDiff ℝ ∞ f)
    (germ : (F ∘ (e.symm : X → M)) =ᶠ[𝓝 x] fun t ↦ (w:ℝ) • f ((w:ℝ)⁻¹ • (t-x)))
    (jets : ∀ j ≤ m+1, ‖iteratedFDeriv ℝ j f 0‖ ≤ B) :
    NativePacketBound e x m ell F ((max 1 (ell/(w:ℝ)))^m*(max 1 (w:ℝ)*B)) := by
  let A := max 1 (ell/(w:ℝ))
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ := zero_le_one.trans hA
  have hAm := one_le_pow₀ hA (n:=m)
  have hU : B ≤ max 1 (w:ℝ)*B := by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (w:ℝ)) hB
  have hU₀ := hB.trans hU
  refine ⟨?_,?_⟩
  · have eq : F (e.symm x)=(w:ℝ) • f 0 := by simpa only [comp_apply,sub_self,smul_zero] using germ.eq_of_nhds
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos w.property]
    have v : ‖f 0‖ ≤ B := by simpa only [norm_iteratedFDeriv_zero] using jets 0 (by omega)
    exact (mul_le_mul_of_nonneg_left v w.property.le).trans
      ((mul_le_mul_of_nonneg_right (le_max_right 1 (w:ℝ)) hB).trans
        (by simpa using mul_le_mul_of_nonneg_right hAm hU₀))
  · intro j hj
    have native := physicalIncrement_iteratedFDeriv w 1 x f (j+1) isOpen_univ
      ((smooth.of_le (show ((j+1:ℕ):ℕ∞ω) ≤ ∞ by simp)).contDiffOn) (x:=x) (mem_univ _)
    simp only [mul_one,sub_self,smul_zero] at native
    have weighted : ell^j*((w:ℝ)*(w:ℝ)⁻¹^(j+1)) = (ell/(w:ℝ))^j := by
      rw [div_eq_mul_inv,mul_pow,pow_succ]
      calc
        _ = ell^j*(w:ℝ)⁻¹^j*((w:ℝ)*(w:ℝ)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ w.property.ne',mul_one]
    have factor : 0 ≤ (w:ℝ)*(w:ℝ)⁻¹^(j+1) := mul_nonneg w.property.le (pow_nonneg (inv_nonneg.mpr w.property.le) _)
    rw [iteratedFDerivWithin_of_isOpen _ e.open_target hx,(germ.iteratedFDeriv ℝ _).eq_of_nhds,
      native,norm_smul,Real.norm_eq_abs,abs_of_nonneg factor,←mul_assoc,weighted]
    have ratio : (ell/(w:ℝ))^j ≤ A^m :=
      (pow_le_pow_left₀ (div_nonneg hel w.property.le) (le_max_right 1 _) j).trans
        (pow_le_pow_right₀ hA hj)
    exact mul_le_mul ratio ((jets (j+1) (by omega)).trans hU) (norm_nonneg _) (pow_nonneg hA₀ _)

private theorem gaussianPacket_mono {e : OpenPartialHomeomorph M X} {z : X} {g : ℕ} {ell C «D» : ℝ}
    {F : M → Y} (h : NativePacketBound e z g ell F C) (upper : C ≤ «D») : NativePacketBound e z g ell F «D» :=
  ⟨h.1.trans upper,fun j hj ↦ (h.2 j hj).trans upper⟩

namespace GaussianPacketModel
variable (G : GaussianPacketModel n P)

/-- A position price in its solving chart. This is the complete
oscillatory field, including the carrier when taking high derivatives. -/
theorem exists_native_position_fee (m : ℕ) :
    ∃ C > 0, ∀ (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (z : X) (d : Pos) (p : P), (d:ℝ) ≤ G.cap → p ∈ G.shapes →
    ∀ (fit : (fun y ↦ z+(d:ℝ) • y) '' tsupport G.cutoff ⊆ e.target)
      (K : Set X) (compact : IsCompact K) (seen : K ⊆ e.target),
    let S := G.site e he z d p fit K compact seen
    ∀ x ∈ e.target, ∀ ell ≥ 0, let fee := (max 1 (ell/(d:ℝ)^2))^m*C
      NativePacketBound e x m ell S.realPosition fee ∧ NativePacketBound e x m ell S.imagPosition fee := by
  obtain ⟨B,hB,held⟩ := G.exists_fastPosition_fee m
  let C := max 1 (G.cap^2)*B
  have large : 1 ≤ max 1 (G.cap^2) := le_max_left _ _
  have positive : 0 < C := mul_pos (lt_of_lt_of_le zero_lt_one large) hB
  refine ⟨C,positive,?_⟩
  intro e he z d p hd hp fit K compact seen S x hx ell hel fee
  let w : Pos := ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩
  let y := offset z d x
  let θ := GaussianPrimary.phase (G.frequency p) z x/(w:ℝ)
  let rm : Mark := (((d:ℝ),p),(y,(Real.cos θ,Real.sin θ)))
  let im : Mark := (((d:ℝ),p),(y,(Real.sin θ,-Real.cos θ)))
  have hfee : 0 ≤ fee := mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) positive.le
  by_cases active : y ∈ tsupport G.cutoff
  · have cosBound : Real.cos θ ∈ Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have sinBound : Real.sin θ ∈ Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
    have cosNeg : -Real.cos θ ∈ Icc (-1:ℝ) 1 := ⟨by linarith [cosBound.2],by linarith [cosBound.1]⟩
    have back (t : X) : x+(w:ℝ) • ((w:ℝ)⁻¹ • (t-x))=t := by
      rw [smul_smul,mul_inv_cancel₀ w.property.ne',one_smul]; abel
    have reframe (t : X) := G.fastPosition_recenter d p z x ((w:ℝ)⁻¹ • (t-x))
    have representation (t : X) :
        S.localReal t=(w:ℝ) • G.fastPosition rm ((w:ℝ)⁻¹ • (t-x)) ∧
        S.localImag t=(w:ℝ) • G.fastPosition im ((w:ℝ)⁻¹ • (t-x)) := by
      have h := reframe t
      change S.localReal (x+(w:ℝ) • ((w:ℝ)⁻¹ • (t-x)))=_ ∧ S.localImag (x+(w:ℝ) • ((w:ℝ)⁻¹ • (t-x)))=_ at h
      simpa only [back] using h
    have slice (b : Mark) : ContDiff ℝ ∞ (G.fastPosition b) :=
      G.fastPosition_smooth.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun t : X ↦ (b,t)))
    have widen : max 1 (w:ℝ)*B ≤ C :=
      mul_le_mul_of_nonneg_right (max_le_max_left 1 (pow_le_pow_left₀ d.property.le hd 2)) hB.le
    have upper := mul_le_mul_of_nonneg_left widen (pow_nonneg (zero_le_one.trans (le_max_left 1 (ell/(w:ℝ)))) m)
    constructor
    · apply gaussianPacket_mono _ upper
      apply packet_of_wavelength_profile e x hx S.realPosition w m ell B hel hB.le (G.fastPosition rm) (slice rm)
      · exact (S.real_placement.2.2 x hx).trans (Filter.Eventually.of_forall (fun t ↦ (representation t).1))
      · exact held d ⟨d.property.le,hd⟩ p hp y active _ cosBound _ sinBound
    · apply gaussianPacket_mono _ upper
      apply packet_of_wavelength_profile e x hx S.imagPosition w m ell B hel hB.le (G.fastPosition im) (slice im)
      · exact (S.imag_placement.2.2 x hx).trans (Filter.Eventually.of_forall (fun t ↦ (representation t).2))
      · exact held d ⟨d.property.le,hd⟩ p hp y active _ sinBound _ cosNeg
  · have off : e.symm x ∉ S.physicalBody := by
      rintro ⟨t,ht,eq⟩
      have back : t = x := (e.right_inv (show t ∈ e.target from S.footprintIn ht)).symm.trans
        ((congrArg (fun q ↦ e q) eq).trans (e.right_inv hx))
      exact active ((S.offset_mem_iff x).mpr (back ▸ ht))
    exact ⟨gaussianPacket_mono (nativePacketBound_off_support _ e x hx (fun hit ↦ off (S.real_placement.2.1 hit)) m ell) hfee,
      gaussianPacket_mono (nativePacketBound_off_support _ e x hx (fun hit ↦ off (S.imag_placement.2.1 hit)) m ell) hfee⟩

/-- A single finite-atlas charge. The fixed outer windows are physical
subsets of the manifold. The source center, native atlas scale, mark
and its two wavelength-scale positions are all subsequently chosen. -/
structure AtlasPrice [Fintype «ι»] (A : BufferedScalarAtlas «ι» n M) (window : «ι» → Set M) (m : ℕ) where
  price : ℝ
  positive : 0 < price
  observe : ∀ (c : «ι» → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (i : «ι»)
    (z : X) (d : Pos) (p : P), (d:ℝ) ≤ G.cap → p ∈ G.shapes →
    ∀ (fit : (fun y ↦ z+(d:ℝ) • y) '' tsupport G.cutoff ⊆ (A.nativeCharts c s i).target)
      (K : Set X) (compact : IsCompact K) (inside : K ⊆ (A.nativeCharts c s i).target),
    let e := A.nativeCharts c s i
    let S := G.site e (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s) z d p fit K compact inside
    S.physicalBody ⊆ window i →
    ∀ b x, x ∈ A.observationSet c s b → ∀ ell : ℝ, 0 ≤ ell → ell ≤ 1 →
    let fee := (max 1 (ell/(d:ℝ)^2))^m*price
    NativePacketBound (A.nativeCharts c s b) x m ell S.realPosition fee ∧
      NativePacketBound (A.nativeCharts c s b) x m ell S.imagPosition fee

/-- Buy both the complete local Gaussian and the derivatives of every
actual chart change simultaneously on the fixed physical buffers. -/
def atlasPrice [Fintype «ι»] (A : BufferedScalarAtlas «ι» n M) (window : «ι» → Set M)
    (closed : ∀ a, IsClosed (window a)) (inside : ∀ a, window a ⊆ (A.chart a).source)
    (m : ℕ) : G.AtlasPrice A window m := by
  let C := (G.exists_native_position_fee (M:=M) m).choose
  have hC : 0 < C := (G.exists_native_position_fee (M:=M) m).choose_spec.1
  have localBound := (G.exists_native_position_fee (M:=M) m).choose_spec.2
  let T := (A.exists_packet_transition_price window closed inside m).choose
  have hT : 1 ≤ T := (A.exists_packet_transition_price window closed inside m).choose_spec.1
  have transitions := (A.exists_packet_transition_price window closed inside m).choose_spec.2
  let Q := packetTransitionPrice T m
  have hT₀ := zero_le_one.trans hT
  have hQ : 0 < Q := by
    dsimp only [Q,packetTransitionPrice]
    positivity
  refine ⟨Q*C,mul_pos hQ hC,?_⟩
  intro c s hs i z d p hd hp fit K compact target e S carried b x hx ell hel hell fee
  let v := A.nativeCharts c s b
  let L := (max 1 (ell/(d:ℝ)^2))^m
  have hL : 0 ≤ L := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hfee : 0 ≤ fee := mul_nonneg hL (mul_nonneg hQ.le hC.le)
  have vx : x ∈ v.target := nativeOuterCutoff_support_in_chart (A.supportCutoff b) _ _ hx
  by_cases hit : v.symm x ∈ S.physicalBody
  · have he := nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s
    have hv := nativeChart_mem_maximalAtlas (A.smoothChart b) (c b) s
    have source : v.symm x ∈ e.source := S.body_in hit
    have solve := localBound e he z d p hd hp fit K compact target (e (v.symm x)) (e.map_source source) ell hel
    have tr := transitions c s hs i b x hx (carried hit)
    have move (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (h : NativePacketBound e (e (v.symm x)) m ell F (L*C)) :
        NativePacketBound v x m ell F fee := by
      have bound := nativePacketBound_chart_transition e v he hv F smooth x vx source m ell hel hell T (L*C) hT tr h
      change NativePacketBound v x m ell F (Q*(L*C)) at bound
      simpa only [show Q*(L*C)=fee by change Q*(L*C)=L*(Q*C); ring] using bound
    exact ⟨move _ S.real_placement.1 solve.1,move _ S.imag_placement.1 solve.2⟩
  · exact ⟨gaussianPacket_mono (nativePacketBound_off_support _ v x vx (fun q ↦ hit (S.real_placement.2.1 q)) m ell) hfee,
      gaussianPacket_mono (nativePacketBound_off_support _ v x vx (fun q ↦ hit (S.imag_placement.2.1 q)) m ell) hfee⟩

end GaussianPacketModel

namespace FixedGaussianSite
variable (S : FixedGaussianSite n M)

/-- Unweighted, still oscillatory real velocity in the source chart. -/
def sourceOscillation (x u : X) : Y :=
  let y := offset S.center S.width x
  let θ := GaussianPrimary.phase S.covector S.center x/(S.width:ℝ)^2
  envelope y • (Real.cos θ • realRow S.covector S.realProfile S.imagProfile S.width y u -
    Real.sin θ • imagRow S.covector S.realProfile S.imagProfile S.width y u)

theorem sourceOscillation_eq {x : X} (seen : x ∈ S.chart.target) (u : X) :
    weightChartVelocity S.chart S.realPosition x u = S.sourceOscillation x u := by
  let y := offset S.center S.width x
  have back : S.center+(S.width:ℝ) • y=x := by
    dsimp only [y,offset]; rw [smul_smul,mul_inv_cancel₀ S.width.property.ne',one_smul]; abel
  have raw := (GaussianPrimary.position_derivatives S.covector S.realProfile S.imagProfile S.width.property.ne' S.center y u
    ((S.smoothCutoff.smul S.smoothReal).differentiable (by simp) y)
    ((S.smoothCutoff.smul S.smoothImag).differentiable (by simp) y)).1
  rw [back] at raw
  unfold weightChartVelocity
  erw [←fderiv_chart_repr_apply S.realPosition S.chart S.maximal seen (S.real_placement.1.contMDiffAt.mdifferentiableAt (by simp)) u,
    (S.real_placement.2.2 x seen).fderiv_eq (𝕜:=ℝ)]
  exact raw

/-- Original local linear strain in arbitrary observing coordinates.
The reference is evaluated in the observing chart. Each oscillatory
velocity takes the corresponding vector through the true Jacobian. -/
def observedProjection (ob : OpenPartialHomeomorph M X) (F : M → Y) (σ : ℝ) (u v x : X) : ℝ :=
  let T := (S.chart : M → X) ∘ (ob.symm : X → M)
  let V := fun a ↦ S.sourceOscillation (T x) (fderiv ℝ T x a)
  σ⁻¹*(inner ℝ (weightChartVelocity ob F x u) (V v) + inner ℝ (V u) (weightChartVelocity ob F x v))

theorem observedProjection_eqOn (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (F : M → Y) (σ : ℝ) (u v : X) :
    EqOn (fun x ↦ quarticPacketComponent ob u v (linearStrain (I:=IM) σ F S.realPosition) x)
      (S.observedProjection ob F σ u v) (ob.target ∩ (ob.symm : X → M) ⁻¹' S.chart.source) := by
  intro x hx
  let T := (S.chart : M → X) ∘ (ob.symm : X → M)
  have row (a : X) : weightChartVelocity ob S.realPosition x a = S.sourceOscillation (T x) (fderiv ℝ T x a) := by
    rw [weightChartVelocity_chart_transition S.chart ob S.maximal hob S.realPosition x a hx.1 hx.2]
    exact S.sourceOscillation_eq (S.chart.map_source hx.2) _
  change σ⁻¹*(inner ℝ (weightChartVelocity ob F x u) (weightChartVelocity ob S.realPosition x v)+
    inner ℝ (weightChartVelocity ob S.realPosition x u) (weightChartVelocity ob F x v)) = _
  rw [row u,row v] <;> rfl

/-- Convert a bound on the explicitly projected row on a source
overlap into a jet of the actual global strain. The exterior branch
has no cost at any order. -/
theorem linearStrain_jet_on_support (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (F : M → Y) (σ : ℝ) (u v x : X) (hx : x ∈ ob.target) (k : ℕ) (ell C : ℝ) (hC : 0 ≤ C)
    (active : ob.symm x ∈ S.physicalBody → Nonempty (QuarticComponentJet (S.observedProjection ob F σ u v) x k ell C)) :
    Nonempty (QuarticComponentJet (fun t ↦ quarticPacketComponent ob u v (linearStrain (I:=IM) σ F S.realPosition) t) x k ell C) := by
  let actual := fun t ↦ quarticPacketComponent ob u v (linearStrain (I:=IM) σ F S.realPosition) t
  by_cases hit : ob.symm x ∈ S.physicalBody
  · obtain ⟨p⟩ := active hit
    let U := ob.target ∩ (ob.symm : X → M) ⁻¹' S.chart.source
    have openU : IsOpen U := ob.isOpen_inter_preimage_symm S.chart.open_source
    have mem : x ∈ p.window ∩ U := ⟨p.mem,hx,S.body_in hit⟩
    have openW := p.isOpen.inter openU
    have eq : EqOn actual (S.observedProjection ob F σ u v) (p.window ∩ U) :=
      (S.observedProjection_eqOn ob hob F σ u v).mono inter_subset_right
    refine ⟨⟨_,openW,mem,(p.reg.mono inter_subset_left).congr_of_mem (fun _ hy ↦ eq hy) mem,?_⟩⟩
    rw [eq.iteratedFDerivWithin k mem]
    exact p.restrict_bound openW mem
  · let U := ob.target ∩ (ob.symm : X → M) ⁻¹' S.physicalBodyᶜ
    have op : IsOpen U := ob.isOpen_inter_preimage_symm S.compact_body.isClosed.isOpen_compl
    have loc : x ∈ U := ⟨hx,hit⟩
    have eq : EqOn actual (fun _ ↦ (0:ℝ)) U := by
      intro t ht
      have killed := (S.source_off_germ ht.2).1.comp_tendsto
        ((ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds ht.1)).tendsto)
      have zero : fderiv ℝ (S.realPosition ∘ (ob.symm : X → M)) t=0 := by
        change (S.realPosition ∘ (ob.symm : X → M)) =ᶠ[𝓝 t] (fun _ ↦ (0:Y)) at killed
        erw [killed.fderiv_eq (𝕜:=ℝ),fderiv_const] <;> rfl
      have vel (a : X) : weightChartVelocity ob S.realPosition t a=0 := by
        unfold weightChartVelocity
        erw [←fderiv_chart_repr_apply S.realPosition ob hob ht.1 (S.real_placement.1.contMDiffAt.mdifferentiableAt (by simp)) a,zero] <;> rfl
      change σ⁻¹*(inner ℝ (weightChartVelocity ob F t u) (weightChartVelocity ob S.realPosition t v)+
        inner ℝ (weightChartVelocity ob S.realPosition t u) (weightChartVelocity ob F t v)) = 0
      simp [vel]
    refine ⟨⟨U,op,loc,contDiffWithinAt_const.congr_of_mem (fun _ hy ↦ eq hy) loc,?_⟩⟩
    rw [eq.iteratedFDerivWithin k loc]
    cases k with
    | zero => simpa only [norm_iteratedFDerivWithin_zero,norm_zero,mul_zero] using hC
    | succ j => simpa only [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j),Pi.zero_apply,norm_zero,mul_zero] using hC

end FixedGaussianSite

namespace FixedGaussianSite
variable (S : FixedGaussianSite n M)

/-- The two transport projections prior to the final carrier rotation.
The reference derivatives enter symmetrically at the marked point. -/
def projectedQuadrature (imag : Bool) (F : M → Y) (σ : ℝ) (u v x : X) : ℝ :=
  let y := offset S.center S.width x
  let V := fun a ↦ if imag then imagRow S.covector S.realProfile S.imagProfile S.width y a
    else realRow S.covector S.realProfile S.imagProfile S.width y a
  σ⁻¹*(envelope y*(inner ℝ (weightChartVelocity S.chart F x u) (V v)+
    inner ℝ (V u) (weightChartVelocity S.chart F x v)))

def sourceProjection (F : M → Y) (σ : ℝ) (u v x : X) : ℝ :=
  let θ := GaussianPrimary.phase S.covector S.center x/(S.width:ℝ)^2
  Real.cos θ*S.projectedQuadrature false F σ u v x - Real.sin θ*S.projectedQuadrature true F σ u v x

theorem sourceProjection_eqOn (F : M → Y) (σ : ℝ) (u v : X) :
    EqOn (fun x ↦ chartTensorField S.chart (linearStrain (I:=IM) σ F S.realPosition) x u v)
      (S.sourceProjection F σ u v) S.chart.target := by
  intro x hx
  change σ⁻¹*(inner ℝ (weightChartVelocity S.chart F x u) (weightChartVelocity S.chart S.realPosition x v)+
    inner ℝ (weightChartVelocity S.chart S.realPosition x u) (weightChartVelocity S.chart F x v)) = _
  rw [S.sourceOscillation_eq hx u,S.sourceOscillation_eq hx v]
  simp only [sourceOscillation,sourceProjection,projectedQuadrature,Bool.false_eq_true,if_false,if_true,
    real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right]
  ring

private theorem strainTensor_regular (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (σ : ℝ) :
    ContDiffOn ℝ ∞ (chartTensorField e (linearStrain (I:=IM) σ F S.realPosition)) e.target := by
  change ContDiffOn ℝ ∞ (chartTensorField e (σ⁻¹ • metricCrossTerm (I:=IM) F S.realPosition)) e.target
  rw [chartTensorField_smul]
  exact (chartTensorField_metricCrossTerm_contDiffOn e he _ _ smooth S.real_placement.1).const_smul (σ⁻¹)

/-- Transport the real projection smallness from one source point.
Every derivative on the right-hand side is in that source chart
and still acts on both carrier terms. -/
theorem observed_projection_bound (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (σ : ℝ) (x : X) (hx : x ∈ ob.target)
    (hit : ob.symm x ∈ S.physicalBody) (k : ℕ) (ell T C : ℝ) (hel : 0 < ell) (small : ell ≤ 1)
    (hT : 0 ≤ T) (hC : 0 ≤ C) :
    let transition := (S.chart : M → X) ∘ (ob.symm : X → M)
    (∀ j, 1 ≤ j → j ≤ k+1 → ‖iteratedFDeriv ℝ j transition x‖ ≤ T^j) →
    (∀ q ≤ k, ∀ u v : X, ell^q*‖iteratedFDeriv ℝ q (S.sourceProjection F σ u v) (transition x)‖ ≤ C*‖u‖*‖v‖) →
    ∀ u v : X, Nonempty (QuarticComponentJet (S.observedProjection ob F σ u v) x k ell
      ((packetTransportPrice T k*C)*(‖u‖*‖v‖))) := by
  intro R changed solved u v
  let U := ob.target ∩ (ob.symm : X → M) ⁻¹' S.chart.source
  have op : IsOpen U := ob.isOpen_inter_preimage_symm S.chart.open_source
  have atX : x ∈ U := ⟨hx,S.body_in hit⟩
  have maps : MapsTo R U S.chart.target := fun _ hy ↦ S.chart.map_source hy.2
  let tensor := chartTensorField S.chart (linearStrain (I:=IM) σ F S.realPosition)
  have fixed (a b : X) : (fun y ↦ tensor y a b) =ᶠ[𝓝 (R x)] S.sourceProjection F σ a b :=
    Filter.eventuallyEq_of_mem (S.chart.open_target.mem_nhds (maps atX)) (S.sourceProjection_eqOn F σ a b)
  have cost := packetTransport_chart_jet S.chart.open_target op R (maximalTransition_contDiffOn S.maximal hob)
    maps tensor (S.strainTensor_regular S.chart S.maximal F smooth σ) x atX k ell T C hel small hT hC changed
    (fun q hq a b ↦ by rw [((fixed a b).iteratedFDeriv ℝ q).eq_of_nhds]; exact solved q hq a b) u v
  have observed := S.observedProjection_eqOn ob hob F σ u v
  have gain : EqOn (S.observedProjection ob F σ u v)
      (fun y ↦ tensor (R y) (fderiv ℝ R y u) (fderiv ℝ R y v)) U := by
    intro y hy
    exact (observed hy).symm.trans (quarticPacketComponent_chart_transition S.chart ob S.maximal hob
      (linearStrain (I:=IM) σ F S.realPosition) y u v hy.1 hy.2)
  have scalar := ((S.strainTensor_regular ob hob F smooth σ).clm_apply (contDiffOn_const (c:=u))).clm_apply
    (contDiffOn_const (c:=v))
  have localReg : ContDiffWithinAt ℝ k (S.observedProjection ob F σ u v) U x :=
    (((scalar x hx).of_le (by simp)).mono inter_subset_left).congr_of_mem (fun _ hy ↦ (observed hy).symm) atX
  refine ⟨⟨U,op,atX,localReg,?_⟩⟩
  rw [gain.iteratedFDerivWithin k atX,iteratedFDerivWithin_of_isOpen _ op atX]
  exact cost

end FixedGaussianSite

section PhysicalAtlas
variable [Fintype «ι»]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M

/-- The finite atlas constant for transporting the remaining projected
strain. It is selected from the original physical windows and the
grade, with no centers, native widths, or reached reference. -/
def gaussianProjectionTransition (A : BufferedScalarAtlas «ι» n M) (W : «ι» → Set M)
    (closed : ∀ i, IsClosed (W i)) (inside : ∀ i, W i ⊆ (A.chart i).source) (m : ℕ) : ℝ :=
  (A.exists_packet_transition_price W closed inside m).choose

def gaussianProjectionFactor (A : BufferedScalarAtlas «ι» n M) (W : «ι» → Set M)
    (closed : ∀ i, IsClosed (W i)) (inside : ∀ i, W i ⊆ (A.chart i).source) (m : ℕ) : ℝ :=
  1+∑ j ∈ Finset.range (m+1), packetTransportPrice (gaussianProjectionTransition A W closed inside m) j

private theorem packetTransport_nonneg {T : ℝ} (h : 0 ≤ T) (k : ℕ) : 0 ≤ packetTransportPrice T k := by
  unfold packetTransportPrice
  positivity

theorem gaussianProjectionFactor_spec (A : BufferedScalarAtlas «ι» n M) (W : «ι» → Set M)
    (closed : ∀ i, IsClosed (W i)) (inside : ∀ i, W i ⊆ (A.chart i).source) (m : ℕ) :
    let T := gaussianProjectionTransition A W closed inside m
    let C := gaussianProjectionFactor A W closed inside m
    1 ≤ T ∧ 0 ≤ C ∧ (∀ k ≤ m, packetTransportPrice T k ≤ C) ∧
    ∀ c (s : Pos), (s:ℝ) ≤ 1 → ∀ i b x, x ∈ A.observationSet c s b → (A.nativeCharts c s b).symm x ∈ W i →
    ∀ j, 1 ≤ j → j ≤ m+1 → ‖iteratedFDeriv ℝ j ((A.nativeCharts c s i) ∘ (A.nativeCharts c s b).symm) x‖ ≤ T^j := by
  intro T C
  obtain ⟨large,transport⟩ := (A.exists_packet_transition_price W closed inside m).choose_spec
  have ht : 0 ≤ T := zero_le_one.trans large
  have sumNonneg : 0 ≤ ∑ j ∈ Finset.range (m+1),packetTransportPrice T j :=
    Finset.sum_nonneg fun i _ ↦ packetTransport_nonneg ht i
  refine ⟨large,by change 0 ≤ 1+_; linarith,?_,transport⟩
  intro k hk
  have term := Finset.single_le_sum (fun i _ ↦ packetTransport_nonneg ht i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  change packetTransportPrice T k ≤ 1+∑ j ∈ Finset.range (m+1),packetTransportPrice T j
  linarith

/-- Actual assignment of the fixed cutoff family on a reached atlas.
The carrier support is the affine image of the true cutoff. It must
fit the physical window bought for its assigned source chart. -/
structure GaussianAtlasMarks (G : GaussianPacketModel n P) (L : Site) (Θ : Type*) where
  source : Θ → «ι»
  center : Θ → X
  width : Θ → Pos
  shape : Θ → P
  bounded : ∀ θ, (width θ:ℝ) ≤ G.cap
  belongs : ∀ θ, shape θ ∈ G.shapes
  fits : ∀ θ, (fun y ↦ center θ+(width θ:ℝ) • y) '' tsupport G.cutoff ⊆ (L.chart (source θ)).target
  carried : ∀ θ, (L.chart (source θ)).symm '' ((fun y ↦ center θ+(width θ:ℝ) • y) '' tsupport G.cutoff) ⊆ L.window (source θ)
  observation : Θ → Set X
  compact : ∀ θ, IsCompact (observation θ)
  target : ∀ θ, observation θ ⊆ (L.chart (source θ)).target

/-- Number of powers of the actual ratio d/b sufficient for the
remaining 13/8 in the first-weight strain. Its selection uses only
the block. -/
def gaussianProjectionOrder (r : ℕ) : ℕ := ⌈(13/8:ℝ)/physicalFeedbackMargin r⌉₊

theorem gaussianProjectionOrder_spec (r : ℕ) :
    (13/8:ℝ) ≤ physicalFeedbackMargin r*(gaussianProjectionOrder r:ℝ) := by
  have buy : (13/8:ℝ)/physicalFeedbackMargin r ≤ (gaussianProjectionOrder r:ℝ) := Nat.le_ceil _
  simpa only [mul_comm] using (div_le_iff₀ (physicalFeedbackMargin_pos r)).mp buy

theorem nativeGridDepth_pays_gaussianProjection (r : ℕ) : gaussianProjectionOrder r ≤ nativeGridFeedbackDepth n r+1 := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (physicalFeedbackMargin_pos r)).mpr
  have bound := (nativeGridFeedbackDepth_spec n r).1
  linarith

/-- For the actual incoming state and smoother the radius in the
primary remainder is the physical buffer b. Its exponent is read from
that very state, before the subsequent center or angular mark. -/
theorem gaussian_radius_buffer_margin {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : Pos}
    {hs : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock}
    {metric : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)}
    {Fstar : M → Y} {σ : ℝ} {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard A c s hs blocks metric Fstar σ r p)
    (scale : (blocks r).ε=blockExponent r/2048) {x : ℝ} (coarse : blockExponent r ≤ x) :
    Real.sqrt (p.amplitude^x)/(p.width*p.amplitude^(blocks r).ε) ≤ p.amplitude^(physicalFeedbackMargin r) := by
  have buffer : p.width*p.amplitude^(blocks r).ε=p.amplitude^(p.incomingExponent+(blocks r).ε) :=
    (Real.rpow_add p.positive _ _).symm
  rw [buffer,Real.sqrt_eq_rpow,←Real.rpow_mul p.positive.le,←Real.rpow_sub p.positive]
  apply Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
  linarith only [std.feedback_margin scale,coarse]

namespace GaussianAtlasMarks
variable {G : GaussianPacketModel n P} {L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} («D» : GaussianAtlasMarks G L Θ)
def material (θ : Θ) : FixedGaussianSite n M :=
  G.site (L.chart («D».source θ)) (nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) (L.center _) L.scale)
    («D».center θ) («D».width θ) («D».shape θ) («D».fits θ) («D».observation θ) («D».compact θ) («D».target θ)

/-- The two sampled bands always have wavelength at least the reached
smoother's native width. This uses the actual fine-block exponent. -/
theorem fine_width_le {r : ℕ} (β : ℝ) (beta : 0 ≤ β) (fine : L.exponent=blockExponent r+2*β)
    (θ : Θ) (x : ℝ) (band : x=blockExponent r ∨ x=blockExponent r+2*β)
    (radius : («D».width θ:ℝ)=Real.sqrt (L.amplitude^x)) : L.δ ≤ («D».width θ:ℝ)^2 := by
  rw [radius,Real.sq_sqrt (Real.rpow_nonneg L.positive.le _)]
  apply Real.rpow_le_rpow_of_exponent_ge L.positive L.small
  rw [fine]
  rcases band with rfl|rfl <;> linarith

variable {F : Type*} [MeasurableSpace Θ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure Θ} {φ : Θ → F} {N : ℕ} (R : PositiveMomentRule μ φ N)

/-- Once the tuple is fixed, no loss in any positive order is paid
for the positions in a coarse or fine wavelength. -/
theorem native_at_rule (m : ℕ) (A : G.AtlasPrice L.atlas L.window m)
    (wide : ∀ i, L.δ ≤ («D».width (R.node i):ℝ)^2) :
    ∀ b x, x ∈ L.obs b → ∀ i,
    NativePacketBound (L.chart b) x m L.δ ((«D».material (R.node i)).realPosition) A.price ∧
      NativePacketBound (L.chart b) x m L.δ ((«D».material (R.node i)).imagPosition) A.price := by
  intro b x hx i
  let θ := R.node i
  have ellPos : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have one : L.δ ≤ 1 := Real.rpow_le_one L.positive.le L.small L.exponent_nonneg
  have ratio : L.δ/(«D».width θ:ℝ)^2 ≤ 1 := (div_le_one (sq_pos_of_pos («D».width θ).property)).mpr (wide i)
  have atMark := A.observe L.center L.scale L.smallScale («D».source θ) («D».center θ) («D».width θ) («D».shape θ)
    («D».bounded θ) («D».belongs θ) («D».fits θ) («D».observation θ) («D».compact θ) («D».target θ)
    («D».carried θ) b x hx L.δ ellPos.le one
  simp only [max_eq_left ratio,one_pow,one_mul] at atMark
  exact atMark

/-- The only analytic input for the primary homogeneous error is the
original, angle-resolved reference projection in the solving chart at
the marked point. It is tested on the actual cutoff support. -/
def ProjectedResidual (m : ℕ) (E : ℝ) : Prop :=
  ∀ i : Fin N, ∀ x ∈ («D».material (R.node i)).footprint, ∀ q ≤ m, ∀ u v : X,
    L.δ^q*‖iteratedFDeriv ℝ q ((«D».material (R.node i)).sourceProjection L.reference L.σ u v) x‖ ≤
      (E*L.amplitude^(13/8:ℝ))*‖u‖*‖v‖

private theorem projected_at_rule (m : ℕ) (E : ℝ) (hE : 0 ≤ E) (solved : «D».ProjectedResidual R m E) :
    let B := gaussianProjectionFactor L.atlas L.window L.closed L.inside m
    ∀ b x, x ∈ L.obs b → ∀ i k, k ≤ m → ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (L.chart b) u v
        (linearStrain (I:=IM) L.σ L.reference («D».material (R.node i)).realPosition) y)
        x k L.δ ((B*E*L.amplitude^(13/8:ℝ))*(‖u‖*‖v‖))) := by
  intro B b x hx i k hk u v
  let S := «D».material (R.node i)
  let a := «D».source (R.node i)
  let ob := L.chart b
  let T := gaussianProjectionTransition L.atlas L.window L.closed L.inside m
  have early := gaussianProjectionFactor_spec L.atlas L.window L.closed L.inside m
  have tPos : 0 ≤ T := zero_le_one.trans early.1
  have Cpos : 0 ≤ E*L.amplitude^(13/8:ℝ) := mul_nonneg hE (Real.rpow_nonneg L.positive.le _)
  have total : 0 ≤ (B*E*L.amplitude^(13/8:ℝ))*(‖u‖*‖v‖) :=
    mul_nonneg (mul_nonneg (mul_nonneg early.2.1 hE) (Real.rpow_nonneg L.positive.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hb := nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have obs := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hx
  apply S.linearStrain_jet_on_support ob hb L.reference L.σ u v x obs k L.δ _ total
  intro hit
  have inside : ob.symm x ∈ L.window a := «D».carried (R.node i) hit
  have atSource : S.chart (ob.symm x) ∈ S.footprint := by
    obtain ⟨y,hy,back⟩ := hit
    rw [←back,S.chart.right_inv (S.footprintIn hy)]
    exact hy
  let tran := early.2.2.2 L.center L.scale L.smallScale a b x hx inside
  have row := S.observed_projection_bound ob hb L.reference L.smooth L.σ x obs hit k L.δ T _ (Real.rpow_pos_of_pos L.positive _)
    (Real.rpow_le_one L.positive.le L.small L.exponent_nonneg) tPos Cpos (fun j h1 hj ↦ tran j h1 (by omega))
    (fun q hq a b ↦ solved i _ atSource q (hq.trans hk) a b) u v
  obtain ⟨p⟩ := row
  refine ⟨⟨p.window,p.isOpen,p.mem,p.reg,p.bound.trans ?_⟩⟩
  rw [mul_assoc B E]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (early.2.2.1 k hk) Cpos)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Produce the primary costs of the marked physical pair. The
movement coefficient is fixed as soon as the atlas price and the
pre-elected count are known. In the linear error the mass root at
weight one supplies the missing half power of the amplitude. -/
def primaryCosts_of_source (m depth : ℕ) (A : G.AtlasPrice L.atlas L.window (quarticFeedbackOrder m depth))
    (wide : ∀ i, L.δ ≤ («D».width (R.node i):ℝ)^2) (E : ℝ) (hE : 0 ≤ E)
    (solved : «D».ProjectedResidual R m E) :
    let B := gaussianProjectionFactor L.atlas L.window L.closed L.inside m
    SampledPrimaryCosts (fixedLabelCells N) R.indexMass id ((fixedGaussianPrimary «D».material).select R.node)
      (sampledGaussianWave R «D».material) L m depth (Real.sqrt N*A.price) (Real.sqrt N*(B*E)) := by
  intro B
  let H := L.amplitude^(13/8:ℝ)
  have hH : 0 ≤ H := Real.rpow_nonneg L.positive.le _
  have hB := (gaussianProjectionFactor_spec L.atlas L.window L.closed L.inside m).2.1
  apply R.primaryCosts (fixedGaussianPrimary «D».material) (sampledGaussianWave R «D».material) L m depth
    (fun i ↦ pow_ne_zero 2 («D».width (R.node i)).property.ne') (fun _ _ ↦ A.price) (fun _ _ _ ↦ B*E*H)
    («D».native_at_rule R _ A wide) («D».projected_at_rule R m E hE solved)
    (Real.sqrt N*A.price) (Real.sqrt N*(B*E)) (fun _ _ _ ↦ A.positive.le)
    (fun _ _ _ _ _ ↦ mul_nonneg (mul_nonneg hB hE) hH)
  · intro b z hz
    have shrink : Real.sqrt L.amplitude ≤ L.amplitude^(((0:ℝ)+1)/2-1/40) := by
      rw [Real.sqrt_eq_rpow]
      apply Real.rpow_le_rpow_of_exponent_ge L.positive L.small
      norm_num
    have paid := mul_le_mul_of_nonneg_right shrink (mul_nonneg (Real.sqrt_nonneg (N:ℝ)) A.positive.le)
    simpa only [abs_of_nonneg (Real.sqrt_nonneg _),mul_zero,zero_mul,one_mul,zero_div,Real.rpow_zero,mul_one,mul_comm] using paid
  · intro b z hz k hk
    have quantity : Real.sqrt L.amplitude*H=L.amplitude^(2+1/8:ℝ) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_add L.positive]
      congr 1 <;> norm_num
    rw [abs_of_nonneg (Real.sqrt_nonneg _),←quantity]
    exact le_of_eq (by ring)

/-- Both the costs and the physical cover are obtained from the same
raw assigned mark. The sole derivative input is its explicit source
projection, prior to either transport or quadrature weighting. -/
def primaryCostsAndCover (m depth r : ℕ) (A : G.AtlasPrice L.atlas L.window (quarticFeedbackOrder m depth))
    (β : ℝ) (hb : 0 ≤ β) (fine : L.exponent=blockExponent r+2*β) (x : Fin N → ℝ)
    (band : ∀ i, x i=blockExponent r ∨ x i=blockExponent r+2*β)
    (radius : ∀ i, («D».width (R.node i):ℝ)=Real.sqrt (L.amplitude^(x i)))
    (E : ℝ) (hE : 0 ≤ E) (solved : «D».ProjectedResidual R m E) :
    let F₀ := (fixedGaussianPrimary «D».material).select R.node
    let wave := sampledGaussianWave R «D».material
    let B := gaussianProjectionFactor L.atlas L.window L.closed L.inside m
    Σ cost : SampledPrimaryCosts (fixedLabelCells N) R.indexMass id F₀ wave L m depth
      (Real.sqrt N*A.price) (Real.sqrt N*(B*E)),
      MixedPrimaryCover L (cost.components (fixedLabelCells N) R.indexMass id F₀ wave).selected := by
  intro F₀ wave B
  let wide := fun i ↦ «D».fine_width_le β hb fine (R.node i) (x i) (band i) (radius i)
  let cost := «D».primaryCosts_of_source R m depth A wide E hE solved
  exact ⟨cost,fixedGaussian_primary_cover R «D».material L «D».source (fun _ ↦ rfl) m depth _ _ cost⟩

/-- The finite homogeneous transport leaves w(d/b)^J times a bounded
row on the reached smoothing width. The support, the actual buffer b
and the shape derivatives all come from this same primary mark. -/
structure ProjectionRemainder (m J : ℕ) (buffer : Pos) (E : ℝ) where
  row : Fin N → X → X → X → ℝ
  reconstructed : ∀ i x, x ∈ («D».material (R.node i)).footprint → ∀ u v,
    let d := («D».width (R.node i):ℝ)
    («D».material (R.node i)).sourceProjection L.reference L.σ u v =ᶠ[𝓝 x]
      (d^2*(d/(buffer:ℝ))^J) • row i u v
  smooth : ∀ i x, x ∈ («D».material (R.node i)).footprint → ∀ u v, ContDiffAt ℝ m (row i u v) x
  cost : ∀ i x, x ∈ («D».material (R.node i)).footprint → ∀ q ≤ m, ∀ u v,
    L.δ^q*‖iteratedFDeriv ℝ q (row i u v) x‖ ≤ E*‖u‖*‖v‖

/-- Buy the power gain from the simultaneous physical buffer. There
is no negative buffer power hidden in the price of the remainder.
Only unit-size jets of its coefficient occur on the actual receiver
width, with the true w(d/b)^J retained in the identity. -/
theorem projectedResidual_of_reconstruction (m r J : ℕ) (order : gaussianProjectionOrder r ≤ J)
    (buffer : Pos) (ratio : ∀ i, («D».width (R.node i):ℝ)/(buffer:ℝ) ≤ L.amplitude^(physicalFeedbackMargin r))
    (wave : ∀ i, («D».width (R.node i):ℝ)^2 ≤ 1)
    (E : ℝ) (hE : 0 ≤ E) (input : «D».ProjectionRemainder R m J buffer E) : «D».ProjectedResidual R m E := by
  intro i z hz q hq u v
  let d := («D».width (R.node i):ℝ)
  let gain := physicalFeedbackMargin r
  let gainFactor := d^2*(d/(buffer:ℝ))^J
  have pos : 0 < d := («D».width _).property
  have hd : 0 ≤ d/(buffer:ℝ) := div_nonneg pos.le buffer.property.le
  have gainNonneg : 0 ≤ gainFactor := mul_nonneg (sq_nonneg _) (pow_nonneg hd _)
  have enough : (13/8:ℝ) ≤ gain*(J:ℝ) := (gaussianProjectionOrder_spec r).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast order) (physicalFeedbackMargin_pos r).le)
  have paid : gainFactor ≤ L.amplitude^(13/8:ℝ) := calc
    _ ≤ (d/(buffer:ℝ))^J := mul_le_of_le_one_left (pow_nonneg hd _) (wave i)
    _ ≤ (L.amplitude^gain)^J := pow_le_pow_left₀ hd (ratio i) _
    _ = L.amplitude^(gain*(J:ℝ)) := by rw [Real.rpow_mul L.positive.le,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge L.positive L.small enough
  have reg := (input.smooth i z hz u v).of_le (show (q:ℕ∞ω) ≤ (m:ℕ∞ω) by exact_mod_cast hq)
  have reconstructed : («D».material (R.node i)).sourceProjection L.reference L.σ u v =ᶠ[𝓝 z] (fun t ↦ gainFactor • input.row i u v t) :=
    input.reconstructed i z hz u v
  erw [(reconstructed.iteratedFDeriv ℝ q).eq_of_nhds,iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs,abs_of_nonneg gainNonneg]
  calc
    _ = gainFactor*(L.δ^q*‖iteratedFDeriv ℝ q (input.row i u v) z‖) := by ring
    _ ≤ gainFactor*(E*‖u‖*‖v‖) := mul_le_mul_of_nonneg_left (input.cost i z hz q hq u v) gainNonneg
    _ ≤ L.amplitude^(13/8:ℝ)*(E*‖u‖*‖v‖) := mul_le_mul_of_nonneg_right paid
      (mul_nonneg (mul_nonneg hE (norm_nonneg _)) (norm_nonneg _))
    _ = _ := by ring

/-- Build the costs and cover from the same physical finite transport.
The achieved ratio is the one supplied by gaussian_radius_buffer_margin
for the reached standard and its original smoothing buffer. -/
def primaryCostsAndCover_of_reconstruction (m depth r J : ℕ)
    (A : G.AtlasPrice L.atlas L.window (quarticFeedbackOrder m depth)) (order : gaussianProjectionOrder r ≤ J)
    (β : ℝ) (hb : 0 ≤ β) (fine : L.exponent=blockExponent r+2*β) (x : Fin N → ℝ)
    (band : ∀ i, x i=blockExponent r ∨ x i=blockExponent r+2*β)
    (radius : ∀ i, («D».width (R.node i):ℝ)=Real.sqrt (L.amplitude^(x i))) (buffer : Pos)
    (ratio : ∀ i, («D».width (R.node i):ℝ)/(buffer:ℝ) ≤ L.amplitude^(physicalFeedbackMargin r))
    (E : ℝ) (hE : 0 ≤ E) (input : «D».ProjectionRemainder R m J buffer E) := by
  let unit (i : Fin N) : («D».width (R.node i):ℝ)^2 ≤ 1 := by
    rw [radius,Real.sq_sqrt (Real.rpow_nonneg L.positive.le _)]
    apply Real.rpow_le_one L.positive.le L.small
    rcases band i with h|h <;> rw [h] <;> linarith [blockExponent_pos r]
  exact «D».primaryCostsAndCover R m depth r A β hb fine x band radius E hE
    («D».projectedResidual_of_reconstruction R m r J order buffer ratio unit E hE input)

end GaussianAtlasMarks
section Reached
variable {V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μlaw : Measure Θ} {φ : Θ → V} {N : ℕ}

/-- Read the original physical site at a standard attained state.
The two early constants depend only on the material family, atlas,
fixed outer windows, derivative grade and pre-elected count. Both
the native shift and the smoothing buffer are those of this operation.
The reconstruction uses the depth already bought by B's grid. -/
def physicalGaussianPrimaryAt (model : GaussianPacketModel n P) (A : BufferedScalarAtlas «ι» n M)
    (W : MixedPriceGeometry A) (r m : ℕ) :
    let depth := nativeGridFeedbackDepth n r
    let native := model.atlasPrice A W.window W.closed W.inside (quarticFeedbackOrder m depth)
    let tensor := gaussianProjectionFactor A W.window W.closed W.inside m
    ∀ (c : «ι» → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
      (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar) (μ : Pos) (unit : (μ:ℝ) ≤ 1)
      (parameters : PhysicalFeedbackParameters n r) (p : PhysicalIterationState (n:=n) (M:=M))
      (phase : «ι» → (ℕ ⊕ ℕ) → X → ℝ) (wave : «ι» → (ℕ ⊕ ℕ) → ℝ),
    let L := physicalMixedSite A W c s hs (blocks r) g Fstar smooth μ μ.property unit r parameters.β
      parameters.beta_pos.le parameters.fine_width p phase wave
    let buffer : Pos := ⟨p.width*p.amplitude^(blocks r).ε,mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)⟩
    PhysicalIterationStandard A c s hs blocks g Fstar ((s:ℝ)*μ) r p → (blocks r).ε=blockExponent r/2048 →
    ∀ («D» : GaussianAtlasMarks model L Θ) (R : PositiveMomentRule μlaw φ N) (x : Fin N → ℝ),
    (∀ i, x i=blockExponent r ∨ x i=blockExponent r+2*parameters.β) →
    (∀ i, («D».width (R.node i):ℝ)=Real.sqrt (L.amplitude^(x i))) →
    ∀ E ≥ 0, «D».ProjectionRemainder R m (depth+1) buffer E →
    let F₀ := (fixedGaussianPrimary «D».material).select R.node
    let wavelength := sampledGaussianWave R «D».material
    Σ cost : SampledPrimaryCosts (fixedLabelCells N) R.indexMass id F₀ wavelength L m depth
      (Real.sqrt N*native.price) (Real.sqrt N*(tensor*E)),
      MixedPrimaryCover L (cost.components (fixedLabelCells N) R.indexMass id F₀ wavelength).selected := by
  intro depth native tensor c s hs blocks g Fstar smooth μ unit params p phase wave L buffer std scale
    «D» R x band radius E hE input F₀ wavelength
  have live (i : Fin N) : («D».width (R.node i):ℝ)/(buffer:ℝ) ≤ L.amplitude^(physicalFeedbackMargin r) := by
    rw [radius]
    apply gaussian_radius_buffer_margin std scale
    rcases band i with h|h <;> rw [h] <;> linarith only [params.beta_pos]
  exact «D».primaryCostsAndCover_of_reconstruction R m depth r (depth+1) native (nativeGridDepth_pays_gaussianProjection (n:=n) r)
    params.β params.beta_pos.le rfl x band radius buffer live E hE input

end Reached
end PhysicalAtlas

section Chirped
variable {J : Type*} [Fintype J] (A : PrimaryChirpedMenu J P n)
local notation "Shape" => ℝ × (P × StrongDual ℝ X)
local notation "Args" => (ℝ × Shape) × X

/-- Import the two original finite quadratic chirp and damping sums
into the fast-position price. The coefficient multiplier d/b ranges
over a fixed interval, regardless of how late b is chosen. The
frequency ranges over a fixed finite-dimensional dual ball. -/
def chirpedPacketModel (freq : ℝ≥0) : GaussianPacketModel n Shape := by
  let sectionMap (im : Bool) (v : Args) := A.sum v.1.2.1 v.1.1 v.1.2.2.1 im v.2
  have smooth (im : Bool) : ContDiff ℝ ∞ (sectionMap im) := by
    let pullArgs :=  fun v : Args ↦ ((v.1.1,v.1.2.2.1),v.2)
    have reg : ContDiff ℝ ∞ pullArgs := by dsimp [pullArgs]; fun_prop
    have ht : ContDiff ℝ ∞ (fun v : Args ↦ v.1.2.1) := by fun_prop
    change ContDiff ℝ ∞ (fun v : Args ↦ ∑ j, v.1.2.1^(A.grade j) • A.term im j (pullArgs v))
    apply ContDiff.sum
    intro j _
    exact (ht.pow (A.grade j)).smul ((primaryChirpedTerm_regular A.damping A.chirp A.cosine A.sine
      A.smoothDamping A.smoothChirp A.smoothCosine A.smoothSine im j).comp reg)
  exact {
    cutoff := A.cutoff
    smoothCutoff := A.smoothCutoff
    compactCutoff := A.compactCutoff
    frequency := fun mark ↦ mark.2.2
    smoothFrequency := contDiff_snd.comp contDiff_snd
    reAmplitude := sectionMap false
    imAmplitude := sectionMap true
    smoothReal := smooth false
    smoothImag := smooth true
    shapes := Icc (-1:ℝ) 1 ×ˢ (A.parameters ×ˢ Metric.closedBall 0 (freq:ℝ))
    compactShapes := isCompact_Icc.prod (A.compactParameters.prod (isCompact_closedBall _ _))
    cap := A.widthCap }

variable [Fintype «ι»] {V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μlaw : Measure Θ} {φ : Θ → V} {N : ℕ}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
variable (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (source : Θ → «ι») (center : Θ → E n) (ξ : Θ → StrongDual ℝ (E n)) (spatial : Θ → {w : ℝ // 0 < w})
  (target : ∀ θ, primaryCutoffBody A.cutoff (center θ) (spatial θ) ⊆ (site.chart (source θ)).target)
  (window : ∀ θ, (site.chart (source θ)).symm '' primaryCutoffBody A.cutoff (center θ) (spatial θ) ⊆ site.window (source θ))
  (p : Θ → P) (buffer : {w : ℝ // 0 < w}) (freq : ℝ≥0)
  (parameters : ∀ θ, p θ ∈ A.parameters) (sizes : ∀ θ, (spatial θ:ℝ) ≤ A.widthCap)
  (fit : ∀ θ, (spatial θ:ℝ) ≤ buffer) (frequencies : ∀ θ, ‖ξ θ‖ ≤ (freq:ℝ))
local notation "ratioₚ" => (fun θ ↦ (spatial θ:ℝ)/(buffer:ℝ))
local notation "Bₚ" => (fun θ ↦ A.material site (source θ) (center θ) (ξ θ) (spatial θ) (target θ) (window θ) (p θ) (ratioₚ θ))
variable (R : PositiveMomentRule μlaw φ N) (other : (ℕ ⊕ ℕ) → M → ℝ) (otherWave : (ℕ ⊕ ℕ) → ℝ)
local notation "phaseₚ" => fixedGaussianMaterial_phases site Bₚ R other
local notation "waveₚ" => fixedGaussianMaterial_waves site Bₚ R otherWave
local notation "Lₚ" => site.withMaterialPhases phaseₚ waveₚ
local notation "waves" => (fun i : Fin N ↦ ((spatial (R.node i)):ℝ)^2)
local notation "familyₚ" => (FixedGaussianMaterial.family Bₚ).select R.node
local notation "modelₚ" => chirpedPacketModel A freq

/-- Place exactly B27's chirped material family on its own reached
site. Only the representation by two real components is changed. -/
def chirpedPacketMarks : GaussianAtlasMarks modelₚ Lₚ Θ where
  source := source
  center := center
  width := spatial
  shape θ := (ratioₚ θ,p θ,ξ θ)
  bounded := sizes
  belongs θ := ⟨abs_le.mp (PrimaryChirpedMenu.buffer_ratio_admitted (fit θ)),parameters θ,by
    change ξ θ ∈ Metric.closedBall 0 (freq:ℝ)
    simpa only [Metric.mem_closedBall,dist_zero_right] using frequencies θ⟩
  fits := target
  carried := window
  observation θ := primaryCutoffBody A.cutoff (center θ) (spatial θ)
  compact θ := primaryCutoffBody_compact A.cutoff A.compactCutoff _ _
  target := target

local notation "Dₚ" => chirpedPacketMarks A site source center ξ spatial target window p buffer freq parameters sizes fit frequencies R other otherWave

theorem chirpedPacket_original_pair (θ : Θ) :
    ((Dₚ).material θ).realPosition = (Bₚ θ).onManifold (Bₚ θ).nativeReal ∧
    ((Dₚ).material θ).imagPosition = (Bₚ θ).onManifold (Bₚ θ).nativeImag := ⟨rfl,rfl⟩

/-- Pointwise physical identification before differentiating. The
carrier angle and the genuine quadratic chirp add in each global
quadrature; the positive damping reads the original quadratic form.
The finite unrotated graded terms are kept unchanged. -/
theorem chirpedPacket_physical_phase (θ : Θ) (y : X) :
    let M₀ := Bₚ θ
    let d := (spatial θ:ℝ)
    let x := center θ+d • y
    let arg := ((d,p θ),y)
    let angle := GaussianPrimary.phase (ξ θ) (center θ) x/d^2+(A.chirp arg) y y/2
    let amp := d^2*A.cutoff y*Real.exp (-((A.damping arg) y y)/2)
    let c := ∑ j, (ratioₚ θ)^A.grade j • A.cosine j arg
    let s := ∑ j, (ratioₚ θ)^A.grade j • A.sine j arg
    x ∈ M₀.chart.target →
      ((Dₚ).material θ).realPosition (M₀.chart.symm x)=amp • (Real.cos angle • c-Real.sin angle • s) ∧
      ((Dₚ).material θ).imagPosition (M₀.chart.symm x)=amp • (Real.sin angle • c+Real.cos angle • s) := by
  intro M₀ d x arg angle amp c s seen
  let α := GaussianPrimary.phase (ξ θ) (center θ) x/d^2
  let β := (A.chirp arg) y y/2
  let g := Real.exp ((‖y‖^2-(A.damping arg) y y)/2)
  have damper : envelope y*g=Real.exp (-((A.damping arg) y y)/2) := by
    rw [GaussianPrimary.envelope,←Real.exp_add]
    congr 1 <;> ring
  have rr : A.sum (ratioₚ θ) d (p θ) false y=g • (Real.cos β • c-Real.sin β • s) := by
    dsimp only [PrimaryChirpedMenu.sum,c,s]
    simp only [PrimaryChirpedMenu.term,primaryChirpedTerm,GaussianPrimary.chirpedPiece,Bool.false_eq_true,if_false,
      smul_sub,Finset.smul_sum,Finset.sum_sub_distrib]
    apply congrArg₂ (·-·) <;> apply Finset.sum_congr rfl <;> intro j hj <;> dsimp only [arg,g,β] <;> module
  have ii : A.sum (ratioₚ θ) d (p θ) true y=g • (Real.sin β • c+Real.cos β • s) := by
    dsimp only [PrimaryChirpedMenu.sum,c,s]
    simp only [PrimaryChirpedMenu.term,primaryChirpedTerm,GaussianPrimary.chirpedPiece,if_true,
      smul_add,Finset.smul_sum,Finset.sum_add_distrib]
    apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro j hj <;> dsimp only [arg,g,β] <;> module
  have rot := GaussianPrimary.position_rotation M₀.frequency M₀.realShape M₀.imagShape M₀.center M₀.width x
  have align : offset (center θ) d x=y := offset_centered (spatial θ).property.ne' _ _
  have re : M₀.realShape y=A.cutoff y • (A.sum (ratioₚ θ) d (p θ) false y) := rfl
  have im : M₀.imagShape y=A.cutoff y • (A.sum (ratioₚ θ) d (p θ) true y) := rfl
  have common : amp=d^2*A.cutoff y*(envelope y*g) := by dsimp only [amp]; rw [damper]
  obtain ⟨rp,ip⟩ := chirpedPacket_original_pair A site source center ξ spatial target window p buffer freq parameters sizes fit frequencies R other otherWave θ
  have readReal : M₀.onManifold M₀.nativeReal (M₀.chart.symm x)=M₀.nativeReal x := (M₀.real_spec.2.2 x seen).eq_of_nhds
  have readImag : M₀.onManifold M₀.nativeImag (M₀.chart.symm x)=M₀.nativeImag x := (M₀.imag_spec.2.2 x seen).eq_of_nhds
  rw [rp,ip,readReal,readImag]
  change M₀.nativeReal x=_ ∧ M₀.nativeImag x=_
  change M₀.nativeReal x=Real.cos α • positionAmplitude M₀.realShape (center θ) d x -
    Real.sin α • positionAmplitude M₀.imagShape (center θ) d x ∧ M₀.nativeImag x=Real.sin α • positionAmplitude M₀.realShape (center θ) d x+
      Real.cos α • positionAmplitude M₀.imagShape (center θ) d x at rot
  rw [rot.1,rot.2,common]
  change _=_ • (Real.cos (α+β) • c-Real.sin (α+β) • s) ∧ _=_ • (Real.sin (α+β) • c+Real.cos (α+β) • s)
  simp only [positionAmplitude,align,re,im,rr,ii,Real.cos_add,Real.sin_add]
  constructor <;> module

/-- Put the actual first packet's movement and homogeneous error into
B's marked slow-velocity reader. The selected family, carrier register,
frequency, phases and fixed-rule weights are shared by both readings.
The positive reconstruction remainder is tested only in the source chart. -/
theorem chirped_primary_window_of_reconstruction (r m depth steps k : ℕ) (kSmall : k ≤ quarticFeedbackOrder m depth)
    (order : gaussianProjectionOrder r ≤ steps) (params : PhysicalFeedbackParameters n r)
    (fine : site.exponent=blockExponent r+2*params.β) (x : Fin N → ℝ)
    (band : ∀ i, x i=blockExponent r ∨ x i=blockExponent r+2*params.β)
    (radius : ∀ i, (spatial (R.node i):ℝ)=Real.sqrt (site.amplitude^(x i)))
    (margin : ∀ i, ratioₚ (R.node i) ≤ site.amplitude^(physicalFeedbackMargin r))
    (E : ℝ) (hE : 0 ≤ E) (raw : (Dₚ).ProjectionRemainder R m steps buffer E)
    (y : ℝ) (kind : y=blockExponent r ∨ y=blockExponent r+2*params.β) :
    let top := quarticFeedbackOrder m depth
    let book := (modelₚ).atlasPrice site.atlas site.window site.closed site.inside top
    let B := gaussianProjectionFactor site.atlas site.window site.closed site.inside m
    let chart := returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k
    let ell : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let C := (2:ℝ≥0)^(top+1)*A.cutoffPrice (top+1)*A.gaussianSumPrice (top+1)
    let price := sampledPrimarySeedRate (ForcingSeedRate.fixed N) 1 C freq chart top
    ∃ cost : SampledPrimaryCosts (fixedLabelCells N) R.indexMass id familyₚ waves Lₚ m depth
      (Real.sqrt N*book.price) (Real.sqrt N*(B*E)),
      let cover := fixedGaussianMaterial_primaryCover site Bₚ R other otherWave cost
      let U := (cost.components (fixedLabelCells N) R.indexMass id familyₚ waves).selected
      cover.countRate=N ∧ cover.loss=0 ∧ ∀ b z, z ∈ (Lₚ).obs b →
        (Lₚ).observedVelocityWindow U b k ell price (params.β+params.η) 0 z := by
  intro top book B chart ell C price
  let built := (Dₚ).primaryCostsAndCover_of_reconstruction R m depth r steps book order params.β params.beta_pos.le fine x band radius
    buffer margin E hE raw
  let cost : SampledPrimaryCosts (fixedLabelCells N) R.indexMass id familyₚ waves Lₚ m depth
      (Real.sqrt N*book.price) (Real.sqrt N*(B*E)) := built.1
  refine ⟨cost,rfl,rfl,?_⟩
  intro b z hz
  have both := A.fixedMomentWindow site source center ξ spatial target window p ratioₚ R other otherWave cost
    top k kSmall (blockExponent r) params.β params.η (blockExponent_pos r).le params.beta_pos.le params.eta_pos.le x radius band y kind
    (fun i ↦ parameters (R.node i)) (fun i ↦ ⟨by linarith [(spatial (R.node i)).property,sizes (R.node i)],sizes (R.node i)⟩)
    (fun i ↦ PrimaryChirpedMenu.buffer_ratio_admitted (fit (R.node i))) freq chart (fun i ↦ frequencies (R.node i)) le_rfl b z hz
  exact both.2.2

end Chirped
end CriticalEmbedding.Endpoint
end
