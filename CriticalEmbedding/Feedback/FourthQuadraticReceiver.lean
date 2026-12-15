import CriticalEmbedding.Feedback.FourthQuadraticPolarization

/-!
# The three secondary inputs on a single primary cover

Change only the smooth mean, with both signs of the quadratic shift.
The original characters, the two real supports, active count and all
window data are unchanged.  Price the new mean on the actual native
width.  This estimate does not manufacture a slower demodulated jet.
-/

noncomputable section
open Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
namespace FourthPolarization

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)

variable {idx : Type v} [Fintype idx] {κ : Type*} [DecidableEq κ]
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

private theorem field_reg (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field :=
  (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0

def displaced (U : Weight) (B C : QuarticWeight n M) (x y : ℝ) : Weight :=
  ⟨{ U.weight with
      mean := U.weight.mean + x • C.field + y • B.field
      meanSmooth := (U.weight.meanSmooth.add (contMDiff_const_rescale _ (field_reg C) x)).add
        (contMDiff_const_rescale _ (field_reg B) y) }, U.label⟩

def displacedCover {L : Site} {U : Weight} (cover : MixedPrimaryCover L U)
    (B C : QuarticWeight n M) (x y : ℝ) :
    MixedPrimaryCover L (displaced U B C x y) :=
  ⟨cover.source,cover.body,cover.primary,cover.closed,cover.realBody,cover.imagBody,
    cover.label,cover.countRate,cover.loss,cover.count⟩

theorem displaced_field (U : Weight) (B C : QuarticWeight n M) (x y : ℝ) :
    (displaced U B C x y).weight.field =
      U.weight.field + x • C.field + y • B.field := by
  change (U.weight.mean + x • C.field + y • B.field) + ∑ j, U.weight.realField j =
    (U.weight.mean + ∑ j, U.weight.realField j) + x • C.field + y • B.field
  abel

inductive Wing (t : ℝ) : ℝ → ℝ → Prop where
  | plus : Wing t (2*t) (2*Real.sqrt t)
  | minus : Wing t (2*t) (-2*Real.sqrt t)
  | axis : Wing t (-2*t) 0

private theorem wing_prices {t x y : ℝ} (ht : 0 < t) (side : Wing t x y) :
    |x| ≤ 2 * (Real.sqrt t)^(2:ℕ) ∧ |y| ≤ 2 * (Real.sqrt t)^(1:ℕ) := by
  rw [Real.sq_sqrt ht.le,pow_one]
  have a : 0 < 2*t := by positivity
  have b : 0 < 2*Real.sqrt t := by positivity
  cases side <;> simp only [neg_mul,abs_neg,abs_zero,abs_of_pos a,abs_of_pos b,le_refl,
    b.le,and_self]

/-- A weight at grade i, multiplied by twice the i-th power of the
critical shift, is affordable at the primary scale. -/
private theorem moving_fee {i : ℕ} {h δ P a : ℝ} (hp : 0 < h) (dp : 0 < δ)
    (nonneg : 0 ≤ P)
    (degree : |Real.sqrt h|^(i+1) * P ≤
      5 * (h^(((i:ℝ)+1)/2-1/40) * δ^(-3*(i:ℝ)/2)))
    (small : |a| ≤ 2 * (Real.sqrt (δ^3))^i) :
    |a| * P ≤ 10 * h^(-(1/40:ℝ)) := by
  have hp' : 0 < |Real.sqrt h|^(i+1) := by positivity
  have hpw : |Real.sqrt h|^(i+1) = h^(((i:ℝ)+1)/2) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_natCast,
      ← Real.rpow_mul hp.le,Nat.cast_add,Nat.cast_one]
    exact congrArg (fun b : ℝ ↦ h^b) (by ring)
  have dpw : (Real.sqrt (δ^3))^i = δ^(3*(i:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (pow_pos dp 3).le,
      ← Real.rpow_natCast,← Real.rpow_mul dp.le]
    exact congrArg (fun b : ℝ ↦ δ^b) (by norm_num <;> ring)
  apply (mul_le_mul_of_nonneg_right small nonneg).trans
  apply le_of_mul_le_mul_left _ hp'
  calc
    _ = 2 * (Real.sqrt (δ^3))^i * (|Real.sqrt h|^(i+1) * P) := by ring
    _ ≤ 2 * (Real.sqrt (δ^3))^i *
        (5 * (h^(((i:ℝ)+1)/2-1/40) * δ^(-3*(i:ℝ)/2))) :=
      mul_le_mul_of_nonneg_left degree (by positivity)
    _ = _ := by
      rw [hpw,dpw,sub_eq_add_neg,Real.rpow_add hp,neg_mul,neg_div,
        Real.rpow_neg dp.le]
      have nz := (Real.rpow_pos_of_pos dp (3*(i:ℝ)/2)).ne'
      field_simp
      <;> ring

private theorem price_scaled_field {e : OpenPartialHomeomorph M X} {z : X}
    {m : ℕ} {i : Fin 4} {h δ μ a : ℝ} {H : Tensor} {F : M → Y} {W : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target) (hp : 0 < h) (dp : 0 < δ)
    (q : QuarticWeightPrices i H W F e z m (Real.sqrt h) μ h δ 5 5)
    (fit : |a| ≤ 2 * (Real.sqrt (δ^3))^i.val) :
    NativePacketBound e z (m+2) δ (a • W.field) (10 * h^(-(1/40:ℝ))) := by
  let all := QuarticPacketFamily.ofWeights (fun _ ↦ W)
  have bound := all.native_bound i e he z hz (m+2) δ dp.le
    q.meanPrice q.packetPrice q.mean q.packet
  have price := moving_fee hp dp ((norm_nonneg _).trans bound.1) q.degree fit
  constructor
  · rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left bound.1 (abs_nonneg _)).trans price
  intro j hj
  have pay := bound.2.2 j hj
  rw [norm_iteratedFDerivWithin_fderivWithin e.open_target.uniqueDiffOn hz,
    iteratedFDerivWithin_of_isOpen _ e.open_target hz] at pay
  have reg : ContDiffAt ℝ (j+1:ℕ) (W.field ∘ (e.symm : X → M)) z :=
    ((((field_reg W).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
      z hz).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
  change δ^j * ‖iteratedFDerivWithin ℝ (j+1) (a • (W.field ∘ (e.symm : X → M))) e.target z‖ ≤ _
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz,iteratedFDeriv_const_smul_apply reg,
    norm_smul,Real.norm_eq_abs,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left pay (abs_nonneg _)).trans price

private theorem append_bound {e : OpenPartialHomeomorph M X}
    (he : e ∈ maximalAtlas IM ∞ M) {z : X} (hz : z ∈ e.target) {m : ℕ} {δ : ℝ}
    (dp : 0 < δ) {f g : M → Y} (hf : ContMDiff IM IY ∞ f) (hg : ContMDiff IM IY ∞ g)
    {K T : ℝ} (a : NativePacketBound e z m δ f K) (b : NativePacketBound e z m δ g T) :
    NativePacketBound e z m δ (f+g) (K+T) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add a.1 b.1),?_⟩
  intro j hj
  have regular (u : M → Y) (hu : ContMDiff IM IY ∞ u) : ContDiffWithinAt ℝ (j+1 : ℕ)
      (u ∘ (e.symm : X → M)) e.target z :=
    (((hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le (by simp))
  change δ^j * ‖iteratedFDerivWithin ℝ (j+1)
    ((f ∘ (e.symm : X → M)) + (g ∘ (e.symm : X → M))) e.target z‖ ≤ K+T
  rw [iteratedFDerivWithin_add_apply (regular f hf) (regular g hg) e.open_target.uniqueDiffOn hz]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg dp.le _)).trans
    (by rw [mul_add]; exact add_le_add (a.2 j hj) (b.2 j hj))

/-- Reuse both quadratures of every charged mode unchanged. The same
linear combination of B,C in every chart costs only twenty primary
units, at every native derivative order through m+2. -/
theorem displaced_native {L : Site} {m : ℕ} {U : Weight} {B C : QuarticWeight n M}
    (native : U.Native L.chart L.obs (m+2) L.δ)
    (second : QuarticComponentSolve L.chart L.obs 1 (quarticSecondForcing L.demand U.weight)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {B})
    (third : QuarticComponentSolve L.chart L.obs 2 (quarticThirdForcing U.weight B)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5 {C})
    {x y : ℝ} (side : Wing (L.δ^3) x y) :
    ∃ P : (displaced U B C x y).Native L.chart L.obs (m+2) L.δ,
      P.wordPrice = native.wordPrice ∧
      ∀ b z, P.meanPrice b z = native.meanPrice b z + 20*L.amplitude^(-(1/40:ℝ)) := by
  obtain ⟨B',hb,pb⟩ := QuarticComponentSolve.exists_weight second
  obtain ⟨C',hc,pc⟩ := QuarticComponentSolve.exists_weight third
  have b_eq : B' = B := hb
  have c_eq : C' = C := hc
  subst B'
  subst C'
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have fit := wing_prices (pow_pos dp 3) side
  refine ⟨⟨fun b z ↦ native.meanPrice b z + 20*L.amplitude^(-(1/40:ℝ)),
    native.wordPrice,?_,native.both⟩,rfl,fun _ _ ↦ rfl⟩
  intro b z seen
  have he : L.chart b ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have hz : z ∈ (L.chart b).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale seen
  have bc := price_scaled_field he hz L.positive dp (pc b z seen).some fit.1
  have bb := price_scaled_field he hz L.positive dp (pb b z seen).some fit.2
  have sc := contMDiff_const_rescale _ (field_reg C) x
  have sb := contMDiff_const_rescale _ (field_reg B) y
  have paid := append_bound he hz dp (U.weight.meanSmooth.add sc) sb
    (append_bound he hz dp U.weight.meanSmooth sc (native.mean b z seen) bc) bb
  rw [show native.meanPrice b z + 20*L.amplitude^(-(1/40:ℝ)) =
    native.meanPrice b z + 10*L.amplitude^(-(1/40:ℝ)) + 10*L.amplitude^(-(1/40:ℝ)) by ring]
  exact paid

section Stages
variable {q : ℕ} {J S F Cut : Type*} [DecidableEq Cut] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space M]
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)
  {ag : BufferedScalarAtlas idx n M}
  {c : idx → CriticalEmbedding.E n} {s : {x : ℝ // 0 < x}} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}

set_option maxHeartbeats 2100000 in
/-- Pay the three auxiliary solves from ordinary second stages on
the *same* installed site.  The geometry and mean book inside each
raw stage are still necessary: a native motion bound is not a bound
for its demodulated coefficients. -/
theorem physical_packet_of_displaced_stages
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (book : 4*(16:ℝ) ≤ (blocks.block r).velocityPrice ∧
      4*16+(2:ℝ)^(blocks.block (r+1)).grade*(10*16^2) ≤ (blocks.block r).comparisonPrice) :
    let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r+1)).grade
    let h := L.amplitude
    let t := L.δ^3
    let solve := fun (i : Fin 4) (H : Tensor) (K : ℝ) (out : Set (QuarticWeight n M)) ↦
      QuarticComponentSolve L.chart L.obs i H L.reference m (Real.sqrt h) L.σ h L.δ K K out
    ∀ (U : Weight) (B C : QuarticWeight n M) (cover : MixedPrimaryCover L U)
      (native : U.Native L.chart L.obs (m+2) L.δ),
    solve 0 0 1 {U.weight} →
    solve 1 (quarticSecondForcing L.demand U.weight) 5 {B} →
    solve 2 (quarticThirdForcing U.weight B) 5 {C} →
    (∀ x y, Wing t x y →
      let V := displaced U B C x y
      ∀ P : V.Native L.chart L.obs (m+2) L.δ, P.wordPrice = native.wordPrice →
      (∀ b z, P.meanPrice b z = native.meanPrice b z + 20*h^(-(1/40:ℝ))) →
      ∃ (R : MixedInverseRates) (rate : MixedStageRates) (d : ℕ),
        let prices := mixedChainPrices (q:=q) j dual basis L R rate m d 2 cover.countRate
        prices.1 ≤ 5 ∧ prices.2 ≤ 5 ∧
        Nonempty (MixedStageInput (Cut:=Cut) (q:=q) j dual basis L R rate m d V V V 0
          (displacedCover cover B C x y))) →
    PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r
      (blockExponent r/8192) p := by
  intro L m h t solve U B C cover native first second third stage
  have get (x y : ℝ) (side : Wing t x y) :
      solve 1 (source L.demand (U.weight.field + x • C.field + y • B.field)) 5 univ := by
    obtain ⟨P,hw,hm⟩ := displaced_native native second third side
    obtain ⟨R,rate,d,ready⟩ := stage x y side P hw hm
    obtain ⟨s₀⟩ := ready.2.2
    have raw := componentSolve_of_mixed_stage j dual basis s₀
      (fun no ↦ by omega) (fun no ↦ by omega)
    rw [← displaced_field]
    exact quarticComponentSolve_retain_field raw le_rfl L.positive.le
      (Real.rpow_nonneg L.positive.le _) ready.1 ready.2.1 (mem_univ _)
  refine physical_packet_of_three_quadratic_responses (c:=c) (s:=s) (hs:=hs) (g:=g) (p:=p)
    blocks smooth μ hμ unit sampling windows book U.weight B C first second third
    (get _ _ .plus) (get _ _ .minus) ?_
  have last := get _ _ .axis
  rw [zero_smul,add_zero] at last
  exact last
end Stages

#print axioms displaced_native
#print axioms physical_packet_of_displaced_stages
end FourthPolarization
end CriticalEmbedding.Convergence
end
