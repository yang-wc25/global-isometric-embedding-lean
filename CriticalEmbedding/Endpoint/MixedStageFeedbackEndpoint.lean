import CriticalEmbedding.Endpoint.QuarticFeedbackEndpoint
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices

/-!
# Reached feedback states and the three physical mixed stages

Each stage builds its modes in the chart of its own integer word. The
next stage receives those same global fields, both of their quadratures,
and their already paid native rows. The terminal output keeps the
individual component choices for the recorded physical iteration.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff InnerProductSpace NNReal
namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers

universe u v
variable {n q : ℕ} {M : Type u} {«ι» : Type v} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
local notation "Scale" => {s : ℝ // 0 < s}
local notation "State" => PhysicalIterationState (n := n) (M := M)
local notation "MetricData" => Reference.Draft.Metric n M
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "SymTensor" => SymmetricTensorSection (I := IM) (M := M)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section Fields

/-- Lower the requested output order on a *chosen* field. The modal
solver can depend on its own high-order mean test. Choose the mean
and its modes at the higher order before restricting either test. -/
theorem quarticComponentSolve_retain_field
    {chart : «ι» → OpenPartialHomeomorph M X} {obs : «ι» → Set X} {i : Fin 4} {H : Tensor} {F : M → Y}
    {m N : ℕ} {t σ h δ K fee K' fee' : ℝ} {W : QuarticWeight n M} {out : Set (QuarticWeight n M)}
    (raw : QuarticComponentSolve chart obs i H F N t σ h δ K fee {W})
    (hm : m ≤ N) (h₀ : 0 ≤ h) (hd : 0 ≤ δ) (kp : K ≤ K') (ep : fee ≤ fee') (member : W ∈ out) :
    QuarticComponentSolve chart obs i H F m t σ h δ K' fee' out := by
  classical
  obtain ⟨count,«D»,means,modes,same,degree,error,⟨U,hu,uReady⟩,modal⟩ := raw
  choose V chosen vReady using modal U hu uReady
  have actual : QuarticWeight.fromComponents «D».wavelength U V = W :=
    same ⟨U,hu,V,chosen,rfl⟩
  refine ⟨count,«D»,{U},fun _ a ↦ {V a},?_,?_,?_,?_,?_⟩
  · rintro Z ⟨U',hU,V',hV,eq⟩
    have eqU : U' = U := hU
    have eqV : V' = V := funext fun a ↦ hV a
    subst U' V'
    rw [eq,actual]
    exact member
  · intro b z hz
    exact (degree b z hz).trans (mul_le_mul_of_nonneg_right kp
      (mul_nonneg (Real.rpow_nonneg h₀ _) (Real.rpow_nonneg hd _)))
  · intro b z hz k hk
    exact (error b z hz k (hk.trans hm)).trans (mul_le_mul_of_nonneg_right ep (Real.rpow_nonneg h₀ _))
  · refine ⟨U,rfl,?_⟩
    intro b z hz
    exact ⟨(uReady b z hz).1.lower_order (by omega),fun k hk ↦ (uReady b z hz).2 k (hk.trans hm)⟩
  · intro U' hU _ a
    refine ⟨V a,rfl,?_⟩
    intro b z hz
    exact ⟨(vReady a b z hz).1.lower_order (by omega),fun k hk ↦ (vReady a b z hz).2 k (hk.trans hm)⟩

variable {κ : Type*} [DecidableEq κ]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- The first weight is given by the actual continuous mean and the
separate native mode germs, including their prescribed integer labels.
The native envelope needed for the later quadratic sources is a
separate input and also observes the imaginary field. -/
structure PrimaryFeedbackComponents (site : Site) (m : ℕ) (K fee : ℝ) where
  count : ℕ
  data : QuarticComponentData n «ι» count
  mean : QuarticMeanField n M
  modes : Fin count → QuarticModeField n M
  label : Fin count → κ →₀ ℤ
  meanReady : data.MeanReady site.chart site.obs 0 site.reference site.σ site.δ m mean
  modeReady : ∀ a, data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a)
  movement : ∀ b z, z ∈ site.obs b →
    |Real.sqrt site.amplitude|^((0:ℕ)+1) * (data.meanValue b z+∑ a, data.packetValue b z a) ≤
      K*(site.amplitude^(((0:ℝ)+1)/2-1/40)*site.δ^(-3*(0:ℝ)/2))
  comparison : ∀ b z, z ∈ site.obs b → ∀ k ≤ m,
    |Real.sqrt site.amplitude|^((0:ℕ)+1) * (data.meanError b z k+∑ a, data.packetError b z k a) ≤
      fee*site.amplitude^(2+1/8:ℝ)

def PrimaryFeedbackComponents.selected {site : Site} {m : ℕ} {K fee : ℝ}
    (P : PrimaryFeedbackComponents site m K fee) : Weight :=
  ⟨QuarticWeight.fromComponents P.data.wavelength P.mean P.modes,P.label⟩

theorem PrimaryFeedbackComponents.componentSolve {site : Site} {m : ℕ} {K fee : ℝ}
    (P : PrimaryFeedbackComponents site m K fee) :
    QuarticComponentSolve site.chart site.obs 0 0 site.reference m (Real.sqrt site.amplitude)
      site.σ site.amplitude site.δ K fee {P.selected.weight} := by
  refine ⟨P.count,P.data,{P.mean},fun _ a ↦ {P.modes a},?_,(by simpa using P.movement),(by simpa using P.comparison),
    ⟨P.mean,rfl,P.meanReady⟩,?_⟩
  · rintro Z ⟨U,hu,V,hv,eq⟩
    have ueq : U = P.mean := hu
    have veq : V = P.modes := funext fun a ↦ hv a
    subst U V
    exact eq
  · intro _ _ _ a
    exact ⟨P.modes a,rfl,P.modeReady a⟩

/-- The four actual component families with their own mean equations and
mode germs. Each forcing is evaluated on these same four global weights.
The finite sums retain the individual block fees. -/
structure FeedbackComponentWeights (site : Site) (m : ℕ) (K fee : Fin 4 → ℝ≥0) where
  count : Fin 4 → ℕ
  data : (i : Fin 4) → QuarticComponentData n «ι» (count i)
  mean : Fin 4 → QuarticMeanField n M
  modes : (i : Fin 4) → Fin (count i) → QuarticModeField n M
  meanReady : ∀ i,
    let W := fun j ↦ QuarticWeight.fromComponents (data j).wavelength (mean j) (modes j)
    (data i).MeanReady site.chart site.obs ((QuarticPacketFamily.ofWeights W).forcing site.demand i)
      site.reference site.σ site.δ m (mean i)
  modeReady : ∀ i a, (data i).ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes i a)
  movement : ∀ i b z, z ∈ site.obs b →
    |Real.sqrt site.amplitude|^(i.val+1) * ((data i).meanValue b z+∑ a, (data i).packetValue b z a) ≤
      K i*(site.amplitude^(((i.val:ℝ)+1)/2-1/40)*site.δ^(-3*(i.val:ℝ)/2))
  comparison : ∀ i b z, z ∈ site.obs b → ∀ k ≤ m,
    |Real.sqrt site.amplitude|^(i.val+1) * ((data i).meanError b z k+∑ a, (data i).packetError b z k a) ≤
      fee i*site.amplitude^(2+1/8:ℝ)

def FeedbackComponentWeights.weights {site : Site} {m : ℕ} {K fee : Fin 4 → ℝ≥0}
    (components : FeedbackComponentWeights site m K fee) : Fin 4 → QuarticWeight n M :=
  fun i ↦ QuarticWeight.fromComponents (components.data i).wavelength (components.mean i) (components.modes i)

theorem FeedbackComponentWeights.prices {site : Site} {m : ℕ} {K fee : Fin 4 → ℝ≥0}
    (components : FeedbackComponentWeights site m K fee) (i : Fin 4) (b : «ι») (z : X)
    (hz : z ∈ site.obs b) :
    Nonempty (QuarticWeightPrices i ((QuarticPacketFamily.ofWeights components.weights).forcing site.demand i)
      (components.weights i) site.reference (site.chart b) z m (Real.sqrt site.amplitude)
      site.σ site.amplitude site.δ (K i) (fee i)) := by
  exact ⟨(components.data i).weightPricesOfComponents (i := i) (components.mean i) (components.modes i)
    (components.meanReady i) (components.modeReady i)
    (fun b z hz ↦ ⟨components.movement i b z hz,components.comparison i b z hz⟩) b z hz⟩

end Fields

section ActualSite

variable {κ : Type*} [DecidableEq κ]
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- Phases may be read late on a fixed family of physical material buffers. -/
structure FeedbackMaterialWindows (A : BufferedScalarAtlas «ι» n M) (κ : Type*) where
  geometry : MixedPriceGeometry A
  phase : «ι» → κ → X → ℝ
  wavelength : «ι» → κ → ℝ

/-- Instantiate the physical mixed site with the actual elected block
and the native sampling exponent used in its reached continuation. -/
abbrev reachedMixedPhysicalSite [T2Space M] (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1) (g : MetricData) (F : M → Y)
    (smooth : ContMDiff IM IY ∞ F) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (r : ℕ) (sampling : PhysicalFeedbackParameters n r) (p : State) (windows : FeedbackMaterialWindows A κ) :
    Site :=
  physicalMixedSite A windows.geometry c s hs (B.block r) g F smooth μ hμ hμ₁ r sampling.β
    sampling.beta_pos.le sampling.fine_width p windows.phase windows.wavelength

/-- Read the component germs and their finite sums at the attained physical
site. The resulting record retains the exact same four weights. -/
theorem reached_priced_quartic_weights_of_components [T2Space M]
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A) (c : «ι» → X) (s : Scale) (hs : (s:ℝ) ≤ 1)
    (g : MetricData) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ) (sampling : PhysicalFeedbackParameters n r) (p : State)
    (K fee : Fin 4 → ℝ≥0) (windows : FeedbackMaterialWindows A κ)
    (components : FeedbackComponentWeights
      (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows)
      (B.block (r+1)).grade K fee) :
    PricedQuarticWeights A c s hs B.block g Fstar ((s:ℝ)*μ) r sampling.β p K fee components.weights := by
  intro i b z hz
  exact components.prices i b z hz

/-- A single priced response can be read at a finer derivative scale
before the other responses are assembled. Its original carrier domains,
complex transport identities and paid error terms are unchanged. -/
private def price_weight_at_exit_width
    {i : Fin 4} {H : Tensor} {W : QuarticWeight n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ} {t σ h v w K L : ℝ}
    (cost : QuarticWeightPrices i H W F e z m t σ h v K L)
    (hh : 0 ≤ h) (hw : 0 < w) (fit : w ≤ v) (positive : 0 ≤ K) :
    QuarticWeightPrices i H W F e z m t σ h w K L := by
  have jet {j : ℕ} {a b : ℝ} (ha : 0 ≤ a) (paid : v^j * a ≤ b) : w^j * a ≤ b :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le fit j) ha).trans paid
  have native {f : M → Y} {b : ℝ} (paid : NativePacketBound e z (m+2) v f b) :
      NativePacketBound e z (m+2) w f b :=
    ⟨paid.1,fun j hj ↦ jet (norm_nonneg _) (paid.2 j hj)⟩
  have fee : v^(-3*(i.val:ℝ)/2) ≤ w^(-3*(i.val:ℝ)/2) := by
    rw [neg_mul,neg_div,Real.rpow_neg hw.le,Real.rpow_neg (hw.le.trans fit)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw _) (Real.rpow_le_rpow hw.le fit (by positivity))
  refine ⟨cost.meanPrice,cost.packetPrice,cost.errorPrice,native cost.mean,
    fun j ↦ native (cost.packet j),?_,cost.error,?_⟩
  · exact cost.degree.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left fee (Real.rpow_nonneg hh _)) positive)
  · intro k hk a d
    obtain ⟨slot⟩ := cost.slot k hk a d
    exact ⟨⟨slot.window,slot.isOpen,slot.mem,slot.carrier,slot.principal,slot.transport,
      slot.nonzero,slot.demodulated,slot.meanFee,slot.transportFee,slot.meanRegular,
      slot.transportRegular,jet (norm_nonneg _) slot.meanBound,
      fun j ↦ jet (norm_nonneg _) (slot.transportBound j),slot.total⟩⟩

/-- Read the first three responses at the sampling scale and the final
response at the outgoing scale. Only the former are narrowed. All four
use the same smoothed pair and physical fields of the installed state. -/
theorem physicalQuarticPacketSolve_of_two_widths [T2Space M]
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A) (c : «ι» → X) (s : Scale) (hs : (s:ℝ) ≤ 1)
    (g : MetricData) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ) (sampling : PhysicalFeedbackParameters n r) (p : State)
    (windows : FeedbackMaterialWindows A κ) (U V Z T : QuarticWeight n M)
    (budget : 4*(16:ℝ) ≤ (B.block r).velocityPrice ∧
      4*16+(2:ℝ)^(B.block (r+1)).grade*(10*16^2) ≤ (B.block r).comparisonPrice) :
    let site := reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
    let w := p.amplitude^(blockExponent r + 2*(blockExponent r/8192))
    let solve := fun (i : Fin 4) (H : Tensor) (v K : ℝ) (W : QuarticWeight n M) ↦
      QuarticComponentSolve site.chart site.obs i H site.reference (B.block (r+1)).grade
        (Real.sqrt site.amplitude) site.σ site.amplitude v K K {W}
    solve 0 0 site.δ 1 U →
    solve 1 (quarticSecondForcing site.demand U) site.δ 5 V →
    solve 2 (quarticThirdForcing U V) site.δ 5 Z →
    solve 3 (quarticFourthForcing U V Z) w 5 T →
    PhysicalQuarticPacketSolve A c s hs B.block g Fstar ((s:ℝ)*μ) r (blockExponent r/8192) p := by
  intro site w solve first second third fourth
  have hw : 0 < w := Real.rpow_pos_of_pos p.positive _
  have fit : w ≤ site.δ := by
    change p.amplitude^(blockExponent r + 2*(blockExponent r/8192)) ≤
      p.amplitude^(blockExponent r + 2*sampling.β)
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by linarith only [sampling.fine_width])
  let W : Fin 4 → QuarticWeight n M := ![U,V,Z,T]
  refine ⟨QuarticPacketFamily.ofWeights W,?_⟩
  intro a z hz
  change z ∈ site.obs a at hz
  have read {i : Fin 4} {H : Tensor} {v K : ℝ} {R : QuarticWeight n M}
      (raw : solve i H v K R) (narrow : w ≤ v) (limit : K ≤ 16) :
      Nonempty (QuarticWeightPrices i H R site.reference (site.chart a) z (B.block (r+1)).grade
        (Real.sqrt site.amplitude) site.σ site.amplitude w 16 16) := by
    obtain ⟨R',member,paid⟩ := QuarticComponentSolve.exists_weight raw
    have eq : R' = R := member
    subst R'
    obtain ⟨bill⟩ := paid a z hz
    exact ⟨price_weight_at_exit_width (bill.enlarge site.positive.le (hw.le.trans narrow) limit limit)
      site.positive.le hw narrow (by norm_num)⟩
  refine ⟨quarticPacketPrices_of_weightPrices W site.demand site.reference (site.chart a) z
    (B.block r) (B.block (r+1)).grade (Real.sqrt site.amplitude) site.σ site.amplitude w
    16 16 (by norm_num) budget.1 budget.2 ?_⟩
  intro i
  suffices h : Nonempty (QuarticWeightPrices i ((QuarticPacketFamily.ofWeights W).forcing site.demand i)
      (W i) site.reference (site.chart a) z (B.block (r+1)).grade
      (Real.sqrt site.amplitude) site.σ site.amplitude w 16 16) from h.some
  fin_cases i
  · exact read first fit (by norm_num)
  · exact read second fit (by norm_num)
  · exact read third fit (by norm_num)
  · exact read fourth le_rfl (by norm_num)

#print axioms physicalQuarticPacketSolve_of_two_widths

end ActualSite

section Stages

variable {κ J S F Cut : Type*} [DecidableEq κ] [DecidableEq Cut] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Choose both complete four-slot block books before the installed
reference, chart centers, material phases, and state amplitudes. The
grade in the book is the next output grade, with the appropriate
additional derivatives for this particular mixed weight. -/
theorem exists_prepaid_mixed_stage_books (A : BufferedScalarAtlas «ι» n M) (geometry : MixedPriceGeometry A)
    (depth : ℕ → ℕ) (inverse : ℕ → Fin 3 → MixedInverseRates) (rates : ℕ → Fin 3 → MixedStageRates)
    (countRate primaryK primaryFee : ℕ → ℝ≥0) :
    ∃ K fee : ℕ → Fin 4 → ℝ≥0, (∀ r, K r 0 = primaryK r ∧ fee r 0 = primaryFee r) ∧
      ∀ (B : PhysicalTransferBlocks A) (grades : ∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r))
        (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1) (g : MetricData) (Fstar : M → Y)
        (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
        (sampling : PhysicalFeedbackParameters n r) (p : State) (phase : «ι» → κ → X → ℝ) (wavelength : «ι» → κ → ℝ),
      let windows : FeedbackMaterialWindows A κ := ⟨geometry,phase,wavelength⟩
      let site := reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
      ∀ i : Fin 3,
      let amount := mixedChainPrices (q:=q) j dual basis site (inverse r i) (rates r i)
        (quarticFeedbackBase (B.block (r+1)).grade (depth r) i) (depth r) (i.val+2) (countRate r)
      amount.1 ≤ K r i.succ ∧ amount.2 ≤ fee r i.succ := by
  let table (r : ℕ) := earlyMixedWeightPrices (κ:=κ) (q:=q) j dual basis A geometry
    (Convergence.Checks.outputGrade (blockExponent (r+1))) (depth r) (inverse r) (rates r) (countRate r)
  let K (r : ℕ) : Fin 4 → ℝ≥0 := Fin.cases (primaryK r) (fun i ↦ (table r i).1.toNNReal)
  let fee (r : ℕ) : Fin 4 → ℝ≥0 := Fin.cases (primaryFee r) (fun i ↦ (table r i).2.toNNReal)
  refine ⟨K,fee,fun _ ↦ ⟨rfl,rfl⟩,?_⟩
  intro B grades c s hs g Fstar smooth μ hμ hμ₁ r sampling p phase wavelength windows site i amount
  have same : amount = table r i := by
    dsimp only [amount,table,earlyMixedWeightPrices]
    rw [mixedChainPrices_eq_early j dual basis A geometry site rfl rfl,grades (r+1)]
  change amount.1 ≤ ((table r i).1.toNNReal : ℝ) ∧ amount.2 ≤ ((table r i).2.toNNReal : ℝ)
  rw [same]
  exact ⟨Real.le_coe_toNNReal _,Real.le_coe_toNNReal _⟩

/-- Intersect the numerical feedback caps with the requested allowances
before installing the source. The subsequent tightening of future caps
preserves both numerical return tests on every reached operation. -/
theorem exists_prepaid_mixed_stage_request (A : BufferedScalarAtlas «ι» n M)
    (depth : ℕ → ℕ) (inverse : ℕ → Fin 3 → MixedInverseRates) (rates : ℕ → Fin 3 → MixedStageRates)
    (request : ℕ → ℝ) (positive : ∀ r, 0 < request r)
    (deep : ∀ r, 3 ≤ physicalFeedbackGain r*((depth r+1 : ℕ) : ℝ))
    (gap : ∀ r i, physicalFeedbackGain r ≤ (rates r i).gap) :
    ∃ tuned : ℕ → ℝ, (∀ r, 0 < tuned r ∧ tuned r ≤ request r) ∧
      ∀ (B : PhysicalTransferBlocks A) (grades : ∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r))
        (firstCap : ℝ) (analytic : ℕ → ℝ), (∀ r, analytic r ≤ weightInitialAllowance tuned firstCap r) →
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) (p : State), p.amplitude ≤ finiteExitCap A B analytic ρ hρ r →
      ∀ i : Fin 3, let m := quarticFeedbackBase (B.block (r+1)).grade (depth r) i
        let fees := mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j dual basis (inverse r i) m (depth r)
        3 ≤ (rates r i).gap*((depth r+1 : ℕ) : ℝ) ∧
        fees.1*((rates r i).determinant*p.amplitude^(rates r i).gap) ≤ 1 := by
  classical
  let output (r : ℕ) := Convergence.Checks.outputGrade (blockExponent (r+1))
  choose tuned valid prior _ use using fun r ↦
    earlyMixedAmplitudeCap_with_initial (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j dual basis r (output r) (depth r)
      (inverse r) (rates r) (positive r)
  refine ⟨tuned,fun r ↦ ⟨valid r,prior r⟩,?_⟩
  intro B grades firstCap analytic tighten ρ hρ r p entry i m fees
  have bounded := entry.trans (((finiteExitCap_le_uniform A B analytic ρ hρ r).trans (min_le_left _ _)).trans
    ((tighten r).trans (min_le_left _ _)))
  have multiplier : 0 ≤ ((depth r+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨(deep r).trans (mul_le_mul_of_nonneg_right (gap r i) multiplier),?_⟩
  dsimp only [fees,m]
  rw [grades (r+1)]
  exact use r i p.amplitude p.positive bounded (gap r i)

/-- Enlarge the count coefficient before forming the three stage inputs.
All primary fields, their supports and integer labels are retained. -/
def primaryCover_with_count_bound {site : Site} {U : Weight} (cover : MixedPrimaryCover site U)
    (allowance : ℝ≥0) (paid : cover.countRate ≤ allowance) : MixedPrimaryCover site U :=
  { cover with
    countRate := allowance
    count := fun b z hz ↦ (cover.count b z hz).trans (mul_le_mul_of_nonneg_right
      (show (cover.countRate:ℝ) ≤ (allowance:ℝ) from paid) (Real.rpow_nonneg site.positive.le _)) }

/-- The only mixed operations supplied are the raw word geometry, mean
and material windows at each successive site. Each callback can use the
actual preceding stage, including its two installed quadratures. -/
structure MixedFeedbackOperations (site : Site) (m d : ℕ) (K fee : Fin 4 → ℝ≥0) where
  primary : PrimaryFeedbackComponents site m (K 0) (fee 0)
  cover : MixedPrimaryCover site primary.selected
  native : primary.selected.Native site.chart site.obs (quarticFeedbackOrder m d) site.δ
  inverse : Fin 3 → MixedInverseRates
  rates : Fin 3 → MixedStageRates
  paid : ∀ i : Fin 3,
    let amounts := mixedChainPrices (q:=q) j dual basis site (inverse i) (rates i)
      (quarticFeedbackBase m d i) d (i.val+2) cover.countRate
    amounts.1 ≤ K i.succ ∧ amounts.2 ≤ fee i.succ
  second :
    let U := primary.selected
    U.Native site.chart site.obs (quarticFeedbackSourceOrder m d 0) site.δ →
    Nonempty (MixedStageInput (Cut:=Cut) (q:=q) j dual basis site (inverse 0) (rates 0) (quarticFeedbackBase m d 0)
      d U U U 0 cover)
  third :
    let U := primary.selected
    ∀ b : MixedStageInput (Cut:=Cut) (q:=q) j dual basis site (inverse 0) (rates 0) (quarticFeedbackBase m d 0)
      d U U U 0 cover,
    let V := b.output j dual basis
    U.Native site.chart site.obs (quarticFeedbackSourceOrder m d 1) site.δ →
    V.Native site.chart site.obs (quarticFeedbackSourceOrder m d 1) site.δ →
    Nonempty (MixedStageInput (Cut:=Cut) (q:=q) j dual basis site (inverse 1) (rates 1) (quarticFeedbackBase m d 1)
      d U V U 1 cover)
  fourth :
    let U := primary.selected
    ∀ (b : MixedStageInput (Cut:=Cut) (q:=q) j dual basis site (inverse 0) (rates 0) (quarticFeedbackBase m d 0)
      d U U U 0 cover)
      (c : MixedStageInput (Cut:=Cut) (q:=q) j dual basis site (inverse 1) (rates 1) (quarticFeedbackBase m d 1)
        d U (b.output j dual basis) U 1 cover),
    let V := b.output j dual basis
    let Z := c.output j dual basis
    U.Native site.chart site.obs (quarticFeedbackSourceOrder m d 2) site.δ →
    V.Native site.chart site.obs (quarticFeedbackSourceOrder m d 2) site.δ →
    Z.Native site.chart site.obs (quarticFeedbackSourceOrder m d 2) site.δ →
    Nonempty (MixedStageInput (Cut:=Cut) (q:=q) j dual basis site (inverse 2) (rates 2) (quarticFeedbackBase m d 2)
      d U V Z 2 cover)

/-- A chosen sequence of the three mixed solves. Each later stage uses the
actual field returned by the preceding one. -/
structure MixedFeedbackHistory (site : Site) (m d : ℕ) (K fee : Fin 4 → ℝ≥0) where
  primary : PrimaryFeedbackComponents site m (K 0) (fee 0)
  cover : MixedPrimaryCover site primary.selected
  inverse : Fin 3 → MixedInverseRates
  rates : Fin 3 → MixedStageRates
  paid : ∀ i : Fin 3,
    let amounts := mixedChainPrices (q:=q) j dual basis site (inverse i) (rates i)
      (quarticFeedbackBase m d i) d (i.val+2) cover.countRate
    amounts.1 ≤ K i.succ ∧ amounts.2 ≤ fee i.succ
  second : MixedStageInput (Cut:=Cut) (q:=q) j dual basis site (inverse 0) (rates 0)
    (quarticFeedbackBase m d 0) d primary.selected primary.selected primary.selected 0 cover
  third : MixedStageInput (Cut:=Cut) (q:=q) j dual basis site (inverse 1) (rates 1)
    (quarticFeedbackBase m d 1) d primary.selected (second.output j dual basis) primary.selected 1 cover
  fourth : MixedStageInput (Cut:=Cut) (q:=q) j dual basis site (inverse 2) (rates 2)
    (quarticFeedbackBase m d 2) d primary.selected (second.output j dual basis) (third.output j dual basis) 2 cover

def MixedFeedbackOperations.history {site : Site} {m d : ℕ} {K fee : Fin 4 → ℝ≥0}
    (ops : MixedFeedbackOperations (Cut:=Cut) (q:=q) j dual basis site m d K fee) :
    MixedFeedbackHistory (Cut:=Cut) (q:=q) j dual basis site m d K fee := by
  have rows (i : Fin 3) := ops.native.lower (quarticFeedbackSourceOrder_le m d i)
  let b := Classical.choice (ops.second (rows 0))
  have vb := b.native j dual basis
  let c := Classical.choice (ops.third b (rows 1) (vb.lower (quarticFeedback_earlier_order m d 0 1 (by decide))))
  have zc := c.native j dual basis
  let e := Classical.choice (ops.fourth b c (rows 2) (vb.lower (quarticFeedback_earlier_order m d 0 2 (by decide)))
    (zc.lower (quarticFeedback_earlier_order m d 1 2 (by decide))))
  exact ⟨ops.primary,ops.cover,ops.inverse,ops.rates,ops.paid,b,c,e⟩

/-- The primary and the three realized returns at a site. Each later
forcing depends on the actual preceding outputs. The book charges each
slot separately. -/
structure PaidFeedbackStages (site : Site) (m d : ℕ) (K fee : Fin 4 → ℝ≥0) where
  primary : Weight
  primaryPrice : ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 primary.weight
    site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ (K 0) (fee 0))
  prices : Fin 3 → ℝ × ℝ
  paid : ∀ i : Fin 3, (prices i).1 ≤ K i.succ ∧ (prices i).2 ≤ fee i.succ
  second : PaidQuarticStage site (quarticFeedbackBase m d 0) primary primary primary 0 (prices 0)
  third : PaidQuarticStage site (quarticFeedbackBase m d 1) primary second.output primary 1 (prices 1)
  fourth : PaidQuarticStage site (quarticFeedbackBase m d 2) primary second.output third.output 2 (prices 2)

def PaidFeedbackStages.weights {site : Site} {m d : ℕ} {K fee : Fin 4 → ℝ≥0}
    (stages : PaidFeedbackStages site m d K fee) : Fin 4 → QuarticWeight n M :=
  ![stages.primary.weight, stages.second.output.weight, stages.third.output.weight, stages.fourth.output.weight]

def MixedFeedbackHistory.paidStages {site : Site} {m d : ℕ} {K fee : Fin 4 → ℝ≥0}
    (history : MixedFeedbackHistory (Cut:=Cut) (q:=q) j dual basis site m d K fee) :
    PaidFeedbackStages site m d K fee where
  primary := history.primary.selected
  primaryPrice := by
    obtain ⟨W, chosen, price⟩ := QuarticComponentSolve.exists_weight history.primary.componentSolve
    have same : W = history.primary.selected.weight := chosen
    subst W
    exact price
  prices := fun i ↦ mixedChainPrices (q:=q) j dual basis site (history.inverse i) (history.rates i)
    (quarticFeedbackBase m d i) d (i.val+2) history.cover.countRate
  paid := history.paid
  second := history.second.paidStage j dual basis
  third := history.third.paidStage j dual basis
  fourth := history.fourth.paidStage j dual basis

/-- At the attained physical site, the fees apply to each actual weight
with the forcing of this same four-weight family. -/
theorem reached_priced_quartic_weights_of_paid_stages
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (g : MetricData) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (r depth : ℕ) (sampling : PhysicalFeedbackParameters n r) (p : State)
    (K fee : Fin 4 → ℝ≥0) (windows : FeedbackMaterialWindows A κ)
    (stages : PaidFeedbackStages (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows)
      (B.block (r+1)).grade depth K fee) :
    PricedQuarticWeights A c s hs B.block g Fstar ((s:ℝ)*μ) r sampling.β p K fee stages.weights := by
  classical
  let site := reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
  let m := (B.block (r+1)).grade
  have hv : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  refine fun i b z hz ↦ ?_
  fin_cases i
  · exact stages.primaryPrice b z hz
  · have w := (stages.second.weightPrices (fun no ↦ by omega) (fun no ↦ by omega) b z hz).some
    exact ⟨(w.lower_order (quarticFeedbackBase_ge m depth 0)).enlarge site.positive.le hv
      (stages.paid 0).1 (stages.paid 0).2⟩
  · have w := (stages.third.weightPrices (fun _ ↦ stages.second.usesSource) (fun no ↦ by omega) b z hz).some
    exact ⟨(w.lower_order (quarticFeedbackBase_ge m depth 1)).enlarge site.positive.le hv
      (stages.paid 1).1 (stages.paid 1).2⟩
  · have w := (stages.fourth.weightPrices (fun _ ↦ stages.second.usesSource)
      (fun _ ↦ stages.third.usesSource) b z hz).some
    exact ⟨(w.lower_order (quarticFeedbackBase_ge m depth 2)).enlarge site.positive.le hv
      (stages.paid 2).1 (stages.paid 2).2⟩

/-- Supply the recorded continuation from realized stages on reachable
prefixes. Its physical step uses the displacement of their four outputs. -/
theorem reachablePricedQuarticWeights_of_paid_stages
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (g : MetricData) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (depth : ℕ → ℕ) (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
    (K fee : ℕ → Fin 4 → ℝ≥0) (cap : ℕ → ℝ) (ρ : ℝ) (start : State)
    (supply :
      let β := fun r ↦ (sampling r).β
      let σ := (s:ℝ)*μ
      let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
      let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
      ∀ r p, «D».Reached record start r p → «D».standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
        ∃ windows : FeedbackMaterialWindows A κ, Nonempty (PaidFeedbackStages
          (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows)
          (B.block (r+1)).grade (depth r) (K r) (fee r))) :
    ReachablePricedQuarticWeights A c s hs B.block g Fstar ((s:ℝ)*μ) K fee (fun r ↦ (sampling r).β)
      cap ρ start := by
  refine fun r p reached standard entry low ↦ ?_
  obtain ⟨windows, ⟨stages⟩⟩ := supply r p reached standard entry low
  exact ⟨stages.weights, reached_priced_quartic_weights_of_paid_stages A B c s hs g Fstar smooth μ hμ hμ₁
    r (depth r) (sampling r) p (K r) (fee r) windows stages⟩

/-- Keep the witnesses of a single mixed stage on its chosen output. The
individual prices in the native ledger are evaluated on that very mean
and those very modes. Only their finite sums are charged here. -/
theorem componentSolve_of_mixed_stage {site : Site} {R : MixedInverseRates} {rate : MixedStageRates}
    {m d : ℕ} {U V Z : Weight} {i : Fin 3} {cover : MixedPrimaryCover site U}
    (stage : MixedStageInput (q:=q) (Cut:=Cut) j dual basis site R rate m d U V Z i cover)
    (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
    (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)) :
    let prices := mixedChainPrices (q:=q) j dual basis site R rate m d (i.val+2) cover.countRate
    QuarticComponentSolve site.chart site.obs i.succ (mixedLowerForcing site.demand U.weight V.weight Z.weight i)
      site.reference m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ prices.1 prices.2
      {(stage.output j dual basis).weight} := by
  intro prices
  let H := mixedLowerForcing site.demand U.weight V.weight Z.weight i
  let «D» := stage.data j dual basis
  let P := finiteNormalMean Finset.univ stage.summands
  let modes := fun a ↦ (stage.piece j dual basis a).paid.mode
  let inverse := mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j dual basis R m d
  have fees := mixedUnitFees_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j dual basis R m d
  have positiveC : 0 ≤ inverse.1 := zero_le_one.trans fees.1
  have positiveK : 0 ≤ inverse.2 := fees.2.1
  have transition : 0 ≤ site.transition m := zero_le_one.trans
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside m).1
  have width := Real.rpow_pos_of_pos site.positive site.exponent
  have movePos : 0 ≤ mixedMovementPrice (site.transition m) rate.determinant inverse.2 m d := by
    dsimp only [mixedMovementPrice,packetTransitionPrice]; positivity
  have lastPos : 0 ≤ mixedLastPrice (site.transition m) inverse.1 rate.determinant inverse.2 m d := by
    dsimp only [mixedLastPrice,packetTransportPrice]; positivity
  have sums (b : «ι») (z : X) (hz : z ∈ site.obs b) (k : ℕ) (hk : k ≤ m) := by
    have charge := mixedComponentData_charges stage.words j site.chart d m site.positive site.slope_le width fees.1 positiveK
      rate.determinant.2 transition stage.smallGain (fun a ↦ (stage.geometry a).seed_pos.le)
      stage.band stage.meanValue stage.meanError b z
    exact integerReturn_quartic_purchase (r:=i.val) (L:=d) site.positive site.small site.exponent_nonneg site.exponent_small
      (by omega) (show 0 ≤ (rate.cut:ℝ)*(1+2*(cover.countRate:ℝ))^(i.val+2)*rate.seed by positivity)
      movePos lastPos stage.reserve stage.depthGain (stage.seedSum j dual basis b z hz priorB priorC)
      charge.1 (charge.2 k hk)
  have mean := QuarticComponentData.MeanReady.of_normalized_reference «D» site.chart site.obs H site.scale site.reference
    site.smooth site.slope site.δ m P (stage.paidMean j dual basis)
  refine ⟨stage.count,«D»,{P},fun _ a ↦ {modes a},?_,?_,?_,⟨P,rfl,mean⟩,?_⟩
  · rintro W ⟨P',hp,V',hv,eq⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv a
    subst P' V'
    exact eq
  · intro b z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (stage.meanMovement b z hz) (sums b z hz 0 (Nat.zero_le m)).1).trans_eq (add_mul _ _ _).symm
  · intro b z hz k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (stage.meanLast b z hz k hk) (sums b z hz k hk).2).trans_eq (add_mul _ _ _).symm
  · intro _ _ _ a
    exact ⟨modes a,rfl,(stage.paidModes j dual basis a).1⟩

/-- Keep the individually selected lower-order fields and their component
witnesses. This uses the stage constructor, including its mean and actual
modes, before the aggregate four-field energy estimate forgets them. -/
theorem MixedFeedbackHistory.component_fields {site : Site} {m d : ℕ} {K fee : Fin 4 → ℝ≥0}
    (history : MixedFeedbackHistory (Cut:=Cut) (q:=q) j dual basis site m d K fee) :
    let solve := fun (i : Fin 4) (H : Tensor) (out : Set (QuarticWeight n M)) ↦
      QuarticComponentSolve site.chart site.obs i H site.reference m (Real.sqrt site.amplitude)
        site.σ site.amplitude site.δ (K i) (fee i) out
    ∃ B C «D» : Weight,
      solve 0 0 {history.primary.selected.weight} ∧
      solve 1 (quarticSecondForcing site.demand history.primary.selected.weight) {B.weight} ∧
      solve 2 (quarticThirdForcing history.primary.selected.weight B.weight) {C.weight} ∧
      solve 3 (quarticFourthForcing history.primary.selected.weight B.weight C.weight) {«D».weight} := by
  intro solve
  let b := history.second
  let c := history.third
  let e := history.fourth
  have bSource := b.uses_source j dual basis
  have cSource := c.uses_source j dual basis
  have bSolve := componentSolve_of_mixed_stage j dual basis b (fun impossible ↦ by omega) (fun impossible ↦ by omega)
  have cSolve := componentSolve_of_mixed_stage j dual basis c (fun _ ↦ bSource) (fun impossible ↦ by omega)
  have eSolve := componentSolve_of_mixed_stage j dual basis e (fun _ ↦ bSource) (fun _ ↦ cSource)
  have width : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  refine ⟨b.output j dual basis,c.output j dual basis,e.output j dual basis,history.primary.componentSolve,?_,?_,?_⟩
  · exact quarticComponentSolve_retain_field bSolve (quarticFeedbackBase_ge m d 0) site.positive.le width
      (history.paid 0).1 (history.paid 0).2 rfl
  · exact quarticComponentSolve_retain_field cSolve (quarticFeedbackBase_ge m d 1) site.positive.le width
      (history.paid 1).1 (history.paid 1).2 rfl
  · exact quarticComponentSolve_retain_field eSolve (quarticFeedbackBase_ge m d 2) site.positive.le width
      (history.paid 2).1 (history.paid 2).2 rfl

theorem MixedFeedbackOperations.component_fields {site : Site} {m d : ℕ} {K fee : Fin 4 → ℝ≥0}
    (ops : MixedFeedbackOperations (Cut:=Cut) (q:=q) j dual basis site m d K fee) :
    let solve := fun (i : Fin 4) (H : Tensor) (out : Set (QuarticWeight n M)) ↦
      QuarticComponentSolve site.chart site.obs i H site.reference m (Real.sqrt site.amplitude)
        site.σ site.amplitude site.δ (K i) (fee i) out
    ∃ B C «D» : Weight,
      solve 0 0 {ops.primary.selected.weight} ∧
      solve 1 (quarticSecondForcing site.demand ops.primary.selected.weight) {B.weight} ∧
      solve 2 (quarticThirdForcing ops.primary.selected.weight B.weight) {C.weight} ∧
      solve 3 (quarticFourthForcing ops.primary.selected.weight B.weight C.weight) {«D».weight} :=
  (ops.history j dual basis).component_fields j dual basis

/-- The same normalized chart family and smoothed pair now instantiate
the actual recorded component predicate. There is no choice of any new
position, reference, slope, demand, width or displacement at this step. -/
theorem reached_quartic_components_of_history
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (g : MetricData) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (r : ℕ) (depth : ℕ) (sampling : PhysicalFeedbackParameters n r) (p : State)
    (K fee : Fin 4 → ℝ≥0) (windows : FeedbackMaterialWindows A κ)
    (history : MixedFeedbackHistory (Cut:=Cut) (q:=q) j dual basis
      (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows)
      (B.block (r+1)).grade depth K fee) :
    ∃ selected, PhysicalQuarticComponentSolves A c s hs B.block g Fstar ((s : ℝ)*μ) r sampling.β p K fee selected := by
  let site := reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
  obtain ⟨V,Z,T,primary,second,third,fourth⟩ := history.component_fields j dual basis
  let U := history.primary.selected
  let selected : QuarticWeightSelections (QuarticWeight n M) := ⟨{U.weight},fun _ ↦ {V.weight},fun _ _ ↦ {Z.weight}⟩
  refine ⟨selected,primary,?_,?_,?_⟩
  · intro P hp _
    have eqP : P = U.weight := hp
    subst P
    exact second
  · intro P hp Q hq _ _
    have eqP : P = U.weight := hp
    have eqQ : Q = V.weight := hq
    subst P Q
    exact third
  · intro P hp Q hq R hr _ _ _
    have eqP : P = U.weight := hp
    have eqQ : Q = V.weight := hq
    have eqR : R = Z.weight := hr
    subst P Q R
    exact quarticComponentSolve_retain_field fourth le_rfl p.positive.le
      (Real.rpow_nonneg p.positive.le _) le_rfl le_rfl (Set.mem_univ _)

theorem reached_quartic_components_of_mixed_stages
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (g : MetricData) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (r : ℕ) (depth : ℕ) (sampling : PhysicalFeedbackParameters n r) (p : State)
    (K fee : Fin 4 → ℝ≥0) (windows : FeedbackMaterialWindows A κ)
    (ops : MixedFeedbackOperations (Cut:=Cut) (q:=q) j dual basis
      (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows)
      (B.block (r+1)).grade depth K fee) :
    ∃ selected, PhysicalQuarticComponentSolves A c s hs B.block g Fstar ((s : ℝ)*μ) r sampling.β p K fee selected :=
  reached_quartic_components_of_history j dual basis A B c s hs g Fstar smooth μ hμ hμ₁
    r depth sampling p K fee windows (ops.history j dual basis)

variable [CompactSpace M]

/-- Each raw site producer is evaluated only on a reached prefix. It
receives both the original order source and all its per-pass readings.
The smooth reference and its native slope are fixed by the installation;
the local word material and its valid closed windows can depend on the
observed prefix. -/
def ReachedMixedFeedbackOperations (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (depth : ℕ → ℕ) (g : MetricData) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic : ℕ → ℝ) (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
    (ρ : ℝ) (hρ : 0 < ρ) (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (L α rowPrice : ℝ) : Prop :=
  let κβ := fun r ↦ (sampling r).β
  let σ := (s : ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let «D» := finiteExitSystem A c s hs B.block g Fstar σ κβ cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee κβ
  ∀ r p, «D».Reached record (PhysicalIterationState.first h hp hsmall) r p →
    «D».standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (allQuarticOrders B depth r) p →
    QuarticFeedbackPassRows A B depth c s hs g Fstar μ ρ r p →
    IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
    FirstBlockFeedbackHessianAt A B (allQuarticOrders B depth) c s Fstar r p →
    ∃ windows : FeedbackMaterialWindows A κ,
      Nonempty (MixedFeedbackOperations (Cut:=Cut) (q:=q) j dual basis
        (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows)
        (B.block (r+1)).grade (depth r) (K r) (fee r))

/-- Convert actual integer-word and continuous-mean solves into the finite
provider of the existing continuation. The incoming material rows are
derived from its measured source at the same state. -/
theorem finiteFeedbackQuarticProvider_of_mixed_stages
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {depth : ℕ → ℕ}
    {g : MetricData} {Fstar : M → Y} {smooth : ContMDiff IM IY ∞ Fstar}
    {μ : ℝ} {hμ : 0 < μ} {hμ₁ : μ ≤ 1} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {analytic : ℕ → ℝ} {sampling : (r : ℕ) → PhysicalFeedbackParameters n r}
    {ρ : ℝ} {hρ : 0 < ρ} {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {L α rowPrice : ℝ}
    (supply : ReachedMixedFeedbackOperations (κ:=κ) (Cut:=Cut) (q:=q) j dual basis A B depth g Fstar smooth
      μ hμ hμ₁ c s hs K fee analytic sampling ρ hρ h hp hsmall L α rowPrice) :
    FiniteFeedbackQuarticProvider A B (allQuarticOrders B depth) g Fstar μ c s hs K fee analytic
      (fun r ↦ (sampling r).β) ρ hρ h hp hsmall L α rowPrice := by
  intro r p reached std entry low source rows hessian
  obtain ⟨windows,⟨ops⟩⟩ := supply r p reached std entry low source
    (quarticFeedbackPassRows_of_source hs source) rows hessian
  exact reached_quartic_components_of_mixed_stages j dual basis A B c s hs g Fstar smooth μ hμ hμ₁ r (depth r)
    (sampling r) p (K r) (fee r) windows ops

/-- Each reached state may choose its windows, then a single chain of
priced mixed stages on those windows. -/
def ReachedMixedFeedbackHistory (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (depth : ℕ → ℕ) (g : MetricData) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic : ℕ → ℝ) (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
    (ρ : ℝ) (hρ : 0 < ρ) (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (L α rowPrice : ℝ) : Prop :=
  let κβ := fun r ↦ (sampling r).β
  let σ := (s : ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let «D» := finiteExitSystem A c s hs B.block g Fstar σ κβ cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee κβ
  ∀ r p, «D».Reached record (PhysicalIterationState.first h hp hsmall) r p →
    «D».standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (allQuarticOrders B depth r) p →
    QuarticFeedbackPassRows A B depth c s hs g Fstar μ ρ r p →
    IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
    FirstBlockFeedbackHessianAt A B (allQuarticOrders B depth) c s Fstar r p →
    ∃ windows : FeedbackMaterialWindows A κ,
      Nonempty (MixedFeedbackHistory (Cut:=Cut) (q:=q) j dual basis
        (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows)
        (B.block (r+1)).grade (depth r) (K r) (fee r))

theorem finiteFeedbackQuarticProvider_of_histories
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {depth : ℕ → ℕ}
    {g : MetricData} {Fstar : M → Y} {smooth : ContMDiff IM IY ∞ Fstar}
    {μ : ℝ} {hμ : 0 < μ} {hμ₁ : μ ≤ 1} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {analytic : ℕ → ℝ} {sampling : (r : ℕ) → PhysicalFeedbackParameters n r}
    {ρ : ℝ} {hρ : 0 < ρ} {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {L α rowPrice : ℝ}
    (supply : ReachedMixedFeedbackHistory (κ:=κ) (Cut:=Cut) (q:=q) j dual basis A B depth g Fstar smooth
      μ hμ hμ₁ c s hs K fee analytic sampling ρ hρ h hp hsmall L α rowPrice) :
    FiniteFeedbackQuarticProvider A B (allQuarticOrders B depth) g Fstar μ c s hs K fee analytic
      (fun r ↦ (sampling r).β) ρ hρ h hp hsmall L α rowPrice := by
  intro r p reached std entry low source rows hessian
  obtain ⟨windows,⟨ops⟩⟩ := supply r p reached std entry low source
    (quarticFeedbackPassRows_of_source hs source) rows hessian
  exact reached_quartic_components_of_history j dual basis A B c s hs g Fstar smooth μ hμ hμ₁ r (depth r)
    (sampling r) p (K r) (fee r) windows ops

/-- Execute on the tail already chosen by the installed waveform. The
raw solver sees its reference tables and may use its measured constants.
The initialized first amplitude and the four-field physical series are
those of the same attained continuation. -/
theorem UniformFeedbackContinuation.execute_mixed_stages
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {depth : ℕ → ℕ}
    {g : MetricData} {Fstar : M → Y} (smooth : ContMDiff IM IY ∞ Fstar)
    {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {sampling : (r : ℕ) → PhysicalFeedbackParameters n r} {ρ : ℝ} {hρ : 0 < ρ} {L α : ℝ}
    (installed : UniformFeedbackContinuation A B (allQuarticOrders B depth) g Fstar μ c s hs K fee
      initial (fun r ↦ (sampling r).β) positive ρ hρ L α)
    (material : ∀ (analytic : ℕ → ℝ) (rowPrice : ℝ),
      (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) → analytic 0 = initial 0 → 0 ≤ rowPrice →
      let h := installedQuarticAmplitude A B initial ρ hρ
      let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
      EndpointReferenceTable A B c s Fstar analytic ρ hρ →
      InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) →
      EndpointCorrectionOrderReader A B (allQuarticOrders B depth) c s hs g Fstar μ L α h analytic ρ hρ →
      FeedbackReferenceTables A c s Fstar h (B.block 0).ε (allQuarticOrders B depth 0) →
      ReachedMixedFeedbackOperations (κ:=κ) (Cut:=Cut) (q:=q) j dual basis A B depth g Fstar smooth μ hμ hμ₁ c s hs
        K fee analytic sampling ρ hρ h seed.1 seed.2.1 L α rowPrice) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ), (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
      analytic 0 = initial 0 ∧ installedQuarticAmplitude A B analytic ρ hρ = h ∧
      UniformFeedbackPhysicalSeries A B (allQuarticOrders B depth) g Fstar μ c s hs K fee
        analytic (fun r ↦ (sampling r).β) ρ hρ h seed.1 seed.2.1 L α rowPrice := by
  apply installed.execute
  intro analytic price positiveCap first priced h seed table measured source hessian
  apply finiteFeedbackQuarticProvider_of_mixed_stages (κ:=κ) (Cut:=Cut) (q:=q) j dual basis
  exact material analytic price positiveCap first priced table measured source hessian

end Stages

section PaidStages

variable {κ : Type*} [DecidableEq κ] [T2Space M] [CompactSpace M]

/-- At each reached state the source, pass rows and first-block Hessian
are read before choosing its windows and the three paid returns. -/
def ReachedPaidFeedbackStages (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (depth : ℕ → ℕ) (g : MetricData) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic : ℕ → ℝ) (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
    (ρ : ℝ) (hρ : 0 < ρ) (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (L α rowPrice : ℝ) : Prop :=
  let κβ := fun r ↦ (sampling r).β
  let σ := (s : ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let «D» := finiteExitSystem A c s hs B.block g Fstar σ κβ cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee κβ
  ∀ r p, «D».Reached record (PhysicalIterationState.first h hp hsmall) r p →
    «D».standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (allQuarticOrders B depth r) p →
    QuarticFeedbackPassRows A B depth c s hs g Fstar μ ρ r p →
    IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
    FirstBlockFeedbackHessianAt A B (allQuarticOrders B depth) c s Fstar r p →
    ∃ windows : FeedbackMaterialWindows A κ,
      Nonempty (PaidFeedbackStages
        (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows)
        (B.block (r+1)).grade (depth r) (K r) (fee r))

/-- Use the four prices of the stages selected on this reached prefix. -/
theorem finiteFeedbackPricedQuarticProvider_of_paid_stages
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {depth : ℕ → ℕ}
    {g : MetricData} {Fstar : M → Y} {smooth : ContMDiff IM IY ∞ Fstar}
    {μ : ℝ} {hμ : 0 < μ} {hμ₁ : μ ≤ 1} {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {analytic : ℕ → ℝ} {sampling : (r : ℕ) → PhysicalFeedbackParameters n r}
    {ρ : ℝ} {hρ : 0 < ρ} {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {L α rowPrice : ℝ}
    (supply : ReachedPaidFeedbackStages (κ:=κ) A B depth g Fstar smooth
      μ hμ hμ₁ c s hs K fee analytic sampling ρ hρ h hp hsmall L α rowPrice) :
    FiniteFeedbackPricedQuarticProvider A B (allQuarticOrders B depth) g Fstar μ c s hs K fee analytic
      (fun r ↦ (sampling r).β) ρ hρ h hp hsmall L α rowPrice := by
  intro r p reached std entry low source rows hessian
  obtain ⟨windows,⟨stages⟩⟩ := supply r p reached std entry low source
    (quarticFeedbackPassRows_of_source hs source) rows hessian
  exact ⟨stages.weights, reached_priced_quartic_weights_of_paid_stages A B c s hs g Fstar smooth μ hμ hμ₁
    r (depth r) (sampling r) p (K r) (fee r) windows stages⟩

/-- Expose the cap and measured rows chosen by the installation before asking
for a paid stage supply. The recorded series starts at its original amplitude. -/
theorem UniformFeedbackPricedContinuation.with_paid_stages
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {depth : ℕ → ℕ}
    {g : MetricData} {Fstar : M → Y} (smooth : ContMDiff IM IY ∞ Fstar)
    {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) {c : «ι» → X} {s : Scale} {hs : (s : ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {sampling : (r : ℕ) → PhysicalFeedbackParameters n r} {ρ : ℝ} {hρ : 0 < ρ} {L α : ℝ}
    (installed : UniformFeedbackPricedContinuation A B (allQuarticOrders B depth) g Fstar μ c s hs K fee
      initial (fun r ↦ (sampling r).β) positive ρ hρ L α) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ), (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
      analytic 0 = initial 0 ∧ installedQuarticAmplitude A B analytic ρ hρ = h ∧ 0 ≤ rowPrice ∧
      EndpointReferenceTable A B c s Fstar analytic ρ hρ ∧
      InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
      EndpointCorrectionOrderReader A B (allQuarticOrders B depth) c s hs g Fstar μ L α h analytic ρ hρ ∧
      FeedbackReferenceTables A c s Fstar h (B.block 0).ε (allQuarticOrders B depth 0) ∧
      (ReachedPaidFeedbackStages (κ:=κ) A B depth g Fstar smooth μ hμ hμ₁ c s hs K fee
        analytic sampling ρ hρ h seed.1 seed.2.1 L α rowPrice →
        UniformFeedbackPhysicalSeries A B (allQuarticOrders B depth) g Fstar μ c s hs K fee
          analytic (fun r ↦ (sampling r).β) ρ hρ h seed.1 seed.2.1 L α rowPrice) := by
  intro h seed
  obtain ⟨analytic,rowPrice,caps,atZero,same,priced,reference,rows,reader,hessian,run⟩ := installed
  have held : FeedbackReferenceTables A c s Fstar h (B.block 0).ε (allQuarticOrders B depth 0) := by
    dsimp only [h]
    rw [← same]
    exact hessian
  refine ⟨analytic,rowPrice,caps,atZero,same,priced,reference,rows,reader,held,?_⟩
  intro stages
  exact run (finiteFeedbackPricedQuarticProvider_of_paid_stages (κ:=κ) (sampling:=sampling) stages)

end PaidStages

section ComponentWeights

variable {κ : Type*} [DecidableEq κ] [T2Space M] [CompactSpace M]

/-- At a reached prefix the source and its measured rows are available
before the actual component families and their finite prices are chosen. -/
def ReachedFeedbackComponents (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (depth : ℕ → ℕ) (g : MetricData) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (c : «ι» → X) (s : Scale) (hs : (s:ℝ) ≤ 1)
    (K fee : ℕ → Fin 4 → ℝ≥0) (analytic : ℕ → ℝ) (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
    (ρ : ℝ) (hρ : 0 < ρ) (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (L α rowPrice : ℝ) : Prop :=
  let β := fun r ↦ (sampling r).β
  let σ := (s:ℝ)*μ
  let cap := finiteExitCap A B analytic ρ hρ
  let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let record := ExecutedQuarticWeights A c s hs B.block g Fstar σ K fee β
  ∀ r p, «D».Reached record (PhysicalIterationState.first h hp hsmall) r p →
    «D».standard r p → p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
    PhysicalCorrectionOrderAt A c s B.block g Fstar μ L α ρ r (allQuarticOrders B depth r) p →
    QuarticFeedbackPassRows A B depth c s hs g Fstar μ ρ r p →
    IncomingReferenceRows A B.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
    FirstBlockFeedbackHessianAt A B (allQuarticOrders B depth) c s Fstar r p →
    ∃ windows : FeedbackMaterialWindows A κ,
      Nonempty (FeedbackComponentWeights
        (reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows)
        (B.block (r+1)).grade (K r) (fee r))

/-- Select the priced response and restrict its output set to that very
response. The next forcing may inspect both its membership and its prices. -/
private theorem select_quartic_component_response
    {chart : «ι» → OpenPartialHomeomorph M X} {obs : «ι» → Set X} {i : Fin 4} {H : Tensor} {F : M → Y}
    {m : ℕ} {t σ h δ K fee : ℝ} {out : Set (QuarticWeight n M)}
    (raw : QuarticComponentSolve chart obs i H F m t σ h δ K fee out) :
    ∃ W ∈ out, QuarticComponentSolve chart obs i H F m t σ h δ K fee {W} ∧
      ∀ b, ∀ z ∈ obs b, Nonempty (QuarticWeightPrices i H W F (chart b) z m t σ h δ K fee) := by
  classical
  obtain ⟨count,data,means,modes,output,move,err,⟨P,hP,ready⟩,modal⟩ := raw
  choose V hv good using modal P hP ready
  let W := QuarticWeight.fromComponents data.wavelength P V
  refine ⟨W,output ⟨P,hP,V,hv,rfl⟩,?_,?_⟩
  · refine ⟨count,data,{P},fun _ a ↦ {V a},?_,move,err,⟨P,rfl,ready⟩,?_⟩
    · rintro Z ⟨Q,hQ,U,hU,eq⟩
      have eqQ : Q = P := hQ
      have eqU : U = V := funext fun a ↦ hU a
      subst Q U
      exact eq
    · intro _ _ _ a
      exact ⟨V a,rfl,good a⟩
  · intro b z hz
    exact ⟨data.weightPricesOfComponents (i:=i) P V ready good
      (fun a y hy ↦ ⟨move a y hy,err a y hy⟩) b z hz⟩

/-- Realize all four adaptive output sets on the given material windows.
The first three membership statements refer to the assembled global fields
that occur in the later equations, even for nonsingleton output sets. -/
theorem reached_component_weights_of_adaptive_solves
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {g : MetricData} {Fstar : M → Y} (smooth : ContMDiff IM IY ∞ Fstar)
    {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) {c : «ι» → X} {s : Scale} {hs : (s:ℝ) ≤ 1}
    {r : ℕ} (sampling : PhysicalFeedbackParameters n r) {p : State} (windows : FeedbackMaterialWindows A κ)
    {K fee : Fin 4 → ℝ≥0} {selected : QuarticWeightSelections (QuarticWeight n M)}
    (raw : PhysicalQuarticComponentSolves A c s hs B.block g Fstar ((s:ℝ)*μ) r sampling.β p K fee selected) :
    let site := reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r sampling p windows
    ∃ parts : FeedbackComponentWeights site (B.block (r+1)).grade K fee,
      parts.weights 0 ∈ selected.primary ∧
      parts.weights 1 ∈ selected.second (parts.weights 0) ∧
      parts.weights 2 ∈ selected.third (parts.weights 0) (parts.weights 1) := by
  classical
  intro site
  obtain ⟨first,second,third,fourth⟩ := raw
  obtain ⟨U,hU,sU,pU⟩ := select_quartic_component_response first
  obtain ⟨V,hV,sV,pV⟩ := select_quartic_component_response (second U hU pU)
  obtain ⟨Z,hZ,sZ,pZ⟩ := select_quartic_component_response (third U hU V hV pU pV)
  obtain ⟨T,_,sT,_⟩ := select_quartic_component_response (fourth U hU V hV Z hZ pU pV pZ)
  let W : Fin 4 → QuarticWeight n M := ![U,V,Z,T]
  have solved (i : Fin 4) : QuarticComponentSolve site.chart site.obs i
      ((QuarticPacketFamily.ofWeights W).forcing site.demand i) site.reference (B.block (r+1)).grade
      (Real.sqrt site.amplitude) site.σ site.amplitude site.δ (K i) (fee i) {W i} := by
    fin_cases i
    · exact sU
    · exact sV
    · exact sZ
    · exact sT
  choose count data means modes output move err meanSol modeSol using solved
  choose P hp ready using meanSol
  choose V₀ hv modal using fun i ↦ modeSol i (P i) (hp i) (ready i)
  have eq : (fun i ↦ QuarticWeight.fromComponents (data i).wavelength (P i) (V₀ i)) = W :=
    funext fun i ↦ output i ⟨P i,hp i,V₀ i,hv i,rfl⟩
  have coupled (i : Fin 4) : (data i).MeanReady site.chart site.obs
      ((QuarticPacketFamily.ofWeights
        (fun a ↦ QuarticWeight.fromComponents (data a).wavelength (P a) (V₀ a))).forcing site.demand i)
      site.reference site.σ site.δ (B.block (r+1)).grade (P i) := by
    rw [eq]
    exact ready i
  let parts : FeedbackComponentWeights site (B.block (r+1)).grade K fee :=
    ⟨count,data,P,V₀,coupled,modal,move,err⟩
  have same : parts.weights = W := eq
  refine ⟨parts,?_⟩
  rw [same]
  exact ⟨hU,hV,hZ⟩

/-- Preserve the windows selected on the executed prefix, including the
sampling exponent and all four installed prices. -/
theorem reachedFeedbackComponents_of_histories
    {J S F Cut : Type*} [DecidableEq Cut] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F)
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {depth : ℕ → ℕ}
    {g : MetricData} {Fstar : M → Y} {smooth : ContMDiff IM IY ∞ Fstar}
    {μ : ℝ} {hμ : 0 < μ} {hμ₁ : μ ≤ 1} {c : «ι» → X} {s : Scale} {hs : (s:ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {analytic : ℕ → ℝ} {sampling : (r : ℕ) → PhysicalFeedbackParameters n r}
    {ρ : ℝ} {hρ : 0 < ρ} {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {L α rowPrice : ℝ}
    (supply : ReachedMixedFeedbackHistory (κ:=κ) (Cut:=Cut) (q:=q) j dual basis A B depth g Fstar smooth
      μ hμ hμ₁ c s hs K fee analytic sampling ρ hρ h hp hsmall L α rowPrice) :
    ReachedFeedbackComponents (κ:=κ) A B depth g Fstar smooth
      μ hμ hμ₁ c s hs K fee analytic sampling ρ hρ h hp hsmall L α rowPrice := by
  intro r p reached std entry low source passes rows hessian
  obtain ⟨windows,⟨history⟩⟩ := supply r p reached std entry low source passes rows hessian
  obtain ⟨fields,raw⟩ := reached_quartic_components_of_history j dual basis A B c s hs g Fstar smooth
    μ hμ hμ₁ r (depth r) (sampling r) p (K r) (fee r) windows history
  obtain ⟨parts,_⟩ := reached_component_weights_of_adaptive_solves (B:=B) (μ:=μ)
    smooth hμ hμ₁ (sampling r) windows raw
  exact ⟨windows,⟨parts⟩⟩

#print axioms reached_component_weights_of_adaptive_solves
#print axioms reachedFeedbackComponents_of_histories

/-- The original component equations suffice for the continuation's
individual weight prices, including for pure returns. -/
theorem finiteFeedbackPricedQuarticProvider_of_components
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {depth : ℕ → ℕ}
    {g : MetricData} {Fstar : M → Y} {smooth : ContMDiff IM IY ∞ Fstar}
    {μ : ℝ} {hμ : 0 < μ} {hμ₁ : μ ≤ 1} {c : «ι» → X} {s : Scale} {hs : (s:ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {analytic : ℕ → ℝ} {sampling : (r : ℕ) → PhysicalFeedbackParameters n r}
    {ρ : ℝ} {hρ : 0 < ρ} {h : ℝ} {hp : 0 < h} {hsmall : h < 1} {L α rowPrice : ℝ}
    (supply : ReachedFeedbackComponents (κ:=κ) A B depth g Fstar smooth
      μ hμ hμ₁ c s hs K fee analytic sampling ρ hρ h hp hsmall L α rowPrice) :
    FiniteFeedbackPricedQuarticProvider A B (allQuarticOrders B depth) g Fstar μ c s hs K fee analytic
      (fun r ↦ (sampling r).β) ρ hρ h hp hsmall L α rowPrice := by
  intro r p reached standard entry low source rows hessian
  obtain ⟨windows,⟨components⟩⟩ := supply r p reached standard entry low source
    (quarticFeedbackPassRows_of_source hs source) rows hessian
  exact ⟨components.weights,reached_priced_quartic_weights_of_components A B c s hs g Fstar smooth
    μ hμ hμ₁ r (sampling r) p (K r) (fee r) windows components⟩

/-- Expose this installation's cap, reference rows and source reader
before requesting the actual mean and modal component families. -/
theorem UniformFeedbackPricedContinuation.with_components
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A} {depth : ℕ → ℕ}
    {g : MetricData} {Fstar : M → Y} (smooth : ContMDiff IM IY ∞ Fstar)
    {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) {c : «ι» → X} {s : Scale} {hs : (s:ℝ) ≤ 1}
    {K fee : ℕ → Fin 4 → ℝ≥0} {initial : ℕ → ℝ} {positive : ∀ r, 0 < initial r}
    {sampling : (r : ℕ) → PhysicalFeedbackParameters n r} {ρ : ℝ} {hρ : 0 < ρ} {L α : ℝ}
    (installed : UniformFeedbackPricedContinuation A B (allQuarticOrders B depth) g Fstar μ c s hs K fee
      initial (fun r ↦ (sampling r).β) positive ρ hρ L α) :
    let h := installedQuarticAmplitude A B initial ρ hρ
    let seed := installedQuarticAmplitude_spec A B initial positive ρ hρ
    ∃ (analytic : ℕ → ℝ) (rowPrice : ℝ), (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
      analytic 0 = initial 0 ∧ installedQuarticAmplitude A B analytic ρ hρ = h ∧ 0 ≤ rowPrice ∧
      EndpointReferenceTable A B c s Fstar analytic ρ hρ ∧
      InstalledReferenceRows A B.block c s Fstar h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
      EndpointCorrectionOrderReader A B (allQuarticOrders B depth) c s hs g Fstar μ L α h analytic ρ hρ ∧
      FeedbackReferenceTables A c s Fstar h (B.block 0).ε (allQuarticOrders B depth 0) ∧
      (ReachedFeedbackComponents (κ:=κ) A B depth g Fstar smooth μ hμ hμ₁ c s hs K fee
        analytic sampling ρ hρ h seed.1 seed.2.1 L α rowPrice →
        UniformFeedbackPhysicalSeries A B (allQuarticOrders B depth) g Fstar μ c s hs K fee
          analytic (fun r ↦ (sampling r).β) ρ hρ h seed.1 seed.2.1 L α rowPrice) := by
  intro h seed
  obtain ⟨analytic,rowPrice,caps,atZero,same,priced,reference,rows,reader,hessian,run⟩ := installed
  have held : FeedbackReferenceTables A c s Fstar h (B.block 0).ε (allQuarticOrders B depth 0) := by
    dsimp only [h]
    rw [← same]
    exact hessian
  refine ⟨analytic,rowPrice,caps,atZero,same,priced,reference,rows,reader,held,?_⟩
  intro components
  exact run (finiteFeedbackPricedQuarticProvider_of_components (κ:=κ) (sampling:=sampling) components)

end ComponentWeights

end CriticalEmbedding.Endpoint
