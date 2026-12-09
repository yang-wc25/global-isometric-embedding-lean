import CriticalEmbedding.Endpoint.IntegerModeAssembly
import CriticalEmbedding.Convergence.PhysicalPacketTransitions
import CriticalEmbedding.Convergence.PhysicalPacketUnits

/-! Place one actual integer-pencil solve in the complete physical observation
atlas. The source metric identity, global fields, scalar transport bounds and
position/velocity bounds all come from the same placed integer mode. -/

noncomputable section
open Function Manifold IsManifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing Endpoint

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))

/-- Coordinates where the observation chart can read the original carrier
and both tangent arguments of its principal form. -/
def integerModeSolveOverlap (e d : OpenPartialHomeomorph M X) (Ω : Set X) : Set X :=
  (d.target ∩ (d.symm : X → M) ⁻¹' e.source) ∩ ((e : M → X) ∘ d.symm) ⁻¹' Ω

theorem isOpen_integerModeSolveOverlap (e d : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M) {Ω : Set X} (hΩ : IsOpen Ω) :
    IsOpen (integerModeSolveOverlap e d Ω) :=
  (maximalTransition_contDiffOn he hd).continuousOn.isOpen_inter_preimage
    (d.isOpen_inter_preimage_symm e.open_source) hΩ

/-- The observing carrier is fixed from the solving carrier. The value one
where the solving coordinates are unavailable preserves nonvanishing. -/
def observedIntegerCarrier (e d : OpenPartialHomeomorph M X) (Ω : Set X) (carrier : X → ℂ) : X → ℂ := by
  classical
  exact fun y ↦ if y ∈ integerModeSolveOverlap e d Ω then carrier (e (d.symm y)) else 1

/-- Use the same principal coefficient on the solving overlap. Both arguments
are changed by the true Jacobian at the observation point. -/
def observedIntegerPrincipal (e d : OpenPartialHomeomorph M X) (Ω : Set X)
    (principal : X → X → X → ℂ) (a b : X) : X → ℂ := by
  classical
  let R := (e : M → X) ∘ (d.symm : X → M)
  exact fun y ↦ if y ∈ integerModeSolveOverlap e d Ω then
    principal (fderiv ℝ R y a) (fderiv ℝ R y b) (R y) else 0

theorem observedIntegerSymbols_germ (e d : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M) {Ω : Set X} (hΩ : IsOpen Ω)
    (carrier : X → ℂ) (principal : X → X → X → ℂ) (z a b : X)
    (h : z ∈ integerModeSolveOverlap e d Ω) :
    ∀ᶠ y in 𝓝 z, let R := (e : M → X) ∘ (d.symm : X → M)
      observedIntegerCarrier e d Ω carrier y = carrier (R y) ∧
      observedIntegerPrincipal e d Ω principal a b y = principal (fderiv ℝ R y a) (fderiv ℝ R y b) (R y) := by
  classical
  filter_upwards [(isOpen_integerModeSolveOverlap e d he hd hΩ).mem_nhds h] with y hy
  simp only [observedIntegerCarrier,observedIntegerPrincipal,if_pos hy,comp_apply,true_and]

theorem observedIntegerSymbols_off_body (e d : OpenPartialHomeomorph M X) {Ω K : Set X}
    (carrier : X → ℂ) (principal : X → X → X → ℂ) (nonzero : ∀ y ∈ Ω, carrier y ≠ 0)
    (vanishes : ∀ y ∈ Ω, y ∉ K → ∀ a b, principal a b y = 0) (z : X)
    (outside : d.symm z ∉ (e.symm '' K)) :
    observedIntegerCarrier e d Ω carrier z ≠ 0 ∧ ∀ a b, observedIntegerPrincipal e d Ω principal a b z = 0 := by
  classical
  by_cases h : z ∈ integerModeSolveOverlap e d Ω
  · have empty : e (d.symm z) ∉ K := fun hk ↦ outside ⟨_,hk,e.left_inv h.1.2⟩
    refine ⟨?_,?_⟩
    · simpa only [observedIntegerCarrier,if_pos h,Function.comp_apply] using nonzero _ h.2
    · intro a b
      simp only [observedIntegerPrincipal,if_pos h,comp_apply]
      exact vanishes _ h.2 empty _ _
  · constructor
    · simpa only [observedIntegerCarrier,if_neg h] using (one_ne_zero : (1 : ℂ) ≠ 0)
    · intro a b
      simp only [observedIntegerPrincipal,if_neg h]

/-- The two compactly supported source rows used in the solve supply the
exterior property of the actual principal symbol, including the imaginary
part. The reading of a pair of slots is the symmetric-square slot in the
integer pencil. -/
theorem integerModePrincipal_vanishes_of_rows {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {Ω K : Set X} (row : X → X → S) (TR TI : X → StrongDual ℝ S)
    (support : ∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0) :
    ∀ y ∈ Ω, y ∉ K → ∀ a b, ((TR y (row a b) : ℝ) : ℂ) + Complex.I * ((TI y (row a b) : ℝ) : ℂ) = 0 := by
  intro y hy out a b
  obtain ⟨realRow,imagRow⟩ := support y hy out
  simp only [realRow,imagRow,ContinuousLinearMap.zero_apply,Complex.ofReal_zero,mul_zero,add_zero]

/-- The LC transport in the order used by the integer-mode producer. The
reference is its actual global G, expressed on the solving chart. -/
def integerPacketLC (G : M → Y) (e : OpenPartialHomeomorph M X) (CR CI : X → X) (a b y : X) : ℂ :=
  ((packetLeviCivitaForm (G ∘ (e.symm : X → M)) CR y a b : ℝ) : ℂ) +
    Complex.I * ((packetLeviCivitaForm (G ∘ (e.symm : X → M)) CI y a b : ℝ) : ℂ)

/-- The integer producer's pointwise let-expression is definitionally the
same transport used in the physical covariant chart transformation. -/
theorem integerPacketLC_apply (G : M → Y) (e : OpenPartialHomeomorph M X) (CR CI : X → X) (a b y : X) :
    integerPacketLC G e CR CI a b y =
      let f := G ∘ (e.symm : X → M)
      let D := fderiv ℝ f y
      let Γ := («D».adjoint.comp «D»).inverse («D».adjoint (fderiv ℝ (fderiv ℝ f) y a b))
      let L := fun (C : X → X) ↦ inner ℝ (fderiv ℝ C y a) b + inner ℝ (fderiv ℝ C y b) a -
        2 * inner ℝ Γ (C y)
      ((L CR : ℝ) : ℂ) + Complex.I * ((L CI : ℝ) : ℂ) := rfl

section Source
variable {G : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
  {Ω Z K : Set (CriticalEmbedding.E n)} {μ w : ℝ} {grade : ℕ} {value velocity errorFee : ℝ}
  {carrier : CriticalEmbedding.E n → ℂ}
  {principal : CriticalEmbedding.E n → CriticalEmbedding.E n → CriticalEmbedding.E n → ℂ}
  {CR CI : CriticalEmbedding.E n → CriticalEmbedding.E n}
  {UR UI : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n)}

/-- Read the actual LC, the two fixed-slot regularity statements and the
true metric equation from the same global real/imaginary placement. -/
def sourceMode_of_placedIntegerMode (packet : PlacedIntegerMode (n:=n) G e Ω Z K μ w grade value velocity errorFee
      carrier principal (integerPacketLC (n:=n) G e CR CI) UR UI) :
    QuarticSourceMode e Ω G packet.mode μ w :=
  QuarticSourceMode.of_leviCivita e Ω G packet.mode μ w CR CI carrier (fun y a b ↦ principal a b y)
    packet.transportRegular (fun y hy ↦ (packet.metric y hy 0 0).1) (fun y hy a b ↦ (packet.metric y hy a b).2)

/-- The order-`k` source error reads the jet of the actual placed mode
at the observation width and retains its order-`k` width price. -/
theorem placedIntegerMode_source_error_at_order (packet : PlacedIntegerMode (n:=n) G e Ω Z K μ w grade value velocity errorFee
      carrier principal (integerPacketLC (n:=n) G e CR CI) UR UI) (openΩ : IsOpen Ω) (sample : Z ⊆ Ω)
    {z : X} (hz : z ∈ Z) {δ : ℝ} (hδ : 0 ≤ δ) (a b : X) (k : ℕ) (hk : k ≤ grade) :
    δ^k * ‖iteratedFDeriv ℝ k (fun y : CriticalEmbedding.E n ↦
      (sourceMode_of_placedIntegerMode (n:=n) packet).error y a b) z‖ ≤
      (integerModeWidthCost w δ k * errorFee) * ‖a‖ * ‖b‖ := by
  let Q := sourceMode_of_placedIntegerMode (n:=n) packet
  have same : (fun y ↦ Q.error y a b) =ᶠ[𝓝 z] fun y ↦ w * (carrier y * integerPacketLC G e CR CI a b y).re :=
    Filter.eventuallyEq_of_mem (openΩ.mem_nhds (sample hz)) (fun y hy ↦ Q.error_apply y hy a b)
  change δ^k * ‖iteratedFDeriv ℝ k (fun y ↦ Q.error y a b) z‖ ≤ _
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
  have bound := (packet.germAtOrder openΩ sample hz a b k hk hδ).jet.bound
  change δ^k * ‖iteratedFDerivWithin ℝ k (fun y ↦ w * (carrier y * integerPacketLC G e CR CI a b y).re) Ω z‖ ≤
    (integerModeWidthCost w δ k * errorFee) * (‖a‖*‖b‖) at bound
  rw [iteratedFDerivWithin_of_isOpen k openΩ (sample hz)] at bound
  simpa only [mul_assoc] using bound

/-- The actual source-operator jet is the ER already paid by the integer
solver at this observation width. Both its regularity and this equality
come from that one packet. -/
theorem placedIntegerMode_source_error (packet : PlacedIntegerMode (n:=n) G e Ω Z K μ w grade value velocity errorFee
      carrier principal (integerPacketLC (n:=n) G e CR CI) UR UI) (openΩ : IsOpen Ω) (sample : Z ⊆ Ω)
    {z : X} (hz : z ∈ Z) {δ : ℝ} (hδ : 0 ≤ δ) (a b : X) (k : ℕ) (hk : k ≤ grade) :
    δ^k * ‖iteratedFDeriv ℝ k (fun y : CriticalEmbedding.E n ↦
      (sourceMode_of_placedIntegerMode (n:=n) packet).error y a b) z‖ ≤
      (integerModeWidthCost w δ grade * errorFee) * ‖a‖ * ‖b‖ := by
  let Q := sourceMode_of_placedIntegerMode (n:=n) packet
  have same : (fun y ↦ Q.error y a b) =ᶠ[𝓝 z] fun y ↦ w * (carrier y * integerPacketLC G e CR CI a b y).re :=
    Filter.eventuallyEq_of_mem (openΩ.mem_nhds (sample hz)) (fun y hy ↦ Q.error_apply y hy a b)
  change δ^k * ‖iteratedFDeriv ℝ k (fun y ↦ Q.error y a b) z‖ ≤ _
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
  simpa only [mul_assoc] using packet.transportBound δ hδ a b k hk z hz

/-- A single sample pays for both true fields through the physical exit
order. The velocity estimate includes the first unweighted derivative. -/
theorem placedIntegerMode_observed_positions (packet : PlacedIntegerMode (n:=n) G e Ω Z K μ w grade value velocity errorFee
      carrier principal (integerPacketLC (n:=n) G e CR CI) UR UI)
    (d : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    {m : ℕ} (order : m+2 ≤ grade) {δ T : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ T)
    (z : X) (hz : z ∈ d.target) (inside : d.symm z ∈ e.source) (sample : e (d.symm z) ∈ Z)
    (transitions : ∀ p : ℕ, 1 ≤ p → p ≤ m+3 → ‖iteratedFDeriv ℝ p
      (fun y : CriticalEmbedding.E n => e (d.symm y)) z‖ ≤ T^p) :
    let price := packetTransitionPrice T (m+2) * integerModeNativePrice w δ grade value velocity
    NativePacketBound d z (m+2) δ packet.mode.realField price ∧
    NativePacketBound d z (m+2) δ packet.mode.imagField price := by
  intro price
  obtain ⟨realBound,imagBound⟩ := packet.sampled δ hδ _ sample
  have shrink {W : M → Y} {P : ℝ} (h : NativePacketBound e (e (d.symm z)) grade δ W P) :
      NativePacketBound e (e (d.symm z)) (m+2) δ W P := ⟨h.1,fun i hi ↦ h.2 i (hi.trans order)⟩
  exact ⟨nativePacketBound_chart_transition e d he hd _ packet.mode.realSmooth z hz inside (m+2)
      δ hδ hδ1 T _ hT transitions (shrink realBound),
    nativePacketBound_chart_transition e d he hd _ packet.imagSmooth z hz inside (m+2)
      δ hδ hδ1 T _ hT transitions (shrink imagBound)⟩

/-- Both slot transformations and their scalar error estimate in an arbitrary
active observation are obtained from the placed packet. -/
theorem placedIntegerMode_observed_metric_at_order (packet : PlacedIntegerMode (n:=n) G e Ω Z K μ w grade value velocity errorFee
      carrier principal (integerPacketLC (n:=n) G e CR CI) UR UI)
    (d : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (openΩ : IsOpen Ω) (sample : Z ⊆ Ω) {m : ℕ} (order : m+2 ≤ grade)
    {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ T) (hE : 0 ≤ errorFee)
    (z : X) (hz : z ∈ d.target) (inside : d.symm z ∈ e.source) (sampled : e (d.symm z) ∈ Z)
    (transitions : ∀ p : ℕ, 1 ≤ p → p ≤ m+3 → ‖iteratedFDeriv ℝ p
      (fun y : CriticalEmbedding.E n => e (d.symm y)) z‖ ≤ T^p)
    (a b : X) (k : ℕ) (hk : k ≤ m) {fee : ℝ}
    (paid : packetTransportPrice T k * (integerModeWidthCost w δ k * errorFee) ≤ fee) :
    Nonempty (QuarticModeGerm packet.mode G d a b z k μ δ w (fee*(‖a‖*‖b‖))
      (observedIntegerCarrier e d Ω carrier) (observedIntegerPrincipal e d Ω principal a b)) := by
  let Q := sourceMode_of_placedIntegerMode (n:=n) packet
  have width : 0 ≤ integerModeWidthCost w δ k :=
    pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine Q.observed_germ he hd openΩ hδ hδ1 (zero_le_one.trans hT) (mul_nonneg width hE) z a b k
    hz inside (sample sampled) _ _ (fun p h1 hp ↦ transitions p h1 (by omega)) ?_ paid ?_
  · intro q hq u t
    have price : integerModeWidthCost w δ q * errorFee ≤ integerModeWidthCost w δ k * errorFee :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left 1 (δ/w)) hq) hE
    exact (placedIntegerMode_source_error_at_order packet openΩ sample sampled hδ.le u t q (by omega)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right price (norm_nonneg u)) (norm_nonneg t))
  · exact observedIntegerSymbols_germ e d he hd openΩ carrier principal z a b ⟨⟨hz,inside⟩,sample sampled⟩

/-- A table charging the full construction grade also covers the observed
germ at every lower derivative order. -/
theorem placedIntegerMode_observed_metric (packet : PlacedIntegerMode (n:=n) G e Ω Z K μ w grade value velocity errorFee
      carrier principal (integerPacketLC (n:=n) G e CR CI) UR UI)
    (d : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (openΩ : IsOpen Ω) (sample : Z ⊆ Ω) {m : ℕ} (order : m+2 ≤ grade)
    {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ T) (hE : 0 ≤ errorFee)
    (z : X) (hz : z ∈ d.target) (inside : d.symm z ∈ e.source) (sampled : e (d.symm z) ∈ Z)
    (transitions : ∀ p : ℕ, 1 ≤ p → p ≤ m+3 → ‖iteratedFDeriv ℝ p
      (fun y : CriticalEmbedding.E n => e (d.symm y)) z‖ ≤ T^p)
    (a b : X) (k : ℕ) (hk : k ≤ m) {fee : ℝ}
    (paid : packetTransportPrice T k * (integerModeWidthCost w δ grade * errorFee) ≤ fee) :
    Nonempty (QuarticModeGerm packet.mode G d a b z k μ δ w (fee*(‖a‖*‖b‖))
      (observedIntegerCarrier e d Ω carrier) (observedIntegerPrincipal e d Ω principal a b)) := by
  apply placedIntegerMode_observed_metric_at_order packet d he hd openΩ sample order hδ hδ1 hT hE
    z hz inside sampled transitions a b k hk
  have kg : k ≤ grade := by omega
  have price : integerModeWidthCost w δ k * errorFee ≤ integerModeWidthCost w δ grade * errorFee :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left 1 (δ/w)) kg) hE
  have transition : 0 ≤ packetTransportPrice T k := by unfold packetTransportPrice; positivity
  exact (mul_le_mul_of_nonneg_left price transition).trans paid

end Source

/-- The transition price is chosen before the scale, centers and solves, on
fixed physical carrier windows in the solving charts. -/
def Smoothing.BufferedScalarAtlas.integerPacketTransitionCost [Fintype «ι»] (A : BufferedScalarAtlas «ι» n M)
    (window : «ι» → Set M) (closed : ∀ i, IsClosed (window i))
    (inside : ∀ i, window i ⊆ (A.chart i).source) (m : ℕ) : ℝ :=
  Classical.choose (A.exists_packet_transition_price window closed inside (m+2))

theorem Smoothing.BufferedScalarAtlas.integerPacketTransitionCost_spec [Fintype «ι»] (A : BufferedScalarAtlas «ι» n M)
    (window : «ι» → Set M) (closed : ∀ i, IsClosed (window i))
    (inside : ∀ i, window i ⊆ (A.chart i).source) (m : ℕ) :
    let T := A.integerPacketTransitionCost window closed inside m
    1 ≤ T ∧ ∀ c (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ 1 → ∀ i b z,
      z ∈ A.observationSet c s b → (A.nativeCharts c s b).symm z ∈ window i →
      ∀ p, 1 ≤ p → p ≤ m+3 →
        ‖iteratedFDeriv ℝ p ((A.nativeCharts c s i) ∘ (A.nativeCharts c s b).symm) z‖ ≤ T^p :=
  Classical.choose_spec (A.exists_packet_transition_price window closed inside (m+2))

/-- All data are selected from the source phases, principal rows and numeric
price tables before a field is placed. A chart pays only for packets whose
closed body it actually observes. -/
def integerPacketComponentData {N : ℕ} (chart : «ι» → OpenPartialHomeomorph M X) (source : Fin N → «ι»)
    (Ω K : Fin N → Set X) (wavelength : Fin N → ℝ) (grade : Fin N → ℕ)
    (carrier : Fin N → X → ℂ) (principal : Fin N → X → X → X → ℂ)
    (value velocity err : Fin N → ℝ) (T δ : ℝ) (m : ℕ)
    (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ) : QuarticComponentData n «ι» N := by
  classical
  exact {
    wavelength := wavelength
    carrier := fun b j ↦ observedIntegerCarrier (chart (source j)) (chart b) (Ω j) (carrier j)
    principal := fun b j ↦ observedIntegerPrincipal (chart (source j)) (chart b) (Ω j) (principal j)
    meanValue := meanValue
    packetValue := fun b z j ↦ if (chart b).symm z ∈ (chart (source j)).symm '' K j then
      packetTransitionPrice T (m+2) * integerModeNativePrice (wavelength j) δ (grade j) (value j) (velocity j)
      else 0
    meanError := meanError
    packetError := fun b z k j ↦ if (chart b).symm z ∈ (chart (source j)).symm '' K j then
      packetTransportPrice T k * (integerModeWidthCost (wavelength j) δ (grade j) * err j)
      else 0 }

/-- The real and imaginary fields stay the producer's actual global placements.
The normalized reference gives the source equation, the native atlas pays for
the overlaps, and exactly one reference scaling restores the physical
coefficient in the metric path. No price is required away from the carrier. -/
theorem physicalIntegerMode_ready [Fintype «ι»] [T2Space M] {N : ℕ}
    (A : BufferedScalarAtlas «ι» n M) (window : «ι» → Set M) (closed : ∀ i, IsClosed (window i))
    (inside : ∀ i, window i ⊆ (A.chart i).source) (c : «ι» → X) (s : {a : ℝ // 0 < a})
    (hs : (s : ℝ) ≤ 1) (Fbar : M → Y) (hF : ContMDiff IM IY ∞ Fbar) (μ δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ)
    (source : Fin N → «ι») (Ω K : Fin N → Set X) (wavelength : Fin N → ℝ) (grade : Fin N → ℕ)
    (carrier : Fin N → X → ℂ) (principal : Fin N → X → X → X → ℂ) (value velocity err : Fin N → ℝ)
    (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ)
    (j : Fin N) (Z : Set X) (CR CI : X → X) (UR UI : X → Y)
    (openΩ : IsOpen (Ω j)) (compact : IsCompact (K j)) (sampleK : K j ⊆ Z) (sample : Z ⊆ Ω j)
    (inChart : Ω j ⊆ (A.nativeCharts c s (source j)).target)
    (inWindow : (A.nativeCharts c s (source j)).symm '' K j ⊆ window (source j))
    (order : m+2 ≤ grade j) (hvalue : 0 ≤ value j) (herr : 0 ≤ err j)
    (exterior : ∀ y ∈ Ω j, y ∉ K j → ∀ a b, principal j a b y = 0) :
    let G := (s : ℝ)⁻¹ • Fbar
    let e := A.nativeCharts c s (source j)
    let T := A.integerPacketTransitionCost window closed inside m
    let D := integerPacketComponentData (A.nativeCharts c s) source Ω K wavelength grade carrier principal
      value velocity err T δ m meanValue meanError
    ∀ packet : PlacedIntegerMode G e (Ω j) Z (K j) μ (wavelength j) (grade j)
      (value j) (velocity j) (err j) (carrier j) (principal j) (integerPacketLC G e CR CI) UR UI,
      «D».ModeReady (A.nativeCharts c s) (A.observationSet c s) Fbar ((s : ℝ)*μ) δ m j packet.mode ∧
      ∀ b, ∀ z ∈ A.observationSet c s b,
        NativePacketBound (A.nativeCharts c s b) z (m+2) δ packet.mode.imagField («D».packetValue b z j) := by
  classical
  intro G e T «D» packet
  let body := e.symm '' K j
  have atlas (b : «ι») := nativeChart_mem_maximalAtlas (A.smoothChart b) (c b) s
  have read (b : «ι») : A.observationSet c s b ⊆ (A.nativeCharts c s b).target :=
    nativeOuterCutoff_support_in_chart (A.supportCutoff b) _ _
  have closedBody : IsClosed body :=
    (compact.image_of_continuousOn (e.symm.continuousOn.mono (sampleK.trans (sample.trans inChart)))).isClosed
  have bodySample (x : M) (hx : x ∈ body) : x ∈ e.source ∧ e x ∈ Z := by
    obtain ⟨y,hy,rfl⟩ := hx
    have target := inChart (sample (sampleK hy))
    refine ⟨e.map_target target,?_⟩
    rw [e.right_inv target]
    exact sampleK hy
  have geometry := A.integerPacketTransitionCost_spec window closed inside m
  have hT : 1 ≤ T := geometry.1
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have transitions (b : «ι») (z : X) (hz : z ∈ A.observationSet c s b)
      (hb : (A.nativeCharts c s b).symm z ∈ body) :=
    geometry.2 c s hs (source j) b z hz (inWindow hb)
  have fieldFee : 0 ≤ packetTransitionPrice T (m+2) *
      integerModeNativePrice (wavelength j) δ (grade j) (value j) (velocity j) := by
    have hp : 0 ≤ packetTransitionPrice T (m+2) := by unfold packetTransitionPrice; positivity
    exact mul_nonneg hp (hvalue.trans (le_max_left _ _))
  have scalarFee (k : ℕ) : 0 ≤ packetTransportPrice T k *
      (integerModeWidthCost (wavelength j) δ (grade j) * err j) := by
    have ht : 0 ≤ packetTransportPrice T k := by unfold packetTransportPrice; positivity
    exact mul_nonneg ht (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) herr)
  have charged (b : «ι») (z : X) : 0 ≤ «D».packetValue b z j ∧ ∀ k, 0 ≤ «D».packetError b z k j := by
    by_cases hb : (A.nativeCharts c s b).symm z ∈ body
    · change (A.nativeCharts c s b).symm z ∈ (A.nativeCharts c s (source j)).symm '' K j at hb
      simpa only [«D»,integerPacketComponentData,if_pos hb] using And.intro fieldFee scalarFee
    · change (A.nativeCharts c s b).symm z ∉ (A.nativeCharts c s (source j)).symm '' K j at hb
      simp only [«D»,integerPacketComponentData,if_neg hb,le_refl,implies_true,true_and]
  have both (b : «ι») (z : X) (hz : z ∈ A.observationSet c s b)
      (hb : (A.nativeCharts c s b).symm z ∈ body) :
      NativePacketBound (A.nativeCharts c s b) z (m+2) δ packet.mode.realField («D».packetValue b z j) ∧
      NativePacketBound (A.nativeCharts c s b) z (m+2) δ packet.mode.imagField («D».packetValue b z j) := by
    obtain ⟨src,sampled⟩ := bodySample _ hb
    change (A.nativeCharts c s b).symm z ∈ (A.nativeCharts c s (source j)).symm '' K j at hb
    simpa only [«D»,integerPacketComponentData,if_pos hb] using
      placedIntegerMode_observed_positions (n:=n) packet (A.nativeCharts c s b) (atlas (source j)) (atlas b)
        order hδ.le hδ1 hT z (read b hz) src sampled (transitions b z hz hb)
  have ready : «D».ModeReady (A.nativeCharts c s) (A.observationSet c s) G μ δ m j packet.mode := by
    apply «D».modeReady_of_closed_body (A.nativeCharts c s) (A.observationSet c s) read G μ δ m j
      packet.mode body closedBody packet.realSupport packet.imagSupport
    · intro b y _ hy
      exact observedIntegerSymbols_off_body e (A.nativeCharts c s b) (carrier j) (principal j)
        (fun x hx ↦ (packet.metric x hx 0 0).1) exterior y hy
    · intro b z _
      exact ⟨(charged b z).1,fun k _ ↦ (charged b z).2 k⟩
    · intro b z hz hb
      refine ⟨(both b z hz hb).1,?_⟩
      intro k hk a d
      obtain ⟨src,sampled⟩ := bodySample _ hb
      change (A.nativeCharts c s b).symm z ∈ (A.nativeCharts c s (source j)).symm '' K j at hb
      exact placedIntegerMode_observed_metric (n:=n) packet (A.nativeCharts c s b) (atlas (source j)) (atlas b)
        openΩ sample order hδ hδ1 hT herr z (read b hz) src sampled (transitions b z hz hb)
        a d k hk (by simp only [«D»,integerPacketComponentData,if_pos hb,le_refl])
  refine ⟨QuarticComponentData.ModeReady.of_normalized_reference «D» (A.nativeCharts c s)
    (A.observationSet c s) s Fbar hF μ δ m j packet.mode packet.imagSmooth ready,?_⟩
  intro b z hz
  by_cases hb : (A.nativeCharts c s b).symm z ∈ body
  · exact (both b z hz hb).2
  · have zero := nativePacketBound_off_support packet.mode.imagField (A.nativeCharts c s b) z (read b hz)
      (fun hsupp ↦ hb (packet.imagSupport hsupp)) (m+2) δ
    exact ⟨zero.1.trans (charged b z).1,fun i hi ↦ (zero.2 i hi).trans (charged b z).1⟩

/-- Closed carrier bodies present at a given observation. -/
def activeIntegerPacketModes {N : ℕ} (chart : «ι» → OpenPartialHomeomorph M X)
    (source : Fin N → «ι») (K : Fin N → Set X) (b : «ι») (z : X) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j ↦ (chart b).symm z ∈ (chart (source j)).symm '' K j)

/-- The finite price ledger sums only the actual closed carrier bodies at
this observation. This applies to the map price and every scalar error
order, including the empty mode family. -/
theorem integerPacketComponentData_fee_sum {N : ℕ} (chart : «ι» → OpenPartialHomeomorph M X)
    (source : Fin N → «ι») (Ω K : Fin N → Set X) (wavelength : Fin N → ℝ) (grade : Fin N → ℕ)
    (carrier : Fin N → X → ℂ) (principal : Fin N → X → X → X → ℂ)
    (value velocity err : Fin N → ℝ) (T δ : ℝ) (m : ℕ)
    (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ) (b : «ι») (z : X) :
    let D := integerPacketComponentData chart source Ω K wavelength grade carrier principal
      value velocity err T δ m meanValue meanError
    let active := activeIntegerPacketModes chart source K b z
    (∑ j, «D».packetValue b z j) = ∑ j ∈ active,
      packetTransitionPrice T (m+2) * integerModeNativePrice (wavelength j) δ (grade j) (value j) (velocity j) ∧
    ∀ k, (∑ j, «D».packetError b z k j) = ∑ j ∈ active,
      packetTransportPrice T k * (integerModeWidthCost (wavelength j) δ (grade j) * err j) := by
  classical
  intro «D» active
  constructor
  · simp only [«D»,integerPacketComponentData,active,activeIntegerPacketModes,Finset.sum_filter]
  · intro k
    simp only [«D»,integerPacketComponentData,active,activeIntegerPacketModes,Finset.sum_filter]

/-- A finite mean solve and one genuine placed integer solve per source
mode give one physical quartic weight. Every observation uses the same
family of selected global fields. The remaining scalar inequalities pay
for finite sums of the original solver fees. -/
theorem quarticWeight_of_placedIntegerModes [Fintype «ι»] [T2Space M] {N : ℕ}
    (A : BufferedScalarAtlas «ι» n M) (window : «ι» → Set M) (closed : ∀ i, IsClosed (window i))
    (inside : ∀ i, window i ⊆ (A.chart i).source) (c : «ι» → X) (s : {a : ℝ // 0 < a})
    (hs : (s : ℝ) ≤ 1) (Fbar : M → Y) (hF : ContMDiff IM IY ∞ Fbar) (μ δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ)
    (source : Fin N → «ι») (Ω Z K : Fin N → Set X) (wavelength : Fin N → ℝ) (grade : Fin N → ℕ)
    (carrier : Fin N → X → ℂ) (principal : Fin N → X → X → X → ℂ) (value velocity err : Fin N → ℝ)
    (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ)
    (openΩ : ∀ j, IsOpen (Ω j)) (compact : ∀ j, IsCompact (K j))
    (sampleK : ∀ j, K j ⊆ Z j) (sample : ∀ j, Z j ⊆ Ω j)
    (inChart : ∀ j, Ω j ⊆ (A.nativeCharts c s (source j)).target)
    (inWindow : ∀ j, (A.nativeCharts c s (source j)).symm '' K j ⊆ window (source j))
    (order : ∀ j, m+2 ≤ grade j) (hvalue : ∀ j, 0 ≤ value j) (herr : ∀ j, 0 ≤ err j)
    (exterior : ∀ j y, y ∈ Ω j → y ∉ K j → ∀ a b, principal j a b y = 0)
    (i : Fin 4) (H : TensorSection (I := IM) (M := M)) (P : QuarticMeanField n M)
    (t h velocityPrice comparisonPrice : ℝ) :
    let chart := A.nativeCharts c s
    let G := (s : ℝ)⁻¹ • Fbar
    let σ := (s : ℝ)*μ
    let T := A.integerPacketTransitionCost window closed inside m
    let D := integerPacketComponentData chart source Ω K wavelength grade carrier principal
      value velocity err T δ m meanValue meanError
    «D».MeanReady chart (A.observationSet c s) H G μ δ m P →
    (∀ j, ∃ (CR CI : X → X) (UR UI : X → Y),
      Nonempty (PlacedIntegerMode G (chart (source j)) (Ω j) (Z j) (K j) μ (wavelength j) (grade j)
        (value j) (velocity j) (err j) (carrier j) (principal j) (integerPacketLC G (chart (source j)) CR CI) UR UI)) →
    (∀ b, ∀ z ∈ A.observationSet c s b, |t|^(i.val+1) * («D».meanValue b z + ∑ j, «D».packetValue b z j) ≤
      velocityPrice * (h ^ (((i.val : ℝ)+1)/2-1/40) * δ ^ (-3*(i.val : ℝ)/2))) →
    (∀ b, ∀ z ∈ A.observationSet c s b, ∀ k ≤ m,
      |t|^(i.val+1) * («D».meanError b z k + ∑ j, «D».packetError b z k j) ≤ comparisonPrice * h^(2+1/8 : ℝ)) →
    ∃ V : Fin N → QuarticModeField n M,
      (∀ j, ∃ (CR CI : X → X) (UR UI : X → Y),
        ∃ packet : PlacedIntegerMode G (chart (source j)) (Ω j) (Z j) (K j) μ (wavelength j) (grade j)
          (value j) (velocity j) (err j) (carrier j) (principal j) (integerPacketLC G (chart (source j)) CR CI) UR UI,
          packet.mode = V j) ∧
      ∀ b, ∀ z ∈ A.observationSet c s b,
        Nonempty (QuarticWeightPrices i H (QuarticWeight.fromComponents wavelength P V) Fbar (chart b) z m
          t σ h δ velocityPrice comparisonPrice) := by
  classical
  intro chart G σ T «D» mean solve moveCost errorCost
  choose CR CI UR UI packets using solve
  let packet (j : Fin N) := (packets j).some
  let V (j : Fin N) := (packet j).mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» chart (A.observationSet c s)
    H s Fbar hF μ δ m P mean
  have ready (j : Fin N) : «D».ModeReady chart (A.observationSet c s) Fbar σ δ m j (V j) :=
    (physicalIntegerMode_ready A window closed inside c s hs Fbar hF μ δ hδ hδ1 m source Ω K wavelength
      grade carrier principal value velocity err meanValue meanError j (Z j) (CR j) (CI j) (UR j) (UI j)
      (openΩ j) (compact j) (sampleK j) (sample j) (inChart j) (inWindow j) (order j) (hvalue j) (herr j)
      (exterior j) (packet j)).1
  refine ⟨V,fun j ↦ ⟨CR j,CI j,UR j,UI j,packet j,rfl⟩,?_⟩
  intro b z hz
  refine ⟨⟨«D».meanValue b z,«D».packetValue b z,fun k ↦ «D».meanError b z k + ∑ j, «D».packetError b z k j,
    (physicalMean b z hz).1,fun j ↦ (ready j b z hz).1,moveCost b z hz,errorCost b z hz,?_⟩⟩
  intro k hk a d
  exact ⟨quarticWeightSlot_of_componentGerms «D» b H Fbar (chart b) σ δ a d z k P V
    ((physicalMean b z hz).2 k hk a d).some (fun j ↦ ((ready j b z hz).2 k hk a d).some)⟩

end CriticalEmbedding.Convergence
end
