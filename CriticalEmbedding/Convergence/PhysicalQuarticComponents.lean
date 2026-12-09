import CriticalEmbedding.Convergence.PhysicalQuarticWeights

/-! Assemble a single quartic weight from one mean solve and a finite
collection of independent nonzero-mode solves. Their common chart
neighbourhood is obtained after the actual fields have been selected. -/

noncomputable section
open Manifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

structure QuarticMeanField (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] where
  field : M → E (criticalDim n)
  smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ field

structure QuarticModeField (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] where
  realField : M → E (criticalDim n)
  imagField : M → E (criticalDim n)
  realSmooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ realField

def QuarticWeight.fromComponents {N : ℕ} (wavelength : Fin N → ℝ)
    (P : QuarticMeanField n M) (V : Fin N → QuarticModeField n M) : QuarticWeight n M :=
  ⟨N, P.field, fun j ↦ (V j).realField, fun j ↦ (V j).imagField, P.smooth,
    fun j ↦ (V j).realSmooth, wavelength⟩

/-- Fixed principal symbols and per-component fees. Transport belongs to
the output of each mode solve and may depend on its actual envelope. -/
structure QuarticComponentData (n : ℕ) («ι» : Type*) (N : ℕ) where
  wavelength : Fin N → ℝ
  carrier : «ι» → Fin N → E n → ℂ
  principal : «ι» → Fin N → E n → E n → E n → ℂ
  meanValue : «ι» → E n → ℝ
  packetValue : «ι» → E n → Fin N → ℝ
  meanError : «ι» → E n → ℕ → ℝ
  packetError : «ι» → E n → ℕ → Fin N → ℝ

/-- The jet estimate of one scalar on its own local window. -/
structure QuarticComponentJet (f : X → ℝ) (z : X) (k : ℕ) (δ fee : ℝ) where
  window : Set X
  isOpen : IsOpen window
  mem : z ∈ window
  reg : ContDiffWithinAt ℝ k f window z
  bound : δ^k * ‖iteratedFDerivWithin ℝ k f window z‖ ≤ fee

theorem QuarticComponentJet.restrict_bound {f : X → ℝ} {z : X} {k : ℕ} {δ fee : ℝ}
    (p : QuarticComponentJet f z k δ fee) {O : Set X} (hO : IsOpen O) (hz : z ∈ O) :
    δ^k * ‖iteratedFDerivWithin ℝ k f O z‖ ≤ fee := by
  rw [iteratedFDerivWithin_of_isOpen k hO hz, ← iteratedFDerivWithin_of_isOpen k p.isOpen p.mem]
  exact p.bound

variable {N : ℕ}
structure QuarticModeGerm (V : QuarticModeField n M) (F : M → Y)
    (e : OpenPartialHomeomorph M X) (a d z : X) (k : ℕ) (σ δ wavelength fee : ℝ)
    (carrier principal : X → ℂ) where
  transport : X → ℂ
  jet : QuarticComponentJet (fun y ↦ wavelength * (carrier y * transport y).re) z k δ fee
  nonzero : ∀ y ∈ jet.window, carrier y ≠ 0
  demodulated : ∀ y ∈ jet.window,
    let γ := fun (P : M → Y) (t : ℝ) ↦ quarticPacketComponent e a d
      (inducedMetric (I := IM) (fun x ↦ F x + t • P x)) y
    (carrier y)⁻¹ * (Complex.ofReal (deriv (γ V.realField : ℝ → ℝ) (0 : ℝ)) +
      Complex.I * Complex.ofReal (deriv (γ V.imagField : ℝ → ℝ) (0 : ℝ))) =
      (σ : ℂ) * (principal y + (wavelength : ℂ) * transport y)

/-- The error of the continuous mean and principal-symbol sum uses the
actual forcing fixed by the lower quartic weights. -/
def QuarticComponentData.MeanReady («D» : QuarticComponentData n «ι» N)
    (chart : «ι» → OpenPartialHomeomorph M X) (observe : «ι» → Set X)
    (H : Tensor) (F : M → Y) (σ δ : ℝ) (m : ℕ) (P : QuarticMeanField n M) : Prop :=
  ∀ b, ∀ z ∈ observe b, NativePacketBound (chart b) z (m+2) δ P.field («D».meanValue b z) ∧
    ∀ k ≤ m, ∀ a d, Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (chart b) a d H y -
      quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F P.field) y -
      ∑ j, («D».carrier b j y * «D».principal b j a d y).re) z k δ («D».meanError b z k * (‖a‖*‖d‖)))

def QuarticComponentData.ModeReady («D» : QuarticComponentData n «ι» N)
    (chart : «ι» → OpenPartialHomeomorph M X) (observe : «ι» → Set X)
    (F : M → Y) (σ δ : ℝ) (m : ℕ) (j : Fin N) (V : QuarticModeField n M) : Prop :=
  ∀ b, ∀ z ∈ observe b, NativePacketBound (chart b) z (m+2) δ V.realField («D».packetValue b z j) ∧
    ∀ k ≤ m, ∀ a d, Nonempty (QuarticModeGerm V F (chart b) a d z k σ δ («D».wavelength j)
      («D».packetError b z k j * (‖a‖*‖d‖)) («D».carrier b j) («D».principal b j a d))

/-- The finite intersection aligns the slots of separately constructed
global fields. In a weight with no nonzero modes the mean's window alone
contributes. -/
def quarticWeightSlot_of_componentGerms («D» : QuarticComponentData n «ι» N) (b : «ι»)
    (H : Tensor) (F : M → Y) (e : OpenPartialHomeomorph M X) (σ δ : ℝ) (a d z : X) (k : ℕ)
    (P : QuarticMeanField n M) (V : Fin N → QuarticModeField n M)
    (mean : QuarticComponentJet (fun y ↦ quarticPacketComponent e a d H y -
      quarticPacketComponent e a d (linearStrain (I := IM) σ F P.field) y -
      ∑ j, («D».carrier b j y * «D».principal b j a d y).re) z k δ («D».meanError b z k * (‖a‖*‖d‖)))
    (modes : ∀ j, QuarticModeGerm (V j) F e a d z k σ δ («D».wavelength j)
      («D».packetError b z k j * (‖a‖*‖d‖)) («D».carrier b j) («D».principal b j a d)) :
    QuarticWeightSlot (QuarticWeight.fromComponents «D».wavelength P V) H F σ δ e a d z k
      («D».meanError b z k + ∑ j, «D».packetError b z k j) := by
  let O := mean.window ∩ ⋂ j, (modes j).jet.window
  have ho : IsOpen O := mean.isOpen.inter (isOpen_iInter_of_finite fun j ↦ (modes j).jet.isOpen)
  have hz : z ∈ O := ⟨mean.mem, mem_iInter.mpr fun j ↦ (modes j).jet.mem⟩
  have left : O ⊆ mean.window := fun _ hy ↦ hy.1
  have right (j : Fin N) : O ⊆ (modes j).jet.window := fun _ hy ↦ mem_iInter.mp hy.2 j
  refine ⟨O, ho, hz, «D».carrier b, fun j ↦ «D».principal b j a d, fun j ↦ (modes j).transport,
    fun j y hy ↦ (modes j).nonzero y (right j hy),
    fun y hy j ↦ (modes j).demodulated y (right j hy),
    «D».meanError b z k * (‖a‖*‖d‖), fun j ↦ «D».packetError b z k j * (‖a‖*‖d‖),
    mean.reg.mono left, fun j ↦ (modes j).jet.reg.mono (right j), mean.restrict_bound ho hz,
    fun j ↦ (modes j).jet.restrict_bound ho hz, ?_⟩
  change «D».meanError b z k * (‖a‖ * ‖d‖) +
      (∑ j : Fin N, «D».packetError b z k j * (‖a‖ * ‖d‖)) ≤
    («D».meanError b z k + ∑ j : Fin N, «D».packetError b z k j) * (‖a‖ * ‖d‖)
  exact le_of_eq (by rw [add_mul, Finset.sum_mul])

/-- The output set retains the chosen mean and modes by their original
global positions even when a later weight uses their precise supports. -/
def quarticComponentOutputs (wavelength : Fin N → ℝ) (means : Set (QuarticMeanField n M))
    (modes : QuarticMeanField n M → (j : Fin N) → Set (QuarticModeField n M)) :
    Set (QuarticWeight n M) :=
  {W | ∃ P ∈ means, ∃ V : Fin N → QuarticModeField n M, (∀ j, V j ∈ modes P j) ∧
    W = QuarticWeight.fromComponents wavelength P V}

/-- One weight source with a mean producer and one existence statement per
prescribed nonzero mode. The two numerical books are finite sums of their
individual fees. No input here asks for the assembled field. -/
def QuarticComponentSolve (chart : «ι» → OpenPartialHomeomorph M X) (observe : «ι» → Set X)
    (i : Fin 4) (H : Tensor) (F : M → Y) (m : ℕ) (t σ h v K L : ℝ)
    (out : Set (QuarticWeight n M)) : Prop :=
  ∃ (N : ℕ) («D» : QuarticComponentData n «ι» N) (means : Set (QuarticMeanField n M))
      (modes : QuarticMeanField n M → (j : Fin N) → Set (QuarticModeField n M)),
    quarticComponentOutputs «D».wavelength means modes ⊆ out ∧
    (∀ b, ∀ z ∈ observe b, |t|^(i.val+1) * («D».meanValue b z + ∑ j, «D».packetValue b z j) ≤
      K * (h ^ (((i.val : ℝ)+1)/2-1/40) * v ^ (-3*(i.val : ℝ)/2))) ∧
    (∀ b, ∀ z ∈ observe b, ∀ k ≤ m, |t|^(i.val+1) * («D».meanError b z k + ∑ j, «D».packetError b z k j) ≤
      L * h ^ (2 + 1 / 8 : ℝ)) ∧
    (∃ P ∈ means, «D».MeanReady chart observe H F σ v m P) ∧
    (∀ P ∈ means, «D».MeanReady chart observe H F σ v m P →
      ∀ j, ∃ V ∈ modes P j, «D».ModeReady chart observe F σ v m j V)

theorem QuarticComponentSolve.exists_weight {chart : «ι» → OpenPartialHomeomorph M X} {observe : «ι» → Set X}
    {i : Fin 4} {H : Tensor} {F : M → Y} {m : ℕ} {t σ h v K L : ℝ} {out : Set (QuarticWeight n M)}
    (raw : QuarticComponentSolve chart observe i H F m t σ h v K L out) :
    ∃ W ∈ out, ∀ b, ∀ z ∈ observe b, Nonempty (QuarticWeightPrices i H W F (chart b) z m t σ h v K L) := by
  classical
  obtain ⟨N, «D», means, modes, output, degree, error, ⟨P, hP, mean⟩, solve⟩ := raw
  choose V selected modal using solve P hP mean
  refine ⟨QuarticWeight.fromComponents «D».wavelength P V, output ⟨P, hP, V, selected, rfl⟩, ?_⟩
  intro b z hz
  refine ⟨⟨«D».meanValue b z, «D».packetValue b z, fun k ↦ «D».meanError b z k + ∑ j, «D».packetError b z k j,
    (mean b z hz).1, fun j ↦ (modal j b z hz).1, degree b z hz, error b z hz, ?_⟩⟩
  intro k hk a d
  exact ⟨quarticWeightSlot_of_componentGerms «D» b H F (chart b) σ v a d z k P V
    ((mean b z hz).2 k hk a d).some (fun j ↦ ((modal j b z hz).2 k hk a d).some)⟩

variable [Fintype «ι»]
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- At each weight the analytic source produces the mean and each
nonzero mode separately. The lower weights' installed fields and bounds
are available before choosing the next count, forcing symbols and fees. -/
def PhysicalQuarticComponentSolves
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (σ : ℝ) (r : ℕ) (β : ℝ) (p : State)
    (K L : Fin 4 → ℝ≥0) (selected : QuarticWeightSelections (QuarticWeight n M)) : Prop :=
  let v := p.amplitude ^ (blockExponent r + 2 * β)
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let d : SymmetricTensorSection (I := IM) (M := M) := originalTransferDemand (n := n) (M := M) g
    (installedPosition (n := n) (M := M) Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
    atlas.part atlas.chart atlas.cutoff p.position d
  let m := (b (r+1)).grade
  let t := Real.sqrt p.amplitude
  let F := installedPosition Fstar pair.1 σ
  let solve := fun (i : Fin 4) (H : Tensor) (out : Set (QuarticWeight n M)) ↦
    QuarticComponentSolve atlas.chart (A.observationSet c s) i H F m t σ p.amplitude v (K i) (L i) out
  let good := fun (i : Fin 4) (H : Tensor) (W : QuarticWeight n M) ↦
    ∀ a, ∀ z ∈ A.observationSet c s a, Nonempty (QuarticWeightPrices i H W F (atlas.chart a) z m t σ
      p.amplitude v (K i) (L i))
  solve 0 0 selected.primary ∧
    (∀ P ∈ selected.primary, good 0 0 P → solve 1 (quarticSecondForcing pair.2 P) (selected.second P)) ∧
    (∀ P ∈ selected.primary, ∀ Q ∈ selected.second P,
      good 0 0 P → good 1 (quarticSecondForcing pair.2 P) Q →
        solve 2 (quarticThirdForcing P Q) (selected.third P Q)) ∧
    (∀ P ∈ selected.primary, ∀ Q ∈ selected.second P, ∀ R ∈ selected.third P Q,
      good 0 0 P → good 1 (quarticSecondForcing pair.2 P) Q → good 2 (quarticThirdForcing P Q) R →
        solve 3 (quarticFourthForcing P Q R) univ)

theorem physicalIndividualQuarticSolves_of_components
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (σ : ℝ) (r : ℕ) (β : ℝ) (p : State)
    (K L : Fin 4 → ℝ≥0) {selected : QuarticWeightSelections (QuarticWeight n M)}
    (raw : PhysicalQuarticComponentSolves A c s hs b g Fstar σ r β p K L selected) :
    PhysicalIndividualQuarticSolves A c s hs b g Fstar σ r β p K L selected := by
  obtain ⟨first, second, third, fourth⟩ := raw
  refine ⟨QuarticComponentSolve.exists_weight first,
    fun P p' hp ↦ QuarticComponentSolve.exists_weight (second P p' hp),
    fun P p' Q q' hp hq ↦ QuarticComponentSolve.exists_weight (third P p' Q q' hp hq), ?_⟩
  intro P p' Q q' R r' hp hq hr
  obtain ⟨W, _, hW⟩ := QuarticComponentSolve.exists_weight (fourth P p' Q q' R r' hp hq hr)
  exact ⟨W, hW⟩

theorem physicalQuarticPacketSolve_of_components
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (σ : ℝ) (r : ℕ) (β : ℝ) (p : State)
    (K L : Fin 4 → ℝ≥0) (hv : quarticBlockVelocityPrice K ≤ (b r).velocityPrice)
    (hc : quarticBlockComparisonPrice (b (r+1)).grade K L ≤ (b r).comparisonPrice)
    {selected : QuarticWeightSelections (QuarticWeight n M)}
    (raw : PhysicalQuarticComponentSolves A c s hs b g Fstar σ r β p K L selected) :
    PhysicalQuarticPacketSolve A c s hs b g Fstar σ r β p :=
  physicalQuarticPacketSolve_of_individualWeights A c s hs b g Fstar σ r β p K L hv hc
    (physicalIndividualQuarticSolves_of_components A c s hs b g Fstar σ r β p K L raw)

#print axioms QuarticComponentSolve.exists_weight
#print axioms physicalIndividualQuarticSolves_of_components
#print axioms physicalQuarticPacketSolve_of_components

/-- Outside the actual displacement support the entire induced-metric path
is constant. The proof uses equality on a manifold neighbourhood before
taking the spatial derivative of the position. -/
theorem quarticMetricPath_off_support (F U : M → Y) (x : M) (hx : x ∉ tsupport U)
    (v w : TangentSpace IM x) :
    deriv (fun t : ℝ ↦ inducedMetric (I := IM) (fun y ↦ F y + t • U y) x v w) 0 = 0 := by
  have zero : U =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have same (t : ℝ) : (fun y ↦ F y + t • U y) =ᶠ[𝓝 x] F := by
    filter_upwards [zero] with y hy
    change U y = 0 at hy
    simp [hy]
  have tangent (t : ℝ) : actualVelocity (I := IM) (fun y ↦ F y + t • U y) x =
      actualVelocity (I := IM) F x := by
    apply ContinuousLinearMap.ext
    intro u
    exact DFunLike.congr_fun ((same t).mfderiv_eq (I := IM) (I' := IY)) u
  have fixed : (fun t : ℝ ↦ inducedMetric (I := IM) (fun y ↦ F y + t • U y) x v w) =
      fun _ ↦ inducedMetric (I := IM) F x v w := by
    funext t
    change inner ℝ (actualVelocity (I := IM) _ x v) (actualVelocity (I := IM) _ x w) =
      inner ℝ (actualVelocity (I := IM) F x v) (actualVelocity (I := IM) F x w)
    rw [tangent t]
  rw [fixed]
  simp

/-- All orders of the native velocity, as well as the position, vanish on
a chart at an observation outside the support of the very same field. -/
theorem nativePacketBound_off_support (U : M → Y) (e : OpenPartialHomeomorph M X)
    (z : X) (hz : z ∈ e.target) (hu : e.symm z ∉ tsupport U) (m : ℕ) (δ : ℝ) :
    NativePacketBound e z m δ U 0 := by
  let O := e.target ∩ (e.symm : X → M) ⁻¹' (tsupport U)ᶜ
  have hO : IsOpen O := e.isOpen_inter_preimage_symm (isClosed_tsupport U).isOpen_compl
  have mem : z ∈ O := ⟨hz, hu⟩
  have eq : EqOn (U ∘ (e.symm : X → M)) 0 O := fun _ hy ↦
    (notMem_tsupport_iff_eventuallyEq.mp hy.2).eq_of_nhds
  refine ⟨?_, ?_⟩
  · have h : U (e.symm z) = 0 := eq mem
    simp [h]
  · intro j _
    rw [iteratedFDerivWithin_of_isOpen (j+1) e.open_target hz,
      ← iteratedFDerivWithin_of_isOpen (j+1) hO mem,
      eq.iteratedFDerivWithin (𝕜 := ℝ) (j+1) mem, iteratedFDerivWithin_zero]
    simp

/-- The transport of an inactive packet is exactly zero. A unit phase may
be continued arbitrarily outside the carrier chart, since the prescribed
principal symbol vanishes there. -/
def QuarticModeGerm.off_body (V : QuarticModeField n M) (F : M → Y)
    (e : OpenPartialHomeomorph M X) (a d z : X) (k : ℕ) (σ δ wavelength fee : ℝ) (hfee : 0 ≤ fee)
    (carrier principal : X → ℂ) (body : Set M) (closed : IsClosed body)
    (hR : tsupport V.realField ⊆ body) (hI : tsupport V.imagField ⊆ body)
    (hz : z ∈ e.target) (outside : e.symm z ∉ body)
    (symbol : ∀ y ∈ e.target, e.symm y ∉ body → carrier y ≠ 0 ∧ principal y = 0) :
    QuarticModeGerm V F e a d z k σ δ wavelength fee carrier principal := by
  let O := e.target ∩ (e.symm : X → M) ⁻¹' bodyᶜ
  have hO : IsOpen O := e.isOpen_inter_preimage_symm closed.isOpen_compl
  have mem : z ∈ O := ⟨hz, outside⟩
  let jet : QuarticComponentJet (fun y ↦ wavelength * (carrier y * (0 : ℂ)).re) z k δ fee :=
    ⟨O, hO, mem, by simpa using (contDiffWithinAt_const : ContDiffWithinAt ℝ k (fun _ : X ↦ (0 : ℝ)) O z),
      by simpa using hfee⟩
  refine ⟨fun _ ↦ 0, jet, fun y hy ↦ (symbol y hy.1 hy.2).1, ?_⟩
  intro y hy γ
  have hzero (U : M → Y) (hsupp : tsupport U ⊆ body) : deriv (γ U) 0 = 0 :=
    quarticMetricPath_off_support F U (e.symm y) (fun h ↦ hy.2 (hsupp h))
      (inverseChartTangent e y a) (inverseChartTangent e y d)
  rw [hzero _ hR, hzero _ hI, (symbol y hy.1 hy.2).2]
  simp

/-- The nonzero-mode source only owes the equations and paid jets on its
own closed carrier body. Both ambient fields are the global compactly
supported extensions, and all observations off that body are filled by
the exact zero estimates. -/
theorem QuarticComponentData.modeReady_of_closed_body («D» : QuarticComponentData n «ι» N)
    (chart : «ι» → OpenPartialHomeomorph M X) (observe : «ι» → Set X)
    (hobs : ∀ a, observe a ⊆ (chart a).target) (F : M → Y) (σ δ : ℝ) (m : ℕ)
    (j : Fin N) (V : QuarticModeField n M) (body : Set M) (closed : IsClosed body)
    (hR : tsupport V.realField ⊆ body) (hI : tsupport V.imagField ⊆ body)
    (symbol : ∀ b y, y ∈ (chart b).target → (chart b).symm y ∉ body → «D».carrier b j y ≠ 0 ∧
      ∀ u w, «D».principal b j u w y = 0)
    (nonnegative : ∀ b, ∀ z ∈ observe b, 0 ≤ «D».packetValue b z j ∧ ∀ k ≤ m, 0 ≤ «D».packetError b z k j)
    (active : ∀ b, ∀ z ∈ observe b, (chart b).symm z ∈ body →
      NativePacketBound (chart b) z (m+2) δ V.realField («D».packetValue b z j) ∧
      ∀ k ≤ m, ∀ a d, Nonempty (QuarticModeGerm V F (chart b) a d z k σ δ («D».wavelength j)
        («D».packetError b z k j * (‖a‖*‖d‖)) («D».carrier b j) («D».principal b j a d))) :
    «D».ModeReady chart observe F σ δ m j V := by
  intro b z hz
  by_cases member : (chart b).symm z ∈ body
  · exact active b z hz member
  have zero := nativePacketBound_off_support V.realField (chart b) z (hobs b hz)
    (fun h ↦ member (hR h)) (m+2) δ
  have nonneg := nonnegative b z hz
  refine ⟨⟨zero.1.trans nonneg.1, fun k hk ↦ (zero.2 k hk).trans nonneg.1⟩, ?_⟩
  intro k hk a d
  exact ⟨QuarticModeGerm.off_body V F (chart b) a d z k σ δ («D».wavelength j) _
    (mul_nonneg (nonneg.2 k hk) (mul_nonneg (norm_nonneg a) (norm_nonneg d)))
    («D».carrier b j) («D».principal b j a d) body closed hR hI (hobs b hz) member
    (fun y hy hbody ↦ ⟨(symbol b y hy hbody).1, (symbol b y hy hbody).2 a d⟩)⟩

#print axioms quarticMetricPath_off_support
#print axioms nativePacketBound_off_support
#print axioms QuarticComponentData.modeReady_of_closed_body

end CriticalEmbedding.Convergence
end
