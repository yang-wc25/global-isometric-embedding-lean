import CriticalEmbedding.Feedback.ActualTerminalPlacement
import CriticalEmbedding.Feedback.ActualPrimaryIterated
import CriticalEmbedding.Feedback.FineAssembly

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Metric MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Endpoint.PrimaryGaussianTransport Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09 SignedPencils.P04
open NewBatch01 NewBatch06 Correction.IntegerCarriers
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology BigOperators TensorProduct
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option backward.isDefEq.respectTransparency false

variable {n depth : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Letter" => (ℕ⊕ℕ)
local notation "Site" => MixedPhysicalSite Letter L n M
local notation "Weight" => MixedPhysicalWeight Letter n M
local notation "Stress₀" => StressCoordinateModel n

private theorem terminal_row_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set X} (op : IsOpen U) (mask : X → ℝ) (sub : tsupport mask ⊆ U)
    (f : X → V) (smooth : ContDiffOn ℝ ∞ f U) (vanish : ∀ z, mask z = 0 → f z = 0) :
    ContDiff ℝ ∞ f := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hit : z ∈ U
  · exact smooth.contDiffAt (op.mem_nhds hit)
  have off : z ∉ tsupport mask := fun hz => hit (sub hz)
  have zero : f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with w hw
    exact vanish w hw
  exact contDiffAt_const.congr_of_eventuallyEq zero

private theorem terminal_carrier_smooth (site : Site) (o : L) {count : ℕ}
    (src : Fin count → FixedGaussianMaterial site) (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin count) {Ω : Set X} (inside : Ω ⊆ (site.chart o).target) :
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let key := (Sum.inl slot.val : Letter)
    let label := Finsupp.single key (2:ℤ)
    ContDiffOn ℝ ∞ (materialIntegerPhase label (actual.phase o) (actual.wavelength o)) Ω := by
  intro actual key label
  have he : site.chart o ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have smooth : ContDiffOn ℝ ∞ (actual.phase o key) Ω := by
    intro z hz
    change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister src other (.inl slot.val) ∘
      ((site.chart o).symm : X → M)) Ω z
    simp only [chargedPhaseRegister,dif_pos slot.isLt]
    exact ((((src slot).extension.smooth _).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas he (inside hz))).contDiffAt).contDiffWithinAt
  have angle : materialIntegerPhase label (actual.phase o) (actual.wavelength o) =
      fun z => Complex.exp (Complex.I*((((2:ℤ):ℝ)*actual.phase o key z /
        actual.wavelength o key : ℝ) : ℂ)) := by
    funext z
    have value := congrFun (integer_carrier_product_eq_exp label (actual.phase o)
      (actual.wavelength o)) z
    simpa [materialIntegerPhase,label,Finsupp.prod] using value
  rw [angle]
  exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((contDiffOn_const.mul smooth).div_const _))).cexp

/-- Read the actual forced receipt, gate family and recursion together.
The default charge is computed directly on this path's final source.
The same fields also accept any improved terminal jet, including the
basis price of the last purchased edge, without a second choice of path. -/
theorem registered_actual_terminal_path
    (site : Site) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart Stress₀ (criticalDim n-n) site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (mat : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask θ : M → ℝ) (anchor : M) (rate : ForcingSeedRate)
    (J J₁ N J₀ : ℕ) {B I t : ℝ} {ord : ℕ} (w : Pos) (fit : (w:ℝ) ≤ 2*t)
    (scale : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (metricEq : N₁.metric = fun _ => registeredStressCoordinateMetric n)
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B I)
    (grade : J+1 ≤ ord)
    {A₀ x : ℝ} {c : X} (moment : RegisteredActualSlotMomentBound site par A₀ x c
      (site.chart o anchor))
    (band : Real.sqrt (site.amplitude^x) ≤ Real.sqrt (site.amplitude^blockExponent stage))
    {owner : X} {space : ℝ} {V₀ : Set M}
    (home : c ∈ closedBall owner space) (buffer : closedBall owner space ⊆ P.window)
    (projection : RegisteredActualProjectionWindow site par w o owner space P.window V₀ mask anchor)
    (rowsPaid : RegisteredActualDoubleRowPrices site (chargedPhaseRegister mat other) wave W par
      J₁ N slot o mask anchor rate)
    (floor cap ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap)
    (gaussian : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (j : Fin P.count) (center : c ∈ P.window) (mark : body (P.sheet j) (P.arity j))
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (gate : ℕ → X → ℝ)
    (order : Fin (depth+1) → ℕ) {D₀ ρ : ℝ}
    (family : RegisteredActualNestedGateFamily site par N (depth+1) o mask θ anchor c D₀ ρ gate)
    {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {p : ℕ} :
    let h := site.amplitude
    let d : Pos := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    let chart := site.chart o
    let Ω := P.window ∩ chart.target
    let G := site.reference ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n-n))
    let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
    let χ := chart.target.indicator (θ ∘ (chart.symm : X → M))
    let actual := site.withMaterialPhases (chargedPhaseRegister mat other) wave
    let ka := W.carriers (actual.phase o) (actual.wavelength o)
    let label := Finsupp.single (Sum.inl slot.val : Letter) (2:ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    let carrier := materialIntegerPhase label (actual.phase o) (actual.wavelength o)
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • mark.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let solver := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun z => ξ (z-c)) (fun _ : Unit => (d:ℝ)^2)
    let mesh := Real.sqrt (h^blockExponent stage)
    let cmp := (original_charged_chart_displacement_near site.atlas
      ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose
    let r := cmp*((2*((n:ℝ)+1))*mesh)
    let U₀ := ball (chart anchor) (2*r)
    let factor := 4*((n:ℝ)+1)*(1+A₀*(A₀*2+2))
    let H := 1+(4*cmp+2*A₀*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    let C := registeredActualProjectionPrice n (J+1) B I
    let T := registeredTerminalTestPrice n Stress₀ J C
    let cut := min (fixedSourceThreshold (C*H*(128/33)) (blockExponent stage/640-par.β) (1/2))
      (fixedSourceThreshold (1*1*(128/33)) (blockExponent stage/640-par.β) (1/2))
    let price := registeredTerminalStrainPrice J (registeredFinePhasePrice J cap) T
    let basis := (P.registered_visit_basis c center).toBasis
    let ids := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=Stress₀) (qFrame:=criticalDim n-n)).choose
    let fee := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=Stress₀) (qFrame:=criticalDim n-n) floor cap lower upper).choose
    PhysicalSourceRowGeometry N₁.stress site.σ G N₁.frame str Ω Z ℓ Δ p cG G₀ R₀ R_B F₀ E₀ →
    EqOn carrier solver (tsupport χ) →
    RegisteredActualForcedKernelReceipt site par o P W mat other wave slot mask anchor
      rate J₁ N J₀ B I c d 1 floor cap ε lower upper j center mark χ seed →
    P.RegisteredActualSeedRecursion j c center mark basis ε ids fee gate (chart anchor) (2*r)
      order d seed carrier →
    0 < cut ∧ 0 ≤ price ∧ (h ≤ cut →
    ∃ (src : Fin (depth+1+1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
      (A B₁ : Fin (depth+1) → SchwartzMap X ℂ)
      (a b : Fin (depth+1) → SchwartzMap X (StrongDual ℝ X))
      (U V : Fin (depth+1) → M → Y),
    src 0 = seed ∧
    (∀ i : Fin (depth+1), P.RegisteredActualSeedStep j c center mark basis ε ids fee (gate i.val)
      (chart anchor) (2*r) (order i) d (src i.castSucc) (src i.succ) (A i) (B₁ i) (a i) (b i)) ∧
    let cov := fun i => ordinaryReturnCovectors c d β carrier (A i) (B₁ i) (a i) (b i)
    let first := fun (F : X → StrongDual ℝ Stress₀) (i : Fin (depth+1)) => if i = 0 then F else 0
    (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) ∧ (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V i)) ∧
    (∀ i, tsupport (U i) ⊆ chart.symm '' tsupport (gate i.val)) ∧
    (∀ i, tsupport (V i) ⊆ chart.symm '' tsupport (gate i.val)) ∧
    (∀ i : Fin (depth+1), RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str chart Ω
      (gate i.val) (cov i) carrier (first rows.1 i) (first rows.2 i) (U i) (V i)) ∧
    tsupport (∑ i, U i) ⊆ chart.symm '' tsupport (gate depth) ∧
    tsupport (∑ i, V i) ⊆ chart.symm '' tsupport (gate depth) ∧
    ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i, U i) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i, V i) ∧
    let dst := src (Fin.last (depth+1))
    let ur := linearStrain (I:=IM) site.σ site.reference (∑ i, U i)
    let vr := linearStrain (I:=IM) site.σ site.reference (∑ i, V i)
    let receipt := fun E : ℝ => ∀ u v : X,
      let s := N₁.stress.symm (symmetricSquareProduct X u v)
      ForcingJet J δ U₀ U₀ (fun z =>
        (quarticPacketComponent chart u v ur z : ℂ) + Complex.I*(quarticPacketComponent chart u v vr z : ℂ)
          - carrier z*((rows.1 z s : ℂ)+Complex.I*(rows.2 z s : ℂ))) (price*E*‖s‖)
    receipt (∑ k ∈ Finset.range (J+1), SchwartzMap.seminorm ℝ 0 k dst) ∧
    ∀ (m : ℕ), J ≤ m → ∀ E : ℝ,
      ForcingJet m d univ univ (fun z => dst ((d:ℝ)⁻¹ • (z-c))) E → receipt E) := by
  intro h d δ chart Ω G str source χ actual ka label rows carrier field addr ξ β solver mesh cmp r
    U₀ factor H C T cut price basis ids fee geo same forced path
  obtain ⟨nonneg,positive,pay⟩ := registered_actual_terminal_strain site par o P metricEq paid
    J grade w fit scale moment band home buffer (registeredFinePhasePrice J cap)
    (registered_fine_phase_price_nonneg J cap)
  refine ⟨positive,nonneg,?_⟩
  intro entered
  obtain ⟨_,_,_,_,_,_,foot,interior,cell,inside,_⟩ := projection
  obtain ⟨compact,under,sub,reg,_,flat,_,nested,_⟩ := family
  obtain ⟨src,A,B₁,a,b,start,kept,links,_⟩ := path
  have he : chart ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have metric (z : X) (_hz : z ∈ Ω) : N₁.metric z = N₁.metric c := by rw [metricEq]
  have osc : ContDiffOn ℝ ∞ carrier Ω :=
    terminal_carrier_smooth site o mat other wave slot (Ω:=Ω) inter_subset_right
  have localRows := rowsPaid 0 (Nat.zero_le _) (Nat.zero_le _) N₁.stress
  have realPart : ContDiffOn ℝ ∞ rows.1 Ω :=
    (terminal_row_smooth isOpen_ball source (foot.trans interior) rows.1 localRows.2.1.smooth
      (fun z hz => by simp [rows,quarticFoldedSourceRows,hz])).contDiffOn
  have imagPart : ContDiffOn ℝ ∞ rows.2 Ω :=
    (terminal_row_smooth isOpen_ball source (foot.trans interior) rows.2 localRows.2.2.smooth
      (fun z hz => by simp [rows,quarticFoldedSourceRows,hz])).contDiffOn
  have off (z : X) (_hz : z ∈ Ω) (out : z ∉ tsupport (gate 0)) : rows.1 z = 0 ∧ rows.2 z = 0 := by
    have inactive : z ∉ tsupport source := fun hit => out (subset_tsupport (gate 0) (show gate 0 z ≠ 0 from
      (flat 0 z hit).eq_of_nhds.trans_ne one_ne_zero))
    simp [rows,quarticFoldedSourceRows,image_eq_zero_of_notMem_tsupport inactive]
  obtain ⟨U,V,su,sv,ku,kv,rep,supportU,supportV,smoothU,smoothV,read⟩ :=
    P.registered_actual_terminal_placement c center d β he site.smooth nz gate reg compact
      (fun i => (sub i).trans inside) (fun i hi z hz => (nested i hi z hz).eq_of_nhds)
      src A B₁ a b carrier rows.1 rows.2 metric geo osc realPart imagPart off
      (fun y q => by rw [start]; exact forced.1 y q) (fun i => (links i).2)
  refine ⟨src,A,B₁,a,b,U,V,start,fun i => (links i).1,?_⟩
  intro cov first
  refine ⟨su,sv,ku,kv,rep,supportU,supportV,smoothU,smoothV,?_⟩
  intro dst ur vr receipt
  have freq : ‖ξ‖ ≤ cap := by
    have tuple := (gaussian c center j P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩ mark 1).2
    simp only [MaterialHaarRoom.sheetPolynomial,one_smul,Prod.norm_def] at tuple
    exact (le_max_left _ _).trans tuple
  have phase : ForcingJet J δ U₀ U₀ solver (registeredFinePhasePrice J cap) :=
    registered_lower_jet (registered_fine_phase_jet J c d ξ freq U₀ U₀)
  have improved (m : ℕ) (le : J ≤ m) (E : ℝ)
      (last : ForcingJet m d univ univ (fun z => dst ((d:ℝ)⁻¹ • (z-c))) E) : receipt E := by
    intro u v s
    refine pay cell entered m le (dst : X → (N₁.row c).ker →L[ℝ] ℂ) E carrier solver
      (gate (depth+1)) (kept (Fin.last (depth+1))) (fun _ hz => same (under _ hz)) last phase
      s _ ?_
    intro z hz q equal
    exact read z (inside hz) u v q equal
  exact ⟨improved J le_rfl _ (registered_schwartz_slot_jet J univ c d dst),improved⟩

#print axioms registered_actual_terminal_path

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
