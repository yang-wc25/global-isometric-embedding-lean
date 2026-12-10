import CriticalEmbedding.Endpoint.CompleteFramePrices
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers
import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry

/-!
# Complete installed frames in the physical row geometry

The physical chart state acts on every initial axis at the same material
point. The adjoint reader, its unweighted frame, and the diagonal strength
therefore have separate estimates from one realization. The coefficient
of the row drift is an absolute first derivative on the observation set.
-/

noncomputable section
open Set Function Filter Metric Manifold IsManifold Module GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped BigOperators ContDiff Topology NNReal InnerProductSpace
namespace CriticalEmbedding.Convergence
open Endpoint Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open Installation.PolarGap Installation.FirstJetClass Installation.NativeAccelerationJets Installation.DonorGramJets
open Smoothing NewBatch09 Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1700000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n p q m k d J : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
local notation "X" => E n
local notation "Y" => E p
local notation "Q" => E q
local notation "Win" => Window Reg Lab Donor Copy n d p
local notation "Width" => FiniteInstallationFamily.Scale

private theorem completeFrame_jet_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O Z : Set X} (openO : IsOpen O) (seen : Z ⊆ O) {f g : X → V} {price : ℝ} {r : Width}
    (same : EqOn f g O) (paid : JetBudget J r O Z g price) : JetBudget J r O Z f price := by
  refine ⟨paid.1.congr (fun _ hx ↦ same hx),paid.2.1,?_⟩
  intro j hj y hy
  rw [((same.eventuallyEq_of_mem (openO.mem_nhds (seen hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact paid.2.2 j hj y hy

section Physical
variable {M Rest : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "IM" => 𝓘(ℝ,X)

/-- Identify every complete material column with the chart state, including
the complementary slots, and pull its purchased price into native units.
The only scalar cutoffs entering the diagonal are the ordinary ones. -/
theorem actualCompleteFrame_materials (w : Win) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))
    (data : Recipe M m k) (χ : Fin m → M → ℝ) (accel : M → Y) (F : M → Y)
    (seed : ∀ x, Q →ₗᵢ[ℝ] normalSpace (I := IM) F x)
    (physical : State M p) (carried : Carries (n := n) F physical) (localState : State X p)
    (e : OpenPartialHomeomorph M X) (U : Set X) (chart : physical.InChart localState e U)
    (r : Width) (small : (w.scale:ℝ) ≤ r) (mapped : MapsTo w.point w.domain U)
    (openO : IsOpen w.domain) (seen : w.observations ⊆ w.domain) (axisBill cutBill : ℝ≥0)
    (full : ∀ i : Fin q,
      let axis := fun z ↦ (seed (e.symm z) (EuclideanSpace.basisFun (Fin q) ℝ i) : Y)
      ContDiffOn ℝ ∞ (localState.read axis) U ∧ WeightedJetBound J r U (localState.read axis) axisBill)
    (cuts : ∀ i : Fin m, ContDiffOn ℝ ∞ (χ i ∘ e.symm) U ∧
      JetBudget J r U (w.point '' w.observations) (χ i ∘ e.symm) cutBill) :
    let axes := fun y ↦ recipeCarriedAxes F seed physical carried (e.symm (w.point y))
    let f := recipeTerminalFrame names data χ e.symm w.point axes accel
    TerminalOldOperatorMaterials J w.domain w.observations f (fun _ ↦ axisBill) (fun _ ↦ cutBill) := by
  intro axes f
  have affine : ContDiff ℝ ∞ w.point := contDiff_const.add (contDiff_id.const_smul (w.scale:ℝ))
  have placed (i : Fin q) :
      let v := fun z ↦ (seed (e.symm z) (EuclideanSpace.basisFun (Fin q) ℝ i) : Y)
      EqOn (fun y ↦ f.frame y (EuclideanSpace.single i (1:ℝ))) ((localState.read v) ∘ w.point) w.domain := by
    intro v y hy
    have basis : EuclideanSpace.single i (1:ℝ) = EuclideanSpace.basisFun (Fin q) ℝ i := by
      rw [EuclideanSpace.basisFun_apply]
    rw [basis]
    exact congrArg (fun G : Y →L[ℝ] Y ↦ G (v (w.point y))) (chart.operator_eq (mapped hy))
  have axis (i : Fin q) :
      ContDiffOn ℝ ∞ (fun y ↦ f.frame y (EuclideanSpace.single i 1)) w.domain ∧
      JetBudget J nativeScale w.domain w.observations (fun y ↦ f.frame y (EuclideanSpace.single i 1)) axisBill := by
    let v := fun z ↦ (seed (e.symm z) (EuclideanSpace.basisFun (Fin q) ℝ i) : Y)
    have paid : JetBudget J r U (w.point '' w.observations) (localState.read v) axisBill := by
      refine ⟨(full i).1.of_le (by simp),(full i).2.1,?_⟩
      rintro j hj _ ⟨x,hx,rfl⟩
      exact (full i).2.2 j hj _ (mapped (seen hx))
    exact ⟨((full i).1.comp affine.contDiffOn mapped).congr (placed i),
      completeFrame_jet_congr openO seen (placed i) (lastPhysicalBudget_native w U r small mapped _ _ paid)⟩
  have cut (i : Fin q) (hi : f.kind i = .ordinary) :
      ContDiffOn ℝ ∞ (f.cutoff i) w.domain ∧ JetBudget J nativeScale w.domain w.observations (f.cutoff i) cutBill := by
    rcases tag : names i with a | (u | t)
    · have eq : f.cutoff i = (χ a ∘ e.symm) ∘ w.point := by
        funext y
        simp [f,recipeTerminalFrame,tag]
      rw [eq]
      exact ⟨(cuts a).1.comp affine.contDiffOn mapped,lastPhysicalBudget_native w U r small mapped _ _ (cuts a).2⟩
    · simp [f,recipeTerminalFrame,recipeKind,tag] at hi
    · simp [f,recipeTerminalFrame,recipeKind,tag] at hi
  exact ⟨fun i ↦ (axis i).1,fun i ↦ (axis i).2,fun i hi ↦ (cut i hi).1,fun i hi ↦ (cut i hi).2⟩

/-- Purchase the physical prefix and the terminal polar in that order.
The pulse input and its local bank occur with their original amplitudes.
The normality and orthogonality premises of the polar are derived from
the global finite history in its genuine chart. -/
theorem exists_realizedCompleteFrame_budget (J : ℕ) (phase : Fin m → X → ℝ) (ψ : X → ℝ)
    (Ω : ℕ → Set X) (K : Fin m → Set X) (openO : ∀ j, IsOpen (Ω j)) (compact : ∀ i, IsCompact (K i))
    (inside : ∀ i, K i ⊆ Ω i.val) (nest : ∀ i, Ω (i.val+1) ⊆ K i) (phaseReg : ∀ i, ContDiffOn ℝ ∞ (phase i) (Ω 0))
    (Kp : Set X) (kp : IsCompact Kp) (endK : Kp ⊆ Ω m) (pulse : ContDiffOn ℝ ∞ ψ (Ω m))
    (B a R newBill : ℝ) (ha : 0<a) (hR : 0≤R) (hNew : 0≤newBill) (cutBill : ℝ≥0) (hist : ShapePrices) :
    ∃ Amax μCap F₀ E₀ Vr : ℝ, 0<Amax ∧ 0<μCap ∧ 0≤F₀ ∧ 0≤E₀ ∧ 0≤Vr ∧
    ∀ (w : Win) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (base : Recipe M m k) (χ : Fin m → M → ℝ)
      (F : M → Y) (seed : ∀ x, Q →ₗᵢ[ℝ] normalSpace (I := IM) F x) (weak : Fin k → M → Y)
      (e : OpenPartialHomeomorph M X), e ∈ IsManifold.maximalAtlas IM ∞ M → Ω m ⊆ e.target →
    let data := strengthRecipe base χ w.C
    let cols := recipeInitialColumns names F seed weak
    let localData := data.inChart e
    let localCols := cols.inChart e
    let startF := F ∘ (e.symm : X → M)
    let localAxis := fun (i : Fin q) (x : X) ↦ (seed (e.symm x) (EuclideanSpace.basisFun (Fin q) ℝ i) : Y)
    localData.phase = phase → localData.pulsePhase = ψ →
    ∀ (r₀ : Width) (r : Fin m → Width) (s : Width) (A e₀ : ℝ), (r₀:ℝ)≤1 → 0<A → A≤Amax →
      (∀ i,(r i:ℝ)≤previousWidth r₀ r i.val) → (s:ℝ)≤previousWidth r₀ r m →
      ∀ U : Set X, IsOpen U → U ⊆ Kp → MapsTo w.point w.domain U → (w.scale:ℝ)≤s →
    let L := A/(r₀:ℝ)
    let heights := fun i ↦ L*(r i:ℝ)
    let up := L*(s:ℝ)
    let prev := previousWidth r₀ r m
    let bank := fun (i : Fin k) x ↦ localData.weight i x • localCols.weak i x
    let states := realize (n:=n) data cols F r heights s up
    let pre := ordinaryPrefix (n:=n) localData localCols startF r heights m
    let post := realize (n:=n) localData localCols startF r heights s up (m+1)
    ∀ (valid : cols.Valid (n:=n) data F) (doors : ∀ i≤m, ProjectionDoor (n:=n) (states i).F (states (i+1)).F),
    (states m).InChart pre e (Ω m) → (states (m+1)).InChart post e U →
    (∀ x∈Ω m, MDifferentiableAt IM 𝓘(ℝ,Y) (states m).F (e.symm x)) →
    OrdinaryStart J localData localCols bank startF (Ω 0) r₀ L B a R e₀ →
    (∀ i, ContDiffOn ℝ ∞ (localAxis i) (Ω 0) ∧ WeightedJetBound (ordinaryGrade J m 0) r₀ (Ω 0) (localAxis i) (max R 2) ∧
      ∀ x∈Ω 0, localAxis i x∈firstJetNormal (fderiv ℝ startF x)) →
    (∀ i, ContDiffOn ℝ ∞ (localData.weight i) (Ω m) ∧ WeightedJetBound J prev U (localData.weight i) R) →
    ContDiffOn ℝ ∞ localData.pulseAmplitude (Ω m) → WeightedJetBound J prev U localData.pulseAmplitude R →
    ContDiffOn ℝ ∞ post.F U → WeightedJetBound J s U (fderiv ℝ post.F) newBill →
    (∀ x∈U, ‖fderiv ℝ post.F x-fderiv ℝ pre.F x‖≤(ordinaryReserves B a m).2/6) →
    (∀ i, ContDiffOn ℝ ∞ (χ i ∘ e.symm) U ∧ JetBudget J s U (w.point '' w.observations) (χ i ∘ e.symm) cutBill) →
    let frame := realizedRecipeFrame names base χ w.C F seed weak r heights s up e.symm w.point valid doors
    ∀ (pay : Donor → Fin q),
    let actual := recipeMaterialWindow w ((states (m+1)).F ∘ e.symm) frame pay
    ∀ (K' O' : Set X) (initial : MainPacket.Event Lab d → ℝ),
      ShapeInputs J K' O' initial hist actual frame → w.μ≤μCap →
      TerminalFrameStrengthBudget actual frame J F₀ E₀ Vr := by
  obtain ⟨cap,pos,Amax,hA,buy⟩ := exists_completePreterminalFrame_prices (p:=p) (q:=q) (k:=k)
    J phase ψ Ω K openO compact inside nest phaseReg Kp kp endK pulse B a R newBill ha hR hNew
  let axisBill : ℝ≥0 := ⟨cap,pos.le⟩
  obtain ⟨μCap,F₀,E₀,Vr,hμ,hF,hE,hV,terminal⟩ := exists_terminal_frame_strength_budget
    (n:=n) (k:=p) (Reg:=Reg) (Id:=Lab) (Donor:=Donor) (Copy:=Copy) (d:=d)
    J hist (fun _ : Fin q ↦ axisBill) (fun _ ↦ cutBill)
  refine ⟨Amax,μCap,F₀,E₀,Vr,hA,hμ,hF,hE,hV,?_⟩
  intro w names base χ F seed weak e ech inChart data cols localData localCols startF localAxis equalOrd equalPulse
    r₀ r s A e₀ one Apos small descend width U op sub mapped fit L heights up prev bank states pre post valid doors
    before after regular start axes weights amp ampCost postReg postCost gap cuts frame pay actual K' O' initial h smallμ
  have carry := realize_carries data cols F r heights s up valid doors m
  obtain ⟨ortho,normal⟩ := chartPulse_frameGeometry data cols F (states m) pre valid carry e ech (Ω m)
    (openO m) inChart before regular
  have full := buy localData equalOrd equalPulse r₀ r s A e₀ one Apos small descend width
    localCols startF localAxis U op sub start axes weights amp ampCost ortho (fun x hx ↦ normal x (endK (sub hx)))
    postReg postCost gap
  let accel := fun x ↦ pulseK data cols (states m) (x,(s:ℝ)⁻¹*data.pulsePhase x)
  have material := actualCompleteFrame_materials w names data χ accel F seed (states (m+1))
    (realize_carries data cols F r heights s up valid doors (m+1)) post e U after s fit mapped
    h.valid.openDomain h.valid.observed axisBill cutBill full cuts
  exact terminal K' O' initial actual frame h smallμ material

end Physical

section PulsePrice

/-- The original positive acceleration reserve permits a single smooth
extension of the speed as a function of ambient acceleration. Thus the
periodic native composition estimate sees only the spare, the scalar
weights, the weighted weak columns and the amplitude. -/
theorem exists_completePulseScalar_price (J k : ℕ) (ψ : X → ℝ) (K Ω : Set X)
    (compact : IsCompact K) (openΩ : IsOpen Ω) (inside : K ⊆ Ω) (phase : ContDiffOn ℝ ∞ ψ Ω) (C : ℝ) :
    ∃ H>0, ∀ (s r : Width), (s:ℝ)≤1 → (s:ℝ)≤r → ∀ U : Set X, IsOpen U → U⊆K →
    ∀ (sp : X → Y) (wt : Fin k → X → ℝ) (weak : Fin k → X → Y) (amp : X → ℝ),
    let raw := fun x ↦ (sp x,(fun i ↦ wt i x),(fun i ↦ wt i x • weak i x),amp x)
    ContDiffOn ℝ ∞ raw Ω → WeightedJetBound J r U raw C →
    (∀ x∈U, inner ℝ (sp x) (sp x)=1 ∧ (∀ i, |wt i x|≤1) ∧
      ∀ i, wt i x≠0 → inner ℝ (sp x) (weak i x)=0 ∧ inner ℝ (weak i x) (weak i x)=1) →
    JetBudget J s U U (fun x ↦ amp x*‖PulseWindowAcceleration.acceleration (sp x) (fun i ↦ wt i x)
      (fun i ↦ weak i x) ((s:ℝ)⁻¹*ψ x)‖) H := by
  classical
  obtain ⟨c,hc,_,_,η,hη,guard⟩ := PulseWindowReserve.exists_uniform_reserves k
  let bump : ContDiffBump (0:Y) := ⟨c/4,c/2,by positivity,by linarith⟩
  let speed := fun v : Y ↦ Real.sqrt (‖v‖^2+bump v)
  have smoothSpeed : ContDiff ℝ ∞ speed := by
    apply ((contDiff_norm_sq ℝ).add bump.contDiff).sqrt
    intro v
    by_cases zero : v=0
    · subst v
      have unit := bump.one_of_mem_closedBall (mem_closedBall_self bump.rIn_pos.le)
      simp [unit]
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr zero)) bump.nonneg).ne'
  have reads (v : Y) (hv : c≤‖v‖) : speed v=‖v‖ := by
    have zero := bump.zero_of_le_dist (x:=v) (by rw [dist_zero_right]; change c/2≤‖v‖; linarith only [hc,hv])
    simp [speed,zero,Real.sqrt_sq (norm_nonneg v)]
  let P := Y × (Fin k → ℝ) × (Fin k → Y) × ℝ
  let acc := fun z : P × ℝ ↦ PulseRotationBudget.modelAcceleration (z.1.1,z.1.2.1,z.1.2.2.1,z.2)
  let out := fun z : P × ℝ ↦ z.1.2.2.2*speed (acc z)
  have smoothAcc : ContDiff ℝ ∞ (PulseRotationBudget.modelAcceleration (V:=Y) (m:=k)) := by
    unfold PulseRotationBudget.modelAcceleration
    apply contDiff_fst.add
    apply ContDiff.sum
    intro i hi
    have hφ : ContDiff ℝ ∞ (fun z : PulseRotationBudget.Inputs Y k ↦ PulseWindows.profile i z.2.2.2) :=
      (PulseWindows.profile_smooth i).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    fun_prop
  have smooth : ContDiff ℝ ∞ out := by
    have A : ContDiff ℝ ∞ acc := smoothAcc.comp (by dsimp only [P]; fun_prop)
    apply ContDiff.mul _ (smoothSpeed.comp A)
    dsimp only [P]
    fun_prop
  have periodic (u : P) : Function.Periodic (fun t ↦ out (u,t)) (2*Real.pi) := by
    intro θ
    simp only [out,acc,PulseRotationBudget.modelAcceleration]
    simp_rw [show ∀ i : Fin k, PulseWindows.profile i (θ+2*Real.pi)=PulseWindows.profile i θ from
      fun i ↦ PulseWindows.profile_periodic i θ]
  obtain ⟨H,hH,buy⟩ := PeriodicNativeJets.exists_native_field_ceiling out smooth _ (by positivity) periodic
    (closedBall (0:P) C) (isCompact_closedBall _ _) ψ compact openΩ inside phase J C
  refine ⟨H,hH,?_⟩
  intro s r one fit U openU body sp wt weak amp raw hraw rawCap valid
  let coeff := fun x ↦ amp x*‖PulseWindowAcceleration.acceleration (sp x) (fun i ↦ wt i x)
    (fun i ↦ weak i x) ((s:ℝ)⁻¹*ψ x)‖
  let regularized := fun x ↦ out (raw x,(s:ℝ)⁻¹*ψ x)
  have eq : EqOn coeff regularized U := by
    intro x hx
    obtain ⟨hsp,hw,bank⟩ := valid x hx
    have reserve := (guard Y (sp x) (fun i ↦ wt i x) (fun i ↦ weak i x) hsp hw bank ((s:ℝ)⁻¹*ψ x)).1
    have low : c≤‖PulseWindowAcceleration.acceleration (sp x) (fun i ↦ wt i x) (fun i ↦ weak i x) ((s:ℝ)⁻¹*ψ x)‖ := by
      simpa only [zero_smul,sub_zero] using reserve 0 le_rfl
    change _ = amp x*speed (PulseRotationBudget.modelAcceleration _)
    rw [PulseRotationBudget.modelAcceleration_actual,reads _ low]
  have hreg : ContDiffOn ℝ ∞ regularized Ω :=
    smooth.comp_contDiffOn (hraw.prodMk (contDiffOn_const.mul phase))
  apply completeFrame_jet_congr openU Subset.rfl eq
  refine ⟨(hreg.mono (body.trans inside)).of_le (by simp),hH.le,?_⟩
  intro l hl x hx
  let origin : Set X := {0}
  have at0 (y : X) (hy : y∈origin) : x+(s:ℝ) • y=x := by
    have eqy : y=0 := hy
    rw [eqy,smul_zero,add_zero]
  have bound : raw x∈closedBall (0:P) C := by
    simpa only [mem_closedBall,dist_zero_right,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      rawCap.2 0 (Nat.zero_le _) x hx
  have paid := buy x s r one fit origin raw hraw (fun y hy ↦ (at0 y hy).symm ▸ And.intro (body hx) bound)
    (fun i hi y hy ↦ (at0 y hy).symm ▸ rawCap.2 i hi x hx) 0 0 (by rfl) l hl
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling regularized x (inv_ne_zero s.property.ne') l 0
  simp only [inv_inv,smul_zero,add_zero] at scale
  have sameField : (fun y ↦ out (raw (x+(s:ℝ) • y),0+nativePhase ψ x s y)) =
      (fun y ↦ regularized (x+(s:ℝ) • y)) := by
    funext y
    simp only [regularized,nativePhase,smul_eq_mul,zero_add]
  rw [sameField,scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg s.property.le _)] at paid
  exact paid

/-- Identify the scalar bought in the physical pulse chart with the
coefficient of the realized frame at the terminal material point. Each
weak column continues to enter the acceleration with its original weight. -/
theorem chartCompleteFrame_pulseScalar {M Rest : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold 𝓘(ℝ,X) ∞ M] (w : Win) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))
    (data : Recipe M m k) (χ : Fin m → M → ℝ) (cols : InitialColumns M p m k)
    (st : State M p) (pre : State X p) (e : OpenPartialHomeomorph M X) (U : Set X)
    (chart : st.InChart pre e U) (s : Width) (fit : (w.scale:ℝ)≤s)
    (mapped : MapsTo w.point w.domain U) (opened : IsOpen w.domain) (seen : w.observations⊆w.domain)
    (axes : X → Q →ₗᵢ[ℝ] Y) {P : ℝ} :
    let localData := data.inChart e
    let localCols := cols.inChart e
    let native := fun x ↦ localData.pulseAmplitude x*‖pulseK localData localCols pre
      (x,(s:ℝ)⁻¹*localData.pulsePhase x)‖
    JetBudget J s U U native P →
    let accel := fun x ↦ pulseK data cols st (x,(s:ℝ)⁻¹*data.pulsePhase x)
    let frame := recipeTerminalFrame names data χ e.symm w.point axes accel
    ∀ i : Fin q, JetBudget J nativeScale w.domain w.observations
      (fun y ↦ frame.pulseAmplitude i y*‖frame.pulseAcceleration i y‖) P := by
  intro localData localCols native paid accel frame i
  have same (x : X) (hx : x∈U) (θ : ℝ) :
      pulseK data cols st (e.symm x,θ) = pulseK localData localCols pre (x,θ) := by
    have read (v : M → Y) : st.read v (e.symm x)=pre.read (v ∘ e.symm) x :=
      congrArg (fun T : Y →L[ℝ] Y ↦ T (v (e.symm x))) (chart.operator_eq hx)
    dsimp only [pulseK,localData,localCols,Recipe.inChart,InitialColumns.inChart,Function.comp_apply]
    simp only [read]
  have table : JetBudget J s U (w.point '' w.observations) native P := by
    refine ⟨paid.1,paid.2.1,?_⟩
    rintro l hl _ ⟨y,hy,rfl⟩
    exact paid.2.2 l hl _ (mapped (seen hy))
  apply completeFrame_jet_congr opened seen _ (lastPhysicalBudget_native w U s fit mapped _ _ table)
  intro y hy
  change data.pulseAmplitude (e.symm (w.point y))*‖pulseK data cols st
    (e.symm (w.point y),(s:ℝ)⁻¹*data.pulsePhase (e.symm (w.point y)))‖ = _
  rw [same _ (mapped hy)] <;> rfl

/-- Pull the original finite menu of scalar phases through the one
terminal point map. The constants precede the center, radius and history. -/
theorem exists_completeFrame_gradient_price {I : Type*} [Fintype I] (phase : I → X → ℝ) (J : ℕ)
    (O K : Set X) (openO : IsOpen O) (compact : IsCompact K) (inside : K⊆O)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (phase i) O) :
    ∃ Φ : ℝ≥0, ∀ (w : Win), (w.scale:ℝ)≤1 →
    MapsTo w.point w.domain O → MapsTo w.point w.observations K →
    ∀ i, JetBudget J nativeScale w.domain w.observations (fderiv ℝ (phase i) ∘ w.point) Φ := by
  have regular (i : I) : ContDiffOn ℝ ∞ (fderiv ℝ (phase i)) O :=
    (smooth i).fderiv_of_isOpen openO (m:=∞) (by simp)
  obtain ⟨C,pos,buy⟩ := exists_compact_coefficient_jet_price (fun _ : I ↦ K) (fun _ ↦ compact)
    (fun i ↦ fderiv ℝ (phase i)) (fun i y hy ↦ (regular i).contDiffAt (openO.mem_nhds (inside hy))) 0 J
  refine ⟨⟨C,pos⟩,?_⟩
  intro w small domain marked i
  apply lastPhysicalBudget_native w O nativeScale small domain
  refine ⟨(regular i).of_le (by simp),pos,?_⟩
  rintro l hl _ ⟨y,hy,rfl⟩
  simpa only [nativeScale,one_pow,one_mul,Nat.add_zero] using! buy i l hl (w.point y) (marked hy)

end PulsePrice

section Model

/-- Compare the actual reference model with the physical held array and the
installed packet acceleration before applying any stress coordinates.
The identity is simultaneous on the entire output space. -/
theorem terminalShapeModel_read_complete (w : Win) (f : OldFrame n p q) (y : X) :
    terminalShapeModel w f y = readTensor (f.reader w.C y)
      (heldPhysicalArray w f (w.point y)+packetAcceleration w.main w.center w.scale y) := by
  have old (a b : X) : f.model w.C w.point y a b =
      f.reader w.C y (unweightedReaderModel f w.C w.point y a b) := by
    calc
      _ = ∑ i : Fin q, f.rowModel w.C i w.point y a b := by simp [OldFrame.model,ContinuousLinearMap.sum_apply]
      _ = ∑ i : Fin q, f.rowReader w.C i y (unweightedReaderModel f w.C w.point y a b) := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun T : HeldShapeTensor n q ↦ T a b) (rowReader_model f w.C w.point y i).symm
      _ = _ := by simp only [OldFrame.reader,ContinuousLinearMap.sum_apply]
  ext a b : 2
  change f.model w.C w.point y a b + f.reader w.C y (packetAcceleration w.main w.center w.scale y a b) =
    f.reader w.C y (heldPhysicalArray w f (w.point y) a b+packetAcceleration w.main w.center w.scale y a b)
  rw [old,map_add,heldPhysicalArray,undoTerminalPoint_left]

private abbrev frameMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev frameMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev frameMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)
private abbrev frameMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
attribute [local instance 2300] frameMapNorm frameMapSeminorm frameMapSpace frameMapOpNorm

set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 3400000

private local instance (priority := 2400) complete_firstNorm {k : ℕ} : NormedAddCommGroup (X →L[ℝ] E k) := inferInstance
private local instance (priority := 2400) complete_firstSpace {k : ℕ} : NormedSpace ℝ (X →L[ℝ] E k) := inferInstance
private local instance (priority := 2400) complete_secondNorm {k : ℕ} : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] E k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2400) complete_secondSpace {k : ℕ} : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] E k) := inferInstance

private theorem complete_tensor_price {O Z : Set X} (opened : IsOpen O) (seen : Z ⊆ O)
    {L : X → Y →L[ℝ] Q} {H : X → X →L[ℝ] X →L[ℝ] Y} {A B : ℝ}
    (reader : JetBudget J nativeScale O Z L A) (table : JetBudget J nativeScale O Z H B) :
    JetBudget J nativeScale O Z (fun y ↦ readTensor (L y) (H y)) ((2:ℝ)^J*A*B) := by
  have first := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (J:ℕ∞ω))
    (E := Y →L[ℝ] Q) (F := (X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Q)) (ContinuousLinearMap.compL ℝ X Y Q)
  have reg : ContDiffOn ℝ J (fun x => readTensor (L x) (H x)) O :=
    (first.comp_contDiffOn reader.1).clm_comp table.1
  refine ⟨reg, NativeRadialTensorJets.vector_tensor_jet_bound J O Z opened seen _ reg _
    (mul_nonneg (mul_nonneg (by positivity) reader.2.1) table.2.1) ?_⟩
  intro v w hv hw
  let ev : (X →L[ℝ] X →L[ℝ] Y) →L[ℝ] Y := (ContinuousLinearMap.apply ℝ Y w).comp
    (ContinuousLinearMap.apply ℝ (X →L[ℝ] Y) v)
  have hn : ‖ev‖ ≤ 1 := by
    apply ev.opNorm_le_bound zero_le_one
    intro T
    change ‖T v w‖ ≤ 1*‖T‖
    rw [one_mul]
    exact ((T v).le_opNorm w).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
        ((T.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)))
  have slot : JetBudget J nativeScale O Z (ev ∘ H) B := by
    refine ⟨ev.contDiff.comp_contDiffOn table.1,table.2.1,?_⟩
    intro j hj x hx
    have hj' : (j:ℕ∞ω) ≤ J := by exact_mod_cast hj
    have bd := ev.norm_iteratedFDeriv_comp_left (table.1.contDiffAt (opened.mem_nhds (seen hx))) hj'
    exact (mul_le_mul_of_nonneg_left (bd.trans (mul_le_of_le_one_left (norm_nonneg _) hn))
      (pow_nonneg nativeScale.property.le _)).trans (table.2.2 j hj x hx)
  have hid : ‖ContinuousLinearMap.id ℝ (Y →L[ℝ] Q)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp
  exact (JetBudget.bilinear opened seen (ContinuousLinearMap.id ℝ (Y →L[ℝ] Q)) hid reader slot).2

private theorem complete_rank_price {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O Z : Set X} (opened : IsOpen O) (seen : Z ⊆ O) {L : X → X →L[ℝ] ℝ}
    {H : X → V} {A B : ℝ} (gradient : JetBudget J nativeScale O Z L A)
    (table : JetBudget J nativeScale O Z H B) :
    JetBudget J nativeScale O Z (fun y ↦ (L y).smulRight (H y)) ((2:ℝ)^J*A*B) :=
  JetBudget.bilinear («X» := E n) (A := E n →L[ℝ] ℝ) (B := V) (G := E n →L[ℝ] V)
    opened seen (ContinuousLinearMap.smulRightL ℝ X V) ContinuousLinearMap.norm_smulRightL_le gradient table

/-- Use the same physical fitted observations and main acceleration as the
terminal construction. Both prices refer to ambient tensors before the
complete held-strength reader is applied. -/
theorem terminalShapeModel_complete_budget (w : Win) (f : OldFrame n p q) {Ω' : Set X} {r : Width}
    (small : (w.scale:ℝ)≤r) (mapped : MapsTo w.point w.domain Ω')
    (opened : IsOpen w.domain) (seen : w.observations ⊆ w.domain) {A B C : ℝ}
    (reader : JetBudget J nativeScale w.domain w.observations (f.reader w.C) A)
    (fitted : JetBudget J r Ω' (w.point '' w.observations) (heldPhysicalArray w f) B)
    (accel : JetBudget J nativeScale w.domain w.observations (packetAcceleration w.main w.center w.scale) C) :
    JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) ((2:ℝ)^J*A*(B+C)) := by
  let V := heldPhysicalArray w f ∘ w.point + packetAcceleration w.main w.center w.scale
  have fit := lastPhysicalBudget_native w Ω' r small mapped _ _ fitted
  have total := JetBudget.add opened seen fit accel
  have read := complete_tensor_price opened seen reader total
  apply completeFrame_jet_congr opened seen (g := fun y ↦ readTensor (f.reader w.C y) (V y)) _ read
  exact fun y _ ↦ terminalShapeModel_read_complete w f y

/-- The two terminal packet estimates give an absolute price for the
leading acceleration of the installed main packet. This conversion has
no dependence on its later amplitude or on a reciprocal temporal ratio. -/
theorem completeMainAcceleration_of_hessian (w : Win) (opened : IsOpen w.domain)
    (seen : w.observations ⊆ w.domain) {B : ℝ} (small : w.t≤1)
    (raw : JetBudget J nativeScale w.domain w.observations
      (fderiv ℝ (fderiv ℝ (w.main.position w.center w.scale))) B)
    (difference : JetBudget J nativeScale w.domain w.observations
      (fun y ↦ fderiv ℝ (fderiv ℝ (w.main.position w.center w.scale)) y-packetAcceleration w.main w.center w.scale y)
      (B*w.t)) :
    JetBudget J nativeScale w.domain w.observations (packetAcceleration w.main w.center w.scale) (2*B) := by
  let H := fderiv ℝ (fderiv ℝ (w.main.position w.center w.scale))
  let «D» := fun y ↦ H y-packetAcceleration w.main w.center w.scale y
  have sub := JetBudget.add opened seen raw (JetBudget.const_smul opened seen (-1:ℝ) difference)
  have eq : EqOn (packetAcceleration w.main w.center w.scale) (H+(-1:ℝ) • «D») w.domain := by
    intro x _
    change packetAcceleration w.main w.center w.scale x = H x+(-1:ℝ) • (H x-_)
    have reverse {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (u v : V) :
        v = u + (-1:ℝ) • (u-v) := by rw [neg_smul,one_smul]; abel
    exact reverse (H x) (packetAcceleration w.main w.center w.scale x)
  apply (completeFrame_jet_congr opened seen eq sub).le
  rw [abs_neg,abs_one,one_mul,two_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right raw.2.1 small)

/-- The complete realized graph supplies its own first-array upper and
lower bounds. These estimates only use the zeroth order of the two
purchased first arrays and the terminal elliptic reserve. -/
theorem completeTerminal_firstJets (w : Win) (f : OldFrame n p q)
    {K Ω : Set X} {initial : MainPacket.Event Lab d → ℝ} {hist : ShapePrices}
    (h : ShapeInputs J K Ω initial hist w f) (small : w.μ≤1)
    (reserve : w.μ*(hist.firsts:ℝ) ≤ hist.elliptic/2) (y : X) (hy : y ∈ w.domain) :
    fderiv ℝ (w.old+w.Z) y ∈ firstJets (2*(hist.firsts:ℝ)) (hist.elliptic/2) := by
  let u := w.μ⁻¹ • w.Z
  have old : ‖fderiv ℝ w.old y‖ ≤ hist.firsts := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using h.firstOld.2 0 (Nat.zero_le _) y hy
  have motion : ‖fderiv ℝ u y‖ ≤ hist.firsts := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using h.firstDisplacement.2 0 (Nat.zero_le _) y hy
  have df := (h.nativeOldSmooth.contDiffAt (h.valid.openDomain.mem_nhds hy)).differentiableAt (by simp)
  have du := (h.displacementSmooth.contDiffAt (h.valid.openDomain.mem_nhds hy)).differentiableAt (by simp)
  have upd : w.μ • u = w.Z := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ h.valid.μ_pos.ne',one_smul]
  have jac : fderiv ℝ (w.old+w.Z) y = fderiv ℝ w.old y+w.μ • fderiv ℝ u y := by
    rw [← upd]
    exact (df.hasFDerivAt.add (du.hasFDerivAt.const_smul w.μ)).fderiv
  have scale : ‖w.μ • fderiv ℝ u y‖ ≤ w.μ*(hist.firsts:ℝ) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.valid.μ_pos]
    exact mul_le_mul_of_nonneg_left motion h.valid.μ_pos.le
  rw [jac]
  refine ⟨(norm_add_le _ _).trans ((add_le_add old
    (scale.trans (mul_le_of_le_one_left hist.firsts.property small))).trans_eq (two_mul _).symm),?_⟩
  intro v
  let L := fderiv ℝ w.old y
  let «D» := w.μ • fderiv ℝ u y
  have term : ‖«D» v‖ ≤ (hist.elliptic/2)*‖v‖ :=
    («D».le_opNorm v).trans (mul_le_mul_of_nonneg_right (scale.trans reserve) (norm_nonneg _))
  have tri : ‖L v‖ ≤ ‖(L+«D») v‖+‖«D» v‖ := by
    simpa only [ContinuousLinearMap.add_apply,add_sub_cancel_right] using norm_sub_le ((L+«D») v) («D» v)
  have lb := h.lower y hy v
  change hist.elliptic*‖v‖ ≤ ‖L v‖ at lb
  change (hist.elliptic/2)*‖v‖ ≤ ‖(L+«D») v‖
  linarith only [tri,lb,term]

/-- The ordinary gain cancels its material strength and the spare squares
vanish. Consequently only the actual pulse scalar needs a scalar tariff.
The projected packet still carries the full reader, including spare axes. -/
theorem terminalShapeModel_complete_squares (w : Win) (f : OldFrame n p q)
    {K Ω : Set X} {initial : MainPacket.Event Lab d → ℝ} {hist : ShapePrices}
    (h : ShapeInputs J K Ω initial hist w f) (Φ pulseCost : ℝ≥0) {accelCost : ℝ}
    (gradient : ∀ i, f.kind i ≠ .spare → JetBudget J nativeScale w.domain w.observations
      (fderiv ℝ (f.phase i) ∘ w.point) Φ)
    (pulse : ∀ i, f.kind i = .pulse → JetBudget J nativeScale w.domain w.observations
      (fun y ↦ f.pulseAmplitude i y*‖f.pulseAcceleration i y‖) pulseCost)
    (main : JetBudget J nativeScale w.domain w.observations (packetAcceleration w.main w.center w.scale) accelCost) :
    JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f)
      ((q:ℝ)*((2:ℝ)^J)^3*(Φ:ℝ)^2*(1+(pulseCost:ℝ))+(2:ℝ)^J*(hist.reader:ℝ)*accelCost) := by
  classical
  let cap := ((2:ℝ)^J)^3*(Φ:ℝ)^2*(1+(pulseCost:ℝ))
  let row := fun (i : Fin q) (y : X) ↦
    let ξ := fderiv ℝ (f.phase i) (w.point y)
    ξ.smulRight (ξ.smulRight (oldFrameSquareScale f i y • EuclideanSpace.basisFun (Fin q) ℝ i))
  have openO := h.valid.openDomain
  have seen := h.valid.observed
  have fixed {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) :
      JetBudget J nativeScale w.domain w.observations (fun _ ↦ c) ‖c‖ := by
    refine ⟨contDiffOn_const,norm_nonneg _,?_⟩
    intro j hj y hy
    cases j with
    | zero => simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,le_rfl]
    | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j),norm_nonneg]
  have fixedZero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] :
      JetBudget J nativeScale w.domain w.observations (fun _ ↦ (0 : V)) 0 := by
    simpa only [norm_zero] using fixed (0 : V)
  have each (i : Fin q) : JetBudget J nativeScale w.domain w.observations (row i) cap := by
    by_cases passive : f.kind i = .spare
    · have zero : row i = fun _ ↦ (0 : HeldShapeTensor n q) := by
        funext y
        ext a b : 2
        simp [row,oldFrameSquareScale,passive,ContinuousLinearMap.smulRight_apply]
      rw [zero]
      exact (fixedZero (V := HeldShapeTensor n q)).le (by dsimp [cap]; positivity)
    · let e := EuclideanSpace.basisFun (Fin q) ℝ i
      have ec : JetBudget J nativeScale w.domain w.observations (fun _ ↦ e) 1 := by simpa [e] using fixed e
      have scalar : JetBudget J nativeScale w.domain w.observations (oldFrameSquareScale f i) (1+(pulseCost:ℝ)) := by
        cases tag : f.kind i with
        | ordinary =>
          have eqn : oldFrameSquareScale f i = fun _ ↦ (1:ℝ) := by
            funext y
            simp [oldFrameSquareScale,tag]
          rw [eqn]
          exact (fixed (1:ℝ)).le (by rw [norm_one]; exact le_add_of_nonneg_right pulseCost.2)
        | pulse =>
          have eqn : oldFrameSquareScale f i = fun y ↦ f.pulseAmplitude i y * ‖f.pulseAcceleration i y‖ := by
            funext y
            simp [oldFrameSquareScale,tag]
          rw [eqn]
          exact (pulse i tag).le (le_add_of_nonneg_left zero_le_one)
        | spare => exact (passive tag).elim
      have coef := JetBudget.smul openO seen scalar ec
      have one := complete_rank_price openO seen (gradient i passive) coef
      have two := complete_rank_price openO seen (gradient i passive) one
      exact two.le (by dsimp [cap]; exact le_of_eq (by ring))
  have sumRows : JetBudget J nativeScale w.domain w.observations (fun y ↦ ∑ i, row i y) ((q:ℝ)*cap) := by
    have finite (s : Finset (Fin q)) : JetBudget J nativeScale w.domain w.observations
        (∑ i ∈ s, row i) ((s.card:ℝ)*cap) := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
        exact fixedZero (V := HeldShapeTensor n q)
      | insert i s fresh ih =>
        rw [Finset.sum_insert fresh,Finset.card_insert_of_notMem fresh]
        apply (JetBudget.add openO seen (each i) ih).le
        push_cast
        exact le_of_eq (by ring)
    have eq : (fun y ↦ ∑ i, row i y) = ∑ i : Fin q, row i := by funext y; simp only [Finset.sum_apply]
    rw [eq]
    simpa only [Finset.card_univ,Fintype.card_fin] using finite Finset.univ
  have packet := complete_tensor_price openO seen h.oldReading main
  have total := JetBudget.add openO seen sumRows packet
  have fit : (q:ℝ)*cap+(2:ℝ)^J*(hist.reader:ℝ)*accelCost =
      (q:ℝ)*((2:ℝ)^J)^3*(Φ:ℝ)^2*(1+(pulseCost:ℝ))+(2:ℝ)^J*(hist.reader:ℝ)*accelCost := by dsimp [cap]; ring
  rw [← fit]
  apply completeFrame_jet_congr openO seen _ total
  intro y hy
  ext a b : 2
  rw [terminalModelShape_actual_frame w f h y hy a b]
  simp only [Pi.add_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let ξ := fderiv ℝ (f.phase i) (w.point y)
  let e := EuclideanSpace.basisFun (Fin q) ℝ i
  let r := oldFrameSquareScale f i y
  change (ξ a * ξ b * r) • e = ξ a • (ξ b • (r • e))
  rw [smul_smul,smul_smul]

end Model

section Fitted
open Installation.NativeTangentialLeakageJets
variable {M Rest : Type*} [Fintype Rest] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "IM" => 𝓘(ℝ,X)

/-- The fitted chart tensor belongs to the actual ordinary prefix and
pulse step. The equality with the complete held tensor is a germ on the
open chart, so the same price applies in all orders through J. -/
theorem realizedCompleteFrame_fitted_jets (w : Win) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))
    (base : Recipe M m k) (χ : Fin m → M → ℝ) (F : M → Y)
    (seed : ∀ x, Q →ₗᵢ[ℝ] normalSpace (I:=IM) F x) (weak : Fin k → M → Y)
    (r : Fin m → Width) (height : Fin m → ℝ) (rp : Width) (up : ℝ) (e : OpenPartialHomeomorph M X)
    (chart : e ∈ IsManifold.maximalAtlas IM ∞ M) (U : Set X) (opened : IsOpen U) (inside : U⊆e.target)
    (seen : w.point '' w.observations ⊆ U) (price : ℝ)
    (ph : ∀ x∈U, ∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (base.phase i) (e.symm x))
    (ps : ∀ x∈U, MDifferentiableAt IM 𝓘(ℝ,ℝ) base.pulsePhase (e.symm x)) :
    let data := strengthRecipe base χ w.C
    let cols := recipeInitialColumns names F seed weak
    let states := realize (n:=n) data cols F r height rp up
    let localData := data.inChart e
    let localCols := cols.inChart e
    let pre := ordinaryPrefix (n:=n) localData localCols (F ∘ (e.symm : X → M)) r height m
    let post := pulseStep (n:=n) localData localCols pre rp up
    ∀ (valid : cols.Valid (n:=n) data F) (doors : ∀ i≤m, ProjectionDoor (n:=n) (states i).F (states (i+1)).F),
    (states m).InChart pre e U → (states (m+1)).InChart post e U →
    ContDiffOn ℝ ∞ pre.F U → ContDiffOn ℝ ∞ post.F U →
    JetBudget J rp U (w.point '' w.observations) (pulseFittedArray localData localCols pre rp up) price →
    let frame := realizedRecipeFrame names base χ w.C F seed weak r height rp up e.symm w.point valid doors
    JetBudget J rp U (w.point '' w.observations) (heldPhysicalArray w frame) price := by
  intro data cols states localData localCols pre post valid doors before after preReg postReg fitted frame
  apply completeFrame_jet_congr opened seen _ fitted
  intro x hx
  let y := undoTerminalPoint w x
  have loc : w.point y=x := by
    change w.center+(w.scale:ℝ) • ((w.scale:ℝ)⁻¹ • (x-w.center)) = x
    rw [smul_smul,mul_inv_cancel₀ w.scale.property.ne',one_smul]
    abel
  have carry := realize_carries data cols F r height rp up valid doors m
  have step := realize_pulse (n:=n) data cols F r height rp up
  have finalChart : (pulseStep (n:=n) data cols (states m) rp up).InChart post e U := step ▸ after
  ext v t : 2
  have idn := realizedRecipeFrame_heldModel names base χ w.C F seed weak r height rp up e w.point chart valid doors
    y v t (loc.symm ▸ inside hx) (fun i ↦ loc.symm ▸ ph x hx i) (loc.symm ▸ ps x hx)
  rw [loc] at idn
  exact idn.trans (inChart_pulseFittedArray data cols F (states m) pre rp up e chart U opened inside valid carry
    before finalChart preReg postReg x hx (ph x hx) (ps x hx) v t).symm

end Fitted

section Source
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Target" => E (criticalDim n)
local notation "W" => Window Reg Lab Donor Copy n d (criticalDim n)

attribute [local instance 2300] frameMapNorm frameMapSeminorm frameMapSpace frameMapOpNorm
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4800000

private local instance (priority := 2400) frame_source_diffNorm : NormedAddCommGroup (E n →L[ℝ] E p) := ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2400) frame_source_diffSpace : NormedSpace ℝ (E n →L[ℝ] E p) := inferInstance
private local instance (priority := 2400) frame_source_dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2400) frame_source_dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance (priority := 2400) frame_source_formNorm : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2400) frame_source_formSpace : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance
private local instance (priority := 2400) frame_source_hessNorm : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E p) := ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2400) frame_source_hessSpace : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E p) := inferInstance

private theorem complete_bilinear_bound {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : A →L[ℝ] B →L[ℝ] C) (unit : ‖L‖ ≤ 1) (x : A) (y : B) {e : ℝ} (hy : ‖y‖ ≤ e) :
    ‖L x y‖ ≤ e * ‖x‖ := by
  have normL : ‖L x‖ ≤ ‖x‖ := (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) unit)
  exact ((L x).le_opNorm y).trans ((mul_le_mul normL hy (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))

private theorem complete_pair_floor (v : Q) (R T : X →L[ℝ] X →L[ℝ] Q) {α ε : ℝ}
    (bound : α * ‖v‖ ≤ ‖normalHessianPair v T‖) (cost : ‖R‖ ≤ ε) (half : ε ≤ α/2) :
    α/2 * ‖v‖ ≤ ‖normalHessianPair v (R+T)‖ := by
  have remainder : ‖normalHessianPair v R‖ ≤ ε * ‖v‖ :=
    complete_bilinear_bound (A := E q) (B := E n →L[ℝ] E n →L[ℝ] E q)
      (C := E n →L[ℝ] E n →L[ℝ] ℝ) normalHessianPair norm_normalHessianPair_le_one v R cost
  have tri : ‖normalHessianPair v T‖ ≤ ‖normalHessianPair v (R+T)‖ + ‖normalHessianPair v R‖ := by
    rw [map_add]
    simpa only [add_sub_cancel_left] using norm_sub_le
      (normalHessianPair v R + normalHessianPair v T) (normalHessianPair v R)
  have paid := mul_le_mul_of_nonneg_right half (norm_nonneg v)
  linarith only [bound,tri,remainder,paid]

/-- Both halves of the registered full-row price. The high part retains
the actual word's width and determinant reserve. At first order the raw
row displacement has native weight one, so a second use at unit weights
pays the *absolute* derivative used by the kernel chart. -/
theorem exists_completeComparison_kernel_geometry (j : S ≃ₗ[ℝ] SymmetricSquare X) (N J : ℕ) (grade : 1≤J) (order : N≤J)
    (hist : ShapePrices) (α Hf Hu F₀ E₀ Vr Rold R : ℝ)
    (ha : 0<α) (hF : 0≤F₀) (hE : 0≤E₀) (angles hessian : ℝ≥0) :
    ∃ low R₀ Fnew : ℝ, ∃ kernel : MaterialGridKernelCosts, kernel.angles=angles ∧ kernel.hessian=hessian ∧ 0<low ∧ 0≤R₀ ∧ 0≤Fnew ∧
    ∀ (w : W) (f : OldFrame n (criticalDim n) q) (K₀ O₀ : Set X) (initial : MainPacket.Event Lab d → ℝ)
      (h : ShapeInputs J K₀ O₀ initial hist w f), w.μ≤1 → w.μ*(hist.firsts:ℝ)≤hist.elliptic/2 →
      TerminalFrameStrengthBudget w f J F₀ E₀ Vr →
    ∀ (Φ pulseBill : ℝ≥0) (accelBill residual : ℝ),
    (∀ i, f.kind i ≠ .spare → JetBudget J nativeScale w.domain w.observations (fderiv ℝ (f.phase i) ∘ w.point) Φ) →
    (∀ i, f.kind i = .pulse → JetBudget J nativeScale w.domain w.observations
      (fun x ↦ f.pulseAmplitude i x*‖f.pulseAcceleration i x‖) pulseBill) →
    JetBudget J nativeScale w.domain w.observations (packetAcceleration w.main w.center w.scale) accelBill →
    JetBudget J nativeScale w.domain w.observations (shapeResidual w f) residual →
    residual+((q:ℝ)*((2:ℝ)^J)^3*(Φ:ℝ)^2*(1+(pulseBill:ℝ))+(2:ℝ)^J*(hist.reader:ℝ)*accelBill)≤Rold → residual≤α/2 →
    ∀ (O Z K : Set X), IsOpen O → O⊆w.domain → Z⊆O → Z⊆w.observations → IsCompact K → K⊆Z →
    (∀ x∈Z, ∀ v : Q, α*‖v‖≤‖normalHessianPair v (readTensor (f.reader w.C x)
      (heldPhysicalArray w f (w.point x)+packetAcceleration w.main w.center w.scale x))‖) →
    let G := w.old+w.Z
    let frame := terminalCarrierFrame w f
    let strength := terminalHeldStrength f w.C
    ∀ (Gbar : X → Target) (b Δ : ℝ) (ell : Width), (ell:ℝ)≤b → b≤1 → (ell:ℝ)≤Δ →
    let v := w.μ⁻¹ • (Gbar-G)
    ContDiffOn ℝ ∞ v O →
    (∀ x∈Z, ‖fderiv ℝ v x‖≤low ∧ ‖ShapeResponse.rawHessian v x‖≤low ∧ ‖fderiv ℝ (ShapeResponse.rawHessian v) x‖≤low) →
    (∀ x∈Z, ‖ShapeResponse.rawHessian G x‖≤R ∧ ‖fderiv ℝ (ShapeResponse.rawHessian G) x‖≤R) →
    (∀ t≤max N 1, ∀ x∈Z, b^(t-1)*‖iteratedFDeriv ℝ t (ShapeResponse.rawHessian G) x‖≤Hf ∧
      b^(t-1)*‖iteratedFDeriv ℝ t (ShapeResponse.rawHessian v) x‖≤Hu) →
    ∀ (cG G₀ : ℝ), 0<cG → (∀ x∈Z, ∀ a : X, cG*‖a‖^2≤‖fderiv ℝ Gbar x a‖^2) →
    (∀ t≤N, ∀ x∈Z, (ell:ℝ)^t*‖iteratedFDeriv ℝ (t+1) Gbar x‖≤G₀) →
    ∀ det : X → ℝ, ContinuousOn det O → (∀ x∈Z, Δ≤det x) →
    let updated := carrierTransportedFrame G Gbar frame
    (∀ x∈Z, (∑ i : Fin q, ‖iteratedFDeriv ℝ 1 (normalizedNormalShapeRow w.μ Gbar
      (physicalShapeColumns updated strength i)) x‖) ≤ kernel.rowSlope) ∧
    ∃ (Ω : Set X) (δ : ℝ), IsOpen Ω ∧ Z⊆Ω ∧ Ω⊆O ∧ 0<δ ∧ thickening δ K⊆Ω ∧
      (∀ x∈Ω, Δ/2 ≤ det x) ∧ PhysicalSourceRowGeometry j w.μ Gbar updated strength Ω Z ell (Δ/2) N
        cG G₀ (2*R₀) (physicalShapeRieszPrice j/((α/2)/2)) Fnew (E₀+1) := by
  let a := hist.elliptic/2
  let B := 2*(hist.firsts:ℝ)
  have pos : 0<a := half_pos hist.elliptic_pos
  let lowR := max R Vr
  obtain ⟨lim,R₀,Fnew,hlim,hR₀,hFnew,geometry⟩ := exists_sampled_physicalComparison_geometry
    (q:=q) j N B a lowR (α/2) Hf Hu F₀ E₀ Vr Rold pos (half_pos ha) hF hE
  obtain ⟨«D»,Df,hD,_,firstBound⟩ := exists_terminal_sampled_transport_prices (n:=n) (q:=q)
    1 B a Hf Hu F₀ E₀ Vr Rold pos hF hE
  let low := min lim (a/48)
  refine ⟨low,R₀,Fnew,⟨angles,⟨«D»,hD⟩,hessian⟩,rfl,rfl,lt_min hlim (div_pos pos (by norm_num)),hR₀,hFnew,?_⟩
  intro w f K₀ O₀ initial h small reserve ops Φ pulseBill accelBill residual gradients pulseTable accelTable err
    fees half O Z K openO domain sample obs compact body signed G frame strength Gbar b Δ ell eb b1 ed v smoothV motion
    lowH hess cG G₀ cg gram position det detSmooth minor updated
  have openW := h.valid.openDomain
  have seen := h.valid.observed
  let model := (q:ℝ)*((2:ℝ)^J)^3*(Φ:ℝ)^2*(1+(pulseBill:ℝ))+(2:ℝ)^J*(hist.reader:ℝ)*accelBill
  have modelTable := terminalShapeModel_complete_squares w f h Φ pulseBill gradients pulseTable accelTable
  have Cpos : 0<w.C := zero_lt_one.trans_le h.valid.C_ge
  have fee : (residual*w.C^2)/w.C^2+(0:ℝ)*(w.eOld+w.t+w.μ) = residual := by
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ Cpos.ne'),zero_mul,add_zero]
  have rows := terminal_old_row_jets w f J h.valid.μ_pos openW seen (residual*w.C^2) 0 model
    (fee.symm ▸ err) modelTable ops.absorbs
  rw [fee] at rows
  have cols := terminal_carrier_column_budget w f J h.valid.μ_pos openW seen ops.reader
  have unweight {Y₀ : Type} [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
      {F : X → Y₀} {P : ℝ} (pay : JetBudget J nativeScale w.domain w.observations F P)
      (t : ℕ) (ht : t≤J) (x : X) (hx : x∈Z) : ‖iteratedFDeriv ℝ t F x‖≤P := by
    simpa only [nativeScale,one_pow,one_mul] using pay.2.2 t ht x (obs hx)
  have hb : 0≤b := ell.property.le.trans eb
  have withWidth {t : ℕ} {L P : ℝ} (hl : 0≤L) (bill : L≤P) : b^(t-1)*L≤P :=
    (mul_le_of_le_one_left hl (pow_le_one₀ hb b1)).trans bill
  have jt : max N 1 ≤ J := max_le order grade
  have high t (ht : t≤max N 1) x (hx : x∈Z) :
      b^(t-1)*‖iteratedFDeriv ℝ t (ShapeResponse.rawHessian G) x‖≤Hf ∧
      b^(t-1)*‖iteratedFDeriv ℝ t (ShapeResponse.rawHessian v) x‖≤Hu ∧
      b^(t-1)*‖iteratedFDeriv ℝ t frame x‖≤F₀ ∧ b^(t-1)*‖iteratedFDeriv ℝ t strength x‖≤E₀ :=
    ⟨(hess t ht x hx).1,(hess t ht x hx).2,
      withWidth (norm_nonneg _) (unweight ops.frameTable t (ht.trans jt) x hx),
      withWidth (norm_nonneg _) (unweight ops.strengthTable t (ht.trans jt) x hx)⟩
  let ν := physicalShapeColumns frame strength
  have old (i : Fin q) t (ht : t≤max N 1) x (hx : x∈Z) :
      b^(t-1)*‖iteratedFDeriv ℝ t (ν i) x‖≤Vr ∧
      b^(t-1)*‖iteratedFDeriv ℝ t (normalizedNormalShapeRow w.μ G (ν i)) x‖≤Rold :=
    ⟨withWidth (norm_nonneg _) (unweight (cols i) t (ht.trans jt) x hx),
      withWidth (norm_nonneg _) ((unweight (rows i) t (ht.trans jt) x hx).trans fees)⟩
  have first (x : X) (hx : x∈Z) := completeTerminal_firstJets w f h small reserve x (domain (sample hx))
  have rf := ops.frameReg.mono domain
  have re := ops.strengthReg.mono domain
  have factor : w.μ • (w.μ⁻¹ • w.Z) = w.Z := by rw [smul_smul,mul_inv_cancel₀ h.valid.μ_pos.ne',one_smul]
  have reg : ContDiffOn ℝ ∞ G O :=
    (h.nativeOldSmooth.add (factor ▸ h.displacementSmooth.const_smul w.μ)).mono domain
  have normal (x : X) (_ : x∈O) (t : Q) : frame x t ∈ firstJetNormal (fderiv ℝ G x) := by
    change actualPolarOperator _ _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have small₁ (x : X) (hx : x∈Z) := (motion x hx).1.trans (min_le_right lim (a/48))
  let one : Width := ⟨1,one_pos⟩
  obtain ⟨_,_,_,_,_,_,drift,_⟩ := firstBound 1 w.μ 1 one le_rfl le_rfl le_rfl h.valid.μ_pos small
    O Z openO sample G Gbar reg smoothV first small₁ frame strength rf re normal
    (fun t ht x hx ↦ by simpa only [Nat.sub_eq_zero_of_le ht,pow_zero] using high t (ht.trans (le_max_right _ _)) x hx)
    (fun i t ht x hx ↦ by simpa only [Nat.sub_eq_zero_of_le ht,pow_zero] using old i t (ht.trans (le_max_right _ _)) x hx)
  refine ⟨fun x hx ↦ by simpa only [one,one_pow,one_mul,mul_one] using! drift 1 le_rfl le_rfl x hx,?_⟩
  refine geometry b w.μ Δ ell eb b1 ed h.valid.μ_pos small O Z K openO sample compact body G Gbar reg smoothV
    (fun x hx ↦ ⟨first x hx,(lowH x hx).1.trans (le_max_left ..),(lowH x hx).2.trans (le_max_left ..)⟩)
    (fun x hx ↦ ⟨(motion x hx).1.trans (min_le_left ..),(motion x hx).2.1.trans (min_le_left ..),
      (motion x hx).2.2.trans (min_le_left ..)⟩) frame strength rf re normal ?_ ?_
    (fun t ht ↦ high t (ht.trans (le_max_left _ _))) (fun i t ht ↦ old i t (ht.trans (le_max_left _ _)))
    cG G₀ cg gram position det detSmooth minor
  · intro i x hx
    have z0 := unweight (cols i) 0 (Nat.zero_le _) x hx
    have z1 := unweight (cols i) 1 grade x hx
    exact ⟨(by simpa only [norm_iteratedFDeriv_zero] using! z0 : ‖ν i x‖≤Vr).trans (le_max_right ..),
      (by simpa only [norm_iteratedFDeriv_one] using! z1 : ‖fderiv ℝ (ν i) x‖≤Vr).trans (le_max_right ..)⟩
  · intro x hx t
    have s : ∀ v : Q, α*‖v‖≤‖normalHessianPair v (terminalShapeModel w f x)‖ := by
      rw [terminalShapeModel_read_complete]
      exact signed x hx
    have delta := terminal_shape_synthesis_eq w f h.valid.μ_pos x (ops.absorbs x (domain (sample hx))) t
    have atx := unweight err 0 (Nat.zero_le _) x hx
    have cost : ‖shapeResidual w f x‖ ≤ residual := by simpa only [norm_iteratedFDeriv_zero] using! atx
    erw [delta]
    exact complete_pair_floor t (shapeResidual w f x) (terminalShapeModel w f x) (s t) cost half

end Source
end CriticalEmbedding.Convergence
end
