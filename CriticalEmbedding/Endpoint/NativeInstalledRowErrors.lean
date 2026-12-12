import CriticalEmbedding.Endpoint.NativePacketPrices
import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedPulseBudget

/-!
# The two old-shape errors in the physical terminal window

Both arrays in the terminal metric estimate come from the same
preterminal vector-valued second form. In the presented chart the
state carries exactly one named axis for each ordinary and its
last pulse. The weak part of the terminal column annihilates this
whole fitted array. A named receiver reads its own old strength,
also when the corresponding site cutoff vanishes.
-/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Endpoint

open Function Set Filter Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.NativeCircleJets
open Installation.TerminalShapeBudget Installation.FirstJetClass Installation.PolarGap Installation.DonorGramJets
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09 CriticalEmbedding.NewBatch06 Correction.Phase1
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private abbrev OldWidth := {r : ℝ // 0<r}

section Rows

variable {n m N : ℕ} {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
  {Reg Ord Res Ax Mode Site Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]

/-- The actual preterminal array written on the ordinary and pulse
positions. These axes use the finite installation's last isometry. -/
def installedHeldArray (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (phase strength : Fin (m+1) → Eu n → ℝ) : Eu n → HeldShapeTensor n N :=
  heldChart Finset.univ strength phase (fun i x => terminalNamedAxis (L x) i)

private theorem sym_self_value (u : StrongDual ℝ (Eu n)) (a b : Eu n) :
    sym u u a b=u a*u b := by
  simp [sym,smul_eq_mul] <;> ring

/-- No inverse weight enters a named reading. The complete weak
normal and a zero-dimensional weak normal satisfy the same formula. -/
theorem installedHeldArray_pairings (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (phase strength : Fin (m+1) → Eu n → ℝ) (x : Eu n) :
    let H := installedHeldArray L phase strength x
    (∀ v : W x, normalHessianPair (terminalWeakReader (L x) v) H=0) ∧
    (∀ i, normalHessianPair (terminalNamedAxis (L x) i) H=
      strength i x • sym (fderiv ℝ (phase i) x) (fderiv ℝ (phase i) x)) := by
  intro H
  constructor
  · intro v
    ext a b : 2
    rw [normalHessianPair_apply]
    change inner ℝ (terminalWeakReader (L x) v) (heldChart _ _ _ _ x a b)=0
    rw [heldChart_apply,inner_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right,terminalWeak_named,mul_zero]
  · intro i
    ext a b : 2
    rw [normalHessianPair_apply]
    change inner ℝ (terminalNamedAxis (L x) i) (heldChart _ _ _ _ x a b)=_
    rw [heldChart_apply,inner_sum,Finset.sum_eq_single i]
    · rw [real_inner_smul_right,terminalNamedAxis_inner,if_pos rfl,mul_one]
      change _=strength i x*sym _ _ a b
      rw [sym_self_value]
      ring
    · intro j _ ne
      rw [real_inner_smul_right,terminalNamedAxis_inner,if_neg (Ne.symm ne),mul_zero]
    · simp

/-- All the model rows in the metric window follow from the same true
held array. Receiver coordinates range over every ambient basis vector.
The whole statement holds on and off the paid sites. -/
theorem carriedWindow_held_pairings (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m) (phase strength : Fin (m+1) → Eu n → ℝ)
    (physical : Eu n → Eu N) (initial : Window Reg (Label data) Donor Copy n N N) :
    let w := carriedTerminalWindow T data L receive pay phase strength physical initial
    let H := installedHeldArray L phase strength
    (∀ i y, normalHessianPair (w.main.column i (w.point y)) (H (w.point y))=w.model i y) ∧
    (∀ j y, normalHessianPair (w.donorColumn j y) (H (w.point y))=w.donorStrength j y • w.rank j y) := by
  intro w H
  constructor
  · rintro ⟨i,k⟩ y
    let x := w.point y
    let e := EuclideanSpace.basisFun (Fin N) ℝ k
    obtain ⟨weak,named⟩ := installedHeldArray_pairings L phase strength x
    cases i with
    | inl r =>
      change normalHessianPair (terminalWeakReader (L x) ((terminalWeakReader (L x)).toContinuousLinearMap.adjoint e)) (H x)=
        (0:ℝ) • sym 0 0
      refine (weak ((terminalWeakReader (L x)).toContinuousLinearMap.adjoint e)).trans ?_
      ext a b : 2
      change (0 : ℝ) = 0 * sym (0 : StrongDual ℝ (Eu n)) 0 a b
      exact (zero_mul _).symm
    | inr i =>
      let j := receive i.1
      let α := inner ℝ (terminalNamedAxis (L x) j) e
      change normalHessianPair (α • terminalNamedAxis (L x) j) (H x)=
        (α*strength j x) • sym (fderiv ℝ (phase j) x) (fderiv ℝ (phase j) x)
      rw [map_smul]
      change α • normalHessianPair (terminalNamedAxis (L x) j) (H x)=_
      rw [named,smul_smul]
  · intro j y
    exact (installedHeldArray_pairings L phase strength (w.point y)).2 (pay j).castSucc

end Rows

section ShapeScale

variable {J n N : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]

private theorem oldRow_eq_price {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J n : ℕ} {O S : Set (Eu n)} {f g : Eu n → X} {width : OldWidth} {R : ℝ}
    (opened : IsOpen O) (seen : S⊆O) (same : EqOn f g O) (paid : JetBudget J width O S g R) :
    JetBudget J width O S f R := by
  refine ⟨paid.1.congr (fun _ h => same h),paid.2.1,?_⟩
  intro j hj y hy
  rw [((same.eventuallyEq_of_mem (opened.mem_nhds (seen hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact paid.2.2 j hj y hy

/-- The rescaled, normalized old normal form has the same evaluation
as the physical normal form divided by the common slope. Projecting
both tensors first makes this true even for an arbitrary test vector. -/
theorem native_old_secondForm_read (physical : Eu n → Eu N) (c : Eu n) (s : OldWidth)
    (L : ℝ) (positive : 0<L) (y : Eu n) (smooth : ContDiffAt ℝ 2 physical (c+(s:ℝ) • y))
    (v : Eu N) (a b : Eu n) :
    (L*(s:ℝ))⁻¹*inner ℝ v (nativeSecondFormArray (nativePosition physical c s) y a b)=
      L⁻¹*inner ℝ v (nativeSecondFormArray physical (c+(s:ℝ) • y) a b) := by
  have df := nativePosition_fderiv physical c s y (smooth.differentiableAt (by norm_num))
  have hess := native_hessian_apply physical c s y a b smooth
  change (L*(s:ℝ))⁻¹*inner ℝ v ((firstJetNormal (fderiv ℝ (nativePosition physical c s) y)).starProjection
    (fderiv ℝ (fderiv ℝ (nativePosition physical c s)) y a b))=_
  rw [df,hess,map_smul,real_inner_smul_right]
  change _=L⁻¹*inner ℝ v ((firstJetNormal (fderiv ℝ physical (c+(s:ℝ) • y))).starProjection
    (fderiv ℝ (fderiv ℝ physical) (c+(s:ℝ) • y) a b))
  field_simp [positive.ne',s.property.ne']

set_option synthInstance.maxHeartbeats 300000

private theorem oldRow_native_eq (w : Window Reg Lab Donor Copy n N N)
    (physical : Eu n → Eu N) (H : Eu n → HeldShapeTensor n N) (L : ℝ) (hL : 0<L)
    (height : w.μ=L*(w.scale:ℝ)) (smooth : ∀ y∈w.domain, ContDiffAt ℝ 2 physical (w.point y))
    (col : Eu n → Eu N) (b : Eu n → Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
    (same : ∀ y∈w.domain, normalHessianPair (col y) (H (w.point y))=b y) :
    EqOn (fun y => normalizedNormalShapeRow w.μ (nativePosition physical w.center w.scale) col y - b y)
      (fun y => normalHessianPair (col y) (PulseStageMetricBudget.oldError physical L H (w.point y))) w.domain := by
  intro y hy
  ext a b' : 2
  have actual := native_old_secondForm_read physical w.center w.scale L hL y (smooth y hy) (col y) a b'
  have hmodel := congrArg (fun f : Eu n →L[ℝ] Eu n →L[ℝ] ℝ => f a b') (same y hy)
  change inner ℝ (col y) (H (w.point y) a b')=b y a b' at hmodel
  change w.μ⁻¹*inner ℝ (col y) (nativeSecondFormArray (nativePosition physical w.center w.scale) y a b')-b y a b'=
    inner ℝ (col y) ((L⁻¹ • nativeSecondFormArray physical (w.point y)-H (w.point y)) a b')
  rw [height]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,inner_sub_right,real_inner_smul_right,hmodel]
  exact congrArg (fun t : ℝ => t - b y a b') actual

private theorem oldRow_pair_price {A B G : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {O S : Set (Eu n)} (opened : IsOpen O) (obs : S ⊆ O)
    (L : A →L[ℝ] B →L[ℝ] G) (bound : ‖L‖ ≤ 1)
    (col : Eu n → A) (err : Eu n → B) (row : Eu n → G) (R cap : ℝ)
    (axis : JetBudget J nativeScale O S col R) (native : JetBudget J nativeScale O S err cap)
    (same : EqOn row (fun y => L (col y) (err y)) O) :
    JetBudget J nativeScale O S row (cap*((2:ℝ)^J*R)) := by
  have priced : JetBudget J nativeScale O S
      (fun y => L (col y) (err y)) ((2:ℝ)^J*R*cap) :=
    JetBudget.bilinear (X := Eu n) (A := A) (B := B) (G := G) opened obs L bound axis native
  exact (oldRow_eq_price opened obs same priced).le (mul_comm ((2:ℝ)^J*R) cap).le

/-- Arbitrary contraction of the physical old error. The native
window uses its original center, positive terminal scale and height
`L*s`; there is no inverse-radius factor in the final error. -/
theorem native_old_shape_row_budget (w : Window Reg Lab Donor Copy n N N)
    (physical : Eu n → Eu N) (H : Eu n → HeldShapeTensor n N) (L : ℝ) (hL : 0<L)
    (height : w.μ=L*(w.scale:ℝ)) (r : OldWidth) (small : (w.scale:ℝ)≤r)
    (U : Set (Eu n)) (opened : IsOpen w.domain) (obs : w.observations⊆w.domain)
    (points : MapsTo w.point w.domain U) (smooth : ∀ y∈w.domain, ContDiffAt ℝ 2 physical (w.point y))
    (col : Eu n → Eu N)
    (b : Eu n → Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
    (same : ∀ y∈w.domain, normalHessianPair (col y) (H (w.point y))=b y)
    (R cap : ℝ) (axis : JetBudget J nativeScale w.domain w.observations col R)
    (old : JetBudget J r U (w.point '' w.observations) (PulseStageMetricBudget.oldError physical L H) cap) :
    JetBudget J nativeScale w.domain w.observations
      (fun y => normalizedNormalShapeRow w.μ (nativePosition physical w.center w.scale) col y - b y)
      (cap*((2:ℝ)^J*R)) := by
  let err := PulseStageMetricBudget.oldError physical L H
  let row := fun y => normalizedNormalShapeRow w.μ (nativePosition physical w.center w.scale) col y - b y
  exact oldRow_pair_price (J := J) (A := Eu N) (B := Eu n →L[ℝ] Eu n →L[ℝ] Eu N)
    (G := Eu n →L[ℝ] Eu n →L[ℝ] ℝ) opened obs
    (normalHessianPair (X := Eu n) (H := Eu N))
    (by
      unfold normalHessianPair
      apply (ContinuousLinearMap.norm_precompR_le (Eu n) _).trans
      exact (ContinuousLinearMap.norm_precompR_le (Eu n) _).trans (norm_innerSL_le ℝ))
    col (err ∘ w.point) row R cap axis
    (lastPhysicalBudget_native w U r small points err cap old)
    (oldRow_native_eq w physical H L hL height smooth col b same)

end ShapeScale

section InstalledArray

variable {n d m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]

private theorem oldRow_phase_inChart (ψ : M → ℝ) (e : OpenPartialHomeomorph M (Eu n))
    (he : e∈IsManifold.maximalAtlas (IM n) ∞ M) (x : Eu n) (hx : x∈e.target)
    (smooth : MDifferentiableAt (IM n) 𝓘(ℝ,ℝ) ψ (e.symm x)) (a : Eu n) :
    mvfderiv (IM n) ψ (e.symm x) (inverseChartTangent e x a)=fderiv ℝ (ψ ∘ (e.symm : Eu n → M)) x a := by
  have df := mvfderiv_comp_apply x smooth
    ((contMDiffAt_symm_of_mem_maximalAtlas he hx).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm a)
  rw [mvfderiv_eq_fderiv] at df
  exact df.symm

/-- The last pulse is the last named axis, with its variable physical
strength. The finite prefixes have their own chart phases. Identification
of the tensor is made before pairing with any terminal coefficient. -/
theorem installedHeldArray_eq_pulseFitted (data : Recipe M m k)
    (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff (IM n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff (IM n) 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hn : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x≠0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → OldWidth) (h : Fin m → ℝ) (rp : OldWidth) (μp : ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (opened : IsOpen U) (inside : U⊆e.target)
    (ph : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (ps : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ data.pulsePhase) :
    let cols := actualGraphColumns data P u b δ hi door weak hn
    let F := Reference.referenceGraph u b δ
    let st := realize (n:=n) data cols F r h rp μp
    let inv := (e.symm : Eu n → M)
    let ctr := data.inChart e
    let bank := cols.inChart e
    let pre := ordinaryPrefix (n:=n) ctr bank (F ∘ inv) r h m
    let post := pulseStep (n:=n) ctr bank pre rp μp
    ∀ doors : ∀ i≤m, ProjectionDoor (n:=n) (st i).F (st (i+1)).F,
      (st m).InChart pre e U → (st (m+1)).InChart post e U →
      ContDiffOn ℝ ∞ pre.F U → ContDiffOn ℝ ∞ post.F U →
      let L := fun x => realizedTerminalSplit data P u b δ hu hb hi door weak hn hw unit r h rp μp doors (inv x)
      EqOn (installedHeldArray L (terminalHistoryPhase data inv) (terminalHistoryStrength data cols (st m) rp inv))
        (pulseFittedArray ctr bank pre rp μp) U := by
  intro cols F st inv ctr bank pre post doors before after preReg postReg L x hx
  let stP := pulseStep (n:=n) data cols (st m) rp μp
  have step : st (m+1)=stP := realize_pulse data cols F r h rp μp
  have chartPost : stP.InChart post e U := step ▸ after
  let tx := inverseChartTangent e x
  let pt := inv x
  have phase (i : Fin m) := (ph i pt).mdifferentiableAt (by simp)
  have pulse := (ps pt).mdifferentiableAt (by simp)
  have valid := actualGraphColumns_valid data P u b δ hu hb hi door weak hn hw unit
  have carry := realize_carries data cols F r h rp μp valid doors m
  have axes := (realizedTerminalSplit_registeredWeak data P u b δ hu hb hi door weak hn hw unit r h rp μp doors pt).2
  have axisOrd (i : Fin m) : terminalNamedAxis (L x) i.castSucc=stP.read (cols.measured i) pt :=
    (axes (some i)).trans (congrArg (fun s : State M (d+(m+1)) => s.read (cols.measured i) pt) step)
  have axisPulse : terminalNamedAxis (L x) (Fin.last m)=stP.read cols.spare pt :=
    (axes none).trans (congrArg (fun s : State M (d+(m+1)) => s.read cols.spare pt) step)
  ext a z : 2
  rw [inChart_pulseFittedArray data cols F (st m) pre rp μp e he U opened inside valid carry before chartPost
    preReg postReg x hx phase pulse a z]
  let term (i : Fin (m+1)) := (terminalHistoryStrength data cols (st m) rp inv i x*
    fderiv ℝ (terminalHistoryPhase data inv i) x a*fderiv ℝ (terminalHistoryPhase data inv i) x z) • terminalNamedAxis (L x) i
  have earlier (i : Fin m) : term i.castSucc=ordinaryRow data i pt (tx a) (tx z) • stP.read (cols.measured i) pt := by
    simp only [term,terminalHistoryPhase,terminalHistoryStrength,Fin.lastCases_castSucc]
    rw [axisOrd]
    unfold ordinaryRow
    rw [oldRow_phase_inChart _ e he x (inside hx) (phase i) a,oldRow_phase_inChart _ e he x (inside hx) (phase i) z] <;> rfl
  have radial : term (Fin.last m)=
      (pulseRow data pt (tx a) (tx z)*‖pulseK data cols (st m) (pt,(rp:ℝ)⁻¹*data.pulsePhase pt)‖) • stP.read cols.spare pt := by
    simp only [term,terminalHistoryPhase,terminalHistoryStrength,Fin.lastCases_last]
    rw [axisPulse]
    unfold pulseRow
    rw [oldRow_phase_inChart _ e he x (inside hx) pulse a,oldRow_phase_inChart _ e he x (inside hx) pulse z]
    congr 1
    dsimp only [pt,inv]
    ring
  change heldChart _ _ _ _ x a z=_
  rw [heldChart_apply]
  change (∑ i : Fin (m+1), term i)=_
  rw [Fin.sum_univ_castSucc,radial]
  simp only [earlier]
  change _=heldModel data cols stP m pt (tx a) (tx z)+_
  simp [heldModel] <;> rfl

end InstalledArray

section ReadPrices

variable {n N m J : ℕ} {Reg Lab Donor Copy Ord Res Ax Mode Site : Type*}
  [Fintype Reg] [Fintype Lab] [Fintype Donor] [Fintype Copy]
  {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private theorem oldRow_linear_test {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U S : Set (Eu n)} (opened : IsOpen U) (inside : S⊆U)
    (r : OldWidth) (test : V →L[ℝ] Y) (norm : ‖test‖≤1)
    {f : Eu n → V} {B : ℝ} (paid : JetBudget J r U S f B) :
    JetBudget J r U S (test ∘ f) B := by
  refine ⟨test.contDiff.comp_contDiffOn paid.1,paid.2.1,?_⟩
  intro i hi x hx
  have row := test.norm_iteratedFDeriv_comp_left (paid.1.contDiffAt (opened.mem_nhds (inside hx)))
    (show (i:ℕ∞ω)≤J by exact_mod_cast hi)
  exact (mul_le_mul_of_nonneg_left (row.trans (mul_le_of_le_one_left (norm_nonneg _) norm))
    (pow_nonneg r.property.le _)).trans (paid.2.2 i hi x hx)

/-- Apply each original physical transport to the indicated fixed
unit coordinate, directly at its own purchased width. -/
theorem native_packet_column_prices (w : Window Reg Lab Donor Copy n N N) (U : Set (Eu n))
    (opened : IsOpen U) (obs : w.observations⊆w.domain) (points : MapsTo w.point w.domain U) (ratio : w.t≤1)
    (main : w.mainPrices.Valid w.main J U w.observations w.center w.scale w.t) :
    ∀ i : Lab × Fin N, JetBudget J nativeScale w.domain w.observations
      (fun y => w.main.column i (w.point y)) (w.mainPrices.transport i.1) := by
  rintro ⟨i,k⟩
  let U₀ := w.point '' w.observations
  have seen : U₀⊆U := by rintro _ ⟨y,hy,rfl⟩; exact points (obs hy)
  let r := w.mainPrices.rTransport i
  let e := EuclideanSpace.basisFun (Fin N) ℝ k
  let ev : (Eu N →L[ℝ] Eu N) →L[ℝ] Eu N := ContinuousLinearMap.apply ℝ (Eu N) e
  have one : ‖ev‖≤1 := by
    apply ev.opNorm_le_bound zero_le_one
    intro A
    change ‖A e‖≤1*‖A‖
    simpa only [one_mul,show ‖e‖=1 from (EuclideanSpace.basisFun (Fin N) ℝ).norm_eq_one k,mul_one] using A.le_opNorm e
  have prev : JetBudget J r U U₀ (w.main.transport i) (w.mainPrices.transport i) :=
    ⟨(main.transports i).1.of_le (by exact_mod_cast Nat.le_succ J),(main.transports i).2.1,
      fun j hj x hx => (main.transports i).2.2 j (Nat.le.step hj) x hx⟩
  have fit : (w.scale:ℝ)≤r := by
    have h := (main.widths i).2.1.trans ratio
    simpa only [one_mul] using (div_le_iff₀ r.property).mp h
  exact lastPhysicalBudget_native w U r fit points _ _ (oldRow_linear_test opened seen r ev one prev)

/-- Price both actual error arrays from the one previous-scale error.
The error factor is installed once. The coefficient and donor prices
on the right hand sides depend only on old material prices. -/
theorem carriedWindow_old_shape_rows (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m) (phase strength : Fin (m+1) → Eu n → ℝ)
    (physical : Eu n → Eu N) (initial : Window Reg (Label H) Donor Copy n N N)
    (slope cap namedPrice : ℝ) (r : OldWidth) (U : Set (Eu n)) (opened : IsOpen U)
    (hL : 0<slope) (height : initial.μ=slope*(initial.scale:ℝ)) (fit : (initial.scale:ℝ)≤r)
    (domain : IsOpen initial.domain) (obs : initial.observations⊆initial.domain)
    (points : MapsTo initial.point initial.domain U) (ratio : initial.t≤1)
    (smooth : ∀ y∈initial.domain, ContDiffAt ℝ 2 physical (initial.point y))
    (old : JetBudget J r U (initial.point '' initial.observations)
      (PulseStageMetricBudget.oldError physical slope (installedHeldArray L phase strength)) cap)
    (axes : ∀ i : Fin m, JetBudget J r U (initial.point '' initial.observations)
      (fun x => terminalNamedAxis (L x) i.castSucc) namedPrice) :
    let v := carriedTerminalWindow T H L receive pay phase strength physical initial
    let w := withNativeTangentLift {v with
      eOld := cap
      mainError := fun i => (2:ℝ)^J*v.mainPrices.transport i.1
      donorError := fun _ => (2:ℝ)^J*namedPrice }
    w.mainPrices.Valid w.main J U w.observations w.center w.scale w.t →
      (∀ i, JetBudget J nativeScale w.domain w.observations
        (fun y => normalizedNormalShapeRow w.μ w.old (fun z => w.main.column i (w.point z)) y-w.model i y)
        (w.eOld*w.mainError i)) ∧
      (∀ j, JetBudget J nativeScale w.domain w.observations
        (fun y => normalizedNormalShapeRow w.μ w.old (w.donorColumn j) y-w.donorStrength j y • w.rank j y)
        (w.eOld*w.donorError j)) := by
  intro v w reg
  obtain ⟨main,donors⟩ := carriedWindow_held_pairings T H L receive pay phase strength physical initial
  let model := installedHeldArray L phase strength
  have col := native_packet_column_prices (J:=J) w U opened obs points ratio reg
  constructor
  · intro i
    exact native_old_shape_row_budget w physical model slope hL height r fit U domain obs points smooth
      (fun y => w.main.column i (w.point y)) (w.model i) (fun y _ => main i y)
      (w.mainPrices.transport i.1) cap (col i) old
  · intro j
    have paid := lastPhysicalBudget_native w U r fit points _ _ (axes (pay j))
    exact native_old_shape_row_budget w physical model slope hL height r fit U domain obs points smooth
      (w.donorColumn j) (fun y => w.donorStrength j y • w.rank j y) (fun y _ => donors j y)
      namedPrice cap paid old

end ReadPrices

section InstalledRows

variable {n d m k J : ℕ} {M Reg Ord Res Ax Mode Site Donor Copy : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  [Fintype Reg] [Fintype Donor] [Fintype Copy]

/-- The actual Family H7 budget supplies both terminal mixed-strain
errors, using only its final raw, named tuple and chart identity.
The phase and amplitude functions are those of this realization. -/
theorem realized_window_old_shape_rows (data : Recipe M m k)
    (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff (IM n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff (IM n) 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hn : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1) (unit : ∀ i x, data.weight i x≠0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → OldWidth) (rp : OldWidth) (slope : ℝ) (hL : 0<slope)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (opened : IsOpen U) (inside : U⊆e.target)
    (ph : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (data.phase i)) (ps : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (T : TerminalFourierData Reg Res Mode (Eu n) (fun x => normalSpace (I:=IM n) P (e.symm x)))
    (four : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (receive : Ax → Fin (m+1)) (pay : Donor → Fin m)
    (initial : Window Reg (Label four) Donor Copy n (d+(m+1)) (d+(m+1)))
    (height : initial.μ=slope*(initial.scale:ℝ)) (fit : (initial.scale:ℝ)≤rp)
    (od : IsOpen initial.domain) (obs : initial.observations⊆initial.domain)
    (points : MapsTo initial.point initial.domain U) (ratio : initial.t≤1) (cap C : ℝ) :
    let cols := actualGraphColumns data P u b δ hi door weak hn
    let F := Reference.referenceGraph u b δ
    let heights := fun i => slope*(r i:ℝ)
    let μp := slope*(rp:ℝ)
    let st := realize (n:=n) data cols F r heights rp μp
    let inv := (e.symm : Eu n → M)
    let ctr := data.inChart e
    let bank := cols.inChart e
    let pre := ordinaryPrefix (n:=n) ctr bank (F ∘ inv) r heights m
    let post := pulseStep (n:=n) ctr bank pre rp μp
    let menu := ordinaryInventory bank (fun j x => ctr.weight j x • bank.weak j x)
    ∀ doors : ∀ i≤m, ProjectionDoor (n:=n) (st i).F (st (i+1)).F,
      (st m).InChart pre e U → (st (m+1)).InChart post e U → ContDiffOn ℝ ∞ pre.F U → ContDiffOn ℝ ∞ post.F U →
      JetBudget (J+1) rp U U (PulseStageMetricBudget.oldError post.F slope (pulseFittedArray ctr bank pre rp μp)) cap →
      (∀ j, ContDiffOn ℝ ∞ (post.read (menu j)) U ∧ WeightedJetBound (J+1) rp U (post.read (menu j)) C ∧
        ∀ x∈U, post.read (menu j) x∈firstJetNormal (fderiv ℝ post.F x)) →
      let L := fun x => realizedTerminalSplit data P u b δ hu hb hi door weak hn hw unit r heights rp μp doors (inv x)
      let v := carriedTerminalWindow T four L receive pay (terminalHistoryPhase data inv)
        (terminalHistoryStrength data cols (st m) rp inv) ((st (m+1)).F ∘ inv) initial
      let w := withNativeTangentLift {v with
        eOld := cap
        mainError := fun i => (2:ℝ)^J*v.mainPrices.transport i.1
        donorError := fun _ => (2:ℝ)^J*C }
      w.mainPrices.Valid w.main J U w.observations w.center w.scale w.t →
        (∀ i, JetBudget J nativeScale w.domain w.observations
            (fun y => normalizedNormalShapeRow w.μ w.old (fun z => w.main.column i (w.point z)) y-w.model i y)
            (w.eOld*w.mainError i)) ∧
        (∀ j, JetBudget J nativeScale w.domain w.observations
            (fun y => normalizedNormalShapeRow w.μ w.old (w.donorColumn j) y-w.donorStrength j y • w.rank j y)
            (w.eOld*w.donorError j)) := by
  intro cols F heights μp st inv ctr bank pre post menu doors before after regular smooth paid inventory L v w reg
  let physical := (st (m+1)).F ∘ inv
  let φ := terminalHistoryPhase data inv
  let σ := terminalHistoryStrength data cols (st m) rp inv
  have seen : initial.point '' initial.observations⊆U := by rintro _ ⟨y,hy,rfl⟩; exact points (obs hy)
  have fitted := installedHeldArray_eq_pulseFitted data P u b δ hu hb hi door weak hn hw unit r heights rp μp e he U
    opened inside ph ps doors before after regular smooth
  have budget := inChart_fittedBudget (J:=J) rp slope cap U (initial.point '' initial.observations) opened seen
    physical post.F (installedHeldArray L φ σ) (pulseFittedArray ctr bank pre rp μp) after.map_eq fitted paid
  have physReg : ContDiffOn ℝ ∞ physical U := smooth.congr (fun _ hx => after.map_eq hx)
  apply carriedWindow_old_shape_rows T four L receive pay φ σ physical initial slope cap C rp U opened hL height fit
    od obs points ratio (fun y hy => (physReg.contDiffAt (opened.mem_nhds (points hy))).of_le (by simp)) budget _ reg
  intro i
  let field := post.read (bank.measured i)
  have pair (x : Eu n) (hx : x∈U) : terminalNamedAxis (L x) i.castSucc=field x := by
    have col := (realizedTerminalSplit_registeredWeak data P u b δ hu hb hi door weak hn hw unit
      r heights rp μp doors (inv x)).2 (some i)
    exact col.trans (congrArg (fun A : Eu (d+(m+1)) →L[ℝ] Eu (d+(m+1)) => A (cols.measured i (inv x)))
      (after.operator_eq hx))
  have row := inventory (.inl i)
  exact oldRow_eq_price (f := fun x => terminalNamedAxis (L x) i.castSucc) (g := field)
    opened seen (fun ⦃x⦄ hx => pair x hx)
    ⟨row.1.of_le (by simp),row.2.1.1,fun j hj x hx => row.2.1.2 j (Nat.le.step hj) x (seen hx)⟩

end InstalledRows

section FinitePosition

open CriticalEmbedding.ThirdBatch07.MaskedFourModeFinitePosition

variable {n d N J : ℕ} {Reg Lab Donor Copy : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]

private theorem oldRow_const_budget {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) (B : ℝ) (bound : ‖v‖≤B) (J : ℕ) (r : OldWidth) (O S : Set (Eu n)) :
    JetBudget J r O S (fun _ => v) B := by
  refine ⟨contDiffOn_const,(norm_nonneg v).trans bound,?_⟩
  intro j _ x _
  cases j with
  | zero => simpa using bound
  | succ j =>
    simpa only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j),Pi.zero_apply,norm_zero,mul_zero] using
      (norm_nonneg v).trans bound

private theorem oldRow_priced_width (s r : OldWidth) {t : ℝ} (ratio : (s:ℝ)/(r:ℝ)≤t) (upper : t≤1) :
    (s:ℝ)≤r := by simpa only [one_mul] using (div_le_iff₀ r.property).mp (ratio.trans upper)

/-- The coefficient uses the physical acceleration before applying
the main transport, as required in the terminal mixed term. Apply the
finite-position estimate to the identity on the input space, then
evaluate the same primitive against each original unit coordinate.
The constants precede all widths and all material states. -/
theorem native_terminal_coefficient_prices
    (J : ℕ) (φ : Lab → Eu n → ℝ) (K U : Set (Eu n)) (compact : IsCompact K)
    (opened : IsOpen U) (inside : K⊆U) (smooth : ∀ i, ContDiffOn ℝ ∞ (φ i) U) :
    ∃ H : Lab → ℝ, (∀ i, 0<H i) ∧
      ∀ w : Window Reg Lab Donor Copy n d N, w.main.phase=φ →
      IsOpen w.domain → w.observations⊆w.domain → MapsTo w.point w.domain U →
      MapsTo w.point w.observations K → (w.scale:ℝ)≤1 → w.t≤1 →
      w.mainPrices.Valid w.main J U w.observations w.center w.scale w.t →
      ∀ i : Lab × Fin d, JetBudget J nativeScale w.domain w.observations
        (w.main.coefficient i w.center w.scale) (H i.1*w.mainPrices.mask i.1*w.mainPrices.accel i.1) := by
  choose H positive priced using fun i => exists_masked_fourModePrimitive_finite_position_budget (d:=d) (N:=d)
    J (φ i) K U compact opened inside (smooth i)
  refine ⟨H,positive,?_⟩
  intro w phases domain seen points obs short fast prices
  rintro ⟨i,k⟩
  let pr := w.mainPrices
  let I := ContinuousLinearMap.id ℝ (Eu d)
  have nI : ‖I‖≤1 := I.opNorm_le_bound zero_le_one (fun x => by simp [I])
  have validId := oldRow_const_budget (n:=n) I 1 nI (J+1) w.scale U (w.point '' w.observations)
  have buy := priced i (pr.mask i) 1 (pr.accel i) w.center w.scale (pr.rMask i) w.scale (pr.rAccel i) short
    (oldRow_priced_width _ _ (prices.widths i).1 fast) le_rfl (oldRow_priced_width _ _ (prices.widths i).2.2 fast)
    w.domain w.observations (w.main.mask i) (fun _ => I) (w.main.accel i) domain seen points obs
    (prices.masks i) validId (prices.accelerations i) 0
  let prim := fun y => w.main.mask i (w.point y) • harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
    (w.main.accel i (w.point y)).1 (w.main.accel i (w.point y)).2 (nativePhase (w.main.phase i) w.center w.scale y)
  let B := H i*pr.mask i*pr.accel i
  have point_eq (y : Eu n) : w.point y = w.center + (w.scale:ℝ) • y := rfl
  have actual : JetBudget (J+1) nativeScale w.domain w.observations prim B := by
    simp only [prim,B,phases,point_eq]
    simp only [I,zero_add,ContinuousLinearMap.id_apply,mul_one] at buy
    exact buy
  let a := EuclideanSpace.basisFun (Fin d) ℝ k
  let read := innerSL ℝ a
  have one : ‖read‖≤1 := by
    apply read.opNorm_le_bound zero_le_one
    intro z
    simpa only [read,innerSL_apply_apply,show ‖a‖=1 from (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one k,
      one_mul] using norm_inner_le_norm a z
  have value := oldRow_linear_test domain seen nativeScale read one
    (show JetBudget J nativeScale w.domain w.observations prim B from
      ⟨actual.1.of_le (by exact_mod_cast Nat.le_succ J),actual.2.1,fun j hj y hy => actual.2.2 j (Nat.le.step hj) y hy⟩)
  apply oldRow_eq_price (f := w.main.coefficient (i,k) w.center w.scale)
    (g := read ∘ prim) domain seen _ value
  intro y _
  change _=inner ℝ a (w.main.mask i (w.point y) • _)
  rw [real_inner_smul_right] <;> rfl

/-- The actual transported packet position is differentiable from the
same pre-paid slow slots. This uses the finite-position theorem again
with the true transport, which can have a nontrivial kernel. -/
theorem native_terminal_position_regular (w : Window Reg Lab Donor Copy n d N) (J : ℕ)
    (K U : Set (Eu n)) (compact : IsCompact K) (opened : IsOpen U) (inside : K⊆U)
    (φ : ∀ i, ContDiffOn ℝ ∞ (w.main.phase i) U) (domain : IsOpen w.domain) (seen : w.observations⊆w.domain)
    (points : MapsTo w.point w.domain U) (obs : MapsTo w.point w.observations K)
    (short : (w.scale:ℝ)≤1) (upper : w.t≤1)
    (prices : w.mainPrices.Valid w.main J U w.observations w.center w.scale w.t) :
    ContDiffOn ℝ (J+1:ℕ) (w.main.position w.center w.scale) w.domain := by
  let pr := w.mainPrices
  unfold MainPacket.position
  apply ContDiffOn.sum
  intro i _
  obtain ⟨_,_,buy⟩ := exists_masked_fourModePrimitive_finite_position_budget (d:=d) (N:=N)
    J (w.main.phase i) K U compact opened inside (φ i)
  have height := buy (pr.mask i) (pr.transport i) (pr.accel i) w.center w.scale
    (pr.rMask i) (pr.rTransport i) (pr.rAccel i) short
    (oldRow_priced_width _ _ (prices.widths i).1 upper) (oldRow_priced_width _ _ (prices.widths i).2.1 upper)
    (oldRow_priced_width _ _ (prices.widths i).2.2 upper) w.domain w.observations (w.main.mask i) (w.main.transport i)
    (w.main.accel i) domain seen points obs (prices.masks i) (prices.transports i) (prices.accelerations i) 0
  have regular := height.1
  try simp only [zero_add] at regular
  exact regular

private theorem oldRow_eventPhase_regular (p : MainPacket Reg Lab n d N) (U : Set (Eu n))
    (phase : ∀ i, ContDiffOn ℝ ∞ (p.phase i) U) : ∀ o, ContDiffOn ℝ ∞ (p.eventPhase o) U := by
  have slowMul (y : Eu n) (z : ℤ) (i : Lab) :
      p.slow y ((z : Reg → ℤ) * p.row i) = (z : ℝ) * p.slow y (p.row i) := by
    simpa only [zsmul_eq_mul] using
      (show p.slow y (z • p.row i) = z • p.slow y (p.row i) by rw [map_zsmul])
  rintro (⟨⟨⟨i,h⟩,⟨j,k⟩⟩,ch⟩|⟨⟨i,h⟩,side⟩)
  · let a : ℝ := TerminalFourierData.harmonicOrder h
    let b : ℝ := (rightChannelSign ch * TerminalFourierData.harmonicOrder k : ℤ)
    have eqn : p.eventPhase (.inl (((i,h),(j,k)),ch))=a • p.phase i+b • p.phase j := by
      funext y
      change p.slow y (![TerminalFourierData.harmonicOrder h • p.row i-TerminalFourierData.harmonicOrder k • p.row j,
        TerminalFourierData.harmonicOrder h • p.row i+TerminalFourierData.harmonicOrder k • p.row j,
        TerminalFourierData.harmonicOrder h • p.row i-TerminalFourierData.harmonicOrder k • p.row j,
        TerminalFourierData.harmonicOrder h • p.row i+TerminalFourierData.harmonicOrder k • p.row j] ch)=_
      fin_cases ch <;> simp [MainPacket.phase,a,b,rightChannelSign,Pi.smul_apply,zsmul_eq_mul,sub_eq_add_neg,slowMul]
    rw [eqn]
    exact ((phase i).const_smul a).add ((phase j).const_smul b)
  · have eqn : p.eventPhase (.inr ((i,h),side))=(TerminalFourierData.harmonicOrder h : ℝ) • p.phase i := by
      funext x
      change p.slow x (TerminalFourierData.harmonicOrder h • p.row i)=_
      rw [map_zsmul]
      simp only [MainPacket.phase,zsmul_eq_mul,Pi.smul_apply,smul_eq_mul]
    rw [eqn]
    change ContDiffOn ℝ ∞ (fun y => (TerminalFourierData.harmonicOrder h : ℝ) • p.phase i y) U
    exact (phase i).const_smul (TerminalFourierData.harmonicOrder h : ℝ)

/-- Unfold the signed sum of the actual donors. Each paid occurrence
uses its own angular row and original copy amount. Differentiability
of the combined normal displacement now follows on the open window. -/
theorem native_terminal_normal_regular (w : Window Reg Lab Donor Copy n d N) (J : ℕ)
    (K U : Set (Eu n)) (compact : IsCompact K) (opened : IsOpen U) (inside : K⊆U)
    (φ : ∀ i, ContDiffOn ℝ ∞ (w.main.phase i) U) (domain : IsOpen w.domain) (seen : w.observations⊆w.domain)
    (points : MapsTo w.point w.domain U) (obs : MapsTo w.point w.observations K)
    (short : (w.scale:ℝ)≤1) (upper : w.t≤1)
    (prices : w.mainPrices.Valid w.main J U w.observations w.center w.scale w.t)
    (charges : ∀ e, ContDiffOn ℝ (J+1:ℕ) (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) U)
    (columns : ∀ j, ContDiffOn ℝ (J+1:ℕ) (w.donorColumn j) w.domain) :
    DifferentiableOn ℝ w.normal w.domain := by
  classical
  have affine : ContDiff ℝ ∞ w.point := contDiff_const.add (contDiff_id.const_smul _)
  have position := native_terminal_position_regular w J K U compact opened inside φ domain seen points obs short upper prices
  have phase := oldRow_eventPhase_regular w.main U φ
  have wave (evt : MainPacket.Event Lab d) : ContDiffOn ℝ (J+1:ℕ) (w.main.carrier evt w.center w.scale) w.domain := by
    let f := nativePhase (w.main.eventPhase evt) w.center w.scale
    have angle : ContDiffOn ℝ ∞ f w.domain := contDiffOn_const.mul ((phase evt).comp affine.contDiffOn points)
    change ContDiffOn ℝ (J+1:ℕ) (fun y => if MainPacket.eventSine evt then Real.sin (f y) else Real.cos (f y)) _
    cases MainPacket.eventSine evt
    · exact angle.cos.of_le (by simp)
    · exact angle.sin.of_le (by simp)
  have donor (j : Donor) : ContDiffOn ℝ (J+1:ℕ) (w.b j) w.domain := by
    change ContDiffOn ℝ _ (fun y => ∑ e : w.plan.Entry, if w.plan.payName e=j then
      w.plan.slowCharge (w.main.amplitude w.receiverSize) e (w.point y)*w.main.carrier e.1 w.center w.scale y else 0) _
    apply ContDiffOn.sum
    intro e _
    by_cases same : w.plan.payName e=j
    · simp only [if_pos same]
      exact ((charges e).comp (affine.of_le (by simp)).contDiffOn points).mul (wave e.1)
    · simp only [if_neg same]
      exact contDiffOn_const
  have strong : ContDiffOn ℝ (J+1:ℕ) (fun y => ∑ j : Donor, w.b j y • w.donorColumn j y) w.domain :=
    ContDiffOn.sum fun j _ => (donor j).smul (columns j)
  exact (position.add (strong.const_smul ((2*w.C)⁻¹))).differentiableOn (by simp)

end FinitePosition

section PaidMaterialInputs

variable {n d m k : ℕ} {M Reg Ord Res Ax Mode Site Donor Copy : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  [Fintype Reg] [Fintype Donor] [Fintype Copy]

/-- The two packet-price inputs for the full window are produced on
one and the same chart. Every residual measurement below is taken
on the original horizontal seed at the preterminal width. The
weak test vectors, raw chart map and all vertical columns are fixed by
the history and its actual final operator. -/
theorem realized_window_packet_prices (J : ℕ) (B a C : ℝ) (ha : 0<a) (hC : 0≤C)
    (data : Recipe M m k) (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff (IM n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff (IM n) 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) u x))
    (hP : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) P x)) (door : ProjectionDoor (n:=n) P u)
    (weak : Fin k → M → Eu d) (hn : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1) (unit : ∀ i x, data.weight i x≠0 → inner ℝ (weak i x) (weak i x)=1)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (K U : Set (Eu n)) (compact : IsCompact K) (opened : IsOpen U) (inside : K⊆U) (chart : U⊆e.target)
    (T : TerminalFourierData Reg Res Mode (Eu n) (fun x => normalSpace (I:=IM n) P (e.symm x)))
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (resMask : ∀ i : ↥H.residual, ContDiffOn ℝ ∞ (H.residualMask i) U)
    (cut : ∀ i : MasterEntry H, ContDiffOn ℝ ∞ (H.cutoff i.2.1) U) (recv : Ax → Fin (m+1)) (pay : Donor → Fin m) :
    ∃ proj>0, ∃ mask : Label H → ℝ,
      ∀ (r : Fin m → OldWidth) (height : Fin m → ℝ) (rp : OldWidth) (μp : ℝ), (rp:ℝ)≤1 →
        let inv := (e.symm : Eu n → M)
        let N := d+(m+1)
        let cols := actualGraphColumns data P u b δ hi door weak hn
        let F := Reference.referenceGraph u b δ
        let st := realize (n:=n) data cols F r height rp μp
        let horizontal := fun x => graphHorizontalReader (m+1) (horizontalPolarReader P u door (inv x))
        let ctr := data.inChart e
        let bank := cols.inChart e
        let menu := ordinaryInventory bank (fun j x => ctr.weight j x • bank.weak j x)
        ∀ (doors : ∀ i≤m, ProjectionDoor (n:=n) (st i).F (st (i+1)).F)
          (post : State (Eu n) N), (st (m+1)).InChart post e U →
          ContDiffOn ℝ ∞ post.F U → (∀ x∈U, fderiv ℝ post.F x∈firstJets B a) →
          WeightedJetBound (J+2) rp U (fderiv ℝ post.F) C →
          (∀ j, ContDiffOn ℝ ∞ (post.read (menu j)) U ∧ WeightedJetBound (J+1) rp U (post.read (menu j)) C ∧
            ∀ x∈U, post.read (menu j) x∈firstJetNormal (fderiv ℝ post.F x)) →
          ∀ (start : Window Reg (Label H) Donor Copy n N N), IsOpen start.domain → start.observations⊆start.domain →
            MapsTo start.point start.domain U → MapsTo start.point start.observations K → (start.scale:ℝ)≤rp →
            (start.scale:ℝ)/(rp:ℝ)≤start.t →
            let S := start.point '' start.observations
            let L := fun x => realizedTerminalSplit data P u b δ hu hb hi door weak hn hw unit r height rp μp doors (inv x)
            let bare := carriedTerminalWindow T H L recv pay (terminalHistoryPhase data inv)
              (terminalHistoryStrength data cols (st m) rp inv) ((st (m+1)).F ∘ inv) start
            ∀ (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ),
              (∀ (i : ↥H.residual) (s : Bool × Fin 2), JetBudget (J+1) rp U S
                (post.read (fun x => horizontal x (if s.1 then T.sinAccel i x s.2 else T.cosAccel i x s.2))) (slots i s)) →
              (∀ o, JetBudget (J+1) rp U S (bare.main.paidCovector bare.plan bare.receiverSize bare.receiverFirst o) (cov o)) →
              let inversePrice := 2^(J+1)*C*GlobalEmbedding.Continuation.slowInverseMajorant (a^2)⁻¹ (2 ^ (J+1) * (C : ℝ) ^ 2) (J+1)
              let w := withNativeTangentLift {bare with
                mainPrices := nativeMainPrices H rp mask slots C proj J N m
                tangentPrices := nativeTangentPrices (n:=n) rp cov inversePrice
                oldPrice := C }
              w.mainPrices.Valid w.main J U w.observations w.center w.scale w.t ∧
                w.tangentPrices.Valid w.tangent J U w.observations w.center w.scale w.t := by
  let Msk : Label H → Eu n → ℝ := Sum.elim (fun j : ↥H.residual => H.residualMask j) (fun j : MasterEntry H => H.cutoff j.2.1)
  have smooth (j : Label H) : ContDiffOn ℝ ∞ (Msk j) U := by
    cases j with
    | inl i => exact resMask i
    | inr i => exact cut i
  obtain ⟨mask,_,maskBill⟩ := fixed_packet_field_prices Msk K U compact opened inside smooth (J+1)
  obtain ⟨proj,hproj,main⟩ := nativeMainPrices_valid (n:=n) (N:=d+(m+1)) (m:=m)
    (W:=fun x => normalSpace (I:=IM n) P (e.symm x)) (Reg:=Reg) (Ord:=Ord) (Res:=Res) (Ax:=Ax)
    (Mode:=Mode) (Site:=Site) J B a C ha hC
  refine ⟨proj,hproj,mask,?_⟩
  intro r height rp μp short inv N cols F st horizontal ctr bank menu doors post after postReg gap df inventory
    start od obs points inK fit ratio S L bare slots cov extra covBill inversePrice w
  have seenU : S⊆U := by rintro _ ⟨y,hy,rfl⟩; exact points (obs hy)
  have seenK : S⊆K := by rintro _ ⟨y,hy,rfl⟩; exact inK hy
  have reads := realizedPacket_material_readings data P u b δ hu hb hi hP door weak hn hw unit r height rp μp e he
    U opened chart post postReg B a ha gap doors after
  let axes := fun i => post.read (packetNamedSeed cols i ∘ inv)
  have paid (i : Fin (m+1)) : JetBudget (J+1) rp U S (axes i) C := by
    let all := native_named_inventory_price (J:=J+1) post bank (fun j x => ctr.weight j x • bank.weak j x)
      rp U S seenU C inventory
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have last := all (Fin.last m)
      simp only [axes,packetNamedSeed,Fin.lastCases_last] at last ⊢
      exact last
    · have prior := all j.castSucc
      simp only [axes,packetNamedSeed,Fin.lastCases_castSucc] at prior ⊢
      exact prior
  constructor
  · exact main rp U opened w.center w.scale w.observations w.t ratio seenU T H L recv post postReg gap df reads.2.1
      axes reads.1 paid (fun x => (horizontal x).toContinuousLinearMap) reads.2.2.2 mask slots
      (maskBill rp short U S Subset.rfl seenK) extra
  · exact nativeTangentPrices_valid (J:=J) bare (st (m+1)) post e he U opened chart after postReg
      od obs points rp fit ratio B a C ha hC gap df cov covBill

/-- The earlier real pulse mark in the above array uses precisely
A37's carried radial estimate. It has a spatial cost and an earlier
phase cost on the actual material interval. -/
theorem installed_last_strength_scale_budget [CompactSpace M]
    (data : Recipe M m k) (cols : InitialColumns M (d+(m+1)) m k) (F : M → Eu (d+(m+1)))
    (valid : cols.Valid (n:=n) data F) (spare : ContMDiff (IM n) 𝓘(ℝ,Eu (d+(m+1))) ∞ cols.spare)
    (wt : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (data.weight i))
    (weak : ∀ i, ContMDiff (IM n) 𝓘(ℝ,Eu (d+(m+1))) ∞ (fun x => data.weight i x • cols.weak i x))
    (amp : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ data.pulseAmplitude) (ph : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (foot : Eu n → M) (K U : Set (Eu n)) (compact : IsCompact K) (inside : K⊆U) (opened : IsOpen U)
    (hf : ContMDiffOn (IM n) (IM n) ∞ foot U) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ η>0, ∃ limit>0, ∀ (st : State M (d+(m+1))), Carries (n:=n) F st →
      ∀ (rp s : OldWidth), (s:ℝ)<limit → (s:ℝ)/(rp:ℝ)<limit → ∀ x∈K,
        let a := terminalHistoryStrength data cols st rp foot (Fin.last m)
        DifferentiableAt ℝ a x ∧ (s:ℝ)*‖fderiv ℝ a x‖≤(s:ℝ)*A+((s:ℝ)/(rp:ℝ))*B ∧
          (s:ℝ)*A+((s:ℝ)/(rp:ℝ))*B<η := by
  obtain ⟨A,B,hA,hB,width⟩ := SignedPencils.P04.registered_carried_pulse_scale_budget
    data cols F valid spare wt weak amp ph foot K U compact inside opened hf
  refine ⟨A,B,hA,hB,?_⟩
  intro η hη
  obtain ⟨lim,hlim,paid⟩ := width η hη
  refine ⟨lim,hlim,?_⟩
  intro st carry rp s small ratio x hx
  simpa only [terminalHistoryStrength,Fin.lastCases_last,div_eq_inv_mul] using
    paid st carry rp s rp.property s.property small ratio x hx

end PaidMaterialInputs

private theorem installedRow_charge_bounds {Reg Lab Donor Copy : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {t p q : ℕ}
    (w : Window Reg Lab Donor Copy t p q) (J : ℕ) (K U : Set (Eu t))
    (initial : MainPacket.Event Lab p → ℝ)
    (inK : MapsTo w.point w.observations K)
    (costs : ∀ e : w.plan.Entry, w.amplitudePrice e ≤ initial e.1)
    (paid : ∀ e : w.plan.Entry,
      ContDiffOn ℝ (J+1:ℕ) (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) U ∧
      (∀ x∈K, |w.plan.slowCharge (w.main.amplitude w.receiverSize) e x| ≤ w.amplitudePrice e) ∧
      ∀ j≤J+1, ∀ x∈K, (w.amplitudeWidth e:ℝ)^j *
        ‖iteratedFDeriv ℝ j (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) x‖ ≤ w.amplitudePrice e) :
    (∀ e, ContDiffOn ℝ (J+1:ℕ) (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) U) ∧
    (∀ e x, x ∈ w.point '' w.observations →
      |w.plan.slowCharge (w.main.amplitude w.receiverSize) e x| ≤ initial e.1) ∧
    (∀ e j, 1 ≤ j → j ≤ J+1 → ∀ x ∈ w.point '' w.observations,
      (w.amplitudeWidth e:ℝ)^j *
        ‖iteratedFDeriv ℝ j (w.plan.slowCharge (w.main.amplitude w.receiverSize) e) x‖ ≤ w.amplitudePrice e) := by
  have seen : w.point '' w.observations ⊆ K := by
    rintro _ ⟨y,hy,rfl⟩
    exact inK hy
  exact ⟨fun e => (paid e).1,
    fun e x hx => ((paid e).2.1 x (seen hx)).trans (costs e),
    fun e j _ hj x hx => (paid e).2.2 j hj x (seen hx)⟩

private abbrev installedRow_paid {Reg Lab Donor Copy : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {t p q : ℕ}
    (v : Window Reg Lab Donor Copy t p q) : Prop :=
  (∀ y∈v.domain, ∀ i j, y∈tsupport (v.main.mask i ∘ v.point) → y∈tsupport (v.b j) →
    ∀ u, Inner.inner ℝ (v.main.transport i (v.point y) u) (v.donorColumn j y)=0) ∧
  (∀ evt y, y∈v.domain → v.main.amplitude v.receiverSize evt (v.point y)≠0 →
    ∑ c, v.plan.partition evt c (v.point y)=1) ∧
  (∀ evt c y, y∈v.domain → v.plan.partition evt c (v.point y)*v.main.amplitude v.receiverSize evt (v.point y)≠0 →
    (v.plan.scheme evt c).Firsts (fun j => v.donorFirst j (v.point y))
      (v.main.firstLeft v.receiverFirst evt (v.point y)) (v.main.firstRight v.receiverFirst evt (v.point y))
      (v.main.angularFirst evt (v.point y)) (v.plan.shiftFirst evt c (v.point y))
      (v.plan.baseFirst evt c (v.point y)) (v.plan.stepFirst evt c (v.point y))) ∧
  (∀ j y, y∈v.domain → v.b j y*(v.C-v.donorStrength j y)=0)

private theorem installedRow_transfer {X Y : Type*} (P : X → Y → Prop)
    {x x' : X} {y y' : Y} (hx : x = x') (hy : y = y') (h : P x y) : P x' y' :=
  (congrArg (fun a => P a y') hx).mp ((congrArg (P x) hy).mp h)

private theorem installedRow_reserve_positive (B a : ℝ) (ha : 0<a) (j : ℕ) :
    0 < (ordinaryReserves B a j).2 := by
  induction j with
  | zero => exact ha
  | succ j ih => exact half_pos ih

private theorem installedRow_phase_pull {X : Type*} {m q t : ℕ}
    (data : Recipe X m q) (inv : Eu t → X) (Φ : X → Fin (m+1) → ℝ)
    (ordinary : ∀ j x, data.phase j x = Φ x j.castSucc)
    (pulse : ∀ x, data.pulsePhase x = Φ x (Fin.last m)) :
    (fun i => (fun x => Φ x i) ∘ inv) = terminalHistoryPhase data inv := by
  funext i
  refine Fin.lastCases (motive := fun a => (fun x => Φ x a) ∘ inv = terminalHistoryPhase data inv a)
    ?_ (fun j => ?_) i
  · rw [terminalHistoryPhase, Fin.lastCases_last]
    exact funext fun x => (pulse (inv x)).symm
  · rw [terminalHistoryPhase, Fin.lastCases_castSucc]
    exact funext fun x => (ordinary j (inv x)).symm

private theorem installedRow_size_pull {X : Type*} {m q t p : ℕ}
    (data : Recipe X m q) (cols : InitialColumns X (p+(m+1)) m q)
    (pre : State X (p+(m+1))) (rp : OldWidth) (inv : Eu t → X)
    (unit : data.pulseAmplitude = (fun _ => 1)) :
    let rad := fun x : X => ‖pulseK data cols pre (x,(rp:ℝ)⁻¹*data.pulsePhase x)‖
    let paid (i : Fin (m+1)) : X → ℝ := Fin.lastCases rad data.amplitude i
    (fun i => paid i ∘ inv) = terminalHistoryStrength data cols pre rp inv := by
  intro rad paid
  funext i
  refine Fin.lastCases (motive := fun a => paid a ∘ inv = terminalHistoryStrength data cols pre rp inv a)
    ?_ (fun j => ?_) i
  · funext x
    simp only [paid, Function.comp_apply, terminalHistoryStrength, Fin.lastCases_last, unit, one_mul] <;> rfl
  · simp only [paid, terminalHistoryStrength, Fin.lastCases_castSucc] <;> rfl

private theorem installedRow_axis_price {X : Type*} {t p J : ℕ}
    (actual : State X p) (post : State (Eu t) p) (inv : Eu t → X)
    (v : X → Eu p) (axis : Eu t → Eu p)
    {U S : Set (Eu t)} {rp : OldWidth} {C : ℝ}
    (opened : IsOpen U) (seen : S⊆U)
    (op : EqOn (actual.G ∘ inv) post.G U)
    (read : ∀ x, axis x = actual.read v (inv x))
    (reg : ContDiffOn ℝ ∞ (post.read (v ∘ inv)) U)
    (bill : WeightedJetBound J rp U (post.read (v ∘ inv)) C) :
    JetBudget J rp U S axis C := by
  have same : EqOn axis (post.read (v ∘ inv)) U := by
    intro x hx
    exact (read x).trans (congrArg (fun A : Eu p →L[ℝ] Eu p => A (v (inv x))) (op hx))
  exact oldRow_eq_price opened seen same
    ⟨reg.of_le (by simp),bill.1,fun j hj x hx => bill.2 j hj x (seen hx)⟩

private abbrev installedRowCap {n : ℕ} {Ev Donor Copy : Type*}
    [Fintype Ev] [Fintype Copy] [Fintype Donor] (plan : CopyPlan Ev Donor Copy n)
    (H : plan.Entry → ℝ) (o : Ev) : ℝ :=
  ∑ j : plan.Entry, if j.1=o then H j else 0

-- Elaborate the price record before introducing the dependent chart data.
private abbrev installedRowBase {Reg Lab Donor Copy : Type*} {n p : ℕ}
    (start : Window Reg Lab Donor Copy n p p)
    (plan : CopyPlan (MainPacket.Event Lab p) Donor Copy n)
    (mprice : PacketPrices Lab) (tprice : PacketPrices (MainPacket.Event Lab p))
    (rp : OldWidth) (strength slope C cap : ℝ) (J : ℕ)
    (coef : Lab → ℝ) (fund : plan.Entry → ℝ) : Window Reg Lab Donor Copy n p p where
  main := start.main
  plan := plan
  receiverSize := start.receiverSize
  receiverFirst := start.receiverFirst
  donorPhase := start.donorPhase
  donorColumn := start.donorColumn
  donorStrength := start.donorStrength
  lift := start.lift
  old := start.old
  center := start.center
  scale := start.scale
  domain := start.domain
  observations := start.observations
  mainPrices := mprice
  tangentPrices := tprice
  C := strength
  t := (start.scale:ℝ)/(rp:ℝ)
  μ := slope*(start.scale:ℝ)
  eOld := cap
  oldPrice := C
  columnPrice := fun _ => C
  coeffPrice := fun i => coef i.1*mprice.mask i.1*mprice.accel i.1
  mainError := fun i => (2:ℝ)^J*mprice.transport i.1
  donorError := fun _ => (2:ℝ)^J*C
  amplitudePrice := fund
  amplitudeWidth := fun _ => rp

private abbrev installedRowTail {Reg Lab Donor Copy R : Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {n p : ℕ}
    (plan : CopyPlan (MainPacket.Event Lab p) Donor Copy n)
    (fund : plan.Entry → ℝ) (w : Window Reg Lab Donor Copy n p p)
    (J : ℕ) (K U : Set (Eu n)) (rp : OldWidth)
    (slots : R → Bool × Fin 2 → ℝ) (cov : MainPacket.Event Lab p → ℝ)
    (read : R → Bool × Fin 2 → Eu n → Eu p) : Prop :=
  (∀ (i : R) (c : Bool × Fin 2), JetBudget (J+1) rp U (w.point '' w.observations)
     (read i c) (slots i c)) →
  (∀ o, JetBudget (J+1) rp U (w.point '' w.observations)
    (w.main.paidCovector w.plan w.receiverSize w.receiverFirst o) (cov o)) →
  w.Valid J K U (installedRowCap plan fund)

set_option autoImplicit false in
private abbrev installedRowAtLimit {n d m k : ℕ} {M Reg Ord Res Mode Site : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [Fintype Reg]
    (data : Recipe M m k) (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff (IM n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff (IM n) 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hn : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x≠0 → Inner.inner ℝ (weak i x) (weak i x)=1)
    (e : OpenPartialHomeomorph M (Eu n)) (K U : Set (Eu n))
    (T : TerminalFourierData Reg Res Mode (Eu n) (fun x => normalSpace (I:=IM n) P (e.symm x)))
    (four : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plan : CopyPlan (MainPacket.Event (Label four) (d+(m+1))) (Fin m) (Fin 2) n)
    (J : ℕ) (rp : OldWidth) (strength : ℝ) (fund : plan.Entry → ℝ) (limit : ℝ) : Prop :=
    ∀ (r : Fin m → OldWidth) (slope B a C cap : ℝ), 0<slope → 0<a →
      let cols := actualGraphColumns data P u b δ hi door weak hn
      let F := Reference.referenceGraph u b δ
      let heights := fun i => slope*(r i:ℝ)
      let μp := slope*(rp:ℝ)
      let st := realize (n:=n) data cols F r heights rp μp
      let ctr := data.inChart e
      let bank := cols.inChart e
      let pre := ordinaryPrefix (n:=n) ctr bank (F ∘ (e.symm : Eu n → M)) r heights m
      let post := pulseStep (n:=n) ctr bank pre rp μp
      let menu := ordinaryInventory bank (fun j x => ctr.weight j x • bank.weak j x)
      ∀ doors : ∀ i≤m, ProjectionDoor (n:=n) (st i).F (st (i+1)).F,
        (st m).InChart pre e U → (st (m+1)).InChart post e U →
        ContDiffOn ℝ ∞ pre.F U → ContDiffOn ℝ ∞ post.F U →
        JetBudget (J+1) rp U U (PulseStageMetricBudget.oldError post.F slope (pulseFittedArray ctr bank pre rp μp)) cap →
        WeightedJetBound (J+2) rp U (fderiv ℝ post.F) C →
        (∀ x∈U, fderiv ℝ post.F x∈firstJets (ordinaryReserves B a (m+1)).1
          (ordinaryReserves B a (m+1)).2) →
        (∀ j, ContDiffOn ℝ ∞ (post.read (menu j)) U ∧ WeightedJetBound (J+1) rp U (post.read (menu j)) C ∧
          ∀ x∈U, post.read (menu j) x∈firstJetNormal (fderiv ℝ post.F x)) →
        let L := fun x : Eu n => realizedTerminalSplit data P u b δ hu hb hi door weak hn hw unit r heights rp μp doors ((e.symm : Eu n → M) x)
        let physical := (st (m+1)).F ∘ (e.symm : Eu n → M)
        let phase := terminalHistoryPhase data (e.symm : Eu n → M)
        let size := terminalHistoryStrength data cols (st m) rp (e.symm : Eu n → M)
        let main := carriedMainPacket T four L id
        let charges := plan.slowCharge (main.amplitude (receivingScale four (fun i x => terminalNamedAxis (L x) i) size))
        (∀ i : plan.Entry, ContDiffOn ℝ (J+1:ℕ) (charges i) U ∧
          (∀ x∈K, |charges i x| ≤ fund i) ∧ ∀ j≤J+1, ∀ x∈K, (rp:ℝ)^j*‖iteratedFDeriv ℝ j (charges i) x‖≤fund i) →
        ∃ coef : Label four → ℝ, (∀ i, 0<coef i) ∧ ∃ proj : ℝ, 0 < proj ∧ ∃ mask : Label four → ℝ,
          ∀ (slots : ↥four.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label four) (d+(m+1)) → ℝ),
          ∀ start : Window Reg (Label four) (Fin m) (Fin 2) n (d+(m+1)) (d+(m+1)),
            (start.scale:ℝ)≤limit → (start.scale:ℝ)≤rp → (start.scale:ℝ)≤1 → slope*(start.scale:ℝ)≤1 →
            IsOpen start.domain → start.observations⊆start.domain → MapsTo start.point start.domain U →
            MapsTo start.point start.observations K →
            let a' := (ordinaryReserves B a (m+1)).2
            let inversePrice := 2^(J+1)*C*GlobalEmbedding.Continuation.slowInverseMajorant (a'^2)⁻¹ (2 ^ (J+1) * (C : ℝ) ^ 2) (J+1)
            let mprice := nativeMainPrices four rp mask slots C proj J (d+(m+1)) m
            let base := installedRowBase start plan mprice (nativeTangentPrices (n:=n) rp cov inversePrice)
              rp strength slope C cap J coef fund
            let w := withNativeTangentLift (carriedTerminalWindow T four L id id phase size physical base)
            installedRowTail (R := ↥four.residual) (p := (d+(m+1))) plan fund w J K U rp slots cov
              (fun i c => post.read (fun x => graphHorizontalReader (m+1)
                (horizontalPolarReader P u door ((e.symm : Eu n → M) x))
                (if c.1 then T.sinAccel i x c.2 else T.cosAccel i x c.2)))

-- Extract the positive derivatives after pulling back the measured axis.
private theorem installedRow_slow_column {n p J : ℕ}
    (S U : Set (Eu n)) (f : Eu n → Eu p) (c : Eu n)
    (s r : OldWidth) (fit : (s:ℝ) ≤ r) (C : ℝ)
    (paid : JetBudget (J+1) r U ((fun y : Eu n => c+(s:ℝ) • y) '' S) f C) :
    positiveJets J S (fun y => f (c+(s:ℝ) • y)) (((s:ℝ)/(r:ℝ))*C) :=
  previous_width_positiveJets J S f c s r fit C paid.2.1
    (fun i hi y hy => paid.2.2 (i+1) (Nat.succ_le_succ hi) _ ⟨y,hy,rfl⟩)

-- Choose the terminal limit and prove the entire window for an arbitrary
-- chart, table and payment plan, before specializing the finite inventory.
set_option autoImplicit false in
set_option Elab.async false in
private theorem installedRow_core {n d m k : ℕ} {M Reg Ord Res Mode Site : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [Fintype Reg]
    (data : Recipe M m k) (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff (IM n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff (IM n) 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hP : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) P x))
    (hi : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hn : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x≠0 → Inner.inner ℝ (weak i x) (weak i x)=1)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (K U : Set (Eu n)) (compact : IsCompact K) (opened : IsOpen U) (seen : K⊆U) (chart : U⊆e.target)
    (T : TerminalFourierData Reg Res Mode (Eu n) (fun x => normalSpace (I:=IM n) P (e.symm x)))
    (four : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plan : CopyPlan (MainPacket.Event (Label four) (d+(m+1))) (Fin m) (Fin 2) n)
    (J : ℕ) (rp : OldWidth) (pulseWidth : (rp:ℝ)≤1) (strength : ℝ) (hstrength : 1≤strength)
    (fund : plan.Entry → ℝ) (positive : ∀ a, 0<fund a)
    (cut : ∀ i : MasterEntry four, ContDiffOn ℝ ∞ (four.cutoff i.2.1) U)
    (res : ∀ i : ↥four.residual, ContDiffOn ℝ ∞ (four.residualMask i) U)
    (phasesAt : ∀ (L : ∀ x : Eu n,
        WithLp 2 (Eu (m+1) × normalSpace (I:=IM n) P (e.symm x)) →ₗᵢ[ℝ] Eu (d+(m+1))),
      ∀ i, ContDiffOn ℝ ∞ ((carriedMainPacket T four L id).phase i) U)
    (Φ : M → Fin (m+1) → ℝ)
    (ordinaryAt : ∀ j x, data.phase j x = Φ x j.castSucc)
    (pulseAt : ∀ x, data.pulsePhase x = Φ x (Fin.last m))
    (unitPulse : data.pulseAmplitude = (fun _ => 1))
    (ordinary : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (data.phase j))
    (pulse : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (paymentAt : ∀ (radial : M → ℝ)
      (L : ∀ x : Eu n, WithLp 2 (Eu (m+1) × normalSpace (I:=IM n) P (e.symm x)) →ₗᵢ[ℝ] Eu (d+(m+1)))
      (physical : Eu n → Eu (d+(m+1)))
      (start : Window Reg (Label four) (Fin m) (Fin 2) n (d+(m+1)) (d+(m+1))),
      MapsTo start.point start.domain e.target →
      installedRow_paid (carriedTerminalWindow T four L id id
        (fun i => (fun x => Φ x i) ∘ (e.symm : Eu n → M))
        (fun i => Fin.lastCases (motive := fun _ => M → ℝ) radial data.amplitude i ∘ (e.symm : Eu n → M))
        physical {start with C:=strength, plan:=plan, amplitudePrice:=fund, amplitudeWidth:=fun _ => rp})) :
    ∃ limit : ℝ, 0 < limit ∧ installedRowAtLimit (n:=n) data P u b δ hu hb hi door weak hn hw unit
      e K U T four plan J rp strength fund limit := by
  classical
  let inv := (e.symm : Eu n → M)
  let N := d+(m+1)
  have invoice := actual_invoice_terminal_width plan fund positive rp
  have costs := invoice.2.1
  let limit : ℝ := invoice.2.2.choose
  have hlimit : 0 < limit := invoice.2.2.choose_spec.1
  have allow := invoice.2.2.choose_spec.2
  refine @Exists.intro ℝ (fun t => 0 < t ∧ installedRowAtLimit (n:=n) data P u b δ hu hb hi
    door weak hn hw unit e K U T four plan J rp strength fund t) limit ⟨hlimit,?_⟩
  delta installedRowAtLimit
  intro r slope B a C cap hL ha cols F heights μp st ctr bank pre post menu doors before after preReg postReg
    old df gap inventory L physical phase size main charges paid
  have regular : ∀ i, ContDiffOn ℝ ∞ (main.phase i) U := phasesAt L
  have coefficientOffer := native_terminal_coefficient_prices (Reg:=Reg) (Donor:=Fin m)
    (Copy:=Fin 2) (d:=N) (N:=N) J main.phase K U compact opened seen regular
  let coef := coefficientOffer.choose
  have coefPos := coefficientOffer.choose_spec.1
  have coefficients := coefficientOffer.choose_spec.2
  have reservePos := installedRow_reserve_positive B a ha
  have packetOffer := realized_window_packet_prices (n:=n) (d:=d) (m:=m) (k:=k)
    (Reg:=Reg) (Ax:=Fin (m+1)) (Donor:=Fin m) (Copy:=Fin 2)
    J (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2 C
    (reservePos (m+1)) df.1 data P u b δ hu hb hi hP door weak hn hw unit
    e he K U compact opened seen chart T four res cut id id
  let proj := packetOffer.choose
  have positiveProj := packetOffer.choose_spec.1
  have maskOffer := packetOffer.choose_spec.2
  let mask := maskOffer.choose
  have packets := maskOffer.choose_spec
  apply Exists.intro coef
  apply And.intro coefPos
  apply Exists.intro proj
  apply And.intro positiveProj
  apply Exists.intro mask
  intro slots cov start terminal fit small μsmall domain obs points inK a' inversePrice mprice base w
  delta installedRowTail
  intro extra covBill
  have bothPrices := packets r heights rp μp pulseWidth doors post after postReg gap df inventory
    base domain obs points inK fit le_rfl slots cov extra covBill
  have mainPrice : w.mainPrices.Valid w.main J U w.observations w.center w.scale w.t := bothPrices.1
  have tangentPrice : w.tangentPrices.Valid w.tangent J U w.observations w.center w.scale w.t := bothPrices.2
  have ht : (start.scale:ℝ)/(rp:ℝ)≤1 := (div_le_one rp.property).mpr fit
  have budget := realized_window_old_shape_rows (J:=J) data P u b δ hu hb hi door weak hn hw unit r rp slope hL e he U opened
    chart ordinary pulse T four id id base rfl fit domain obs points ht cap C doors before after preReg postReg old inventory mainPrice
  have geom := realizedTerminalWindow_geometry data P u b δ hu hb hi door weak hn hw unit r heights rp μp e he U opened
    chart post B a ha postReg gap T four id id base points doors after
  have background := native_window_old_prices (J:=J) base (st (m+1)) post e he U opened chart after postReg
    domain obs points rp fit C df.1 df
  let radial := fun x : M => ‖pulseK data cols (st m) (x,(rp:ℝ)⁻¹*data.pulsePhase x)‖
  have phases : (fun i => (fun u => Φ u i) ∘ inv)=phase :=
    installedRow_phase_pull data inv Φ ordinaryAt pulseAt
  have sizes : (fun i => Fin.lastCases (motive := fun _ => M → ℝ) radial data.amplitude i ∘ inv)=size :=
    installedRow_size_pull (p:=d) data cols (st m) rp inv unitPulse
  have rawPayment := paymentAt radial L physical base (fun y hy => chart (points hy))
  have payment := installedRow_transfer
    (fun ph sz => installedRow_paid (carriedTerminalWindow T four L id id ph sz physical base))
    phases sizes rawPayment
  have seenU : w.point '' w.observations⊆U :=
    (show MapsTo w.point w.observations U from fun _ hy => points (obs hy)).image_subset
  have axis (i : Fin m) :
      JetBudget (J+1) rp U (w.point '' w.observations) (fun x => terminalNamedAxis (L x) i.castSucc) C := by
    have row := inventory (.inl i)
    exact installedRow_axis_price (J:=J+1) (rp:=rp) (C:=C) (st (m+1)) post inv
      (cols.measured i) (fun x => terminalNamedAxis (L x) i.castSucc) opened seenU after.operator_eq
      (fun x => (realizedTerminalSplit_registeredWeak data P u b δ hu hb hi door weak hn hw unit
        r heights rp μp doors (inv x)).2 (some i)) row.1 row.2.1
  have donor (j : Fin m) : JetBudget (J+1) nativeScale w.domain w.observations (w.donorColumn j) C :=
    lastPhysicalBudget_native (J:=J+1) w U rp fit points (fun x => terminalNamedAxis (L x) j.castSucc) C (axis j)
  have slow (j : Fin m) : positiveJets J w.observations (w.donorColumn j) (w.t*C) :=
    installedRow_slow_column (n:=n) (p:=N) (J:=J) w.observations U
      (fun x => terminalNamedAxis (L x) j.castSucc) w.center w.scale rp fit C (axis j)
  have amplitude := installedRow_charge_bounds w J K U
    (installedRowCap plan fund) inK costs paid
  exact {
    openDomain := domain
    observed := obs
    material := points
    compactMaterial := inK
    scale_le := small
    μ_pos := mul_pos hL start.scale.property
    μ_le := μsmall
    C_ge := hstrength
    t_nonneg := (div_pos start.scale.property rp.property).le
    t_le := ht
    oldError_nonneg := old.2.1
    regularOld := background.1
    oldJets := background.2.1
    regularMain := mainPrice
    regularTangent := tangentPrice
    regularDonor := fun j => (donor j).1
    donorUnit := fun j y _ => (geom.2.2.2.1 j y).le
    nonnegColumn := fun _ => df.1
    slowColumn := slow
    perpendicular := payment.1
    split := payment.2.1
    measured := payment.2.2.1
    actualLift := geom.1
    injectiveOld := geom.2.1
    differentiableNormal := native_terminal_normal_regular w J K U compact opened seen regular domain obs points inK
      small ht mainPrice amplitude.1 (fun j => (donor j).1)
    normality := geom.2.2.1
    supportPlateau := payment.2.2.2
    regularAmplitude := amplitude.1
    boundedAmplitude := amplitude.2.1
    positiveAmplitudePrice := fun i => (positive i).le
    slowAmplitude := amplitude.2.2
    amplitudeRatio := allow start.scale terminal
    coefficients := coefficients w rfl domain obs points inK small ht mainPrice
    mainRows := budget.1
    donorRows := budget.2 }

section FullWindow

universe uOrd

open Coefficients Coefficients.FlagStarRows Coefficients.Continuation Coefficients.NativeStress
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline Incidence.ActualCopies
open Installation.ElectedHarmonics Stress Matrix
open scoped AtlasParameterInstances

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

section FundedCovector

variable {n d k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Ord : Type uOrd} {Nmin : Fin 2 → ℕ}
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

/-- Buy the actual remaining tangent one-forms before the post-pulse
placement and its width. Only the original reference seed occurs in
the intermediate zero and unit readings. The early height includes
the zero-length diagonal programs. -/
theorem native_funded_covector_price {N : ℕ} {f : M → ReferenceAmbient n}
    [BoundarylessManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M]
    (z : NativeInteger n pos Nmin) (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (hr : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i)) (seed : UnitReferenceSeed (E:=Eu n) f)
    (hf : ContMDiff (IM n) 𝓘(ℝ,ReferenceAmbient n) ∞ f) (hi : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (a : NormalCoefficientParameters n) (sf : OldLine n → M → ℝ) (dcut ds σ : (RetainedSite n («D».beforePulse+1)) → M → ℝ)
    (hsf : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (sf j)) (hds : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (ds s))
    (hd : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (dcut s)) (marked : ∀ s, tsupport (dcut s)⊆interior {x | σ s x=1})
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (V : (Fin («D».beforePulse+1)) → Fin (colors n) → ℝ)
    (R : Group → Set M) (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M (R g)) (ε : ℝ)
    (debit : SlowDebit.FourPartData Ord (OldLabel n) (Fin («D».beforePulse+1)) (PublicMode n) (RetainedSite n («D».beforePulse+1)) (Eu n))
    (φ : (Fin («D».beforePulse+1)) → M → ℝ) (ph : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (φ i))
    (recipe : Recipe M «D».beforePulse k) (cols : InitialColumns M N «D».beforePulse k) (F : M → Eu N)
    (valid : cols.Valid (n:=n) recipe F) (spare : ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ cols.spare)
    (weights : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.weight j))
    (weak : ∀ j, ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ (fun x => recipe.weight j x • cols.weak j x))
    (pulse : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ recipe.pulsePhase) (e : OpenPartialHomeomorph M (Eu n))
    (he : e∈IsManifold.maximalAtlas (IM n) ∞ M) (U K : Set (Eu n)) (opened : IsOpen U)
    (compact : IsCompact K) (seen : K⊆U) (chart : U⊆e.target) (J : ℕ) :
    let inv := (e.symm : Eu n → M)
    let H := nativeSiteMenu «D» (withNativeResidualMasks «D» debit sf ds inv) dcut inv C V
    let T := paidNativeFourier «D» raw z seed inv (fun _ => ()) a
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) H
    let v := receivingFirst H (fun i => fderiv ℝ (φ i ∘ inv))
    ∃ bill : MainPacket.Event (Label H) N → ℝ, (∀ o, 0<bill o) ∧
      ∀ (st : State M N), Carries (n:=n) F st → ∀ (rp : OldWidth), (rp:ℝ)≤1 →
        ∀ (L : ∀ x : Eu n, WithLp 2 (Eu («D».beforePulse+1) × normalSpace (I:=IM n) f (inv x)) →ₗᵢ[ℝ] Eu N)
          (strength : ℝ),
          let rad := fun x => ‖pulseK recipe cols st (x,(rp:ℝ)⁻¹*recipe.pulsePhase x)‖
          let size := receivingScale H (fun i x => terminalNamedAxis (L x) i)
            (fun i => paidHistoryStrength «D» σ strength rad i ∘ inv)
          ∀ o, JetBudget (J+1) rp U K ((carriedMainPacket T H L id).paidCovector plan size v o) (bill o) := by
  classical
  intro inv H T plan v
  let Place := ∀ x : Eu n, WithLp 2 (Eu («D».beforePulse+1) × normalSpace (I:=IM n) f (inv x)) →ₗᵢ[ℝ] Eu N
  by_cases available : Nonempty Place
  · let L₀ : Place := Classical.choice available
    let zeroOne (c : ℝ) (i : (Fin («D».beforePulse+1))) (_ : Eu n) := if i=Fin.last «D».beforePulse then c else 1
    let incl := fun x : Eu n => (normalSpace (I:=IM n) f (inv x)).subtypeₗᵢ
    have pull (g : M → ℝ) (h : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ g) : ContDiffOn ℝ ∞ (g ∘ inv) U :=
      ((h.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono chart
    have masks (i : OldLabel n) : ContDiffOn ℝ ∞ (H.residualMask i) U := pull _ (installedOptionalMask_smooth «D» sf ds hsf hds i)
    have cuts (i : MasterEntry H) : ContDiffOn ℝ ∞ (H.cutoff i.2.1) U := pull _ (hd i.2.1.val)
    have constants (c : ℝ) (i : MasterEntry H) : ContDiffOn ℝ ∞ (fun x => H.cutoff i.2.1 x*zeroOne c i.1 x) U :=
      (cuts i).mul contDiffOn_const
    have recv (i : Label H) : ContDiffOn ℝ ∞ (v i) U := by
      cases i with
      | inl j => exact contDiffOn_const
      | inr j => exact (pull _ (ph j.1)).fderiv_of_isOpen (m:=∞) opened (by simp)
    have priv := native_invoice_firsts_regular (N:=N) «D» z choices raw hr H ε (fun g c x => ψ g c x) e he U opened chart
    have orig := native_registered_phase_regular (N:=N) «D» z raw hr T H L₀ e he U chart
    obtain ⟨bill,posBill,buy⟩ := native_tangent_covector_prices T H plan v incl L₀ (zeroOne 0) (zeroOne 1)
      recipe cols F valid spare weights weak pulse e he U K opened compact seen chart
      (native_weak_invoice_atoms_smooth «D» raw z seed hf hi a (fun _ => ()) e he U chart H masks) cuts
      (constants 0) (constants 1) (native_invoice_partitions_smooth (N:=N) «D» z choices raw R ψ ε H e he U chart)
      (fun o c => (priv o c).1) (fun o c => (priv o c).2) recv J orig
    refine ⟨bill,posBill,?_⟩
    intro st carry rp small L strength rad size
    apply buy st carry rp small L (fun i => paidHistoryStrength «D» σ strength rad i ∘ inv)
    intro i x
    let s := i.2.1.val
    have own : retainedTerminalTarget «D» s=i.1 :=
      (retained_site_of_fromCode «D» (withNativeResidualMasks «D» debit sf ds inv) (fun s => dcut s ∘ inv) C V i.1 s).mp i.2.1.property
    change dcut s (inv x)*paidHistoryStrength «D» σ strength rad i.1 (inv x)=
      dcut s (inv x)*zeroOne 0 i.1 x+(dcut s (inv x)*zeroOne 1 i.1 x-dcut s (inv x)*zeroOne 0 i.1 x)*rad (inv x)
    rw [← own,cutoff_times_paid_strength «D» dcut σ marked]
    by_cases last : retainedTerminalTarget «D» s=Fin.last «D».beforePulse <;> simp [zeroOne,last]
  · refine ⟨fun _ => 1,fun _ => zero_lt_one,?_⟩
    intro st carry rp small L
    exact (available ⟨L⟩).elim

end FundedCovector

set_option autoImplicit false in
set_option Elab.async false in
/-- Install all metric-window fields on this particular graph and
payment plan. The modulus for the paid occurrences precedes the
terminal radius. The H7 cap comes from the raw post-pulse array.
The input budgets are the four transported horizontal accelerations,
the original signed tangent one-forms and the paid copy amplitudes. -/
theorem native_installed_window_valid
    {n d k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M]
    [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
    («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Ord : Type uOrd} {Nmin : Fin 2 → ℕ}
    (z : NativeInteger n pos Nmin) (choices : MasterChoices n) (raw : «D».Inputs → M → ℝ)
    (hr : ∀ i, ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (dcut ds σ : (RetainedSite n («D».beforePulse+1)) → M → ℝ)
    (hsf : ∀ j, ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (sf j)) (hds : ∀ s, ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (ds s))
    (hd : ∀ s, ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (dcut s))
    (outer : ∀ s, tsupport (dcut s)⊆interior {x | ds s x=1})
    (inner : ∀ s, ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (σ s) ∧ range (σ s)⊆Icc 0 1)
    (layer : ∀ s, tsupport (dcut s)⊆interior {x | σ s x=1} ∧ tsupport (σ s)⊆interior {x | ds s x=1})
    (ψ : (g : DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))) → SmoothPartitionOfUnity (Fin 2) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M
      (typeSites (fun s => tsupport (ds s)) upperSiteLabel (fundedReceiver «D».name) g.1))
    (sub : ∀ g, (ψ g).IsSubordinate (goodCopy (fun s => tsupport (ds s)) upperSiteLabel «D».name g))
    (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (mix : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (ε strength : ℝ) (hstrength : 1≤strength) (weights : Fin k → M → ℝ)
    (P u : M → (EuclideanSpace ℝ (Fin d))) (b : M → (EuclideanSpace ℝ (Fin («D».beforePulse+1)))) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,(EuclideanSpace ℝ (Fin d))) ∞ u) (hb : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,(EuclideanSpace ℝ (Fin («D».beforePulse+1)))) ∞ b)
    (hP : ∀ x, Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,(EuclideanSpace ℝ (Fin d))) P x))
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,(EuclideanSpace ℝ (Fin d))) u x)) (door : ProjectionDoor (n:=n) P u)
    (weak : Fin k → M → (EuclideanSpace ℝ (Fin d))) (hn : ∀ i x, weights i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (hw : ∀ i x, |weights i x| ≤ 1) (unit : ∀ i x, weights i x≠0 → Inner.inner ℝ (weak i x) (weak i x)=1)
    (e : OpenPartialHomeomorph M ((EuclideanSpace ℝ (Fin n)))) (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M)
    (K U : Set ((EuclideanSpace ℝ (Fin n)))) (compact : IsCompact K) (opened : IsOpen U) (seen : K⊆U) (chart : U⊆e.target)
    (source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) ((EuclideanSpace ℝ (Fin n))) (fun x => normalSpace (I:=IM n) P (e.symm x)))
    (debit : SlowDebit.FourPartData Ord (OldLabel n) (Fin («D».beforePulse+1)) (PublicMode n) (RetainedSite n («D».beforePulse+1)) ((EuclideanSpace ℝ (Fin n))))
    (J : ℕ) (rp : OldWidth) (pulseWidth : (rp:ℝ)≤1) :
    WholePaymentFirsts.{_,uOrd,0} «D» z choices raw sf dcut ds mix code (fun g c x => ψ g c x) ε (solvedScalarFamily (nativeMeasuring «D») ds (fun x i => restoredScalarList pos (fundedTorusAxis n) z choices «D».name ρ θ raw i x) ε) →
    (∀ j, ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ ((innerPulseRecipe «D» raw z choices ρ θ ds σ ε strength weights).phase j)) → ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) 𝓘(ℝ,ℝ) ∞ (innerPulseRecipe «D» raw z choices ρ θ ds σ ε strength weights).pulsePhase →
    ∀ fund : (nativeInvoicePlan (N:=(d+(«D».beforePulse+1))) «D» z choices raw ((e.symm : (EuclideanSpace ℝ (Fin n)) → M)) ε (fun g c x => ψ g c x) (nativeSiteMenu «D» (withNativeResidualMasks «D» debit sf ds ((e.symm : (EuclideanSpace ℝ (Fin n)) → M))) dcut ((e.symm : (EuclideanSpace ℝ (Fin n)) → M)) mix (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code)))).Entry → ℝ, (∀ a, 0<fund a) →
    ∃ limit : ℝ, 0 < limit ∧ installedRowAtLimit (n:=n) (innerPulseRecipe «D» raw z choices ρ θ ds σ ε strength weights) P u b δ hu hb hi door weak hn hw unit e K U (registeredTerminalFourier «D» source z raw ((e.symm : (EuclideanSpace ℝ (Fin n)) → M))) (nativeSiteMenu «D» (withNativeResidualMasks «D» debit sf ds ((e.symm : (EuclideanSpace ℝ (Fin n)) → M))) dcut ((e.symm : (EuclideanSpace ℝ (Fin n)) → M)) mix (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))) (nativeInvoicePlan (N:=(d+(«D».beforePulse+1))) «D» z choices raw ((e.symm : (EuclideanSpace ℝ (Fin n)) → M)) ε (fun g c x => ψ g c x) (nativeSiteMenu «D» (withNativeResidualMasks «D» debit sf ds ((e.symm : (EuclideanSpace ℝ (Fin n)) → M))) dcut ((e.symm : (EuclideanSpace ℝ (Fin n)) → M)) mix (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code)))) J rp strength fund limit := by
  classical
  let inv := (e.symm : Eu n → M)
  let data := innerPulseRecipe «D» raw z choices ρ θ ds σ ε strength weights
  let Φ := solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
    restoredScalarList pos (fundedTorusAxis n) z choices «D».name ρ θ raw i x) ε
  let four := nativeSiteMenu «D» (withNativeResidualMasks «D» debit sf ds inv) dcut inv mix
    (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
  let T := registeredTerminalFourier «D» source z raw inv
  let N := d+(«D».beforePulse+1)
  let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) four
  intro firsts ordinary pulse fund positive
  have pull (g : M → ℝ) (reg : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ g) : ContDiffOn ℝ ∞ (g ∘ inv) U :=
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono chart
  have cut (i : MasterEntry four) : ContDiffOn ℝ ∞ (four.cutoff i.2.1) U := pull _ (hd i.2.1.val)
  have res (i : ↥four.residual) : ContDiffOn ℝ ∞ (four.residualMask i) U :=
    pull _ (installedOptionalMask_smooth «D» sf ds hsf hds i.val)
  exact installedRow_core (n:=n) (d:=d) (m:=«D».beforePulse) (k:=k) (M:=M)
    (Reg:=Register n) (Ord:=Ord) (Res:=OldLabel n) (Mode:=PublicMode n)
    (Site:=RetainedSite n («D».beforePulse+1))
    data P u b δ hu hb hP hi door weak hn hw unit e he K U compact opened seen chart
    T four plan J rp pulseWidth strength hstrength fund positive cut res
    (fun L => native_registered_phase_regular (N:=N) «D» z raw hr source four L e he U chart)
    Φ (fun _ _ => rfl) (fun _ => rfl) rfl ordinary pulse
    (fun radial L physical base onChart =>
      native_payment_validity «D» z choices raw sf dcut ds σ outer (fun s => (inner s).1) layer ψ sub
        mix code ε Φ (@firsts) strength radial source debit e he L physical base fund (fun _ => rp) onChart)

end FullWindow

#print axioms installedHeldArray_pairings
#print axioms carriedWindow_held_pairings
#print axioms native_old_secondForm_read
#print axioms native_old_shape_row_budget
#print axioms installedHeldArray_eq_pulseFitted
#print axioms native_packet_column_prices
#print axioms carriedWindow_old_shape_rows
#print axioms realized_window_old_shape_rows
#print axioms native_terminal_coefficient_prices
#print axioms native_terminal_position_regular
#print axioms native_terminal_normal_regular
#print axioms realized_window_packet_prices
#print axioms installed_last_strength_scale_budget
#print axioms native_funded_covector_price
#print axioms installedRow_paid
#print axioms installedRow_transfer
#print axioms installedRow_reserve_positive
#print axioms installedRow_phase_pull
#print axioms installedRow_size_pull
#print axioms installedRow_axis_price
#print axioms installedRow_charge_bounds
#print axioms installedRow_slow_column
#print axioms installedRow_core
#print axioms native_installed_window_valid

end CriticalEmbedding.Endpoint
