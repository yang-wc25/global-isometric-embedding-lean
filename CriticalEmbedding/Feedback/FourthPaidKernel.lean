import CriticalEmbedding.Feedback.FourthProjectedZero

/-! Transfer the owner stress error through the real fourth kernel, chart and mask. -/
noncomputable section
open Filter Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.FourthPolarization
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeFourthKernelDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeFourthKernelDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance nativeFourthKernelChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeFourthKernelChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

variable {κ «ι» M : Type*} {S : Type} {n : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
variable [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Pos" => {t : ℝ // 0 < t}

section Family
variable (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : {u : ℝ // 0 < u}) (box : Finset (Fin n → ℤ))
local notation "Ix" => ↥((Finset.univ : Finset «ι») ×ˢ box)
variable (enough : ∀ i z, z ∈ tsupport (L.atlas.part i) →
  gridCardinalStencil (nativeChart (L.chart i) (o i) b z) ⊆ box)
  {count : ℕ} (slot : Fin count ↪ ↥((Finset.univ : Finset «ι») ×ˢ box))
  (rank : Fin count → ℕ) (R : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (slot a).val.1) L.slope)
local notation "own" => (fun a : Fin count ↦ (slot a).val.1)
local notation "idx" => (fun a : Fin count ↦ (slot a).val.2)
local notation "cell" => (fun a ↦ physicalGridSourceBody L.atlas L.center L.scale o b (own a) (idx a))
local notation "mass" => (fun a ↦ physicalGridMask L.atlas L.center L.scale o b (own a) (idx a))
local notation "owner" => (fun a ↦ L.chart (own a))
local notation "sample" => (fun a ↦ (R a).support ∩ cell a)
local notation "body" => (fun a ↦ (owner a).symm '' sample a)
local notation "read₀" => (fun a ↦ integerFeedbackStressRead (R a).stress)
local notation "lev" => (⟨L.δ,Real.rpow_pos_of_pos L.positive _⟩ : Pos)
local notation "kernel" => (fun a y ↦ metricKernelProjection ((R a).metric y) ((R a).row y))
local notation "raw" => (fun a ↦ ((mass a) ∘ ((owner a).symm : X → M)))

def zero_transfer_fee (m : ℕ) (A B : Fin count → ℝ) (a : Fin count) : ℝ :=
  let transition := L.atlas.returnedVelocityTransition L.window L.closed L.inside m
  forcingTransitionPrice transition m *
    (2^m*(carrierObservationCutoffPrice L.atlas m:ℝ)*
    (‖normalMeanStressReader (R a).stress‖*(2^m*A a*B a)))

local notation "tariff" => zero_transfer_fee L box slot rank R

/-- A representative of the signed seed is needed only modulo the
actual normal rows. Its price is charged at the observed target
width, while the original mask and kernel are bought at a larger
prescribed width. The estimate therefore never widens a jet. -/
theorem zero_owner_read (m : ℕ) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (a : Fin count) (v : Pos) (floor : L.δ ≤ (v:ℝ))
    (small : (b:ℝ) ≤ 1) (fit : (v:ℝ) ≤ b)
    (B A : ℝ) (E₁ : X → StrongDual ℝ S)
    (projection : WeightedJetBound (m+3) v (sample a) (kernel a) B)
    (paid : ForcingJet m lev (R a).domain (sample a) E₁ A)
    (same : ∀ z ∈ (R a).domain, ∀ s : S,
      read₀ a (chartTensorField (owner a) T.val z) ((R a).kernelPart z s) =
        E₁ z ((R a).kernelPart z s)) :
    let H := fun y ↦ raw a y • normalMeanStressReader (R a).stress
      ((read₀ a (chartTensorField (owner a) T.val y)).comp (kernel a y))
    ForcingJet m lev (R a).domain (sample a) H
      (2^m*(carrierObservationCutoffPrice L.atlas m:ℝ)*
        (‖normalMeanStressReader (R a).stress‖*(2^m*A*B))) := by
  intro H
  have inside : sample a ⊆ (R a).domain := Set.inter_subset_left.trans (R a).buffered
  have opened := (R a).openDomain
  have smooth := contDiffOn_metricKernelProjection (R a).metric (R a).row
    (R a).metricSmooth (R a).rowSmooth (R a).positive (R a).onto
  have p : ForcingJet m lev (R a).domain (sample a) (kernel a) B := by
    refine ⟨smooth,smooth.of_le (by simp),projection.1,?_⟩
    intro j hj z hz
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (lev).2.le floor j)
      (norm_nonneg (iteratedFDeriv ℝ j (kernel a) z))).trans (projection.2 j (by omega) z hz)
  have allCuts := normalMean_physical_mask_jets L o b (own a) (idx a) m lev
    small (floor.trans fit) (R a).domain opened (R a).inside
  have cut : ForcingJet m lev (R a).domain (sample a) (raw a)
      (carrierObservationCutoffPrice L.atlas m:ℝ) :=
    ⟨allCuts.smooth,allCuts.budget.1,allCuts.budget.2.1,
      fun j hj z hz ↦ allCuts.budget.2.2 j hj z (inside hz)⟩
  have composed := ForcingJet.bilinear opened inside (ContinuousLinearMap.compL ℝ S S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ S S ℝ) paid p
  have masked := ForcingJet.product opened inside cut
    (ForcingJet.linear opened inside (normalMeanStressReader (R a).stress) composed)
  apply masked.congr opened inside
  intro z hz
  have equality : (read₀ a (chartTensorField (owner a) T.val z)).comp (kernel a z) =
      (E₁ z).comp (kernel a z) := by
    ext s
    exact same z hz s
  dsimp only [H]
  rw [equality]
  all_goals rfl

/-- Pull the actual projected mode, not a selected component in a
different chart, along exactly the material transition used in the
ledger. Off the closed mask support the whole germ and hence every
derivative vanishes. -/
theorem zero_observer_read (m : ℕ) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (a : Fin count) (v : Pos) (floor : L.δ ≤ (v:ℝ))
    (small : (b:ℝ) ≤ 1) (fit : (v:ℝ) ≤ b)
    (carry : ∀ i, tsupport (L.atlas.part i) ⊆ L.window i)
    (buffered : cell a ⊆ (R a).support)
    (B A : Fin count → ℝ) (E₁ : X → StrongDual ℝ S)
    (projection : WeightedJetBound (m+3) v (sample a) (kernel a) (B a))
    (paid : ForcingJet m lev (R a).domain (sample a) E₁ (A a))
    (same : ∀ z ∈ (R a).domain, ∀ s : S,
      read₀ a (chartTensorField (owner a) T.val z) ((R a).kernelPart z s) =
        E₁ z ((R a).kernelPart z s))
    (i : «ι») (z : X) (hz : z ∈ L.obs i) (u t : X) (k : ℕ) (hk : k ≤ m) :
    let f := zeroCellRemainder L o b box slot rank R T a (L.chart i) u t
    ContDiffAt ℝ k f z ∧
    L.δ^k * ‖iteratedFDeriv ℝ k f z‖ ≤
      normalMeanOccupiedPrice (body a) ((L.chart i).symm z) (tariff m A B a * (‖u‖*‖t‖)) := by
  intro f
  let e := owner a
  let d := L.chart i
  let x := d.symm z
  have target : z ∈ d.target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff i) (L.center i) L.scale hz
  have identity : body a = tsupport (mass a) := by
    change (owner a).symm '' sample a = tsupport (mass a)
    rw [show sample a = cell a by exact Set.inter_eq_self_of_subset_right buffered]
    exact physicalGridSourceBody_inverse_image L o b (own a) (idx a)
  by_cases hit : x ∈ body a
  · have alive : x ∈ tsupport (mass a) := identity ▸ hit
    have inside := carry (own a) (physicalGridMask_tsupport L.atlas L.center L.scale o b (own a) (idx a) alive)
    obtain ⟨p,hp,eq⟩ := hit
    change e.symm p = d.symm z at eq
    have dom := (R a).buffered hp.1
    have te := (R a).inside dom
    have hs : d.symm z ∈ e.source := eq ▸ e.map_target te
    let F := (e : M → X) ∘ (d.symm : X → M)
    have rx : F z = p := by change e (d.symm z) = p; rw [← eq]; exact e.right_inv te
    let U := d.target ∩ (d.symm : X → M) ⁻¹' e.source
    have opU : IsOpen U := d.isOpen_inter_preimage_symm e.open_source
    have reg : ContDiffOn ℝ ∞ F U := maximalTransition_contDiffOn
      (nativeChart_mem_maximalAtlas (L.atlas.smoothChart (own a)) _ _)
      (nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) _ _)
    let O := U ∩ F ⁻¹' (R a).domain
    have opened : IsOpen O := reg.continuousOn.isOpen_inter_preimage opU (R a).openDomain
    have mem : z ∈ O := ⟨⟨target,hs⟩,by change F z ∈ (R a).domain; rw [rx]; exact dom⟩
    have hz₀ : {z} ⊆ O := Set.singleton_subset_iff.mpr mem
    let H := fun y ↦ raw a y • normalMeanStressReader (R a).stress
      ((read₀ a (chartTensorField e T.val y)).comp (kernel a y))
    have native := zero_owner_read L o b box slot rank R m T a v floor small fit
      (B a) (A a) E₁ projection paid same
    have mask : ForcingJet m lev (R a).domain (F '' {z}) H
        (2^m*(carrierObservationCutoffPrice L.atlas m:ℝ)*
          (‖normalMeanStressReader (R a).stress‖*(2^m*A a*B a))) := by
      rw [Set.image_singleton,rx]
      exact ⟨native.smooth,native.budget.1,native.budget.2.1,
        fun l hl _ h ↦ native.budget.2.2 l hl _ (Set.singleton_subset_iff.mpr hp h)⟩
    let W := L.atlas.returnedVelocityTransition L.window L.closed L.inside m
    have transition := L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m
    have bound : ∀ y ∈ ({z} : Set X), ∀ l, 1 ≤ l → l ≤ m+1 → ‖iteratedFDeriv ℝ l F y‖ ≤ (W:ℝ)^l := by
      intro y hy l hl hl'
      obtain rfl : y = z := hy
      exact transition.2 L.center L.scale L.smallScale (own a) i _ hz inside l hl (by omega)
    have changeOfChart := mask.pullback (R a).openDomain opened hz₀ F (reg.mono Set.inter_subset_left)
      (show MapsTo F O (R a).domain from fun y hy ↦ hy.2)
      (floor.trans (fit.trans small)) W W.2 bound
    have scalar := changeOfChart.bilinear_component opened hz₀ u t
    have here : ForcingJet m lev O {z} f (tariff m A B a*(‖u‖*‖t‖)) := by
      apply scalar.congr opened hz₀
      intro y hy
      let A₁ := fderiv ℝ F y
      let q := (R a).stress.symm (symmetricSquareProduct X (A₁ u) (A₁ t))
      let w := read₀ a (chartTensorField e T.val (F y)) ((R a).kernelPart (F y) q)
      change mass a (d.symm y) * w = mass a (e.symm (e (d.symm y))) * w
      rw [e.left_inv hy.1.2]
    have hit' : (L.chart i).symm z ∈ body a := ⟨p,hp,eq⟩
    simp only [normalMeanOccupiedPrice,if_pos hit']
    exact ⟨(here.smooth.contDiffAt (opened.mem_nhds mem)).of_le (by simp),
      here.budget.2.2 k hk z (by simp)⟩
  · have gone : x ∉ tsupport (mass a) := by rwa [← identity]
    have dead : f =ᶠ[𝓝 z] fun _ : X ↦ (0:ℝ) := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp gone).comp_tendsto
        (d.continuousAt_symm target)] with y hy
      change mass a (d.symm y) = 0 at hy
      change mass a (d.symm y) * _ = (0:ℝ)
      rw [hy,zero_mul]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq dead,?_⟩
    rw [(dead.iteratedFDeriv ℝ k).eq_of_nhds]
    have gone' : (L.chart i).symm z ∉ body a := hit
    cases k with
    | zero => simp [normalMeanOccupiedPrice,gone',norm_iteratedFDeriv_zero]
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0:ℝ),Pi.zero_apply,norm_zero,mul_zero]
      simp only [normalMeanOccupiedPrice,if_neg gone',le_rfl]

include enough in
/-- This is precisely the last jet test in projected_grid_mean. It
requires a small representative at the actual fine width only on the
native occupied samples and does not charge the number of grid points. -/
theorem zero_paid_kernel (m : ℕ) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (v : Pos) (floor : L.δ ≤ (v:ℝ)) (small : (b:ℝ) ≤ 1) (fit : (v:ℝ) ≤ b)
    (carry : ∀ i, tsupport (L.atlas.part i) ⊆ L.window i)
    (buffered : ∀ a, cell a ⊆ (R a).support)
    (B A : Fin count → ℝ) (E₁ : Fin count → X → StrongDual ℝ S)
    (projection : ∀ a, WeightedJetBound (m+3) v (sample a) (kernel a) (B a))
    (paid : ∀ a, ForcingJet m lev (R a).domain (sample a) (E₁ a) (A a))
    (same : ∀ a z, z ∈ (R a).domain → ∀ s : S,
      read₀ a (chartTensorField (owner a) T.val z) ((R a).kernelPart z s) =
        E₁ a z ((R a).kernelPart z s))
    (K : ℝ) (hp : 0 ≤ K)
    (price : ∀ a, tariff m A B a ≤ K)
    (C : ℝ) (reserve : (((Fintype.card «ι»*2^n:ℕ):ℝ)*K) ≤ C * L.amplitude^(1/8:ℝ)) :
    ∀ i z, z ∈ L.obs i → ∀ k ≤ m, ∀ u t : X,
      Nonempty (QuarticComponentJet (fun y ↦
        ∑ a, zeroCellRemainder L o b box slot rank R T a (L.chart i) u t y) z k L.δ
        ((C * L.amplitude^(1/8:ℝ))*(‖u‖*‖t‖))) := by
  intro i z hz k hk u t
  let f := fun a ↦ zeroCellRemainder L o b box slot rank R T a (L.chart i) u t
  let x := (L.chart i).symm z
  let fee := fun a ↦ tariff m A B a*(‖u‖*‖t‖)
  have one a : ContDiffAt ℝ k (f a) z ∧
      L.δ^k*‖iteratedFDeriv ℝ k (f a) z‖ ≤ normalMeanOccupiedPrice (body a) x (fee a) :=
    zero_observer_read L o b box slot rank R m T a v floor small fit carry (buffered a)
      B A (E₁ a) (projection a) (paid a) (same a) i z hz u t k hk
  have smooth : ContDiffAt ℝ k (fun y ↦ ∑ a, f a y) z :=
    ContDiffAt.sum (s:=Finset.univ) (fun a _ ↦ (one a).1)
  refine ⟨⟨Set.univ,isOpen_univ,mem_univ z,smooth.contDiffWithinAt,?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)]
  change L.δ^k*‖iteratedFDeriv ℝ k (fun y ↦ ∑ a,f a y) z‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun a _ ↦ (one a).1)]
  have nn := mul_nonneg (norm_nonneg u) (norm_nonneg t)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (lev).2.le k)).trans ?_
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun a _ ↦ (one a).2)).trans
  have upper := received_zero_occupied L o b box enough slot rank R fee
    (mul_nonneg hp nn) (fun a ↦ mul_le_mul_of_nonneg_right (price a) nn) x
  rw [← mul_assoc] at upper
  exact upper.trans (mul_le_mul_of_nonneg_right reserve nn)
end Family

/-- Fix both the tolerable quadrature error and the amplitude threshold
before taking the grid. The first half of the reserve is paid by the
Picard iterate. The other half is available directly for a quadrature
error of order 1/8, with no extra power required. -/
theorem zero_early_residual (r N : ℕ) (C : Pos) (K B : ℝ) (kn : 0 ≤ K) (bn : 0 ≤ B) :
    ∃ tol old : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (old:ℝ) →
      ∀ extra : ℝ, blockExponent r/40 ≤ extra → ∀ A : ℝ,
      A ≤ (tol:ℝ)*h^(1/8:ℝ) →
      (N:ℝ)*(K*(h^(1/8+extra)*B + A)) ≤ (C:ℝ)*h^(1/8:ℝ) := by
  let M := (N:ℝ)*K
  have mn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) kn
  have cp : 0 < (C:ℝ) := C.2
  obtain ⟨old,price⟩ := zero_motion_advance (fun _ ↦ M*B) (fun _ ↦ (C:ℝ)/2)
    (fun _ ↦ half_pos cp)
  let tol : Pos := ⟨((C:ℝ)/2)/(1+M),by positivity⟩
  refine ⟨tol,old r,?_⟩
  intro h hp small cap extra gap A paid
  have pic : M*B*h^(1/8+extra) ≤ (C:ℝ)/2*h^(1/8:ℝ) := by
    have base := price r h 0 (M*B) hp small cap (by simp)
    rw [zero_add] at base
    calc
      _ ≤ (M*B)*h^(1/8+blockExponent r/40) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small
          (by linarith only [gap])) (mul_nonneg mn bn)
      _ ≤ ((C:ℝ)/2*h^(-(blockExponent r/40)))*h^(1/8+blockExponent r/40) :=
        mul_le_mul_of_nonneg_right base (Real.rpow_nonneg hp.le _)
      _ = _ := by rw [mul_assoc,← Real.rpow_add hp,
        show -(blockExponent r/40)+(1/8+blockExponent r/40) = (1/8:ℝ) by ring]
  have alg : M*(tol:ℝ) ≤ (C:ℝ)/2 := by
    have dl : 0 < 1+M := by positivity
    calc
      _ ≤ (1+M)*(tol:ℝ) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) tol.2.le
      _ = _ := by
        change (1+M)*(((C:ℝ)/2)/(1+M)) = _
        rw [mul_comm,div_mul_cancel₀ _ dl.ne']
  have cub : M*A ≤ (C:ℝ)/2*h^(1/8:ℝ) := by
    apply (mul_le_mul_of_nonneg_left paid mn).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right alg (Real.rpow_nonneg hp.le _)
  calc
    _ = M*B*h^(1/8+extra)+M*A := by unfold M; ring
    _ ≤ (C:ℝ)/2*h^(1/8:ℝ)+(C:ℝ)/2*h^(1/8:ℝ) := add_le_add pic cub
    _ = _ := by ring

end CriticalEmbedding.Convergence.FourthPolarization
