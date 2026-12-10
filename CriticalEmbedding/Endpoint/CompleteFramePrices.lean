import CriticalEmbedding.Endpoint.RealizedShapeHistory

/-!
# Prices for the whole transported normal reader

The auxiliary observations in the ordinary-prefix theorem can contain
the complete initial normal frame. The pulse transports these extra
columns through the same rotation and adjacent polar as the measured
axes. Local weak inputs occur under their original weights.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set Function Filter Manifold Module GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open Installation.PolarGap Installation.FirstJetClass Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.NativeCircleJets Convergence Convergence.Smoothing
open scoped ContDiff InnerProductSpace BigOperators Classical Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Width" => FiniteInstallationFamily.Scale

section Initial

variable {n p q m k J : ℕ} {E : Type*}

/-- Keep the old initial material list and add the complete normal frame
as independently named observations. The global map, all measured
columns, the weak bank, and the ordinary recipe are identical. -/
theorem ordinaryStart_insertAxes (data : Recipe (Eu n) m k) (cols : InitialColumns (Eu n) p m k)
    (extra : E → Eu n → Eu p) (axis : Fin q → Eu n → Eu p) (F : Eu n → Eu p)
    (O : Set (Eu n)) (r₀ : Width) (L B a R R' e₀ : ℝ) (prior : R≤R')
    (start : OrdinaryStart J data cols extra F O r₀ L B a R e₀)
    (regular : ∀ i, ContDiffOn ℝ ∞ (axis i) O ∧ WeightedJetBound (ordinaryGrade J m 0) r₀ O (axis i) R' ∧
      ∀ x∈O, axis i x∈firstJetNormal (fderiv ℝ F x)) :
    OrdinaryStart J data cols (Sum.elim extra axis) F O r₀ L B a R' e₀ := by
  have hraw : WeightedJetBound (ordinaryGrade J m 0) r₀ O (fderiv ℝ F) R' :=
    ⟨start.raw.1.trans prior, fun i hi x hx => (start.raw.2 i hi x hx).trans prior⟩
  have oldMaterial (sl : Fin m ⊕ (Unit ⊕ E)) :
      ContDiffOn ℝ ∞ (ordinaryInventory cols extra sl) O ∧
      WeightedJetBound (ordinaryGrade J m 0) r₀ O (ordinaryInventory cols extra sl) R' ∧
      ∀ x ∈ O, ordinaryInventory cols extra sl x ∈ firstJetNormal (fderiv ℝ F x) := by
    have h := start.material sl
    exact ⟨h.1, ⟨h.2.1.1.trans prior, fun i hi x hx => (h.2.1.2 i hi x hx).trans prior⟩, h.2.2⟩
  have hamp : ∀ i, ContDiffOn ℝ ∞ (data.amplitude i) O ∧
      WeightedJetBound (ordinaryGrade J m 0) r₀ O (data.amplitude i) R' :=
    fun i => ⟨(start.amplitude i).1,
      ⟨(start.amplitude i).2.1.trans prior, fun j hj x hx => ((start.amplitude i).2.2 j hj x hx).trans prior⟩⟩
  have hphase : ∀ i, WeightedJetBound (ordinaryGrade J m 0) r₀ O (fderiv ℝ (data.phase i)) R' :=
    fun i => ⟨(start.phase i).1.trans prior, fun j hj x hx => ((start.phase i).2 j hj x hx).trans prior⟩
  refine ⟨start.smooth, start.first, hraw, ?_, start.units, start.pair, start.spare, hamp, hphase, start.shape⟩
  intro sl
  rcases sl with i | (u | (old | new))
  · exact oldMaterial (.inl i)
  · exact oldMaterial (.inr (.inl u))
  · exact oldMaterial (.inr (.inr old))
  · exact regular new

/-- A compact material buffer gives an initial width for the entire
frame. The value of each actual isometric column is one; only its
positive derivatives require decreasing the width. -/
theorem completeInitialFrame_width (grade : ℕ) (K U : Set (Eu n)) (hK : IsCompact K) (hU : IsOpen U)
    (inside : K ⊆ U) (seed : Eu n → Eu q →ₗᵢ[ℝ] Eu p)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (fun x => seed x (EuclideanSpace.basisFun (Fin q) ℝ i)) U) :
    ∃ bound>0, bound≤1 ∧ ∀ r₀ : Width, (r₀:ℝ)≤bound →
      ∀ i : Fin q, JetBudget grade r₀ U K (fun x => seed x (EuclideanSpace.basisFun (Fin q) ℝ i)) 2 := by
  let axis := fun (i : Fin q) x => seed x (EuclideanSpace.basisFun (Fin q) ℝ i)
  have unit (i : Fin q) (x : Eu n) : ‖axis i x‖=1 := by simp [axis]
  obtain ⟨r,hr,hr1,buy⟩ := exists_initial_material_width grade 1 1 (by norm_num) (by norm_num) (fun _ : Fin q => K)
    (fun _ => U) (fun _ => hK) (fun _ => hU) (fun _ => inside) axis smooth (fun i x _ => (unit i x).le)
  exact ⟨r,hr,hr1,fun s hs i => by simpa only [show (1:ℝ)+1=2 by norm_num] using (buy s hs i).1⟩

/-- Uniform prefix purchase of every complete frame axis, using the
same finite positions even when the width and all amplitudes are late.
The charge and slope threshold precede the initial data and widths. -/
theorem exists_completeOrdinaryFrame_prices (J : ℕ) (φ : Fin m → Eu n → ℝ)
    (Ω : ℕ → Set (Eu n)) (K : Fin m → Set (Eu n)) (openO : ∀ l, IsOpen (Ω l))
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i, K i ⊆ Ω i.val) (nest : ∀ i, Ω (i.val+1) ⊆ K i)
    (phase : ∀ i, ContDiffOn ℝ ∞ (φ i) (Ω 0)) (B a R : ℝ) (ha : 0<a) (hR : 0≤R) :
    ∃ P>0, ∃ strength>0, ∀ (data : Recipe (Eu n) m k), data.phase=φ →
      ∀ (r₀ : Width) (r : Fin m → Width) (A e₀ : ℝ), (r₀:ℝ)≤1 → 0<A → A≤strength →
      (∀ i, (r i:ℝ) ≤ previousWidth r₀ r i.val) →
      ∀ (cols : InitialColumns (Eu n) p m k) (F : Eu n → Eu p) (extra : E → Eu n → Eu p) (seed : Fin q → Eu n → Eu p),
      let L := A/(r₀:ℝ)
      OrdinaryStart J data cols extra F (Ω 0) r₀ L B a R e₀ →
      (∀ i, ContDiffOn ℝ ∞ (seed i) (Ω 0) ∧ WeightedJetBound (ordinaryGrade J m 0) r₀ (Ω 0) (seed i) (max R 2) ∧
        ∀ x∈Ω 0, seed i x∈firstJetNormal (fderiv ℝ F x)) →
      ∀ j ≤ m, let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) j
      OrdinaryPrefixBound J j data cols (Sum.elim extra seed) F Ω r₀ r L B a e₀ P ∧
      ∀ i, ContDiffOn ℝ ∞ (st.read (seed i)) (Ω j) ∧
        WeightedJetBound (ordinaryGrade J m j) (previousWidth r₀ r j) (Ω j) (st.read (seed i)) P ∧
          ∀ x∈Ω j, st.read (seed i) x∈firstJetNormal (fderiv ℝ st.F x) := by
  obtain ⟨P,hP,s,hs,buy⟩ := exists_ordinary_history_prices_uniform (dv:=p) (χ:=E ⊕ Fin q) (k:=k)
    J φ Ω K openO compact inside nest phase B a (max R 2) ha (hR.trans (le_max_left _ _))
  refine ⟨P,hP,s,hs,?_⟩
  intro data ph r₀ r A e₀ one pos budget descending cols F extra seed L prior hseed jj hj st
  have start := ordinaryStart_insertAxes data cols extra seed F (Ω 0) r₀ L B a R (max R 2) e₀ (le_max_left _ _) prior hseed
  have stage := buy data ph r₀ r A e₀ one pos budget descending cols (Sum.elim extra seed) F start jj hj
  exact ⟨stage,fun i => stage.materials (.inr (.inr (.inr i)))⟩

end Initial

section Pulse

variable {n p m k q : ℕ}

private theorem restrict_axis_budget {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g j : ℕ} {r s : Width} {O U : Set (Eu n)} {f : Eu n → Y} {A B : ℝ}
    (grade : j≤g) (width : (s:ℝ)≤r) (inside : U⊆O) (price : A≤B) (hb : WeightedJetBound g r O f A) :
    WeightedJetBound j s U f B := by
  refine ⟨hb.1.trans price,?_⟩
  intro l hl x hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le width l) (norm_nonneg _)).trans
    ((hb.2 l (hl.trans grade) x (inside hx)).trans price)

private theorem normalRotation_mem (H : Submodule ℝ (Eu p)) (a b X : Eu p) (aH : a∈H) (bH : b∈H) (xh : X∈H) :
    PulseRotation.rotation a b X∈H := by
  have skew (v : Eu p) : PulseRotation.skew a b v∈H := by
    have eqn : PulseRotation.skew a b v=inner ℝ a v • b-inner ℝ b v • a := by simp [PulseRotation.skew]
    rw [eqn]
    exact H.sub_mem (H.smul_mem _ bH) (H.smul_mem _ aH)
  change X+PulseRotation.skew a b X+(1+inner ℝ a b)⁻¹ • PulseRotation.skew a b (PulseRotation.skew a b X) ∈ H
  exact H.add_mem (H.add_mem xh (skew _)) (H.smul_mem _ (skew _))

private theorem euclideanNormal (F : Eu n → Eu p) (x : Eu n) :
    normalSpace (I:=𝓘(ℝ,Eu n)) F x=firstJetNormal (fderiv ℝ F x) := by
  unfold normalSpace
  rw [mfderiv_eq_fderiv] <;> rfl

/-- The rotation is priced on the fixed compact material buffer. The
normal polar is priced on the smaller open domain where the actual
post-pulse differential satisfies its gap. Both prices precede that
late domain, final state and radius. -/
theorem exists_completePulseFrame_prices (J : ℕ) (ψ : Eu n → ℝ) (K O : Set (Eu n)) (compact : IsCompact K)
    (openO : IsOpen O) (inside : K ⊆ O) (smooth : ContDiffOn ℝ ∞ ψ O)
    (B a Rold Rnew : ℝ) (ha : 0<a) (hp : 0≤Rold) (hn : 0≤Rnew) :
    ∃ C>0, ∀ (data : Recipe (Eu n) m k), data.pulsePhase=ψ →
    ∀ (cols : InitialColumns (Eu n) p m k) (st : State (Eu n) p) (seed : Fin q → Eu n → Eu p)
      (rprev s : Width) (μ : ℝ), (s:ℝ)≤rprev → (rprev:ℝ)≤1 →
    ∀ (U : Set (Eu n)), IsOpen U → U⊆K →
      let next := pulseStep (n:=n) data cols st s μ
      let spare := st.read cols.spare
      let weak := fun i => st.read (cols.weak i)
      let weighted := fun x i => data.weight i x • weak i x
      let weights := fun x i => data.weight i x
      let A := fderiv ℝ st.F
      let A' := fderiv ℝ next.F
      ContDiffOn ℝ ∞ st.F O → ContDiffOn ℝ ∞ next.F U →
      (∀ x∈U, A x∈FirstJetClass.firstJets B a ∧ ‖A' x-A x‖≤a/6) →
      WeightedJetBound J rprev U A Rold → WeightedJetBound J s U A' Rnew →
      ContDiffOn ℝ ∞ spare O → ContDiffOn ℝ ∞ weights O → ContDiffOn ℝ ∞ weighted O →
      WeightedJetBound J rprev U spare Rold → WeightedJetBound J rprev U weights Rold →
      WeightedJetBound J rprev U weighted Rold →
      (∀ x∈O, inner ℝ (spare x) (spare x)=1 ∧ (∀ i, |data.weight i x|≤1) ∧
        ∀ i, data.weight i x≠0 → inner ℝ (spare x) (weak i x)=0 ∧ inner ℝ (weak i x) (weak i x)=1) →
      (∀ x∈U, spare x∈firstJetNormal (A x) ∧
        (∀ θ, pulseK data cols st (x,θ)∈firstJetNormal (A x))) →
      (∀ i, ContDiffOn ℝ ∞ (st.read (seed i)) O ∧ WeightedJetBound J rprev U (st.read (seed i)) Rold ∧
        ∀ x∈U, st.read (seed i) x∈firstJetNormal (A x)) →
      ∀ i, ContDiffOn ℝ ∞ (next.read (seed i)) U ∧ WeightedJetBound J s U (next.read (seed i)) C := by
  obtain ⟨rotCost,hrot,rotate⟩ := exists_pulse_working_material_prices (rn:=n) (rv:=p) J k ψ K O
    compact openO inside smooth Rold hp
  let reserve := max Rold (max rotCost Rnew)
  have old_le : Rold≤reserve := le_max_left _ _
  have rot_le : rotCost≤reserve := (le_max_left _ _).trans (le_max_right _ _)
  have new_le : Rnew≤reserve := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C,hC,polar⟩ := exists_adjacent_normal_material_prices (n:=n) (N:=p) J B a reserve ha (hp.trans old_le)
  refine ⟨C,hC,?_⟩
  intro data eqn cols st seed rprev s μ hsr hr U opened subset next spare weak weighted weights A A'
    preReg postReg gap preRaw postRaw spReg weightReg weakReg spRaw weightRaw weakRaw geometry perp prior i
  let unit := fun x => pulseUnit data cols st s x
  let rotated := fun x => PulseRotation.rotation (spare x) (unit x) (st.read (seed i) x)
  have moved := rotate s (hsr.trans hr) U subset spare data.weight weak (st.read (seed i)) spReg weightReg weakReg (prior i).1 geometry
    (restrict_axis_budget le_rfl hsr Subset.rfl le_rfl spRaw) (restrict_axis_budget le_rfl hsr Subset.rfl le_rfl weightRaw)
    (restrict_axis_budget le_rfl hsr Subset.rfl le_rfl weakRaw) (restrict_axis_budget le_rfl hsr Subset.rfl le_rfl (prior i).2.1)
  subst ψ
  have rh : ContDiffOn ℝ ∞ rotated O := moved.1
  have rb : WeightedJetBound J s U rotated rotCost := moved.2
  have nr (x : Eu n) (hx : x∈U) : rotated x∈firstJetNormal (A x) := by
    let H := firstJetNormal (A x)
    have acc := (perp x hx).2 ((s:ℝ)⁻¹*data.pulsePhase x)
    exact normalRotation_mem H (spare x) (unit x) _ (perp x hx).1 (H.smul_mem _ acc) ((prior i).2.2 x hx)
  have paid := polar s U U opened Subset.rfl A A' rotated
    ((preReg.mono (subset.trans inside)).fderiv_of_isOpen (m:=∞) opened (by simp))
    (postReg.fderiv_of_isOpen (m:=∞) opened (by simp)) (rh.mono (subset.trans inside))
    (fun x hx => (gap x hx).1) (fun x hx => (gap x hx).2) nr
    (restrict_axis_budget le_rfl hsr Subset.rfl old_le preRaw)
    (restrict_axis_budget le_rfl le_rfl Subset.rfl new_le postRaw)
    (restrict_axis_budget le_rfl le_rfl Subset.rfl rot_le rb)
  have actual : next.read (seed i) = fun x => actualPolarOperator (firstJetNormal (A' x)).starProjection
      (firstJetNormal (A x)).starProjection (rotated x) := by
    funext x
    dsimp only [State.read,next,pulseStep,normalTransport,ContinuousLinearMap.comp_apply]
    simp only [euclideanNormal] <;> rfl
  rw [actual]
  exact paid

end Pulse

section Reader

variable {n p q m k d J : ℕ} {Reg Lab Donor Copy M Rest : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- Project a varying physical axis into the fixed coordinate slot i.
This is a constant linear operation of norm at most one, so all
derivatives of the actual transported input are retained. -/
def frameAxisReader (i : Fin q) : Eu p →L[ℝ] (Eu p →L[ℝ] Eu q) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => (innerSL ℝ v).smulRight (EuclideanSpace.basisFun (Fin q) ℝ i)
    map_add' := by
      intro v w
      ext z : 1
      change inner ℝ (v+w) z • EuclideanSpace.basisFun (Fin q) ℝ i =
        inner ℝ v z • EuclideanSpace.basisFun (Fin q) ℝ i + inner ℝ w z • EuclideanSpace.basisFun (Fin q) ℝ i
      rw [inner_add_left,add_smul]
    map_smul' := by
      intro a v
      ext z : 1
      change inner ℝ (a • v) z • EuclideanSpace.basisFun (Fin q) ℝ i = a • (inner ℝ v z • EuclideanSpace.basisFun (Fin q) ℝ i)
      rw [real_inner_smul_left,smul_smul] }

theorem frameAxisReader_norm (i : Fin q) : ‖frameAxisReader (p:=p) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖inner ℝ v z • EuclideanSpace.basisFun (Fin q) ℝ i‖ ≤ ‖v‖*‖z‖
  have he : ‖EuclideanSpace.basisFun (Fin q) ℝ i‖ = 1 := (EuclideanSpace.basisFun (Fin q) ℝ).orthonormal.1 i
  rw [norm_smul, Real.norm_eq_abs, he, mul_one]
  exact norm_inner_le_norm (𝕜 := ℝ) v z

private theorem price_fixed_reader {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Eu n → X} (L : X →L[ℝ] Y) (unit : ‖L‖≤1)
    {r : Width} {O S : Set (Eu n)} (hO : IsOpen O) (inside : S ⊆ O) {a : ℝ}
    (paid : JetBudget J r O S f a) : JetBudget J r O S (L ∘ f) a := by
  refine ⟨L.contDiff.comp_contDiffOn paid.1,paid.2.1,?_⟩
  intro j hj x hx
  have cost := L.norm_iteratedFDeriv_comp_left (paid.1.contDiffAt (hO.mem_nhds (inside hx)))
    (show (j:ℕ∞ω)≤J by exact_mod_cast hj)
  exact (mul_le_mul_of_nonneg_left (cost.trans (mul_le_of_le_one_left (norm_nonneg _) unit))
    (pow_nonneg r.property.le j)).trans (paid.2.2 j hj x hx)

private theorem constant_native_price {O S : Set (Eu n)} (c : ℝ) :
    JetBudget J nativeScale O S (fun _ => c) |c| := by
  refine ⟨contDiffOn_const,abs_nonneg _,?_⟩
  intro j hj y hy
  cases j with
  | zero => simp [Real.norm_eq_abs]
  | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j),abs_nonneg]

private theorem transfer_native_price {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O S : Set (Eu n)} (hO : IsOpen O) (inside : S⊆O) {f g : Eu n → Y} {a : ℝ}
    (same : EqOn f g O) (paid : JetBudget J nativeScale O S g a) : JetBudget J nativeScale O S f a := by
  refine ⟨paid.1.congr (fun _ h => same h),paid.2.1,?_⟩
  intro j hj y hy
  rw [((same.eventuallyEq_of_mem (hO.mem_nhds (inside hy))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact paid.2.2 j hj y hy

/-- The held gain is one outside ordinary slots. On the ordinary slots
it is affine in the cutoff with slope in [-1,0], uniformly in C≥1. -/
theorem oldFrame_gain_budget (f : OldFrame n p q) (C : ℝ) (hC : 1≤C) (i : Fin q)
    {O S : Set (Eu n)} (opened : IsOpen O) (observed : S ⊆ O) {bill : ℝ} (hbill : 0≤bill)
    (cutoff : f.kind i=.ordinary → JetBudget J nativeScale O S (f.cutoff i) bill) :
    JetBudget J nativeScale O S (f.gain C i) (1+bill) := by
  have one : JetBudget J nativeScale O S (fun _ => (1:ℝ)) 1 := by simpa using (constant_native_price (J:=J) (O:=O) (S:=S) 1)
  cases tag : f.kind i with
  | ordinary =>
    have pos : 0<C := zero_lt_one.trans_le hC
    have invbound : C⁻¹ ≤ 1 := (inv_le_one₀ pos).2 hC
    have coeff : |C⁻¹-1|≤1 := by rw [abs_of_nonpos (by linarith : C⁻¹-1≤0)]; linarith [inv_pos.mpr pos]
    have affine : f.gain C i = (fun _ : Eu n => (1:ℝ)) + (C⁻¹-1) • f.cutoff i := by
      funext y
      simp only [OldFrame.gain,tag,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
      ring
    rw [affine]
    exact (JetBudget.add opened observed one (JetBudget.const_smul opened observed _ (cutoff tag))).le
      (add_le_add le_rfl (mul_le_of_le_one_left hbill coeff))
  | pulse =>
    have h1 : f.gain C i = fun _ => (1:ℝ) := funext fun y => by simp [OldFrame.gain,tag]
    rw [h1]
    exact one.le (by linarith : (1:ℝ)≤1+bill)
  | spare =>
    have h1 : f.gain C i = fun _ => (1:ℝ) := funext fun y => by simp [OldFrame.gain,tag]
    rw [h1]
    exact one.le (by linarith : (1:ℝ)≤1+bill)

/-- The complete reader is the sum of the actual q weighted axis
readers. The price includes derivatives of the cutoff and of the
transported local axis. -/
theorem completeOldFrame_reader_budget (f : OldFrame n p q) (C : ℝ) (hC : 1≤C) {O S : Set (Eu n)}
    (opened : IsOpen O) (observed : S ⊆ O) (axisBill cutoffBill : ℝ) (cutPos : 0≤cutoffBill)
    (cutoff : ∀ i, f.kind i=.ordinary → JetBudget J nativeScale O S (f.cutoff i) cutoffBill)
    (axis : ∀ i, JetBudget J nativeScale O S (fun y => f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)) axisBill) :
    JetBudget J nativeScale O S (f.reader C) ((q:ℝ)*((2:ℝ)^J*(1+cutoffBill)*axisBill)) := by
  let bill := (2:ℝ)^J*(1+cutoffBill)*axisBill
  have row (i : Fin q) : JetBudget J nativeScale O S (f.rowReader C i) bill := by
    have pay := price_fixed_reader (frameAxisReader i) (frameAxisReader_norm i) opened observed (axis i)
    let gain := oldFrame_gain_budget f C hC i opened observed cutPos (cutoff i)
    have same : f.rowReader C i = fun y => f.gain C i y •
        (frameAxisReader i (f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i))) := by
      funext y
      ext z : 1
      change inner ℝ (f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)) z • (f.gain C i y • EuclideanSpace.basisFun (Fin q) ℝ i) =
        f.gain C i y • (inner ℝ (f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)) z • EuclideanSpace.basisFun (Fin q) ℝ i)
      rw [smul_comm]
    rw [same]
    exact JetBudget.smul opened observed gain pay
  have summed : JetBudget J nativeScale O S (f.reader C) (∑ _i : Fin q, bill) := by
    let I : Finset (Fin q) := Finset.univ
    refine ⟨ContDiffOn.sum (fun i _ => (row i).1),Finset.sum_nonneg (fun i _ => (row i).2.1),?_⟩
    intro j hj y hy
    have order : (j:ℕ∞ω) ≤ J := by exact_mod_cast hj
    change (1:ℝ)^j*‖iteratedFDeriv ℝ j (fun x => ∑ i, f.rowReader C i x) y‖ ≤ _
    rw [one_pow,one_mul,iteratedFDeriv_fun_sum_apply (fun i _ => ((row i).1.contDiffAt (opened.mem_nhds (observed hy))).of_le order)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => by
      simpa only [nativeScale,one_pow,one_mul] using (row i).2.2 j hj y hy))
  simpa [bill,nsmul_eq_mul] using summed

/-- Pull all the actual chart-state axes into the terminal observations.
The state comparison acts on the whole old transport operator; the
initial true frame is evaluated at the same material point on both
sides. -/
theorem actualCompleteFrame_reader [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
    (w : Window Reg Lab Donor Copy n d p) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (data : Recipe M m k)
    (χ : Fin m → M → ℝ) (accel : M → Eu p) (F : M → Eu p) (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,Eu n)) F x)
    (globalState : State M p) (carried : Carries (n:=n) F globalState) (localState : State (Eu n) p)
    (e : OpenPartialHomeomorph M (Eu n)) (U : Set (Eu n)) (chart : globalState.InChart localState e U)
    (r : Width) (small : (w.scale:ℝ)≤r) (mapped : MapsTo w.point w.domain U)
    (opened : IsOpen w.domain) (observed : w.observations⊆w.domain) (hC : 1≤w.C)
    (axisBill cutoffBill : ℝ) (cutPos : 0≤cutoffBill)
    (axis : ∀ i : Fin q, JetBudget J r U (w.point '' w.observations)
      (localState.read (fun z => (seed (e.symm z) (EuclideanSpace.basisFun (Fin q) ℝ i) : Eu p))) axisBill)
    (cuts : ∀ i : Fin m, JetBudget J r U (w.point '' w.observations) (χ i ∘ e.symm) cutoffBill) :
    let pa := fun y => recipeCarriedAxes F seed globalState carried (e.symm (w.point y))
    let frame := recipeTerminalFrame names data χ e.symm w.point pa accel
    JetBudget J nativeScale w.domain w.observations (frame.reader w.C) ((q:ℝ)*((2:ℝ)^J*(1+cutoffBill)*axisBill)) := by
  intro pa frame
  apply completeOldFrame_reader_budget frame w.C hC opened observed axisBill cutoffBill cutPos
  · intro j hj
    rcases tag : names j with a | (u | b)
    · have eqn : frame.cutoff j = (χ a ∘ e.symm) ∘ w.point := by
        funext y
        simp [frame,recipeTerminalFrame,tag]
      rw [eqn]
      exact lastPhysicalBudget_native w U r small mapped _ _ (cuts a)
    · simp [frame,recipeTerminalFrame,recipeKind,tag] at hj
    · simp [frame,recipeTerminalFrame,recipeKind,tag] at hj
  · intro i
    let v := fun z => (seed (e.symm z) (EuclideanSpace.basisFun (Fin q) ℝ i) : Eu p)
    apply transfer_native_price opened observed (g := (localState.read v) ∘ w.point)
    · intro y hy
      exact congrArg (fun T : Eu p →L[ℝ] Eu p => T (v (w.point y))) (chart.operator_eq (mapped hy))
    · exact lastPhysicalBudget_native w U r small mapped _ _ (axis i)

end Reader

section History

variable {n p q m k : ℕ}

/-- Native full-frame prices on the end state of TB07's actual chart
history. The auxiliary list is enlarged for the ordinary induction;
the pulse fields themselves still use precisely their original weights.
The final derivative bound is the already purchased pulse output. -/
theorem exists_completePreterminalFrame_prices (J : ℕ) (φ : Fin m → Eu n → ℝ) (ψ : Eu n → ℝ)
    (Ω : ℕ → Set (Eu n)) (K : Fin m → Set (Eu n)) (openO : ∀ j, IsOpen (Ω j))
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i, K i ⊆ Ω i.val) (nest : ∀ i, Ω (i.val+1) ⊆ K i)
    (phase : ∀ i, ContDiffOn ℝ ∞ (φ i) (Ω 0)) (Kp : Set (Eu n)) (kp : IsCompact Kp) (endK : Kp⊆Ω m)
    (pulse : ContDiffOn ℝ ∞ ψ (Ω m)) (B a R newBill : ℝ) (ha : 0<a) (hR : 0≤R) (hNew : 0≤newBill) :
    ∃ cap>0, ∃ Amax>0, ∀ (data : Recipe (Eu n) m k), data.phase=φ → data.pulsePhase=ψ →
    ∀ (r₀ : Width) (r : Fin m → Width) (s : Width) (A e₀ : ℝ), (r₀:ℝ)≤1 → 0<A → A≤Amax →
      (∀ i, (r i:ℝ)≤previousWidth r₀ r i.val) → (s:ℝ) ≤ previousWidth r₀ r m →
    ∀ (cols : InitialColumns (Eu n) p m k) (F : Eu n → Eu p) (seed : Fin q → Eu n → Eu p) (U : Set (Eu n)),
      IsOpen U → U⊆Kp →
      let L := A/(r₀:ℝ)
      let prev := previousWidth r₀ r m
      let weak := fun (i : Fin k) x => data.weight i x • cols.weak i x
      let st := ordinaryPrefix (n:=n) data cols F r (fun i => L*(r i:ℝ)) m
      let next := realize (n:=n) data cols F r (fun i => L*(r i:ℝ)) s (L*(s:ℝ)) (m+1)
      OrdinaryStart J data cols weak F (Ω 0) r₀ L B a R e₀ →
      (∀ i, ContDiffOn ℝ ∞ (seed i) (Ω 0) ∧ WeightedJetBound (ordinaryGrade J m 0) r₀ (Ω 0) (seed i) (max R 2) ∧
        ∀ x∈Ω 0, seed i x∈firstJetNormal (fderiv ℝ F x)) →
      (∀ i, ContDiffOn ℝ ∞ (data.weight i) (Ω m) ∧ WeightedJetBound J prev U (data.weight i) R) →
      ContDiffOn ℝ ∞ data.pulseAmplitude (Ω m) → WeightedJetBound J prev U data.pulseAmplitude R →
      (∀ x∈Ω m, inner ℝ (st.read cols.spare x) (st.read cols.spare x)=1 ∧ (∀ i, |data.weight i x|≤1) ∧
        ∀ i, data.weight i x ≠ 0 → inner ℝ (st.read cols.spare x) (st.read (cols.weak i) x)=0 ∧
          inner ℝ (st.read (cols.weak i) x) (st.read (cols.weak i) x)=1) →
      (∀ x∈U, ∀ θ, pulseK data cols st (x,θ) ∈ firstJetNormal (fderiv ℝ st.F x)) →
      ContDiffOn ℝ ∞ next.F U → WeightedJetBound J s U (fderiv ℝ next.F) newBill →
      (∀ x∈U, ‖fderiv ℝ next.F x-fderiv ℝ st.F x‖≤(ordinaryReserves B a m).2/6) →
      ∀ i, ContDiffOn ℝ ∞ (next.read (seed i)) U ∧ WeightedJetBound J s U (next.read (seed i)) cap := by
  obtain ⟨P,hP,Amax,hMax,go⟩ := exists_completeOrdinaryFrame_prices (p:=p) (q:=q) (k:=k) (E:=Fin k)
    J φ Ω K openO compact inside nest phase B a R ha hR
  let bound := max P R
  have p_le : P≤bound := le_max_left _ _
  have r_le : R≤bound := le_max_right _ _
  have pos (l : ℕ) : 0<(ordinaryReserves B a l).2 := by
    induction l with
    | zero => exact ha
    | succ l ih => exact div_pos ih (by norm_num)
  obtain ⟨cap,hcap,pay⟩ := exists_completePulseFrame_prices (p:=p) (m:=m) (k:=k) (q:=q) J ψ Kp (Ω m)
    kp (openO m) endK pulse _ _ bound newBill (pos m) (hP.le.trans p_le) hNew
  refine ⟨cap,hcap,Amax,hMax,?_⟩
  intro data ph ps r₀ r s A e₀ one hA size down endWidth cols F seed U opened subset L prev weak st next
    start axes wt amp ampB geometry polarNormal lastSmooth lastRaw gap
  obtain ⟨old,full⟩ := go data ph r₀ r A e₀ one hA size down cols F weak seed start axes m le_rfl
  have endWidthOne (j : ℕ) (hj : j ≤ m) : (previousWidth r₀ r j:ℝ) ≤ r₀ := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let i : Fin m := ⟨j,by omega⟩
      rw [show j+1=i.val+1 from rfl,previousWidth_succ]
      exact (down i).trans (ih (by omega))
  have sub := subset.trans endK
  have hi : J ≤ ordinaryGrade J m m := by simp [ordinaryGrade]
  have spare := old.materials (.inr (.inl ()))
  have bank (i : Fin k) := old.materials (.inr (.inr (.inl i)))
  have joint := pulse_raw_of_transported_columns J k prev (Ω m) U (openO m) sub bound (hP.le.trans p_le)
    st.G cols.spare data.weight cols.weak data.pulseAmplitude spare.1 (fun i => (wt i).1) (fun i => (bank i).1) amp
    (restrict_axis_budget hi le_rfl sub p_le spare.2.1)
    (fun i => restrict_axis_budget le_rfl le_rfl Subset.rfl r_le (wt i).2)
    (fun i => restrict_axis_budget hi le_rfl sub p_le (bank i).2.1)
    (restrict_axis_budget le_rfl le_rfl Subset.rfl r_le ampB)
  have nextEq : next = pulseStep (n:=n) data cols st s (L*(s:ℝ)) := by
    simp only [next,realize,if_neg (Nat.not_succ_le_self m),st]
  have after := pay data ps cols st seed prev s (L*(s:ℝ)) endWidth ((endWidthOne m le_rfl).trans one)
    U opened subset old.smooth (nextEq ▸ lastSmooth) (fun x hx => ⟨old.first x (sub hx),nextEq ▸ gap x hx⟩)
    (restrict_axis_budget hi le_rfl sub p_le old.raw) (nextEq ▸ lastRaw) spare.1 joint.1.1 joint.2.1.1
    (restrict_axis_budget hi le_rfl sub p_le spare.2.1) joint.1.2 joint.2.1.2 geometry
    (fun x hx => ⟨spare.2.2 x (sub hx),polarNormal x hx⟩)
    (fun i => ⟨(full i).1,restrict_axis_budget hi le_rfl sub p_le (full i).2.1,fun x hx => (full i).2.2 x (sub hx)⟩)
  exact nextEq.symm ▸ after

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

/-- Pointwise rotation geometry in a true chart. Zero-weight weak
axes are never required to be normal or to have a lower norm bound.
The acceleration itself is measured in the carried normal space. -/
theorem chartPulse_frameGeometry (data : Recipe M m k) (cols : InitialColumns M p m k)
    (F : M → Eu p) (state : State M p) (localState : State (Eu n) p) (valid : cols.Valid (n:=n) data F)
    (carry : Carries (n:=n) F state) (e : OpenPartialHomeomorph M (Eu n)) (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (O : Set (Eu n)) (opened : IsOpen O) (inside : O⊆e.target) (reads : state.InChart localState e O)
    (regular : ∀ x∈O, MDifferentiableAt IM 𝓘(ℝ,Eu p) state.F (e.symm x)) :
    let d := data.inChart e
    let b := cols.inChart e
    let spare := localState.read b.spare
    let weak := fun i => localState.read (b.weak i)
    (∀ x∈O, inner ℝ (spare x) (spare x)=1 ∧ (∀ i, |d.weight i x|≤1) ∧
      ∀ i, d.weight i x≠0 → inner ℝ (spare x) (weak i x)=0 ∧ inner ℝ (weak i x) (weak i x)=1) ∧
    (∀ x∈O, ∀ θ, pulseK d b localState (x,θ)∈firstJetNormal (fderiv ℝ localState.F x)) := by
  intro d b spare weak
  have idn (x : Eu n) (hx : x∈O) (v : M → Eu p) :
      localState.read (v ∘ e.symm) x=state.read v (e.symm x) :=
    (congrArg (fun A : Eu p →L[ℝ] Eu p => A (v (e.symm x))) (reads.operator_eq hx)).symm
  have sp (x : Eu n) (hx : x∈O) : spare x=state.read cols.spare (e.symm x) := idn x hx _
  have wk (i : Fin k) (x : Eu n) (hx : x∈O) : weak i x=state.read (cols.weak i) (e.symm x) := idn x hx _
  refine ⟨?_,?_⟩
  · intro x hx
    rw [sp x hx]
    have hm := valid.spare_mem (e.symm x)
    refine ⟨(carry.inner_eq _ _ _ hm hm).trans (valid.spare_inner _),fun i => valid.weight_abs i _,?_⟩
    intro i hi
    rw [wk i x hx]
    have hw := valid.weak_mem i (e.symm x) hi
    exact ⟨(carry.inner_eq _ _ _ hm hw).trans (valid.spare_weak i _ hi),
           (carry.inner_eq _ _ _ hw hw).trans (valid.weak_inner i _ hi)⟩
  · intro x hx θ
    let H := firstJetNormal (fderiv ℝ localState.F x)
    have same : normalSpace (I:=IM) state.F (e.symm x)=H := by
      rw [← chart_firstJetNormal_eq state.F e chart x (inside hx) (regular x hx),
        (reads.map_eq.eventuallyEq_of_mem (opened.mem_nhds hx)).fderiv_eq (𝕜:=ℝ)]
    have spmem : spare x∈H := by
      rw [sp x hx,← same]
      exact carry.mem _ _ (valid.spare_mem _)
    have wmem (i : Fin k) (hi : d.weight i x≠0) : weak i x∈H := by
      rw [wk i x hx,← same]
      exact carry.mem _ _ (valid.weak_mem i _ hi)
    change PulseWindowAcceleration.acceleration (spare x) (fun i => d.weight i x) (fun i => weak i x) θ ∈ H
    rw [← PulseRotationBudget.modelAcceleration_actual]
    apply H.add_mem spmem
    apply Submodule.sum_mem
    intro i _
    apply H.add_mem (H.smul_mem _ spmem)
    apply H.smul_mem
    by_cases active : d.weight i x = 0
    · simp [active]
    · exact H.smul_mem _ (wmem i active)

end History

section Donors

open CriticalEmbedding.NewBatch09

variable {n p q d J : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- The payer reads the unnormalized physical shape before multiplying
by its held gain. In particular, recovering the donor cost does not
require a lower bound on any cutoff or on any weak weight. -/
theorem unweightedReaderModel_axis (f : OldFrame n p q) (C : ℝ) (point : Eu n → Eu n) (y : Eu n)
    (i : Fin q) (v z : Eu n) :
    normalHessianPair (f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)) (unweightedReaderModel f C point y) v z =
      f.modelWeight C i y*fderiv ℝ (f.phase i) (point y) v*fderiv ℝ (f.phase i) (point y) z := by
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  rw [normalHessianPair_apply,unweightedReaderModel_apply,inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_smul_right,(f.frame y).inner_map_map,real_inner_self_eq_norm_sq,e.norm_eq_one]
    ring
  · intro j _ ne
    rw [real_inner_smul_right,(f.frame y).inner_map_map,e.orthonormal.inner_eq_zero (Ne.symm ne),mul_zero]
  · simp

private theorem recipeWindow_donorError_eq (w : Window Reg Lab Donor Copy n d p) (physical : Eu n → Eu p)
    (f : OldFrame n p q) (payer : Donor → Fin q) (L : ℝ) (hL : 0 < L) (strength : w.μ = L * (w.scale : ℝ))
    (smooth : ∀ y ∈ w.domain, ContDiffAt ℝ 2 physical (w.point y))
    (normal : ∀ y ∈ w.domain, ∀ v : Eu q, f.frame y v ∈ firstJetNormal (fderiv ℝ physical (w.point y)))
    (j : Donor) :
    let actual := recipeMaterialWindow w physical f payer
    let err := PulseStageMetricBudget.oldError physical L (heldPhysicalArray w f)
    let col := fun y => f.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j))
    EqOn (fun y => normalizedNormalShapeRow actual.μ actual.old (actual.donorColumn j) y -
        actual.donorStrength j y • actual.rank j y)
      (fun y => normalHessianPair (col y) (err (w.point y))) w.domain := by
  intro actual err col y hy
  ext a b : 2
  have project := congrArg (fun T : Eu n →L[ℝ] Eu n →L[ℝ] ℝ => T a b)
    (normalHessianPair_nativeSecondFormArray physical (w.point y) (col y) (normal y hy _))
  change inner ℝ (col y) (nativeSecondFormArray physical (w.point y) a b) =
    inner ℝ (col y) (fderiv ℝ (fderiv ℝ physical) (w.point y) a b) at project
  have model := unweightedReaderModel_axis f w.C w.point y (payer j) a b
  change inner ℝ (col y) (unweightedReaderModel f w.C w.point y a b) = _ at model
  have nativeDer := nativePosition_fderiv physical w.center w.scale y ((smooth y hy).differentiableAt (by norm_num))
  have nativeNormal : col y ∈ firstJetNormal (fderiv ℝ (nativePosition physical w.center w.scale) y) := by
    rw [nativeDer]
    exact normal y hy _
  have nativeProjection := congrArg (fun T : Eu n →L[ℝ] Eu n →L[ℝ] ℝ => T a b)
    (normalHessianPair_nativeSecondFormArray (nativePosition physical w.center w.scale) y (col y) nativeNormal)
  change inner ℝ (col y) (nativeSecondFormArray (nativePosition physical w.center w.scale) y a b) =
    inner ℝ (col y) (fderiv ℝ (fderiv ℝ (nativePosition physical w.center w.scale)) y a b) at nativeProjection
  have hcoeff : w.μ⁻¹ * (w.scale : ℝ) = L⁻¹ := by
    rw [strength]; field_simp [w.scale.property.ne', hL.ne']
  have hsym : ∀ (ξ : StrongDual ℝ (Eu n)), sym ξ ξ a b = ξ a * ξ b := fun ξ => by
    simp [Installation.TerminalMetricBudget.sym]; ring
  change w.μ⁻¹ * inner ℝ (col y) (nativeSecondFormArray (nativePosition physical w.center w.scale) y a b) -
    (f.modelWeight w.C (payer j) y) * sym (actual.donorFirst j (w.point y)) (actual.donorFirst j (w.point y)) a b =
    inner ℝ (col y) ((L⁻¹ • nativeSecondFormArray physical (w.point y) - heldPhysicalArray w f (w.point y)) a b)
  rw [nativeProjection, native_hessian_apply physical w.center w.scale y a b (smooth y hy)]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_right, real_inner_smul_right,
    heldPhysicalArray, undoTerminalPoint_left, model, project, hsym, smul_eq_mul]
  have hd : actual.donorFirst j (w.point y) = fderiv ℝ (f.phase (payer j)) (w.point y) := rfl
  rw [hd]
  calc
    w.μ⁻¹ * ((w.scale : ℝ) * inner ℝ (col y) (fderiv ℝ (fderiv ℝ physical) (w.point y) a b)) -
        f.modelWeight w.C (payer j) y * (fderiv ℝ (f.phase (payer j)) (w.point y) a * fderiv ℝ (f.phase (payer j)) (w.point y) b)
      = (w.μ⁻¹ * (w.scale : ℝ)) * inner ℝ (col y) (fderiv ℝ (fderiv ℝ physical) (w.point y) a b) -
        f.modelWeight w.C (payer j) y * fderiv ℝ (f.phase (payer j)) (w.point y) a * fderiv ℝ (f.phase (payer j)) (w.point y) b := by ring
    _ = L⁻¹ * inner ℝ (col y) (fderiv ℝ (fderiv ℝ physical) (w.point y) a b) -
        f.modelWeight w.C (payer j) y * fderiv ℝ (f.phase (payer j)) (w.point y) a * fderiv ℝ (f.phase (payer j)) (w.point y) b := by rw [hcoeff]

section DonorErrorPrice

private local instance donor_diffNorm : NormedAddCommGroup (E n →L[ℝ] E p) := ContinuousLinearMap.toNormedAddCommGroup
private local instance donor_diffSpace : NormedSpace ℝ (E n →L[ℝ] E p) := inferInstance
private local instance donor_dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance donor_dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance donor_formNorm : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance donor_formSpace : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance
private local instance donor_hessNorm : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E p) := ContinuousLinearMap.toNormedAddCommGroup
private local instance donor_hessSpace : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E p) := inferInstance

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 2400000

private theorem donor_normal_row_price {O S : Set (Eu n)}
    (opened : IsOpen O) (observed : S ⊆ O)
    (col : Eu n → Eu p) (err : Eu n → Eu n →L[ℝ] Eu n →L[ℝ] Eu p)
    (row : Eu n → Eu n →L[ℝ] Eu n →L[ℝ] ℝ) (a e b : ℝ)
    (axis : JetBudget J nativeScale O S col a)
    (native : JetBudget J nativeScale O S err (e*b))
    (same : EqOn row (fun y => normalHessianPair (col y) (err y)) O) :
    JetBudget J nativeScale O S row (e*((2:ℝ)^J*a*b)) := by
  have combined : JetBudget J nativeScale O S
      (fun y => normalHessianPair (col y) (err y)) ((2:ℝ)^J*a*(e*b)) :=
    JetBudget.bilinear (X := E n) (A := E p)
      (B := E n →L[ℝ] E n →L[ℝ] E p) (G := E n →L[ℝ] E n →L[ℝ] ℝ)
      opened observed normalHessianPair norm_normalHessianPair_le_one axis native
  have fee : (2:ℝ)^J*a*(e*b) = e*((2:ℝ)^J*a*b) := by ring
  exact (transfer_native_price opened observed same combined).le fee.le

set_option maxHeartbeats 3000000 in
theorem recipeWindow_donorError (w : Window Reg Lab Donor Copy n d p) (physical : Eu n → Eu p)
    (f : OldFrame n p q) (payer : Donor → Fin q) (U : Set (Eu n)) (r : Width) (L B axisBill : ℝ)
    (hL : 0<L) (strength : w.μ=L*(w.scale:ℝ)) (small : (w.scale:ℝ)≤r)
    (opened : IsOpen w.domain) (observed : w.observations⊆w.domain) (inside : MapsTo w.point w.domain U)
    (smooth : ∀ y∈w.domain, ContDiffAt ℝ 2 physical (w.point y))
    (normal : ∀ y∈w.domain, ∀ v : Eu q, f.frame y v∈firstJetNormal (fderiv ℝ physical (w.point y)))
    (axis : ∀ i : Fin q, JetBudget J nativeScale w.domain w.observations (fun y => f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)) axisBill)
    (held : JetBudget J r U (w.point '' w.observations) (PulseStageMetricBudget.oldError physical L (heldPhysicalArray w f)) (w.eOld*B)) :
    let actual := recipeMaterialWindow w physical f payer
    ∀ j, JetBudget J nativeScale actual.domain actual.observations
      (fun y => normalizedNormalShapeRow actual.μ actual.old (actual.donorColumn j) y -
        actual.donorStrength j y • actual.rank j y) (w.eOld*((2:ℝ)^J*axisBill*B)) := by
  intro actual j
  let err := PulseStageMetricBudget.oldError physical L (heldPhysicalArray w f)
  let col := fun y => f.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j))
  let row := fun y => normalizedNormalShapeRow actual.μ actual.old (actual.donorColumn j) y -
    actual.donorStrength j y • actual.rank j y
  exact donor_normal_row_price (J := J) opened observed col (err ∘ w.point) row axisBill w.eOld B
    (axis (payer j)) (lastPhysicalBudget_native w U r small inside err (w.eOld*B) held)
    (recipeWindow_donorError_eq w physical f payer L hL strength smooth normal j)

end DonorErrorPrice

/-- Pay the actual donor columns' positive derivatives by the
previous-width ratio. This additional small factor applies to old
physical columns pulled into the terminal chart. -/
theorem recipeWindow_donorJets (w : Window Reg Lab Donor Copy n d p) (physical : Eu n → Eu p)
    (f : OldFrame n p q) (payer : Donor → Fin q) (r : Width) (U : Set (Eu n)) (sized : (w.scale:ℝ)≤r)
    (ratio : w.t=(w.scale:ℝ)/(r:ℝ)) (opened : IsOpen w.domain) (observed : w.observations⊆w.domain)
    (inside : MapsTo w.point w.domain U) (seed : Fin q → Eu n → Eu p)
    (matched : ∀ i, EqOn (fun y => f.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)) (seed i ∘ w.point) w.domain)
    (budget : ∀ j, JetBudget (J+1) r U (w.point '' w.observations) (seed (payer j)) (w.columnPrice j)) :
    let actual := recipeMaterialWindow w physical f payer
    ∀ j, ContDiffOn ℝ (J+1:ℕ) (actual.donorColumn j) actual.domain ∧
      (∀ y, ‖actual.donorColumn j y‖=1) ∧ 0≤actual.columnPrice j ∧
      positiveJets J actual.observations (actual.donorColumn j) (actual.t*actual.columnPrice j) := by
  intro actual j
  have native := lastPhysicalBudget_native w U r sized inside _ _ (budget j)
  have same := matched (payer j)
  have pos := previous_width_positiveJets J w.observations (seed (payer j)) w.center w.scale r sized
    (w.columnPrice j) (budget j).2.1 (fun l hl y hy => (budget j).2.2 (l+1) (by omega) _ ⟨y,hy,rfl⟩)
  refine ⟨native.1.congr (fun _ h => same h),fun y => ?_,(budget j).2.1,?_⟩
  · change ‖f.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j))‖=1
    simp
  · change positiveJets J w.observations _ (w.t*w.columnPrice j)
    rw [ratio]
    refine ⟨pos.1,?_⟩
    intro l hl y hy
    change ‖iteratedFDeriv ℝ (l+1) (fun y => f.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j))) y‖ ≤ _
    rw [((same.eventuallyEq_of_mem (opened.mem_nhds (observed hy))).iteratedFDeriv ℝ (l+1)).eq_of_nhds]
    exact pos.2 l hl y hy

theorem recipeWindow_supportPlateau (w : Window Reg Lab Donor Copy n d p) (physical : Eu n → Eu p)
    (f : OldFrame n p q) (payer : Donor → Fin q)
    (paid : ∀ j y, y∈w.domain → w.b j y ≠ 0 → f.kind (payer j)=.ordinary ∧ f.cutoff (payer j) y=1) :
    let actual := recipeMaterialWindow w physical f payer
    ∀ j y, y ∈ actual.domain → actual.b j y*(actual.C-actual.donorStrength j y)=0 := by
  intro actual j y hy
  by_cases hz : w.b j y=0
  · change w.b j y*_ = 0
    rw [hz,zero_mul]
  · obtain ⟨kind,full⟩ := paid j y hy hz
    change w.b j y*(w.C-f.modelWeight w.C (payer j) y)=0
    simp [OldFrame.modelWeight,OldFrame.gain,kind,full,one_div]

/-- On a genuine post-state chart every donor uses its named axis.
The actual chart comparison supplies the pointwise and jet identities
needed for the valid window's donor fields. -/
theorem actualCompleteFrame_donors {M Rest : Type*} {m k : ℕ} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ,Eu n) ∞ M] (w : Window Reg Lab Donor Copy n d p) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))
    (data : Recipe M m k) (χ : Fin m → M → ℝ) (accel : M → Eu p) (physical : Eu n → Eu p) (F : M → Eu p)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,Eu n)) F x) (globalState : State M p)
    (carry : Carries (n:=n) F globalState) (localState : State (Eu n) p)
    (e : OpenPartialHomeomorph M (Eu n)) (U : Set (Eu n)) (chart : globalState.InChart localState e U)
    (r : Width) (small : (w.scale:ℝ)≤r) (ratio : w.t=(w.scale:ℝ)/(r:ℝ)) (mapped : MapsTo w.point w.domain U)
    (opened : IsOpen w.domain) (observed : w.observations⊆w.domain) (pay : Donor → Fin m)
    (plateau : ∀ j y, y∈w.domain → w.b j y≠0 → χ (pay j) (e.symm (w.point y))=1)
    (price : ∀ j, JetBudget (J+1) r U (w.point '' w.observations)
      (localState.read (fun z => (seed (e.symm z) (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inl (pay j)))) : Eu p)))
      (w.columnPrice j)) :
    let axes := fun y => recipeCarriedAxes F seed globalState carry (e.symm (w.point y))
    let frame := recipeTerminalFrame names data χ e.symm w.point axes accel
    let actual := recipeMaterialWindow w physical frame (fun j => names.symm (.inl (pay j)))
    ∀ j, ContDiffOn ℝ (J+1:ℕ) (actual.donorColumn j) actual.domain ∧
      (∀ y, ‖actual.donorColumn j y‖=1) ∧ 0≤actual.columnPrice j ∧
      positiveJets J actual.observations (actual.donorColumn j) (actual.t*actual.columnPrice j) ∧
      ∀ y∈actual.domain, actual.b j y*(actual.C-actual.donorStrength j y)=0 := by
  intro axes frame actual
  let payer := fun j => names.symm (.inl (pay j))
  let field (i : Fin q) := localState.read (fun z => (seed (e.symm z) (EuclideanSpace.basisFun (Fin q) ℝ i) : Eu p))
  have same (i : Fin q) : EqOn (fun y => frame.frame y (EuclideanSpace.basisFun (Fin q) ℝ i)) (field i ∘ w.point) w.domain := by
    intro y hy
    exact congrArg (fun T : Eu p →L[ℝ] Eu p =>
      T (seed (e.symm (w.point y)) (EuclideanSpace.basisFun (Fin q) ℝ i))) (chart.operator_eq (mapped hy))
  have h := recipeWindow_donorJets w physical frame payer r U small ratio opened observed mapped field same price
  have charge := recipeWindow_supportPlateau w physical frame payer (fun j y hy active => by
    simpa [frame,recipeTerminalFrame,recipeKind,payer] using (plateau j y hy active))
  intro j
  exact ⟨(h j).1,(h j).2.1,(h j).2.2.1,(h j).2.2.2,charge j⟩

end Donors

section Realization

variable {n p q m k d J : ℕ} {M Rest Reg Lab Donor Copy : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M] [Fintype Lab] [Fintype Donor] [Fintype Copy]
local notation "IM" => 𝓘(ℝ,Eu n)

/-- Feed the paid extra-column output into the very same full frame and
terminal donor window of the shape history. The initial graph and
the post-state are not re-elected. The shape price can be supplied to
the reader field of the terminal input record. -/
theorem realizedPostCompleteReader (w : Window Reg Lab Donor Copy n d p)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (base : Recipe M m k) (χ : Fin m → M → ℝ) (F : M → Eu p)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x) (weak : Fin k → M → Eu p)
    (r : Fin m → Width) (heights : Fin m → ℝ) (s : Width) (μ : ℝ) (e : OpenPartialHomeomorph M (Eu n))
    (U : Set (Eu n)) (mapped : MapsTo w.point w.domain U) (opened : IsOpen w.domain)
    (observed : w.observations⊆w.domain) (small : (w.scale:ℝ)≤s) (ratio : w.t=(w.scale:ℝ)/(s:ℝ))
    (hC : 1≤w.C) (cap cutCap : ℝ) (cutNonneg : 0≤cutCap) (pay : Donor → Fin m)
    (donorBill : ∀ j,cap≤w.columnPrice j)
    (plateau : ∀ j y,y∈w.domain → w.b j y≠0 → χ (pay j) (e.symm (w.point y))=1)
    (cuts : ∀ i, JetBudget J s U (w.point '' w.observations) (χ i ∘ e.symm) cutCap) :
    let data := strengthRecipe base χ w.C
    let cols := recipeInitialColumns names F seed weak
    let states := realize (n:=n) data cols F r heights s μ
    let chartData := data.inChart e
    let chartCols := cols.inChart e
    let localState := realize (n:=n) chartData chartCols (F ∘ (e.symm : Eu n → M)) r heights s μ (m+1)
    let axis := fun (i : Fin q) (x : Eu n) => (seed (e.symm x) (EuclideanSpace.basisFun (Fin q) ℝ i) : Eu p)
    ∀ (valid : cols.Valid (n:=n) data F) (doors : ∀ i≤m, ProjectionDoor (n:=n) (states i).F (states (i+1)).F),
      (states (m+1)).InChart localState e U →
      (∀ i, ContDiffOn ℝ ∞ (localState.read (axis i)) U ∧ WeightedJetBound (J+1) s U (localState.read (axis i)) cap) →
      let frame := realizedRecipeFrame names base χ w.C F seed weak r heights s μ e.symm w.point valid doors
      let actual := recipeMaterialWindow w ((states (m+1)).F ∘ e.symm) frame (fun j => names.symm (.inl (pay j)))
      JetBudget J nativeScale w.domain w.observations (frame.reader w.C) ((q:ℝ)*((2:ℝ)^J*(1+cutCap)*cap)) ∧
        ∀ j, ContDiffOn ℝ (J+1:ℕ) (actual.donorColumn j) actual.domain ∧
          (∀ y, ‖actual.donorColumn j y‖=1) ∧ 0≤actual.columnPrice j ∧
          positiveJets J actual.observations (actual.donorColumn j) (actual.t*actual.columnPrice j) ∧
          ∀ y∈actual.domain, actual.b j y*(actual.C-actual.donorStrength j y)=0 := by
  intro data cols states chartData chartCols localState axis valid doors chart full frame actual
  let carry := realize_carries data cols F r heights s μ valid doors (m+1)
  let accel := fun x => pulseK data cols (states m) (x,(s:ℝ)⁻¹*data.pulsePhase x)
  have subset : w.point '' w.observations ⊆ U := by
    rintro _ ⟨y,hy,rfl⟩
    exact mapped (observed hy)
  have price (i : Fin q) : JetBudget (J+1) s U (w.point '' w.observations) (localState.read (axis i)) cap :=
    ⟨(full i).1.of_le (by simp),restrict_axis_budget le_rfl le_rfl subset le_rfl (full i).2⟩
  have grade (i : Fin q) : JetBudget J s U (w.point '' w.observations) (localState.read (axis i)) cap :=
    ⟨(full i).1.of_le (by simp),restrict_axis_budget (Nat.le_succ J) le_rfl subset le_rfl (full i).2⟩
  refine ⟨?_,?_⟩
  · exact actualCompleteFrame_reader w names data χ accel F seed (states (m+1)) carry localState e U chart s small mapped
      opened observed hC cap cutCap cutNonneg grade cuts
  · exact actualCompleteFrame_donors w names data χ accel _ F seed (states (m+1)) carry localState e U chart s small ratio
      mapped opened observed pay plateau (fun j => (price (names.symm (.inl (pay j)))).le (donorBill j))

end Realization

section FiniteStarts

variable {n p m k q J : ℕ} {Atlas : Type*} [Finite Atlas]

/-- Insert the compact-buffer initial axes into the already purchased
ordinary starts for an entire finite atlas. The old Gram, graph, B, a,
initial residual and slope A/r₀ are identical. Only the common upper
bound on the first width is decreased after the concrete graph exists. -/
theorem finiteInitialStarts_completeFrames (K Ω : Atlas → Set (Eu n)) (compact : ∀ c, IsCompact (K c))
    (opened : ∀ c, IsOpen (Ω c)) (inside : ∀ c, K c⊆Ω c)
    (data : Atlas → Recipe (Eu n) m k) (cols : Atlas → InitialColumns (Eu n) p m k)
    (F : Atlas → Eu n → Eu p) (frame : Atlas → Eu n → Eu q →ₗᵢ[ℝ] Eu p)
    (smooth : ∀ c i, ContDiffOn ℝ ∞ (fun x => frame c x (EuclideanSpace.basisFun (Fin q) ℝ i)) (Ω c))
    (normal : ∀ c x, x∈K c → ∀ v, frame c x v∈firstJetNormal (fderiv ℝ (F c) x))
    (A B a R e₀ t : ℝ) (ht : 0<t) (one : t≤1) (room : 2≤R)
    (original : ∀ r₀ : Width, (r₀:ℝ)≤t → ∀ c (O : Set (Eu n)), IsOpen O → O⊆K c →
      OrdinaryStart J (data c) (cols c) (fun j x => (data c).weight j x • (cols c).weak j x)
        (F c) O r₀ (A/(r₀:ℝ)) B a R e₀) :
    ∃ t' > 0, t'≤t ∧ t'≤1 ∧ ∀ r₀ : Width, (r₀:ℝ)≤t' → ∀ c (O : Set (Eu n)), IsOpen O → O⊆K c →
      let weak := fun (j : Fin k) x => (data c).weight j x • (cols c).weak j x
      let axis := fun (j : Fin q) x => frame c x (EuclideanSpace.basisFun (Fin q) ℝ j)
      OrdinaryStart J (data c) (cols c) (Sum.elim weak axis) (F c) O r₀ (A/(r₀:ℝ)) B a R e₀ ∧
      (∀ j, ContDiffOn ℝ ∞ (axis j) O ∧ WeightedJetBound (ordinaryGrade J m 0) r₀ O (axis j) (max R 2) ∧
        ∀ x∈O, axis j x∈firstJetNormal (fderiv ℝ (F c) x)) := by
  let X (u : Atlas × Fin q) (x : Eu n) := frame u.1 x (EuclideanSpace.basisFun (Fin q) ℝ u.2)
  obtain ⟨s,hs,_,family⟩ := exists_initial_material_width (ordinaryGrade J m 0) 1 1 (by norm_num) (by norm_num)
    (fun u : Atlas × Fin q => K u.1) (fun u => Ω u.1) (fun u => compact u.1) (fun u => opened u.1)
    (fun u => inside u.1) X (fun u => smooth u.1 u.2) (fun u x _ => by simp [X])
  refine ⟨min t s,lt_min ht hs,min_le_left _ _,(min_le_left _ _).trans one,?_⟩
  intro r₀ small c O op sub weak axis
  have paid (j : Fin q) : JetBudget (ordinaryGrade J m 0) r₀ (Ω c) (K c) (axis j) 2 := by
    simpa only [show (1:ℝ)+1=2 by norm_num] using (family r₀ (small.trans (min_le_right _ _)) (c,j)).1
  have fresh (i : Fin q) : ContDiffOn ℝ ∞ (axis i) O ∧ WeightedJetBound (ordinaryGrade J m 0) r₀ O (axis i) R ∧
      ∀ x∈O, axis i x∈firstJetNormal (fderiv ℝ (F c) x) :=
    ⟨(smooth c i).mono (sub.trans (inside c)),restrict_axis_budget le_rfl le_rfl sub room (paid i).2,
      fun x hx => normal c x (sub hx) _⟩
  have initial := original r₀ (small.trans (min_le_left _ _)) c O op sub
  exact ⟨ordinaryStart_insertAxes (data c) (cols c) weak axis (F c) O r₀ (A/(r₀:ℝ)) B a R R e₀ le_rfl initial fresh,
    fun i => ⟨(fresh i).1,restrict_axis_budget le_rfl le_rfl Subset.rfl (le_max_left _ _) (fresh i).2.1,(fresh i).2.2⟩⟩

end FiniteStarts

end CriticalEmbedding.Endpoint
