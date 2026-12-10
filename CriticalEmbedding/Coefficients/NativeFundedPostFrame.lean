import CriticalEmbedding.Coefficients.NativeFundedSeedStarts
import CriticalEmbedding.Coefficients.NativePreterminalGramElection
import CriticalEmbedding.Endpoint.RealizedShapeHistory

/-! # The complete reader after the paid ordinary and pulse history

The weighted weak entries in the ordinary inventory suffice even when
their material weights vanish. They give the geometry used by the pulse
estimate, with the same post-state that supplies its fitted shape error.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Manifold Bundle GlobalEmbedding.Paper
open scoped Topology ContDiff BigOperators Classical InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.DonorGramJets Installation.NativeAccelerationJets Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Endpoint Convergence Convergence.Smoothing

/- Keep the estimates local to the funded prefix. As in the complete frame
argument, the ordinary list is enlarged before the slope is fixed, and
the polar estimate uses the smaller, late domain of the actual reading. -/
namespace FundedPrefixEstimates

open Endpoint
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
private theorem ordinaryStart_insertAxes (data : Recipe (Eu n) m k) (cols : InitialColumns (Eu n) p m k)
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
private theorem exists_completePulseFrame_prices (J : ℕ) (ψ : Eu n → ℝ) (K O : Set (Eu n)) (compact : IsCompact K)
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
private def frameAxisReader (i : Fin q) : Eu p →L[ℝ] (Eu p →L[ℝ] Eu q) :=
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

private theorem frameAxisReader_norm (i : Fin q) : ‖frameAxisReader (p:=p) i‖ ≤ 1 := by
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
private theorem oldFrame_gain_budget (f : OldFrame n p q) (C : ℝ) (hC : 1≤C) (i : Fin q)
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
private theorem completeOldFrame_reader_budget (f : OldFrame n p q) (C : ℝ) (hC : 1≤C) {O S : Set (Eu n)}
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
end Reader

end FundedPrefixEstimates

open FundedPrefixEstimates

variable {n p m k q J : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E p
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

variable (data : Recipe M m k) (bank : InitialColumns M p m k) (F : M→(CriticalEmbedding.E p))
  (e : OpenPartialHomeomorph M (CriticalEmbedding.E n))

/-- Cancel a nonzero weight only in the active summand. The ordinary
inner products and the true original unit conditions then give exactly
the bounds and the full normality of the current pulse acceleration. -/
theorem paid_pulse_seed_geometry (valid : bank.Valid (n:=n) data F)
    {Ω : ℕ → Set (CriticalEmbedding.E n)} {base : FiniteInstallationFamily.Scale} {width : Fin m→FiniteInstallationFamily.Scale} {slope B a err C : ℝ}
    (old : FiniteInstallationFamily.OrdinaryPrefixBound J m (data.inChart e) (bank.inChart e) (fun (i : Fin k) x => (data.inChart e).weight i x • (bank.inChart e).weak i x) (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) Ω base width slope B a err C) :
    let st := FiniteInstallationFamily.ordinaryPrefix (n:=n) (data.inChart e) (bank.inChart e) (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) width (fun i => slope*(width i:ℝ)) m
    let spare := st.read (bank.inChart e).spare
    let weak := fun j : Fin k => st.read ((bank.inChart e).weak j)
    ∀ x∈Ω m, (inner ℝ (spare x) (spare x)=1 ∧ (∀ i,|(data.inChart e).weight i x|≤1) ∧
      ∀ i,(data.inChart e).weight i x≠0 → inner ℝ (spare x) (weak i x)=0 ∧ inner ℝ (weak i x) (weak i x)=1) ∧
      ∀ θ : ℝ, FiniteInstallationFamily.pulseK (data.inChart e) (bank.inChart e) st (x,θ)∈firstJetNormal (fderiv ℝ st.F x) := by
  intro st spare weak x hx
  let inventory := ordinaryInventory (bank.inChart e) (fun (i : Fin k) x => (data.inChart e).weight i x • (bank.inChart e).weak i x)
  let s₀ : Fin m ⊕ (Unit ⊕ Fin k) := .inr (.inl ())
  let z₀ := fun i : Fin k => (.inr (.inr i) : Fin m ⊕ (Unit ⊕ Fin k))
  let H := firstJetNormal (fderiv ℝ st.F x)
  have pair (j) (i : Fin k) (nz : (data.inChart e).weight i x≠0) :
      inner ℝ (st.read (inventory j) x) (weak i x)=inner ℝ (inventory j x) ((bank.inChart e).weak i x) := by
    have h := old.inner j (z₀ i) x hx
    have paid : st.read (inventory (z₀ i)) x = (data.inChart e).weight i x • weak i x := map_smul (st.G x) _ _
    rw [paid] at h
    change inner ℝ (st.read (inventory j) x) ((data.inChart e).weight i x • weak i x)=
      inner ℝ (inventory j x) ((data.inChart e).weight i x • (bank.inChart e).weak i x) at h
    simp only [real_inner_smul_right] at h
    exact mul_left_cancel₀ nz h
  have readWeak (i : Fin k) : st.read (inventory (z₀ i)) x=(data.inChart e).weight i x • weak i x := map_smul (st.G x) _ _
  have sp : spare x∈H := (old.materials s₀).2.2 x hx
  have wk (i : Fin k) (h : (data.inChart e).weight i x≠0) : weak i x∈H := by
    have mem := (old.materials (z₀ i)).2.2 x hx
    rw [readWeak] at mem
    simpa only [smul_smul,inv_mul_cancel₀ h,one_smul] using H.smul_mem ((data.inChart e).weight i x)⁻¹ mem
  constructor
  · refine ⟨(old.inner s₀ s₀ x hx).trans (valid.spare_inner (e.symm x)),fun i => valid.weight_abs i (e.symm x),?_⟩
    intro i nz
    have h := pair (z₀ i) i nz
    rw [readWeak] at h
    change inner ℝ ((data.inChart e).weight i x • weak i x) (weak i x)=
      inner ℝ ((data.inChart e).weight i x • (bank.inChart e).weak i x) ((bank.inChart e).weak i x) at h
    simp only [real_inner_smul_left] at h
    exact ⟨(pair s₀ i nz).trans (valid.spare_weak i (e.symm x) nz),
      (mul_left_cancel₀ nz h).trans (valid.weak_inner i (e.symm x) nz)⟩
  · intro θ
    change PulseWindowAcceleration.acceleration (spare x) (fun i => (data.inChart e).weight i x) (fun i => weak i x) θ∈H
    rw [← PulseRotationBudget.modelAcceleration_actual]
    apply H.add_mem sp
    apply Submodule.sum_mem
    intro i _
    apply H.add_mem (H.smul_mem _ sp)
    apply H.smul_mem
    by_cases h : (data.inChart e).weight i x=0
    · simp [h]
    · exact H.smul_mem _ (wk i h)

private theorem clip_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j l : ℕ} {s : FiniteInstallationFamily.Scale} {U : Set X} {f : X→E} {v : ℝ} (le : j≤l) (h : WeightedJetBound l s U f v) :
    WeightedJetBound j s U f v := ⟨h.1,fun k hk y hy => h.2 k (hk.trans le) y hy⟩

/-- The early cap bounds every axis of the original post-pulse state.
The current first derivative and its gap come directly from the same
paid PrefixChartReadings. -/
theorem paid_complete_frame_readings (J : ℕ) (φ : Fin m→X→ℝ) (ψ : X→ℝ) (Ω : ℕ→Set X)
    (K : Fin m→Set X) (oΩ : ∀ i,IsOpen (Ω i)) (hK : ∀ i,IsCompact (K i))
    (inside : ∀ i,K i⊆Ω i.val) (nest : ∀ i,Ω (i.val+1)⊆K i)
    (ph : ∀ i,ContDiffOn ℝ ∞ (φ i) (Ω 0)) (Kp : Set X) (compact : IsCompact Kp)
    (ends : Kp⊆Ω m) (ps : ContDiffOn ℝ ∞ ψ (Ω m)) (B a R col : ℝ)
    (ha : 0<a) (hR : 0≤R) (hcol : 0≤col) :
    ∃ fee>(0:ℝ),∃ maxA>(0:ℝ),∀ (data : Recipe M m k) (bank : InitialColumns M p m k) (F : M→Y)
      (e : OpenPartialHomeomorph M X),
      let d := data.inChart e
      let b := bank.inChart e
      let init := F ∘ (e.symm : X→M)
      let weak := fun j x => d.weight j x • b.weak j x
      d.phase=φ → d.pulsePhase=ψ → bank.Valid (n:=n) data F →
      ∀ (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
        (base : FiniteInstallationFamily.Scale) (width : Fin m→FiniteInstallationFamily.Scale) (pulse : FiniteInstallationFamily.Scale) (A err stage cap : ℝ) (O : Set X),
      let L := A/(base:ℝ)
      let slope := fun i => L*(width i:ℝ)
      let pr := previousWidth base width m
      let axes := fun (i : Fin q) x => (S (e.symm x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
      let post := pulseStep (n:=n) d b (ordinaryPrefix (n:=n) d b init width slope m) pulse (L*(pulse:ℝ))
      (base:ℝ)≤1 → 0<A → A≤maxA → (∀ i,(width i:ℝ)≤previousWidth base width i.val) → (pulse:ℝ)≤pr →
      IsOpen O → O⊆Kp → OrdinaryStart J d b weak init (Ω 0) base L B a R err →
      (∀ i,ContDiffOn ℝ ∞ (axes i) (Ω 0) ∧ WeightedJetBound (ordinaryGrade J m 0) base (Ω 0) (axes i) (max R 2) ∧
        ∀ x∈Ω 0,axes i x∈firstJetNormal (fderiv ℝ init x)) →
      (∀ i,ContDiffOn ℝ ∞ (d.weight i) (Ω m) ∧ WeightedJetBound J pr O (d.weight i) R) →
      ContDiffOn ℝ ∞ d.pulseAmplitude (Ω m) → WeightedJetBound J pr O d.pulseAmplitude R →
      OrdinaryPrefixBound J m d b weak init Ω base width L B a err stage →
      PrefixChartReadings data bank F e O J width pulse slope (L*(pulse:ℝ)) L B a col cap →
      ∀ i,ContDiffOn ℝ ∞ (post.read (axes i)) O ∧ WeightedJetBound J pulse O (post.read (axes i)) fee := by
  obtain ⟨P,hP,maxA,hMax,go⟩ := exists_ordinary_history_prices_uniform (dv:=p) (χ:=Fin k ⊕ Fin q) (k:=k)
    J φ Ω K oΩ hK inside nest ph B a (max R 2) ha (hR.trans (le_max_left _ _))
  let bound := max P R
  have p_le : P≤bound := le_max_left _ _
  have r_le : R≤bound := le_max_right _ _
  have pos (l : ℕ) : 0<(ordinaryReserves B a l).2 := by
    induction l with
    | zero => exact ha
    | succ l ih => exact div_pos ih (by norm_num)
  obtain ⟨fee,hfee,pay⟩ := exists_completePulseFrame_prices (p:=p) (m:=m) (k:=k) (q:=q) J ψ Kp (Ω m)
    compact (oΩ m) ends ps (ordinaryReserves B a m).1 (ordinaryReserves B a m).2 bound col
    (pos m) (hP.le.trans p_le) hcol
  refine ⟨fee,hfee,maxA,hMax,?_⟩
  intro data bank F e d b init weak hφ hψ valid S base width pulse A err stage cap O L slope pr axes post
    unit positive small down pd openO sub start readAxes weights amp ampBudget prefix paid
  have geom := paid_pulse_seed_geometry data bank F e valid prefix
  have startAll := ordinaryStart_insertAxes d b weak axes init (Ω 0) base L B a R (max R 2) err
    (le_max_left _ _) start readAxes
  have old := go d hφ base width A err unit positive small down b (Sum.elim weak axes) init startAll m le_rfl
  let st := ordinaryPrefix (n:=n) d b init width slope m
  have endWidthOne (j : ℕ) (hj : j ≤ m) : (previousWidth base width j:ℝ) ≤ base := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      let i : Fin m := ⟨j,by omega⟩
      rw [show j+1=i.val+1 from rfl,previousWidth_succ]
      exact (down i).trans (ih (by omega))
  have room := sub.trans ends
  have hi : J ≤ ordinaryGrade J m m := by simp [ordinaryGrade]
  have spare := old.materials (.inr (.inl ()))
  have weighted (i : Fin k) := old.materials (.inr (.inr (.inl i)))
  have full (i : Fin q) := old.materials (.inr (.inr (.inr i)))
  have joint := pulse_raw_of_transported_columns J k pr (Ω m) O (oΩ m) room bound (hP.le.trans p_le)
    st.G b.spare d.weight b.weak d.pulseAmplitude spare.1 (fun i => (weights i).1) (fun i => (weighted i).1) amp
    (restrict_axis_budget hi le_rfl room p_le spare.2.1)
    (fun i => restrict_axis_budget le_rfl le_rfl Subset.rfl r_le (weights i).2)
    (fun i => restrict_axis_budget hi le_rfl room p_le (weighted i).2.1)
    (restrict_axis_budget le_rfl le_rfl Subset.rfl r_le ampBudget)
  exact pay d hψ b st axes pr pulse (L*(pulse:ℝ)) pd ((endWidthOne m le_rfl).trans unit)
    O openO sub old.smooth paid.post_smooth
    (fun x hx => ⟨old.first x (room hx),(paid.derivative_gap x hx).le⟩)
    (restrict_axis_budget hi le_rfl room p_le old.raw)
    (clip_weighted (show J≤J+2 by omega) paid.first_bound) spare.1 joint.1.1 joint.2.1.1
    (restrict_axis_budget hi le_rfl room p_le spare.2.1) joint.1.2 joint.2.1.2
    (fun x hx => (geom x hx).1)
    (fun x hx => ⟨spare.2.2 x (room hx),(geom x (room hx)).2⟩)
    (fun i => ⟨(full i).1,restrict_axis_budget hi le_rfl room p_le (full i).2.1,
      fun x hx => (full i).2.2 x (room hx)⟩)


section CompleteWindow

variable {Reg Lab Donor Copy Rest : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy] [Fintype Rest]
variable {d : ℕ}

/-- The current full reader and the raw held-tensor error are priced on
one actual post-pulse history. The error is the fitted second fundamental
tensor from the prefix reading, with the two frame arguments quantified
before its derivative is taken. -/
theorem paid_complete_held_history (w : Window Reg Lab Donor Copy n d p)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (baseData : Recipe M m k) (χ : Fin m→M→ℝ)
    (F : M→Y) (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
    (weak : Fin k→M→Y) (width : Fin m→FiniteInstallationFamily.Scale) (pulse : FiniteInstallationFamily.Scale) (slope : ℝ)
    (e : OpenPartialHomeomorph M X) (he : e∈IsManifold.maximalAtlas IM ∞ M)
    (O : Set X) (opened : IsOpen O) (inside : O⊆e.target) (maps : MapsTo w.point w.domain O)
    (wd : IsOpen w.domain) (obs : w.observations⊆w.domain) (small : (w.scale:ℝ)≤pulse)
    (strong : 1≤w.C) (axisBill cutBill B a col cap : ℝ) (hcut : 0≤cutBill) :
    let data := strengthRecipe baseData χ w.C
    let cols := recipeInitialColumns names F S weak
    let height := fun i => slope*(width i:ℝ)
    let u := slope*(pulse:ℝ)
    let st := realize (n:=n) data cols F width height pulse u
    let bank := cols.inChart e
    let cd := data.inChart e
    let prior := ordinaryPrefix (n:=n) cd bank (F ∘ (e.symm : X→M)) width height m
    let post := pulseStep (n:=n) cd bank prior pulse u
    let axes := fun (i : Fin q) x => (S (e.symm x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
    ∀ (valid : cols.Valid (n:=n) data F) (doors : ∀ j≤m,ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
      PrefixChartReadings data cols F e O J width pulse height u slope B a col cap →
      (∀ i, ContDiffOn ℝ ∞ (post.read (axes i)) O ∧ WeightedJetBound J pulse O (post.read (axes i)) axisBill) →
      (∀ i, JetBudget J pulse O (w.point '' w.observations) (χ i ∘ (e.symm : X→M)) cutBill) →
      (∀ i,ContDiffOn ℝ ∞ (cd.phase i) O) → ContDiffOn ℝ ∞ cd.pulsePhase O →
      let frame := realizedRecipeFrame names baseData χ w.C F S weak width height pulse u e.symm w.point valid doors
      JetBudget J nativeScale w.domain w.observations (frame.reader w.C) ((q:ℝ)*((2:ℝ)^J*(1+cutBill)*axisBill)) ∧
        JetBudget J pulse O (w.point '' w.observations)
          (oldError ((st (m+1)).F ∘ (e.symm : X→M)) slope (heldPhysicalArray w frame)) cap := by
  intro data cols height u st bank cd prior post axes valid doors paid rows cuts phase pulsePhase frame
  have seen : w.point '' w.observations⊆O := by
    rintro _ ⟨y,hy,rfl⟩
    exact maps (obs hy)
  have jet (i : Fin q) : JetBudget J pulse O (w.point '' w.observations) (post.read (axes i)) axisBill :=
    ⟨(rows i).1.of_le (by simp), (rows i).2.1,fun j hj x hx => (rows i).2.2 j hj x (seen hx)⟩
  constructor
  · apply completeOldFrame_reader_budget frame w.C strong wd obs axisBill cutBill hcut
    · intro j hj
      rcases tag : names j with a | (u | b)
      · have eqn : frame.cutoff j = (χ a ∘ e.symm) ∘ w.point := by
          funext y
          simp [frame,realizedRecipeFrame,recipeTerminalFrame,tag]
        rw [eqn]
        exact lastPhysicalBudget_native w O pulse small maps _ _ (cuts a)
      · simp [frame,realizedRecipeFrame,recipeTerminalFrame,recipeKind,tag] at hj
      · simp [frame,realizedRecipeFrame,recipeTerminalFrame,recipeKind,tag] at hj
    · intro i
      apply transfer_native_price wd obs (g := (post.read (axes i)) ∘ w.point)
      · intro y hy
        exact congrArg (fun T : Y →L[ℝ] Y => T (axes i (w.point y))) (paid.after.operator_eq (maps hy))
      · exact lastPhysicalBudget_native w O pulse small maps _ _ (jet i)
  · exact realizedShapeHistory_fittedBudget w names baseData χ F S weak width slope pulse e he O opened inside
      seen cap valid doors paid.before paid.after paid.old_smooth paid.post_smooth phase pulsePhase paid.shape

end CompleteWindow

#print axioms paid_complete_frame_readings
#print axioms paid_complete_held_history
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
