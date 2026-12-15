import CriticalEmbedding.Feedback.FreshPhysicalTaylor

noncomputable section
open Module (Basis)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Matrix MvPolynomial Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Matrix MatrixOrder ComplexOrder ComplexConjugate Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Endpoint.GaussianPrimary
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 3200000

variable {n : ℕ}
local notation "X₀" => E n
local notation "Y₀" => E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "coord" => EuclideanSpace.equiv I₀ ℝ
local notation "Pos₀" => {d : ℝ // 0<d}

section Scan
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Pₜ" => ((ℝ × Z) × X₀)
local notation "Jₜ" => (Pₜ × X₀)

/-- The affine spatial derivative at a fixed integration offset.
Unlike `freshOffsetTangent`, the material centre itself moves here. -/
def freshCenterTangent (L : X₀ →L[ℝ] Z) : X₀ →L[ℝ] Jₜ :=
  (((ContinuousLinearMap.inr ℝ ℝ Z).comp L).prod (ContinuousLinearMap.id ℝ X₀)).prod 0

theorem fresh_center_movie (L : X₀ →L[ℝ] Z) (f : Jₜ → ℝ) (p : Z)
    (x Y : X₀) (h : ℝ) (k : ℕ)
    (smooth : ContDiffAt ℝ ∞ f (((h,p),x),Y)) :
    iteratedFDeriv ℝ k (fun u => f (((h,p+L u),x+u),Y)) (0:X₀) =
      (iteratedFDeriv ℝ k f (((h,p),x),Y)).compContinuousLinearMap
        (fun _ => freshCenterTangent L) := by
  let B := freshCenterTangent L
  let a : Jₜ := (((h,p),x),Y)
  let tr := fun v : Jₜ => a + v
  have act (u : X₀) : a + B u = (((h,p+L u),x+u),Y) := by simp [a,B,freshCenterTangent]
  have h₁ : ContDiffAt ℝ k (f ∘ tr) (B 0) := by
    have sd : ContDiffAt ℝ ∞ f (tr (B 0)) := by simp only [map_zero,tr,add_zero]; exact smooth
    exact (sd.comp _ (show ContDiffAt ℝ ∞ tr (B 0) from
      (contDiff_const.add contDiff_id).contDiffAt)).of_le (by simp)
  obtain ⟨Ω,hΩ,sΩ⟩ := h₁.contDiffOn le_rfl (by simp)
  obtain ⟨O,incl,op,hit⟩ := _root_.mem_nhds_iff.mp hΩ
  have e := B.iteratedFDerivWithin_comp_right (sΩ.mono incl) op.uniqueDiffOn
    (op.preimage B.continuous).uniqueDiffOn hit (i:=k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k (op.preimage B.continuous) hit,
    iteratedFDerivWithin_of_isOpen k op hit] at e
  change iteratedFDeriv ℝ k (fun v => f (a+B v)) (0:X₀) =
    (iteratedFDeriv ℝ k (fun v => f (a+v)) (B 0)).compContinuousLinearMap (fun _ => B) at e
  rw [iteratedFDeriv_comp_add_left] at e
  simpa only [act,map_zero,add_zero] using e

/-- Changing `h` does not change the pullback used by spatial jets.
The difference is pulled back as a *single* multilinear map. -/
theorem fresh_center_price (L : X₀ →L[ℝ] Z) (size : ‖L‖ ≤ 1) (k : ℕ)
    (F G : Jₜ [×k]→L[ℝ] ℝ) :
    ‖F.compContinuousLinearMap (fun _ => freshCenterTangent L) -
       G.compContinuousLinearMap (fun _ => freshCenterTangent L)‖ ≤ ‖F-G‖ := by
  let B := freshCenterTangent L
  have small : ‖B‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    have lp : ‖L u‖ ≤ ‖u‖ := (L.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) size)
    have e : B u = (((0,L u),u),0) := by simp [B,freshCenterTangent]
    rw [e,one_mul]
    simp only [Prod.norm_mk,norm_zero,max_le_iff]
    exact ⟨⟨⟨norm_nonneg _,lp⟩,le_rfl⟩,norm_nonneg _⟩
  let U : (Jₜ [×k]→L[ℝ] ℝ) →L[ℝ] (X₀ [×k]→L[ℝ] ℝ) :=
     ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin k => B)
  change ‖U F - U G‖ ≤ _
  rw [←map_sub]
  apply ((F-G).norm_compContinuousLinearMap_le (fun _ => B)).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) small)

end Scan

section Centered
variable {Z S τ M «ι» : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»] {k : ℕ}
local notation "N₀" => E k
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "P₀" => (ℝ × Z) × X₀

/-- One-step defect of the actual translated density against its
zeroth coefficient. Only one extra joint derivative is paid; the
estimate is on the entire positive-width law, not a formal expansion.
The material coordinate includes the centre but is not the receiver. -/
theorem fresh_center_sweep (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (m «D» : ℕ) (K Ω : Set Z) (L O : Set X₀) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω) (sf : ∀ f∈fs,SmoothColumnOn Ω f) (a l : I₀) :
    tsupport weight ⊆ K →
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» a l
    (∀ (p : Z) x, x ∈ L → ∀ h ∈ Icc (0:ℝ) 1, ∀ Y : X₀,
      ContDiffAt ℝ ∞ E (((h,p),x),Y)) ∧
    ∃ c>0, ∃ C≥0, ∀ (U : X₀ →L[ℝ] Z), ‖U‖ ≤ 1 →
      ∀ (p : Z) (x Y : X₀), x∈L → ∀ (h b₀ : ℝ), h∈Icc (0:ℝ) 1 → b₀∈Icc (0:ℝ) 1 →
      ∀ k≤m,
        let current := fun u : X₀ => E (((h,p-U ((h*b₀) • Y)+U u),x+u),Y)
        let ground := fun u : X₀ => E (((0,p+U u),x+u),Y)
        ‖iteratedFDeriv ℝ k current 0 - iteratedFDeriv ℝ k ground 0‖ ≤
          C*h*Real.exp (-c*‖Y‖^2) := by
  intro live E
  obtain ⟨c,cp,B,bp,paid⟩ := fresh_marked_receiver_jet basis j μ α G frame strength H ξ fs b weight
    (0+1+m) «D» Ω O opΩ op K L ck cl ko lo phys imm hf ht normal sH sξ symm pos sb sw sf a l
  have globalJet (p : Z) (x : X₀) (hx : x∈L) (h : ℝ) (hh : h∈Icc (0:ℝ) 1) (Y : X₀) :
      ContDiffAt ℝ ∞ E (((h,p),x),Y) ∧ ∀ i ≤ 0+1+m,
        ‖iteratedFDeriv ℝ i E (((h,p),x),Y)‖ ≤ B*Real.exp (-c*‖Y‖^2) := by
    by_cases act : p ∈ tsupport weight
    · exact paid p (live act) x hx h hh Y
    have off := notMem_tsupport_iff_eventuallyEq.mp act
    have eq : E =ᶠ[𝓝 (((h,p),x),Y)] (0 : P₀ × X₀ → ℝ) := by
      have local_zero : ∀ᶠ t : P₀ × X₀ in 𝓝 (((h,p),x),Y), weight t.1.1.2 = 0 :=
        (show ContinuousAt (fun t:P₀ × X₀ => t.1.1.2) (((h,p),x),Y) by fun_prop).eventually off
      filter_upwards [local_zero] with t ht
      simp only [E,ratioReceiverEnergy,mixedSlowEnergy,ht,zero_mul,Pi.zero_apply]
    refine ⟨(show ContDiffAt ℝ ∞ (0:P₀ × X₀ → ℝ) (((h,p),x),Y) from
      contDiffAt_const).congr_of_eventuallyEq eq,?_⟩
    intro i _
    rw [(eq.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    positivity
  refine ⟨fun p x hx h hh Y => (globalJet p x hx h hh Y).1,?_⟩
  let region := (Icc (0:ℝ) 1 ×ˢ (univ : Set Z)) ×ˢ L
  obtain ⟨C,cn,estimate⟩ := compact_receiver_taylor_from_jets m 0 E region c B cp bp.le
    (fun v hv => globalJet v.1.2 v.2 hv.2 v.1.1 hv.1.1)
  refine ⟨c/2,half_pos cp,C,cn,?_⟩
  intro U size p x Y hx h b₀ hh hb k hk current ground
  let v : P₀ := ((1,-U (b₀ • Y)),0)
  let start : P₀ := ((0,p),x)
  have speed : ‖v‖ ≤ 1 + ‖Y‖ := by
    have bu : ‖U (b₀ • Y)‖ ≤ ‖Y‖ := by
      refine (U.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) size).trans ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    simp only [v,Prod.norm_mk,norm_neg,norm_zero,norm_one,max_le_iff]
    exact ⟨⟨le_add_of_nonneg_right (norm_nonneg _),bu.trans
      (le_add_of_nonneg_left zero_le_one)⟩,by positivity⟩
  have path (t : ℝ) : start + t • (h • v) =
      ((t*h,p-U (t • ((h*b₀) • Y))),x) := by
    simp [start,v,smul_smul,mul_assoc,sub_eq_add_neg]
  have legal (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : start + t • (h • v) ∈ region := by
    rw [path]
    exact ⟨⟨⟨mul_nonneg ht.1 hh.1,mul_le_one₀ ht.2 hh.1 hh.2⟩,mem_univ _⟩,hx⟩
  have endpt : start + h • v = ((h,p-U ((h*b₀) • Y)),x) := by
    simpa only [one_smul,one_mul] using path 1
  have regular₁ := (globalJet (p-U ((h*b₀) • Y)) _ hx _ hh Y).1
  have regular₀ := (globalJet p _ hx 0 ⟨le_rfl,zero_le_one⟩ Y).1
  have price := estimate start v Y speed h hh.1 legal k hk
  dsimp only at price
  rw [endpt] at price
  unfold current ground
  rw [fresh_center_movie U E _ x Y h k regular₁,fresh_center_movie U E p x Y 0 k regular₀]
  apply (fresh_center_price U size k _ _).trans
  simpa only [start,frechetTaylor,zero_add,Finset.range_one,Finset.sum_singleton,
    Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,iteratedFDeriv_zero_apply,pow_one] using price

end Centered
#print axioms fresh_center_sweep
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
