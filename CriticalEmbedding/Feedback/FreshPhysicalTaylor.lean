import CriticalEmbedding.Endpoint.NativePrimaryMaterialFamily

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


section Pull
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "Kₜ" => ((ℝ × P) × X₀) × X₀

/-- A change in offset moves the physical receiver by d times
the displacement, even with a locked angular mark. -/
def freshOffsetTangent (d : ℝ) : X₀ →L[ℝ] Kₜ :=
  let u := ContinuousLinearMap.inr ℝ (ℝ × P) X₀
  (d • u).prod (ContinuousLinearMap.id ℝ X₀)

theorem fresh_offset_tangent_norm (d : ℝ) (dp : 0 ≤ d) (du : d ≤ 1) :
    ‖freshOffsetTangent (n:=n) (P:=P) d‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  have e : freshOffsetTangent (P:=P) d u = ((0,d • u),u) := by simp [freshOffsetTangent]
  rw [e,one_mul]
  simp only [Prod.norm_mk,norm_zero,max_le_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg dp]
  exact ⟨⟨norm_nonneg _,mul_le_of_le_one_left (norm_nonneg _) du⟩,le_rfl⟩

theorem fresh_track_affine (E : Kₜ → ℝ) (p : P) (z y : X₀) (t d : ℝ) (k : ℕ)
    (smooth : ContDiffAt ℝ ∞ E (((t,p),z+d • y),y)) :
    iteratedFDeriv ℝ k (fun v : X₀ => E (((t,p),z+d • v),v)) y =
      (iteratedFDeriv ℝ k E (((t,p),z+d • y),y)).compContinuousLinearMap
        (fun _ => freshOffsetTangent d) := by
  let «D» := freshOffsetTangent (n:=n) (P:=P) d
  let base : Kₜ := (((t,p),z),0)
  let tr := fun v : Kₜ => base + v
  have act (v : X₀) : base + «D» v = (((t,p),z+d • v),v) := by
    simp [base,«D»,freshOffsetTangent]
  have h : ContDiffAt ℝ k (E ∘ tr) («D» y) := by
    have sd : ContDiffAt ℝ ∞ E (tr («D» y)) := by
      unfold tr
      rw [act]
      exact smooth
    exact (sd.comp («D» y) (show ContDiffAt ℝ ∞ tr («D» y) from
      (contDiff_const.add contDiff_id).contDiffAt)).of_le (by simp)
  obtain ⟨Ω,hΩ,sΩ⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨O,incl,op,hit⟩ := _root_.mem_nhds_iff.mp hΩ
  have reg := sΩ.mono incl
  have e := «D».iteratedFDerivWithin_comp_right reg op.uniqueDiffOn
    (op.preimage «D».continuous).uniqueDiffOn hit (i:=k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k (op.preimage «D».continuous) hit,
    iteratedFDerivWithin_of_isOpen k op hit] at e
  change iteratedFDeriv ℝ k (fun v => E (base + «D» v)) y =
    (iteratedFDeriv ℝ k (fun u => E (base + u)) («D» y)).compContinuousLinearMap (fun _ => «D») at e
  rw [iteratedFDeriv_comp_add_left] at e
  simp only [act] at e
  exact e

theorem fresh_track_pull (k : ℕ) (d : ℝ) (dp : 0 ≤ d) (du : d ≤ 1)
    (F G : Kₜ [×k]→L[ℝ] ℝ) :
    ‖F.compContinuousLinearMap (fun _ => freshOffsetTangent d) -
      G.compContinuousLinearMap (fun _ => freshOffsetTangent d)‖ ≤ ‖F-G‖ := by
  let «D» := freshOffsetTangent (n:=n) (P:=P) d
  let U : (Kₜ [×k]→L[ℝ] ℝ) →L[ℝ] (X₀ [×k]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin k => «D»)
  change ‖U F - U G‖ ≤ _
  rw [←map_sub]
  apply ((F-G).norm_compContinuousLinearMap_le (fun _ => «D»)).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (fresh_offset_tangent_norm d dp du))

end Pull

section PlacedComparison

variable {Z S τ M «ι» : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»] {k : ℕ}
local notation "N₀" => E k
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "P₀" => (ℝ × Z) × X₀
/-- Keep the smoothness and value price on the full parameter space
instead of discarding them after the Taylor estimate. -/
theorem fresh_marked_receiver_jet (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (m «D» : ℕ) (Ω : Set Z) (O : Set X₀) (opΩ : IsOpen Ω) (op : IsOpen O)
    (K : Set Z) (L : Set X₀) (ck : IsCompact K) (cl : IsCompact L) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (positive : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (i l : I₀) :
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» i l
    ∃ c>0,∃ C>0,∀ p∈K,∀ x∈L,∀ h∈Icc (0:ℝ) 1,∀ y : X₀,
      ContDiffAt ℝ ∞ E (((h,p),x),y) ∧
        ∀ j≤m,‖iteratedFDeriv ℝ j E (((h,p),x),y)‖≤C*Real.exp (-c*‖y‖^2) := by
  intro E
  let U : Set P₀ := (univ ×ˢ Ω) ×ˢ O
  let K₀ := (Icc (0:ℝ) 1 ×ˢ K) ×ˢ L
  have cc : IsCompact K₀ := (isCompact_Icc.prod ck).prod cl
  have sub : K₀⊆U := fun p hp => ⟨⟨mem_univ _,ko hp.1.2⟩,lo hp.2⟩
  let mark : P₀ →L[ℝ] Z := (ContinuousLinearMap.snd ℝ ℝ Z).comp (ContinuousLinearMap.fst ℝ (ℝ × Z) X₀)
  let time : P₀ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Z).comp (ContinuousLinearMap.fst ℝ (ℝ × Z) X₀)
  let view : P₀ →L[ℝ] (Z × X₀) := mark.prod (ContinuousLinearMap.snd ℝ (ℝ × Z) X₀)
  have markIn : MapsTo mark U Ω := fun _ h => h.1.2
  have viewIn : MapsTo view U (Ω ×ˢ O) := fun _ h => ⟨h.1.2,h.2⟩
  let grade := fun u : Terms fs => positiveGrade fs u.1
  let shift := fun u : Terms fs => u.2.val
  let rows := fun (u : Terms fs) (a : A₀) (p : P₀) =>
    markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (view p)
  have rs (u a) : SmoothCoefficientsOn U (rows u a) := by
    have reg := markedReceiverRow_regular basis j μ α G frame strength H ξ (fs.get u.1) «D» Ω O op
      phys imm hf ht normal sH symm positive sξ (sf _ (List.get_mem _ _)) a u.2
    exact fun e => (reg e).comp view.contDiff.contDiffOn viewIn
  have mp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Z → V} (h : ContDiffOn ℝ ∞ f Ω) :
      ContDiffOn ℝ ∞ (fun p : P₀ => f (mark p)) U := h.comp mark.contDiff.contDiffOn markIn
  obtain ⟨c,hc,C,hC,paid⟩ := exists_compact_receiver_energy_jets m (n*(«D»+1)) U K₀
    ((isOpen_univ.prod opΩ).prod op) cc sub grade shift (fun p => time p*b (mark p)) time
    (fun p => weight (mark p)) (fun p => H (mark p)) (fun p => ξ (mark p)) rows receiverLift i l
    (time.contDiff.contDiffOn.mul (mp sb)) time.contDiff.contDiffOn (mp sw) (fun a d => mp (sH a d)) (mp sξ)
    (fun p hp => symm _ (ko hp.1.2)) (fun p hp => positive _ (ko hp.1.2)) rs
    (fun _ _ _ _ => rebasePolynomial_degree ..)
  exact ⟨c,hc,C,hC,fun p hp x hx h hh y => paid ((h,p),x) ⟨⟨hh,hp⟩,hx⟩ y⟩

/-- Taylor approximation in d/b on the actual paired forward positions. The pullback
through (z+d·Y,Y) is taken *after* keeping the full material and observation jet.
Discarding either the d component or the low-order terms is not permitted. -/
theorem fresh_placed_width_jets (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (m q «D» : ℕ) (K Ω : Set Z) (L O : Set X₀) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω) (sf : ∀ f∈fs,SmoothColumnOn Ω f) (a l : I₀) :
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» a l
    ∃ c>0,∃ C≥0,∀ (p : Z) (hp : p ∈ K),∀ z Y : X₀,∀ (h : ℝ) (hh : 0<h), h≤1 → ∀ hb : 0<b p,b p≤1 →
      let d := h*b p
      let w : Pos₀ := ⟨d,mul_pos hh hb⟩
      let x := z+d • Y
      (∀ t∈Icc (0:ℝ) 1,z+t • (d • Y)∈L) →
      ∀ vs : List Col₀,fs.map (fun f => f p)=normalizeHistory (b p:ℂ) vs →
        (∀ u : Fin vs.length,∀ t,(vs.get u t).totalDegree≤«D») →
        ∀ (site : Site) (i : «ι») (χ η : X₀ → ℝ) (ρ : ℝ),‖ρ • Y‖<1 →
          (∀ y : X₀,‖y‖<1 → χ y=1) →
          ∀ B : PositiveForwardMaterial site i j μ G frame strength (H p) (symm p (ko hp))
            (pos p (ko hp)) (ξ p) vs χ η ρ z w,
          let pair := fun v : X₀ =>
            let u := z + d • v
            weight p * ((1/2:ℝ) * (
              inner ℝ (fderiv ℝ B.placed.nativeReal u (e₀ a)) (fderiv ℝ B.placed.nativeReal u (e₀ l)) +
              inner ℝ (fderiv ℝ B.placed.nativeImag u (e₀ a)) (fderiv ℝ B.placed.nativeImag u (e₀ l))))
          ContDiffAt ℝ ∞ pair Y ∧
          ∀ k≤m,‖iteratedFDeriv ℝ k pair Y -
            (frechetTaylor (iteratedFDeriv ℝ k E) q ((((0,p),z):(ℝ × Z) × X₀),Y)
              (h • (((1,0),b p • Y),0))).compContinuousLinearMap (fun _ => freshOffsetTangent d)‖ ≤
            C*h^(q+1)*Real.exp (-c*‖Y‖^2) := by
  intro E
  obtain ⟨_,_,_,_,regular⟩ := fresh_marked_receiver_jet basis j μ α G frame strength H ξ fs b weight
    m «D» Ω O opΩ op K L ck cl ko lo phys imm hf ht normal sH sξ symm pos sb sw sf a l
  obtain ⟨c,hc,C,hC,paid⟩ := exists_marked_receiver_taylor basis j μ α G frame strength H ξ fs b weight
    m q «D» Ω O opΩ op K L ck cl ko lo phys imm hf ht normal sH sξ symm pos sb sw sf a l
  refine ⟨c,hc,C,hC,?_⟩
  intro p hp z Y h hh h1 hb b1 d w x track vs same deg site i χ η ρ interiorRead one B pair
  have hd : 0<d := mul_pos hh hb
  have small : d ≤ 1 := mul_le_one₀ h1 hb.le b1
  have lx : x ∈ L := by simpa only [x,one_smul] using track 1 ⟨zero_le_one,le_rfl⟩
  have nearby : ∀ᶠ v in 𝓝 Y, z+d • v ∈ O :=
    (show Continuous (fun v : X₀ => z+d • v) by fun_prop).continuousAt (op.mem_nhds (lo lx))
  have disk : ∀ᶠ v in 𝓝 Y, ‖ρ • v‖ < 1 :=
    (show Continuous (fun v : X₀ => ‖ρ • v‖) by fun_prop).continuousAt (Iio_mem_nhds interiorRead)
  have hit : pair =ᶠ[𝓝 Y] fun v => E (((h,p),z+d • v),v) := by
    filter_upwards [nearby,disk] with v hv hρ
    let u := z + d • v
    have off : primaryOffset z d u = v := by simp [primaryOffset,u,smul_smul,hd.ne']
    have physical := same_material_receiver_hermitian basis j μ α G frame strength H ξ fs b weight «D» Ω O opΩ op
      phys imm hf ht normal sH sξ symm pos sb sf p (ko hp) z u hv h hh hb vs same deg a l
    dsimp only at physical
    change E (((h,p),u),primaryOffset z d u)=_ at physical
    rw [off] at physical
    have e := B.inner_hermitian u (e₀ a) (e₀ l) (by
      change ‖ρ • primaryOffset z d u‖ < 1
      rw [off]
      exact hρ) one
    exact (physical.trans (congrArg (fun t : ℝ => weight p*t) e.symm)).symm
  have reg := (regular p hp x lx h ⟨hh.le,h1⟩ Y).1
  refine ⟨?_,?_⟩
  · let P := fun v : X₀ => (((h,p),z+d • v),v)
    have re : ContDiffAt ℝ ∞ E (P Y) := reg
    have cc : ContDiff ℝ ∞ P := by unfold P; fun_prop
    exact (re.comp Y cc.contDiffAt).congr_of_eventuallyEq hit
  intro l₀ hl₀
  rw [(hit.iteratedFDeriv ℝ l₀).eq_of_nhds, fresh_track_affine E p z Y h d l₀ reg]
  exact (fresh_track_pull l₀ d hd.le small _ _).trans
    (paid p hp z Y h ⟨hh.le,h1⟩ ⟨hb.le,b1⟩ track l₀ hl₀)

end PlacedComparison

#print axioms fresh_placed_width_jets
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
