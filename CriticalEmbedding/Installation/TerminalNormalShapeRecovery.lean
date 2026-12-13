import CriticalEmbedding.Installation.TerminalPhysicalSampling

/-! Recovery of full normal shape rows from performed waveforms. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Installation.TerminalSampledShape

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q : ℕ}

variable {S : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

section AppliedMeanChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]

variable {«ι» : Type*} [Fintype «ι»] {J steps : ℕ}
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The row of the performed reference map is the physical row of the same
applied waveform when both use the same center. -/
theorem native_same_center_performed_physical_row
    (A : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (c : «ι» → Eu n) (s : {r : ℝ // 0 < r}) (F : ℕ → M → Eu (criticalDim n)) (i : «ι»)
    {z : Eu n} {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M}
    {sl : ℕ → ℝ} {T : TerminalFourierData Reg Res Mode (Eu n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    (hc : app.window.center = c i) :
    let f := nativeReferenceMap A c s (F (steps+1)) i
    ∀ y∈app.window.domain, physicalMaterialShapeRow j app.window.μ f (terminalCarrierFrame app.window app.frame)
      (terminalHeldStrength app.frame app.window.C) y=terminalPhysicalShape j app.window app.frame y ∧
      ∀ v : Eu q, terminalCarrierFrame app.window app.frame y v ∈ firstJetNormal (fderiv ℝ f y) := by
  intro f
  let fc := nativePosition (F (steps+1) ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have centered := native_centered_position_eq A c s (F (steps+1)) i
  have df : fderiv ℝ fc = fderiv ℝ f := by
    unfold fc
    rw [centered]
    change fderiv ℝ (fun y => f y - (s:ℝ)⁻¹ • F (steps+1) ((A.chart i).symm (c i))) = fderiv ℝ f
    funext y
    rw [fderiv_sub_const]
  have off : lastWaveOffset app.window.center (c i) s = 0 := by
    simp only [lastWaveOffset,hc,sub_self,smul_zero]
  obtain ⟨_,_,arrays⟩ := lastWave_native_arrays app
  intro y hy
  have h := arrays y (show lastWaveOffset app.window.center (c i) s + y ∈ app.window.domain by
    rwa [off,zero_add])
  let g := app.window.old+app.window.Z
  have jets : fderiv ℝ f y = fderiv ℝ g y ∧
      fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y := by
    change fderiv ℝ fc y = fderiv ℝ g (lastWaveOffset app.window.center (c i) s+y) ∧
      fderiv ℝ (fderiv ℝ fc) y = fderiv ℝ (fderiv ℝ g) (lastWaveOffset app.window.center (c i) s+y) at h
    simpa only [df,off,zero_add] using h
  constructor
  · ext σ k
    change integerFeedbackStressRead j
        (normalizedNormalShapeRow app.window.μ f (terminalCarrierColumn app.window app.frame k) y) σ =
      integerFeedbackStressRead j
        (normalizedNormalShapeRow app.window.μ g (terminalCarrierColumn app.window app.frame k) y) σ
    simp only [normalizedNormalShapeRow,nativeSecondFormArray,jets.1,jets.2]
  · intro v
    rw [jets.1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ g y)).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _

#print axioms native_same_center_performed_physical_row

/-- The polar carries the entire old orthonormal frame onto the new normal.
The actual terminal reader on that normal returns all its gained coordinates. -/
theorem native_terminal_full_normal_coordinates
    {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy]
    {d k J : ℕ} {K Ω : Set (Eu n)} {p : ShapePrices}
    {initial : MainPacket.Event Id d → ℝ}
    {w : Window Reg Id Donor Copy n d k} {f : OldFrame n k q}
    (h : ShapeInputs J K Ω initial p w f) (cap : w.μ*(p.firsts:ℝ) ≤ p.elliptic/6)
    (y : Eu n) (hy : y ∈ w.domain) :
    ∀ z ∈ firstJetNormal (fderiv ℝ (w.old+w.Z) y), ∃ u : Eu q,
      terminalCarrierFrame w f y u = z ∧ ‖u‖ = ‖z‖ ∧
      ∀ i, (terminalCarrierReader w f y z) i = f.gain w.C i y * u i := by
  let «D» := fderiv ℝ (w.μ⁻¹ • w.Z) y
  let A := fderiv ℝ w.old y
  let K₀ := firstJetNormal A
  let K₁ := firstJetNormal (fderiv ℝ (w.old+w.Z) y)
  have size : ‖«D»‖ ≤ p.firsts := by
    simpa only [«D»,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      h.firstDisplacement.2 0 (Nat.zero_le _) y hy
  have small := (mul_le_mul_of_nonneg_left size h.valid.μ_pos.le).trans cap
  have update : w.old+w.μ • (w.μ⁻¹ • w.Z) = w.old+w.Z := by
    rw [smul_smul,mul_inv_cancel₀ h.valid.μ_pos.ne',one_smul]
  have df := (h.nativeOldSmooth.contDiffAt (h.valid.openDomain.mem_nhds hy)).differentiableAt (by simp)
  have du := (h.displacementSmooth.contDiffAt (h.valid.openDomain.mem_nhds hy)).differentiableAt (by simp)
  have derivative : fderiv ℝ (w.old+w.Z) y = A + w.μ • «D» := by
    rw [← update]
    exact (df.hasFDerivAt.add (du.hasFDerivAt.const_smul w.μ)).fderiv
  have gap : ‖K₁.starProjection - K₀.starProjection‖ < 1 := by
    change ‖(firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection - K₀.starProjection‖ < 1
    have project := congrArg (fun L : Eu n →L[ℝ] Eu k => (firstJetNormal L).starProjection) derivative
    rw [project]
    have pos := p.elliptic_pos
    have estimate := normal_projection_gap A «D» p.elliptic w.μ pos h.valid.μ_pos.le (h.lower y hy)
      (show w.μ * ‖«D»‖ ≤ p.elliptic/2 by linarith)
    have bound := mul_le_mul_of_nonneg_right small (show 0 ≤ 3/p.elliptic by positivity)
    have half : (p.elliptic/6)*(3/p.elliptic) = 1/2 := by field_simp [pos.ne'] <;> ring
    exact (estimate.trans bound).trans_lt (by rw [half]; norm_num)
  let polar := actualNormalPolarEquiv K₁ K₀ gap
  have mem (v : Eu q) : f.frame y v ∈ K₀ := by
    change f.frame y v ∈ firstJetNormal (fderiv ℝ w.old y)
    rw [← h.frameImage y hy]
    exact ⟨v,rfl⟩
  let old (v : Eu q) : K₀ := ⟨f.frame y v,mem v⟩
  have moved (v : Eu q) : terminalCarrierFrame w f y v = (polar (old v) : Eu k) := by
    change actualPolarOperator K₁.starProjection K₀.starProjection (old v : Eu k) = _
    rw [← actualNormalPolarEquiv_operator K₁ K₀ gap]
    simp [polar,ContinuousLinearMap.comp_apply]
  intro z hz
  let t : K₀ := polar.symm ⟨z,hz⟩
  have ht : (t : Eu k) ∈ LinearMap.range (f.frame y).toLinearMap := by
    rw [h.frameImage y hy]
    exact t.property
  obtain ⟨u,hu⟩ := ht
  have oldEq : old u = t := Subtype.ext hu
  have hu' : terminalCarrierFrame w f y u = z := by
    rw [moved,oldEq]
    exact congrArg Subtype.val (polar.apply_symm_apply ⟨z,hz⟩)
  have pair (v : Eu q) : inner ℝ (terminalCarrierFrame w f y v) z = inner ℝ v u := by
    rw [← hu',moved,moved]
    change inner ℝ (polar (old v)) (polar (old u)) = _
    rw [polar.inner_map_map]
    exact (f.frame y).inner_map_map v u
  refine ⟨u,hu',?_,?_⟩
  · rw [← hu',moved]
    change ‖u‖ = ‖polar (old u)‖
    rw [polar.norm_map]
    exact ((f.frame y).norm_map u).symm
  · intro i
    let e := EuclideanSpace.basisFun (Fin q) ℝ i
    rw [← EuclideanSpace.basisFun_inner _ _ (terminalCarrierReader w f y z) i]
    change inner ℝ e (terminalCarrierReader w f y z) = _
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have col : (terminalCarrierReader w f y).adjoint e = terminalCarrierFrame w f y (f.gain w.C i y • e) := by
      have v : (terminalCarrierReader w f y).adjoint e = terminalCarrierFrame w f y
          (terminalHeldStrength f w.C y e) := by
        simpa only [e,EuclideanSpace.basisFun_apply,terminalCarrierColumn] using
          terminalCarrier_reader_column w f h.valid.μ_pos i y
      exact v.trans (congrArg (terminalCarrierFrame w f y) (terminalHeldStrength_basis f w.C y i))
    rw [col,pair,real_inner_smul_left,EuclideanSpace.basisFun_inner]

/-- The paid modeled tensor and its residual measure every coordinate of
this actual normalized ambient second fundamental form in the terminal frame. -/
theorem native_terminal_full_normal_shape_reading
    {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy]
    {d k J : ℕ} {K Ω : Set (Eu n)} {p : ShapePrices}
    {initial : MainPacket.Event Id d → ℝ}
    {w : Window Reg Id Donor Copy n d k} {f : OldFrame n k q}
    (h : ShapeInputs J K Ω initial p w f) (cap : w.μ*(p.firsts:ℝ) ≤ p.elliptic/6)
    (y : Eu n) (hy : y ∈ w.domain) (a b : Eu n) :
    ∃ u : Eu q, terminalCarrierFrame w f y u = w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y a b ∧
      ‖u‖ = ‖w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y a b‖ ∧
      ∀ i, ((shapeResidual w f y + terminalShapeModel w f y) a b) i = f.gain w.C i y * u i := by
  let z := fderiv ℝ (fderiv ℝ (w.old+w.Z)) y a b
  let N := firstJetNormal (fderiv ℝ (w.old+w.Z) y)
  have normal : w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y a b ∈ N :=
    N.smul_mem _ (N.orthogonalProjectionOnto z).property
  obtain ⟨u,move,norm,coords⟩ := native_terminal_full_normal_coordinates h cap y hy _ normal
  refine ⟨u,move,norm,?_⟩
  have absorb : terminalCarrierReader w f y (N.starProjection z) = terminalCarrierReader w f y z :=
    congrArg (fun B : Eu k →L[ℝ] Eu q => B z) (terminalCarrierReader_comp_normalProjection w f h.valid.μ_pos y)
  have eq : (shapeResidual w f y + terminalShapeModel w f y) a b =
      terminalCarrierReader w f y (w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y a b) := by
    change (w.μ⁻¹ • terminalCarrierReader w f y z - terminalShapeModel w f y a b) +
      terminalShapeModel w f y a b = terminalCarrierReader w f y (w.μ⁻¹ • N.starProjection z)
    rw [sub_add_cancel,map_smul,absorb]
  intro i
  rw [eq]
  exact coords i

#print axioms native_terminal_full_normal_shape_reading

/-- Recover the ambient second fundamental form of the map actually performed by
this history from the full model plus residual, on its original centered room. -/
theorem native_performed_full_normal_shape_recovery
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → Eu n) (s : {r : ℝ // 0 < r})
    (F : ℕ → M → Eu (criticalDim n)) (i : «ι»)
    {z : Eu n} {debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M}
    {sl : ℕ → ℝ} {T : TerminalFourierData Reg Res Mode (Eu n) W}
    {data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)}
    {mat : FourPartEntryMaterial T data} {hist : HistoryPrices} {sh : ShapePrices}
    {C amp fee err prev : ℝ}
    (app : AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) T data mat hist sh J q steps
      C amp fee err prev F debit sl (A.chart i) (c i) z s)
    (hc : app.window.center = c i) (cap : app.window.μ*(sh.firsts:ℝ) ≤ sh.elliptic/6) :
    let w := app.window
    let fr := app.frame
    let ref := nativeReferenceMap A c s (F (steps+1)) i
    ∀ y ∈ w.domain, ∀ a b : Eu n,
      w.μ⁻¹ • nativeSecondFormArray ref y a b = terminalCarrierFrame w fr y
        (nativeHeldReciprocal fr w.C y ((shapeResidual w fr y + terminalShapeModel w fr y) a b)) := by
  classical
  intro w fr ref y hy a b
  let fc := nativePosition (F (steps+1) ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have centered := native_centered_position_eq A c s (F (steps+1)) i
  have df : fderiv ℝ fc = fderiv ℝ ref := by
    unfold fc
    rw [centered]
    change fderiv ℝ (fun y => ref y - (s:ℝ)⁻¹ • F (steps+1) ((A.chart i).symm (c i))) = fderiv ℝ ref
    funext y
    rw [fderiv_sub_const]
  have off : lastWaveOffset app.window.center (c i) s = 0 := by
    simp only [lastWaveOffset,hc,sub_self,smul_zero]
  obtain ⟨_,_,arrays⟩ := lastWave_native_arrays app
  have jets := arrays y (show lastWaveOffset app.window.center (c i) s + y ∈ app.window.domain by
    simpa only [off,zero_add] using hy)
  let g := w.old+w.Z
  change fderiv ℝ fc y = fderiv ℝ g (lastWaveOffset app.window.center (c i) s+y) ∧
    fderiv ℝ (fderiv ℝ fc) y = fderiv ℝ (fderiv ℝ g) (lastWaveOffset app.window.center (c i) s+y) at jets
  simp only [off,zero_add,df] at jets
  have same : nativeSecondFormArray ref y a b = nativeSecondFormArray g y a b := by
    simp only [nativeSecondFormArray,jets.1,jets.2]
  let B := (shapeResidual w fr y + terminalShapeModel w fr y) a b
  obtain ⟨u,rep,_,coord⟩ := native_terminal_full_normal_shape_reading app.shape cap y hy a b
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  have expand (v : Eu q) : (∑ i, v i • e i) = v := e.sum_repr v
  have gained : B = terminalHeldStrength fr w.C y u := by
    calc
      B = ∑ l, B l • e l := (expand B).symm
      _ = ∑ l, u l • terminalHeldStrength fr w.C y (e l) := by
        apply Finset.sum_congr rfl
        intro l _
        change ((shapeResidual w fr y + terminalShapeModel w fr y) a b) l • e l = _
        rw [coord l]
        simp only [e,terminalHeldStrength_basis,smul_smul,mul_comm] <;> rfl
      _ = terminalHeldStrength fr w.C y (∑ l, u l • e l) := by rw [map_sum]; simp only [map_smul]
      _ = terminalHeldStrength fr w.C y u := congrArg _ (expand u)
  change w.μ⁻¹ • nativeSecondFormArray ref y a b = terminalCarrierFrame w fr y (nativeHeldReciprocal fr w.C y B)
  rw [same,gained,native_held_strength_reciprocal fr w.C app.shape.valid.C_ge y
    (fun l => app.shape.cutoff_range l y hy)]
  exact rep.symm

#print axioms native_performed_full_normal_shape_recovery


end AppliedMeanChart

#print axioms native_terminal_full_normal_coordinates

end CriticalEmbedding.Installation.TerminalSampledShape
