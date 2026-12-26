import CriticalEmbedding.Coefficients.NativeIntegratedObservationRemainder

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section IntegratedGramReadings

open CriticalEmbedding.Convergence.Smoothing
open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric
variable {Ω:Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}
variable (pol:∀a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The left inverse of the native slot map recovers the two entries
of this Gram matrix because the matrix is symmetric at each physical
mark, including negative and zero widths of the smooth extension. -/
private theorem ofNativeSlots_gram {P':Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    [FiniteDimensional ℝ P'] {J':Type*} [Fintype J'] (menu:GrowingPrimaryMenu J' P' n)
    (x:P'×Model) (p₀ p₁:Fin n) :
    let b:=nativeSlotBasis n
    N.ofNativeSlots (fun ij:Fin n×Fin n=>menu.fullSlot (b ij.1) (b ij.2) x)
      (N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁)))=menu.fullSlot (b p₀) (b p₁) x := by
  intro b
  let entry:=fun ij:Fin n×Fin n=>menu.fullSlot (b ij.1) (b ij.2) x
  have symm (i j:Fin n):entry (i,j)=entry (j,i):=by
    let m:=menu.mark x.1
    let a₀:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true false 0
    let a₁:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true true 0
    change m.weight*kernel m.frequency a₀ a₁ m.width x.2 (b i) (b j)=
      m.weight*kernel m.frequency a₀ a₁ m.width x.2 (b j) (b i)
    unfold kernel
    rw [real_inner_comm (realRow m.frequency a₀ a₁ m.width x.2 (b i))
          (realRow m.frequency a₀ a₁ m.width x.2 (b j)),
      real_inner_comm (imagRow m.frequency a₀ a₁ m.width x.2 (b i))
          (imagRow m.frequency a₀ a₁ m.width x.2 (b j))]
  let cov:=integerFeedbackStressRead N.stress (materialSlotForm entry)
  have reads : N.nativeSlotMap cov=entry:=by
    funext ij
    change integerFeedbackStressRead N.stress (materialSlotForm entry)
      (N.stress.symm (symmetricSquareProduct Model (b ij.1) (b ij.2)))=_
    rw [integerFeedbackStressRead_product,materialSlotForm_read,materialSlotForm_read,symm ij.2 ij.1]
    ring
  change N.ofNativeSlots entry _=entry (p₀,p₁)
  rw [←reads,N.ofNativeSlots_read]
  rfl

private theorem clm_width_coefficient {Y Y':Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (L:Y→L[ℝ]Y') (j:ℕ)
    (f:(Ω×(ℝ×Model))×Model→Y) (sf:ContDiff ℝ ∞ f) (p:Ω) (z y:Model) :
    L (materialWidthCoefficient j f ((p,z),y))=materialWidthCoefficient j (L ∘ f) ((p,z),y) := by
  simp only [materialWidthCoefficient_apply j f sf,materialWidthCoefficient_apply j (L ∘ f) (L.contDiff.comp sf),map_smul]
  apply congrArg ((j.factorial:ℝ)⁻¹ • ·)
  let h:=fun d:ℝ=>f ((p,(d,z)),y)
  have reg:ContDiff ℝ ∞ h:=sf.comp ((contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).prodMk contDiff_const)
  change L (iteratedDeriv j h 0)=iteratedDeriv j (L ∘ h) 0
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left reg.contDiffAt (i:=j) (by simp)]
  rfl

private theorem nativeReading_gram_moment (a:I) (E₁:G.Coefficients a t) (p₀ p₁:Fin n)
    (j r:ℕ) (y z:Model) (hz:z∈N.domain) :
    let b:=nativeSlotBasis n
    let slot:=fun w=>translatedPacketSlot (originalPositionMenu G a E₁) (.inl (b p₀,b p₁)) w
    G.nativeReading pol a t j r y z (N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁))) =
      signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r
        (angularIntegral G.law₀ ((↑):Kθ→Ω) (materialWidthCoefficient j slot)) (z,y) := by
  classical
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  intro b slot
  let cov:=N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁))
  let ev:=ContinuousLinearMap.apply ℝ ℝ cov
  let D₀:=ev.comp (G.transport a).toContinuousLinearMap
  let menu:=originalPositionMenu G a E₁
  let T:=(G.transport a).symm.toContinuousLinearMap.comp N.ofNativeSlots
  let F₀:=gaussianTensorRead T menu
  let L:=G.mother pol a
  let H:=angularIntegral G.law₀ ((↑):Kθ→Ω) (materialWidthCoefficient j F₀)
  let scalar:=angularIntegral G.law₀ ((↑):Kθ→Ω) (materialWidthCoefficient j slot)
  have sF:ContDiff ℝ ∞ F₀:=gaussianTensorRead_smooth T menu
  have ss:ContDiff ℝ ∞ slot:=menu.fullSlot_smooth (b p₀) (b p₁)
  have sfH:ContDiff ℝ ∞ H:=angularIntegral_smooth _ _ continuous_subtype_val _ (materialWidthCoefficient_smooth j F₀ sF)
  have sS:ContDiff ℝ ∞ scalar:=angularIntegral_smooth _ _ continuous_subtype_val _ (materialWidthCoefficient_smooth j slot ss)
  have raw : D₀ ∘ F₀=slot:=by
    funext p
    change (G.transport a) ((G.transport a).symm (N.ofNativeSlots _)) cov=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ofNativeSlots_gram (N:=N) menu p p₀ p₁
  have hub (w:Model×Model):D₀ (H w)=scalar w:=by
    let φ:=fun θ:Kθ=>materialWidthCoefficient j F₀ ((θ.val,w.1),w.2)
    have cont:Continuous φ:=(materialWidthCoefficient_smooth j F₀ sF).continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
    change D₀ (∫θ:Kθ,φ θ ∂G.law₀)=_
    rw [←D₀.integral_comp_comm (cont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)]
    apply integral_congr_ae
    apply ae_of_all
    intro θ
    exact (clm_width_coefficient D₀ j F₀ sF θ.val w.1 w.2).trans (by rw [raw])
  have center (w:Model) (hw:w∈N.domain) : L.toTaylor.centerAmplitude t j y w=H (w,y):=
    GaussianSourcePlan.material_centerAmplitude_eq E₁.smooth E₁.smoothDensity
      (Kθ×ˢ({(0:ℝ)}×ˢE₁.compactCenters)) (G.compactAngle.prod (isCompact_singleton.prod E₁.compact))
      E₁.floor.choose E₁.floor.choose_spec.1 E₁.floor.choose_spec.2 E₁.openBuffer
      (E₁.realization (pol:=pol)) j w y (E₁.centers w hw) (Or.inl MeasurableEmbedding.id)
  have loc:L.toTaylor.centerAmplitude t j y=ᶠ[𝓝 z] fun w=>H (w,y):=
    Filter.eventually_of_mem (N.openDomain.mem_nhds hz) fun w hw=>center w hw
  have proj : D₀ ∘ (fun w:Model=>H (w,y))=fun w=>scalar (w,y):=funext fun w=>hub (w,y)
  have aF:ContDiff ℝ ∞ (fun w:Model=>H (w,y)):=sfH.comp (contDiff_id.prodMk contDiff_const)
  have jet:=D₀.iteratedFDeriv_comp_left (aF.contDiffAt (x:=z)) (i:=r) (by simp)
  rw [proj] at jet
  let ins:=ContinuousLinearMap.inl ℝ Model Model
  have pair (w:Model):((0:Model),y)+ins w=(w,y):=by simp [ins]
  have freeze:iteratedFDeriv ℝ r (fun w:Model=>scalar (w,y)) z=
      (iteratedFDeriv ℝ r scalar (z,y)).compContinuousLinearMap (fun _=>ins):=by
    simpa only [pair] using material_affine_slice_jet scalar sS ((0:Model),y) ins z r
  change D₀ (((r.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ r (L.toTaylor.centerAmplitude t j y) z (fun _=>-y))=_
  rw [map_smul,(loc.iteratedFDeriv ℝ r).eq_of_nhds]
  change ((r.factorial:ℝ)⁻¹) • D₀ (iteratedFDeriv ℝ r (fun w:Model=>H (w,y)) z (fun _=>-y))=_
  have atDir:=congrArg (fun B:Model [×r]→L[ℝ] ℝ=>B (fun _=>-y)) jet
  change (iteratedFDeriv ℝ r (fun w:Model=>scalar (w,y)) z) (fun _=>-y) =
    D₀ ((iteratedFDeriv ℝ r (fun w:Model=>H (w,y)) z) (fun _=>-y)) at atDir
  rw [←atDir,freeze]
  rfl


/-- A Taylor coefficient of the continuum mean is the actual contribution
of the material table evaluated on the basis stress. The inverse and
forward transport on each particular source cancel on its symmetric
Gram array, with no common-transport or isometry premise. -/
theorem material_table_gram_coefficient (E₁:∀a,G.Coefficients a t) (k:ℕ) (z:N.domain) (p₀ p₁:Fin n) :
    let b:=nativeSlotBasis n
    (G.table pol).operator k t z (N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁)))=
      ∑a, (k.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv k
        (movingAngularSlot G a (E₁ a) (.inl (b p₀,b p₁)) z.val y) 0 := by
  classical
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  intro b
  let s:=N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁))
  let ev:=ContinuousLinearMap.apply ℝ ℝ s
  let tab:=G.table pol
  let term (a:I) (j:Fin (k+1)) (y:Model):=G.nativeReading pol a t j.val (k-j.val) y z.val
  have int (a:I) (j:Fin (k+1)) : Integrable (term a j) := by
    obtain ⟨_,_,room⟩:=G.exists_nativeReading_rows pol a t (E₁ a) j.val (k-j.val) 0
    obtain ⟨row,_⟩:=room ⟨1,one_pos⟩ le_rfl
    exact row.value_integrable z.property
  have agree:tab.NativeTermsIntegrable volume t k z := by
    intro i l j
    let a:=(G.labels z).symm ⟨i,l⟩
    change Integrable (fun y=>(tab.source z i l).nativeTerm t j.val (k-j.val) y)
    change Integrable (fun y=>((G.mother pol a).atNativeCenter z.val).nativeTerm t j.val (k-j.val) y)
    exact int a j
  have covector : tab.operator k t z=∑a,∑j:Fin (k+1),∫y:Model,term a j y:=by
    rw [tab.operator_eq_integral t k z (G.table_native pol z) agree]
    dsimp only [tab]
    simp_rw [G.operatorIntegrand_eq pol z t k]
    rw [integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun j _=>int a j))]
    exact Finset.sum_congr rfl (fun a _=>integral_finsetSum _ fun j _=>int a j)
  change ev (tab.operator k t z)=_
  rw [covector,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sum]
  let read:=translatedPacketSlot (originalPositionMenu G a (E₁ a)) (.inl (b p₀,b p₁))
  have reg:ContDiff ℝ ∞ read:=(originalPositionMenu G a (E₁ a)).fullSlot_smooth (b p₀) (b p₁)
  let coeff:=fun y:Model=>iteratedDeriv k (movingAngularSlot G a (E₁ a) (.inl (b p₀,b p₁)) z.val y) 0
  have moments (y:Model) : ∑j:Fin (k+1),ev (term a j y)=(k.factorial:ℝ)⁻¹*coeff y := by
    have angle:=angular_moving_native_coefficient G.law₀ ((↑):Kθ→Ω) continuous_subtype_val read reg z.val y k
    apply Eq.trans _ angle.symm
    exact Finset.sum_congr rfl fun j _=>nativeReading_gram_moment G pol a (E₁ a) p₀ p₁ j.val (k-j.val) y z.val z.property
  have projected (j:Fin (k+1)) : Integrable (fun y:Model=>ev (term a j y)) :=
    ev.integrable_comp (int a j)
  calc
    ∑j:Fin (k+1),ev (∫y:Model,term a j y)=∑j:Fin (k+1),∫y:Model,ev (term a j y) :=
      Finset.sum_congr rfl fun j _=>(ev.integral_comp_comm (int a j)).symm
    _ = ∫y:Model,∑j:Fin (k+1),ev (term a j y) := (integral_finsetSum _ (fun j _=>projected j)).symm
    _ = (k.factorial:ℝ)⁻¹*∫y:Model,coeff y:=by simp_rw [moments]; exact integral_const_mul _ _


private theorem delayed_width_polynomial (m q:ℕ) (d μ:ℝ) (e:ℕ→ℝ) :
    (if m≤q then d^m*(μ*∑j∈Finset.range (q-m+1),d^j*e j) else 0)=
      ∑g∈Finset.range (q+1),d^g*(if m≤g then μ*e (g-m) else 0) := by
  by_cases hm:m≤q
  · let l:=q-m
    have hq:q=m+l:=by dsimp [l]; omega
    rw [if_pos hm,show q+1=m+(l+1) by omega,
      Finset.sum_range_add (fun g => d^g*(if m≤g then μ*e (g-m) else 0)) m (l+1)]
    have low : ∑j∈Finset.range m,d^j*(if m≤j then μ*e (j-m) else 0)=0:=by
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg (not_le.mpr (Finset.mem_range.mp hj)),mul_zero]
    rw [low,zero_add,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [if_pos (by omega),show m+j-m=j by omega,pow_add]
    ring
  · rw [if_neg hm]
    symm
    apply Finset.sum_eq_zero
    intro g hg
    rw [if_neg (by have := Finset.mem_range.mp hg; omega),mul_zero]

def originalMovingSlotCoefficient (a:I) (E₁:G.Coefficients a t) (u:(Model×Model)⊕Option Model)
    (k:ℕ) (z:Model) : ℝ:=
  (k.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv k (movingAngularSlot G a E₁ u z y) 0

def originalMaskedCoefficient (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (k:ℕ) (z:Model) : ℝ:=
  ∑i:Fin 4,if maskedMomentDegree i≤k then maskedMomentMultiplier α u v i z*
    originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u v i) (k-maskedMomentDegree i) z else 0

/-- Add the prices of an explicitly given finite list of smooth scalar rows. -/
theorem sum_material_jets {T V₀:Type*} [Fintype T] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] {J:ℕ} {v:{s:ℝ//0<s}} {O:Set Model}
    (opened:IsOpen O) (f:T→Model→V₀) (c:T→ℝ)
    (b:∀i,JetBudget J v O O (f i) (c i)) :
    JetBudget J v O O (∑i,f i) (∑i,c i) := by
  classical
  refine ⟨?_,Finset.sum_nonneg (fun i _=>(b i).2.1),?_⟩
  · rw [show (∑ i, f i) = fun z => ∑ i, f i z from funext fun z => Finset.sum_apply z _ _]
    exact ContDiffOn.sum (fun i _=>(b i).1)
  intro k hk z hz
  rw [iteratedFDeriv_sum_apply (fun i _=>((b i).1.contDiffAt (opened.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>(b i).2.2 k hk z hz

theorem gain_material_jet {J:ℕ} {v:{s:ℝ//0<s}} {O:Set Model} (opened:IsOpen O)
    {f:Model→ℝ} {c:ℝ} (b:JetBudget J v O O f c) (g:ℝ) (pos:0≤g) :
    JetBudget J v O O (fun z=>g*f z) (g*c) := by
  refine ⟨contDiffOn_const.mul b.1,mul_nonneg pos b.2.1,?_⟩
  intro k hk z hz
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z=>g • f z) z‖≤g*c
  rw [iteratedFDeriv_const_smul_apply' ((b.1.contDiffAt (opened.mem_nhds hz)).of_le (by exact_mod_cast hk)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg pos,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b.2.2 k hk z hz) pos

/-- The original delay in each masked coefficient pays its own amplitude
derivatives. On an observation scale at most the mask scale, multiplying
the coefficient of degree k by v^k leaves a bounded full spatial jet. -/
theorem normalized_masked_material_coefficient (a:I) (E₁:G.Coefficients a t)
    (α:Model→ℝ) (smooth:ContDiff ℝ ∞ α) (u₀ u₁:Model) (J k:ℕ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (small:(v:ℝ)≤1) (O:Set Model) (opened:IsOpen O)
    (maskFee:ℝ) (rowFee:Fin 4→ℝ) (pos:∀s,0≤rowFee s)
    (weights:∀s,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s) maskFee)
    (rows:∀s:Fin 4,maskedMomentDegree s≤k →
      JetBudget J v O O (originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u₀ u₁ s) (k-maskedMomentDegree s))
        (rowFee s/(v:ℝ)^(k-maskedMomentDegree s))) :
    JetBudget J v O O (fun z=>(v:ℝ)^k*originalMaskedCoefficient G a E₁ α u₀ u₁ k z)
      (∑s:Fin 4,2^J*maskFee*rowFee s) := by
  classical
  let m:=maskedMomentDegree
  let δ:=maskedCutDerivativeCount
  let μ:=scaledMaskedMultiplier α (w:ℝ) u₀ u₁
  let T:=fun s=>originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u₀ u₁ s) (k-m s)
  let f:=fun (s:Fin 4) (z:Model)=>if m s≤k then
    (v:ℝ)^k*(maskedMomentMultiplier α u₀ u₁ s z*T s z) else 0
  have each (s:Fin 4):JetBudget J v O O (f s) (2^J*maskFee*rowFee s):=by
    have nn:= (weights s).1
    by_cases live:m s≤k
    · have δm:δ s≤m s:=by fin_cases s <;> decide
      let gain:=(v:ℝ)^(m s)/(w:ℝ)^(δ s)
      have nonneg:0≤gain:=div_nonneg (pow_nonneg v.property.le _) (pow_nonneg w.property.le _)
      have bound:gain≤1:=(div_le_one (pow_pos w.property _)).2
        ((pow_le_pow_of_le_one v.property.le small δm).trans (pow_le_pow_left₀ v.property.le within _))
      have regμ:ContDiff ℝ ∞ (μ s):=contDiff_const.mul (maskedMultiplier_smooth α smooth u₀ u₁ s)
      have mask:JetBudget J v O O (μ s) maskFee:=⟨regμ.contDiffOn.of_le (by simp),weights s⟩
      have normT:JetBudget J v O O (fun z=>(v:ℝ)^(k-m s)*T s z) (rowFee s):=by
        have res:=gain_material_jet opened (rows s live) ((v:ℝ)^(k-m s)) (pow_nonneg v.property.le _)
        change JetBudget J v O O (fun z=>(v:ℝ)^(k-m s)*T s z) ((v:ℝ)^(k-m s)*(rowFee s/(v:ℝ)^(k-m s))) at res
        have cancel:(v:ℝ)^(k-m s)*(rowFee s/(v:ℝ)^(k-m s))=rowFee s:=by
          field_simp [pow_ne_zero _ v.property.ne']
        simpa only [cancel] using res
      have prod:=JetBudget.bilinear opened Subset.rfl
        (ContinuousLinearMap.lsmul ℝ ℝ:ℝ→L[ℝ]ℝ→L[ℝ]ℝ)
        ContinuousLinearMap.opNorm_lsmul_le mask normT
      have paid:=gain_material_jet opened prod gain nonneg
      have cond: f s=(fun z=>gain*(μ s z*((v:ℝ)^(k-m s)*T s z))):=by
        funext z
        rw [show f s z=(v:ℝ)^k*(maskedMomentMultiplier α u₀ u₁ s z*T s z) from if_pos live]
        have normG:gain*(w:ℝ)^(δ s)=(v:ℝ)^(m s):=div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')
        have split:(v:ℝ)^k=(v:ℝ)^(m s)*(v:ℝ)^(k-m s):=by rw [←pow_add,show m s+(k-m s)=k by omega]
        dsimp only [μ,scaledMaskedMultiplier]
        rw [split,←normG]
        ring
      rw [cond]
      refine ⟨paid.1,mul_nonneg (mul_nonneg (by positivity) nn) (pos s),fun l hl z hz=>(paid.2.2 l hl z hz).trans
        (mul_le_of_le_one_left prod.2.1 bound)⟩
    · have zero:f s=0:=funext (fun z=>if_neg live)
      rw [zero]
      refine ⟨contDiffOn_const,mul_nonneg (mul_nonneg (by positivity) nn) (pos s),?_⟩
      intro l hl z hz
      have nnCost:0≤(2:ℝ)^J*maskFee*rowFee s:=
        mul_nonneg (mul_nonneg (by positivity) nn) (pos s)
      simpa using nnCost
  have total:=sum_material_jets opened f (fun s=>2^J*maskFee*rowFee s) each
  have same:(fun z=>(v:ℝ)^k*originalMaskedCoefficient G a E₁ α u₀ u₁ k z)=∑s,f s:=by
    funext z
    simp only [originalMaskedCoefficient,Finset.mul_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro s _
    by_cases live:maskedMomentDegree s≤k
    · simp only [f,m,T,live,if_true]
    · simp only [f,m,T,live,if_false,mul_zero]
  rw [same]
  exact total

theorem truncatedMaskedSlot_coefficients (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (q:ℕ) (d:ℝ) (z:Model) :
    truncatedMaskedSlot G a E₁ α u v q d z=∑k∈Finset.range (q+1),d^k*originalMaskedCoefficient G a E₁ α u v k z := by
  calc
    _ = ∑i:Fin 4, ∑k∈Finset.range (q+1),d^k*
        (if maskedMomentDegree i≤k then maskedMomentMultiplier α u v i z*
          originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u v i) (k-maskedMomentDegree i) z else 0) := by
      unfold truncatedMaskedSlot
      apply Finset.sum_congr rfl
      intro i _
      exact delayed_width_polynomial (maskedMomentDegree i) q d (maskedMomentMultiplier α u v i z)
        (fun k=>originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u v i) k z)
    _ = _ := by rw [Finset.sum_comm]; simp only [originalMaskedCoefficient, Finset.mul_sum]

private theorem sum_masked_four {I' : Type*} [Fintype I'] (grade : ℕ)
    (a0 a1 a2 a3 : ℝ) (s0 s1 s2 s3 : I' → ℝ) :
    (∑ a : I', ((if 0 ≤ grade then a0 * s0 a else 0) +
      (if 3 ≤ grade then a1 * s1 a else 0) +
      (if 3 ≤ grade then a2 * s2 a else 0) +
      (if 4 ≤ grade then a3 * s3 a else 0))) =
    a0 * (∑ a : I', s0 a) +
      ((if 3 ≤ grade then a1 * (∑ a : I', s1 a) + a2 * (∑ a : I', s2 a) else 0) +
        (if 4 ≤ grade then a3 * (∑ a : I', s3 a) else 0)) := by
  by_cases c3 : 3 ≤ grade <;> by_cases c4 : 4 ≤ grade <;>
    simp only [Nat.zero_le, c3, c4, ite_true, ite_false, add_zero, zero_add,
      Finset.sum_add_distrib, Finset.mul_sum] <;> ring

/-- Every degree of the very same masked continuum polynomial reads
the material table and the mass/velocity corrections. The degree
tests apply before truncating the natural subtraction. -/
theorem material_table_masked_coefficient (E₁:∀a,G.Coefficients a t) (α:Model→ℝ) (p₀ p₁:Fin n)
    (thick:∀a,closure N.domain⊆interior (E₁ a).compactCenters) (grade:ℕ) (z:N.domain) :
    let u:=nativeSlotBasis n p₀
    let v:=nativeSlotBasis n p₁
    ∑a,originalMaskedCoefficient G a (E₁ a) α u v grade z.val=
      α z.val^2*(G.table pol).operator grade t z (N.stress.symm (symmetricSquareProduct Model u v))+
        materialAmplitudeCorrectionSlots G E₁ α grade z.val (p₀,p₁) := by
  intro u v
  have row: (G.table pol).operator grade t z (N.stress.symm (symmetricSquareProduct Model u v))=
      ∑a,originalMovingSlotCoefficient G a (E₁ a) (.inl (u,v)) grade z.val:=
    material_table_gram_coefficient G pol E₁ grade z p₀ p₁
  have mass (dir:Option Model) (k:ℕ) : nativePositionCoefficient G E₁ dir k z.val=
      ∑a,originalMovingSlotCoefficient G a (E₁ a) (.inr dir) k z.val:=by
    rw [nativePositionCoefficient_moving_read G E₁ dir k p₀ thick z]
    apply Finset.sum_congr rfl
    intro a _
    exact integral_const_mul _ _
  rw [row]
  unfold materialAmplitudeCorrectionSlots
  simp_rw [mass]
  have expand (a : I) :
      originalMaskedCoefficient G a (E₁ a) α u v grade z.val =
        (if 0 ≤ grade then (α z.val)^2 * originalMovingSlotCoefficient G a (E₁ a) (.inl (u, v)) grade z.val else 0) +
        (if 3 ≤ grade then ((1/2:ℝ)*α z.val*(fderiv ℝ α z.val u)) * originalMovingSlotCoefficient G a (E₁ a) (.inr (some v)) (grade - 3) z.val else 0) +
        (if 3 ≤ grade then ((1/2:ℝ)*α z.val*(fderiv ℝ α z.val v)) * originalMovingSlotCoefficient G a (E₁ a) (.inr (some u)) (grade - 3) z.val else 0) +
        (if 4 ≤ grade then ((fderiv ℝ α z.val u)*(fderiv ℝ α z.val v)) * originalMovingSlotCoefficient G a (E₁ a) (.inr none) (grade - 4) z.val else 0) := by
    simp [originalMaskedCoefficient, Fin.sum_univ_four, maskedMomentDegree, maskedMomentSlot,
      maskedMomentMultiplier]
  simp_rw [expand]
  rw [sum_masked_four]
  by_cases c₃ : 3 ≤ grade <;> by_cases c₄ : 4 ≤ grade <;>
    simp only [c₃, c₄, ite_true, ite_false, u, v] <;> ring

#print axioms material_table_gram_coefficient
#print axioms material_table_masked_coefficient

end IntegratedGramReadings
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
