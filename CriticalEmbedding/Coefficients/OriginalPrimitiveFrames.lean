import CriticalEmbedding.Coefficients.OriginalPrimitiveColumns

/-! # Primitive coordinates in the moving held frame

The original symmetric coefficients of a stress in a fixed bundle
trivialization are independent of its material point. This identifies
the smooth moving kernel chart with an actual frame in the unordered
primitive coordinates. The same optional coefficient multiplies each
frame entry and each four-harmonic residual vector. -/

noncomputable section

open Bundle Set Function Matrix Module Submodule Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.NativeStress

open FlagStarRows Continuation MaterialDirection RewrittenPrefix Incidence Stress

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n k : ℕ} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "Coeff" n:max => (Fin (Nat.choose (n + 1) 2) → ℝ)
local notation "MarkChart" => HeldChartMark E (n/20)

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

/-- The dual basis used to represent an original stress is the coframe
obtained by differentiating the actual chart. -/
theorem materialCoframe_eq_chart (b : Basis (Fin n) ℝ E) {c x : M} (hx : x ∈ (extChartAt I c).source)
    (i : Fin n) : materialCoframe b hx i = chartCotangent (I := I) b c x i := by
  apply (materialCoframe b hx).repr.injective
  ext j
  have h : (materialCoframe b hx).repr (chartCotangent (I := I) b c x i) j = b.repr (b j) i := by
    rw [materialCoframe_repr]
    change b.coord i (mvfderiv I (extChartAt I c) x ((chart_tangent_equiv hx).choose.symm (b j))) = _
    let T := (chart_tangent_equiv hx).choose
    have he : mvfderiv I (extChartAt I c) x (T.symm (b j)) = T (T.symm (b j)) :=
      DFunLike.congr_fun (chart_tangent_equiv hx).choose_spec.symm (T.symm (b j))
    exact congrArg (b.coord i) (he.trans (T.apply_symm_apply (b j)))
  rw [h]
  simp [Basis.repr_self,Finsupp.single_apply,eq_comm]

/-- Read the original polar matrix on the actual material coframe. -/
theorem originalStressCoordinates_entry (b : Basis (Fin n) ℝ E) {c x : M} (hx : x ∈ (extChartAt I c).source)
    (v : Old x) (i j : Fin n) :
    materialStressEntries n (originalStressCoordinates b hx v) i j =
      HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic I M x) v
        (materialCoframe b hx i) (materialCoframe b hx j) := by
  let B := materialCoframe b hx
  let F := HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic I M x) v
  let A := LinearMap.BilinForm.toMatrix B F
  have hs : A.IsSymm := by
    ext a d
    exact HeldPencil.bilinear_symm _ _ _ _
  let w (h : Fin ((n+1).choose 2)) := symmetricEntries A hs ((stressCoordinateIndex n).symm h)
  have hw (a d : Fin n) : materialStressEntries n w a d = F (B a) (B d) := by
    change symmetricEntries A hs ((stressCoordinateIndex n).symm (stressCoordinateIndex n (Sym2.mk a d))) = _
    rw [Equiv.symm_apply_apply]
    change A a d = F (B a) (B d)
    simp only [A, LinearMap.BilinForm.toMatrix_apply]
  have hvs : (originalStressCoordinates b hx).symm w = v := by
    rw [originalStressCoordinates_synthesis,originalStressSynthesis_apply]
    simp only [hw]
    exact stress_eq_sum_material_products b hx v
  have hv : originalStressCoordinates b hx v = w := by
    rw [← hvs,(originalStressCoordinates b hx).apply_symm_apply]
  rw [hv]
  exact hw i j

private theorem polar_eq_twice_original {V T : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup T] [Module ℝ T] (σ : V →ₗ[ℝ] QuadraticForm ℝ T) (v : V) (a d : T) :
    (σ v).polarBilin a d = 2*HeldPencil.bilinear σ v a d := by
  change σ v (a+d) - σ v a - σ v d = _
  rw [← HeldPencil.bilinear_diagonal σ v (a+d),← HeldPencil.bilinear_diagonal σ v a,
    ← HeldPencil.bilinear_diagonal σ v d]
  simp only [map_add,LinearMap.add_apply]
  rw [HeldPencil.bilinear_symm σ v d a]
  ring

/-- In a single material chart the entry of the coordinate map is
half of a fixed model polar probe. -/
theorem original_frame_entry (b : Basis (Fin n) ℝ E) {c x : M} (hx : x ∈ (extChartAt I c).source)
    (v : StressCoordinateModel n) (i j : Fin n) :
    2 * materialStressEntries n (originalStressCoordinates b hx (originalStressFrame b c x hx v)) i j =
      modelPolarRow (b.coord i).toContinuousLinearMap (b.coord j).toContinuousLinearMap ((coordinateEquiv b).symm v) := by
  rw [originalStressCoordinates_entry,materialCoframe_eq_chart,materialCoframe_eq_chart,
    ← polar_eq_twice_original,originalStressFrame_apply]
  exact polar_in_native_chart c x hx _ _ _

/-- Fixed, invertible transformation between the smooth stress model
and the actual unordered material tensor coefficients in this chart. -/
def modelPrimitiveCoordinates (b : Basis (Fin n) ℝ E) (c : M) :
    StressCoordinateModel n ≃L[ℝ] Coeff n :=
  (originalStressFrame b c c (mem_extChartAt_source (I := I) c)).trans
    (originalStressCoordinates b (mem_extChartAt_source (I := I) c)).toContinuousLinearEquiv

theorem modelPrimitiveCoordinates_original (b : Basis (Fin n) ℝ E) {c x : M} (hx : x ∈ (extChartAt I c).source)
    (v : StressCoordinateModel n) :
    modelPrimitiveCoordinates (I := I) b c v =
      originalStressCoordinates b hx (originalStressFrame b c x hx v) := by
  let hc := mem_extChartAt_source (I := I) c
  funext h
  obtain ⟨s,rfl⟩ := (stressCoordinateIndex n).surjective h
  refine Sym2.ind (fun i j => ?_) s
  change materialStressEntries n (originalStressCoordinates b hc (originalStressFrame b c c hc v)) i j =
    materialStressEntries n (originalStressCoordinates b hx (originalStressFrame b c x hx v)) i j
  linarith only [original_frame_entry b hc v i j,original_frame_entry b hx v i j]

/-- The constant inverse sends a coordinate vector to the genuine
original primitive, at every point of the chart. -/
theorem modelPrimitiveCoordinates_single (b : Basis (Fin n) ℝ E) {c x : M} (hx : x ∈ (extChartAt I c).source)
    (h : Fin ((n+1).choose 2)) : originalStressFrame b c x hx
      ((modelPrimitiveCoordinates (I := I) b c).symm (Pi.single h 1)) = originalPrimitiveStress b hx h := by
  apply (originalStressCoordinates b hx).injective
  rw [← modelPrimitiveCoordinates_original,ContinuousLinearEquiv.apply_symm_apply]
  exact ((originalStressCoordinates b hx).apply_symm_apply _).symm

section Frames

variable {T Z : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The synthesis from a finite list takes coefficients in the order
of the chosen kernel frame. -/
def finiteFrameOperator (f : Fin k → T) : (Fin k → ℝ) →L[ℝ] T :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (f i)

theorem finiteFrameOperator_apply (f : Fin k → T) (u : Fin k → ℝ) :
    finiteFrameOperator f u = ∑ i, u i • f i := by
  simp [finiteFrameOperator]

theorem finiteFrameOperator_smooth (f : Fin k → Z → T) {A : Set Z} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) A) :
    ContDiffOn ℝ ∞ (fun z => finiteFrameOperator (fun i => f i z)) A := by
  exact ContDiffOn.sum fun i _ => contDiffOn_const.smulRight (hf i)

theorem finiteFrameOperator_injective {f : Fin k → T} (hf : LinearIndependent ℝ f) :
    Injective (finiteFrameOperator f) := by
  apply (LinearMap.ker_eq_bot (f := (finiteFrameOperator f).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  change finiteFrameOperator f u = 0 at hu
  rw [finiteFrameOperator_apply] at hu
  exact funext ((Fintype.linearIndependent_iff.mp hf) u hu)

theorem finiteFrameOperator_range (f : Fin k → T) :
    (finiteFrameOperator f).toLinearMap.range = span ℝ (range f) := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    rw [ContinuousLinearMap.coe_coe,finiteFrameOperator_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i (1 : ℝ),?_⟩
    rw [ContinuousLinearMap.coe_coe,finiteFrameOperator_apply]
    simp [Pi.single_apply]

end Frames

open Incidence.MasterGroup Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph
  Incidence.OldRows Incidence.FundedBaseline Incidence.PhysicalRegister Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

variable {pos : 0<n} (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (b : Basis (Fin n) ℝ E) (c : M)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The actual ambient stress frame in material primitive coordinates. -/
def primitiveFrame (f : Fin k → MarkChart → StressCoordinateModel n) (y : MarkChart) :
    (Fin k → ℝ) →L[ℝ] Coeff n :=
  (modelPrimitiveCoordinates (I := I) b c).toContinuousLinearMap.comp (finiteFrameOperator (fun i => f i y))

theorem primitiveFrame_smooth {A : Set MarkChart} (f : Fin k → MarkChart → StressCoordinateModel n)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) A) :
    ContDiffOn ℝ ∞ (primitiveFrame (I := I) b c f) A :=
  contDiffOn_const.clm_comp (finiteFrameOperator_smooth f hf)

theorem primitiveFrame_original (f : Fin k → MarkChart → StressCoordinateModel n) {x : M}
    (hx : x ∈ (extChartAt I c).source) (w : Fin (n/20) → ℝ) (p : ℝ) (u : Fin k → ℝ) :
    let y : MarkChart := (extChartAt I c x,w,p)
    primitiveFrame (I := I) b c f y u =
      originalStressCoordinates b hx (originalStressFrame b c x hx (∑ i, u i • f i y)) := by
  intro y
  change modelPrimitiveCoordinates (I := I) b c (finiteFrameOperator (fun i => f i y) u) = _
  rw [finiteFrameOperator_apply,modelPrimitiveCoordinates_original]

/-- A primitive optional coefficient, including its actual zero-set. -/
def chartPrimitiveCoefficient (l : OldLine n) (h : Fin ((n+1).choose 2)) (y : MarkChart) : ℝ :=
  chartOptionalRow D raw z sf ds b c l y ((modelPrimitiveCoordinates (I := I) b c).symm (Pi.single h 1))

theorem chartPrimitiveCoefficient_smooth (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds i))
    {A : Set MarkChart} (sub : A ⊆ (extChartAt I c).target ×ˢ univ) (l : OldLine n) (h : Fin ((n+1).choose 2)) :
    ContDiffOn ℝ ∞ (chartPrimitiveCoefficient D raw z sf ds b c l h) A := by
  have hmask := ((installedOptionalMask_smooth D sf ds hsf hds l).comp_contMDiffOn
    (contMDiffOn_extChartAt_symm c)).contDiffOn
  have hscalar := heldChartSquare_smooth b c _ (installedOptionalScalar_smooth D raw z hf l)
  have hrow : ContDiffOn ℝ ∞ (chartOptionalRow D raw z sf ds b c l) A :=
    (hmask.comp contDiff_fst.contDiffOn (fun _ hy => (sub hy).1)).smul
      (hscalar.comp contDiff_fst.contDiffOn (fun _ hy => (sub hy).1))
  exact hrow.clm_apply contDiffOn_const

theorem chartPrimitiveCoefficient_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    {x : M} (hx : x ∈ (extChartAt I c).source) (w : Fin (n/20) → ℝ) (p : ℝ)
    (l : OldLine n) (h : Fin ((n+1).choose 2)) :
    chartPrimitiveCoefficient D raw z sf ds b c l h (extChartAt I c x,w,p) =
      installedOptionalMask D sf ds l x *
        materialSquareRow ((materialCoframe b hx).equivFun (terminalCovector D raw z x l)) h := by
  rw [chartPrimitiveCoefficient,chartOptionalRow,ContinuousLinearMap.smul_apply,
    (extChartAt I c).left_inv hx,heldChartSquare_original b c _ (installedOptionalScalar_smooth D raw z hf l) x hx,
    modelPrimitiveCoordinates_single]
  exact congrArg (fun a : ℝ => installedOptionalMask D sf ds l x * a)
    (originalPrimitiveStress_square b hx (terminalCovector D raw z x l) h)

/-- A compressed row is the dot product of the genuine moving frame
with its primitive coefficients. The identity holds on the entire
ambient chart domain and allows zero coefficients. -/
theorem primitiveFrame_optional (f : Fin k → MarkChart → StressCoordinateModel n)
    (y : MarkChart) (l : OldLine n) (u : Fin k → ℝ) :
    frameOptionalRow D raw z sf ds b c f l y u =
      ∑ h, primitiveFrame (I := I) b c f y u h * chartPrimitiveCoefficient D raw z sf ds b c l h y := by
  let e := modelPrimitiveCoordinates (I := I) b c
  let v := finiteFrameOperator (fun i => f i y) u
  let R := chartOptionalRow D raw z sf ds b c l y
  have hsum : (∑ h, (e v) h • Pi.single h (1 : ℝ)) = e v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hv : (∑ h, (e v) h • e.symm (Pi.single h (1 : ℝ))) = v := by
    calc
      _ = e.symm (∑ h, (e v) h • Pi.single h (1 : ℝ)) := by simp only [map_sum,map_smul]
      _ = v := by rw [hsum,e.symm_apply_apply]
  rw [frameOptionalRow,rowInFrame_apply,← finiteFrameOperator_apply]
  change R v = ∑ h, (e v) h * R (e.symm (Pi.single h 1))
  simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg R hv).symm

/-- The residual column uses exactly the same coefficients as the row
in the original held frame. -/
theorem primitive_residual_expansion {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) {x : M} (hx : x ∈ (extChartAt I c).source)
    (w : Fin (n/20) → ℝ) (p : ℝ) (a : Fin (n/20) → Real.Angle)
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (h : Fin ((n+1).choose 2)) :
    originalFourierResidual D raw z sf ds x C a (originalPrimitiveStress b hx h) =
      ∑ l, chartPrimitiveCoefficient D raw z sf ds b c l h (extChartAt I c x,w,p) •
        terminalFourierVector z C a l := by
  rw [originalPrimitive_residual]
  simp only [residualPrimitiveColumn,chartPrimitiveCoefficient_original D raw z sf ds b c hf hx w p]

/-- The full residual compressed to the actual frame at the material
point. This identity applies to any family of coefficient columns,
including every member of the registered normal spray. -/
theorem primitive_compressed_residual {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) {x : M} (hx : x ∈ (extChartAt I c).source)
    (w : Fin (n/20) → ℝ) (p : ℝ) (a : Fin (n/20) → Real.Angle) (f : Fin k → MarkChart → StressCoordinateModel n)
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (u : Fin k → ℝ) :
    let y : MarkChart := (extChartAt I c x,w,p)
    let v := (originalStressCoordinates b hx).symm (primitiveFrame (I := I) b c f y u)
    originalFourierResidual D raw z sf ds x C a v =
      ∑ l, (∑ h, primitiveFrame (I := I) b c f y u h * chartPrimitiveCoefficient D raw z sf ds b c l h y) •
        terminalFourierVector z C a l := by
  intro y v
  have hv : v = originalStressFrame b c x hx (∑ i, u i • f i y) := by
    change (originalStressCoordinates b hx).symm (primitiveFrame (I := I) b c f (extChartAt I c x,w,p) u) = _
    rw [primitiveFrame_original,(originalStressCoordinates b hx).symm_apply_apply]
  simp only [originalFourierResidual,LinearMap.sum_apply,LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe,hv]
  apply Finset.sum_congr rfl
  intro l _
  apply congrArg (fun t : ℝ => t • terminalFourierVector z C a l)
  exact (frameOptionalRow_original D raw z sf ds b c hf f l x hx w p u).symm.trans
    (primitiveFrame_optional D raw z sf ds b c f y l u)

/-- Derivative of every primitive column of the true residual for the
coefficient sphere path, including columns outside the held kernel.
The angle generator and the stress coefficient are frozen at the same
material mark in this variation. -/
theorem primitive_sphere_derivative {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) {x : M} (hx : x ∈ (extChartAt I c).source)
    (w : Fin (n/20) → ℝ) (p : ℝ) (a : Fin (n/20) → Real.Angle)
    (R : OldLine n → ℝ) (hR : ∀ l, 0<R l) (C J : OldLine n → FourEnergy →ₗ[ℝ] Y)
    (h : Fin ((n+1).choose 2)) :
    let P (l : OldLine n) := coefficientSpherePath (R l) (C l) (J l)
    HasDerivAt (fun t : ℝ => originalFourierResidual D raw z sf ds x (fun l => P l t) a
      (originalPrimitiveStress b hx h))
      (∑ l, chartPrimitiveCoefficient D raw z sf ds b c l h (extChartAt I c x,w,p) •
        terminalFourierVector z J a l) 0 := by
  intro P
  have convertPath (t : ℝ) := primitive_residual_expansion D raw z sf ds b c hf hx w p a (fun l => P l t) h
  simp_rw [convertPath]
  apply HasDerivAt.fun_sum
  intro l _
  exact (coefficientSpherePath_hasDerivAt (hR l) (C l) (J l)
    (accelerationEnergyCoordinates (fourHarmonicColumn (markedIntegerAngle (z.oldRows l) a)))).const_smul _

/-- Tangents to the actual coefficient-energy levels produce paths on
those levels and the same derivatives in every primitive column. -/
theorem primitive_sphere_energy {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) {x : M} (hx : x ∈ (extChartAt I c).source)
    (w : Fin (n/20) → ℝ) (p : ℝ) (a : Fin (n/20) → Real.Angle)
    (R : OldLine n → ℝ) (hR : ∀ l, 0<R l) (C J : OldLine n → FourEnergy →ₗ[ℝ] Y)
    (hE : ∀ l, ∑ j : Fin 4, ‖C l (EuclideanSpace.single j 1)‖^2 = (R l)^2)
    (hJ : J ∈ sphereCoefficientTangents C) :
    let P (l : OldLine n) := coefficientSpherePath (R l) (C l) (J l)
    (∀ l, P l 0 = C l) ∧ (∀ l t, ∑ j : Fin 4, ‖P l t (EuclideanSpace.single j 1)‖^2 = (R l)^2) ∧
    (∀ l u, ContDiff ℝ ∞ (fun t => P l t u)) ∧
    ∀ h : Fin ((n+1).choose 2), HasDerivAt (fun t => originalFourierResidual D raw z sf ds x
      (fun l => P l t) a (originalPrimitiveStress b hx h))
      (∑ l, chartPrimitiveCoefficient D raw z sf ds b c l h (extChartAt I c x,w,p) • terminalFourierVector z J a l) 0 := by
  intro P
  exact ⟨fun l => coefficientSpherePath_zero (hR l) _ _,
    fun l t => coefficientSpherePath_energy (hR l) _ _ (hE l) (hJ l (Set.mem_univ l)) t,
    fun l u => coefficientSpherePath_contDiff_apply (hR l) _ _ u ∞,
    primitive_sphere_derivative D raw z sf ds b c hf hx w p a R hR C J⟩

variable (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ)

local notation "HChart" => nativeIntegerHeldChart b c D raw z m ρ θ d ds δ C code ε

/-- The full held matrix in its unordered primitive source. -/
def primitiveHeldChart (y : MarkChart) : Coeff n →L[ℝ] EuclideanSpace ℝ (Fin (D.beforePulse+1)) :=
  (HChart y).comp (modelPrimitiveCoordinates (I := I) b c).symm.toContinuousLinearMap

/-- An injective frame for the kernel of the actual held matrix stays
an injective frame in the primitive coordinates used by the residual. -/
theorem primitiveFrame_held (f : Fin k → MarkChart → StressCoordinateModel n) (y : MarkChart)
    (hli : LinearIndependent ℝ (fun i => f i y)) (hker : span ℝ (range (fun i => f i y)) = (HChart y).ker) :
    Injective (primitiveFrame (I := I) b c f y) ∧
      (primitiveFrame (I := I) b c f y).range = (primitiveHeldChart D raw z ds b c m ρ θ d δ C code ε y).ker := by
  let e := modelPrimitiveCoordinates (I := I) b c
  let F := finiteFrameOperator (fun i => f i y)
  have hr : F.range = (HChart y).ker := (finiteFrameOperator_range (fun i => f i y)).trans hker
  refine ⟨e.injective.comp (finiteFrameOperator_injective hli),?_⟩
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    change HChart y (e.symm (e (F u))) = 0
    rw [e.symm_apply_apply]
    have mem : F u ∈ (HChart y).ker := by
      rw [← hr]
      exact ⟨u,rfl⟩
    exact mem
  · intro hv
    change HChart y (e.symm v) = 0 at hv
    have mem : e.symm v ∈ F.range := by rw [hr]; exact hv
    obtain ⟨u,hu⟩ := mem
    exact ⟨u,(congrArg e hu).trans (e.apply_symm_apply v)⟩

local notation "nativeLayout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "nativeBase" => fun (x : M) (i : Fin (D.beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i x
local notation "solved" => solvedScalarFamily nativeLayout ds nativeBase ε

/-- The primitive-coordinate kernel is the coordinate image of the
original, positive-coupling held kernel at this physical mark. -/
theorem primitiveHeldChart_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ solved)
    {lo hi : ℝ} {x : M} (hx : x∈(extChartAt I c).source) (w : Fin (n/20) → ℝ) (p : Icc lo hi) :
    let y : MarkChart := (extChartAt I c x,w,p.val)
    let mark : PaidMark n M lo hi := (x,(fun i => (w i : Real.Angle)),p)
    let Held := nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark
    (primitiveHeldChart D raw z ds b c m ρ θ d δ C code ε y).ker =
      Held.ker.map (originalStressCoordinates b hx).toLinearMap := by
  intro y mark Held
  let e := modelPrimitiveCoordinates (I := I) b c
  let T := originalStressCoordinates b hx
  have read (v : Coeff n) (j : Fin (D.beforePulse+1)) :
      primitiveHeldChart D raw z ds b c m ρ θ d δ C code ε y v j = Held (T.symm v) j := by
    have ident := nativeIntegerHeldChart_original b c D raw z m ρ θ d ds δ C code ε hf hsol x hx w p (e.symm v) j
    have compat : originalStressFrame b c x hx (e.symm v) = T.symm v := by
      apply T.injective
      rw [T.apply_symm_apply]
      exact (modelPrimitiveCoordinates_original b hx (e.symm v)).symm.trans (e.apply_symm_apply v)
    exact ident.trans (congrArg (fun U => Held U j) compat)
  ext v
  constructor
  · intro hv
    refine ⟨T.symm v,?_,T.apply_symm_apply v⟩
    apply funext
    intro j
    exact (read v j).symm.trans (congrArg (fun a : EuclideanSpace ℝ (Fin (D.beforePulse+1)) => a j)
      (show primitiveHeldChart D raw z ds b c m ρ θ d δ C code ε y v = 0 from hv))
  · rintro ⟨U,hU,rfl⟩
    change primitiveHeldChart D raw z ds b c m ρ θ d δ C code ε y (T U) = 0
    ext j
    exact (read (T U) j).trans ((congrArg (fun X => Held X j) (T.symm_apply_apply U)).trans
      (congrFun (show Held U = 0 from hU) j))

/-- The native optional-frame election supplies smooth row and column
arrays on a genuine open neighborhood. At its center, every marked
sublist of the paid size spans the full frame dual. The operator
identity and the kernel span hold throughout the open set. -/
theorem original_primitive_frame_chart (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds i))
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    {lo hi κ : ℝ} (charts : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    {x : M} (hx : x ∈ (extChartAt I c).source) (w : Fin (n/20) → ℝ) (p : Icc lo hi) :
    let y : MarkChart := (extChartAt I c x,w,p.val)
    ∃ U : Set MarkChart, IsOpen U ∧ y∈U ∧ U ⊆ (extChartAt I c).target ×ˢ univ ∧
      ∃ F : MarkChart → (Fin (2*n-1) → ℝ) →L[ℝ] Coeff n,
      ∃ R : OldLine n → MarkChart → (Fin (2*n-1) → ℝ) →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ F U ∧ (∀ l,ContDiffOn ℝ ∞ (R l) U) ∧
        (∀ l h, ContDiffOn ℝ ∞ (chartPrimitiveCoefficient D raw z sf ds b c l h) U) ∧
        (∀ a∈U, Injective (F a) ∧ (F a).range = (primitiveHeldChart D raw z ds b c m ρ θ d δ C code ε a).ker) ∧
        (∀ a l u, R l a u = ∑ h, F a u h * chartPrimitiveCoefficient D raw z sf ds b c l h a) ∧
        (∀ S : Finset (OldLine n), (31*n+9)/10 ≤ S.card →
          span ℝ (range fun j : S => (R j.val y).toLinearMap) = ⊤) ∧
        (∀ «ω» : Fin (n/20) → ℝ, «ω»≠0 → let S := varyingTorusRows z.oldRows «ω»
          span ℝ (range fun j : S => (R j.val y).toLinearMap) = ⊤) ∧
        (∀ S : Finset (OldLine n), S.card = 7*n/5 →
          2*(n/20)+8 < finrank ℝ (Stress.markedRowSpan (fun i => (R i y).toLinearMap) S)) := by
  intro y
  obtain ⟨U,hU,hy,sub,f,hf',hspan,hR,_,hfull,hvary,_,hsmall⟩ := charts c x hx w p
  refine ⟨U,hU,hy,sub,primitiveFrame (I := I) b c f,frameOptionalRow D raw z sf ds b c f,
    primitiveFrame_smooth b c f hf',hR,fun l h => chartPrimitiveCoefficient_smooth D raw z sf ds b c hf hsf hds sub l h,
    fun a ha => primitiveFrame_held D raw z ds b c m ρ θ d δ C code ε f a (hspan a ha).1 (hspan a ha).2,
    primitiveFrame_optional D raw z sf ds b c f,hfull,hvary,hsmall⟩

#print axioms modelPrimitiveCoordinates_original
#print axioms primitiveFrame_optional
#print axioms primitive_compressed_residual
#print axioms primitive_sphere_energy
#print axioms primitiveHeldChart_original
#print axioms original_primitive_frame_chart

end CriticalEmbedding.Coefficients.NativeStress

