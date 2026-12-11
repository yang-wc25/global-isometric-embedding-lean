import CriticalEmbedding.SignedPencils.P03.NativeRegisteredHeldFrames

/-! # The native stress coordinates on the material marking charts

The arbitrary finite-dimensional basis used to construct the native
stress model is converted by a single fixed map to the physical unordered
tensor coefficients on each tangent chart. This also identifies the
smooth local frame with the entire original measured kernel. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances


section Actual

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

set_option quotPrecheck false

private local instance nhccTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance nhccTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
private local instance nhccTangentFinDim (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

local instance (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
local instance (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)


variable (b : Basis (Fin n) ℝ E) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

local notation "Marks" => HeldChartMark E (n/20)
local notation "Native" => StressCoordinateModel n
local notation "RawStress" => PencilStressCoordinates n
local notation "Slots" => EuclideanSpace ℝ (Fin (2*n-1))
local notation "HeldRows" => EuclideanSpace ℝ (Fin (D.beforePulse+1))

private theorem native_tangent_chart_mem (center x : M) (hx : x∈(extChartAt I center).source) :
    x∈(trivializationAt E (TangentSpace I) center).baseSet := by
  simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx

def nativeHeldTangentChart (center x : M) (hx : x∈(extChartAt I center).source) :
    TangentSpace I x ≃L[ℝ] E :=
  (trivializationAt E (TangentSpace I) center).continuousLinearEquivAt ℝ x (native_tangent_chart_mem center x hx)

def nativeHeldModelCoordinates (b : Basis (Fin n) ℝ E) : Native ≃L[ℝ] RawStress :=
  (NativeStress.coordinateEquiv b).symm.trans (physicalCoefficientTensorEquiv b).symm.toContinuousLinearEquiv

/-- The two coordinate maps coincide on every tensor at every point in
the material chart. The native finite-rank isomorphism need not carry
the standard coordinates to the symmetric products of the primal basis. -/
theorem native_chart_stress_coordinates_constant (center x : M)
    (hx : x∈(extChartAt I center).source) (w : Native) :
    let t := nativeHeldTangentChart center x hx
    physicalStressCoordinates (b.map t.symm.toLinearEquiv) (stressFiberEquiv I M x)
      (originalStressFrame (I := I) b center x hx w) = nativeHeldModelCoordinates b w := by
  intro t
  let f := originalStressFrame (I := I) b center x hx
  let L := NativeStress.coordinateEquiv b
  let g := stressFiberEquiv I M x
  have hbase := native_tangent_chart_mem center x hx
  have hback (v : TangentSpace I x) : (trivializationAt E (TangentSpace I) center).symmL ℝ x (t v)=v := by
    have hh := (trivializationAt E (TangentSpace I) center).symm_continuousLinearEquivAt_eq' hbase
    calc
      _ = t.symm (t v) := (DFunLike.congr_fun hh (t v)).symm
      _ = v := t.symm_apply_apply _
  have hs (u v : TangentSpace I x) : f.symm (g.symm (symmetricSquareProduct (TangentSpace I x) u v)) =
      L (symmetricSquareProduct E (t u) (t v)) := by
    apply f.injective
    rw [f.apply_symm_apply]
    change _ = originalStressFrame (I := I) b center x hx (L (symmetricSquareProduct E (t u) (t v)))
    rw [originalStressFrame_apply,L.symm_apply_apply,stressBundleCore_trivializationAt_symmL_product center x hbase,
      hback,hback]
  have h := chart_markedStressFrame_eq_model b t g f.symm L hs (ContinuousLinearMap.id ℝ Native)
  exact DFunLike.congr_fun h w

/-- Rank, smoothness, and the exact measured kernel on all points of
each actual chart of the paid slab, for one original coupling interval.
The coefficient conversion is constant on the chart. -/
theorem native_window_same_measured_held_frame (sf : OldLine n → M → ℝ)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi : ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ t, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d t))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ η>0, ∀ ε∈Ioc 0 η, ∀ (center x : M) (hx : x∈(extChartAt I center).source)
      (v : Fin (n/20) → ℝ) (s : Icc lo hi),
      let y : Marks := (extChartAt I center x,v,s.val)
      ∃ U : Set Marks, IsOpen U ∧ y∈U ∧ ∃ J : Marks → Slots →L[ℝ] RawStress, ContDiffOn ℝ ∞ J U ∧
        ∀ (x' : M) (hx' : x'∈(extChartAt I center).source) (v' : Fin (n/20) → ℝ) (s' : Icc lo hi),
          let y' : Marks := (extChartAt I center x',v',s'.val)
          let a : PaidMark n M lo hi := (x',(fun i => (v' i : Real.Angle)),s')
          let t := nativeHeldTangentChart center x' hx'
          let B := nativeMeasuredTable D raw z m ρ θ d ds (lo := lo) (hi := hi) δ C code ε a (b.map t.symm.toLinearEquiv)
            (nativeMeasuredSlotOrder D)
          y'∈U → (J y').range=B.ker ∧ Function.Injective (J y') ∧ Function.Surjective B := by
  obtain ⟨η,hη,he⟩ := NativeExactHeldWindow.kernel_charts b D raw z m ρ θ d ds δ C code
    sf metric lo hi hraw hd win
  refine ⟨η,hη,?_⟩
  intro ε hε center x hx v s y
  obtain ⟨charts,frames⟩ := he ε hε
  obtain ⟨U,hU,hy,_,vectors,hvec,hspan⟩ := frames center x hx v s
  let V := fun z : Marks => measuredVectorFrame (fun i => vectors i z)
  let θ₀ := nativeHeldModelCoordinates b
  let J := fun z : Marks => θ₀.toContinuousLinearMap.comp (V z)
  refine ⟨U,hU,hy,J,contDiffOn_const.clm_comp (measuredVectorFrame_smooth vectors U hvec),?_⟩
  intro x' hx' v' s' y' a t B hU'
  let H := nativeIntegerHeldChart (I := I) b center D raw z m ρ θ d ds δ C code ε y'
  obtain ⟨hvi,hvs⟩ := hspan y' hU'
  obtain ⟨hvr,hvj⟩ := measuredVectorFrame_span_inj (fun i => vectors i y') hvi
  have hsub : (V y').range=H.ker := hvr.trans hvs
  have hker (w : Native) : w∈H.ker ↔ θ₀ w∈B.ker := by
    have hh := native_chart_kernel_iff_measured D raw z b m ρ θ d ds δ C code ε charts center x' hx' v' s'
      (b.map t.symm.toLinearEquiv) (nativeMeasuredSlotOrder D) w
    change w∈H.ker ↔ physicalStressCoordinates (b.map t.symm.toLinearEquiv) (stressFiberEquiv I M x')
      (originalStressFrame (I := I) b center x' hx' w)∈B.ker at hh
    rwa [native_chart_stress_coordinates_constant b center x' hx' w] at hh
  have exactRange : (J y').range=B.ker := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      exact (hker (V y' v)).mp (hsub.le ⟨v,rfl⟩)
    · intro w hw
      have hm : θ₀.symm w∈H.ker := (hker _).mpr (by simpa only [θ₀.apply_symm_apply] using hw)
      obtain ⟨v,hv⟩ := hsub.ge hm
      exact ⟨v,(congrArg θ₀ hv).trans (θ₀.apply_symm_apply w)⟩
  refine ⟨exactRange,θ₀.injective.comp hvj,?_⟩
  have hdim : finrank ℝ H.ker=2*n-1 := by
    rw [← hsub,← (LinearEquiv.ofInjective (V y').toLinearMap hvj).finrank_eq]
    exact finrank_euclideanSpace_fin
  have hKerDim : finrank ℝ B.ker=2*n-1 := by
    rw [← exactRange,← (LinearEquiv.ofInjective (J y').toLinearMap (θ₀.injective.comp hvj)).finrank_eq]
    exact finrank_euclideanSpace_fin
  have hsurH : Function.Surjective H := by
    have hc := charts center x' hx' v' s'
    obtain ⟨U',_,h₀,_,R',_,hR',_,_,_⟩ := hc
    intro w
    exact ⟨R' y' w,DFunLike.congr_fun (hR' y' h₀) w⟩
  have hd₁ := H.toLinearMap.finrank_range_add_finrank_ker
  have hd₂ := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurH,finrank_top,hdim] at hd₁
  rw [hKerDim] at hd₂
  have sourceDim : finrank ℝ Native=finrank ℝ RawStress := θ₀.toLinearEquiv.finrank_eq
  have targetDim : finrank ℝ HeldRows=finrank ℝ (Fin (verticalSlotCount n) → ℝ) := by
    rw [finrank_euclideanSpace_fin,Module.finrank_fin_fun]
    simpa only [Fintype.card_fin] using Fintype.card_congr (nativeMeasuredSlotOrder D).symm
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  omega

end Actual

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_chart_stress_coordinates_constant
#print axioms CriticalEmbedding.SignedPencils.P03.native_window_same_measured_held_frame
