import CriticalEmbedding.Convergence.NativeRegisteredOrderedReturns
import CriticalEmbedding.Feedback.SpatialMenuHistory

/-!
# Exact centers on the installed mixed inverse

The registered owner comparison identifies the logarithmic derivative
with the actual real center covector. Its distance charge vanishes for
every positive spectral fraction. The remaining charges are paid field
by field, at the same determinant and on the same receiver ball.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff NNReal BigOperators
open _root_.CriticalEmbedding.Endpoint Installation Convergence Convergence.Smoothing
  Correction.Phase1 Correction.IntegerCarriers Convergence.RegisteredGridSpectrum
  SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {L S J V M : Type*}
  [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M

/-- An exact carrier center and its original material readings pass to
the purchased rates. This also restricts the positive derivatives to the
order of the particular inverse being called. -/
theorem native_mixed_exact_center
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ V}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    {R T : MixedInverseRates} {C B : MaterialGridKernelCosts}
    {N k : ℕ} {i : L} {label : (ℕ ⊕ ℕ) →₀ ℤ} {center : X} {radius exponent Δ : ℝ}
    (source : MaterialGridCarrierSource (q:=q) site j dual basis R C N i label
      center radius exponent Δ)
    (exactCenter : materialGridCenterCarrier site i label exponent center =
      Complex.ofRealCLM.comp source.nominal)
    (positive : 0 < Δ) (fits : k ≤ N) (paid : R.PaidBy T)
    (angles : C.angles ≤ B.angles) (slope : C.rowSlope ≤ B.rowSlope)
    (hessian : C.hessian ≤ B.hessian) :
    ∃ raised : MaterialGridCarrierSource (q:=q) site j dual basis T B k i label
      center radius exponent Δ,
    raised.nominal = source.nominal ∧ raised.frame = source.frame ∧
      raised.strength = source.strength ∧ raised.domain = source.domain := by
  have anglePrice : (C.angles:ℝ) ≤ B.angles := angles
  have slopePrice : (C.rowSlope:ℝ) ≤ B.rowSlope := slope
  have secondPrice : (C.hessian:ℝ) ≤ B.hessian := hessian
  have phasePrice : (R.phase:ℝ) ≤ T.phase := paid.phase
  have highPrice : (R.phaseJet:ℝ) ≤ T.phaseJet := paid.phaseJet
  have shapePrice : (R.shapeJet:ℝ) ≤ T.shapeJet := paid.shapeJet
  have posPrice : (R.position:ℝ) ≤ T.position := paid.position
  have inversePrice : (R.rightInverse:ℝ) ≤ T.rightInverse := paid.inverse
  have framePrice : (R.frame:ℝ) ≤ T.frame := paid.frame
  have strengthPrice : (R.strength:ℝ) ≤ T.strength := paid.strength
  have rowPrice := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left shapePrice (by norm_num : (0:ℝ) ≤ 2)) (half_pos positive).le
  have phaseJet := mul_le_mul_of_nonneg_right highPrice positive.le
  let old := source.material
  let raised : MaterialGridCarrierSource (q:=q) site j dual basis T B k i label
      center radius exponent Δ :=
    { domain := source.domain
      openDomain := source.openDomain
      readingDomain := source.readingDomain
      frame := source.frame
      strength := source.strength
      referenceBasis := source.referenceBasis
      nominal := source.nominal
      angleBound := source.angleBound.trans anglePrice
      centerCost := by
        rw [exactCenter, dist_self]
        exact mul_nonneg (B.spectralFraction j dual basis T).property.le positive.le
      spectrum := source.spectrum
      fastest := source.fastest
      phaseSmooth := source.phaseSmooth
      phaseFirst := fun z hz l hl ↦ (source.phaseFirst z hz l hl).trans phasePrice
      hessian := fun z hz l hl ↦ (source.hessian z hz l hl).trans secondPrice
      phaseJets := fun a ha ha' z hz l hl ↦
        (source.phaseJets a ha (ha'.trans fits) z hz l hl).trans phaseJet
      rowSlope := fun z hz ↦ (source.rowSlope z hz).trans slopePrice
      material :=
        { smooth := old.smooth
          immersion := old.immersion
          gram := fun z hz u ↦
            (mul_le_mul_of_nonneg_right paid.immersion (sq_nonneg ‖u‖)).trans (old.gram z hz u)
          position := fun a ha z hz ↦ (old.position a (ha.trans fits) z hz).trans posPrice
          rowSmooth := old.rowSmooth
          onto := old.onto
          reading := old.reading
          normal := old.normal
          components := old.components
          rows := fun a ha ha' z hz ↦ (old.rows a ha (ha'.trans fits) z hz).trans rowPrice
          frameSmooth := old.frameSmooth
          strengthSmooth := old.strengthSmooth
          inverse := fun z hz ↦ (old.inverse z hz).trans inversePrice
          frameJets := fun a ha z hz ↦
            ⟨(old.frameJets a (ha.trans fits) z hz).1.trans framePrice,
             (old.frameJets a (ha.trans fits) z hz).2.trans strengthPrice⟩ } }
  exact ⟨raised,rfl,rfl,rfl,rfl⟩

/-- Spend the price of the actual tag at every mixed slot of a specified
spectrum. Both bands and the determinant test use the installed feedback
parameters even when the requested and installed inverse rates differ. -/
theorem native_mixed_readings_on_menu
    {Tag Test Cut : Type*} [Fintype Tag] [Fintype Test] [Fintype Cut] [DecidableEq Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    {r index₀ : ℕ} {book : SpatialGridPriceBook}
    {collar : MaterialPhaseCollar site.atlas site.window}
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
    {minimum : ℕ → ℝ} {rawPrice : ℕ → Pos} {metric : Pos}
    {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    (quoted : MenuReceipt (q:=q) j dual basis site.atlas
      ⟨site.window,site.closed,site.inside⟩ collar orders loss minimum rawPrice metric
      menu required r index₀ book)
    (tag : Tag)
    (origins : L → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    {U W Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U W Z i Cut) :
    let par := samplingAt (q:=q) j dual basis site.atlas
      ⟨site.window,site.closed,site.inside⟩ book r
    let price := menu r (book.quoteHistory r) index₀ tag
    let installed := site.withMaterialPhases phase wave
    let order := quarticFeedbackSourceOrder (samplingGrade r) (nativeGridFeedbackDepth n r) i
    (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
      let cell := mixedGridCell G.labels a
      let l := G.origin cell
      let center := nativeGridCenter (origins l) mesh (index cell)
      let label := mixedGridLabel G.labels a
      Metric.closedBall center (materialGridRadius n mesh) ⊆ site.obs l →
        ∃ x Δ : ℝ, (x = blockExponent r ∨ x = blockExponent r+2*par.β) ∧
          0 < Δ ∧ Δ ≤ 1 ∧ site.amplitude^par.detLoss ≤ (price.determinant i:ℝ)*Δ ∧
          ∃ N : ℕ, order ≤ N ∧
          ∃ source : MaterialGridCarrierSource (q:=q) installed j dual basis
            (price.inverse i) (price.kernel i) N l label center (materialGridRadius n mesh) x Δ,
            materialGridCenterCarrier installed l label x center =
              Complex.ofRealCLM.comp source.nominal) →
    registeredMixedReadings (q:=q) j dual basis site phase wave r (samplingGrade r)
      (book.seed r) (book.inverse r) (book.kernel r) origins mesh index G := by
  intro par price installed order supplied
  obtain ⟨_,_,_,_,_,pay⟩ := quoted
  obtain ⟨_,_,_,_,_,_,_,_,determinant,rates,_⟩ := pay tag
  obtain ⟨inverse,_,angles,slope,hessian⟩ := rates i
  have det : (price.determinant i:ℝ) ≤ ((book.seed r).det i:ℝ) := (determinant i).2.2
  unfold registeredMixedReadings
  intro a mixed l center seen
  obtain ⟨x,Δ,band,positive,unit,reserve,N,high,source,exactCenter⟩ := supplied a mixed seen
  obtain ⟨raised,_⟩ := native_mixed_exact_center source exactCenter positive high inverse
    angles slope hessian
  exact ⟨x,Δ,band,unit,reserve.trans (mul_le_mul_of_nonneg_right det positive.le),⟨raised⟩⟩

#print axioms native_mixed_exact_center
#print axioms native_mixed_readings_on_menu

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
