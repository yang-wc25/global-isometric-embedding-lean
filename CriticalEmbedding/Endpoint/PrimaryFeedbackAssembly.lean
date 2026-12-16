import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint
import CriticalEmbedding.Endpoint.PhasePrincipalAssembly
import CriticalEmbedding.Endpoint.UniformSpectralSampling
import CriticalEmbedding.Convergence.PhysicalMixedGridWords
import CriticalEmbedding.Convergence.PhysicalForcingSeedBudget

/-!
# One sampled primary in the physical feedback operation

The finite old and fine phase grid embeds in the fixed countable
integer register of the three mixed solvers. The primary is built from
the two actual mass-weighted positions at the selected sites. Its
homogeneous remainder is read from the physical metric path. At the
second weight, finite phase averaging, quadrature and the continuous
normal solve are three different operations on those same positions.
-/

noncomputable section
open Set Function Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal ENNReal Classical
namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
local notation "Demand" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
private abbrev pfaMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev pfaMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev pfaMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)
private abbrev pfaMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
attribute [local instance 2300] pfaMapNorm pfaMapSeminorm pfaMapSpace pfaMapOpNorm
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxHeartbeats 100000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


/-- Actual old and fine indices in the fixed ambient register. -/
def sampleRegister (N Q : ℕ) : (Fin N ⊕ Fin Q) ↪ (ℕ ⊕ ℕ) :=
  Function.Embedding.sumMap Fin.valEmbedding Fin.valEmbedding

theorem materialIntegerPhase_register {N Q : ℕ} (l : (Fin N ⊕ Fin Q) →₀ ℤ)
    (phase : (ℕ ⊕ ℕ) → X → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (z : X) :
    materialIntegerPhase (l.embDomain (sampleRegister N Q)) phase wave z =
      materialIntegerPhase l (phase ∘ sampleRegister N Q) (wave ∘ sampleRegister N Q) z := by
  unfold materialIntegerPhase
  rw [Finsupp.prod_embDomain] <;> rfl

/-- The local finite root action has exactly the original ambient
carrier at the identity. The finite character never changes the ambient
integer inverse or its early fees. -/
theorem phasePrincipalCarrier_register {N Q : ℕ} (l : (Fin N ⊕ Fin Q) →₀ ℤ)
    (phase : (ℕ ⊕ ℕ) → X → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (z : X) (d : QuarticPhaseGrid (Fin N) (Fin Q)) :
    phasePrincipalCarrier d l (phase ∘ sampleRegister N Q) (wave ∘ sampleRegister N Q) z =
      quarticRootCharacter (phaseExponentEquiv l) d *
        materialIntegerPhase (l.embDomain (sampleRegister N Q)) phase wave z := by
  rw [phasePrincipalCarrier_factor,materialIntegerPhase_register]

/-- The original first variation, differentiated in the ambient map. -/
def primaryMetricSpeed (F U : M → Y) (e : OpenPartialHomeomorph M X) (a b z : X) : ℝ :=
  deriv (fun t : ℝ ↦ quarticPacketComponent e a b (inducedMetric (I:=IM) (fun x ↦ F x+t • U x)) z) 0

theorem primaryMetricSpeed_divided (F U : M → Y) (hF : ContMDiff IM IY ∞ F) (hU : ContMDiff IM IY ∞ U)
    (e : OpenPartialHomeomorph M X) (a b z : X) (σ : ℝ) :
    σ⁻¹*primaryMetricSpeed F U e a b z = quarticPacketComponent e a b (linearStrain (I:=IM) σ F U) z := by
  exact congrArg (fun t : ℝ ↦ σ⁻¹*t) (deriv_actual_metric_path F U hF hU (e.symm z)
    (inverseChartTangent e z a) (inverseChartTangent e z b))

/-- A homogeneous primary has zero principal. Its measured real strain
is precisely the real part of the remodulated transport on the same
two global fields. The imaginary first variation is retained in the
complex mode identity. -/
theorem primaryModeGerm_of_homogeneous_strain (mode : QuarticModeField n M) (F : M → Y)
    (smooth : ContMDiff IM IY ∞ F) (e : OpenPartialHomeomorph M X) (u v z : X) (k : ℕ)
    (σ δ wave fee : ℝ) (hσ : σ ≠ 0) (hw : wave ≠ 0) (carrier : X → ℂ) (unit : ∀ y, carrier y ≠ 0)
    (residual : QuarticComponentJet (fun y ↦ quarticPacketComponent e u v
      (linearStrain (I:=IM) σ F mode.realField) y) z k δ fee) :
    Nonempty (QuarticModeGerm mode F e u v z k σ δ wave fee carrier (fun _ ↦ 0)) := by
  let re := primaryMetricSpeed F mode.realField e u v
  let im := primaryMetricSpeed F mode.imagField e u v
  let pair (y : X) : ℂ := (re y/(σ*wave) : ℝ) + Complex.I*(im y/(σ*wave) : ℝ)
  let transport (y : X) := (carrier y)⁻¹*pair y
  have cancels (y : X) : carrier y*transport y = pair y := by
    dsimp only [transport]
    rw [←mul_assoc,mul_inv_cancel₀ (unit y),one_mul]
  have actual : (fun y ↦ wave*(carrier y*transport y).re) =
      fun y ↦ quarticPacketComponent e u v (linearStrain (I:=IM) σ F mode.realField) y := by
    funext y
    rw [cancels,←primaryMetricSpeed_divided F mode.realField smooth mode.realSmooth]
    change wave*(((re y/(σ*wave):ℝ):ℂ)+Complex.I*((im y/(σ*wave):ℝ):ℂ)).re = σ⁻¹*re y
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
      zero_mul,one_mul,sub_zero,add_zero]
    field_simp [hσ,hw] <;> ring
  refine ⟨⟨transport,actual.symm ▸ residual,fun y _ ↦ unit y,?_⟩⟩
  intro y _
  change (carrier y)⁻¹*((re y:ℂ)+Complex.I*(im y:ℂ)) =
    (σ:ℂ)*(0+(wave:ℂ)*((carrier y)⁻¹*(((re y/(σ*wave):ℝ):ℂ)+Complex.I*((im y/(σ*wave):ℝ):ℂ))))
  have hσ' : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ
  have hw' : (wave:ℂ) ≠ 0 := by exact_mod_cast hw
  push_cast
  field_simp [unit y,hσ',hw'] <;> ring

private theorem primary_zero_native (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (δ : ℝ) :
    NativePacketBound e z m δ (0 : M → Y) 0 := by
  refine ⟨by simp,?_⟩
  intro j _
  change δ^j*‖iteratedFDerivWithin ℝ (j+1) (fun _ : X ↦ (0:Y)) e.target z‖ ≤ 0
  simp [iteratedFDerivWithin_const_of_ne (by omega : j+1 ≠ 0)]

private theorem primary_zero_strain (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (σ : ℝ) :
    linearStrain (I:=IM) σ F (0 : M → Y) = 0 := by
  funext x
  ext u v
  change σ⁻¹*metricCrossTerm (I:=IM) F (fun _ : M ↦ (0 : Y)) x u v = 0
  rw [←deriv_actual_metric_path F _ smooth contMDiff_const]
  simp

private theorem primary_zero_jet (z : X) (k : ℕ) (δ : ℝ) :
    Nonempty (QuarticComponentJet (fun _ : X ↦ (0:ℝ)) z k δ 0) := by
  refine ⟨⟨univ,isOpen_univ,mem_univ _,contDiffWithinAt_const,?_⟩⟩
  cases k with
  | zero => simp [norm_iteratedFDerivWithin_zero]
  | succ j => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

/-- Build the stage-zero component ledger on a given physical weight.
The selected positions, labels, and wavelengths are exactly those of
that weight. Only the principal term is zero: the two true physical
quadratures still enter the transported mode. -/
def PrimaryFeedbackComponents.of_homogeneous_bounds
    (site : Site) (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (m : ℕ) (K fee : ℝ)
    (zero : U.weight.mean = 0)
    (value : «ι» → X → Fin U.weight.count → ℝ)
    (error : «ι» → X → ℕ → Fin U.weight.count → ℝ)
    (wave : ∀ a, U.weight.wavelength a ≠ 0)
    (native : ∀ b z, z ∈ site.obs b → ∀ a,
      NativePacketBound (site.chart b) z (m+2) site.δ (U.weight.realField a) (value b z a))
    (strain : ∀ b z, z ∈ site.obs b → ∀ a k, k ≤ m → ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart b) u v
        (linearStrain (I:=IM) site.σ site.reference (U.weight.realField a)) y)
        z k site.δ (error b z k a*(‖u‖*‖v‖))))
    (move : ∀ b z, z ∈ site.obs b → |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a, value b z a) ≤
      K*(site.amplitude^(((0:ℝ)+1)/2-1/40)*site.δ^(-3*(0:ℝ)/2)))
    (compare : ∀ b z, z ∈ site.obs b → ∀ k ≤ m, |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a, error b z k a) ≤
      fee*site.amplitude^(2+1/8:ℝ)) :
    PrimaryFeedbackComponents site m K fee := by
  let mode (i : Fin U.weight.count) : QuarticModeField n M :=
    ⟨U.weight.realField i,U.weight.imagField i,U.weight.realSmooth i⟩
  let mean : QuarticMeanField n M := ⟨U.weight.mean,U.weight.meanSmooth⟩
  let D : QuarticComponentData n «ι» U.weight.count :=
    { wavelength := U.weight.wavelength,
      carrier := fun b a ↦ materialIntegerPhase (U.label a) (site.phase b) (site.wavelength b),
      principal := fun _ _ _ _ _ ↦ 0, meanValue := fun _ _ ↦ 0, packetValue := value,
      meanError := fun _ _ _ ↦ 0, packetError := error }
  have hMean : mean.field = 0 := zero
  refine ⟨U.weight.count,D,mean,mode,U.label,?_,?_,?_,?_⟩
  · intro b z hz
    refine ⟨?_,?_⟩
    · change NativePacketBound (site.chart b) z (m+2) site.δ mean.field 0
      rw [hMean]
      exact primary_zero_native _ _ _ _
    · intro k hk u v
      have eq : (fun y ↦ quarticPacketComponent (site.chart b) u v (0:TensorSection (I:=IM) (M:=M)) y -
          quarticPacketComponent (site.chart b) u v (linearStrain (I:=IM) site.σ site.reference mean.field) y -
          ∑ a, (D.carrier b a y*D.principal b a u v y).re) = fun _ : X ↦ (0:ℝ) := by
        rw [hMean]
        funext y
        simp [D,primary_zero_strain site.reference site.smooth site.σ,quarticPacketComponent,chartBilinCoefficient]
      rw [eq]
      simpa only [D,zero_mul] using primary_zero_jet z k site.δ
  · intro a b z hz
    refine ⟨native b z hz a,?_⟩
    intro k hk u v
    exact primaryModeGerm_of_homogeneous_strain (mode a) site.reference site.smooth
      (site.chart b) u v z k site.σ site.δ (U.weight.wavelength a) _
      (mul_ne_zero site.scale.property.ne' site.slope_ne) (wave a) (D.carrier b a)
      (fun y ↦ norm_ne_zero_iff.mp (by
        rw [show ‖D.carrier b a y‖ = 1 from materialIntegerPhase_unit _ _ _ _]
        norm_num))
      (strain b z hz a k hk u v).some
  · intro b z hz
    simpa only [D,zero_add] using move b z hz
  · intro b z hz k hk
    simpa only [D,zero_add] using compare b z hz k hk

@[simp] theorem PrimaryFeedbackComponents.of_homogeneous_bounds_selected
    (site : Site) (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (m : ℕ) (K fee : ℝ)
    (zero value error wave native strain move compare) :
    (PrimaryFeedbackComponents.of_homogeneous_bounds site U m K fee zero value error wave
      native strain move compare).selected = U := by
  rcases U with ⟨⟨N,P,F,G,sm,reg,w⟩,label⟩
  rfl

section Samples
variable {Θ Γ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [PseudoMetricSpace Γ] [CompactSpace Γ] {rad : ℝ}
variable (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
  (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)

theorem sample_positions_zero_mass (i : Fin cells.count) (empty : law (cells.cell i) = 0) :
    (cells.positions law pick G).realPosition i = 0 ∧ (cells.positions law pick G).imagPosition i = 0 := by
  have h : cells.weight law i = 0 := by simp [MeanSamplingCells.weight,measureReal_def,empty]
  simp [MeanSamplingCells.positions,GlobalSamplingPrimary.reweight,h]

/-- All native jets belong to the literal square-root-of-cell-mass
fields. The only analytic error charged to a primary mode is its
original normalized linear strain; its real and imaginary positions
are both available to subsequent mixed sources. -/
structure SampledPrimaryCosts (site : Site) (m d : ℕ) (K fee : ℝ) where
  value : «ι» → X → Fin cells.count → ℝ
  error : «ι» → X → ℕ → Fin cells.count → ℝ
  wave_ne : ∀ a, wave a ≠ 0
  native : ∀ b z, z ∈ site.obs b → ∀ a,
    NativePacketBound (site.chart b) z (quarticFeedbackOrder m d) site.δ
      ((cells.positions law pick G).realPosition a) (value b z a) ∧
    NativePacketBound (site.chart b) z (quarticFeedbackOrder m d) site.δ
      ((cells.positions law pick G).imagPosition a) (value b z a)
  homogeneous : ∀ b z, z ∈ site.obs b → ∀ a k, k ≤ m → ∀ u v : X,
    Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart b) u v
      (linearStrain (I:=IM) site.σ site.reference ((cells.positions law pick G).realPosition a)) y)
      z k site.δ (error b z k a*(‖u‖*‖v‖)))
  movement : ∀ b z, z ∈ site.obs b → |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a, value b z a) ≤
    K*(site.amplitude^(((0:ℝ)+1)/2-1/40)*site.δ^(-3*(0:ℝ)/2))
  comparison : ∀ b z, z ∈ site.obs b → ∀ k ≤ m, |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a, error b z k a) ≤
    fee*site.amplitude^(2+1/8:ℝ)

def sampledPrimaryLabel {N : ℕ} (j : Fin N) : (ℕ ⊕ ℕ) →₀ ℤ := Finsupp.single (.inl j.val) 1

/-- Construct the primary used by the finite continuation without an
external mean solver. Its global mean is zero and its wavelengths and
positions remain those of this sample. -/
def SampledPrimaryCosts.components {site : Site} {m d : ℕ} {K fee : ℝ}
    (cost : SampledPrimaryCosts cells law pick G wave site m d K fee) : PrimaryFeedbackComponents site m K fee := by
  let W := cells.positions law pick G
  let mode (i : Fin cells.count) : QuarticModeField n M :=
    ⟨W.realPosition i,W.imagPosition i,W.realSmooth i⟩
  let zeroMean : QuarticMeanField n M := ⟨0,contMDiff_const⟩
  let «D» : QuarticComponentData n «ι» cells.count :=
    { wavelength := wave, carrier := fun b a ↦ materialIntegerPhase (sampledPrimaryLabel a) (site.phase b) (site.wavelength b),
      principal := fun _ _ _ _ _ ↦ 0, meanValue := fun _ _ ↦ 0, packetValue := cost.value,
      meanError := fun _ _ _ ↦ 0, packetError := cost.error }
  have grades : m+2 ≤ quarticFeedbackOrder m d := by unfold quarticFeedbackOrder; omega
  refine ⟨cells.count,«D»,zeroMean,mode,sampledPrimaryLabel,?_,?_,?_,?_⟩
  · intro b z hz
    refine ⟨primary_zero_native _ _ _ _,?_⟩
    intro k hk u v
    have eq : (fun y ↦ quarticPacketComponent (site.chart b) u v (0:TensorSection (I:=IM) (M:=M)) y -
        quarticPacketComponent (site.chart b) u v (linearStrain (I:=IM) site.σ site.reference zeroMean.field) y -
        ∑ a, («D».carrier b a y*«D».principal b a u v y).re) = fun _ : X ↦ (0:ℝ) := by
      funext y
      simp [zeroMean,«D»,primary_zero_strain site.reference site.smooth site.σ,quarticPacketComponent,chartBilinCoefficient]
    rw [eq]
    simpa only [«D»,zero_mul] using primary_zero_jet z k site.δ
  · intro a b z hz
    refine ⟨(cost.native b z hz a).1.lower_order grades,?_⟩
    intro k hk u v
    exact primaryModeGerm_of_homogeneous_strain (mode a) site.reference site.smooth (site.chart b) u v z k
      site.σ site.δ (wave a) _ (mul_ne_zero site.scale.property.ne' site.slope_ne) (cost.wave_ne a) («D».carrier b a)
      (fun y ↦ norm_ne_zero_iff.mp (by rw [show ‖«D».carrier b a y‖ = 1 from materialIntegerPhase_unit _ _ _ _]; norm_num))
      (cost.homogeneous b z hz a k hk u v).some
  · intro b z hz
    simpa only [«D»,zero_add] using cost.movement b z hz
  · intro b z hz k hk
    simpa only [«D»,zero_add] using cost.comparison b z hz k hk

@[simp] theorem SampledPrimaryCosts.selected_weight {site : Site} {m d : ℕ} {K fee : ℝ}
    (cost : SampledPrimaryCosts cells law pick G wave site m d K fee) :
    (cost.components cells law pick G wave).selected.weight = cells.weightField law pick G wave := rfl

def SampledPrimaryCosts.native_rows {site : Site} {m d : ℕ} {K fee : ℝ}
    (cost : SampledPrimaryCosts cells law pick G wave site m d K fee) :
    (cost.components cells law pick G wave).selected.Native site.chart site.obs (quarticFeedbackOrder m d) site.δ where
  meanPrice := fun _ _ ↦ 0
  wordPrice := cost.value
  mean := fun b z _ ↦ primary_zero_native _ _ _ _
  both := cost.native

/-- The support and counting data are actual geometric inputs. The old
singleton label is forced by the sample index, including at zero mass. -/
def SampledPrimaryCosts.cover {site : Site} {m d : ℕ} {K fee : ℝ}
    (cost : SampledPrimaryCosts cells law pick G wave site m d K fee)
    (source : Fin cells.count → «ι») (body : Fin cells.count → Set X)
    (closed : ∀ i, IsClosed ((site.chart (source i)).symm '' body i))
    (realBody : ∀ i, tsupport ((cells.positions law pick G).realPosition i) ⊆ (site.chart (source i)).symm '' body i)
    (imagBody : ∀ i, tsupport ((cells.positions law pick G).imagPosition i) ⊆ (site.chart (source i)).symm '' body i)
    (countRate loss : ℝ≥0) (many : ∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart source body b z).card:ℝ) ≤ countRate*site.amplitude^(-(loss:ℝ))) :
    MixedPrimaryCover site (cost.components cells law pick G wave).selected where
  source := source
  body := body
  primary := fun i ↦ .inl i.val
  closed := closed
  realBody := realBody
  imagBody := imagBody
  label := fun _ ↦ Or.inl rfl
  countRate := countRate
  loss := loss
  count := many

end Samples

section Spectral

variable {P E I Θ Γ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [PseudoMetricSpace Γ] [CompactSpace Γ] {m : ℕ}

/-- The quadrature is for the actual global Hermitian fields, with both
tangent slots. The representatives are those that passed all spectral
tests under the same pushforward law. -/
theorem exists_haar_feedback_primary_sample (haar : Measure E) [haar.IsAddHaarMeasure]
    (R : I → P × E → ℝ) (base : P) (center : E) (dir : I → E) (U : I → Set (P × E))
    (openU : ∀ i, IsOpen (U i)) (inside : ∀ i, (base,center) ∈ U i)
    (regular : ∀ i, ContDiffAt ℝ 1 (R i) (base,center))
    (transverse : ∀ i, 0 < fderiv ℝ (R i) (base,center) (0,dir i)) {K₀ : Set E} (compact : IsCompact K₀) :
    ∃ (Op : Set P) (W : Set E) (a₀ : ℝ), IsOpen Op ∧ base ∈ Op ∧ IsOpen W ∧ center ∈ W ∧ 0 < a₀ ∧
    ∀ K : Set E, MeasurableSet K → K ⊆ K₀ → ∀ (w : E → ℝ≥0∞) («D» : ℝ≥0),
      (w ≤ᵐ[haar.restrict K] fun _ ↦ («D»:ℝ≥0∞)) →
    ∀ (law : Measure Θ) [IsFiniteMeasure law] (source : Θ → E), Measurable source →
      law.map source = (haar.restrict K).withDensity w →
    ∀ (A : GlobalPrimaryObservations Γ «ι» Θ n M m) (δ tol : ℝ), 0 ≤ δ → 0 < tol →
    ∃ rad > 0, ∃ cells : MeanSamplingCells Θ rad, ∀ material ∈ Op, ∀ c ∈ W, ∀ a : ℝ, 0 < a → a ≤ a₀ →
      (∀ i, MapsTo (fun x : E ↦ (material,c+a • x)) K₀ (U i)) ∧
      ∃ ε > 0, ε ≤ 1 ∧ ∃ pick : Fin cells.count → Θ,
        (∀ j, dist (pick j) (cells.origin j) < rad) ∧
        (∀ j, law (cells.cell j) ≠ 0 → pick j ∈ cells.cell j ∧
          ∀ i, SpectralSeparated (R i (material,c+a • source (pick j))) ε) ∧
        (∀ j, law (cells.cell j) = 0 → pick j = cells.origin j) ∧
        ∀ p b, ∀ z ∈ A.window b, ∀ k ≤ m, ∀ u v : X, Nonempty
          (QuarticComponentJet (fun y ↦ A.finiteDiagonal cells law pick p b y u v-A.continuum law p b y u v)
            z k δ (tol*(‖u‖*‖v‖))) := by
  obtain ⟨Op,W,a₀,op,atP,ow,atC,h₀,windows⟩ :=
    exists_uniform_haar_spectral_mean_sample (Θ:=Θ) (Γ:=Γ) («ι»:=«ι») («X»:=X) (B:=ChartForm X) (order:=m)
      haar R base center dir U openU inside regular transverse compact
  refine ⟨Op,W,a₀,op,atP,ow,atC,h₀,?_⟩
  intro K measurable subset weight «D» bounded law inst source meas pushed A δ tol hδ htol
  obtain ⟨rad,hr,cells,serve⟩ := windows K measurable subset weight «D» bounded law source meas pushed A.family δ tol hδ htol
  refine ⟨rad,hr,cells,?_⟩
  intro material inO c inW a ha small
  obtain ⟨defined,ε,he,hε,pick,close,spectral,zero,raw⟩ := serve material inO c inW a ha small
  refine ⟨defined,ε,he,hε,pick,close,spectral,zero,?_⟩
  intro p b z hz k hk u v
  rw [A.finiteDiagonal_eq]
  let ob := A.family.atInput p b
  have reg := ((cells.sampled_regular law pick ob).of_le (show (k:ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).sub
    ((ob.mean_regular law).of_le (by exact_mod_cast hk))
  exact quadrature_bilinear_jet ob.openDomain (A.inside b hz) (reg z (A.inside b hz)) hδ
    (raw p b z hz k hk) u v

end Spectral

section Second

variable {Θ Γ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [PseudoMetricSpace Γ] [CompactSpace Γ] {r : ℝ} {m Q count : ℕ}
variable (cells : MeanSamplingCells Θ r) (law : Measure Θ) [IsFiniteMeasure law]
  (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
local notation "Row" => (Fin cells.count ⊕ Fin Q) →₀ ℤ

/-- Each nonzero word is justified at its own source chart and active
patch. Its observation on a different chart requires no support test on
the latter chart. -/
def FromSampledSecondRow (label : Row) : Prop :=
  ∃ (e : OpenPartialHomeomorph M X) (φ : (Fin cells.count ⊕ Fin Q) → X → ℝ)
    («λ₀» : (Fin cells.count ⊕ Fin Q) → ℝ) (dom : Set X) (sites : Finset (Fin cells.count ⊕ Fin Q)) (budget : ℕ),
    label ∈ sampledSecondSites cells law pick G wave φ «λ₀» e dom sites budget

theorem FromSampledSecondRow.degree {label : Row}
    (chosen : FromSampledSecondRow cells law pick G wave label) :
    label ≠ 0 ∧ PhaseDegree (phaseExponentEquiv label) 2 := by
  obtain ⟨e,φ,«λ₀»,dom,sites,budget,hit⟩ := chosen
  let W := cells.weightField law pick G wave
  let T : WeightCarrierTable W := WeightCarrierTable.integer W
    (fun i ↦ Finsupp.single (Sum.inl i : Fin cells.count ⊕ Fin Q) (1 : ℤ)) φ «λ₀»
  let P : PhysicalPhaseLabels (Fin cells.count) (Fin Q) W 1 := cells.oldPhaseLabels (J:=Fin Q) law pick G wave
  let K : LiftedWeightCarriers T ((Fin cells.count ⊕ Fin Q) →₀ ℤ) :=
    sampledIntegerLift cells law pick G wave φ «λ₀»
  have same : K.oldFine.label = P.label := sampledIntegerLift_labels cells law pick G wave φ «λ₀»
  have htab (t : X × X × X) (_ : t ∈ {t : X × X × X | t.1 ∈ dom}) :
      PhaseTableOn 2 (sampledSecondTable cells law pick G wave φ «λ₀» e t) := by
    change PhaseTableOn 2 (-(physicalGramCoefficients K K e t.1 t.2.1 t.2.2))
    exact (physicalGram_phaseTable (O := Fin cells.count) (J := Fin Q) (n := n) (M := M)
      (A := W) (B := W) (T := T) (U := T) (a := 1) (b := 1)
      P P K K same same e t.1 t.2.1 t.2.2).neg
  have hit' : label ∈ @integerPatchActive (Fin cells.count ⊕ Fin Q)
      (@instDecidableEqSum (Fin cells.count) (Fin Q)
        (fun a b : Fin cells.count ↦ Classical.propDecidable (a = b))
        (fun a b : Fin Q ↦ Classical.propDecidable (a = b)))
      (X × X × X) sites budget {t : X × X × X | t.1 ∈ dom}
      (sampledSecondTable cells law pick G wave φ «λ₀» e) := by
    refine Eq.mp (congrArg
      (fun d : DecidableEq (Fin cells.count ⊕ Fin Q) ↦
        label ∈ @integerPatchActive (Fin cells.count ⊕ Fin Q) d (X × X × X)
          sites budget {t : X × X × X | t.1 ∈ dom}
          (sampledSecondTable cells law pick G wave φ «λ₀» e))
      (Subsingleton.elim
        (@instDecidableEqSum (Fin cells.count) (Fin Q) (instDecidableEqFin cells.count)
          (fun a b : Fin Q ↦ Classical.propDecidable (a = b)))
        (@instDecidableEqSum (Fin cells.count) (Fin Q)
          (fun a b : Fin cells.count ↦ Classical.propDecidable (a = b))
          (fun a b : Fin Q ↦ Classical.propDecidable (a = b))))) ?_
    simpa only [sampledSecondSites] using hit
  exact PhaseTableOn.selected (O := Fin cells.count) (J := Fin Q) htab hit'

/-- The observation includes the actual chosen carrier and principal,
even when the solving and observing charts differ. The finite root
action is the scalar character of that same registered word. -/
def sampledMixedRootRow (T : Demand) (e : OpenPartialHomeomorph M X) («D» : QuarticComponentData n «ι» count)
    (label : Fin count → Row) (b : «ι») (u v y : X) (d : QuarticPhaseGrid (Fin cells.count) (Fin Q)) : ℝ :=
  quarticPacketComponent e u v (quarticSecondForcing T ((cells.oldPhaseLabels law pick G wave).rephase d)) y -
    ∑ a, (quarticRootCharacter (phaseExponentEquiv (label a)) d * («D».carrier b a y*«D».principal b a u v y)).re

theorem sampledMixedRootRow_identity (T : Demand) (e : OpenPartialHomeomorph M X) («D» : QuarticComponentData n «ι» count)
    (label : Fin count → Row) (b : «ι») (u v y : X) :
    sampledMixedRootRow cells law pick G wave T e «D» label b u v y 0 =
      quarticPacketComponent e u v (quarticSecondForcing T (cells.weightField law pick G wave)) y -
        ∑ a, («D».carrier b a y*«D».principal b a u v y).re := by
  simp [sampledMixedRootRow,PhysicalPhaseLabels.rephase_zero]

theorem sampledMixedRootRow_average (T : Demand) (e : OpenPartialHomeomorph M X) («D» : QuarticComponentData n «ι» count)
    (label : Fin count → Row) (chosen : ∀ a, FromSampledSecondRow cells law pick G wave (label a))
    (b : «ι») (u v y : X) :
    quarticPhaseAverage (Fin cells.count) (Fin Q) (sampledMixedRootRow cells law pick G wave T e «D» label b u v y) =
      quarticPacketComponent e u v T.val y - ∑ j, (cells.positions law pick G).chartMean e j y u v := by
  let P := cells.oldPhaseLabels (J:=Fin Q) law pick G wave
  let term (a : Fin count) (d : QuarticPhaseGrid (Fin cells.count) (Fin Q)) :=
    (quarticRootCharacter (phaseExponentEquiv (label a)) d*(«D».carrier b a y*«D».principal b a u v y)).re
  have all : sampledMixedRootRow cells law pick G wave T e «D» label b u v y =
      ((fun _ ↦ quarticPacketComponent e u v T.val y)-
       (fun d ↦ quarticPacketComponent e u v (inducedMetric (I:=IM) (P.rephase d).field) y)) -
       ∑ a, term a := by
    funext d
    simp only [sampledMixedRootRow,Pi.sub_apply,Finset.sum_apply,term,quarticSecondForcing]
    all_goals rfl
  rw [all,map_sub,map_sub,map_sum,quarticPhaseAverage_const,selected_primary_phase_diagonal]
  have vanish (a : Fin count) :
      quarticPhaseAverage (Fin cells.count) (Fin Q) (term a) = 0 := by
    obtain ⟨nonzero,degree⟩ := (chosen a).degree cells law pick G wave
    have nz : phaseExponentEquiv (label a) ≠ 0 := by simpa using nonzero
    exact (quarticPhaseAverage_character (degree.mono (by decide : 2 ≤ 4)) _).trans (if_neg nz)
  simp [vanish]

/-- The uncovered signed row is the full evaluated two-slot Gram minus
the diagonal and the chosen principals, with the signs of the physical
second forcing. Membership of each purchased label in an active patch
does not assert completeness of that purchase. -/
theorem sampled_second_signed_remainder (target : Demand) (e : OpenPartialHomeomorph M X)
    («D» : QuarticComponentData n «ι» count) (label : Fin count → Row)
    (chosen : ∀ a, FromSampledSecondRow cells law pick G wave (label a))
    (old : (Fin cells.count ⊕ Fin Q) → X → ℝ) (wavelength : (Fin cells.count ⊕ Fin Q) → ℝ)
    (b : «ι») (u v : X) :
    let phase := sampledMixedRootRow cells law pick G wave target e «D» label b u v
    let lift := sampledIntegerLift cells law pick G wave old wavelength
    (fun y ↦ phase y 0-quarticPhaseAverage (Fin cells.count) (Fin Q) (phase y)) =
      fun y ↦ (∑ a, (cells.positions law pick G).chartMean e a y u v) -
        trigRealize (lift.angle y) (physicalGramCoefficients lift lift e y u v) -
        ∑ a, («D».carrier b a y*«D».principal b a u v y).re := by
  intro phase lift
  funext y
  have expanded := (quartic_forcing_realized_coefficients target lift lift lift e y u v rfl rfl).1
  change sampledMixedRootRow cells law pick G wave target e «D» label b u v y 0 - _ = _
  rw [sampledMixedRootRow_identity,sampledMixedRootRow_average cells law pick G wave target e «D» label chosen,
    expanded]
  ring

/-- Exact local coverage of the signed source by all the chosen pure
and mixed principals suffices to set the oscillation fee to zero. An
incomplete cover can instead supply the measured jet of the previous
theorem's remainder. -/
theorem sampled_second_jet_of_complete_signed_cover (target : Demand) (e : OpenPartialHomeomorph M X)
    («D» : QuarticComponentData n «ι» count) (label : Fin count → Row)
    (chosen : ∀ a, FromSampledSecondRow cells law pick G wave (label a))
    (old : (Fin cells.count ⊕ Fin Q) → X → ℝ) (wavelength : (Fin cells.count ⊕ Fin Q) → ℝ)
    (b : «ι») (u v z : X) (k : ℕ) (δ : ℝ) (hd : 0 ≤ δ) (O : Set X) (ho : IsOpen O) (hz : z ∈ O)
    (covers : ∀ y ∈ O, let lift := sampledIntegerLift cells law pick G wave old wavelength
      (∑ a, («D».carrier b a y*«D».principal b a u v y).re) =
        (∑ a, (cells.positions law pick G).chartMean e a y u v) -
        trigRealize (lift.angle y) (physicalGramCoefficients lift lift e y u v)) :
    let phase := sampledMixedRootRow cells law pick G wave target e «D» label b u v
    Nonempty (QuarticComponentJet (fun y ↦ phase y 0-quarticPhaseAverage (Fin cells.count) (Fin Q) (phase y)) z k δ 0) := by
  intro phase
  rw [sampled_second_signed_remainder cells law pick G wave target e «D» label chosen old wavelength b u v]
  let lift := sampledIntegerLift cells law pick G wave old wavelength
  let rest := fun y ↦ (∑ a, (cells.positions law pick G).chartMean e a y u v) -
    trigRealize (lift.angle y) (physicalGramCoefficients lift lift e y u v) -
    ∑ a, («D».carrier b a y*«D».principal b a u v y).re
  have zero : EqOn rest (fun _ : X ↦ (0:ℝ)) O := by
    intro y hy
    change _-∑ a, («D».carrier b a y*«D».principal b a u v y).re = 0
    rw [covers y hy,sub_self]
  obtain ⟨paid⟩ := primary_zero_jet z k δ
  refine ⟨⟨O,ho,hz,contDiffWithinAt_const.congr_of_mem (fun _ hy ↦ zero hy) hz,?_⟩⟩
  rw [zero.iteratedFDerivWithin k hz]
  exact paid.restrict_bound ho hz

section Registered
variable {H F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [T2Space M] {q : ℕ}
local notation "Word" => MixedIntegerWord (ℕ ⊕ ℕ) «ι» H F' n q

/-- Each scalar character in the root test acts on the actual returned
principal of the globally named word. Outside the solving overlap the
observed principal vanishes. No sign or Jacobian is changed by embedding
the finite leaf labels in the fixed infinite register. -/
theorem registered_observed_mixed_principal (W : Fin count → Word) (label : Fin count → Row)
    (name : ∀ a, (W a).label = (label a).embDomain (sampleRegister cells.count Q))
    (j : H ≃ₗ[ℝ] SymmetricSquare X) (chart : «ι» → OpenPartialHomeomorph M X) (L m : ℕ)
    (μ h C K T δ : ℝ) (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ)
    (b : «ι») (a : Fin count) (u v z : X) (d : QuarticPhaseGrid (Fin cells.count) (Fin Q)) :
    let «D» := mixedComponentData W j chart L m μ h C K T δ value error
    observedIntegerCarrier (chart (W a).source) (chart b) (W a).domain
      (phasePrincipalCarrier d (label a) ((W a).phase ∘ sampleRegister cells.count Q)
        ((W a).wavelength ∘ sampleRegister cells.count Q)) z * «D».principal b a u v z =
      quarticRootCharacter (phaseExponentEquiv (label a)) d*(«D».carrier b a z*«D».principal b a u v z) := by
  intro «D»
  have same : materialIntegerPhase (label a) ((W a).phase ∘ sampleRegister cells.count Q)
      ((W a).wavelength ∘ sampleRegister cells.count Q) = (W a).carrier := by
    funext y
    change _ = materialIntegerPhase (W a).label (W a).phase (W a).wavelength y
    rw [name a,materialIntegerPhase_register]
  have trueRow := observed_phase_principal (label a) d (chart (W a).source) (chart b) (W a).domain
    ((W a).phase ∘ sampleRegister cells.count Q) ((W a).wavelength ∘ sampleRegister cells.count Q)
    (integerReturnPrincipal j (W a).forcing) u v z
  rw [same] at trueRow
  exact trueRow

end Registered

private theorem subtract_primary_jets {f g : X → ℝ} {z : X} {k : ℕ} {δ a b : ℝ}
    (hδ : 0 ≤ δ) (p : QuarticComponentJet f z k δ a) (q : QuarticComponentJet g z k δ b) :
    Nonempty (QuarticComponentJet (f-g) z k δ (a+b)) := by
  let O := p.window ∩ q.window
  have ho : IsOpen O := p.isOpen.inter q.isOpen
  have hz : z ∈ O := ⟨p.mem,q.mem⟩
  have pf := p.reg.mono (show O ⊆ p.window from inter_subset_left)
  have qf := q.reg.mono (show O ⊆ q.window from inter_subset_right)
  refine ⟨⟨O,ho,hz,pf.sub qf,?_⟩⟩
  rw [iteratedFDerivWithin_sub_apply pf qf ho.uniqueDiffOn hz]
  calc
    _ ≤ δ^k*(_+_) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hδ k)
    _ ≤ a+b := by rw [mul_add]; exact add_le_add (p.restrict_bound ho hz) (q.restrict_bound ho hz)

/-- The observation family is read on the same native atlas as the
physical operation. Its windows may contain the observation windows
of the current state. -/
theorem sampled_second_fourier_book (A : GlobalPrimaryObservations Γ «ι» Θ n M m) (p : Γ) (site : Site)
    (charts : A.chart = site.chart) (windows : ∀ b, site.obs b ⊆ A.window b)
    («D» : QuarticComponentData n «ι» count) (label : Fin count → Row)
    (elected : ∀ a, FromSampledSecondRow cells law pick (A.primary p) wave (label a))
    (tol : ℝ) (sampled : ∀ b, ∀ z ∈ A.window b, ∀ k ≤ m, ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦ A.finiteDiagonal cells law pick p b y u v-A.continuum law p b y u v)
        z k site.δ (tol*(‖u‖*‖v‖))))
    {α : Type*} (I : Finset α) (fields : α → QuarticMeanField n M)
    (source : ∀ b, ∀ z ∈ site.obs b, ∀ k ≤ m, ∀ u v : X,
      let phase := sampledMixedRootRow cells law pick (A.primary p) wave site.demand (site.chart b) «D» label b u v
      ∃ (O : Set X) (read : α → X → X → X → ℝ) (osc normal : ℝ),
        IsOpen O ∧ z ∈ O ∧ (∀ i ∈ I, NormalMeanReading site.G (site.chart b) site.slope (fields i) O (read i)) ∧
        (osc+tol*(‖u‖*‖v‖))+normal ≤ «D».meanError b z k*(‖u‖*‖v‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ phase y 0-quarticPhaseAverage (Fin cells.count) (Fin Q) (phase y))
          z k site.δ osc) ∧
        Nonempty (QuarticComponentJet (fun y ↦ continuumForcing A law p site.demand b u v y-∑ i ∈ I, read i u v y)
          z k site.δ normal)) :
    let W := cells.weightField law pick (A.primary p) wave
    let carrier := fun b ↦ WeightCarrierTable.integer W sampledPrimaryLabel (site.phase b) (site.wavelength b)
    FourierMeanErrorBounds (.second site.demand W carrier) «D» site.chart site.obs site.G site.slope site.δ m I fields := by
  intro W carrier b z hz k hk u v
  let phase := sampledMixedRootRow cells law pick (A.primary p) wave site.demand (site.chart b) «D» label b u v
  let T : SelectedMeanForcing n M «ι» := .second site.demand W carrier
  let sampling := fun y ↦ A.finiteDiagonal cells law pick p b y u v-A.continuum law p b y u v
  let osc := fun y ↦ phase y 0-quarticPhaseAverage (Fin cells.count) (Fin Q) (phase y)
  have same := congrFun charts b
  have split : (fun y ↦ T.observed b (site.chart b) y u v -
      (∑ a, («D».carrier b a y*«D».principal b a u v y).re)-continuumForcing A law p site.demand b u v y) =
      osc-sampling := by
    funext y
    have atRoot := sampledMixedRootRow_identity cells law pick (A.primary p) wave site.demand (site.chart b) «D» label b u v y
    have neutral := sampledMixedRootRow_average cells law pick (A.primary p) wave site.demand (site.chart b) «D» label
      elected b u v y
    change T.observed b (site.chart b) y u v-_ - _ = (phase y 0-_)-sampling y
    rw [←T.observed_eq]
    simp only [osc,sampling,phase,continuumForcing,GlobalPrimaryObservations.finiteDiagonal,ContinuousLinearMap.sum_apply]
    rw [atRoot,neutral,same]
    change _ = _
    dsimp only [T,SelectedMeanForcing.tensor,W]
    ring
  obtain ⟨O,read,a,bill,openO,mem,rows,total,⟨fast⟩,slow⟩ := source b z hz k hk u v
  obtain ⟨sample⟩ := sampled b z (windows b hz) k hk u v
  refine ⟨O,read,continuumForcing A law p site.demand b u v,a+tol*(‖u‖*‖v‖),bill,
    openO,mem,rows,total,?_,slow⟩
  rw [split]
  exact subtract_primary_jets (Real.rpow_nonneg site.positive.le _) fast sample

end Second


section Material
variable {Θ Γ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [PseudoMetricSpace Γ] [CompactSpace Γ] [T2Space M] {H F' J Cut : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [Fintype J] [DecidableEq J] [DecidableEq Cut]
  {q m d N Q : ℕ} {r : ℝ}
local notation "Word" => MixedIntegerWord (ℕ ⊕ ℕ) «ι» H F' n q
private local instance pfaDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pfaDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance pfaChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pfaChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance
private local instance pfaDualGenericNorm {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (StrongDual ℝ S) := ContinuousLinearMap.toNormedAddCommGroup
private local instance pfaDualGenericSpace {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedSpace ℝ (StrongDual ℝ S) := inferInstance

local notation "grade" => quarticFeedbackBase m d 0

/-- Use the actually observed rephased product on each chart. Each
solving chart retains its own cutoff, its original forcing and both
transported covectors. -/
def physicalSecondRoot (cells : MeanSamplingCells Θ r) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
    (site : Site) («D» : QuarticComponentData n «ι» N) (W : Fin N → Word)
    (label : Fin N → (Fin cells.count ⊕ Fin Q) →₀ ℤ) (b : «ι») (u v y : X)
    (root : QuarticPhaseGrid (Fin cells.count) (Fin Q)) : ℝ :=
  quarticPacketComponent (site.chart b) u v
    (quarticSecondForcing site.demand ((cells.oldPhaseLabels law pick G wave).rephase root)) y -
    ∑ a, (observedIntegerCarrier (site.chart (W a).source) (site.chart b) (W a).domain
      (phasePrincipalCarrier root (label a) ((W a).phase ∘ sampleRegister cells.count Q)
        ((W a).wavelength ∘ sampleRegister cells.count Q)) y * «D».principal b a u v y).re

/-- Construct the second mixed stage from the old primary just selected
and the actual finite material cells. The observation and blank-cell
geometry enter at the cascading source order. The measured root
oscillation and continuous normalized normal error pay the mean once
the spectral sampling has paid the intervening quadrature term. -/
def sampled_second_stage_of_material_cells
    (j : H ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F')
    (baseSite : Site) (globalPhase : (ℕ ⊕ ℕ) → M → ℝ) (globalWave : (ℕ ⊕ ℕ) → ℝ)
    (A : GlobalPrimaryObservations Γ «ι» Θ n M grade) (p : Γ) (cells : MeanSamplingCells Θ r)
    (law : Measure Θ) [IsFiniteMeasure law] (pick : Fin cells.count → Θ) (wave : Fin cells.count → ℝ)
    (K fee : Fin 4 → ℝ≥0) (inverse : MixedInverseRates) (rates : MixedStageRates) (tol : ℝ) :
    let site := baseSite.withMaterialPhases globalPhase globalWave
    let G := A.primary p
    ∀ (cost : SampledPrimaryCosts cells law pick G wave site m d (K 0) (fee 0)),
    let primary := (cost.components cells law pick G wave).selected
    ∀ (cover : MixedPrimaryCover site primary) (raw : Fin N → Word) (cut : Fin N → Cut) (mask : Fin N → X → ℝ),
    Injective (fun a ↦ (cut a,(raw a).label)) →
    let W := fun a ↦ (raw a).withFoldedSource j site primary primary primary 0 (mask a)
    ∀ label : Fin N → (Fin cells.count ⊕ Fin Q) →₀ ℤ,
      (∀ a, (raw a).label = (label a).embDomain (sampleRegister cells.count Q)) →
      (∀ a, FromSampledSecondRow cells law pick G wave (label a)) →
      (∀ a, inverse.words j dual basis (raw a).blank (site.chart (raw a).source) site.G site.slope site.amplitude (grade+3+d)) →
      (∀ a, MixedWordNativeSource j (raw a) site primary primary primary 0 (grade+3+d) (mask a)) →
      (∀ a, (site.chart (raw a).source).symm '' (raw a).outerBody ⊆ site.window (raw a).source) →
      (∀ a, let w := site.amplitude^(raw a).exponent
        site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (raw a).determinant ∧ site.δ^(1/2:ℝ) ≤ rates.determinant*(raw a).determinant ∧
        w/(Real.sqrt w*(raw a).determinant) ≤ rates.determinant*site.amplitude^rates.gap) →
    let unit := mixedUnitFees (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M) j dual basis inverse grade d
    3 ≤ rates.gap*((d+1:ℕ):ℝ) → unit.1*(rates.determinant*site.amplitude^rates.gap) ≤ 1 →
    rates.cutLoss+2*(cover.loss:ℝ)+rates.seedLoss ≤ 1/40 →
    (∀ a, (raw a).seed ≤ (rates.seed:ℝ)*site.amplitude^(-rates.seedLoss)*site.δ^(-3*(0:ℝ)/2)) →
    (∀ b z, z ∈ site.obs b →
      (((activeIntegerPacketModes site.chart (fun a ↦ (W a).source) (fun a ↦ (W a).body) b z).image cut).card:ℝ) ≤
        (rates.cut:ℝ)*site.amplitude^(-rates.cutLoss)) →
    ∀ (nMean : ℕ) (fields : Fin nMean → QuarticMeanField n M) (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ),
    let «D» := mixedComponentData W j site.chart d grade site.slope site.amplitude unit.1 unit.2 (site.transition grade)
      site.δ value error
    A.chart = site.chart → (∀ b, site.obs b ⊆ A.window b) →
    (∀ b, ∀ z ∈ A.window b, ∀ k ≤ grade, ∀ u v : X, Nonempty (QuarticComponentJet (fun y ↦
      A.finiteDiagonal cells law pick p b y u v-A.continuum law p b y u v) z k site.δ (tol*(‖u‖*‖v‖)))) →
    (∀ b z, z ∈ site.obs b → meanObservationPrice ((finiteNormalMean Finset.univ fields).field ∘
      ((site.chart b).symm : X → M)) z grade site.δ ≤ value b z) →
    (∀ b, ∀ z ∈ site.obs b, ∀ k ≤ grade, ∀ u v : X,
      let phase := physicalSecondRoot cells law pick G wave site «D» W label b u v
      ∃ (O : Set X) (read : Fin nMean → X → X → X → ℝ) (osc normal : ℝ), IsOpen O ∧ z ∈ O ∧
        (∀ i ∈ (Finset.univ : Finset (Fin nMean)), NormalMeanReading site.G (site.chart b) site.slope (fields i) O (read i)) ∧
        (osc+tol*(‖u‖*‖v‖))+normal ≤ error b z k*(‖u‖*‖v‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ phase y 0-quarticPhaseAverage (Fin cells.count) (Fin Q) (phase y))
          z k site.δ osc) ∧
        Nonempty (QuarticComponentJet (fun y ↦ continuumForcing A law p site.demand b u v y-∑ i, read i u v y)
          z k site.δ normal)) →
    (∀ b z, z ∈ site.obs b → (Real.sqrt site.amplitude)^(2:ℕ)*value b z ≤
      rates.meanMovement*(site.amplitude^(((1:ℝ)+1)/2-1/40)*site.δ^(-3*(1:ℝ)/2))) →
    (∀ b z, z ∈ site.obs b → ∀ k ≤ grade, (Real.sqrt site.amplitude)^(2:ℕ)*error b z k ≤
      rates.meanError*site.amplitude^(2+1/8:ℝ)) →
    MixedStageInput (Cut:=Cut) (q:=q) j dual basis site inverse rates grade d primary primary primary 0 cover := by
  intro site G cost primary cover raw cut mask unique W label name selected geometry slow inWindow band unit
    deep small reserve seed overlap nMean fields value error «D» charts windows sampled measured loc move last
  have reserve' : rates.cutLoss+((((0:Fin 3).val+2):ℕ):ℝ)*cover.loss+rates.seedLoss ≤ 1/40 := by
    simpa using reserve
  refine mixedStageInput_of_material_cells j dual basis baseSite globalPhase globalWave inverse rates grade d
    primary primary primary 0 cover N raw cut mask unique geometry slow inWindow band deep small reserve'
    (fun a ↦ by simpa only [Fin.val_zero, Nat.cast_zero] using seed a) overlap
    nMean fields value error measured ?_
    (fun b z hz ↦ by simpa only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.cast_one] using move b z hz) last
  apply sampled_second_fourier_book cells law pick wave A p site charts windows «D» label selected tol sampled Finset.univ fields
  intro b z hz k hk u v
  obtain ⟨O,read,a,l,ho,mem,rows,price,osc,normals⟩ := loc b z hz k hk u v
  have roots : physicalSecondRoot cells law pick G wave site «D» W label b u v =
      sampledMixedRootRow cells law pick G wave site.demand (site.chart b) «D» label b u v := by
    funext y root
    apply congrArg (fun x : ℝ ↦ quarticPacketComponent (site.chart b) u v
      (quarticSecondForcing site.demand ((cells.oldPhaseLabels law pick G wave).rephase root)) y - x)
    exact Finset.sum_congr rfl (fun a _ ↦ congrArg Complex.re (registered_observed_mixed_principal cells
      W label (fun i ↦ name i) j site.chart d grade site.slope site.amplitude unit.1 unit.2 (site.transition grade)
      site.δ value error b a u v y root))
  rw [roots] at osc
  exact ⟨O,read,a,l,ho,mem,rows,price,osc,normals⟩

/-- Complete the existing finite provider with the sampled primary and
the constructed second stage. Successive callbacks receive the exact
physical output of their preceding stage. The ambient integer type is
fixed across the entire run, while the finite sample can vary with
each reached state. -/
def sampled_feedback_operations
    (j : H ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F')
    (site : Site) (cells : MeanSamplingCells Θ r) (law : Measure Θ) [IsFiniteMeasure law]
    (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
    (K fee : Fin 4 → ℝ≥0) (inverse : Fin 3 → MixedInverseRates) (rates : Fin 3 → MixedStageRates)
    (cost : SampledPrimaryCosts cells law pick G wave site m d (K 0) (fee 0)) :
    let primary := cost.components cells law pick G wave
    let U := primary.selected
    ∀ cover : MixedPrimaryCover site U,
    (∀ i : Fin 3, let price := mixedChainPrices (q:=q) j dual basis site (inverse i) (rates i) (quarticFeedbackBase m d i) d (i.val+2) cover.countRate
      price.1 ≤ K i.succ ∧ price.2 ≤ fee i.succ) →
    let stage := fun (i : Fin 3) (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) ↦ MixedStageInput (Cut:=Cut) (q:=q)
      j dual basis site (inverse i) (rates i) (quarticFeedbackBase m d i) d U V Z i cover
    stage 0 U U →
    (∀ b : stage 0 U U, let V := b.output j dual basis
      U.Native site.chart site.obs (quarticFeedbackSourceOrder m d 1) site.δ →
      V.Native site.chart site.obs (quarticFeedbackSourceOrder m d 1) site.δ → Nonempty (stage 1 V U)) →
    (∀ (b : stage 0 U U) (c : stage 1 (b.output j dual basis) U),
      let V := b.output j dual basis
      let Z := c.output j dual basis
      U.Native site.chart site.obs (quarticFeedbackSourceOrder m d 2) site.δ →
      V.Native site.chart site.obs (quarticFeedbackSourceOrder m d 2) site.δ →
      Z.Native site.chart site.obs (quarticFeedbackSourceOrder m d 2) site.δ → Nonempty (stage 2 V Z)) →
    MixedFeedbackOperations (Cut:=Cut) (q:=q) j dual basis site m d K fee := by
  intro primary U cover book stage second third fourth
  exact ⟨primary,cover,cost.native_rows cells law pick G wave,inverse,rates,book,fun _ ↦ ⟨second⟩,third,fourth⟩

end Material

section Grid
attribute [-instance] Classical.propDecidable

/-- Injectively registering phase exponents preserves both neutral tests
in the real Gram polynomial, including the opposite-label term. The
velocity coefficients on both sides come from the very same carrier. -/
theorem registered_self_gram_mean {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {W : QuarticWeight n M} {T : WeightCarrierTable W} (a : LiftedWeightCarriers T G)
    (b : LiftedWeightCarriers T H) (f : G →+ H) (inj : Injective f) (labels : ∀ j, b.label j = f (a.label j))
    (e : OpenPartialHomeomorph M X) (y u v : X) :
    formalTrigMean (physicalGramCoefficients b b e y u v) = formalTrigMean (physicalGramCoefficients a a e y u v) := by
  classical
  have slot (i : Option (Fin W.count)) : b.slotLabel i = f (a.slotLabel i) := by
    cases i with
    | none => exact (map_zero f).symm
    | some j => exact labels j
  have pair (i : Option (Fin W.count) ⊕ Option (Fin W.count)) :
      jointVelocityLabels b b i = f (jointVelocityLabels a a i) := by cases i <;> apply slot
  rw [physicalGramCoefficients_mean,physicalGramCoefficients_mean]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [pair,inj.eq_iff,←map_add f,map_eq_zero_iff f inj]

variable {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] {r : ℝ}
variable (cells : MeanSamplingCells Θ r) (law : Measure Θ) [IsFiniteMeasure law]
  (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)

/-- The zero coefficient in the actual countable register equals the
Hermitian diagonal of the sampled physical positions. The observation
angle may vary by chart. -/
theorem sampled_registered_zero_coefficient (φ : (ℕ ⊕ ℕ) → X → ℝ) («λ₀» : (ℕ ⊕ ℕ) → ℝ)
    (e : OpenPartialHomeomorph M X) (y u v : X) :
    let W := cells.weightField law pick G wave
    let K := LiftedWeightCarriers.integer W sampledPrimaryLabel φ «λ₀»
    formalTrigMean (physicalGramCoefficients K K e y u v) = ∑ j, (cells.positions law pick G).chartMean e j y u v := by
  classical
  intro W K
  let P := cells.oldPhaseLabels (J:=Fin 0) law pick G wave
  let f : PhaseExponent (Fin cells.count) (Fin 0) →+ ((ℕ ⊕ ℕ) →₀ ℤ) :=
    (Finsupp.embDomain.addMonoidHom (sampleRegister cells.count 0)).comp phaseExponentEquiv.symm.toAddMonoidHom
  have inj : Injective f := (Finsupp.embDomain_injective _).comp phaseExponentEquiv.symm.injective
  have name (i : Fin cells.count) : K.label i = f (P.label i) := by
    let raw : (Fin cells.count ⊕ Fin 0) →₀ ℤ := Finsupp.single (.inl i) 1
    have old := congrFun (sampledIntegerLift_labels cells law pick G wave
      (fun (_ : Fin cells.count ⊕ Fin 0) (_ : X) ↦ (0:ℝ)) (fun _ ↦ 1)) i
    change phaseExponentEquiv raw = P.label i at old
    rw [←old]
    change sampledPrimaryLabel i = (phaseExponentEquiv.symm (phaseExponentEquiv raw)).embDomain _
    rw [AddEquiv.symm_apply_apply]
    simp [raw,sampledPrimaryLabel,sampleRegister]
  let a : LiftedWeightCarriers (WeightCarrierTable.integer W sampledPrimaryLabel φ «λ₀»)
      (PhaseExponent (Fin cells.count) (Fin 0)) := {
    label := P.label
    angle := fun z ↦ (K.angle z).comp f
    reads := fun i z ↦ by rw [K.reads i z,name i] <;> rfl }
  calc
    _ = formalTrigMean (physicalGramCoefficients a a e y u v) :=
      registered_self_gram_mean a K f inj name e y u v
    _ = quarticPhaseAverage (Fin cells.count) (Fin 0) (fun d ↦ quarticPacketComponent e u v
        (inducedMetric (I:=IM) (P.rephase d).field) y) :=
      (rephased_gram_formalMean P P a a rfl rfl (by decide) e y u v rfl).symm
    _ = _ := selected_primary_phase_diagonal cells law pick G wave e y u v

/-- Both tangent-slot orders give the same Hermitian diagonal. -/
theorem sampled_diagonal_symmetric (e : OpenPartialHomeomorph M X) (y u v : X) :
    (∑ j, (cells.positions law pick G).chartMean e j y v u) =
      ∑ j, (cells.positions law pick G).chartMean e j y u v := by
  rw [←selected_primary_phase_diagonal (J:=Fin 0) cells law pick G (fun _ ↦ 1) e y v u,
    ←selected_primary_phase_diagonal (J:=Fin 0) cells law pick G (fun _ ↦ 1) e y u v]
  apply congrArg (quarticPhaseAverage (Fin cells.count) (Fin 0))
  funext d
  exact @real_inner_comm Y _ _ _ _

variable {H F' Cut : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [Fintype Cut] [T2Space M] {q : ℕ}
local notation "Word" => MixedIntegerWord (ℕ ⊕ ℕ) «ι» H F' n q
local notation "Row" => (ℕ ⊕ ℕ) →₀ ℤ
variable (base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ) («λ₀» : (ℕ ⊕ ℕ) → ℝ)
variable (origin : Cut → «ι») (O : Cut → Set (E n)) («π» : SmoothPartitionOfUnity Cut 𝓘(ℝ,E n) M univ)
  (j : H ≃ₗ[ℝ] SymmetricSquare (E n)) (geometry : Cut → ((ℕ ⊕ ℕ) →₀ ℤ) → MixedIntegerWord (ℕ ⊕ ℕ) «ι» H F' n q)
local notation "site" => base.withMaterialPhases phase «λ₀»
local notation "old" => (cells.weightField law pick G wave)
local notation "U₀" => (⟨old,sampledPrimaryLabel⟩ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
local notation "palette" => ((Finset.univ : Finset (Fin cells.count)).image (fun i : Fin cells.count ↦ Sum.inl (β:=ℕ) i.val))
local notation "sets" => (fun c ↦ selectedReturnWordSet palette 2 (O c) ((site).forcing U₀ U₀ U₀ 0 (origin c)))
local notation "size" => Fintype.card (MixedGridEntries sets)
local notation "raw" => mixedGridWord site sets origin geometry
local notation "mask" => (fun a (z : X) ↦ «π» (mixedGridCell sets a) (((site).chart (raw a).source).symm z))
local notation "pieces" => (fun a ↦ (raw a).withFoldedSource j site U₀ U₀ U₀ 0 (mask a))

private theorem pfa_mixedComponentData_carrier {N : ℕ} (W : Fin N → Word)
    (chart : «ι» → OpenPartialHomeomorph M X) (d m : ℕ) (μ h C K T v : ℝ)
    (mv : «ι» → X → ℝ) (me : «ι» → X → ℕ → ℝ) (b : «ι») (a : Fin N) (y : X) :
    (mixedComponentData W j chart d m μ h C K T v mv me).carrier b a y =
      observedIntegerCarrier (chart (W a).source) (chart b) (W a).domain (W a).carrier y := rfl

private theorem pfa_mixedComponentData_principal {N : ℕ} (W : Fin N → Word)
    (chart : «ι» → OpenPartialHomeomorph M X) (d m : ℕ) (μ h C K T v : ℝ)
    (mv : «ι» → X → ℝ) (me : «ι» → X → ℕ → ℝ) (b : «ι») (a : Fin N) (u v' y : X) :
    (mixedComponentData W j chart d m μ h C K T v mv me).principal b a u v' y =
      observedIntegerPrincipal (chart (W a).source) (chart b) (W a).domain
        (integerReturnPrincipal j (W a).forcing) u v' y := rfl

private theorem pfa_mixedGridWord_source (L : Site) (S : Cut → Finset Row)
    (orig : Cut → «ι») (geom : Cut → Row → Word) (a : Fin (Fintype.card (MixedGridEntries S))) :
    (mixedGridWord L S orig geom a).source = orig (mixedGridCell S a) := rfl

private theorem pfa_forcing_zero (L : Site) (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (b : «ι») (u v y : X) :
    L.forcing U U U 0 b u v y =
      -physicalGramCoefficients (U.carriers (L.phase b) (L.wavelength b))
        (U.carriers (L.phase b) (L.wavelength b)) (L.chart b) y u v := rfl

/-- The complete grid of genuine signed second-forcing words pays the
entire off-diagonal part in the given observing chart. The palette is
derived from the sample. Each native cell uses the actual folded source
and partition mask from the stage constructor. -/
theorem sampled_grid_principal_identity
    (cover : ∀ c x, «π» c x ≠ 0 → x ∈ ((site).chart (origin c)).source ∧ (site).chart (origin c) x ∈ O c)
    (domains : ∀ c l, l ∈ sets c → O c ⊆ (geometry c l).domain)
    (d m : ℕ) (C K : ℝ) (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ)
    (b : «ι») (y u v : X) (inside : y ∈ ((site).chart b).target) :
    let S := sets
    let raw' := mixedGridWord site S origin geometry
    let pieces' := fun a ↦ (raw' a).withFoldedSource j site U₀ U₀ U₀ 0
      (fun z ↦ «π» (mixedGridCell S a) (((site).chart (raw' a).source).symm z))
    let «D» := mixedComponentData (N := Fintype.card (MixedGridEntries S)) pieces' j (site).chart d m (site).slope (site).amplitude C K ((site).transition m) (site).δ value error
    let carrier := WeightCarrierTable.integer old sampledPrimaryLabel ((site).phase b) ((site).wavelength b)
    (∑ a, («D».carrier b a y*«D».principal b a u v y).re) =
      (∑ i, (cells.positions law pick G).chartMean ((site).chart b) i y u v) - selfFourierGram carrier ((site).chart b) y u v := by
  intro S raw' pieces' «D» carrier
  let P : Finset (ℕ ⊕ ℕ) := palette
  have words : ∀ (c : Cut) (z : X), z ∈ O c → ∀ (u v : X),
      IntegerTableOn P ((0 : Fin 3).val + 2) ((site).forcing U₀ U₀ U₀ 0 (origin c) u v z) :=
    fun c z _ u v ↦ mixedForcing_supported_by_prior_words site U₀ U₀ U₀ 0 P
      (fun a ↦ by
        apply integerPrimaryWords_of_letter
        refine (mem_integerPrimaryLetters _ _).2 (Or.inr ⟨.inl a.val,?_,Or.inl rfl⟩)
        exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
      (fun h ↦ False.elim ((by decide : ¬1 ≤ (0:Fin 3).val) h)) (fun h ↦ False.elim ((by decide : ¬2 ≤ (0:Fin 3).val) h)) (origin c) z u v
  have all := mixedGrid_physical_principal_sum base phase «λ₀» U₀ U₀ U₀ 0 origin (fun _ ↦ P) O «π» j geometry
    words cover domains b y u v inside
  let L := (U₀).carriers ((site).phase b) ((site).wavelength b)
  let g := fun a t ↦ physicalGramCoefficients L L ((site).chart b) y a t
  let actual := fun a t ↦ inner ℝ (weightChartVelocity ((site).chart b) (old).field y a) (weightChartVelocity ((site).chart b) (old).field y t)
  let diagonal := fun a t ↦ ∑ i, (cells.positions law pick G).chartMean ((site).chart b) i y a t
  have read (a t : X) : trigRealize (materialIntegerAngle ((site).phase b) ((site).wavelength b) y)
      ((site).forcing U₀ U₀ U₀ 0 b a t y) = -actual a t := by
    rw [pfa_forcing_zero]
    change trigRealize (L.angle y) (-(g a t)) = -actual a t
    rw [map_neg,physicalGramCoefficients_realize L L _ _ _ _ rfl,weightFourierPairing_eq] <;> rfl
  have mean (a t : X) : ((site).forcing U₀ U₀ U₀ 0 b a t y).1 0 = -diagonal a t := by
    rw [pfa_forcing_zero]
    change -formalTrigMean (g a t) = _
    exact congrArg Neg.neg (sampled_registered_zero_coefficient cells law pick G wave ((site).phase b) ((site).wavelength b) ((site).chart b) y a t)
  have exchange : actual v u = actual u v := real_inner_comm _ _
  have symmetry : diagonal v u = diagonal u v := sampled_diagonal_symmetric cells law pick G ((site).chart b) y u v
  have h_sum : (∑ a : Fin (Fintype.card (MixedGridEntries S)),
      (observedIntegerCarrier ((site).chart (pieces' a).source) ((site).chart b) (pieces' a).domain (pieces' a).carrier y *
        observedIntegerPrincipal ((site).chart (pieces' a).source) ((site).chart b) (pieces' a).domain
          (integerReturnPrincipal j (pieces' a).forcing) u v y).re) =
      ∑ a, («D».carrier b a y * «D».principal b a u v y).re := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pfa_mixedComponentData_carrier, pfa_mixedComponentData_principal]
  have all' := all
  dsimp only [Fin.val_zero, zero_add] at all'
  rw [read u v, read v u, mean u v, mean v u, exchange, symmetry] at all'
  have h_eq : (∑ a : Fin (Fintype.card (MixedGridEntries S)),
      (observedIntegerCarrier ((site).chart ((raw' a).withFoldedSource j site U₀ U₀ U₀ 0
          (fun z ↦ «π» (mixedGridCell S a) (((site).chart (origin (mixedGridCell S a))).symm z))).source)
          ((site).chart b)
          ((raw' a).withFoldedSource j site U₀ U₀ U₀ 0
          (fun z ↦ «π» (mixedGridCell S a) (((site).chart (origin (mixedGridCell S a))).symm z))).domain
          ((raw' a).withFoldedSource j site U₀ U₀ U₀ 0
          (fun z ↦ «π» (mixedGridCell S a) (((site).chart (origin (mixedGridCell S a))).symm z))).carrier y *
        observedIntegerPrincipal ((site).chart ((raw' a).withFoldedSource j site U₀ U₀ U₀ 0
          (fun z ↦ «π» (mixedGridCell S a) (((site).chart (origin (mixedGridCell S a))).symm z))).source)
          ((site).chart b)
          ((raw' a).withFoldedSource j site U₀ U₀ U₀ 0
          (fun z ↦ «π» (mixedGridCell S a) (((site).chart (origin (mixedGridCell S a))).symm z))).domain
          (integerReturnPrincipal j ((raw' a).withFoldedSource j site U₀ U₀ U₀ 0
          (fun z ↦ «π» (mixedGridCell S a) (((site).chart (origin (mixedGridCell S a))).symm z))).forcing) u v y).re) =
      ∑ a, («D».carrier b a y * «D».principal b a u v y).re := by
    rw [← h_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsrc : (raw' a).source = origin (mixedGridCell S a) := pfa_mixedGridWord_source site S origin geometry a
    simp only [pieces', hsrc]
  rw [h_eq] at all'
  rw [selfFourierGram_eq,weightFourierPairing_eq]
  change _ = diagonal u v-actual u v
  linarith only [all']

/-- Zero charge for the entire signed native-grid remainder on the open
target. This includes its zeroth jet and every spatial derivative. -/
theorem sampled_grid_fourier_book {Γ : Type*} [PseudoMetricSpace Γ] [CompactSpace Γ]
    {m : ℕ} (A : GlobalPrimaryObservations Γ «ι» Θ n M m) (p : Γ) (chosen : A.primary p = G)
    (charts : A.chart = (site).chart) (windows : ∀ b, (site).obs b ⊆ A.window b)
    (cover : ∀ c x, «π» c x ≠ 0 → x ∈ ((site).chart (origin c)).source ∧ (site).chart (origin c) x ∈ O c)
    (domains : ∀ c l, l ∈ sets c → O c ⊆ (geometry c l).domain)
    (d : ℕ) (C K tol : ℝ) (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ)
    (sampled : ∀ b, ∀ z ∈ A.window b, ∀ k ≤ m, ∀ u v : X, Nonempty (QuarticComponentJet (fun y ↦
      A.finiteDiagonal cells law pick p b y u v-A.continuum law p b y u v) z k (site).δ (tol*(‖u‖*‖v‖))))
    {I : Type*} (cuts : Finset I) (fields : I → QuarticMeanField n M)
    (normals : ∀ b, ∀ z ∈ (site).obs b, ∀ k ≤ m, ∀ u v : X,
      ∃ (O' : Set X) (read : I → X → X → X → ℝ) (fee : ℝ), IsOpen O' ∧ z ∈ O' ∧
        (∀ i ∈ cuts, NormalMeanReading (site).G ((site).chart b) (site).slope (fields i) O' (read i)) ∧
        tol*(‖u‖*‖v‖)+fee ≤ error b z k*(‖u‖*‖v‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ continuumForcing A law p (site).demand b u v y-
          ∑ i ∈ cuts, read i u v y) z k (site).δ fee)) :
    let S := sets
    let raw' := mixedGridWord site S origin geometry
    let pieces' := fun a ↦ (raw' a).withFoldedSource j site U₀ U₀ U₀ 0
      (fun z ↦ «π» (mixedGridCell S a) (((site).chart (raw' a).source).symm z))
    let «D» := mixedComponentData (N := Fintype.card (MixedGridEntries S)) pieces' j (site).chart d m (site).slope (site).amplitude C K ((site).transition m) (site).δ value error
    FourierMeanErrorBounds (mixedChartSelection (site).demand U₀ U₀ U₀ (site).phase (site).wavelength 0)
      «D» (site).chart (site).obs (site).G (site).slope (site).δ m cuts fields := by
  subst G
  intro S raw' pieces' «D» b z hz k hk u v
  let e := (site).chart b
  let carrier := fun b ↦ WeightCarrierTable.integer (cells.weightField law pick (A.primary p) wave)
    sampledPrimaryLabel ((site).phase b) ((site).wavelength b)
  let fast := finitePrincipalRemainder A cells law pick p wave «D» b (carrier b) u v
  have inside : z ∈ e.target := nativeOuterCutoff_support_in_chart ((site).atlas.supportCutoff b) _ _ hz
  have zero : EqOn fast (fun _ : X ↦ (0:ℝ)) e.target := by
    intro y hy
    have full := sampled_grid_principal_identity cells law pick (A.primary p) wave base phase «λ₀» origin O «π» j geometry
      cover domains d m C K value error b y u v hy
    simp only [fast,finitePrincipalRemainder,GlobalPrimaryObservations.finiteDiagonal,
      ContinuousLinearMap.sum_apply,carrier]
    rw [congrFun charts b,full]
    ring
  obtain ⟨cost⟩ := primary_zero_jet z k (site).δ
  let free : QuarticComponentJet fast z k (site).δ 0 := {
    window := e.target, isOpen := e.open_target, mem := inside
    reg := contDiffWithinAt_const.congr_of_mem (fun _ hy ↦ zero hy) inside
    bound := by rw [zero.iteratedFDerivWithin k inside]; exact cost.restrict_bound e.open_target inside }
  obtain ⟨small⟩ := sampled b z (windows b hz) k hk u v
  obtain ⟨place,read,fee,op,mem,placed,total,normal⟩ := normals b z hz k hk u v
  refine ⟨place,read,continuumForcing A law p (site).demand b u v,tol*(‖u‖*‖v‖),fee,op,mem,placed,total,?_,normal⟩
  have eq := secondMeanSampling_identity A cells law pick p wave «D» (site).demand carrier b u v
  rw [congrFun charts b] at eq
  change Nonempty (QuarticComponentJet (fun z ↦
    (SelectedMeanForcing.second (site).demand (cells.weightField law pick (A.primary p) wave) carrier).observed
      b ((site).chart b) z u v - (∑ j, («D».carrier b j z * «D».principal b j u v z).re) -
      continuumForcing A law p (site).demand b u v z) z k (site).δ _)
  rw [eq]
  simpa only [zero_add] using subtract_primary_jets (Real.rpow_nonneg (site).positive.le _) free small

end Grid

section Native
variable {Θ Γ Base J H F' : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [PseudoMetricSpace Γ] [CompactSpace Γ] [DecidableEq Base] [Fintype Base] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [T2Space M] {q m d : ℕ} {r : ℝ}
local notation "grade" => quarticFeedbackBase m d 0
local notation "Word" => MixedIntegerWord (ℕ ⊕ ℕ) «ι» H F' n q
local notation "Row" => (ℕ ⊕ ℕ) →₀ ℤ
@[reducible] private local instance pfaNatDualX : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance pfaNatDualXS : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance pfaNatChartForm : NormedAddCommGroup (ChartForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance pfaNatChartFormS : NormedSpace ℝ (ChartForm X) :=
  ContinuousLinearMap.toNormedSpace
@[reducible] private local instance pfaNatDualH : NormedAddCommGroup (StrongDual ℝ H) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance pfaNatDualHS : NormedSpace ℝ (StrongDual ℝ H) :=
  ContinuousLinearMap.toNormedSpace
@[reducible] private local instance pfaNatStressOpNorm : Norm (ChartForm X →L[ℝ] StrongDual ℝ H) :=
  ContinuousLinearMap.hasOpNorm

/-- Reuse the ambient lattice as the cut type after selecting a finite
subgrid. An injection changes neither the count of active spatial
patches nor the actual list of words, fields and measured errors. -/
def MixedStageInput.registerCuts {C «D» : Type*} [DecidableEq C] [DecidableEq «D»] {j : H ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ F'} {site : Site} {R : MixedInverseRates}
    {rates : MixedStageRates} {U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3} {cover : MixedPrimaryCover site U}
    (a : MixedStageInput (Cut:=C) (q:=q) j β basis site R rates m d U V Z i cover) (embed : C ↪ «D») :
    MixedStageInput (Cut:=«D») (q:=q) j β basis site R rates m d U V Z i cover :=
  {a with cut := embed ∘ a.cut
          unique := fun _ _ h ↦ a.unique (Prod.ext (embed.injective (congrArg (fun p : «D» × _ ↦ p.1) h)) (congrArg (fun p : «D» × _ ↦ p.2) h))
          cutCount := by
            intro b z hz
            rw [←Finset.image_image,Finset.card_image_of_injective _ embed.injective]
            exact a.cutCount b z hz }

/-- Supply both the slow source table and the seed tariff of the native
grid from the actual cutoff and already priced incoming velocity rows.
The two prices test the signed word and its opposite separately. The
mean slot occurs in the same incoming sum as all selected positions.
Selecting the geometry seed by this formula leaves all domains and
the finite spatial grid independent of the positive majorant. -/
theorem sampled_second_word_from_seed_rates
    (j : H ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) («D» : Word)
    (N : ℕ) (mask : X → ℝ) (P : ℝ) (cut incoming : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (template : MixedStageRates) (fees : Option (Fin U.weight.count) → ℝ) :
    let rate := foldedPhysicalSeedRate j N 1 cut incoming incoming incoming 0
    let out := «D».withFoldedSeed «D».forcing rate site.amplitude site.δ τ 0
    let ell : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let e := site.chart «D».source
    let Uc := U.carriers (site.phase «D».source) (site.wavelength «D».source)
    let prices := rate.stageRates template τ
    ForcingJet N ell «D».domain «D».samples mask P →
    (∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0) →
    FullVelocityJetTable (WeightCarrierTable.integer U.weight U.label (site.phase «D».source) (site.wavelength «D».source))
      e N ell «D».domain «D».samples fees →
    cut.Pays site.amplitude site.δ τ 0 P → incoming.Pays site.amplitude site.δ τ 0 (∑ l,fees l) →
    Nonempty (MixedWordNativeSource j out site U U U 0 N mask) ∧
      0 < out.seed ∧ out.seed ≤ (prices.seed:ℝ)*site.amplitude^(-prices.seedLoss)*site.δ^(-3*(0:ℝ)/2) := by
  intro rate out ell e Uc prices cutoff outside rows maskPaid total
  have hδ := Real.rpow_pos_of_pos site.positive site.exponent
  let Q := quarticSourcePrice Uc Uc Uc N fees fees fees
  have price (word : Row) := quarticSourcePrice_pays (U:=incoming) (V:=incoming) (W:=incoming) Uc Uc Uc N (0:Fin 3) word fees fees fees
    site.positive site.small hδ hτ ⟨fun l ↦ (rows l).1.budget.2.1,total⟩
    (fun h ↦ False.elim ((by decide : ¬1 ≤ (0:Fin 3).val) h))
    (fun h ↦ False.elim ((by decide : ¬2 ≤ (0:Fin 3).val) h))
  let C := (2:ℝ)^N*‖integerFeedbackStressRead j‖*forcingTransitionPrice 1 N
  have c0 : 0 ≤ C := by
    have ht : 0 ≤ forcingTransitionPrice 1 N := by unfold forcingTransitionPrice packetTransportPrice; positivity
    exact mul_nonneg (mul_nonneg (by positivity) (ContinuousLinearMap.opNorm_nonneg _)) ht
  have fixed : (ForcingSeedRate.fixed C.toNNReal).Pays site.amplitude site.δ τ 0 C :=
    ForcingSeedRate.fixed_pays c0 (by rw [Real.coe_toNNReal _ c0])
  have signed := (price «D».label).add site.positive site.small hδ hτ (price (-«D».label))
  have bill := ((fixed.mul site.positive hδ maskPaid).mul site.positive hδ signed).bound
  have elected := rate.positiveRate_spec (τ := τ) site.positive hδ 0
  have paid : (2:ℝ)^N*P*(‖integerFeedbackStressRead j‖*(forcingTransitionPrice 1 N*
      (Q «D».label 0+Q (-«D».label) 0))) ≤ out.seed := by
    calc
      _ = C*P*(Q «D».label 0+Q (-«D».label) 0) := by dsimp [C]; ring
      _ ≤ rate.value site.amplitude site.δ τ 0 := by dsimp only [rate, foldedPhysicalSeedRate]; simpa only [C, Q, Fin.val_zero, Nat.zero_add, NNReal.coe_one] using bill
      _ ≤ _ := elected.2
  refine ⟨⟨⟨fees,fees,fees,P,cutoff,outside,rows,?_,?_,paid⟩⟩,elected.1,?_⟩
  · intro h
    omega
  · intro h
    omega
  · dsimp only [out,prices,MixedIntegerWord.withFoldedSeed,ForcingSeedRate.stageRates,ForcingSeedRate.positiveRate,
      ForcingSeedRate.value]
    simp only [Fin.val_zero, Nat.cast_zero, neg_mul]
    exact le_rfl

/-- Make the second physical solve at its cascading base order directly
on the actual native partition. Coefficient coverage, active cutoff
multiplicity, and every jet of the signed remainder are discharged by
the same partition. The independent mean input consists solely of the
global sample estimate and the continuous normal response. -/
def sampled_second_stage_of_native_grid
    (j : H ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F')
    (baseChart : Base → OpenPartialHomeomorph M X) (window : Base → Set M) (origin : Base → X)
    (spacing : {a : ℝ // 0 < a}) (I : Finset (Base × (Fin n → ℤ))) («π» : SmoothPartitionOfUnity I IM M univ)
    (sub : «π».IsSubordinate (fun c ↦ nativeGridWindow (baseChart c.val.1) (window c.val.1) (origin c.val.1) spacing c.val.2))
    (base : Site) (phase : (ℕ ⊕ ℕ) → M → ℝ) («λ₀» : (ℕ ⊕ ℕ) → ℝ)
    (A : GlobalPrimaryObservations Γ «ι» Θ n M grade) (p : Γ) (cells : MeanSamplingCells Θ r)
    (law : Measure Θ) [IsFiniteMeasure law] (pick : Fin cells.count → Θ) (wave : Fin cells.count → ℝ)
    (rates : MixedStageRates) (R : MixedInverseRates) (tol : ℝ) (source : I → «ι») (O : I → Set X) (geometry : I → Row → Word) :
    let site := base.withMaterialPhases phase «λ₀»
    let old := cells.weightField law pick (A.primary p) wave
    let U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨old,sampledPrimaryLabel⟩
    let palette := (Finset.univ : Finset (Fin cells.count)).image (fun a ↦ Sum.inl (β:=ℕ) a.val)
    let S := fun c ↦ selectedReturnWordSet palette 2 (O c) (site.forcing U U U 0 (source c))
    let raw := mixedGridWord site S source geometry
    let mask := fun a z ↦ «π» (mixedGridCell S a) ((site.chart (raw a).source).symm z)
    let unit := mixedUnitFees (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis R grade d
    ∀ (cover : MixedPrimaryCover site U),
    (∀ c x, «π» c x ≠ 0 → x ∈ (site.chart (source c)).source ∧ site.chart (source c) x ∈ O c) →
    (∀ c l, l ∈ S c → O c ⊆ (geometry c l).domain) →
    (∀ a, R.words j β basis (raw a).blank (site.chart (raw a).source) site.G site.slope site.amplitude (grade+3+d)) →
    (∀ a, MixedWordNativeSource j (raw a) site U U U 0 (grade+3+d) (mask a)) →
    (∀ a, (site.chart (raw a).source).symm '' (raw a).outerBody ⊆ site.window (raw a).source) →
    (∀ a, let w := site.amplitude^(raw a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (raw a).determinant ∧ site.δ^(1/2:ℝ) ≤ rates.determinant*(raw a).determinant ∧
        w/(Real.sqrt w*(raw a).determinant) ≤ rates.determinant*site.amplitude^rates.gap) →
    3 ≤ rates.gap*((d+1:ℕ):ℝ) → unit.1*(rates.determinant*site.amplitude^rates.gap) ≤ 1 →
    rates.cutLoss+2*(cover.loss:ℝ)+rates.seedLoss ≤ 1/40 →
    (∀ a, (raw a).seed ≤ (rates.seed:ℝ)*site.amplitude^(-rates.seedLoss)*site.δ^(-3*(0:ℝ)/2)) →
    (Fintype.card Base:ℝ)*2^n ≤ rates.cut → 0 ≤ rates.cutLoss →
    ∀ (N : ℕ) (fields : Fin N → QuarticMeanField n M) (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ),
    A.chart = site.chart → (∀ b, site.obs b ⊆ A.window b) →
    (∀ b, ∀ z ∈ A.window b, ∀ k ≤ grade, ∀ u v : X, Nonempty (QuarticComponentJet (fun y ↦
      A.finiteDiagonal cells law pick p b y u v-A.continuum law p b y u v) z k site.δ (tol*(‖u‖*‖v‖)))) →
    (∀ b z, z ∈ site.obs b → meanObservationPrice ((finiteNormalMean Finset.univ fields).field ∘
      ((site.chart b).symm : X → M)) z grade site.δ ≤ value b z) →
    (∀ b, ∀ z ∈ site.obs b, ∀ k ≤ grade, ∀ u v : X,
      ∃ (place : Set X) (read : Fin N → X → X → X → ℝ) (fee : ℝ), IsOpen place ∧ z ∈ place ∧
        (∀ i ∈ (Finset.univ : Finset (Fin N)), NormalMeanReading site.G (site.chart b) site.slope (fields i) place (read i)) ∧
        tol*(‖u‖*‖v‖)+fee ≤ error b z k*(‖u‖*‖v‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ continuumForcing A law p site.demand b u v y-∑ i, read i u v y)
          z k site.δ fee)) →
    (∀ b z, z ∈ site.obs b → (Real.sqrt site.amplitude)^2*value b z ≤
      rates.meanMovement*(site.amplitude^(((1:ℝ)+1)/2-1/40)*site.δ^(-3*(1:ℝ)/2))) →
    (∀ b z, z ∈ site.obs b → ∀ k ≤ grade, (Real.sqrt site.amplitude)^2*error b z k ≤
      rates.meanError*site.amplitude^(2+1/8:ℝ)) →
    MixedStageInput (Cut:=Base × (Fin n → ℤ)) (q:=q) j β basis site R rates grade d U U U 0 cover := by
  intro site old U palette S raw mask unit cover placed dom blank slow windowed band deep gain reserve seed cut loss
    N fields value error charts windows sampled position normal movement last
  have budget : rates.cutLoss+((((0:Fin 3).val+2):ℕ):ℝ)*cover.loss+rates.seedLoss ≤ 1/40 := by simpa using reserve
  have mean := sampled_grid_fourier_book cells law pick (A.primary p) wave base phase «λ₀» source O «π» j geometry
    A p rfl charts windows placed dom d unit.1 unit.2 tol value error sampled Finset.univ fields normal
  let native := mixedStageInput_of_native_grid j β basis baseChart window origin spacing I «π» sub base phase «λ₀» R rates
    grade d U U U 0 cover source (fun _ ↦ palette) O geometry blank slow windowed band deep gain budget
    (fun a ↦ by simpa only [Fin.val_zero, Nat.cast_zero] using seed a) cut loss
    N fields value error position mean
    (fun b z hz ↦ by simpa only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.cast_one] using movement b z hz) last
  exact MixedStageInput.registerCuts native (Function.Embedding.subtype _)

end Native
end CriticalEmbedding.Endpoint
end
