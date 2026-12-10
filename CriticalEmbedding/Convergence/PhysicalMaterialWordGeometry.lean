import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers
import CriticalEmbedding.Convergence.PhysicalMaterialPhases
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages

/-!
# The material geometric word before its folded source

The word reads a fixed native chart of the physical site. Its row is the
material row of that chart's normalized comparison, its stress-dual
metric is the fixed Riesz identification, and its integer frequency uses
the source chart's actual phases and wavelengths. Its two original slots
are zero until the lower physical weights generate their folded source.

Both determinant denominators are bought at the reduced floor. The phase
and shape jet numerators and the stage determinant coefficient each receive
the factor two before the common amplitude cap is chosen.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff BigOperators Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers NewBatch09 CriticalEmbedding.Phase1 Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

def MixedInverseRates.buffered (R : MixedInverseRates) : MixedInverseRates :=
  {R with phaseJet := 2*R.phaseJet, shapeJet := 2*R.shapeJet}

def NativeGridSeedCosts.buffered (K : NativeGridSeedCosts) : NativeGridSeedCosts :=
  {K with determinant := fun i ↦ ⟨2*(K.determinant i:ℝ),mul_pos (by norm_num) (K.determinant i).property⟩}

theorem NativeGridSeedCosts.buffered_det (K : NativeGridSeedCosts) (i : Fin 3) :
    (K.buffered.det i : ℝ) = 2*(K.det i : ℝ) := rfl

theorem NativeGridSeedCosts.buffered_floor (K : NativeGridSeedCosts) (i : Fin 3) {h e Δ : ℝ}
    (raw : h^e ≤ (K.det i:ℝ)*Δ) : h^e ≤ (K.buffered.det i:ℝ)*(Δ/2) := by
  rw [K.buffered_det]
  exact raw.trans_eq (by ring)

variable {κ «ι» J S F M : Type*} {n q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Q" => E q
local notation "IM" => 𝓘(ℝ,X)
local notation "Row" => κ →₀ ℤ
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Word" => MixedIntegerWord κ «ι» S F n q
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance pmwgDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pmwgDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance pmwgChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pmwgChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

/-- The kernel chart belongs to the actual operator built from this reference
and this transported frame. No independent B, fiber metric or forcing field
is chosen when creating the cell. -/
def MixedPhysicalSite.materialWord (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (i : «ι») (label : Row) (exponent Δ : ℝ) (Ω Z K : Set X)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (o : X)
    (chart : KernelAtlasChart (physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength) F o) :
    Word where
  source := i
  label := label
  phase := L.phase i
  wavelength := L.wavelength i
  exponent := exponent
  determinant := Δ/2
  seed := 1
  domain := Ω
  samples := Z
  outerBody := K
  frame := frame
  strength := strength
  B := physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength
  H := fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  center := o
  kernel := chart
  forcing := (0,0)

/-- The source of a geometric unit cell vanishes at every order for either
slot on any chosen compact set, including an empty one. -/
private theorem unit_material_input (O Z K : Set X) (ell : ℝ) (N : ℕ) :
    IntegerReturnInput O Z K ell N 1 ((0 : X → StrongDual ℝ S),0) := by
  refine ⟨contDiffOn_const,contDiffOn_const,fun _ _ _ ↦ ⟨rfl,rfl⟩,?_⟩
  intro k hk x hx
  have jet : ell^k*‖iteratedFDeriv ℝ k (fun _ : X ↦ (0 : StrongDual ℝ S)) x‖ ≤ 1 := by
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : StrongDual ℝ S),Pi.zero_apply,norm_zero,mul_zero]
      exact zero_le_one
  exact ⟨jet,jet⟩

/-- The rates and both unit inverses were bought at the half determinant.
The material row producer already supplies the shape price at that same
floor. Only the original phase price needs its final algebraic rewrite. -/
theorem MixedPhysicalSite.materialWord_unitGeometry (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (N : ℕ) (i : «ι») (label : Row) (exponent Δ : ℝ)
    (O Z K : Set X) (openO : IsOpen O) (sample : Z ⊆ O) (compact : IsCompact K) (body : K ⊆ Z)
    (target : O ⊆ (L.chart i).target)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (o : X)
    (chart : KernelAtlasChart (physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength) F o)
    (inside : O ⊆ chart.domain) (hd : 0 < Δ) (hΔ : Δ ≤ 1)
    (mass : (∑ l ∈ label.support, |(label l : ℝ)|) ≤ 4)
    (phase : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (L.phase i l) O)
    (first : ∀ x ∈ Z, ∀ l ∈ label.support, ‖fderiv ℝ (L.phase i l) x‖ ≤ R.phase) :
    let w := L.amplitude^exponent
    let ell := Real.sqrt w
    let «D» := L.materialWord j i label exponent Δ O Z K frame strength o chart
    (∀ l ∈ label.support, w ≤ L.wavelength i l) →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, ∀ l ∈ label.support,
      ell^k*‖iteratedFDeriv ℝ (k+1) (L.phase i l) x‖ ≤ (R.phaseJet:ℝ)*Δ) →
    PhysicalSourceRowGeometry j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength O Z ell (Δ/2) N
      R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength →
    (∀ x ∈ O, Δ/2 ≤ «D».kernelDet j β u w x) → (∀ x ∈ Z, ∀ k, ‖chart.inclusion x (u k)‖ ≤ R.kernel) →
    R.buffered.words j β u ({«D».blank with seed := 1} : Word) (L.chart i) L.G L.slope L.amplitude N := by
  intro w ell «D» fast phaseJet geo minor kernel
  refine ⟨(half_le_self hd.le).trans hΔ,openO,sample,target,compact,body,zero_lt_one,fast,mass,phase,first,?_,
    geo.immersion,geo.gram,geo.position,fun _ _ v hv ↦ real_inner_self_pos.mpr hv,geo.onto,geo.reading,
    geo.normal,geo.components,geo.rows,geo.frameSmooth,geo.strengthSmooth,inside,minor,kernel,geo.inverse,
    geo.frameJets,unit_material_input O Z K ell N⟩
  intro k h1 hk x hx l hl
  exact (phaseJet k h1 hk x hx l hl).trans_eq (by
    change (R.phaseJet:ℝ)*Δ = (2*(R.phaseJet:ℝ))*(Δ/2)
    ring)

/-- The smooth kernel chart and material phase determine the minor's
continuity. Sampled margins select O, with the whole sampled set and a
positive thickening of K inside it; no all-domain minor reading is needed. -/
theorem MixedPhysicalSite.exists_materialWord_unitGeometry (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (R : MixedInverseRates) (N : ℕ)
    (i : «ι») (label : Row) (exponent Δ : ℝ) (U Z K : Set X) (openU : IsOpen U) (sample : Z ⊆ U)
    (compact : IsCompact K) (body : K ⊆ Z) (hd : 0 < Δ) (hΔ : Δ ≤ 1)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (o : X)
    (chart : KernelAtlasChart (physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength) F o)
    (inChart : Z ⊆ (L.chart i).target) (inKernel : Z ⊆ chart.domain)
    (mass : (∑ l ∈ label.support, |(label l : ℝ)|) ≤ 4)
    (phase : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (L.phase i l) U)
    (first : ∀ x ∈ Z, ∀ l ∈ label.support, ‖fderiv ℝ (L.phase i l) x‖ ≤ R.phase) :
    let w := L.amplitude^exponent
    let ell := Real.sqrt w
    let init := L.materialWord j i label exponent Δ U Z K frame strength o chart
    (∀ l ∈ label.support, w ≤ L.wavelength i l) →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, ∀ l ∈ label.support,
      ell^k*‖iteratedFDeriv ℝ (k+1) (L.phase i l) x‖ ≤ (R.phaseJet:ℝ)*Δ) →
    PhysicalSourceRowGeometry j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength U Z ell (Δ/2) N
      R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength →
    (∀ x ∈ Z, Δ ≤ init.kernelDet j β u w x) → (∀ x ∈ Z, ∀ l, ‖chart.inclusion x (u l)‖ ≤ R.kernel) →
    ∃ (O : Set X) (δ : ℝ), IsOpen O ∧ Z ⊆ O ∧ O ⊆ U ∧ 0 < δ ∧ thickening δ K ⊆ O ∧
      let «D» := L.materialWord j i label exponent Δ O Z K frame strength o chart
      R.buffered.words j β u ({«D».blank with seed := 1} : Word) (L.chart i) L.G L.slope L.amplitude N := by
  intro w ell init fast phaseJet geo measured kernel
  let O₁ := (U ∩ (L.chart i).target) ∩ chart.domain
  have open₁ : IsOpen O₁ := (openU.inter (L.chart i).open_target).inter chart.isOpen_domain
  have keep₁ : Z ⊆ O₁ := fun x hx ↦ ⟨⟨sample hx,inChart hx⟩,inKernel hx⟩
  have toU : O₁ ⊆ U := fun x hx ↦ hx.1.1
  have cont := init.continuousOn_kernelDet j β u w open₁ (fun x hx ↦ hx.2) (fun l hl ↦ (phase l hl).mono toU)
  let O := interior {x | x ∈ O₁ ∧ Δ/2 ≤ init.kernelDet j β u w x}
  have keep : Z ⊆ O := by
    intro x hx
    have nb := open₁.mem_nhds (keep₁ hx)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [nb,(cont.continuousAt nb).tendsto.eventually_const_lt
      ((half_lt_self hd).trans_le (measured x hx))] with y hy hm
    exact ⟨hy,hm.le⟩
  have included (x : X) (hx : x ∈ O) : x ∈ O₁ ∧ Δ/2 ≤ init.kernelDet j β u w x :=
    @interior_subset _ _ {y | y ∈ O₁ ∧ Δ/2 ≤ init.kernelDet j β u w y} _ hx
  have sub : O ⊆ U := fun x hx ↦ (included x hx).1.1.1
  obtain ⟨δ,hδ,pad⟩ := compact.exists_thickening_subset_open isOpen_interior (body.trans keep)
  refine ⟨O,δ,isOpen_interior,keep,sub,hδ,pad,?_⟩
  have geom : PhysicalSourceRowGeometry j L.slope (L.G ∘ ((L.chart i).symm : X → M))
      frame strength O Z ell (Δ/2) N R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength :=
    { geo with
      smooth := geo.smooth.mono sub
      immersion := fun x hx ↦ geo.immersion x (sub hx)
      rowSmooth := geo.rowSmooth.mono sub
      onto := fun x hx ↦ geo.onto x (sub hx)
      reading := fun x hx ↦ geo.reading x (sub hx)
      normal := fun x hx ↦ geo.normal x (sub hx)
      components := fun l ↦ (geo.components l).mono sub
      frameSmooth := geo.frameSmooth.mono sub
      strengthSmooth := geo.strengthSmooth.mono sub }
  exact L.materialWord_unitGeometry j β u R N i label exponent Δ O Z K isOpen_interior keep compact body
    (fun x hx ↦ (included x hx).1.1.2) frame strength o chart (fun x hx ↦ (included x hx).1.2)
    hd hΔ mass (fun l hl ↦ (phase l hl).mono sub) first fast phaseJet geom (fun x hx ↦ (included x hx).2) kernel

section Fees
variable [Fintype «ι»] [T2Space M] [DecidableEq κ]

/-- Both native grid return suppliers use the rates of the buffered word. The
chosen common cap pays simultaneously for their two doubled determinant
reserves. Neither the cell count nor a late choice of background enters it. -/
theorem prepaid_materialWord_unitFees (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (r m d : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) :
    let prices := fun i ↦ (R i).buffered
    let cap := prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m d prices K.buffered
    0 < cap ∧ cap < 1 ∧ ∀ i : Fin 3, ∀ h : ℝ, 0 < h → h ≤ cap →
      let grade := quarticFeedbackBase m d i
      let fast := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β u (prices i) grade d
      let slow := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β u (prices i) grade d (K.buffered.det i)
      fast.1*((2*(K.det i:ℝ))*h^(physicalFeedbackGain r)) ≤ 1 ∧
        slow.1*((2*(K.det i:ℝ))*h^(physicalFeedbackGain r)) ≤ 1 := by
  exact prepaidGridCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m d (fun i ↦ (R i).buffered) K.buffered

/-- The angular reserve and the oscillatory loss of the actual reduced
minor use the same doubled coefficient. All three exponential conditions
are inherited from the original physical feedback window. -/
theorem materialWord_buffered_band {r : ℕ} (P : PhysicalFeedbackParameters n r) (K : NativeGridSeedCosts)
    (i : Fin 3) {h Δ exponent : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (floor : h^P.detLoss ≤ (K.det i:ℝ)*Δ)
    (kind : exponent = blockExponent r ∨ exponent = blockExponent r+2*P.β) :
    let w := h^exponent
    h^(blockExponent r+2*P.β) ≤ w ∧ w ≤ 1 ∧ 0 < Δ/2 ∧
      (h^(blockExponent r+2*P.β))^(1/2:ℝ) ≤ (2*(K.det i:ℝ))*(Δ/2) ∧
      w/(Real.sqrt w*(Δ/2)) ≤ (2*(K.det i:ℝ))*h^(physicalFeedbackGain r) := by
  exact prepaid_nativeGrid_band P hh h₁ (K.buffered.determinant i).property (K.buffered_floor i floor) kind

end Fees

section Phases
variable [Fintype «ι»] [T2Space M] [DecidableEq κ]

/-- For a word whose actual material phases are locally affine in a source
chart, obtain the first and higher phase prices directly from the transition
table of the physical block. The membership is only imposed for the letters
actually present at the given samples. The offset is retained in the field. -/
theorem materialWord_affine_phase_prices (L : Site) (B : TransferBlock) (N : ℕ)
    (paid : CorrectionSourceObservation L.atlas B N) (i : «ι») (label : Row) (Z : Set X) (seen : Z ⊆ L.obs i)
    (src : κ → «ι») (ξ : κ → StrongDual ℝ X) (offset : κ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (cov : ∀ l ∈ label.support, ‖ξ l‖ ≤ C)
    (active : ∀ x ∈ Z, ∀ l ∈ label.support, src l ∈ L.atlas.part.fintsupport ((L.chart i).symm x))
    (material : ∀ x ∈ Z, ∀ l ∈ label.support, L.phase i l =ᶠ[𝓝 x]
      materialAffinePhase L.atlas L.center L.scale (src l) (ξ l) (offset l) ∘ ((L.chart i).symm : X → M))
    {ell Δ : ℝ} (he : 0 ≤ ell) (he₁ : ell ≤ 1) (heΔ : ell ≤ Δ) :
    let T := max 1 (B.transitionPrice:ℝ)
    (∀ x ∈ Z, ∀ l ∈ label.support, ‖fderiv ℝ (L.phase i l) x‖ ≤ C*T) ∧
    ∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, ∀ l ∈ label.support,
      ell^k*‖iteratedFDeriv ℝ (k+1) (L.phase i l) x‖ ≤ (C*T^(N+1))*Δ := by
  intro T
  have hT : 1 ≤ T := le_max_left _ _
  have hBT : (B.transitionPrice:ℝ) ≤ T := le_max_right _ _
  have bound (k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ N+1) (x : X) (hx : x ∈ Z) (l : κ) (hl : l ∈ label.support) :
      ‖iteratedFDeriv ℝ k (L.phase i l) x‖ ≤ C*T^k := by
    have real := paid.affine_phase_jets L.center L.scale L.smallScale i x (seen hx) (src l) (active x hx l hl) (ξ l) (offset l)
    rw [((material x hx l hl).iteratedFDeriv ℝ k).eq_of_nhds]
    exact ((real.2 k h1 hk).2).trans (mul_le_mul (cov l hl) (pow_le_pow_left₀ B.transitionPrice.property hBT k)
      (pow_nonneg B.transitionPrice.property k) hC)
  refine ⟨fun x hx l hl ↦ by simpa only [norm_iteratedFDeriv_one,pow_one] using bound 1 (by omega) (by omega) x hx l hl,?_⟩
  intro k h1 hk x hx l hl
  have powell : ell^k ≤ Δ := (by simpa only [pow_one] using pow_le_pow_of_le_one he he₁ h1 : ell^k ≤ ell).trans heΔ
  have cost := (bound (k+1) (by omega) (by omega) x hx l hl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (Nat.add_le_add_right hk 1)) hC)
  exact (mul_le_mul powell cost (norm_nonneg _) (he.trans heΔ)).trans_eq (mul_comm _ _)

/-- A specified old chart field may be locally affine on its own smooth
material domain. The canonical global extension has the same germ, so the
blocks use the actual extended material phase on all original samples. -/
theorem materialWord_extended_affine_germs (L : Site) («D» : κ → LocalMaterialPhase n M) (wavelength : κ → ℝ)
    (i : «ι») (label : Row) (Z : Set X) (seen : Z ⊆ (L.chart i).target) (src : κ → «ι»)
    (ξ : κ → StrongDual ℝ X) (offset : κ → ℝ)
    (chart : ∀ l ∈ label.support, («D» l).chart = L.chart (src l))
    (affine : ∀ l ∈ label.support, EqOn («D» l).phase (fun z ↦ ξ l z+offset l) («D» l).domain)
    (measured : ∀ x ∈ Z, ∀ l ∈ label.support, (L.chart i).symm x ∈ («D» l).chart.source ∧
      («D» l).chart ((L.chart i).symm x) ∈ («D» l).body) :
    let L' := mixedSiteWithLocalMaterialPhases L «D» wavelength
    ∀ x ∈ Z, ∀ l ∈ label.support, L'.phase i l =ᶠ[𝓝 x]
      materialAffinePhase L'.atlas L'.center L'.scale (src l) (ξ l) (offset l) ∘ ((L'.chart i).symm : X → M) := by
  intro L' x hx l hl
  have hit := measured x hx l hl
  have value := mixedSiteWithLocalMaterialPhases_native_germ L «D» wavelength i l (seen hx) hit.1 hit.2
  have path : ContinuousAt ((«D» l).chart ∘ ((L.chart i).symm : X → M)) x :=
    ((«D» l).chart.continuousOn.continuousAt ((«D» l).chart.open_source.mem_nhds hit.1)).comp
      ((L.chart i).symm.continuousOn.continuousAt ((L.chart i).open_target.mem_nhds (seen hx)))
  have id := ((affine l hl).eventuallyEq_of_mem
    ((«D» l).openDomain.mem_nhds ((«D» l).bodyIn hit.2))).comp_tendsto path.tendsto
  apply value.symm.trans
  have hch := chart l hl
  change (fun y ↦ («D» l).phase ((«D» l).chart ((L.chart i).symm y))) =ᶠ[𝓝 x]
    (fun y ↦ ξ l (L.chart (src l) ((L.chart i).symm y)) + offset l)
  rw [← hch]
  exact id

/-- Pulling the global extension into the actual chart provides smoothness
on its whole target. The sampled transition prices can therefore be used
without differentiating a zero extension across an unbuffered boundary. -/
theorem materialWord_extended_phase_smooth (L : Site) («D» : κ → LocalMaterialPhase n M)
    (wavelength : κ → ℝ) (i : «ι») (l : κ) :
    ContDiffOn ℝ ∞ ((mixedSiteWithLocalMaterialPhases L «D» wavelength).phase i l) (L.chart i).target := by
  intro x hx
  exact (((extendMaterialPhase («D» l)).smooth _).comp x
    (contMDiffAt_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale)
      hx)).contDiffAt.contDiffWithinAt

end Phases

/-- Upper prices increase and the squared Gram reserve decreases when
different members of a finite material menu share the same unit inverse. -/
structure MixedInverseRates.PaidBy (R T : MixedInverseRates) : Prop where
  phase : R.phase ≤ T.phase
  phaseJet : R.phaseJet ≤ T.phaseJet
  shapeJet : R.shapeJet ≤ T.shapeJet
  kernel : R.kernel ≤ T.kernel
  inverse : R.rightInverse ≤ T.rightInverse
  frame : R.frame ≤ T.frame
  strength : R.strength ≤ T.strength
  immersion : (T.immersion:ℝ) ≤ R.immersion
  position : R.position ≤ T.position

/-- Choose the common rates from the finite *preassigned* grades and material
price classes. The common positive squared Gram reserve is given by the
reciprocal of one plus the sum of reciprocal reserves. This also works for
an empty inventory and requires no realized state or cell. -/
theorem exists_prepaid_material_inverseRates {A : Type*} [Fintype A] (menu : A → MixedInverseRates) :
    ∃ R : MixedInverseRates, ∀ i, (menu i).PaidBy R := by
  classical
  let total := fun (v : MixedInverseRates → ℝ≥0) ↦ ∑ i, v (menu i)
  have pays (v : MixedInverseRates → ℝ≥0) (i : A) : v (menu i) ≤ total v :=
    Finset.single_le_sum (f := fun k ↦ v (menu k)) (fun k _ ↦ bot_le) (Finset.mem_univ i)
  let den := 1+∑ i, ((menu i).immersion:ℝ)⁻¹
  have hd : 0 < den := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (menu i).immersion.property).le)
  let R : MixedInverseRates :=
    ⟨total MixedInverseRates.phase,total MixedInverseRates.phaseJet,total MixedInverseRates.shapeJet,
      total MixedInverseRates.kernel,total MixedInverseRates.rightInverse,total MixedInverseRates.frame,
      total MixedInverseRates.strength,⟨1/den,one_div_pos.mpr hd⟩,total MixedInverseRates.position⟩
  refine ⟨R,fun i ↦ ⟨pays _ i,pays _ i,pays _ i,pays _ i,pays _ i,pays _ i,pays _ i,?_,pays _ i⟩⟩
  have lower : ((menu i).immersion:ℝ)⁻¹ ≤ den := (Finset.single_le_sum (s := Finset.univ)
    (f := fun a : A ↦ ((menu a).immersion:ℝ)⁻¹) (fun a _ ↦ (inv_pos.mpr (menu a).immersion.property).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  change 1/den ≤ ((menu i).immersion:ℝ)
  apply (div_le_iff₀ hd).mpr
  simpa only [mul_inv_cancel₀ (menu i).immersion.property.ne'] using
    mul_le_mul_of_nonneg_left lower (menu i).immersion.property.le

section Grid
variable [Fintype «ι»] [T2Space M] [DecidableEq κ]
variable {Cut : Type*} [Fintype Cut]

/-- A material patch specifies a physical window and its actual kernel chart.
The frame, strength, coordinate center and carrier band can depend on the
cell and the integer word. No row operator or phase array is a separate
patch field. -/
structure MaterialWordPatch (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X) (i : «ι»)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (q : ℕ) where
  exponent : ℝ
  determinant : ℝ
  domain : Set X
  samples : Set X
  body : Set X
  frame : X → E q →L[ℝ] Y
  strength : X → E q →L[ℝ] E q
  center : X
  kernel : KernelAtlasChart (physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength) F center

def MaterialWordPatch.cell {L : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X} {i : «ι»}
    (P : MaterialWordPatch L j i F q) (label : Row) (O : Set X) : Word :=
  L.materialWord j i label P.exponent P.determinant O P.samples P.body P.frame P.strength P.center P.kernel

/-- Every numerical measurement in this proposition is taken on the
original samples. The geometry is supplied by the physical comparison on
the domain of the fixed patch. The measured determinant is the actual
minor of the site phases for the present integer label. -/
def MaterialWordPatch.Measured {L : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X} {i : «ι»}
    (P : MaterialWordPatch L j i F q) (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (N : ℕ) (label : Row) : Prop :=
  let w := L.amplitude^P.exponent
  let ell := Real.sqrt w
  let «D» := P.cell label P.domain
  IsOpen P.domain ∧ P.samples ⊆ P.domain ∧ IsCompact P.body ∧ P.body ⊆ P.samples ∧
  0 < P.determinant ∧ P.determinant ≤ 1 ∧ P.samples ⊆ (L.chart i).target ∧ P.samples ⊆ P.kernel.domain ∧
  (∀ l ∈ label.support, ContDiffOn ℝ ∞ (L.phase i l) P.domain) ∧
  (∀ x ∈ P.samples, ∀ l ∈ label.support, ‖fderiv ℝ (L.phase i l) x‖ ≤ R.phase) ∧
  (∀ l ∈ label.support, w ≤ L.wavelength i l) ∧
  (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ P.samples, ∀ l ∈ label.support,
    ell^k*‖iteratedFDeriv ℝ (k+1) (L.phase i l) x‖ ≤ (R.phaseJet:ℝ)*P.determinant) ∧
  PhysicalSourceRowGeometry j L.slope (L.G ∘ ((L.chart i).symm : X → M)) P.frame P.strength P.domain P.samples ell
    (P.determinant/2) N R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength ∧
  (∀ x ∈ P.samples, P.determinant ≤ «D».kernelDet j β u w x) ∧
  ∀ x ∈ P.samples, ∀ l, ‖P.kernel.inclusion x (u l)‖ ≤ R.kernel

theorem MaterialWordPatch.Measured.enlarge {L : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X} {i : «ι»}
    {P : MaterialWordPatch L j i F q} {β : Module.Basis J ℝ (StrongDual ℝ X)} {u : Module.Basis J ℝ F}
    {R T : MixedInverseRates} {N : ℕ} {label : Row} (measured : P.Measured β u R N label) (paid : R.PaidBy T) :
    P.Measured β u T N label := by
  obtain ⟨op,seen,compact,body,hd,hΔ,chart,kernel,phase,first,fast,jets,geo,det,cols⟩ := measured
  refine ⟨op,seen,compact,body,hd,hΔ,chart,kernel,phase,
    fun x hx l hl ↦ (first x hx l hl).trans paid.phase,fast,
    fun k one hk x hx l hl ↦ (jets k one hk x hx l hl).trans (mul_le_mul_of_nonneg_right (show (R.phaseJet:ℝ) ≤ T.phaseJet from paid.phaseJet) hd.le),
    ?_,det,fun x hx l ↦ (cols x hx l).trans paid.kernel⟩
  exact {geo with
    gram := fun x hx v ↦ (mul_le_mul_of_nonneg_right paid.immersion (sq_nonneg _)).trans (geo.gram x hx v)
    position := fun k hk x hx ↦ (geo.position k hk x hx).trans paid.position
    rows := fun k one hk x hx ↦ (geo.rows k one hk x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show (R.shapeJet:ℝ) ≤ T.shapeJet from paid.shapeJet) (by norm_num)) (half_pos hd).le)
    inverse := fun x hx ↦ (geo.inverse x hx).trans paid.inverse
    frameJets := fun k hk x hx ↦ ⟨((geo.frameJets k hk x hx).1.trans paid.frame),
      ((geo.frameJets k hk x hx).2.trans paid.strength)⟩}

theorem MaterialWordPatch.Measured.unitBlank {L : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X} {i : «ι»}
    {P : MaterialWordPatch L j i F q} {β : Module.Basis J ℝ (StrongDual ℝ X)} {u : Module.Basis J ℝ F}
    {R : MixedInverseRates} {N : ℕ} {label : Row} (h : P.Measured β u R N label)
    (mass : (∑ l ∈ label.support, |(label l : ℝ)|) ≤ 4) :
    ∃ (O : Set X) (δ : ℝ), IsOpen O ∧ P.samples ⊆ O ∧ O ⊆ P.domain ∧ 0 < δ ∧ thickening δ P.body ⊆ O ∧
      R.buffered.words j β u ({(P.cell label O).blank with seed := 1} : Word) (L.chart i) L.G L.slope L.amplitude N := by
  obtain ⟨openO,sample,compact,body,hd,hΔ,target,inKernel,phase,first,fast,jets,geometry,det,columns⟩ := h
  exact L.exists_materialWord_unitGeometry j β u R N i label P.exponent P.determinant P.domain P.samples P.body openO
    sample compact body hd hΔ P.frame P.strength P.center P.kernel target inKernel mass phase first fast jets geometry det columns

/-- Build every geometric premise at the exact index used by the grid
source. The sign representative and the four-letter bound come from the
original folded support. For labels outside the selected finite set no
numerical assumption is imposed and the original patch domain suffices. -/
theorem exists_materialGrid_unitBlanks (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (R : MixedInverseRates) (N : ℕ)
    (origin : Cut → «ι») (P : Cut → Finset κ) (active : Cut → Set X)
    (U V W : MixedPhysicalWeight κ n M) (stage : Fin 3)
    (patch : ∀ c : Cut, Row → MaterialWordPatch L j (origin c) F q) :
    let f := fun c ↦ L.forcing U V W stage (origin c)
    let selected := fun c ↦ selectedReturnWordSet (P c) (stage.val+2) (active c) (f c)
    (∀ c m, m ∈ selected c → (patch c m).Measured β u R N m) →
    (∀ c m, m ∈ selected c → active c ⊆ (patch c m).samples) →
    ∃ (domain : Cut → Row → Set X) (buffer : Cut → Row → ℝ),
      let geometry := fun c m ↦ (patch c m).cell m (domain c m)
      let words := mixedGridWord L selected origin geometry
      (∀ c m, m ∈ selected c → 0 < buffer c m ∧ thickening (buffer c m) (patch c m).body ⊆ domain c m ∧
        active c ⊆ domain c m) ∧ ∀ a,
        R.buffered.words j β u ({(words a).blank with seed := 1} : Word)
          (L.chart (words a).source) L.G L.slope L.amplitude N := by
  classical
  intro f selected measured activeIn
  have get (c : Cut) (m : Row) (hit : m ∈ selected c) :=
    (measured c m hit).unitBlank (by
      apply (selectedReturnWordSet_spec hit).2.2.1.trans
      exact_mod_cast (show stage.val+2 ≤ 4 by omega))
  let domain := fun c m ↦ if hit : m ∈ selected c then (get c m hit).choose else (patch c m).domain
  let buffer := fun c m ↦ if hit : m ∈ selected c then (get c m hit).choose_spec.choose else 0
  refine ⟨domain,buffer,?_⟩
  intro geometry words
  constructor
  · intro c m hit
    have b := (get c m hit).choose_spec.choose_spec
    simpa only [domain,buffer,dif_pos hit] using And.intro b.2.2.2.1 (And.intro b.2.2.2.2.1 ((activeIn c m hit).trans b.2.1))
  · intro a
    let c := mixedGridCell selected a
    let m := mixedGridLabel selected a
    have hit : m ∈ selected c := (mixedGridIndex selected a).2.property
    have b := (get c m hit).choose_spec.choose_spec
    change R.buffered.words j β u ({((patch c m).cell m (domain c m)).blank with seed := 1} : Word)
      (L.chart (origin c)) L.G L.slope L.amplitude N
    rw [show domain c m = (get c m hit).choose from dif_pos hit]
    exact b.2.2.2.2.2

/-- Replace the unit slots and their unit price by the covectors built from
the actual three lower weights. The new word retains the geometric chart,
the halved determinant, the original stress row and the two material
coordinates of each carrier. -/
theorem MaterialWordPatch.Measured.prepaid_folded {L : Site} {j : S ≃ₗ[ℝ] SymmetricSquare X} {i : «ι»}
    {P : MaterialWordPatch L j i F q} {β : Module.Basis J ℝ (StrongDual ℝ X)} {u : Module.Basis J ℝ F}
    {R : MixedInverseRates} {N : ℕ} {label : Row} (measured : P.Measured β u R N label)
    (mass : (∑ l ∈ label.support, |(label l : ℝ)|) ≤ 4) :
    ∃ (O : Set X) (δ : ℝ), IsOpen O ∧ P.samples ⊆ O ∧ 0 < δ ∧ thickening δ P.body ⊆ O ∧
      let «D» := P.cell label O
      ∀ (U V W : MixedPhysicalWeight κ n M) (stage : Fin 3) (mask : X → ℝ)
        (cut primary second third : ForcingSeedRate) (τ : ℝ), 0 ≤ τ →
        (∀ y ∈ O, y ∉ P.body → mask y = 0) → L.amplitude^P.exponent ≤ 1 →
        (∀ z ∈ P.samples, MixedCellPointTables «D» L U V W stage N mask cut primary second third τ z) →
        R.buffered.words j β u («D».prepaidMaterialCell j L U V W stage mask N cut primary second third τ)
          (L.chart i) L.G L.slope L.amplitude N := by
  obtain ⟨O,δ,op,sample,_,hd,pad,raw⟩ := measured.unitBlank mass
  refine ⟨O,δ,op,sample,hd,pad,?_⟩
  intro «D» U V W stage mask cut primary second third τ hτ off width table
  exact «D».prepaidMaterialCell_geometry j β u L R.buffered U V W stage N mask cut primary second third τ hτ raw off width table

end Grid
end CriticalEmbedding.Convergence
