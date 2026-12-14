import CriticalEmbedding.Feedback.PhysicalHistoryMean

/-! A single physical node before angular averaging. The offset is
computed at the observer, and the density contains the angular law,
the actual intensity and the centre Jacobian exactly once. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace




variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
local notation "table" => (G.table pol)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator
local notation "input" => (fun q : Fin (degree+1) ↦ (history (degree-q.val)).2)



def historyNode (a : I) (d : Pos) (x : X) (θ : Kθ) (z : X) : ChartForm X :=
  (G.weights a x θ : ℝ) •
    (((G.plan a).family (d:ℝ) x).reweight (G.historyWeight pol T C degree a d x)).chartMean
      (site.chart i) θ z

def historyDensity (a : I) (d : Pos) (x : X) (θ : Kθ) : ℝ :=
  let L := G.mother pol a
  (L.siteIntensity (G.historyIntensity pol T C degree d) x * G.jacobian a x) *
    (G.weights a x θ : ℝ)

def observedSlots (a : I) (d : Pos)
    (m : PolynomialMark (Fin (G.menu a).size) n (criticalDim n)) (y : X) : ChartForm X :=
  let U := G.menu a
  normalMeanStressReader «D».stress («D».ofNativeSlots
    (fun j : Fin n × Fin n => m.cutSlot U.cutoff U.coordinate U.grade U.multi
      (G.radius a d) y (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)))

theorem history_node_slots (a : I) (d : Pos) (hd : (d:ℝ) ≤ (G.plan a).cap)
    (x : X) (active : x ∈ (G.plan a).tube.centerWindow)
    (nn : ∀ θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    (θ : Kθ) (z : X) (hz : z ∈ (site.chart i).target) :
    G.historyNode pol T C degree a d x θ z =
    G.historyDensity pol T C degree a d x θ •
      G.observedSlots a d ((G.menu a).mark θ ((d:ℝ),x)) (siteOffset d z x) := by
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let Y := (G.plan a).family (d:ℝ) x
  let B := physicalHermitianMeanTensor (Y.realPosition θ) (Y.imagPosition θ)
  let m := (G.menu a).mark θ ((d:ℝ),x)
  let y := siteOffset d z x
  have loc : x+(d:ℝ) • y = z := by
    unfold y siteOffset
    rw [smul_inv_smul₀ d.property.ne']
    abel
  have seen : x+(d:ℝ) • y ∈ (site.chart i).target := loc.symm ▸ hz
  have slots : «D».nativeSlotMap (m.weight • «D».readGlobalMeanTensor B z) =
      fun j : Fin n × Fin n => m.cutSlot (G.menu a).cutoff (G.menu a).coordinate (G.menu a).grade
        (G.menu a).multi (G.radius a d) y (nativeSlotBasis n j.1) (nativeSlotBasis n j.2) := by
    funext j
    change m.weight * «D».readGlobalMeanTensor B z
      («D».stress.symm (symmetricSquareProduct X (nativeSlotBasis n j.1) (nativeSlotBasis n j.2))) = _
    have entry := (G.plan a).actual_slot («D» := «D») ⟨d.property,hd⟩ active y
      (nativeSlotBasis n j.1) (nativeSlotBasis n j.2) θ seen
    dsimp only at entry
    rw [loc] at entry
    exact entry
  have actual : Y.chartMean (site.chart i) θ z =
      normalMeanStressReader «D».stress («D».readGlobalMeanTensor B z) := by
    ext u v
    exact («D».readGlobalMeanTensor_slot B z u v).symm
  have raw : G.observedSlots a d m y = m.weight • Y.chartMean (site.chart i) θ z := by
    unfold observedSlots
    dsimp only
    rw [← slots,«D».ofNativeSlots_read,map_smul,actual]
  have factor : (G.weights a x θ : ℝ) * G.historyWeight pol T C degree a d x θ =
      G.historyDensity pol T C degree a d x θ * m.weight := by
    let L := G.mother pol a
    let t := G.historyIntensity pol T C degree d
    change (G.weights a x θ : ℝ) * ((L.siteIntensity t x * G.jacobian a x) *
      (if x ∈ (G.plan a).tube.centerWindow then m.weight else 0)) =
        (L.siteIntensity t x * G.jacobian a x * (G.weights a x θ : ℝ)) * m.weight
    rw [if_pos active]
    ring
  unfold historyNode
  rw [GlobalSamplingPrimary.chartMean_reweight _ _ nn,smul_smul,factor]
  exact (smul_smul _ _ _).symm.trans
    (congrArg (fun A => G.historyDensity pol T C degree a d x θ • A) raw.symm)

#print axioms history_node_slots

/-- Outside the actual scaled support the germ and its first derivative
vanish. This also covers the boundary of the active material window. -/
theorem observed_slots_zero (a : I) (d : Pos)
    (m : PolynomialMark (Fin (G.menu a).size) n (criticalDim n)) (y : X)
    (off : G.radius a d • y ∉ tsupport (G.menu a).cutoff) :
    G.observedSlots a d m y = 0 := by
  let U := G.menu a
  let ρ := G.radius a d
  let amp := m.chartAmplitude U.cutoff U.coordinate U.grade U.multi true
  have outside : ∀ᶠ w in 𝓝 y, ρ • w ∉ tsupport U.cutoff :=
    ((continuous_const_smul ρ : Continuous (fun w : X => ρ • w)).continuousAt (x:=y)).preimage_mem_nhds
      ((isClosed_tsupport U.cutoff).isOpen_compl.mem_nhds off)
  have vanish (im : Bool) : amp im ρ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [outside] with w hw
    simp [amp,PolynomialMark.chartAmplitude,image_eq_zero_of_notMem_tsupport hw]
  have slots : (fun j : Fin n × Fin n => m.cutSlot U.cutoff U.coordinate U.grade U.multi
      ρ y (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)) = 0 := by
    funext j
    change m.weight * kernel m.frequency (amp false ρ) (amp true ρ) m.width y
      (nativeSlotBasis n j.1) (nativeSlotBasis n j.2) = 0
    simp [kernel,realRow,imagRow,envelopeRow,(vanish false).fderiv_eq (𝕜:=ℝ),
      (vanish true).fderiv_eq (𝕜:=ℝ),(vanish false).eq_of_nhds,(vanish true).eq_of_nhds]
  change normalMeanStressReader «D».stress («D».ofNativeSlots
    (fun j : Fin n × Fin n => m.cutSlot U.cutoff U.coordinate U.grade U.multi
      ρ y (nativeSlotBasis n j.1) (nativeSlotBasis n j.2))) = _
  rw [slots,map_zero,map_zero]

#print axioms observed_slots_zero

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
