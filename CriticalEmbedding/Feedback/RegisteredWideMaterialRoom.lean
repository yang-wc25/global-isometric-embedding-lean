import CriticalEmbedding.Feedback.RegisteredPaidAngularCover
import CriticalEmbedding.Feedback.PhysicalHaarCover

/-! The original columns on the same wide room. The host has more domain
than the measured room; changing the domain is not a change of the mark,
the pulse, the angle, the two ground covectors or the Gaussian mass. -/

noncomputable section
open Set Function Manifold MeasureTheory Module GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology InnerProductSpace ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04
open _root_.CriticalEmbedding.Endpoint Convergence
open _root_.CriticalEmbedding.Endpoint.PhysicalAngles
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 7500

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  (R N : NormalMeanChart S k F e σ)
local notation "Point" => CriticalEmbedding.E n

section Restrict
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {basis : Basis (Fin n) ℝ Point} {ξ : Point × Z → StrongDual ℝ Point} {o : Point × Z}

/-- Restrict only the physical guard. In particular the field equations
for frequency, both ground covectors and Hessian are global identities. -/
def registeredRestrictedAngular
    (same : N.stress = R.stress) (met : R.metric = N.metric) (row : R.row = N.row)
    (G : NativeAngularField (Z:=Z) N basis (fderiv ℝ N.row) ξ o) (here : o.1 ∈ R.domain) :
    NativeAngularField (Z:=Z) R basis (fderiv ℝ R.row) ξ o where
  guard := G.guard ∩ Prod.fst ⁻¹' R.domain
  isOpen_guard := G.isOpen_guard.inter (R.openDomain.preimage continuous_fst)
  anchor := ⟨G.anchor,here⟩
  inDomain _ hp := hp.2
  right := G.right
  left := G.left
  hessian := G.hessian
  face := G.face.mono inter_subset_left
  smoothRight i := (G.smoothRight i).mono inter_subset_left
  smoothLeft i := (G.smoothLeft i).mono inter_subset_left
  smoothHessian := G.smoothHessian.mono inter_subset_left
  physical := by
    intro p hp
    rw [← same,met,row]
    exact G.physical p hp.1

end Restrict

def registeredNativeCoordinates {d : ℕ} (dim : d = n) :
    CriticalEmbedding.E d ≃ₗᵢ[ℝ] Point := by
  subst d
  exact LinearIsometryEquiv.refl ℝ _


/-- The selected non-radial packet, indexed by the original host labels. -/
def registeredWideMaterialRoom {Host : Type*} {s : ℕ}
  (same : N.stress = R.stress) (met : R.metric = N.metric) (row : R.row = N.row)
  (ground : ∀ z ∈ R.domain, N.groundVector z = R.groundVector z)
  (y : R.domain) (basis : Basis (Fin n) ℝ Point)
  (μ : ∀ d, Measure (NativeMarkSource 96 d)) [∀ d, (μ d).IsAddHaarMeasure]
  (K : ∀ d, Set (NativeMarkSource 96 d)) (compact : ∀ d, IsCompact (K d))
  (positive : 0 < s) (sheet : Fin s → Host) (arity : Fin s → ℕ)
  (freq : ∀ j, Point × NativeMarkSource 96 (arity j) → StrongDual ℝ Point)
  (shift : ∀ j, Point → NativeMarkSource 96 (arity j))
  (G : ∀ j, NativeAngularField (Z:=NativeMarkSource 96 (arity j)) N basis (fderiv ℝ N.row)
    (freq j) (y.val,shift j y.val))
  (ρ : ℝ) (pos : 0 < ρ)
  (live : ∀ j, 0 < (compactMaterialHaar (K (arity j)) (μ (arity j))).real univ)
  (reg : ∀ j, ContDiffOn ℝ ∞ (shift j) R.domain)
  (inside : ∀ j, ∀ z ∈ R.domain, ∀ θ : K (arity j),
    (z,shift j z + ρ • θ.val) ∈ (G j).guard)
  (chart : KernelAtlasChart R.row (R.row y.val).ker y.val)
  (domain : R.domain ⊆ chart.domain)
  (dim : finrank ℝ (R.row y.val).ker = n) :
    MaterialHaarRoom (fun _ : Host => μ) (fun _ : Host => K) R y.val := by
  let mark := fun (j : Fin s) => registeredAngularMark (body:=K (arity j)) R N
    (G j) (shift j) (ContinuousLinearMap.id ℝ _) ρ
  have columns (j : Fin s) :
      (∀ z ∈ R.domain, Integrable (fun θ => R.primaryIntegrand z (mark j z θ))
        (compactMaterialHaar (K (arity j)) (μ (arity j)))) ∧
      ContDiffOn ℝ ∞ (fun z => R.primaryColumn z
        (compactMaterialHaar (K (arity j)) (μ (arity j))) (mark j z)) R.domain := by
    letI : IsFiniteMeasure (compactMaterialHaar (K (arity j)) (μ (arity j))) :=
      (compactMaterialHaar_spec _ _ (compact (arity j))).1
    exact registered_angular_column R N same ground (compact (arity j))
      (compactMaterialHaar (K (arity j)) (μ (arity j))) (G j) (shift j)
      (ContinuousLinearMap.id ℝ _) ρ (reg j) (inside j)
  let frame := (stdOrthonormalBasis ℝ (R.row y.val).ker).repr
  exact {
    count := s
    positiveCount := positive
    sheet := sheet
    arity := arity
    mark := mark
    graph := chart
    coordinates := (frame.trans (registeredNativeCoordinates dim)).toContinuousLinearEquiv
    window := R.domain
    openWindow := R.openDomain
    atCenter := y.property
    basis := basis
    samplingRadius := ρ
    radius_pos := pos
    original := fun j => {
      anchor := (y.val,shift j y.val)
      frequency := freq j
      angular := registeredRestrictedAngular R N same met row (G j) y.property
      offset := shift j
      offsetSmooth := reg j
      inside := fun z hz θ => ⟨inside j z hz θ,hz⟩
      realizes := fun _ _ _ => rfl
    }
    inGraph := domain
    inDomain := Subset.rfl
    mass := by
      intro j
      apply pos_of_ne_zero
      intro dead
      have h := live j
      change 0 < ((compactMaterialHaar (K (arity j)) (μ (arity j))) univ).toReal at h
      rw [dead, ENNReal.toReal_zero] at h
      exact lt_irrefl _ h
    integrable := fun z hz j => (columns j).1 z hz
    regular := fun j => (columns j).2
  }

variable {Host : Type*} {s : ℕ}
  (same : N.stress = R.stress) (met : R.metric = N.metric) (row : R.row = N.row)
  (ground : ∀ z ∈ R.domain, N.groundVector z = R.groundVector z)
  (y : R.domain) (basis : Basis (Fin n) ℝ Point)
  (μ : ∀ d, Measure (NativeMarkSource 96 d)) [∀ d, (μ d).IsAddHaarMeasure]
  (K : ∀ d, Set (NativeMarkSource 96 d)) (compact : ∀ d, IsCompact (K d))
  (positive : 0 < s) (sheet : Fin s → Host) (arity : Fin s → ℕ)
  (freq : ∀ j, Point × NativeMarkSource 96 (arity j) → StrongDual ℝ Point)
  (shift : ∀ j, Point → NativeMarkSource 96 (arity j))
  (G : ∀ j, NativeAngularField (Z:=NativeMarkSource 96 (arity j)) N basis (fderiv ℝ N.row)
    (freq j) (y.val,shift j y.val))
  (ρ : ℝ) (pos : 0 < ρ)
  (live : ∀ j, 0 < (compactMaterialHaar (K (arity j)) (μ (arity j))).real univ)
  (reg : ∀ j, ContDiffOn ℝ ∞ (shift j) R.domain)
  (inside : ∀ j, ∀ z ∈ R.domain, ∀ θ : K (arity j),
    (z,shift j z + ρ • θ.val) ∈ (G j).guard)
  (chart : KernelAtlasChart R.row (R.row y.val).ker y.val)
  (domain : R.domain ⊆ chart.domain)
  (dim : finrank ℝ (R.row y.val).ker = n)

/-- The symbol and physical graph are unchanged on *every* translated
angle, not only on the compact integration body. -/
theorem registered_wide_material_source
    (projected : chart.coordinates = (R.row y.val).ker.orthogonalProjectionOnto) :
    let packet := registeredWideMaterialRoom R N same met row ground y basis μ K compact
      positive sheet arity freq shift G ρ pos live reg inside chart domain dim
    packet.window = R.domain ∧ packet.graph = chart ∧
    ‖packet.graph.coordinates‖ ≤ 1 ∧ ‖packet.coordinates.toContinuousLinearMap‖ ≤ 1 ∧
    packet.samplingRadius = ρ ∧ packet.count = s ∧
    ∀ j : Fin s, packet.sheet j = sheet j ∧ packet.arity j = arity j ∧
      (∀ z, HEq ((packet.original j).offset z) (shift j z)) ∧
      (∀ z ∈ R.domain, packet.originalCovectors z j =
        N.primaryColumn z (compactMaterialHaar (K (arity j)) (μ (arity j)))
          (registeredAngularMark N N (G j) (shift j) (ContinuousLinearMap.id ℝ _) ρ z)) ∧
      (∀ z (v : NativeMarkSource 96 (packet.arity j)) (t : NativeMarkSource 96 (arity j)),
        HEq v t →
        (packet.original j).frequency (z,v) = freq j (z,t) ∧
        (packet.original j).angular.right (z,v) = (G j).right (z,t) ∧
        (packet.original j).angular.left (z,v) = (G j).left (z,t) ∧
        (packet.original j).angular.hessian (z,v) = (G j).hessian (z,t)) := by
  intro packet
  refine ⟨rfl,rfl,?_,?_,rfl,rfl,?_⟩
  · change ‖chart.coordinates‖ ≤ 1
    rw [projected]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact (R.row y.val).ker.norm_orthogonalProjectionOnto_apply_le _
  · let frame := (stdOrthonormalBasis ℝ (R.row y.val).ker).repr
    let read := frame.trans (registeredNativeCoordinates dim)
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact (read.norm_map w).le
  · intro j
    refine ⟨rfl,rfl,(fun _ => HEq.rfl),?_,?_⟩
    · intro z hz
      let law := compactMaterialHaar (K (arity j)) (μ (arity j))
      let θ₀ := registeredAngularMark (body:=K (arity j)) R N (G j)
        (shift j) (ContinuousLinearMap.id ℝ _) ρ z
      change R.primaryColumn z law θ₀ = _
      unfold NormalMeanChart.primaryColumn
      refine integral_congr_ae (ae_of_all _ (fun θ => ?_))
      dsimp only [θ₀,registeredAngularMark]
      rw [R.complexColumnMark_value,N.complexColumnMark_value]
      simp only [NormalMeanChart.groundEnergy,ground z hz,same]
    intro z v t h
    have eqn : (v : NativeMarkSource 96 (arity j)) = t := eq_of_heq h
    subst t
    exact ⟨rfl,rfl,rfl,rfl⟩

include compact positive live reg inside same ground in
/- Read the signed test for the actual selected addresses on the
product law. Each unused factor is integrated out exactly once. -/
private theorem wide_center_from_product
    (B γ : ℝ)
    (signed :
      let law := fun j => compactMaterialHaar (K (arity j)) (μ (arity j))
      let pt := fun j (θ : K (arity j)) => (y.val,shift j y.val + ρ • θ.val)
      let old := fun j θ => N.complexColumnMark y.val (freq j (pt j θ))
        ((G j).right (pt j θ) 0) ((G j).right (pt j θ) 1) ((G j).gaussianMass (pt j θ))
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        [MeasurableSpace P] [BorelSpace P] {body : Set P}
        (weights : Fin s → Measure body)
        (key : ∀ j, body → K (arity j))
        (ξ : Fin s → body → StrongDual ℝ Point)
        (β : Fin s → body → Fin 2 → StrongDual ℝ Point)
        (mass : Fin s → body → ℝ),
      (∀ j,MeasurePreserving (key j) (weights j) (law j)) →
      (∀ j θ, N.primaryIntegrand y.val
        (N.complexColumnMark y.val (ξ j θ) (β j θ 0) (β j θ 1) (mass j θ)) =
        N.primaryIntegrand y.val (old j (key j θ))) →
      let m := fun j θ => R.complexColumnMark y.val (ξ j θ) (β j θ 0) (β j θ 1) (mass j θ)
      let H := fun j => R.primaryColumn y.val (weights j) (m j)
      (∀ j, H j = N.primaryColumn y.val (law j) (old j)) ∧
      ∃ (chart : KernelAtlasChart N.row (N.row y.val).ker y.val)
        (_ : y.val ∈ chart.domain) (d : ℕ) (reader : (N.row y.val).ker ≃L[ℝ] CriticalEmbedding.E d),
      let raw₀ := fun _ : Fin s ↦ (H,nativeMeanGraphRead N chart reader y.val,(1:ℝ),(1:ℝ))
      ‖raw₀‖ ≤ B ∧ ∀ i : Fin s, ∀ u : CriticalEmbedding.E d, ‖u‖ = 1 →
        let p := raw₀ i
        ∃ j, γ ≤ inner ℝ (p.2.1 (p.1 j)) u) :
    let law := fun j => compactMaterialHaar (K (arity j)) (μ (arity j))
    let mark := fun j => registeredAngularMark (body:=K (arity j)) R N
      (G j) (shift j) (ContinuousLinearMap.id ℝ _) ρ
    let H := fun j => R.primaryColumn y.val (law j) (mark j y.val)
    ∃ (chart : KernelAtlasChart N.row (N.row y.val).ker y.val)
      (_ : y.val ∈ chart.domain) (d : ℕ) (reader : (N.row y.val).ker ≃L[ℝ] CriticalEmbedding.E d),
      ‖nativeMeanGraphRead N chart reader y.val‖ ≤ B ∧
      ∀ v : CriticalEmbedding.E d, ‖v‖ = 1 → ∃ j, γ ≤ inner ℝ
        (nativeMeanGraphRead N chart reader y.val (H j)) v := by
  intro law mark H
  let bodies := fun j => K (arity j)
  let laws := fun j => μ (arity j)
  let weights := materialAngleLaw laws bodies
  let key := sheetRead bodies
  let pt := fun j (θ : univ.pi bodies) => (y.val,shift j y.val + ρ • (key j θ).val)
  have mass (j : Fin s) : 0 < law j univ := by
    apply pos_of_ne_zero
    intro dead
    have h : 0 < (law j univ).toReal := live j
    rw [dead,ENNReal.toReal_zero] at h
    exact lt_irrefl _ h
  have track (j : Fin s) : MeasurePreserving (key j) (weights j) (law j) :=
    ⟨sheet_read_measurable bodies j,material_angle_projection laws bodies
      (fun i => compact (arity i)) mass j⟩
  obtain ⟨_,old,here,d,read,price,test⟩ := signed weights key
    (fun j θ => freq j (pt j θ)) (fun j θ => (G j).right (pt j θ))
    (fun j θ => (G j).gaussianMass (pt j θ)) track (fun _ _ => rfl)
  let output := fun j => R.primaryColumn y.val (weights j) (fun θ => mark j y.val (key j θ))
  have eqn : output = H := by
    funext j
    letI : IsFiniteMeasure (law j) := (compactMaterialHaar_spec _ _ (compact (arity j))).1
    have ok : Integrable (fun θ => R.primaryIntegrand y.val (mark j y.val θ)) (law j) :=
      (registered_angular_column R N same ground (compact (arity j)) (law j) (G j)
        (shift j) (ContinuousLinearMap.id ℝ _) ρ (reg j) (inside j)).1 y.val y.property
    change R.primaryColumn y.val (weights j) (fun θ => mark j y.val (key j θ)) =
      R.primaryColumn y.val (law j) (mark j y.val)
    unfold NormalMeanChart.primaryColumn
    rw [← (track j).map_eq] at ok ⊢
    rw [integral_map (track j).measurable.aemeasurable ok.aestronglyMeasurable] <;> rfl
  obtain ⟨_,paid,_,direction⟩ := measured_template_center positive (Equiv.refl (Fin s)) le_rfl
    output (nativeMeanGraphRead N old read y.val) B γ price test
  refine ⟨old,here,d,read,paid,?_⟩
  rw [←eqn]
  exact direction


/-- Prepay before the owner and the state. Apply this after choosing the
actual addresses once, not by choosing a second family for visibility. -/
theorem registered_wide_material_price
    (tensor : S ≃ₗ[ℝ] SymmetricSquare Point)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q:S, q ≠ 0 → 0 < metric q q)
    (fee bound volumeFee B γ : ℝ) (vol : 0 < volumeFee) (budget : 0 ≤ B)
    (margin : 0 < γ) :
    let γ₀ := γ/(1+B*‖metric.toContinuousLinearMap‖)
    ∃ cap > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ 1 ∧
    ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
      [ChartedSpace Point M] [IsManifold 𝓘(ℝ,Point) ∞ M]
      {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Point} {σ : ℝ}
      (R N : NormalMeanChart S k F e σ) {Host : Type*} {s : ℕ}
      (same : N.stress = R.stress) (met : R.metric = N.metric) (row : R.row = N.row)
      (ground : ∀ z ∈ R.domain, N.groundVector z = R.groundVector z)
      (y : R.domain) (basis : Basis (Fin n) ℝ Point)
      (μ : ∀ d, Measure (NativeMarkSource 96 d)) [∀ d, (μ d).IsAddHaarMeasure]
      (K : ∀ d, Set (NativeMarkSource 96 d)) (compact : ∀ d, IsCompact (K d))
      (positive : 0 < s) (sheet : Fin s → Host) (arity : Fin s → ℕ)
      (freq : ∀ j, Point × NativeMarkSource 96 (arity j) → StrongDual ℝ Point)
      (shift : ∀ j, Point → NativeMarkSource 96 (arity j))
      (G : ∀ j, NativeAngularField (Z:=NativeMarkSource 96 (arity j)) N basis (fderiv ℝ N.row)
        (freq j) (y.val,shift j y.val))
      (ρ : ℝ) (pos : 0 < ρ)
      (live : ∀ j, 0 < (compactMaterialHaar (K (arity j)) (μ (arity j))).real univ)
      (reg : ∀ j, ContDiffOn ℝ ∞ (shift j) R.domain)
      (inside : ∀ j, ∀ z ∈ R.domain, ∀ θ : K (arity j),
        (z,shift j z + ρ • θ.val) ∈ (G j).guard),
    finrank ℝ S = finrank ℝ (CriticalEmbedding.E k) + n →
    R.stress = tensor → (∀ z ∈ R.domain, R.metric z = metric) → y.val ∈ N.domain →
    (∀ z ∈ R.domain, ∃ A : CriticalEmbedding.E k →L[ℝ] S,
      (R.row z).comp A = ContinuousLinearMap.id ℝ (CriticalEmbedding.E k) ∧ ‖A‖ ≤ bound) →
    (∀ d, (0:NativeMarkSource 96 d) ∈ K d) →
    (∀ j, (compactMaterialHaar (K (arity j)) (μ (arity j))).real univ ≤ volumeFee) →
    (∀ j, ∀ z ∈ R.domain, ∀ θ : K (arity j),
      let slot := registeredAngularSlot (body:=K (arity j)) R N (G j) (shift j) (ContinuousLinearMap.id ℝ _) ρ
      ‖slot z θ‖ ≤ fee ∧ ‖slot z θ-slot y.val θ‖ ≤ δ) →
    (
      let law := fun j => compactMaterialHaar (K (arity j)) (μ (arity j))
      let pt := fun j (θ : K (arity j)) => (y.val,shift j y.val + ρ • θ.val)
      let old := fun j θ => N.complexColumnMark y.val (freq j (pt j θ))
        ((G j).right (pt j θ) 0) ((G j).right (pt j θ) 1) ((G j).gaussianMass (pt j θ))
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        [MeasurableSpace P] [BorelSpace P] {body : Set P}
        (weights : Fin s → Measure body)
        (key : ∀ j, body → K (arity j))
        (ξ : Fin s → body → StrongDual ℝ Point)
        (β : Fin s → body → Fin 2 → StrongDual ℝ Point)
        (mass : Fin s → body → ℝ),
      (∀ j,MeasurePreserving (key j) (weights j) (law j)) →
      (∀ j θ, N.primaryIntegrand y.val
        (N.complexColumnMark y.val (ξ j θ) (β j θ 0) (β j θ 1) (mass j θ)) =
        N.primaryIntegrand y.val (old j (key j θ))) →
      let m := fun j θ => R.complexColumnMark y.val (ξ j θ) (β j θ 0) (β j θ 1) (mass j θ)
      let H := fun j => R.primaryColumn y.val (weights j) (m j)
      (∀ j, H j = N.primaryColumn y.val (law j) (old j)) ∧
      ∃ (chart : KernelAtlasChart N.row (N.row y.val).ker y.val)
        (_ : y.val ∈ chart.domain) (d : ℕ) (reader : (N.row y.val).ker ≃L[ℝ] CriticalEmbedding.E d),
      let raw₀ := fun _ : Fin s ↦ (H,nativeMeanGraphRead N chart reader y.val,(1:ℝ),(1:ℝ))
      ‖raw₀‖ ≤ B ∧ ∀ i : Fin s, ∀ u : CriticalEmbedding.E d, ‖u‖ = 1 →
        let p := raw₀ i
        ∃ j, γ ≤ inner ℝ (p.2.1 (p.1 j)) u) →
    ∃ (chart : KernelAtlasChart R.row (R.row y.val).ker y.val)
      (domain : R.domain ⊆ chart.domain)
      (dim : finrank ℝ (R.row y.val).ker = n),
    let packet := registeredWideMaterialRoom R N same met row ground y basis μ K compact
      positive sheet arity freq shift G ρ pos live reg inside chart domain dim
    chart.coordinates = (R.row y.val).ker.orthogonalProjectionOnto ∧
    (∀ j, ‖packet.originalVectors y.val j‖ ≤ cap) ∧
    (∀ v : Point, ‖v‖ = 1 → ∃ j, γ₀ ≤ inner ℝ (packet.originalVectors y.val j) v) ∧
    (∀ z ∈ R.domain, ∀ j, ‖packet.originalVectors z j-packet.originalVectors y.val j‖ ≤ γ₀/2) := by
  intro γ₀
  have hγ : 0 < γ₀ := by dsimp only [γ₀]; positivity
  obtain ⟨M₀,_,column⟩ :=
    registered_angular_integral_tolerance (k:=k) tensor metric hm fee bound volumeFee vol
  obtain ⟨cap,hCap,η,hη,unit,priceRoom⟩ :=
    registered_physical_column_tolerance (n:=n) (k:=k) metric hm fee bound M₀ 1 γ₀ zero_le_one hγ
  obtain ⟨δ,hδ,columns⟩ := column η hη
  refine ⟨cap,hCap,min η δ,lt_min hη hδ,(min_le_left _ _).trans unit,?_⟩
  intro M _ _ _ _ F e σ R N Host s same met row ground y basis μ _ K compact positive
    sheet arity freq shift G ρ pos live reg inside dimension stress fixed hy right zero size paid signed
  obtain ⟨old,oldAt,d,read,price,test⟩ :=
    wide_center_from_product R N same ground y basis μ K compact positive
      arity freq shift G ρ live reg inside B γ signed
  let a : Fin s := ⟨0,positive⟩
  let θ₀ : K (arity a) := ⟨0,zero _⟩
  let slot := fun j => registeredAngularSlot (body:=K (arity j)) R N
    (G j) (shift j) (ContinuousLinearMap.id ℝ _) ρ
  have boundRow (z : Point) (hz : z ∈ R.domain) : ‖R.row z‖ ≤ fee :=
    (norm_fst_le (slot a z θ₀).1).trans ((norm_fst_le (slot a z θ₀)).trans (paid a z hz θ₀).1)
  have move (z : Point) (hz : z ∈ R.domain) : ‖R.row z-R.row y.val‖ ≤ η := by
    let dif := slot a z θ₀ - slot a y.val θ₀
    exact (norm_fst_le dif.1).trans ((norm_fst_le dif).trans
      ((paid a z hz θ₀).2.trans (min_le_left _ _)))
  obtain ⟨small,moved⟩ := priceRoom R y fixed boundRow right move
  obtain ⟨chart,_,projected,_,domain⟩ :=
    freshRadial_kernel_room R R.domain Subset.rfl y.property small
  have dim : finrank ℝ (R.row y.val).ker = n := by
    rw [← kernelAtlasModel_finrank _ (R.onto _ y.property)]
    unfold KernelAtlasModel
    rw [Module.finrank_fin_fun,dimension]
    omega
  let packet := registeredWideMaterialRoom R N same met row ground y basis μ K compact
    positive sheet arity freq shift G ρ pos live reg inside chart domain dim
  let frame := (stdOrthonormalBasis ℝ (R.row y.val).ker).repr.trans (registeredNativeCoordinates dim)
  let coords := fun z : R.domain =>
    (chart.fiberEquiv z.val (domain z.property)).symm.trans frame.toContinuousLinearEquiv
  let H := fun j : Fin s => packet.originalCovectors y.val j
  let vector := fun (z : R.domain) (j : Fin s) =>
    coords z (R.projectMean z.val z.property (packet.originalCovectors z.val j))
  have directional := (registered_center_margin R y metric (fixed _ y.property) positive
    margin H N hy (by rw [row]) old oldAt read price test chart projected domain frame).2
  have both (j : Fin s) : ‖vector y j‖ ≤ cap ∧
      ∀ z : R.domain, ‖vector z j-vector y j‖ ≤ γ₀/2 := by
    let law := compactMaterialHaar (K (arity j)) (μ (arity j))
    letI : IsFiniteMeasure law := (compactMaterialHaar_spec _ _ (compact (arity j))).1
    obtain ⟨base,motion⟩ := columns R N stress same ground fixed right
      (G j) (shift j) (ContinuousLinearMap.id ℝ _) ρ law (compact (arity j)) (size j)
      (reg j) (inside j) y (fun z θ => (paid j z.val z.property θ).1)
      (fun z θ => (paid j z.val z.property θ).2.trans (min_le_right _ _))
    refine moved chart projected domain frame
      (fun z => packet.originalCovectors z.val j) base ?_
    intro z
    rw [one_mul]
    exact motion z
  have eqn (z : R.domain) (j : Fin s) : packet.originalVectors z.val j = vector z j := by
    exact nativeMeanGraphRead_same R chart frame.toContinuousLinearEquiv z.val
      z.property (domain z.property) (packet.originalCovectors z.val j)
  refine ⟨chart,domain,dim,projected,?_,?_,?_⟩
  · intro j
    rw [eqn y j]
    exact (both j).1
  · intro v hv
    obtain ⟨j,hit⟩ := directional v hv
    exact ⟨j,hit.trans_eq (congrArg (fun w : Point => inner ℝ w v) (eqn y j).symm)⟩
  · intro z hz j
    let w : R.domain := ⟨z,hz⟩
    change ‖packet.originalVectors w.val j - packet.originalVectors y.val j‖ ≤ γ₀/2
    rw [eqn w j,eqn y j]
    exact (both j).2 w

#print axioms registered_wide_material_source
#print axioms registered_wide_material_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
