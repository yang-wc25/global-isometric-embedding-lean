import CriticalEmbedding.Convergence.NativeHarmonicOwnerInput
import CriticalEmbedding.Convergence.PhysicalMixedChartSources

/-!
# The original physical Gram rows in the owner's chart

Compare the full integer coefficient table at both ordered pairs of
tangent vectors. The quotient read on the solving chart therefore agrees
in both stress duals, even when several velocity slots have the same
material label.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
open CriticalEmbedding.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ idx M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Pos" => {t : ℝ // 0 < t}

private theorem native_harmonic_rows_ext
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (A B : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    (same : ∀ z u v, integerReturnPrincipal j A u v z = integerReturnPrincipal j B u v z) :
    A = B := by
  have vanish (z : X) : A.1 z - B.1 z = 0 ∧ A.2 z - B.2 z = 0 := by
    apply integerReturnPrincipal_zero_at j (A-B) z
    intro u v
    have diff : integerReturnPrincipal j (A-B) u v z =
        integerReturnPrincipal j A u v z - integerReturnPrincipal j B u v z := by
      let q := j.symm (symmetricSquareProduct X u v)
      change ((A.1 z q-B.1 z q : ℝ) : ℂ) + Complex.I*((A.2 z q-B.2 z q : ℝ) : ℂ) =
        ((A.1 z q : ℂ) + Complex.I*(A.2 z q : ℂ)) - ((B.1 z q : ℂ) + Complex.I*(B.2 z q : ℂ))
      push_cast
      ring
    rw [diff,same z u v,sub_self]
  exact Prod.ext (funext fun z ↦ sub_eq_zero.mp (vanish z).1)
    (funext fun z ↦ sub_eq_zero.mp (vanish z).2)

/-- At a point in the overlap, compare the two ordered reads before
taking the symmetric quotient. The phase and wavelength are precisely
the pullbacks of the same global register. -/
private theorem native_harmonic_owner_coefficient
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (U V W : Weight) (i : Fin 3) (owner origin : idx) (mask : X → ℝ) (m : κ →₀ ℤ)
    (z u v : X) (here : z ∈ (site.chart owner).target)
    (hit : (site.chart owner).symm z ∈ (site.chart origin).source) :
    let actual := site.withMaterialPhases phase wave
    let φ := actual.phase origin
    let τ := actual.wavelength origin
    let rows := quarticFoldedSourceRows j (U.carriers φ τ) (V.carriers φ τ) (W.carriers φ τ)
      (site.chart owner) (site.chart origin) m i mask
    integerReturnPrincipal j rows u v z =
      (mask z : ℂ) * (foldedIntegerSource (actual.forcing U V W i owner u v z) m +
        foldedIntegerSource (actual.forcing U V W i owner v u z) m)/2 := by
  intro actual φ τ rows
  have first := U.materialAgreement_of_pullback site phase wave here hit
  have second := V.materialAgreement_of_pullback site phase wave here hit
  have third := W.materialAgreement_of_pullback site phase wave here hit
  have changeChart (a b : X) :=
    actual.forcing_chart_transition U V W i owner origin z a b here hit first
      (fun _ ↦ second) (fun _ ↦ third)
  rw [changeChart u v,changeChart v u]
  exact quarticFoldedSourceRows_principal j (U.carriers φ τ) (V.carriers φ τ) (W.carriers φ τ)
    (site.chart owner) (site.chart origin) m i mask z u v

variable [Fintype idx] [DecidableEq idx] [CompactSpace M] [T2Space M]

/-- Both rows coincide globally. The support of the original physical
mask supplies the two chart memberships, and outside its transport the
common factor kills every individual coefficient. -/
theorem native_harmonic_owner_rows
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (U V W : Weight) (i : Fin 3) (origin owner : idx)
    (o : idx → X) (mesh : Pos) (index : Fin n → ℤ) :
    let actual := site.withMaterialPhases phase wave
    let mask := physicalGridMask site.atlas site.center site.scale o mesh origin index
    let F := nativeHarmonicOwnerMask site owner mask
    let rows := fun a (m : κ →₀ ℤ) ↦
      let φ := actual.phase a
      let τ := actual.wavelength a
      quarticFoldedSourceRows j (U.carriers φ τ) (V.carriers φ τ) (W.carriers φ τ)
        (site.chart owner) (site.chart a) m i F
    tsupport mask ⊆ site.window owner → ∀ m, rows origin m = rows owner m := by
  intro actual mask F rows placed m
  have overlap := native_harmonic_owner_transition site 0 o mesh origin owner index placed
  apply native_harmonic_rows_ext j
  intro z u v
  by_cases active : z ∈ tsupport F
  · obtain ⟨here,hit,_⟩ := overlap z active
    exact (native_harmonic_owner_coefficient j site phase wave U V W i owner origin F m z u v here hit).trans
      (native_harmonic_owner_coefficient j site phase wave U V W i owner owner F m z u v
        here ((site.chart owner).map_target here)).symm
  · have gone : F z = 0 := image_eq_zero_of_notMem_tsupport active
    simp only [rows,quarticFoldedSourceRows_principal,gone,Complex.ofReal_zero,zero_mul,zero_div]

#print axioms native_harmonic_owner_rows

/-- The original observation windows now purchase the rows written only
in the owner chart. In particular there is no second velocity purchase
at the owner and no change of the rate or sampling mesh. -/
theorem native_harmonic_owner_clocks
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    (j : T ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (U V W : Weight) (i : Fin 3) (origin owner : idx)
    (o : idx → X) (mesh : Pos) (index : Fin n → ℤ)
    (N : ℕ) (primary second third : ForcingSeedRate) (τ : ℝ)
    (small : (mesh:ℝ) ≤ 1) (hτ : 0 ≤ τ) (C : ℝ≥0) :
    let actual := site.withMaterialPhases phase wave
    let mask := physicalGridMask site.atlas site.center site.scale o mesh origin index
    let F := nativeHarmonicOwnerMask site owner mask
    let rate := nativeHarmonicTransitionPrice site.atlas site.window site.closed site.inside N
    let bill := foldedPhysicalSeedRate j N rate (ForcingSeedRate.fixed C) primary second third i
    let price := bill.positiveRate.value site.amplitude site.δ τ i.val
    let φ := actual.phase owner
    let periods := actual.wavelength owner
    let rows := fun m ↦ quarticFoldedSourceRows j (U.carriers φ periods) (V.carriers φ periods) (W.carriers φ periods)
      (site.chart owner) (site.chart owner) m i F
    tsupport mask ⊆ site.window owner → ForcingJet N mesh univ univ F C →
    (∀ z ∈ site.obs origin, actual.observedVelocityWindow U origin N mesh primary τ 0 z) →
    (1 ≤ i.val → ∀ z ∈ site.obs origin, actual.observedVelocityWindow V origin N mesh second τ 1 z) →
    (2 ≤ i.val → ∀ z ∈ site.obs origin, actual.observedVelocityWindow W origin N mesh third τ 2 z) →
    0 < price ∧ ∀ m, IntegerReturnInput univ univ (tsupport F) (mesh:ℝ) N price (rows m) := by
  intro actual mask F rate bill price φ periods rows placed cutoff first two three
  obtain ⟨positive,paid⟩ := native_harmonic_owner_input j actual origin owner U V W i N mesh
    primary second third τ small hτ o index C placed cutoff first two three
  refine ⟨positive,?_⟩
  intro m
  have same := native_harmonic_owner_rows j site phase wave U V W i origin owner o mesh index placed m
  exact (congrArg (IntegerReturnInput univ univ (tsupport F) (mesh:ℝ) N price) same).mp (paid m)

#print axioms native_harmonic_owner_clocks

end CriticalEmbedding.Convergence
end
