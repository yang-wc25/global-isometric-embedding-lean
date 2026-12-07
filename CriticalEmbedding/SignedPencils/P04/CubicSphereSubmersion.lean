import CriticalEmbedding.SignedPencils.P03.FixedValueCubicRotation
import CriticalEmbedding.Stress.KernelSurjectivityPersistence

/-!
# One finite parameter family for the marked coefficient values and cubic

Each parameter is a list of tangent vectors in the actual four-slot energy
spaces. Their hemisphere charts preserve the prescribed energies. The same
parameter derivative prescribes every coefficient value and all four real
contraction tables in every group. The onto property persists near zero.
-/

noncomputable section
open Filter CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P03
open scoped Topology InnerProductSpace ContDiff BigOperators Matrix.Norms.Elementwise

namespace CriticalEmbedding.SignedPencils.P04

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]

abbrev FourSlotSpace (E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : Fin 4 => E)

abbrev CubicSphereParameters (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) :=
  (j : J) → (innerSL ℝ (fourEnergyColumns (A j))).ker

/-- The parameter space contains one independent energy-sphere tangent per label. -/
def cubicSphereFamily (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (R : J → ℝ)
    (p : CubicSphereParameters A) (j : J) : FourSlotSpace E :=
  hemispherePoint (R j) (fourEnergyColumns (A j)) (p j)

private def sphereTangentInclusion (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) :
    CubicSphereParameters A →L[ℝ] (J → FourSlotSpace E) :=
  ContinuousLinearMap.pi fun j =>
    (innerSL ℝ (fourEnergyColumns (A j))).ker.subtypeL.comp (ContinuousLinearMap.proj j)

private theorem cubicSphereFamily_hasFDerivAt
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (R : J → ℝ) (hR : ∀ j, 0 < R j) :
    HasFDerivAt (cubicSphereFamily A R) (sphereTangentInclusion A) 0 := by
  apply hasFDerivAt_pi.mpr
  intro j
  let π : CubicSphereParameters A →L[ℝ] (innerSL ℝ (fourEnergyColumns (A j))).ker := ContinuousLinearMap.proj j
  have htan : HasFDerivAt (fun H : (innerSL ℝ (fourEnergyColumns (A j))).ker =>
      hemispherePoint (R j) (fourEnergyColumns (A j)) H) (innerSL ℝ (fourEnergyColumns (A j))).ker.subtypeL
      (π (0 : CubicSphereParameters A)) := by
    simpa only [map_zero] using hemispherePoint_tangent_hasFDerivAt_zero (hR j) (fourEnergyColumns (A j))
  exact htan.comp (0 : CubicSphereParameters A) π.hasFDerivAt

private theorem cubicSphereFamily_contDiff
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (R : J → ℝ) (hR : ∀ j, 0 < R j) :
    ContDiff ℝ ∞ (cubicSphereFamily A R) := by
  apply contDiff_pi.mpr
  intro j
  let π : CubicSphereParameters A →L[ℝ] (innerSL ℝ (fourEnergyColumns (A j))).ker := ContinuousLinearMap.proj j
  let incl := (innerSL ℝ (fourEnergyColumns (A j))).ker.subtypeL
  exact ((hemispherePoint_contDiff (hR j) (fourEnergyColumns (A j)) ∞).comp incl.contDiff).comp π.contDiff

/-- Evaluate the four energy columns on the Riesz vector of an actual
harmonic value or angular velocity. -/
def fourSlotReading (x : EuclideanSpace ℝ (Fin 4)) : FourSlotSpace E →L[ℝ] E :=
  ∑ i : Fin 4, ⟪EuclideanSpace.basisFun (Fin 4) ℝ i, x⟫_ℝ • PiLp.proj 2 (fun _ : Fin 4 => E) i

private theorem fourSlotReading_columns (x : EuclideanSpace ℝ (Fin 4))
    (K : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) :
    fourSlotReading x (fourEnergyColumns K) = K x := by
  simp only [fourSlotReading, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  have hproj (i : Fin 4) : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => E) i (fourEnergyColumns K) =
      K (EuclideanSpace.basisFun (Fin 4) ℝ i) := rfl
  simpa only [hproj,map_sum,map_smul] using congrArg K ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' x)

private def labelReadings (x : J → EuclideanSpace ℝ (Fin 4)) :
    (J → FourSlotSpace E) →L[ℝ] (J → E) :=
  ContinuousLinearMap.pi fun j => (fourSlotReading (x j)).comp (ContinuousLinearMap.proj j)

variable {G Y : Type*} [Fintype G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ E]

/-- For fixed μ, all positions ν and both left indices belong to the one
column in Y. The same E-valued angular velocity supplies every weak reading
at its label. -/
def maskedCubicReadings (Λ : G × Fin 2 → Module.Dual ℝ E) (col : G → J → Y) :
    (J → E) →L[ℝ] (G × Fin 2 → Y) :=
  ContinuousLinearMap.pi fun i => ∑ j : J,
    (((Λ i).toContinuousLinearMap).comp (ContinuousLinearMap.proj j)).smulRight (col i.1 j)

private theorem maskedCubicReadings_surjective
    (Λ : G × Fin 2 → Module.Dual ℝ E) (hΛ : LinearIndependent ℝ Λ) (col : G → J → Y)
    (hcol : ∀ g, Submodule.span ℝ (Set.range (col g)) = ⊤) :
    Function.Surjective (maskedCubicReadings Λ col) := by
  classical
  intro y
  have hfun : LinearIndependent ℝ (fun i z => Λ i z) :=
    hΛ.map' (LinearMap.ltoFun ℝ E ℝ ℝ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have hweak : Function.Surjective (LinearMap.pi Λ) := by
    have h := span_flip_eq_top_iff_linearIndependent.mpr hfun
    change Submodule.span ℝ ((LinearMap.pi Λ).range : Set (G × Fin 2 → ℝ)) = ⊤ at h
    exact LinearMap.range_eq_top.mp (by simpa only [Submodule.span_eq] using h)
  have hc (i : G × Fin 2) : Function.Surjective (Fintype.linearCombination ℝ (col i.1)) :=
    LinearMap.range_eq_top.mp ((Fintype.range_linearCombination ℝ (col i.1)).trans (hcol i.1))
  choose w hw using fun i => hc i (y i)
  choose v hv using fun j : J => hweak (fun i => w i j)
  refine ⟨v, funext fun i => ?_⟩
  change (∑ j : J, (((Λ i).toContinuousLinearMap).comp (ContinuousLinearMap.proj j)).smulRight
    (col i.1 j)) v = y i
  rw [ContinuousLinearMap.sum_apply]
  calc
    _ = ∑ j, w i j • col i.1 j := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun z : ℝ => z • col i.1 j) (congrFun (hv j) i)
    _ = y i := hw i

/-- The raw observations keep the whole marked value list and all four
real contraction tables (the second reading index is stored with the group). -/
def jointCubicReadings (x dx : J → EuclideanSpace ℝ (Fin 4))
    (Λ : G × Fin 2 → Module.Dual ℝ E) (col : G → J → Y) :
    (J → FourSlotSpace E) →L[ℝ] ((J → E) × (G × Fin 2 → Y)) :=
  (labelReadings x).prod ((maskedCubicReadings Λ col).comp (labelReadings dx))

private theorem jointCubicReadings_tangent_surjective
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (hrank : ∀ j, 3 ≤ Module.finrank ℝ (A j).range)
    (x dx : J → EuclideanSpace ℝ (Fin 4)) (hi : ∀ j, LinearIndependent ℝ ![x j, dx j])
    (Λ : G × Fin 2 → Module.Dual ℝ E) (hΛ : LinearIndependent ℝ Λ) (col : G → J → Y)
    (hcol : ∀ g, Submodule.span ℝ (Set.range (col g)) = ⊤) :
    Function.Surjective ((jointCubicReadings x dx Λ col).comp (sphereTangentInclusion A)) := by
  rintro ⟨value, cubic⟩
  obtain ⟨v, hv⟩ := maskedCubicReadings_surjective Λ hΛ col hcol cubic
  have hdim j : Fintype.card (Fin 2) < Module.finrank ℝ (A j).range := by
    rw [Fintype.card_fin]
    exact hrank j
  choose K ht hK using fun j =>
    exists_tangent_evaluations (EuclideanSpace.basisFun (Fin 4) ℝ) (A j) ![x j, dx j]
      (hi j) (hdim j) ![value j, v j]
  let p : CubicSphereParameters A := fun j => ⟨fourEnergyColumns (K j), ht j⟩
  have hval : labelReadings x (sphereTangentInclusion A p) = value := by
    funext j
    change fourSlotReading (x j) (fourEnergyColumns (K j)) = value j
    exact (fourSlotReading_columns _ _).trans (hK j 0)
  have hvel : labelReadings dx (sphereTangentInclusion A p) = v := by
    funext j
    change fourSlotReading (dx j) (fourEnergyColumns (K j)) = v j
    exact (fourSlotReading_columns _ _).trans (hK j 1)
  refine ⟨p, Prod.ext hval ?_⟩
  change maskedCubicReadings Λ col (labelReadings dx (sphereTangentInclusion A p)) = cubic
  rw [hvel, hv]

/-- A smooth term depending on the marked values can be added to the cubic
readout. Its actual derivative is removed by a triangular change of target
coordinates, so it incurs no additional hypothesis on the sphere directions. -/
private theorem value_dependent_cubic_surjective
    {P V Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (raw : P → V × Z) (D : P →L[ℝ] V × Z) (hraw : HasFDerivAt raw D 0)
    (hD : Function.Surjective D) (held : V → Z) (hheld : DifferentiableAt ℝ held (raw 0).1) :
    Function.Surjective (fderiv ℝ (fun p => ((raw p).1, held (raw p).1 + (raw p).2)) 0) := by
  let V₀ := (ContinuousLinearMap.fst ℝ V Z).comp D
  let Z₀ := (ContinuousLinearMap.snd ℝ V Z).comp D
  let L := fderiv ℝ held (raw 0).1
  have hV : HasFDerivAt (fun p => (raw p).1) V₀ 0 :=
    (ContinuousLinearMap.fst ℝ V Z).hasFDerivAt.comp 0 hraw
  have hZ : HasFDerivAt (fun p => (raw p).2) Z₀ 0 :=
    (ContinuousLinearMap.snd ℝ V Z).hasFDerivAt.comp 0 hraw
  have h : HasFDerivAt (fun p => ((raw p).1, held (raw p).1 + (raw p).2))
      (V₀.prod (L.comp V₀ + Z₀)) 0 := hV.prodMk ((hheld.hasFDerivAt.comp 0 hV).add hZ)
  rw [h.fderiv]
  rintro ⟨w, y⟩
  obtain ⟨p, hp⟩ := hD (w, y - L w)
  refine ⟨p, ?_⟩
  change ((D p).1, L (D p).1 + (D p).2) = (w, y)
  rw [hp]
  exact Prod.ext rfl (by change L w + (y - L w) = y; abel)

/-- At the same physical marked pair the finite hemisphere family
simultaneously submerses onto the values and four cubic tables. Every parameter
preserves each energy. The submersion remains valid on a neighborhood of the
origin with any smooth held contribution depending only on the value list. -/
theorem physical_cubic_sphere_submersion
    {X κ : Type*} [AddCommGroup X] [Module ℝ X] [Fintype κ]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (hC : Function.Surjective C)
    (u : G → X) (b : (g : G) → Fin 2 → SignedPencilScratch.rightAt W C (u g))
    (Q : G → κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (hweak : LinearIndependent ℝ (fun i : G × Fin 2 =>
      SignedPencilScratch.weakReading W C hC (u i.1) (b i.1 i.2)))
    (hspan : ∀ g, Submodule.span ℝ (Set.range (fun j =>
      mask j • markedCubicColumn (Q g) (fun ν => (b g ν : X)) (β j))) = ⊤)
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (hrank : ∀ j, 3 ≤ Module.finrank ℝ (A j).range)
    (T : J → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (θ : J → Real.Angle)
    (R : J → ℝ) (hR : ∀ j, 0 < R j) (hA : ∀ j, ‖fourEnergyColumns (A j)‖ = R j)
    (held : (J → E) → G × Fin 2 → Fin 2 → Matrix κ κ ℝ) (hh : ContDiff ℝ ∞ held) :
    let family := cubicSphereFamily A R
    let x := fun j => T j (fourHarmonicColumn (θ j))
    let dx := fun j => T j (fourHarmonicVelocity (θ j))
    let Λ := fun i : G × Fin 2 => SignedPencilScratch.weakReading W C hC (u i.1) (b i.1 i.2)
    let col := fun g j => mask j • markedCubicColumn (Q g) (fun ν => (b g ν : X)) (β j)
    let raw := fun p => jointCubicReadings x dx Λ col (family p)
    let observed := fun p => ((raw p).1, held (raw p).1 + (raw p).2)
    (∀ j, family 0 j = fourEnergyColumns (A j)) ∧
      (∀ p j, ‖family p j‖ = R j ∧ 0 < ⟪fourEnergyColumns (A j), family p j⟫_ℝ) ∧
      ContDiff ℝ ∞ observed ∧ Function.Surjective (fderiv ℝ observed 0) ∧
      ∀ᶠ p in 𝓝 0, Function.Surjective (fderiv ℝ observed p) := by
  let x := fun j => T j (fourHarmonicColumn (θ j))
  let dx := fun j => T j (fourHarmonicVelocity (θ j))
  let Λ := fun i : G × Fin 2 => SignedPencilScratch.weakReading W C hC (u i.1) (b i.1 i.2)
  let col := fun g j => mask j • markedCubicColumn (Q g) (fun ν => (b g ν : X)) (β j)
  let L := jointCubicReadings x dx Λ col
  let raw := fun p => L (cubicSphereFamily A R p)
  let observed := fun p => ((raw p).1, held (raw p).1 + (raw p).2)
  have hf : ContDiff ℝ ∞ raw := L.contDiff.comp (cubicSphereFamily_contDiff A R hR)
  have hobs : ContDiff ℝ ∞ observed := hf.fst.prodMk ((hh.comp hf.fst).add hf.snd)
  have hD := L.hasFDerivAt.comp 0 (cubicSphereFamily_hasFDerivAt A R hR)
  have hs := jointCubicReadings_tangent_surjective A hrank x dx
    (fun j => (fourHarmonic_energy_coordinates (T j)).2.2.1 (θ j)) Λ hweak col hspan
  have ho : Function.Surjective (fderiv ℝ observed 0) :=
    value_dependent_cubic_surjective raw _ hD hs held (hh.differentiable (by simp) _)
  refine ⟨fun j => hemispherePoint_zero (hR j) _, fun p j => hemispherePoint_mem (hR j) (hA j)
    (p j).property, hobs, ho, ?_⟩
  exact (hobs.continuous_fderiv (by simp)).continuousAt.eventually
    (isOpen_surjective_finite_target.mem_nhds ho)

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.physical_cubic_sphere_submersion
