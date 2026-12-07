import CriticalEmbedding.SignedPencils.P03.NormalizedCubicFrames
import CriticalEmbedding.ThirdBatch06.ContractionCoordinates

/-!
# Actual position and shape-derivative tables of the marked cubic

In a material cotangent basis the position entries are Q_c(e_i,b).
The variable part of the covector has entries given by the marked weak
reading of the angular coefficient derivative, the square Q_a(β,β), and
the i-th component of β. Contracting these very two tables recovers all
four matrices of the sphere submersion, with the held covector still present.
-/

noncomputable section
open Module Filter Matrix
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Stress CriticalEmbedding.ThirdBatch06
open scoped BigOperators Topology InnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CriticalEmbedding.SignedPencils.P04

variable {ι κ J G X E N : Type*} [Fintype ι] [Fintype κ] [Fintype J]
  [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def markedPositionTable (e : Basis ι ℝ X) (Q : κ → LinearMap.BilinForm ℝ X) (b : X) :
    Matrix ι κ ℝ := fun i c => Q c (e i) b

def residualCovectorTable (e : Basis ι ℝ X) (Q : κ → LinearMap.BilinForm ℝ X)
    (β : J → X) (mask : J → ℝ) (ell : Module.Dual ℝ E) (v : J → E) : Matrix ι κ ℝ :=
  fun i a => ∑ j, (mask j * ell (v j) * Q a (β j) (β j)) * e.repr (β j) i

/-- The basis sum pairs each β_j against the very position Q_c b_ν. It
recovers the masked cubic column with its original right-vector index. -/
theorem transpose_mul_residualCovectorTable (e : Basis ι ℝ X) (Q : κ → LinearMap.BilinForm ℝ X)
    (b : Fin 2 → X) (β : J → X) (mask : J → ℝ) (ell : Module.Dual ℝ E) (v : J → E) (ν : Fin 2) :
    (markedPositionTable e Q (b ν)).transpose * residualCovectorTable e Q β mask ell v =
      (∑ j, ell (v j) • (mask j • markedCubicColumn Q b (β j))) ν := by
  apply Matrix.ext
  intro c a
  have hβ (j : J) : (∑ i, e.repr (β j) i * Q c (e i) (b ν)) = Q c (β j) (b ν) := by
    have he : (∑ i, e.repr (β j) i • Q c (e i)) = Q c (β j) := by
      simpa only [map_sum,map_smul] using congrArg (Q c) (e.sum_repr (β j))
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using
      DFunLike.congr_fun he (b ν)
  change (∑ i, Q c (e i) (b ν) *
    (∑ j, (mask j * ell (v j) * Q a (β j) (β j)) * e.repr (β j) i)) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (mask j * ell (v j) * Q a (β j) (β j)) * Q c (β j) (b ν) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hβ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [Finset.sum_apply,Matrix.sum_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,markedCubicColumn]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Assemble the observed values and contractions from the actual position
and covector matrices, retaining a held covector contribution on each row. -/
def physicalCubicObservation [Fintype G]
    (e : Basis ι ℝ X) (Q : G → κ → LinearMap.BilinForm ℝ X) (b : G → Fin 2 → X)
    (β : J → X) (mask : J → ℝ) (Λ : G × Fin 2 → Module.Dual ℝ E)
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (R : J → ℝ)
    (x dx : J → EuclideanSpace ℝ (Fin 4)) (held : (J → E) → G × Fin 2 → Matrix ι κ ℝ)
    (p : CubicSphereParameters A) : (J → E) × (G × Fin 2 → Fin 2 → Matrix κ κ ℝ) :=
  let family := cubicSphereFamily A R p
  let value := fun j => fourSlotReading (x j) (family j)
  let velocity := fun j => fourSlotReading (dx j) (family j)
  (value, fun i ν => (markedPositionTable e (Q i.1) (b i.1 ν)).transpose *
    (held value i + residualCovectorTable e (Q i.1) β mask (Λ i) velocity))

private theorem maskedCubicReadings_apply [Fintype G] [FiniteDimensional ℝ E]
    (Λ : G × Fin 2 → Module.Dual ℝ E) (col : G → J → Fin 2 → Matrix κ κ ℝ)
    (v : J → E) (i : G × Fin 2) :
    maskedCubicReadings Λ col v i = ∑ j, Λ i (v j) • col i.1 j := by
  change (∑ j : J, (((Λ i).toContinuousLinearMap).comp (ContinuousLinearMap.proj j)).smulRight
    (col i.1 j)) v = _
  rw [ContinuousLinearMap.sum_apply] <;> rfl

/-- The normalized pair comes from the full physical normal lift. The
submersion now concerns the products of the actual two position and two
covector matrices rather than a separately specified contraction table. -/
theorem fixed_frame_physical_table_submersion
    [Fintype G] [FiniteDimensional ℝ E]
    (e : Basis ι ℝ X) (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (u : G → X) (v : (g : G) → Fin 2 → SignedPencilScratch.rightAt W C (u g))
    (Q : G → κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (hweak : LinearIndependent ℝ (fun i : G × Fin 2 =>
      SignedPencilScratch.weakReading W C hC (u i.1) (v i.1 i.2)))
    (hspan : ∀ g, Submodule.span ℝ (Set.range (fun j =>
      mask j • markedCubicColumn (Q g) (fun ν => (v g ν : X)) (β j))) = ⊤)
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (hrank : ∀ j, 3 ≤ finrank ℝ (A j).range)
    (T : J → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (θ : J → Real.Angle)
    (R : J → ℝ) (hR : ∀ j, 0 < R j) (henergy : ∀ j, ‖fourEnergyColumns (A j)‖ = R j)
    (held : (g : G) → SignedPencilScratch.rightAt W C (u g) → (J → E) → Matrix ι κ ℝ)
    (hh : ∀ g b, ContDiff ℝ ∞ (held g b)) :
    let Λ := fun i : G × Fin 2 => SignedPencilScratch.weakReading W C hC (u i.1) (v i.1 i.2)
    let x := fun j => T j (fourHarmonicColumn (θ j))
    let dx := fun j => T j (fourHarmonicVelocity (θ j))
    let observed := physicalCubicObservation e Q (fun g ν => (v g ν : X)) β mask Λ A R x dx
      (fun value i => held i.1 (v i.1 i.2) value)
    ContDiff ℝ ∞ observed ∧ Function.Surjective (fderiv ℝ observed 0) ∧
      ∀ᶠ p in 𝓝 0, Function.Surjective (fderiv ℝ observed p) := by
  let b' := fun g ν => (v g ν : X)
  let Λ := fun i : G × Fin 2 => SignedPencilScratch.weakReading W C hC (u i.1) (v i.1 i.2)
  let col := fun g j => mask j • markedCubicColumn (Q g) (b' g) (β j)
  let x := fun j => T j (fourHarmonicColumn (θ j))
  let dx := fun j => T j (fourHarmonicVelocity (θ j))
  let az := fun (value : J → E) (i : G × Fin 2) => held i.1 (v i.1 i.2) value
  let base := fun value (i : G × Fin 2) (ν : Fin 2) =>
    (markedPositionTable e (Q i.1) (b' i.1 ν)).transpose * az value i
  have hbase : ContDiff ℝ ∞ base := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro ν
    apply contDiff_pi.mpr
    intro c
    apply contDiff_pi.mpr
    intro a
    exact ContDiff.sum fun k _ => contDiff_const.mul
      (contDiff_pi.mp (contDiff_pi.mp (hh i.1 (v i.1 i.2)) k) a)
  let raw := fun p => jointCubicReadings x dx Λ col (cubicSphereFamily A R p)
  let observed := physicalCubicObservation e Q b' β mask Λ A R x dx az
  have heq : observed = fun p => ((raw p).1, base (raw p).1 + (raw p).2) := by
    funext p
    refine Prod.ext ?_ ?_
    · funext j
      rfl
    funext i ν
    let value := fun j => fourSlotReading (x j) (cubicSphereFamily A R p j)
    let velocity := fun j => fourSlotReading (dx j) (cubicSphereFamily A R p j)
    change (markedPositionTable e (Q i.1) (b' i.1 ν)).transpose *
      (az value i + residualCovectorTable e (Q i.1) β mask (Λ i) velocity) =
      (markedPositionTable e (Q i.1) (b' i.1 ν)).transpose * az value i +
        maskedCubicReadings Λ col velocity i ν
    rw [Matrix.mul_add, transpose_mul_residualCovectorTable e (Q i.1) (b' i.1) β mask (Λ i) velocity ν,
      maskedCubicReadings_apply]
  obtain ⟨_,_,hsmooth,honto,hnear⟩ := physical_cubic_sphere_submersion W C hC u v Q β mask hweak hspan
    A hrank T θ R hR henergy base hbase
  refine ⟨?_,?_,?_⟩
  · change ContDiff ℝ ∞ observed
    simpa only [heq] using hsmooth
  · change Function.Surjective (fderiv ℝ observed 0)
    simpa only [heq] using honto
  · change ∀ᶠ p in 𝓝 0, Function.Surjective (fderiv ℝ observed p)
    simpa only [heq] using hnear

theorem normalized_physical_table_submersion
    [Fintype G] [FiniteDimensional ℝ E] [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    (e : Basis ι ℝ X) (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (hC : Function.Surjective C) (u : G → X) (b : (g : G) → Fin 2 → SignedPencilScratch.rightAt W C (u g))
    (Q : G → κ → LinearMap.BilinForm ℝ X) (β : J → X) (mask : J → ℝ)
    (hweak : LinearIndependent ℝ (fun i : G × Fin 2 =>
      SignedPencilScratch.weakReading W C hC (u i.1) (b i.1 i.2)))
    (hspan : ∀ g, Submodule.span ℝ (Set.range (fun j =>
      mask j • markedCubicColumn (Q g) (fun ν => (b g ν : X)) (β j))) = ⊤)
    (B : W →ₗ[ℝ] N) (P : (g : G) → SignedPencilScratch.rightAt W C (u g) →ₗ[ℝ] N)
    (he : ∀ g ν q, ⟪P g (b g ν), B q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) (u g) (b g ν))
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E) (hrank : ∀ j, 3 ≤ finrank ℝ (A j).range)
    (T : J → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) (θ : J → Real.Angle)
    (R : J → ℝ) (hR : ∀ j, 0 < R j) (henergy : ∀ j, ‖fourEnergyColumns (A j)‖ = R j)
    (held : (g : G) → SignedPencilScratch.rightAt W C (u g) → (J → E) → Matrix ι κ ℝ)
    (hh : ∀ g b, ContDiff ℝ ∞ (held g b)) :
    ∃ V : G → (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
      let v := fun g => reframe (b g) (V g)
      let Λ := fun i : G × Fin 2 => SignedPencilScratch.weakReading W C hC (u i.1) (v i.1 i.2)
      let x := fun j => T j (fourHarmonicColumn (θ j))
      let dx := fun j => T j (fourHarmonicVelocity (θ j))
      let observed := physicalCubicObservation e Q (fun g ν => (v g ν : X)) β mask Λ A R x dx
        (fun value i => held i.1 (v i.1 i.2) value)
      (∀ g, Orthonormal ℝ (P g ∘ v g)) ∧ ContDiff ℝ ∞ observed ∧
        Function.Surjective (fderiv ℝ observed 0) ∧ ∀ᶠ p in 𝓝 0, Function.Surjective (fderiv ℝ observed p) := by
  obtain ⟨V,hV,hlin,hcol⟩ := exists_normalized_cubic_frames W C hC u b Q β mask hweak hspan B P he
  let v := fun g => reframe (b g) (V g)
  exact ⟨V,hV,fixed_frame_physical_table_submersion e W C hC u v Q β mask hlin hcol A hrank T θ
    R hR henergy held hh⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.transpose_mul_residualCovectorTable
#print axioms CriticalEmbedding.SignedPencils.P04.normalized_physical_table_submersion
