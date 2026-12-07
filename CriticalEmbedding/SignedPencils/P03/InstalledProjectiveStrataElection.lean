import CriticalEmbedding.SignedPencils.P03.ImmersedProjectiveStrata
import CriticalEmbedding.SignedPencils.P03.InstalledNestedElection

/-! # From real projective bad strata to the installed signed groups

A countable immersed parametrization of the original real exceptional
directions is supplied before the plane election. Each branch is turned
into actual regular conic equations, and all subsequent slicing, normalization
and physical group choices are made on the same nested pair of planes.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Filter Topology
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 SignedPencilScratch
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open scoped ContDiff

universe v

variable {n : ℕ} {X S F Y I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
    {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
    {R : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C b B R)

local notation "Cov" => StrongDual ℝ X
local notation "W₀" => measuredHeldForms b B
local notation "C₀" => measuredHeldResidual b B (R.domRestrict B.ker)

/-- The only cubic exceptional-set data are an actual covering by smooth
projective immersions with their ambient dimension bounds. In particular
no submersion equations, transverse test, affine sheet, or choice of
right pair is an argument. -/
theorem installed_groups96_from_immersed_projective_strata {η : Type*} {κ : Type v} [Countable η] [Countable κ] [Fintype I]
    (hn : realSliceDimensionThreshold ≤ n) (hY : finrank ℝ Y = n-1)
    (hC : Function.Surjective C) (τ : C.ker) (s : ℝ)
    (hk : n/9 ≤ signedInertiaIndex (physicalStressQuadratic j C τ) s)
    (bad : Set Cov) (hbad : IsClosed bad) (hcone : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ bad, t • x ∈ bad)
    (aDim : η → ℕ) (Z : ∀ i, Set (Fin (aDim i) → ℝ)) (hZ : ∀ i, IsOpen (Z i))
    (γ : ∀ i, (Fin (aDim i) → ℝ) → Cov) (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) (Z i))
    (hsize : ∀ i, aDim i + (pencilTestDim 96 n+1) < n)
    (hcoverA : ∀ u ∈ bad, u ≠ 0 → ∃ i z, z ∈ Z i ∧ ∃ t : ℝ, t ≠ 0 ∧ t • u = γ i z)
    (hambient : ∀ u : Cov, u ≠ 0 → u ∉ bad → 96 ≤ finrank ℝ (mixedStressPencil j C u).ker →
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp (mixedStressRieszPencil j C)))
    (β : I → Cov) (mask : I → ℝ) (hrank : InstalledGroupRankBounds a) (hrows : a.heldTensorEntries)
    (d : κ → ℕ) (l₀ : κ → StrongDual ℝ Cov) (v₀ : κ → Cov) (hv₀ : ∀ i, l₀ i (v₀ i) = 1)
    (V : ∀ i, Set (Fin (d i) → ℝ)) (hV : ∀ i, IsOpen (V i))
    (φ : ∀ i, (Fin (d i) → ℝ) → (l₀ i).ker)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (V i))
    (hi : ∀ i z, z ∈ V i → Function.Injective (fderiv ℝ (φ i) z))
    (hcost : ∀ i, d i + 96*96 + 2 ≤ n)
    (hcoverB : ∀ u : Cov, u ≠ 0 → finrank ℝ (mixedStressPencil j C u).ker = 96 →
      ¬ InstalledCubicAt j C β mask u →
      ∃ i z, z ∈ V i ∧ ∃ t : ℝ, t ≠ 0 ∧ u = t • (v₀ i+(φ i z : Cov))) :
    ∃ D T : Submodule ℝ Cov, T ≤ D ∧ finrank ℝ D = n/9 ∧
      finrank ℝ T = pencilTestDim 96 n+1 ∧ StressDefiniteOn j C τ s D ∧
      (∀ x ∈ T, x ≠ 0 → x ∉ bad) ∧ GoodMaterialTest j C 96 T ∧
      ∃ (u : T) (l : StrongDual ℝ Cov), ‖u‖ = 1 ∧ ‖l‖ = 1 ∧ l u = 1 ∧
        0 < s*mixedStressPencil j C u u τ ∧
        96 ≤ finrank ℝ (measuredRightKernel b B (R.domRestrict B.ker) (u : Cov)) ∧
        96 ≤ finrank ℝ (measuredLeftKernel b B (R.domRestrict B.ker) (u : Cov)) ∧
        ∃ δ : ℝ → materialChartTangent D l, δ 0 = 0 ∧ AnalyticAt ℝ δ 0 ∧
          ∀ᶠ t in 𝓝[≠] (0 : ℝ), let ξ := (u : Cov) + (δ t : Cov)
            InstalledSheetPatch a τ s 96 D l ξ ∧
            ∃ (P : InstalledGroupChart j C τ s D l ξ) (J : Type v), Countable J ∧
              ∃ H : IntrinsicCubicBadCharts W₀ C₀ β mask P.φ P.U J,
                Nonempty (InstalledGroupFrames a hC τ s (H.goodPart P.carrier) β mask) := by
  classical
  choose K c O eqn hK hstrata hrep using fun i =>
    immersedProjectiveStratum_countable_conic_equations (l₀ i) (v₀ i) (hv₀ i) (V i)
      (hV i) (φ i) (hφ i) (hi i)
  let J := Σ i, K i
  letI : ∀ i, Countable (K i) := fun i => (hK i).to_subtype
  let dims := fun j : J => c j.1 j.2
  let source := fun j : J => O j.1 j.2
  let ρ := fun j : J => eqn j.1 j.2
  apply installed_nested_signed_groups96 a hn hY hC τ s hk bad hbad hcone aDim Z hZ γ hγ hsize
    hcoverA hambient β mask hrank hrows (fun j : J => Fin (dims j) → ℝ) source
    (fun j => (hstrata j.1 j.2).2.1) ρ (fun j => (hstrata j.1 j.2).2.2.1)
    (fun _ => 0) (fun j => (hstrata j.1 j.2).2.2.2.2.1) _ _ _
  · intro j t ht x hx
    simpa only [pow_zero,one_smul] using (hstrata j.1 j.2).2.2.2.2.2 t ht x
  · intro j
    have h := (hstrata j.1 j.2).1
    rw [installed_cotangent_finrank b] at h
    have hc := hcost j.1
    rw [Module.finrank_fin_fun]
    change 96*96 < c j.1 j.2
    omega
  · intro u hu hlevel hfail
    obtain ⟨i,z,hz,t,ht,he⟩ := hcoverB u hu hlevel hfail
    obtain ⟨j,hj,hρ⟩ := (hrep i u).mp ⟨z,hz,t,ht,he⟩
    exact ⟨⟨i,j⟩,hj,hρ,(hstrata i j).2.2.2.1 _ hj⟩

end CriticalEmbedding.SignedPencils.P03
