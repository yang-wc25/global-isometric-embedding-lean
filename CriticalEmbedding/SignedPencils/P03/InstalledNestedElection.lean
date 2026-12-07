import CriticalEmbedding.SignedPencils.P03.NestedDefiniteFrames
import CriticalEmbedding.SignedPencils.P03.TransverseProjectiveSlice
import CriticalEmbedding.Endpoint.SignedGroupAssembly

/-! # The nested test and signed groups for the installed physical pencil

The first exceptional cone is avoided only on the smaller test plane.
At its high node the true Schur normal on that plane is onto. The signed
arc and the cubic elections all use the larger plane containing it.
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

/-- Translate frame transversality into precisely the material test
condition consumed by the installed signed arc. The exceptional-set
hypothesis concerns the original ambient pencil only. -/
theorem goodMaterialTest_of_avoiding_frame {r t : ℕ} (τ : C.ker) (s : ℝ)
    (L : (Fin t → ℝ) →L[ℝ] Cov) (bad : Set Cov)
    (havoids : SignedFrameAvoids (physicalStressQuadratic j C τ) s bad L)
    (hreg : FramePencilTransverse (mixedStressRieszPencil j C) L)
    (hambient : ∀ u : Cov, u ≠ 0 → u ∉ bad → r ≤ finrank ℝ (mixedStressPencil j C u).ker →
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
        (mixedStressRieszPencil j C))) :
    GoodMaterialTest j C r L.range := by
  intro u hu high
  obtain ⟨u,huL⟩ := u
  obtain ⟨w,rfl⟩ := huL
  have hnorm : ‖L w‖ = 1 := hu
  have hne : L w ≠ 0 := fun hz => by simpa [hz] using hnorm
  have hwne : w ≠ 0 := fun hz => hne (hz ▸ L.map_zero)
  have hsmall := hreg w hwne (hambient (L w) hne (havoids w hwne).2 high)
  intro y
  obtain ⟨z,hz⟩ := hsmall y
  exact ⟨⟨L z,⟨z,rfl⟩⟩,hz⟩

/-- One definite plane and its smaller avoiding test, together with the
signed exact-corank arc and a normalized physical frame on every near,
noncentral patch. No prechosen test, sliced bad charts or elected cubic
point occur among the inputs. -/
theorem installed_nested_signed_groups96 {η : Type*} {κ : Type v} [Countable η] [Countable κ] [Fintype I]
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
    (E : κ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] (U : κ → Set Cov) (hU : ∀ i, IsOpen (U i))
    (ρ : ∀ i, Cov → E i) (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i)) (p : κ → ℕ)
    (hconeU : ∀ i (t : ℝ), t ≠ 0 → ∀ x, t • x ∈ U i ↔ x ∈ U i)
    (hscale : ∀ i (t : ℝ), t ≠ 0 → ∀ x ∈ U i, ρ i (t • x) = t^(p i) • ρ i x)
    (hcodim : ∀ i, 96*96 < finrank ℝ (E i))
    (hcoverB : ∀ u : Cov, u ≠ 0 → finrank ℝ (mixedStressPencil j C u).ker = 96 →
      ¬ InstalledCubicAt j C β mask u →
      ∃ i, u ∈ U i ∧ ρ i u = 0 ∧ Function.Surjective (fderiv ℝ (ρ i) u)) :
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
  have hn₀ := realSlice_fixed hn
  have ht := sheetTestDim_le_fixed hn₀ (le_refl 96)
  obtain ⟨L,inc,hi,hpos,havoid,_,hreg,hBreg⟩ :=
    exists_nested_definite_transverse_frames ht (mixedStressRieszPencil j C)
      (physicalStressQuadratic j C τ) s hk bad hbad hcone aDim Z hZ γ hγ
      (fun i => by simpa only [installed_cotangent_finrank b] using hsize i) hcoverA
      E U hU ρ hρ p hconeU hscale
  let D := L.range
  let T := (L.comp inc).range
  have hTD : T ≤ D := by rintro _ ⟨w,rfl⟩; exact ⟨inc w,rfl⟩
  have hD : finrank ℝ D = n/9 := by simpa [D] using (LinearEquiv.ofInjective L.toLinearMap hpos.injective).symm.finrank_eq
  have hT : finrank ℝ T = pencilTestDim 96 n+1 := by
    simpa [T] using (LinearEquiv.ofInjective (L.comp inc).toLinearMap havoid.injective).symm.finrank_eq
  have hdef : StressDefiniteOn j C τ s D := by
    rintro _ ⟨w,rfl⟩ hw
    exact (hpos w (fun h => hw (h ▸ L.map_zero))).1
  have hbadT : ∀ x ∈ T, x ≠ 0 → x ∉ bad := by
    rintro _ ⟨w,rfl⟩ hw
    exact (havoid w (fun h => hw (h ▸ (L.comp inc).map_zero))).2
  have hgood := goodMaterialTest_of_avoiding_frame τ s (L.comp inc) bad havoid hreg hambient
  obtain ⟨hB,hR⟩ := a.surjective_iff.mp hC
  obtain ⟨u,l,hu,hl,hlu,hs,hr,hlft,δ,hδ,hδa,hnear⟩ :=
    a.signedSheetOnTest hn₀ hY hB hR τ s (by decide : 1 ≤ 96) le_rfl D T hTD hdef hT.ge hgood
  refine ⟨D,T,hTD,hD,hT,hdef,hbadT,hgood,u,l,hu,hl,hlu,hs,hr,hlft,δ,hδ,hδa,?_⟩
  filter_upwards [hnear] with t ht
  let ξ := (u : Cov)+(δ t : Cov)
  obtain ⟨P⟩ := installedGroupChart_of_patch a ht
  let H := P.exactSheet a
  let U' := fun i => regularConicDomain (U i) (ρ i)
  obtain ⟨J,hJ,⟨charts⟩⟩ := intrinsicCubicBadCharts_of_transverse_conic_equations
    W₀ C₀ β mask (a.groupKernel τ) s P.carrier H L l rfl
    (fun y hy => (P.point y hy).mem_plane) (P.dimension.trans hD)
    E U' (fun i => isOpen_regularConicDomain (U i) (hU i) (ρ i) (hρ i)) ρ
    (fun i => (hρ i).mono (fun _ hx => hx.1))
    (fun i x hx hz c hc => by rw [hscale i c hc x hx.1,hz,smul_zero])
    (fun i w hw hx hz => hBreg i w hw hx.1 hz hx.2) hcodim (by
      intro y hy hb
      have point := P.point y hy
      have hfail : ¬ InstalledCubicAt j C β mask (P.φ y) :=
        fun h => (point.installedCubic_iff a β mask).mp h hb
      obtain ⟨i,hi,hz,hreg⟩ := hcoverB _ point.nonzero point.right hfail
      exact ⟨i,⟨hi,hreg⟩,hz⟩)
  letI : Countable J := hJ
  exact ⟨ht,P,J,hJ,charts,(P.groups a hn hC hY hD hrank hrows β mask).offImages charts⟩

end CriticalEmbedding.SignedPencils.P03
