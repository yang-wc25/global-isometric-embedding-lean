import CriticalEmbedding.NewBatch10.StableTrivializationInput

/-!
# Restricting a smooth trivialization of the full stable bundle

The direct sums in lines 162–174 of the fixed manuscript are fiberwise.
The auxiliary summand may be a nontrivial vector bundle. Its zero section
embeds the tangent vectors together with two real coordinates into the
full stable total space.
-/

noncomputable section

open Manifold Bundle
open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

variable {n N : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "T" => (TangentSpace IM : M → Type _)
local notation "P" => (ℝ × ℝ)

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (U : M → Type*) [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
  [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace F U)]
  [FiberBundle F U] [VectorBundle ℝ F U]

local notation "S" => ((E n × F) × P)
local notation "Stable" => ((T ×ᵇ U) ×ᵇ Bundle.Trivial M P)

/-- Insert the zero vector of the auxiliary fiber, retaining the base point,
the actual tangent vector, and both distinguished line coordinates. -/
def stableSummandInclusion (z : TangentBundle IM M × P) : TotalSpace S Stable :=
  ⟨z.1.proj, ((z.1.2, 0), z.2)⟩

/-- In each product-bundle chart the inclusion has the tangent coordinates,
the coordinates of the actual auxiliary zero section, and the identity on
the two real coordinates. -/
theorem contMDiff_stableSummandInclusion :
    ContMDiff ((IM).tangent.prod 𝓘(ℝ, P)) ((IM).prod 𝓘(ℝ, S)) ∞
      (stableSummandInclusion (n := n) F U) := by
  have htan : ContMDiff ((IM).tangent.prod 𝓘(ℝ, P)) (IM).tangent ∞
      (Prod.fst : TangentBundle IM M × P → TangentBundle IM M) := contMDiff_fst
  have hpar : ContMDiff ((IM).tangent.prod 𝓘(ℝ, P)) 𝓘(ℝ, P) ∞
      (Prod.snd : TangentBundle IM M × P → P) := contMDiff_snd
  have hbase : ContMDiff ((IM).tangent.prod 𝓘(ℝ, P)) IM ∞
      (fun z : TangentBundle IM M × P ↦ z.1.proj) := (Bundle.contMDiff_proj T).comp htan
  have hzero : ContMDiff ((IM).tangent.prod 𝓘(ℝ, P)) ((IM).prod 𝓘(ℝ, F)) ∞
      (fun z : TangentBundle IM M × P ↦ zeroSection F U z.1.proj) :=
    (Bundle.contMDiff_zeroSection ℝ U).comp hbase
  intro z
  have ht := (Bundle.contMDiffAt_totalSpace.mp (htan z)).2
  have hu := (Bundle.contMDiffAt_totalSpace.mp (hzero z)).2
  exact Bundle.contMDiffAt_totalSpace.mpr
    ⟨hbase z, (ht.prodMk_space hu).prodMk_space (hpar z)⟩

/-- Smoothness of the full forward evaluation on the stable bundle supplies
the single restricted smoothness hypothesis for the orthogonal tangent
construction. The auxiliary bundle may vary over the base. -/
theorem contMDiff_stableTangentRestriction_of_full
    (e : (x : M) → ((TangentSpace IM x × U x) × P) ≃ₗ[ℝ] E N)
    (he : ContMDiff ((IM).prod 𝓘(ℝ, S)) 𝓘(ℝ, E N) ∞
      (fun z : TotalSpace S Stable ↦ e z.proj z.2)) :
    ContMDiff ((IM).tangent.prod 𝓘(ℝ, P)) 𝓘(ℝ, E N) ∞ (stableTangentRestriction e) :=
  he.comp (contMDiff_stableSummandInclusion (n := n) F U)

#print axioms contMDiff_stableSummandInclusion
#print axioms contMDiff_stableTangentRestriction_of_full

end CriticalEmbedding.NewBatch10
