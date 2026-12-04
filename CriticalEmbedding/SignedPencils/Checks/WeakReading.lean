import Mathlib.Algebra.Module.NatInt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace SignedPencilScratch

variable {𝕜 X E : Type*} [Field 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [AddCommGroup E] [Module 𝕜 E]
variable (W : Submodule 𝕜 (LinearMap.BilinForm 𝕜 X)) (C : W →ₗ[𝕜] E)

-- F04/S04 exports also give ∀ q : W, (q : LinearMap.BilinForm 𝕜 X).IsSymm
-- Paper's K is precisely C.ker. Its inclusion in forms is a composition.
def kernelForm : C.ker →ₗ[𝕜] LinearMap.BilinForm 𝕜 X :=
  W.subtype.comp C.ker.subtype

def pencilAt (u : X) : X →ₗ[𝕜] Module.Dual 𝕜 C.ker :=
  ((kernelForm W C).flip u).flip

def leftAt (u : X) : Submodule 𝕜 C.ker :=
  ((kernelForm W C).flip u).ker

def rightAt (u : X) : Submodule 𝕜 X :=
  (pencilAt W C u).ker

def schurAt (u η : X) : leftAt W C u →ₗ[𝕜] Module.Dual 𝕜 (rightAt W C u) :=
  ((kernelForm W C).flip η).domRestrict₁₂ (leftAt W C u) (rightAt W C u)

/-- The weak reading of 1923 descends from the actual held space by its measurement. -/
theorem existsUnique_weakReading (hC : Function.Surjective C) (u : X)
    (b : rightAt W C u) :
    ∃! ell : Module.Dual 𝕜 E, ∀ q : W,
      ell (C q) = (q : LinearMap.BilinForm 𝕜 X) u (b : X) := by
  -- The existing module determines additive inverses on the held space.
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup 𝕜
  let read : Module.Dual 𝕜 W := (W.subtype.flip u).flip (b : X)
  have hright : pencilAt W C u (b : X) = 0 := b.property
  have hann : read ∈ C.ker.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator read).2
    intro q hq
    exact DFunLike.congr_fun hright (⟨q, hq⟩ : C.ker)
  have hrange : read ∈ LinearMap.range C.dualMap := by
    have heq : LinearMap.range C.dualMap = C.ker.dualAnnihilator :=
      LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective (R := 𝕜) (M := W) (M' := E) C hC
    exact heq.symm ▸ hann
  obtain ⟨ell, hell⟩ := LinearMap.mem_range.mp hrange
  have hread (q : W) : ell (C q) = (q : LinearMap.BilinForm 𝕜 X) u (b : X) :=
    DFunLike.congr_fun hell q
  refine ⟨ell, hread, ?_⟩
  intro μ hμ
  apply LinearMap.ext
  intro e
  obtain ⟨q, rfl⟩ := hC e
  exact (hμ q).trans (hread q).symm

#print axioms existsUnique_weakReading

end SignedPencilScratch
