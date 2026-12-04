import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dual.Defs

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

example (u b : X) (q : C.ker) : pencilAt W C u b q = kernelForm W C q u b := rfl

example (u η : X) (q : leftAt W C u) (b : rightAt W C u) :
    schurAt W C u η q b = kernelForm W C q.1 η b.1 := rfl

example (u : X) : schurAt W C u u = 0 := by
  ext q b
  exact DFunLike.congr_fun q.property (b : X)

end SignedPencilScratch
