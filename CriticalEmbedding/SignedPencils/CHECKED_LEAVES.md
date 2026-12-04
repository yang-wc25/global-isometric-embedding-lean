# Checked isolated leaves

The later extension [Checks/WeakReadingLinear.lean](Checks/WeakReadingLinear.lean) constructs the linear reading and proves membership and quotient-kernel membership modulo a finite-dimensional earlier-reading space. Its exact SHA-256 is `7fe4e02f457d255945ed5a19f38090ad438ebd839da7df33fedad48cbf0f3218`. The [first build](logs/weak-reading-linear.log) and [independent recheck](logs/weak-reading-linear-independent.log) both exited 0. Each of its five audited declarations has only `propext`, `Classical.choice`, and `Quot.sound`. This is an isolated Phase 1 check; the geometric dimension and simultaneous selection arguments remain open. The two earlier complete pointwise sources are retained below.

These are exact sources of Phase 1 checks, not shared proof integration. They are deliberately embedded as text: the common interfaces have not been frozen. Extract each code block into its own file to reproduce the corresponding run. The general pencil theorem, simultaneous election and global embedding remain unproved.

## Pointwise actual pencil and Schur restriction

Source SHA-256: `7729fc3634aaaea27f18ebe5bd699da4103f1553de4d49687d8efd43f336b754`. The source compiled using Lean 4.35.0 and the pinned Mathlib; see [logs/pointwise-probe-overlay.log](logs/pointwise-probe-overlay.log).

```lean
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
```

## Actual weak reading: existence and uniqueness

Source SHA-256: `05bb647e7ec3aae3f7f6711891a6f88bfd31e129ff2869ab0c9d802d14c9fba5`. The source compiled using Lean 4.35.0 and the pinned Mathlib; see [logs/weak-reading-success.log](logs/weak-reading-success.log).

```lean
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
```

The five arithmetic statements and their complete exact source are in `PROOF_BLUEPRINT.md`; their last independently repeated receipt is `logs/numeric-probe.log`.
