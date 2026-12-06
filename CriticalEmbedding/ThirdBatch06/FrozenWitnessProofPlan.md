# Proof plan for the frozen witness

Status: source-level verification only. Neither FrozenWitness nor its proposed examples have been compiled. This file introduces no Lean declarations. It supplements the four existing proposal headers at SHA256 `2f73bb7791dbfe1c4cced7d0c639d88e9e69e4b840d0ad65f22639da0c801f60`.

## Existing APIs in the pin

The intended production import is only `CriticalEmbedding.ThirdBatch06.CubicWitness`. That file already imports `Mathlib.LinearAlgebra.Pi`, `Mathlib.LinearAlgebra.Dual.Lemmas` and `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`. The following names and argument orders were read from Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The table specializes semilinear signatures to the field setting used here.

| Existing API | Field-specialized signature or definitional reading | Pinned source |
| --- | --- | --- |
| `LinearMap.compLeft` | `(F : S →ₗ[K] Y) (ρ : Type*) → ((ρ → S) →ₗ[K] (ρ → Y))`; `F.compLeft ρ A a` reduces to `F (A a)`. | Mathlib/LinearAlgebra/Pi.lean:156 |
| `LinearMap.ker_compLeft` | `(F : S →ₗ[K] Y) (ρ : Type*) → (F.compLeft ρ).ker = Submodule.pi (Set.univ : Set ρ) (fun _ => F.ker)`. The right-hand side is a **submodule of ambient rows**, distinct as a Lean type from the row-wise function space `ρ → F.ker`. | Mathlib/LinearAlgebra/Pi.lean:442 |
| `LinearMap.mem_ker` | For `f : U →ₗ[K] V`, `x ∈ f.ker ↔ f x = 0`, definitionally. | Mathlib/Algebra/Module/Submodule/Ker.lean:63 |
| `Submodule.injective_subtype` | `(p : Submodule K S) → Function.Injective p.subtype`. | Mathlib/Algebra/Module/Submodule/LinearMap.lean:100 |
| `Submodule.mem_map` | `x ∈ p.map f ↔ ∃ y, y ∈ p ∧ f y = x`, definitional. | Mathlib/Algebra/Module/Submodule/Map.lean:89 |
| `Submodule.equivMapOfInjective` | `(f : U →ₗ[K] V) (i : Function.Injective f) (p : Submodule K U) → (p ≃ₗ[K] p.map f)`. The codomain of this equivalence matches the production definition of the direction subspace. | Mathlib/Algebra/Module/Submodule/Map.lean:145 |
| `LinearEquiv.finrank_eq` | `(e : U ≃ₗ[K] V) → Module.finrank K U = Module.finrank K V`. | Mathlib/LinearAlgebra/Dimension/Finrank.lean:115 |
| `LinearMap.finrank_range_add_finrank_ker` | With `[Module.Finite K U]`, `(f : U →ₗ[K] V) → Module.finrank K f.range + Module.finrank K f.ker = Module.finrank K U`. Only the domain must be finite. | Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean:173 |
| `Module.finrank_pi_fintype` | With `[Fintype ρ]`, finite free `M a`, `Module.finrank K ((a : ρ) → M a) = ∑ a, Module.finrank K (M a)`. Apply with `M := fun _ : ρ => F.ker`; the sum of a constant is the required cardinality times its dimension. | Mathlib/LinearAlgebra/Dimension/Constructions.lean:295 |

No theorem for injectivity of postcomposition is necessary: for `inc := F.ker.subtype.compLeft ρ`, an equality `inc d = inc d'` yields pointwise equality by `congrFun`; `Subtype.ext` then gives equality of each kernel-valued row. In particular the construction does not add a finite-dimensional target hypothesis to obtain a section.

## Proof checkpoints

1. For F3 use local names `L := F.compLeft ρ`, `inc := F.ker.subtype.compLeft ρ` and the frozen linear `T` of the statement. For every d, obtain `L (A + inc d) = L A` by function extensionality, `map_add`, and `(d a).property` after unfolding `LinearMap.mem_ker`. For a fixed j use the pointwise equality
   `(fun a => q j ((A + inc d) a)) = (fun a => q j (A a)) + (fun a => q j ((d a : F.ker) : S))`.
   Rewriting the *entire* table fed to `w j` retains its original value even when w is discontinuous. Linearity of that resulting functional and the definition of `weightedReadings` prove the increment formula.
2. Forward membership of the joint level set supplies `hL : L B = L A`. Set `d a := ⟨B a - A a, …⟩` where the missing proof is `map_sub` and `congrFun hL a`. Then `B = A + inc d` by extensionality. From the proven increment formula and the equality of witness tables, additive cancellation gives `T d = 0`. Membership in the translated image is witnessed by `inc d` and `Submodule.mem_map.mpr ⟨d, ..., rfl⟩`.
3. For the reverse inclusion remove the image existential and `Submodule.mem_map` to obtain d with `T d=0`. The two equalities from the first checkpoint immediately give the original two joint equations. This argument covers empty row/label types without a special branch.
4. For F4, change the target once to mention the same local `inc` and `T`. Set `p := T.ker`; the equivalence `Submodule.equivMapOfInjective inc hinc p` gives `finrank K p = finrank K (p.map inc)` in that order. Use the rank–nullity equalities for T and F. Rearrange in a `calc`: replace `dim D + dim(range T)` by `dim ((a : ρ) → F.ker)`, then by `|ρ| * dim(ker F)`; add `|ρ| * dim(range F)`, factor with `← Nat.mul_add`, and rewrite the sum inside the parentheses using rank–nullity for F (swap its summands first). This avoids treating multiplication of unknown naturals as Presburger arithmetic or charging the frozen values twice.

## Two-point regression on the same nonlinear map

Use `K := ℚ`, `S := ℚ × ℚ`, `Y := ℚ` and `ρ := J := Unit`. Take the actual projection F(x,y)=x, q⋆(x,y)=y. If p⋆ is the scalar projection on `Unit → ℚ`, use `w ⋆ t := t () • p⋆`. The resulting `frozenWeightedWitness` on an input table `A ()=(x,y)` has sole entry xy. Reuse these exact F,q,w in both examples.

| A | Freeze and witness | Actual joint level of arbitrary B | dim T.range | dim direction | F4 check |
| --- | --- | --- | --- | --- | --- |
| A()=(0,3) | (0,0) | B().1=0, with B().2 arbitrary | 0 | 1 | 1+0+1=2 |
| A()=(2,3) | (2,6) | B()=(2,3) | 1 | 0 | 0+1+1=2 |

For the first row, Ψ at x=0 is identically zero. Test a distinct level member, e.g. (0,11). For the second row, the original joint equations force 2·B().2=6, hence B().2=3 over ℚ. An anonymous check may identify both original level sets via function extensionality on Unit and evaluate their directions via F3. For an independent check of the ranks, the frozen operator at x=0 is identically zero; at x=2 it sends the actual kernel displacement (0,d) to 2d, hence is injective and surjective onto a one-dimensional target. For the same underlying Ψ the nonlinear increment in direction (1,1) at (0,0) is 1 while the two single-coordinate increments vanish. This guards against an invalid global linearization away from an F-level. No new named tests or dependencies are proposed at this stage.
