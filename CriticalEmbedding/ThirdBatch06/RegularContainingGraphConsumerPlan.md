# Two independent applications of the first-equation containing graph

**Phase-one proposal, proof-free.** The proposed `CriticalEmbedding/ThirdBatch06/RegularContainingGraphChecks.lean` contains two anonymous examples, both consuming `CriticalEmbedding.ThirdBatch06.exists_regular_containing_graph_preserving_first_zero`. It imports the one proposed public producer and exports zero new public names. The two original declaration texts are copied from the pinned ThirdBatch05 handoff, in their original order. Each hash includes the final line feed. [Fixed consumer contracts](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/e8f83e3956d7709bea0cfee3e867b6fe4d941f94/CriticalEmbedding/ThirdBatch05/GEOMETRIC_HANDOFF.md#L125)

## Reader one: projection from the first zero set

The first block includes the single file preamble followed by the first anonymous head. It is 1,297 bytes, SHA-256 `f4889a626be28bcb2749ca5b8f2537a57db8d36045ad9e887b5872534acc08cb`. The preamble is 157 bytes. The suffix starting at `example` is the original 1,140-byte head, SHA-256 `a9123a82696c1dde87e82ac8be34cbe7d5af4ae696f820a09fca048658146b13`, Git blob `d312c8eb7be5ad496e8a87c06433c17a735d4e1b`.

```lean
import CriticalEmbedding.ThirdBatch06.RegularContainingGraph

namespace CriticalEmbedding.ThirdBatch06

open Set
open scoped ContDiff

universe uE uF uG uY

example
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y : Type uY} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U R : Set E} (hU : IsOpen U) {f₁ : E → F} {f₂ : E → G}
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (h₂ : ContDiffOn ℝ ∞ f₂ U)
    {x : E} (hx : x ∈ U) (hz₁ : f₁ x = 0) (hz₂ : f₂ x = 0)
    (hsurj : Function.Surjective (fderiv ℝ f₁ x))
    (hR : ∀ y ∈ R, f₁ y = 0 ∧ f₂ y = 0)
    (σ : E → Y) (hσ : ContDiffOn ℝ ∞ σ (U ∩ f₁ ⁻¹' {0}))
    (r : ℕ) (hr : r ≤ Module.finrank ℝ (fderiv ℝ (fun y : E => (f₁ y, f₂ y)) x).range) :
    let K := (fderiv ℝ (fun y : E => (f₁ y, f₂ y)) x).ker
    Module.finrank ℝ K ≤ Module.finrank ℝ E - r ∧
      ∃ (V : Set E) (W : Set K) (g : K → E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsOpen W ∧ (0 : K) ∈ W ∧
          ContDiffOn ℝ ∞ (σ ∘ g) W ∧ (∀ k ∈ W, f₁ (g k) = 0) ∧
          σ '' (R ∩ V) ⊆ (σ ∘ g) '' W
```

Use the original dimension equality and `hr` to bound the dimension of the same graph's domain. Each `g k` for `k ∈ W` lies in `V ∩ f₁ ⁻¹' {0}`; since `V ⊆ U`, this is in the precise domain where `hσ` is available. Composing on that set gives `ContDiffOn ℝ ∞ (σ ∘ g) W`. For each point of `R ∩ V`, `hR` supplies the two actual zero equations, and the graph's other inclusion gives a parameter in `W` mapping to that point. The reader asks for neither smoothness of `R` nor smoothness of `σ` outside the first zero set.

## Reader two: an unrestricted second target

The second block is the original 423-byte declaration head, SHA-256 `6e220c827f935394cb77aa81d19924bf712040bac0b2647e707e03612bf1fc46`, Git blob `c51ac5105f93837ba315bc019830126d609dc09f`. It shares the first block's namespace, opens and universes. The eventual proof follows this block and then closes that namespace.

```lean
example {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G] (v : G) :
    let f := fun p : ℝ × ℝ => (p.1, (p.1 + p.2 ^ 2) • v)
    let K := (fderiv ℝ f 0).ker
    ∃ (V : Set (ℝ × ℝ)) (W : Set K) (g : K → ℝ × ℝ),
      IsOpen V ∧ (0 : ℝ × ℝ) ∈ V ∧ IsOpen W ∧ (0 : K) ∈ W ∧
        ContDiffOn ℝ ∞ g W ∧ V ∩ f ⁻¹' {0} ⊆ g '' W ∧
          (∀ k ∈ W, (g k).1 = 0)
```

Apply the same public theorem to the coordinate projection and the smooth map `p ↦ (p.1 + p.2 ^ 2) • v` at zero. The first derivative is the surjective first-coordinate projection. The second field is smooth in the given normed vector space by scalar multiplication with a fixed vector. The two inclusions give the required witness host and first-coordinate identity for all parameters in the open set. The head permits every `v`, including `v=0`, every normed target `G`, and its separate universe.

The two examples validate a generic application and a concrete test of the retained first equation. They introduce no actual marked S02 block, subtype atlas, global projection or countable cover. Any later verification must elaborate both complete heads and proof bodies through the single producer import. This plan records zero native invocations and zero new claims.

