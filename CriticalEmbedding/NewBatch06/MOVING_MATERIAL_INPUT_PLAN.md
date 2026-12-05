# H32. Moving-material primitive jets to the same spectral input germs

The original reuse direct agent owns MovingMaterialSpectralInputs.lean,
one public theorem. Root and the original proof direct agent independently
reviewed the complete contract. No production source exists at this freeze.
This is an input bridge only; it does not construct the geometric opening,
right nullity or material kernel sections, and it does not duplicate H31.

Fresh main 51681b9c78719bddd0a582f88438f776152a0541: all1611 external
source/docs/control Git blobs matched, 427 published owned files unchanged,
411 Issue comments read through7445492793. No root/Lake/pin or existing
foreign Lean changes occurred in this latest synchronization.

## Complete frozen Lean contract

```lean
import CriticalEmbedding.NewBatch06.MovingMaterialReadings
import CriticalEmbedding.NewBatch06.FixedMaterialCentral
import CriticalEmbedding.NewBatch06.PhysicalCompatibilityChart
import Mathlib.Analysis.Matrix.Normed

noncomputable section
open Set Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

theorem movingMaterial_spectral_input_germs
    {P V S N T ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (e : Basis ι ℝ V)
    (p₀ : P) (O : Set (P × ℝ)) (hO : IsOpen O) (hz₀ : (p₀, (0 : ℝ)) ∈ O)
    (m : P × ℝ → V) (B : (P × ℝ) × V → S →L[ℝ] N)
    (H : P × ℝ → S ≃L[ℝ] StrongDual ℝ S)
    (ξ : P × ℝ → StrongDual ℝ V) (r : P × ℝ → Fin 2 → StrongDual ℝ V)
    (Q : P × ℝ → Fin 2 → S)
    (target : Basis κ ℝ T)
    (red : (B ((p₀, (0 : ℝ)), m (p₀, 0))).ker →L[ℝ] T)
    (ξ₀ : StrongDual ℝ V) (r₀ : Fin 2 → StrongDual ℝ V) (a c₀ c₁ : κ → ℝ)
    (hm : ContDiffOn ℝ ∞ m O)
    (hB : ∀ z ∈ O, ContDiffAt ℝ ∞ B (z, m z))
    (hH : ContDiffOn ℝ ∞ (fun z => (H z).toContinuousLinearMap) O)
    (hpos : ∀ z ∈ O, ∀ q : S, q ≠ 0 → 0 < H z q q)
    (hsurj : ∀ z ∈ O, Function.Surjective (B (z, m z)))
    (hξ : ContDiffOn ℝ ∞ ξ O)
    (hr : ∀ ν, ContDiffOn ℝ ∞ (fun z => r z ν) O)
    (hQ : ∀ h, ContDiffOn ℝ ∞ (fun z => Q z h) O)
    (hcentral :
      let z₀ := (p₀, (0 : ℝ))
      let B₀ := B (z₀, m z₀)
      let D (z : P × ℝ) := fderiv ℝ (fun x : V => B (z,x)) (m z)
      let sharp (u : StrongDual ℝ B₀.ker) : S :=
        ((InnerProductSpace.toDual ℝ B₀.ker).symm u : B₀.ker)
      let row (v : κ → ℝ) : StrongDual ℝ B₀.ker :=
        (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red
      ∀ᶠ s in 𝓝 (0 : ℝ),
        let z := (p₀,s)
        B (z, m z) = B₀ ∧ D z = D z₀ ∧ H z = H z₀ ∧
        ξ z = ξ₀ ∧ r z = r₀ ∧ ∀ h : Fin 2, Q z h = sharp (![row a, row (c₀ + s • c₁)] h)) :
    let z₀ := (p₀, (0 : ℝ))
    let Bz (z : P × ℝ) := B (z, m z)
    let D (z : P × ℝ) := fderiv ℝ (fun x : V => B (z,x)) (m z)
    let B₀ := Bz z₀
    let sharp (u : StrongDual ℝ B₀.ker) : S :=
      ((InnerProductSpace.toDual ℝ B₀.ker).symm u : B₀.ker)
    let ref (k : κ) : S := sharp ((target.coord k).toContinuousLinearMap.comp red)
    let A := contractionKernelCovectorOperator j.toLinearMap
    let pos (β : StrongDual ℝ V) (q : S) (i : ι) : ℝ := (e.coord i) (A β q)
    let cov (z : P × ℝ) (angle β : StrongDual ℝ V) (q : S) (i : ι) : ℝ :=
      metricRowCoefficient (H z) (Bz z) (mixedStressCovector j angle β) (D z (e i) q)
    let Xref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => pos (r₀ ν) (ref k) i
    let Fref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => cov z₀ ξ₀ (r₀ ν) (ref k) i
    let X₀ := columnsOfRealImag (Xref 0) (Xref 1)
    let F₀ := columnsOfRealImag (Fref 0) (Fref 1)
    let Xraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => pos (r z ν) (Q z h) i
    let Fraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => cov z (ξ z) (r z ν) (Q z h) i
    let X (z : P × ℝ) := Fintype.linearCombination ℝ (Xraw z)
    let F (z : P × ℝ) := Fintype.linearCombination ℝ (Fraw z)
    let b (ν : Fin 2) : Fin 2 → ℝ := Pi.single ν 1
    (∀ ν : Fin 2, ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (fun y => X y (b ν)) z) ∧
      (∀ ν : Fin 2, ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (fun y => F y (b ν)) z) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),
        physicalRightColumns (X (p₀,s)) b = X₀ * realPairColumns a (c₀ + s • c₁) ∧
        physicalRightColumns (F (p₀,s)) b = F₀ * realPairColumns a (c₀ + s • c₁))

end CriticalEmbedding.NewBatch06
```

## Proof and consumer boundaries

1. Apply H27 contDiffOn_moving_material_readings once with parameter P×ℝ.
   D z is literally fderiv in the independent material variable x, then
   evaluation at m z. Open O and its central member convert the two actual
   ContDiffOn results to the full joint neighborhoods required by H30.
   Fin2 linearCombination evaluated at Pi.single ν 1 recovers the actual
   right reading; no output matrix smoothness is assumed.
2. Apply H26 fixedMaterial_central_readings_eq_reference_pair once on the
   whole reference time germ. Fix B₀, H z₀, D z₀, ξ₀ and r₀; use the explicit
   left row pair ![row a,row(c₀+s•c₁)]. Its three primitive central identities
   hold by reflexivity. The six supplied actual central identities rewrite
   the real raw X/F into those two reference tables. Only rewrite Bz z
   at the metricRowCoefficient argument, not an entire dependent context.
3. red and sharp always use the fixed B₀.ker. Q z h is in the common ambient
   S, so equality with sharp(row) requires no transport of moving kernels.
   The reference X₀/F₀ remain fixed and in the same order. Apply H30 at the
   consumer using a crossing certificate on exactly these reference tables;
   H24 then retains its separately explicit CompleteSpace P.

No CompleteSpace P, desired hX/hF/hmatch, independent matrix choice or new
material differentiation result is introduced. Central row-value equality
alone does not imply equality of its first material jet. The D equality is
therefore explicit. For material data depending only on the external p,
all central material identities reduce definitionally; the actual selected
angular/right/left frame remains an original geometric obligation. Away
from the central slice the material data may vary freely subject to the
stated regularity, positivity and surjectivity. The same material basis
and stress representation must be used throughout.

See logs/drafts/moving-spectral-gap-review.md for the manuscript check and
its counterexample to inferring a jet from a row value. That draft is a
source-level review, not a compiled proof or a fatal manuscript flaw.
