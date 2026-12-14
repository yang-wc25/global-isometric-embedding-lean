import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # Orient a harmonic in the chart of the retained letter

The mask and the two derivatives in the folded source use the original
cell. The harmonic itself uses its retained chart. Reversing the integer
label conjugates both readings without interchanging the two charts.
-/

noncomputable section
open Set Function Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff ComplexConjugate
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
variable {κ «ι» Cut M : Type*} {S : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {L : MixedPhysicalSite κ «ι» n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum L U V Z i Cut)
local notation "X" => CriticalEmbedding.E n

def historyOrientedRows (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (owner : «ι») (a : Fin G.count) (word : κ →₀ ℤ) :=
  let cell := mixedGridCell G.labels a
  let o := G.origin cell
  let e := L.chart owner
  quarticFoldedSourceRows tensor (U.carriers (L.phase o) (L.wavelength o))
    (V.carriers (L.phase o) (L.wavelength o)) (Z.carriers (L.phase o) (L.wavelength o))
    e (L.chart o) word i (fun x => G.partition cell (e.symm x))

theorem history_fine_signed_principal (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (owner : «ι») (a : Fin G.count) (s : κ →₀ ℤ)
    (orientation : mixedGridLabel G.labels a = s ∨ mixedGridLabel G.labels a = -s)
    (x y z : X) :
    let label := mixedGridLabel G.labels a
    let read := fun l => materialIntegerPhase l (L.phase owner) (L.wavelength owner) z *
      integerReturnPrincipal tensor (G.historyOrientedRows tensor owner a l) x y z
    (read label).re = (read s).re := by
  intro label read
  change label = s ∨ label = -s at orientation
  rcases orientation with same | reverse
  · rw [same]
  have phase : materialIntegerPhase (-s) (L.phase owner) (L.wavelength owner) z =
      conj (materialIntegerPhase s (L.phase owner) (L.wavelength owner) z) := by
    simpa only [zero_sub,materialIntegerPhase_zero,mul_one] using
      materialIntegerPhase_sub s 0 (L.phase owner) (L.wavelength owner) z
  have stress : integerReturnPrincipal tensor (G.historyOrientedRows tensor owner a (-s)) x y z =
      conj (integerReturnPrincipal tensor (G.historyOrientedRows tensor owner a s) x y z) := by
    dsimp only [historyOrientedRows]
    rw [quarticFoldedSourceRows_neg]
    simp [integerReturnPrincipal] <;> ring
  rw [reverse]
  dsimp only [read]
  rw [phase,stress,← map_mul,Complex.conj_re]

#print axioms historyOrientedRows
#print axioms history_fine_signed_principal

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
