import CriticalEmbedding.Coefficients.SingularPrismNaturality
import CriticalEmbedding.Coefficients.ResidualPatchOrientation

/-!
# Relative prisms on original parameter pairs

The integral singular prism for a homotopy of parameter pairs descends
degreewise to the actual relative cokernel. Its value on each projected
chain is the projection of its ambient prism. In particular this
produces a chain homotopy for the nonlinear normal disk transition.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RelativeNormalPrism

open CategoryTheory CategoryTheory.Limits HomologicalComplex Function Set
open SingularChainComparison SingularSubdivision.Realization EquivariantSingularHomotopy
open LocalRelativeHomology NormalDisk ResidualHomologyPatch ResidualPatchOrientation
open FlagStarRows.ClosedIncidence ResidualChartTransition
open scoped Classical Topology

local notation "K" P => SingularChainComparison.relative P

def proj (P : TopPair.{0}) (i : ℕ) : (complex P.fst).X i ⟶ (K P).X i :=
  (cokernel.π (mapComplex P.map)).f i

theorem proj_condition (P : TopPair.{0}) (i : ℕ) : (mapComplex P.map).f i ≫ proj P i=0 :=
  congrArg (fun F : complex P.snd ⟶ K P => F.f i) (cokernel.condition (mapComplex P.map))

def degreeColimit (P : TopPair.{0}) (i : ℕ) :
    IsColimit (CokernelCofork.ofπ (proj P i) (proj_condition P i)) :=
  (CokernelCofork.isColimitMapCoconeEquiv (CokernelCofork.ofπ (cokernel.π (mapComplex P.map)) (cokernel.condition (mapComplex P.map))) (HomologicalComplex.eval _ _ i))
    (isColimitOfPreserves (HomologicalComplex.eval _ _ i) (cokernelIsCokernel (mapComplex P.map)))

theorem epi_proj (P : TopPair.{0}) (i : ℕ) : Epi (proj P i) :=
  Cofork.IsColimit.epi (degreeColimit P i)

theorem proj_d (P : TopPair.{0}) (i j : ℕ) :
    proj P i ≫ (K P).d i j=(complex P.fst).d i j ≫ proj P j :=
  (cokernel.π (mapComplex P.map)).comm i j

theorem proj_map {P Q : TopPair.{0}} (f : P ⟶ Q) (i : ℕ) :
    proj P i ≫ (relativeMap f).f i=(mapComplex (TopPair.Hom.fst f)).f i ≫ proj Q i :=
  congrArg (fun F : complex P.fst ⟶ K Q => F.f i) (relativeMap_projection f)

variable {P Q : TopPair.{0}} {f g : P ⟶ Q}
  (A : TopCat.Homotopy (TopPair.Hom.fst f) (TopPair.Hom.fst g))
  (B : TopCat.Homotopy (TopPair.Hom.snd f) (TopPair.Hom.snd g))
  (sq : ∀ t x,A (t,P.map x)=Q.map (B (t,x)))

include sq in
theorem prism_sub (i j : ℕ) :
    (mapComplex P.map).f i ≫ (integralHomotopy A).hom i j =
      (integralHomotopy B).hom i j ≫ (mapComplex Q.map).f j := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact integralHomotopy_natural B A P.map Q.map sq i j x

def lifted (i j : ℕ) :
    {u : (K P).X i ⟶ (K Q).X j //
      proj P i ≫ u=(integralHomotopy A).hom i j ≫ proj Q j} :=
  CokernelCofork.IsColimit.desc' (degreeColimit P i) ((integralHomotopy A).hom i j ≫ proj Q j) (by
    rw [← Category.assoc,prism_sub (f := f) (g := g) A B sq,Category.assoc,proj_condition,comp_zero])

/-- Before evaluating on cycles, the projected prism satisfies the chain
homotopy equation, including degree zero. -/
def between : _root_.Homotopy (relativeMap f) (relativeMap g) where
  hom i j := (lifted (f := f) (g := g) A B sq i j).val
  zero i j h := by
    letI := epi_proj P i
    apply (cancel_epi (proj P i)).mp
    rw [(lifted (f := f) (g := g) A B sq i j).property,(integralHomotopy A).zero i j h,zero_comp,comp_zero]
  comm n := by
    letI := epi_proj P n
    apply (cancel_epi (proj P n)).mp
    cases n with
    | zero =>
      rw [_root_.Homotopy.dNext_zero_chainComplex,_root_.Homotopy.prevD_chainComplex,zero_add,
        Preadditive.comp_add,proj_map,proj_map,← Category.assoc,(lifted (f := f) (g := g) A B sq 0 1).property,
        Category.assoc,proj_d,← Category.assoc,← Preadditive.add_comp]
      have h := (integralHomotopy A).comm 0
      rw [_root_.Homotopy.dNext_zero_chainComplex,_root_.Homotopy.prevD_chainComplex,zero_add] at h
      exact congrArg (fun F => F ≫ proj Q 0) h
    | succ n =>
      rw [_root_.Homotopy.dNext_succ_chainComplex,_root_.Homotopy.prevD_chainComplex,
        Preadditive.comp_add,Preadditive.comp_add,proj_map,proj_map]
      rw [← Category.assoc,proj_d,Category.assoc,(lifted (f := f) (g := g) A B sq n (n+1)).property,
        ← Category.assoc,← Category.assoc (proj P (n+1)),(lifted (f := f) (g := g) A B sq (n+1) (n+2)).property,
        Category.assoc ((integralHomotopy A).hom (n+1) (n+2)) (proj Q (n+2)) _,
        proj_d Q (n+2) (n+1),← Category.assoc ((integralHomotopy A).hom (n+1) (n+2)),
        ← Preadditive.add_comp,← Preadditive.add_comp]
      have h := (integralHomotopy A).comm (n+1)
      rw [_root_.Homotopy.dNext_succ_chainComplex,_root_.Homotopy.prevD_chainComplex] at h
      exact congrArg (fun F => F ≫ proj Q (n+1)) h

theorem between_project (i j : ℕ) :
    proj P i ≫ (between (f := f) (g := g) A B sq).hom i j=(integralHomotopy A).hom i j ≫ proj Q j :=
  (lifted (f := f) (g := g) A B sq i j).property

section Disk

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def diskLinearization (r : ℝ) (hr : 0<r) (v : E → F) (L : E ≃L[ℝ] F)
    (z : v 0=0) (d : HasFDerivAt v L.toContinuousLinearMap 0)
    (h : ContinuousOn v (Metric.closedBall 0 r))
    (bound : ∀ x ∈ Metric.closedBall (0 : E) r, ‖v x - L x‖ ≤ inverseMargin L / 2 * ‖x‖) :
    _root_.Homotopy (relativeMap (linearMapOfDisk r L))
      (relativeMap (nonlinearMapOfDisk r v L h bound)) :=
  between (f := linearMapOfDisk r L) (g := nonlinearMapOfDisk r v L h bound) (diskHomotopy v L r hr z d h) (puncturedHomotopy v L r hr z d h bound) (fun _ _ => rfl)

end Disk

#print axioms between
#print axioms diskLinearization

end CriticalEmbedding.Coefficients.RelativeNormalPrism
