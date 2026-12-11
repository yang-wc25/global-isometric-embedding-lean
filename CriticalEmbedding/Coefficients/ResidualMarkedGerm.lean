import CriticalEmbedding.Coefficients.ResidualMarkedSplitting
import CriticalEmbedding.Coefficients.DiscriminantCostalkTransport

/-!
# A common neighborhood for the marked normal comparison

In the original projected-root germ the read of the central marked
derivative is the identity. The derivative along the implicitly solved
mark varies continuously. Invertibility of the read therefore persists.
On that whole neighborhood, the original parameter normal in the
marked quotient is calculated by the derivative of the scalar residual.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.ResidualMarkedGerm

open Set Function Filter Module FlagStarRows ResidualMarkedSplitting IncidenceOrientation
open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalHomologyCostalk
open scoped Classical Topology ContDiff

variable {P Z Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {S : P×Z → Y} {a : P} {u : Z} (G : RegularProjectionGerm S a u)

def parameterD (p : P) := fderiv ℝ (fun t => S (t,G.mark p)) p
def markD (p : P) := fderiv ℝ (fun t => S (p,t)) (G.mark p)

theorem markD_continuous : ContinuousAt (markD G) a := by
  let graph := fun p : P => (p,G.mark p)
  have cont : ContinuousAt graph a := continuousAt_id.prodMk G.mark_smooth.continuousAt
  have atG : ContDiffAt ℝ ∞ S (graph a) := by change ContDiffAt ℝ ∞ S (a,G.mark a); rw [G.mark_at]; exact G.section_smooth
  have dcont := (atG.continuousAt_fderiv (by simp)).comp cont
  have regular : ∀ᶠ p in 𝓝 a,DifferentiableAt ℝ S (graph p) :=
    cont ((atG.of_le (m := 1) (by simp)).eventually (by simp) |>.mono fun _ h => h.differentiableAt (by simp))
  have main : ContinuousAt (fun p : P => (fderiv ℝ S (graph p)).comp (ContinuousLinearMap.inr ℝ P Z)) a :=
    dcont.clm_comp continuousAt_const
  apply main.congr_of_eventuallyEq
  filter_upwards [regular] with p hp
  let insert : Z → P×Z := fun z => (p,z)
  have di : HasFDerivAt insert (ContinuousLinearMap.inr ℝ P Z) (G.mark p) :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) p (G.mark p)
  have ds : HasFDerivAt S (fderiv ℝ S (graph p)) (insert (G.mark p)) := hp.hasFDerivAt
  exact (ds.comp (G.mark p) di).fderiv

theorem invertible_read_near :
    ∀ᶠ p in 𝓝 a,Bijective (G.read.comp (markD G p)) := by
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ _
  let e := ContinuousLinearEquiv.refl ℝ Z
  have co : ContinuousAt (fun p => G.read.comp (markD G p)) a := continuousAt_const.clm_comp (markD_continuous G)
  have center : G.read.comp (markD G a)=e.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change G.read (fderiv ℝ (fun t => S (a,t)) (G.mark a) v)=v
    rw [G.mark_at]
    exact G.read_mark_derivative v
  have invertible : range ((↑) : (Z ≃L[ℝ] Z) → (Z →L[ℝ] Z)) ∈ 𝓝 (G.read.comp (markD G a)) := by
    rw [center]
    exact e.nhds
  have near : ∀ᶠ p in 𝓝 a,G.read.comp (markD G p)∈range ((↑) : (Z ≃L[ℝ] Z) → (Z →L[ℝ] Z)) :=
    co invertible
  filter_upwards [near] with p hp
  obtain ⟨d,h⟩ := hp
  rw [← h]
  exact d.bijective

theorem derivatives_near :
    ∀ᶠ p in 𝓝 a,∃ inv : Bijective (G.read.comp (markD G p)),
      ∀ v : P,trueQuotient G.read (markD G p) inv ((markD G p).toLinearMap.range.mkQ (parameterD G p v))=
        fderiv ℝ G.residual p v := by
  let graph := fun p : P => (p,G.mark p)
  have cont : ContinuousAt graph a := continuousAt_id.prodMk G.mark_smooth.continuousAt
  have atG : ContDiffAt ℝ ∞ S (graph a) := by change ContDiffAt ℝ ∞ S (a,G.mark a); rw [G.mark_at]; exact G.section_smooth
  have sNear : ∀ᶠ p in 𝓝 a, ContDiffAt ℝ 1 S (graph p) :=
    cont ((atG.of_le (m := 1) (by simp)).eventually (by simp))
  have mNear := (G.mark_smooth.of_le (m := 1) (by simp)).eventually (by simp)
  have fNear := (G.residual_smooth.of_le (m := 1) (by simp)).eventually (by simp)
  filter_upwards [invertible_read_near G,sNear,mNear,fNear,G.equation_on_graph.eventually_nhds] with p inv sm dm df law
  exact ⟨inv,residual_on_quotient S G.mark G.read G.residual p (sm.differentiableAt (by simp))
    (dm.differentiableAt (by simp)) (df.differentiableAt (by simp)) law inv⟩

variable {O goodSet : Set P} (H : ResidualCoordinates G.residual a O)
  (good : ∀ p∈H.chart.source,p∈goodSet ↔ (H.chart p).2≠0) (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ G.read.ker=c)

/-- The model of the tangent and equation coordinates is fixed on the
whole marked chart. The displayed output is the true integral local
group of the parameter complement at the point in question. -/
def nearbyCostalk (p : Locus H) (inv : Bijective (G.read.comp (markD G p.val))) :
    RelativeLattice (Fin (Module.finrank ℝ Z)) (Fin c) Z Y ≃+ costalk goodSet p.val c :=
  let b := (Module.finBasis ℝ G.read.ker).reindex (finCongr dim)
  (determinant G.read (markD G p.val) inv (Module.finBasis ℝ Z) b).trans
    ((NormalOrientationClass.positiveClassIso pos b).symm.trans
      (trivialization H goodSet good p c).symm)

theorem local_normal_quotient :
    ∃ U : Set P,IsOpen U ∧ a∈U ∧ U⊆H.chart.source ∧
      ∀ p∈U,∃ inv : Bijective (G.read.comp (markD G p)),
        (∀ v : P,trueQuotient G.read (markD G p) inv ((markD G p).toLinearMap.range.mkQ (parameterD G p v))=
          fderiv ℝ G.residual p v) ∧
        (∀ z : Z,normalComponent G.read (markD G p) inv (markD G p z)=0) ∧
        ∀ r : G.read.ker,normalComponent G.read (markD G p) inv r.val=r := by
  obtain ⟨U,incl,op,has⟩ := mem_nhds_iff.mp (derivatives_near G)
  refine ⟨U∩H.chart.source,op.inter H.chart.open_source,⟨has,H.center⟩,inter_subset_right,?_⟩
  intro p hp
  obtain ⟨inv,d⟩ := incl hp.1
  exact ⟨inv,d,normalComponent_B G.read (markD G p) inv,normalComponent_kernel G.read (markD G p) inv⟩

#print axioms invertible_read_near
#print axioms derivatives_near
#print axioms nearbyCostalk
#print axioms local_normal_quotient

end CriticalEmbedding.Coefficients.ResidualMarkedGerm
