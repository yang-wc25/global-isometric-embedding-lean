import CriticalEmbedding.Coefficients.DeletionHomologyComparison
import CriticalEmbedding.Coefficients.LiftedIncidenceAvoidance

/-! Coherent singular trajectories on the actual marking cover.
All simplex levels, faces, times and opposite orientation generators
use the lift of the single chosen trajectory downstairs. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

open Function Set CategoryTheory HomologicalComplex SingularCone SupportedSingular
open scoped Classical Topology

variable {Y B O : Type} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace O]
    (m : C(Y,B)) (π : C(O,B)) (cov : IsCoveringMap π) (δ : C(O,O)) (overBase : ∀ o,π (δ o)=π o)

private def liftAssignment {i : ℕ} (U : Assignment Y i) (u : beginAt U) : Assignment (MarkFiber m π) i :=
  fun f => liftMarkedTrack m π cov (U ((baseMap m π).comp f)) f (u _)

private theorem liftAssignment_start {i : ℕ} (U : Assignment Y i) (u : beginAt U) :
    beginAt (liftAssignment m π cov U u) :=
  fun f => liftMarkedTrack_zero m π cov _ f _

private theorem liftAssignment_fixed {i : ℕ} {A : Set Y} (U : Assignment Y i) (u : beginAt U)
    (fixed : fixesIn A U) : fixesIn ((baseMap m π) ⁻¹' A) (liftAssignment m π cov U u) := by
  intro f hf t v
  let H := liftAssignment m π cov U u f
  let stationary : C(unitInterval×Dom i,MarkFiber m π) := ⟨fun q => f q.2,f.continuous.comp continuous_snd⟩
  exact track_agrees m π cov H stationary v (fun s => fixed ((baseMap m π).comp f) hf s v) (liftAssignment_start m π cov U u f v) t

private theorem liftAssignment_deck {i : ℕ} (U : Assignment Y i) (u : beginAt U) :
    tracksCommute (TopCat.ofHom (sheetAction m π δ overBase)) (liftAssignment m π cov U u) := by
  intro f t x
  exact (ContinuousMap.congr_fun (liftMarkedTrack_deck m π cov (U ((baseMap m π).comp f)) f (u _) δ overBase)
    (t,x)).symm

/-- This is the original deck action. The proof of the face assertion
compares the two lifts at all times, including shared degenerate faces. -/
def liftedDeckTracks {A : Set Y} {k : ℕ} (P : AdjacentTracks A k) (paid : endsIn A P.upper) :
    DeckTracks (TopCat.ofHom (sheetAction m π δ overBase)) ((baseMap m π) ⁻¹' A) k where
  tracks := {
    lower := liftAssignment m π cov P.lower P.lower_start
    upper := liftAssignment m π cov P.upper P.upper_start
    upper_start := liftAssignment_start m π cov P.upper P.upper_start
    upper_fixed := liftAssignment_fixed m π cov P.upper P.upper_start P.upper_fixed
    faces := by
      intro f t i v
      let inc : C(unitInterval × Dom k,unitInterval × Dom (k+1)) :=
        ⟨fun q => (q.1,faceMap i q.2),continuous_fst.prodMk ((faceMap i).continuous.comp continuous_snd)⟩
      let H := (liftAssignment m π cov P.upper P.upper_start f).comp inc
      let K := liftAssignment m π cov P.lower P.lower_start (f.comp (faceMap i))
      exact track_agrees m π cov H K v (fun s => P.faces ((baseMap m π).comp f) s i v)
        ((liftAssignment_start m π cov P.upper P.upper_start f (faceMap i v)).trans
          (liftAssignment_start m π cov P.lower P.lower_start (f.comp (faceMap i)) v).symm) t }
  finish := fun f v => paid ((baseMap m π).comp f) v
  upper_commute := liftAssignment_deck m π cov δ overBase P.upper P.upper_start
  lower_commute := liftAssignment_deck m π cov δ overBase P.lower P.lower_start

/-- A change in the order of imposing a base restriction and pulling
back the two sheets carries every individual track through the same
homeomorphism. -/
def transportDeckTracks {X Z : TopCat.{0}} (e : X ≃ₜ Z) (σ : X ⟶ X) (τ : Z ⟶ Z)
    (eqn : ∀ x,e (σ x)=τ (e x)) (A : Set Z) {k : ℕ} (P : DeckTracks τ A k) :
    DeckTracks σ (e ⁻¹' A) k := by
  let tr {i : ℕ} (U : Assignment Z i) : Assignment X i :=
    fun f => (_root_.toContinuousMap e.symm).comp (U ((_root_.toContinuousMap e).comp f))
  have starts {i : ℕ} (U : Assignment Z i) (start : beginAt U) : beginAt (tr U) := by
    intro f v
    exact (congrArg e.symm (start ((_root_.toContinuousMap e).comp f) v)).trans (e.symm_apply_apply _)
  have commute {i : ℕ} (U : Assignment Z i) (hU : tracksCommute τ U) : tracksCommute σ (tr U) := by
    intro f t v
    have same : (_root_.toContinuousMap e).comp (σ.hom.comp f)=τ.hom.comp ((_root_.toContinuousMap e).comp f) :=
      ContinuousMap.ext fun x => eqn (f x)
    change e.symm (U ((_root_.toContinuousMap e).comp (σ.hom.comp f)) (t,v))=_
    rw [same,hU]
    change e.symm (τ (U ((_root_.toContinuousMap e).comp f) (t,v)))=σ (e.symm (U ((_root_.toContinuousMap e).comp f) (t,v)))
    apply e.injective
    rw [e.apply_symm_apply,eqn,e.apply_symm_apply]
  refine ⟨⟨tr P.tracks.lower,tr P.tracks.upper,starts _ P.tracks.upper_start,?_,?_⟩,?_,
    commute _ P.lower_commute,commute _ P.upper_commute⟩
  · intro f all t v
    exact (congrArg e.symm (P.tracks.upper_fixed ((_root_.toContinuousMap e).comp f) all t v)).trans (e.symm_apply_apply _)
  · intro f t i v
    exact congrArg e.symm (P.tracks.faces ((_root_.toContinuousMap e).comp f) t i v)
  · intro f v
    change e (e.symm (P.tracks.upper ((_root_.toContinuousMap e).comp f) (1,v)))∈A
    rw [e.apply_symm_apply]
    exact P.finish _ v

include cov in
private theorem deckTracksOfRemoval {A : Set Y} {b : ℕ} (remove : SimplexRemoval Aᶜ b) (k : ℕ) (fee : k<b) :
    Nonempty (DeckTracks (TopCat.ofHom (sheetAction m π δ overBase)) ((baseMap m π) ⁻¹' A) k) := by
  have trunc : SimplexRemoval Aᶜ (k+1) := fun j hj => remove j (by omega)
  obtain ⟨P,hP⟩ := coherent_skeleton_of_simplexRemoval A trunc k le_rfl
  exact ⟨liftedDeckTracks m π cov δ overBase P hP⟩

include cov in
/-- Signed homology after deletion on an actual pulled-back covering,
or after any equivariant change in the order of taking the subspaces. -/
theorem marked_deletion_isIso {X : TopCat.{0}} (e : X ≃ₜ MarkFiber m π) (σ : X ⟶ X)
    (eqn : ∀ x,e (σ x)=sheetAction m π δ overBase (e x)) (bad : Set Y) {b : ℕ}
    (remove : SimplexRemoval bad b) (k : ℕ) (fee : k+1<b) :
    let A := e ⁻¹' ((baseMap m π) ⁻¹' badᶜ)
    let inv : SignedExcision.Invariant σ A := fun x => by
      change (baseMap m π (e (σ x))∉bad) ↔ _
      rw [eqn]; rfl
    IsIso (homologyMap (SignedChainComplex.mapComplex (SignedSubspaceChains.deck σ A inv) σ (embed A)
      (SignedSubspaceChains.deck_embed σ A inv)) k) := by
  intro A inv
  have remove' : SimplexRemoval badᶜᶜ b := by simpa only [compl_compl] using remove
  have here (j : ℕ) (hj : j<b) : Nonempty (DeckTracks σ A j) := by
    obtain ⟨P⟩ := deckTracksOfRemoval m π cov δ overBase remove' j hj
    exact ⟨transportDeckTracks e σ _ eqn _ P⟩
  exact signed_deletion_isIso_of_tracks σ A inv k (here k (by omega)).some (here (k+1) fee).some

#print axioms liftedDeckTracks
#print axioms marked_deletion_isIso

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks
