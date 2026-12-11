import CriticalEmbedding.Coefficients.DeletionStraighteningPrism
import CriticalEmbedding.Coefficients.IntegralHomologyComparison
import CriticalEmbedding.Coefficients.SignedSubspaceChains

/-! Homology of the actual inclusion of the complement of the exceptional set.
An ambient cycle moves into that complement through its own prism.
An ambient filling with retained boundary moves to a retained filling
with the identical boundary. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

open CategoryTheory CategoryTheory.Limits HomologicalComplex Function Set
  SingularSubdivision SingularSubdivision.Realization SingularCone SupportedSingular TwoOpenExcision
  SingularChainComparison IntegralHomologyComparison SignedSingular
open scoped Classical Simplicial

/-- The degreewise inclusion is the given chain map. The two explicit
boundary identities below identify its own map on homology. -/
private theorem inclusion_iso_of_actual_chains {K L : ChainComplex IntMod ℕ} (φ : K ⟶ L) (k : ℕ)
    (inj : ∀ j,Injective (φ.f j))
    (move : ∀ y : L.X k,L.d k (k-1) y=0 →
      ∃ (b : L.X (k+1)) (x : K.X k),y=L.d (k+1) k b+φ.f k x)
    (fill : ∀ (b : L.X (k+1)) (x : K.X k),L.d (k+1) k b=φ.f k x →
      ∃ a : K.X (k+1),L.d (k+1) k (φ.f (k+1) a)=φ.f k x) :
    IsIso (homologyMap φ k) := by
  apply chain_isIso φ k
  apply isIso_of_representatives_and_fillings (chainArrow φ k)
  · intro y
    let y₀ : L.X k := y.val
    have cycle : L.d k (k-1) y₀=0 := y.property
    obtain ⟨b,x,eq⟩ := move y₀ cycle
    have closed : K.d k (k-1) x=0 := by
      apply inj (k-1)
      have commute := congrArg (fun h : K.X k ⟶ L.X (k-1) => h x) (φ.comm k (k-1))
      have yy := congrArg (L.d k (k-1)) eq
      have dd : L.d k (k-1) (L.d (k+1) k b)=0 :=
        congrArg (fun h : L.X (k+1) ⟶ L.X (k-1) => h b) (L.d_comp_d (k+1) k (k-1))
      change L.d k (k-1) (φ.f k x)=φ.f (k-1) (K.d k (k-1) x) at commute
      change L.d k (k-1) y₀=L.d k (k-1) (L.d (k+1) k b+φ.f k x) at yy
      rw [cycle,map_add,dd,zero_add,commute] at yy
      exact yy.symm.trans (map_zero _).symm
    refine ⟨⟨x,closed⟩,b,?_⟩
    change L.d (k+1) k b=y₀-φ.f k x
    rw [eq,add_sub_cancel_right]
  · intro x hx
    obtain ⟨b,hb⟩ := hx
    obtain ⟨a,ha⟩ := fill b x.val hb
    refine ⟨a,inj k ?_⟩
    have commute := congrArg (fun h : K.X (k+1) ⟶ L.X k => h a) (φ.comm (k+1) k)
    exact commute.symm.trans ha

private theorem choose_removal_tracks {Y : TopCat.{0}} {B : ℕ} (A : Set Y)
    (remove : SimplexRemoval Aᶜ B) (k : ℕ) (hk : k<B) :
    ∃ P : AdjacentTracks A k,endsIn A P.upper := by
  have trunc : SimplexRemoval Aᶜ (k+1) := fun j hj => remove j (by omega)
  exact coherent_skeleton_of_simplexRemoval A trunc k le_rfl

private theorem integral_move {Y : TopCat.{0}} (A : Set Y) {k : ℕ}
    (P : AdjacentTracks A k) (finish : endsIn A P.upper)
    (y : SingularChain Y k) (hy : (complex Y).d k (k-1) y=0) :
    ∃ (b : SingularChain Y (k+1)) (x : SingularChain (TopCat.of A) k),
      y=differential Y k b+push (embed A) k x := by
  have kept := assignedLast_inside A P.upper finish y
  rw [←range_push] at kept
  obtain ⟨x,hx⟩ := kept
  refine ⟨assignedPrism P.upper y,x,?_⟩
  rw [hx]
  cases k with
  | zero => exact assignedPrism_zero P.upper P.upper_start y
  | succ k =>
    have h := assignedPrism_succ P y
    have closed : differential Y k y=0 := by
      change (complex Y).d (k+1) k y=0 at hy
      rw [complex_d] at hy
      exact hy
    simpa only [closed,map_zero,zero_add] using h

/-- Below the two successive removal thresholds the inclusion of the
actual retained subspace induces an isomorphism on integral homology. -/
theorem integral_deletion_isIso {Y : TopCat.{0}} {B : ℕ} (A : Set Y) (remove : SimplexRemoval Aᶜ B)
    (k : ℕ) (fee : k+1<B) :
    IsIso (homologyMap (mapComplex (embed A)) k) := by
  apply inclusion_iso_of_actual_chains
  · intro j
    exact (show LeftInverse (retract A j) (push (embed A) j) from retract_push A).injective
  · intro y hy
    obtain ⟨P,hP⟩ := choose_removal_tracks A remove k (by omega)
    obtain ⟨b,x,eq⟩ := integral_move A P hP y hy
    refine ⟨b,x,?_⟩
    rw [complex_d]
    exact eq
  · intro b x eq
    rw [complex_d] at eq ⊢
    change differential Y k b=push (embed A) k x at eq
    obtain ⟨P,hP⟩ := choose_removal_tracks A remove (k+1) fee
    have kept := assignedLast_inside A P.upper hP b
    rw [←range_push] at kept
    obtain ⟨a,ha⟩ := kept
    refine ⟨a,?_⟩
    change differential Y k (push (embed A) (k+1) a)=push (embed A) k x
    rw [ha,lastChain_differential P b,eq]
    apply lastChain_inside P.lower P.lower_fixed
    rw [←range_push]
    exact ⟨x,rfl⟩

/-- Coherence with the original deck transformation on the two
adjacent levels needed by the boundary of a signed chain. -/
structure DeckTracks {Y : TopCat.{0}} (τ : Y ⟶ Y) (A : Set Y) (k : ℕ) where
  tracks : AdjacentTracks A k
  finish : endsIn A tracks.upper
  lower_commute : tracksCommute τ tracks.lower
  upper_commute : tracksCommute τ tracks.upper

private def signedLast {Y : TopCat.{0}} {k : ℕ} (τ : Y ⟶ Y) (U : Assignment Y (k+1))
    (h : tracksCommute τ U) : ChainGroup τ k →ₗ[ℤ] ChainGroup τ k :=
  SignedCoinvariant.descend (push τ k) (push τ k) (lastChain U) (assignedLast_deck τ U h)

private def signedTrackPrism {Y : TopCat.{0}} {k : ℕ} (τ : Y ⟶ Y) (U : Assignment Y (k+1))
    (h : tracksCommute τ U) : ChainGroup τ k →ₗ[ℤ] ChainGroup τ (k+1) :=
  SignedCoinvariant.descend (push τ k) (push τ (k+1)) (assignedPrism U) (assignedPrism_deck τ U h)

private theorem signedLast_project {Y : TopCat.{0}} {k : ℕ} (τ : Y ⟶ Y) (U : Assignment Y (k+1))
    (h : tracksCommute τ U) (a : SingularChain Y k) :
    signedLast τ U h (projection τ k a)=projection τ k (lastChain U a) := rfl

private theorem signedTrackPrism_project {Y : TopCat.{0}} {k : ℕ} (τ : Y ⟶ Y) (U : Assignment Y (k+1))
    (h : tracksCommute τ U) (a : SingularChain Y k) :
    signedTrackPrism τ U h (projection τ k a)=projection τ (k+1) (assignedPrism U a) := rfl

private theorem signed_track_identity {Y : TopCat.{0}} {A : Set Y} {k : ℕ} (τ : Y ⟶ Y)
    (P : DeckTracks τ A (k+1)) (a : ChainGroup τ (k+1)) :
    a=signedTrackPrism τ P.tracks.lower P.lower_commute (SignedSingular.boundary τ k a)+
      SignedSingular.boundary τ (k+1) (signedTrackPrism τ P.tracks.upper P.upper_commute a)+
        signedLast τ P.tracks.upper P.upper_commute a := by
  obtain ⟨c,rfl⟩ := projection_surjective τ (k+1) a
  rw [boundary_project,signedTrackPrism_project,signedTrackPrism_project,boundary_project,signedLast_project,
    ←map_add,←map_add]
  exact congrArg (projection τ (k+1)) (assignedPrism_succ P.tracks c)

private theorem signed_track_identity_zero {Y : TopCat.{0}} {A : Set Y} (τ : Y ⟶ Y)
    (P : DeckTracks τ A 0) (a : ChainGroup τ 0) :
    a=SignedSingular.boundary τ 0 (signedTrackPrism τ P.tracks.upper P.upper_commute a)+
      signedLast τ P.tracks.upper P.upper_commute a := by
  obtain ⟨c,rfl⟩ := projection_surjective τ 0 a
  rw [signedTrackPrism_project,boundary_project,signedLast_project,←map_add]
  exact congrArg (projection τ 0) (assignedPrism_zero P.tracks.upper P.tracks.upper_start c)

private theorem signed_last_boundary {Y : TopCat.{0}} {A : Set Y} {k : ℕ} (τ : Y ⟶ Y)
    (P : DeckTracks τ A (k+1)) (a : ChainGroup τ (k+1)) :
    SignedSingular.boundary τ k (signedLast τ P.tracks.upper P.upper_commute a)=
      signedLast τ P.tracks.lower P.lower_commute (SignedSingular.boundary τ k a) := by
  obtain ⟨c,rfl⟩ := projection_surjective τ (k+1) a
  rw [signedLast_project,boundary_project,lastChain_differential P.tracks c,boundary_project,signedLast_project]

private theorem signed_last_supported {Y : TopCat.{0}} {k : ℕ} {A : Set Y} (τ : Y ⟶ Y)
    (P : DeckTracks τ A k) (y : ChainGroup τ k) :
    signedLast τ P.tracks.upper P.upper_commute y∈SignedExcision.inside τ A k := by
  obtain ⟨c,rfl⟩ := projection_surjective τ k y
  exact ⟨lastChain P.tracks.upper c,assignedLast_inside A P.tracks.upper P.finish c,rfl⟩

private theorem signed_last_fixed {Y : TopCat.{0}} {k : ℕ} (τ : Y ⟶ Y) (A : Set Y)
    (U : Assignment Y (k+1)) (commute : tracksCommute τ U) (fixed : fixesIn A U)
    (y : ChainGroup τ k) (hy : y∈SignedExcision.inside τ A k) :
    signedLast τ U commute y=y := by
  obtain ⟨c,hc,rfl⟩ := hy
  exact congrArg (projection τ k) (lastChain_inside U fixed c hc)

private theorem signed_move {Y : TopCat.{0}} {k : ℕ} {A : Set Y} (τ : Y ⟶ Y)
    (P : DeckTracks τ A k) (y : ChainGroup τ k) (hy : (SignedChainComplex.complex τ).d k (k-1) y=0) :
    y=SignedSingular.boundary τ k (signedTrackPrism τ P.tracks.upper P.upper_commute y)+
      signedLast τ P.tracks.upper P.upper_commute y := by
  cases k with
  | zero => exact signed_track_identity_zero τ P y
  | succ k =>
    have closed : SignedSingular.boundary τ k y=0 := by
      change (SignedChainComplex.complex τ).d (k+1) k y=0 at hy
      rw [SignedChainComplex.complex_d] at hy
      exact hy
    simpa only [closed,map_zero,zero_add] using signed_track_identity τ P y

/-- The induced inclusion on original signed homology. Signed cycles
are moved after descending the prism, so an integral representative
may have nonzero boundary before passing to the signed quotient. -/
theorem signed_deletion_isIso_of_tracks {Y : TopCat.{0}} (τ : Y ⟶ Y) (A : Set Y)
    (iA : SignedExcision.Invariant τ A) (k : ℕ) (Pk : DeckTracks τ A k) (Pk₁ : DeckTracks τ A (k+1)) :
    IsIso (homologyMap (SignedChainComplex.mapComplex (SignedSubspaceChains.deck τ A iA) τ (embed A)
      (SignedSubspaceChains.deck_embed τ A iA)) k) := by
  apply inclusion_iso_of_actual_chains
  · intro j
    exact (show LeftInverse (SignedSubspaceChains.retraction τ A iA j) (SignedSubspaceChains.extension τ A iA j)
      from SignedSubspaceChains.retraction_extension τ A iA).injective
  · intro y hy
    have kept := signed_last_supported τ Pk y
    rw [←SignedSubspaceChains.range_extension τ A iA] at kept
    obtain ⟨x,hx⟩ := kept
    refine ⟨signedTrackPrism τ Pk.tracks.upper Pk.upper_commute y,x,?_⟩
    rw [SignedChainComplex.complex_d]
    change y=SignedSingular.boundary τ k (signedTrackPrism τ Pk.tracks.upper Pk.upper_commute y)+SignedSubspaceChains.extension τ A iA k x
    rw [hx]
    exact signed_move τ Pk y hy
  · intro b x eq
    rw [SignedChainComplex.complex_d] at eq ⊢
    change SignedSingular.boundary τ k b=SignedSubspaceChains.extension τ A iA k x at eq
    have kept := signed_last_supported τ Pk₁ b
    rw [←SignedSubspaceChains.range_extension τ A iA] at kept
    obtain ⟨a,ha⟩ := kept
    refine ⟨a,?_⟩
    change SignedSingular.boundary τ k (SignedSubspaceChains.extension τ A iA (k+1) a)=SignedSubspaceChains.extension τ A iA k x
    rw [ha,signed_last_boundary τ Pk₁ b,eq]
    apply signed_last_fixed τ A Pk₁.tracks.lower Pk₁.lower_commute Pk₁.tracks.lower_fixed
    rw [←SignedSubspaceChains.range_extension τ A iA]
    exact ⟨x,rfl⟩

#print axioms integral_deletion_isIso
#print axioms signed_deletion_isIso_of_tracks

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks
