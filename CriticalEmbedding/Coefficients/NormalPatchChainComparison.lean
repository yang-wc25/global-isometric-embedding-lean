import CriticalEmbedding.Coefficients.RelativeNormalPrism
import CriticalEmbedding.Coefficients.ResidualPatchOrientation

/-!
# Chain comparison inside a genuine common normal carrier

Take a prescribed target parameter patch. A smaller source patch is
constructed inside its preimage using the actual chart domains and the
normal derivative estimate. On this one source pair, contraction of
the tangent ball and rescaling of the normal disk give an integral
chain homotopy to the actual inclusion. All intermediate maps take
values in the original target patch, including its good subspace.
Precomposition restricts the resulting comparison along every face.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalPatchChainComparison

open Set Function CategoryTheory CategoryTheory.Limits Filter HomologicalComplex
open SingularChainComparison NormalDisk LocalRelativeHomology NormalProductPatches
open FlagStarRows.ClosedIncidence ResidualHomologyPatch ResidualChartTransition ResidualPatchOrientation
open scoped Classical Topology

theorem relative_comp {A B C : TopPair.{0}} (a : A ⟶ B) (b : B ⟶ C) :
    relativeMap (a ≫ b)=relativeMap a ≫ relativeMap b := by
  apply (cancel_epi (cokernel.π (mapComplex A.map))).mp
  rw [relativeMap_projection,← Category.assoc,relativeMap_projection,Category.assoc,relativeMap_projection]
  change mapComplex (TopPair.Hom.fst a ≫ TopPair.Hom.fst b) ≫ _=_
  rw [mapComplex_comp,Category.assoc]

def Related {A B : TopPair.{0}} (a b : A ⟶ B) : Prop :=
  Nonempty (_root_.Homotopy (relativeMap a) (relativeMap b))

theorem pre {A B C : TopPair.{0}} (a : A ⟶ B) {f g : B ⟶ C} (e : Related f g) :
    Related (a ≫ f) (a ≫ g) := by
  unfold Related
  rw [relative_comp,relative_comp]
  exact ⟨e.some.compLeft (relativeMap a)⟩

theorem post {A B C : TopPair.{0}} {f g : A ⟶ B} (e : Related f g) (b : B ⟶ C) :
    Related (f ≫ b) (g ≫ b) := by
  unfold Related
  rw [relative_comp,relative_comp]
  exact ⟨e.some.compRight (relativeMap b)⟩

theorem join {A B : TopPair.{0}} {f g h : A ⟶ B} (one : Related f g) (two : Related g h) :
    Related f h := ⟨one.some.trans two.some⟩

variable {P Y Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {F : P → Y} {G : P → Z} {a : P} {O V : Set P}
  (H : ResidualCoordinates F a O) (J : ResidualCoordinates G a V) (U : Set P)
  (hU : ∀ p∈H.chart.source,p∈U ↔ (H.chart p).2≠0)
  (jU : ∀ p∈J.chart.source,p∈U ↔ (J.chart p).2≠0)
  {s r t u : ℝ}

def diskRead (box : Box H s r) : originalPair H U s r ⟶ diskPair Y r :=
  (patchEquiv H U hU s r box).hom ≫ projection (TopCat.of (Base (F := F) (a := a) s))
    (X := TopCat.of (Disk Y r)) {v | (v:Y)≠0}

theorem diskRead_original (box : Box H s r) :
    diskRead H U hU box ≫ diskInclusion Y r=read H U hU s r := by
  apply MorphismProperty.Arrow.Hom.ext <;> rfl

/-- In the original parameter chart this prism never leaves the specified
patch, even for chains meeting the boundary of the closed normal disk. -/
theorem contract_base (hs : 0<s) (box : Box H s r) :
    Related (diskRead H U hU box ≫ testDisk H U hU hs box) (𝟙 (originalPair H U s r)) := by
  let B := TopCat.of (Base (F := F) (a := a) s)
  let A : Set (TopCat.of (Disk Y r)) := {v | (v:Y)≠0}
  let b : B := ⟨0,Metric.mem_ball_self hs⟩
  let slide := convexPatch (Base (F := F) (a := a) s) (convex_ball _ _) b
  let p := projection B (X := TopCat.of (Disk Y r)) A
  let i := insertion B (X := TopCat.of (Disk Y r)) A b
  let e : originalPair H U s r ≅ tube B A := patchEquiv H U hU s r box
  let track : TopPair.Homotopy (p ≫ i) (𝟙 (tube B A)) :=
    baseSlide B (X := TopCat.of (Disk Y r)) A b slide
  have localMove : Related (p ≫ i) (𝟙 (tube B A)) :=
    ⟨RelativeNormalPrism.between (f := p ≫ i) (g := 𝟙 _) track.fst track.snd (fun _ _ => rfl)⟩
  have moved := post (pre e.hom localMove) e.inv
  change Related ((e.hom ≫ p) ≫ i ≫ e.inv) _
  rw [Category.comp_id, e.hom_inv_id] at moved
  simpa only [Category.assoc] using moved

def placeDisk (ht : 0<t) (hu : 0<u) (box : Box J t u) : normalPair Z ⟶ originalPair J U t u :=
  diskRetraction Z u hu ≫ testDisk J U jU ht box

theorem contract_target (ht : 0<t) (hu : 0<u) (box : Box J t u) :
    Related (read J U jU t u ≫ placeDisk J U jU ht hu box) (𝟙 (originalPair J U t u)) := by
  unfold placeDisk
  rw [← diskRead_original J U jU box,Category.assoc,← Category.assoc (diskInclusion Z u),
    disk_roundtrip,Category.id_comp]
  exact contract_base J U jU ht box

/-- The cofinal chart comparison with its endpoints in the original
target pair. It can be applied to an entire product simplex and every
one of its faces without making a new homotopy or a new choice of sign. -/
theorem cofinal_carrier (ht : 0<t) (hu : 0<u) (box' : Box J t u) (N : Set P) (nhood : N∈𝓝 a) :
    ∃ s r : ℝ,∃ hs : 0<s,∃ hr : 0<r,∃ box : Box H s r,∃ sub : patch H s r⊆patch J t u,
      patch H s r⊆N ∧ Related
        (read H U hU s r ≫ normalLinear (normalEquiv H J (same_actual H J U hU jU)) ≫ placeDisk J U jU ht hu box')
        (overlapMap H J U sub) := by
  obtain ⟨s,r₀,hs,hr₀,box₀,sub₀⟩ := cofinal H (inter_mem (patch_nhds J ht hu) nhood)
  let same := same_actual H J U hU jU
  let D := normalEquiv H J same
  obtain ⟨R,hR,close⟩ := nonzero_germ H J same
  let r := min r₀ R
  have hr : 0<r := lt_min hr₀ hR
  have in₀ : Metric.closedBall (0:Y) r ⊆ Metric.closedBall 0 r₀ := Metric.closedBall_subset_closedBall (min_le_left ..)
  have inR : Metric.closedBall (0:Y) r ⊆ Metric.closedBall 0 R := Metric.closedBall_subset_closedBall (min_le_right ..)
  have box : Box H s r := fun _ h => box₀ ⟨h.1,in₀ h.2⟩
  have small : patch H s r⊆patch H s r₀ := fun _ h => ⟨h.1,h.2.1,in₀ h.2.2⟩
  let sub : patch H s r⊆patch J t u := fun _ h => (sub₀ (small h)).1
  let whole := overlapMap H J U sub
  let disk := testDisk H U hU hs box
  let src := diskRead H U hU box
  let rd := read J U jU t u
  let put := placeDisk J U jU ht hu box'
  have estimate (y : Y) (hy : y ∈ Metric.closedBall (0 : Y) r) :
      ‖normalTransition H J y - D y‖ ≤ inverseMargin D / 2 * ‖y‖ := close y (inR hy)
  have localMove : Related (linearMapOfDisk r D) (disk ≫ whole ≫ rd) := by
    change Related _ (testDisk H U hU hs box ≫ overlapMap H J U sub ≫ read J U jU t u)
    rw [actual_nonlinear H J U hU jU hs box sub estimate]
    exact ⟨RelativeNormalPrism.diskLinearization r hr (normalTransition H J) D (normal_zero H J)
      (normal_derivative H J same) (slice_continuous H J hs box sub) estimate⟩
  have tangent := post (contract_base H U hU hs box) (whole ≫ rd)
  have fromSource : Related (src ≫ disk ≫ whole ≫ rd) (whole ≫ rd) := by
    simpa only [Category.assoc,Category.id_comp] using tangent
  have readComparison : Related (src ≫ linearMapOfDisk r D) (whole ≫ rd) :=
    join (pre src localMove) fromSource
  have retract : Related ((whole ≫ rd) ≫ put) whole := by
    simpa only [Category.assoc,Category.comp_id] using pre whole (contract_target J U jU ht hu box')
  have total : Related ((src ≫ linearMapOfDisk r D) ≫ put) whole :=
    join (post readComparison put) retract
  refine ⟨s,r,hs,hr,box,sub,fun _ h => (sub₀ (small h)).2,?_⟩
  rw [← diskRead_original H U hU box]
  change Related ((src ≫ diskInclusion Y r) ≫ normalLinear D ≫ put) whole
  simpa only [disk_linear_factor,Category.assoc] using total

/-- Restriction along an actual map of pairs commutes strictly with
precomposition of the chosen prism. This applies to a face of any
dimension, including faces of faces. -/
theorem restriction_square {A B C E : TopPair.{0}} (face : A ⟶ B) (σ : B ⟶ C)
    {f g : C ⟶ E} (L : _root_.Homotopy (relativeMap f) (relativeMap g)) (i j : ℕ) :
    (relativeMap face).f i ≫ (L.compLeft (relativeMap σ)).hom i j =
      (L.compLeft (relativeMap (face ≫ σ))).hom i j := by
  rw [relative_comp]
  change _ = ((relativeMap face).f i ≫ (relativeMap σ).f i) ≫ L.hom i j
  exact (Category.assoc _ _ _).symm

#print axioms contract_base
#print axioms cofinal_carrier
#print axioms restriction_square

end CriticalEmbedding.Coefficients.NormalPatchChainComparison
