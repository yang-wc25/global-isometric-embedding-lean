import CriticalEmbedding.Coefficients.NormalCycleTruncation
import CriticalEmbedding.Coefficients.SignedCoverCone

/-!
# Original oriented rectangle operators on a two-open union

The domain of a local operator is the signed chain complex on the actual
restricted cover. The support complexes in the cover cone lie inside the
global signed chains. The support isomorphisms and their naturality transfer
the local operators and their overlap homotopy between these two models.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NormalThomCoverCone

open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open SingularChainComparison SignedSingular SignedExcision SignedSubspaceChains
open SignedCoverSequence SignedCoverHomology SignedNormalChainComparison
open NormalCycleTruncation OriginalNormalProductComparison NormalProductHomology NormalChains
open SingularSubdivision.Realization
open scoped Classical Topology

variable {X Y : TopCat.{0}} {τ : X ⟶ X} {υ : Y ⟶ Y} {c : ℕ} {P Q : TopPair.{0}}

def pull (f : X ⟶ Y) (equiv : τ ≫ f=f ≫ υ) (A : Operator υ c P) : Operator τ c P where
  value k := (A.value k).comp (SignedSingular.map τ υ f equiv k)
  zero_cycle v := A.zero_cycle _
  boundary k v := by
    change (relative P).d (c+k+1) (c+k) (A.value (k+1) (SignedSingular.map τ υ f equiv (k+1) v))=
      A.value k (SignedSingular.map τ υ f equiv k (SignedSingular.boundary τ k v))
    rw [A.boundary,SignedSingular.map_boundary]

theorem pull_chainMap (f : X ⟶ Y) (equiv : τ ≫ f=f ≫ υ) (A : Operator υ c P) :
    chainMap (pull f equiv A)=SignedChainComplex.mapComplex τ υ f equiv ≫ chainMap A := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply inclusion_injective P c k
  change NormalCycleTruncation.inclusion P c k (value (pull f equiv A) k z)=
    NormalCycleTruncation.inclusion P c k (value A k (SignedSingular.map τ υ f equiv k z))
  erw [value_read (pull f equiv A) k z,value_read A k] <;> rfl

theorem pull_move (f : X ⟶ Y) (equiv : τ ≫ f=f ≫ υ) (j : P ⟶ Q)
    (A : Operator υ c P) : pull f equiv (move j A)=move j (pull f equiv A) := rfl

theorem pull_vertex (f : X ⟶ Y) (equiv : τ ≫ f=f ≫ υ) (A : Operator υ c P)
    (σ : SingularSubdivision.Realization.Simplex X 0) :
    atVertex (pull f equiv A) σ=atVertex A (SignedSingular.post f σ) := by
  apply Subtype.ext
  change A.value 0 (projection υ 0 (SignedSingular.push f 0 (SingularSubdivision.Realization.atom σ)))=_
  rw [SignedSingular.push_atom] <;> rfl

variable (τ) {U V : Set X}

def supported (iU : Invariant τ U) (A : Operator (deck τ U iU) c P) :
    subComplex τ U ⟶ complex P c :=
  (supportedIso τ U iU).inv ≫ chainMap A

def restricted (h : V⊆U) (iV : Invariant τ V) (iU : Invariant τ U)
    (A : Operator (deck τ U iU) c P) : Operator (deck τ V iV) c P :=
  pull (SupportedSingular.nested h) (deck_nested τ h iV iU) A

theorem support_restrict (h : V⊆U) (iV : Invariant τ V) (iU : Invariant τ U)
    (A : Operator (deck τ U iU) c P) :
    inclusionComplex τ h ≫ supported τ iU A=supported τ iV (restricted τ h iV iU A) := by
  apply (cancel_epi (supportedIso τ V iV).hom).mp
  change (supportedIso τ V iV).hom ≫ inclusionComplex τ h ≫ (supportedIso τ U iU).inv ≫ chainMap A=
    (supportedIso τ V iV).hom ≫ (supportedIso τ V iV).inv ≫ chainMap _
  rw [← Category.assoc,← supportedIso_natural τ h iV iU,Category.assoc,Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc]
  exact (pull_chainMap (SupportedSingular.nested h) (deck_nested τ h iV iU) A).symm

theorem supported_move (iU : Invariant τ U) (A : Operator (deck τ U iU) c P) (j : P ⟶ Q) :
    supported τ iU (move j A)=supported τ iU A ≫ pairMap j := by
  unfold supported
  rw [move_chainMap,Category.assoc]

variable (iU : Invariant τ U) (iV : Invariant τ V)

def invariantMeet : Invariant τ (U∩V) := fun x => and_congr (iU x) (iV x)

variable {L R : TopPair.{0}} (j : L ⟶ P) (l : R ⟶ P)
  (A : Operator (deck τ U iU) c L) (D : Operator (deck τ V iV) c R)

abbrev leftOnMeet :=
  restricted τ (show U∩V⊆U from inter_subset_left) (invariantMeet τ iU iV) iU (move j A)
abbrev rightOnMeet :=
  restricted τ (show U∩V⊆V from inter_subset_right) (invariantMeet τ iU iV) iV (move l D)

variable (H : Comparison (leftOnMeet τ iU iV j A) (rightOnMeet τ iU iV l D))

/-- The overlap comparison is made on the original restricted deck space
and in the same original target pair. -/
def supportHomotopy :
    _root_.Homotopy (SignedCoverCone.restrictLeft τ U V (supported τ iU (move j A)))
      (SignedCoverCone.restrictRight τ U V (supported τ iV (move l D))) := by
  unfold SignedCoverCone.restrictLeft SignedCoverCone.restrictRight
  rw [support_restrict τ inter_subset_left (invariantMeet τ iU iV) iU,
    support_restrict τ inter_subset_right (invariantMeet τ iU iV) iV]
  exact (chainHomotopy H).compLeft (supportedIso τ (U∩V) (invariantMeet τ iU iV)).inv

def coneMap : SignedCoverCone.coverCone τ U V ⟶ complex P c :=
  SignedCoverCone.glue τ U V (supported τ iU (move j A)) (supported τ iV (move l D))
    (supportHomotopy τ iU iV j l A D H)

theorem coneMap_restricts :
    homotopyCofiber.inr (overlapComplex τ U V) ≫ coneMap τ iU iV j l A D H=
      SignedCoverCone.fromDouble τ U V (supported τ iU A ≫ pairMap j) (supported τ iV D ≫ pairMap l) := by
  rw [← supported_move,← supported_move]
  exact SignedCoverCone.inr_glue τ U V _ _ _

variable (oU : IsOpen U) (oV : IsOpen V) (cover : U∪V=univ)

def homology (k : ℕ) : (SignedChainComplex.complex τ).homology k ⟶ NormalChains.Group P (c+k) :=
  (SignedCoverCone.originalIso τ U V iU oU oV cover k).inv ≫
    homologyMap (coneMap τ iU iV j l A D H) k ≫ (homologyIso P c k).hom

theorem homology_on_double (k : ℕ) :
    homologyMap (additionComplex τ U V) k ≫
      (smallHomologyIso τ (TwoOpenExcision.pairCover U V) (pair_open U V oU oV) (pair_cover U V cover) k).hom ≫
      homology τ iU iV j l A D H oU oV cover k=
    homologyMap (SignedCoverCone.fromDouble τ U V (supported τ iU A ≫ pairMap j)
      (supported τ iV D ≫ pairMap l)) k ≫ (homologyIso P c k).hom := by
  let a := supported τ iU (move j A)
  let b := supported τ iV (move l D)
  let K := supportHomotopy τ iU iV j l A D H
  change homologyMap (additionComplex τ U V) k ≫ _ ≫
    SignedCoverCone.originalMap τ U V a b K iU oU oV cover k ≫ (homologyIso P c k).hom=_
  have one := SignedCoverCone.original_square τ U V a b K iU oU oV cover k
  have two := SignedCoverCone.smallMap_restricts τ U V a b K iU k
  rw [← Category.assoc _ (SignedCoverCone.originalMap τ U V a b K iU oU oV cover k),one,
    ← Category.assoc,two]
  simp only [a,b,supported_move]

section Rectangles

open IntegralOrientationCover LocalRelativeHomology ResidualHomologyPatch ResidualPatchOrientation
open FlagStarRows.ClosedIncidence

variable {M Z : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {F : M → Z} {a : M} {N : Set M} (E : ResidualCoordinates F a N) (G : Set M)
  (good : ∀ p∈E.chart.source,p∈G ↔ (E.chart p).2≠0)
  {s r : ℝ} (hs : 0<s) (hr : 0<r) (box : Box E s r)
  (pos : 0<c) (dim : Module.finrank ℝ Z=c)

local notation "BaseBall" => TopCat.of (Base (F := F) (a := a) s)

variable (p : TopCat.of U ⟶ TopCat.of (Base (F := F) (a := a) s)) (q : TopCat.of V ⟶ TopCat.of (Base (F := F) (a := a) s))
  (overU : ∀ x,p (deck τ U iU x)=p x) (overV : ∀ x,q (deck τ V iV x)=q x)
  (χ : C(TopCat.of U,Sheet)) (ψ : C(TopCat.of V,Sheet))
  (signU : ∀ x,χ (deck τ U iU x)=flip (χ x)) (signV : ∀ x,ψ (deck τ V iV x)=flip (ψ x))
  (hU hV : NormalChains.Group (normalPair Z) c)

private theorem sub_square (S : Set X) (invS : Invariant τ S) (square : ∀ x,τ (τ x)=x) :
    deck τ S invS ≫ deck τ S invS=𝟙 (TopCat.of S) :=
  TopCat.ext fun x => Subtype.ext (square x.val)

private theorem sub_free (S : Set X) (invS : Invariant τ S) (free : ∀ x,τ x≠x) (v : S) :
    deck τ S invS v≠v := fun eq => free v.val (congrArg Subtype.val eq)

/-- The local orientations may use different sheet coordinates. Equality
of their signed primitive in the physical normal fiber at each common
point suffices to produce the entire overlap homotopy. -/
def rectangleComparison (square : ∀ x,τ (τ x)=x) (free : ∀ x,τ x≠x)
    (read : ∀ x : (U∩V : Set X),(χ ⟨x.val,x.property.1⟩).val • hU=(ψ ⟨x.val,x.property.2⟩).val • hV) :
    Comparison
      (restricted τ inter_subset_left (invariantMeet τ iU iV) iU
        (original E G good (deck τ U iU) p χ overU signU c pos dim hU hr box))
      (restricted τ inter_subset_right (invariantMeet τ iU iV) iV
        (original E G good (deck τ V iV) q ψ overV signV c pos dim hV hr box)) := by
  apply on_rectangle E G good c pos dim s r hs hr box
    (sub_square τ (U∩V) (invariantMeet τ iU iV) square)
    (sub_free τ (U∩V) (invariantMeet τ iU iV) free)
  intro σ
  rw [fullIso_hom]
  unfold restricted
  rw [pull_vertex,pull_vertex,read_vertex,read_vertex]
  let z : (U∩V : Set X) := TopCat.toSSetObjEquiv (TopCat.of (U∩V : Set X)) _ σ (.single (0 : Fin 1))
  unfold LocalSignedNormalProduct.weight
  rw [post_map,post_map]
  exact read z

def pushComparison {A D : Operator υ c L} (f : L ⟶ P) (K : Comparison A D) :
    Comparison (move f A) (move f D) where
  hom k := ((relativeMap f).f (c+k+1)).hom.comp (K.hom k)
  at_zero z := by
    change (relative P).d (c+1) c ((relativeMap f).f (c+1) (K.hom 0 z))=_
    rw [relative_boundary,K.at_zero,map_sub] <;> rfl
  at_succ k z := by
    change (relative P).d (c+k+2) (c+k+1) ((relativeMap f).f (c+k+2) (K.hom (k+1) z))=_
    rw [relative_boundary,K.at_succ,map_sub,map_sub] <;> rfl

/-- The two source opens can have arbitrary topology inside one physical
rectangle. The shared primitive gives a union operator into its actual
ambient pair, including its restrictions on all signed chains. -/
def rectangleHomology (square : ∀ x,τ (τ x)=x) (free : ∀ x,τ x≠x)
    (read : ∀ x : (U∩V : Set X),(χ ⟨x.val,x.property.1⟩).val • hU=(ψ ⟨x.val,x.property.2⟩).val • hV)
    (into : originalPair E G s r ⟶ P) (k : ℕ) :
    (SignedChainComplex.complex τ).homology k ⟶ NormalChains.Group P (c+k) := by
  let A := original E G good (deck τ U iU) p χ overU signU c pos dim hU hr box
  let D := original E G good (deck τ V iV) q ψ overV signV c pos dim hV hr box
  let K : Comparison (leftOnMeet τ iU iV into A) (rightOnMeet τ iU iV into D) :=
    pushComparison into (rectangleComparison τ iU iV E G good hs hr box pos dim p q overU overV
      χ ψ signU signV hU hV square free read)
  exact homology τ iU iV into into A D K oU oV cover k

end Rectangles

end CriticalEmbedding.Coefficients.NormalThomCoverCone
