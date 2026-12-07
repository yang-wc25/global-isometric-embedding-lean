import CriticalEmbedding.Coefficients.NormalThomCoverCone
import CriticalEmbedding.Coefficients.OriginalRectangleThom

/-!
# Recovering one rectangle from its two-open refinements

In degree zero the sum of the two small complexes surjects on homology.
Consequently the restrictions of an operator determine its union map
in that degree. The higher-degree uniqueness for a normal rectangle
comes from the actual off-degree relative groups of that rectangle.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RectangleThomUniqueness

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open SingularChainComparison IntegralHomologyComparison SignedSingular SignedExcision
open SignedSubspaceChains SignedCoverHomology SignedCoverSequence SignedNormalChainComparison
open NormalCycleTruncation NormalProductHomology NormalThomCoverCone NormalChains
open scoped Classical Topology

theorem epi_zero_of_surjective {K L : ChainComplex IntMod ℕ} (f : K ⟶ L)
    (onto : Surjective (f.f 0)) : Epi (homologyMap f 0) := by
  let u := chainArrow f 0
  have sur : Surjective (ShortComplex.homologyMap u) := by
    apply surjective_of_representatives
    intro y
    obtain ⟨x,hx⟩ := onto y.val
    have closed : K.d 0 0 x=0 := by rw [K.shape 0 0 (by decide)] <;> rfl
    refine ⟨⟨x,closed⟩,0,?_⟩
    change L.d 1 0 0=y.val-f.f 0 x
    rw [map_zero,hx,sub_self]
  letI : Epi (ShortComplex.homologyMap u) := (ModuleCat.epi_iff_surjective _).mpr sur
  let a := ShortComplex.homologyMapIso (chainAt K 0)
  let b := ShortComplex.homologyMapIso (chainAt L 0)
  have eq : homologyMap f 0=a.hom ≫ ShortComplex.homologyMap u ≫ b.inv := by
    apply (cancel_mono b.hom).mp
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using chain_natural f 0
  rw [eq]
  infer_instance

variable {X : TopCat.{0}} (τ : X ⟶ X) (U V : Set X)

theorem addition_zero_epi : Epi (homologyMap (additionComplex τ U V) 0) :=
  epi_zero_of_surjective _ (add_surjective τ U V 0)

def intoAmbient : subComplex τ U ⟶ SignedChainComplex.complex τ :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (inside τ U k).subtype) (fun k => by
    rw [subComplex_d,SignedChainComplex.complex_d] <;> rfl)

theorem intoAmbient_read (iU : Invariant τ U) :
    (supportedIso τ U iU).hom ≫ intoAmbient τ U=
      SignedChainComplex.mapComplex (deck τ U iU) τ (SupportedSingular.embed U) (deck_embed τ U iU) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun z => basisEquiv_val τ U iU k z

variable {P : TopPair.{0}} {c : ℕ} (W : Operator τ c P)

def localOperator (iU : Invariant τ U) := pull (SupportedSingular.embed U) (deck_embed τ U iU) W

theorem support_local (iU : Invariant τ U) :
    supported τ iU (localOperator τ U W iU)=intoAmbient τ U ≫ chainMap W := by
  apply (cancel_epi (supportedIso τ U iU).hom).mp
  unfold supported localOperator
  rw [Iso.hom_inv_id_assoc,pull_chainMap,← Category.assoc,intoAmbient_read]

abbrev localMap (iU : Invariant τ U) := supported τ iU (localOperator τ U W iU)

variable (iU : Invariant τ U) (iV : Invariant τ V)

theorem global_double :
    SignedCoverCone.fromDouble τ U V (localMap τ U W iU) (localMap τ V W iV)=
      additionComplex τ U V ≫ SignedCoverHomology.inclusion τ (TwoOpenExcision.pairCover U V) ≫ chainMap W := by
  change SignedCoverCone.fromDouble τ U V (supported τ iU _) (supported τ iV _)=_
  rw [support_local,support_local]
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change (chainMap W).f k x.val+(chainMap W).f k y.val=(chainMap W).f k (x.val+y.val)
  rw [map_add]

theorem global_meet :
    SignedCoverCone.restrictLeft τ U V (localMap τ U W iU)=
      SignedCoverCone.restrictRight τ U V (localMap τ V W iV) := by
  unfold SignedCoverCone.restrictLeft SignedCoverCone.restrictRight localMap
  rw [support_local,support_local]
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun _ => rfl

abbrev OverlapHomotopy := _root_.Homotopy (SignedCoverCone.restrictLeft τ U V (localMap τ U W iU))
  (SignedCoverCone.restrictRight τ U V (localMap τ V W iV))

def strictOverlap : OverlapHomotopy τ U V W iU iV := _root_.Homotopy.ofEq (global_meet τ U V W iU iV)

variable (H : OverlapHomotopy τ U V W iU iV) (oU : IsOpen U) (oV : IsOpen V) (cover : U∪V=univ)

def refinement (k : ℕ) : (SignedChainComplex.complex τ).homology k ⟶ Group P (c+k) :=
  SignedCoverCone.originalMap τ U V _ _ H iU oU oV cover k ≫ (homologyIso P c k).hom

theorem refinement_on_double (k : ℕ) :
    homologyMap (additionComplex τ U V) k ≫
      (smallHomologyIso τ (TwoOpenExcision.pairCover U V) (pair_open U V oU oV) (pair_cover U V cover) k).hom ≫
      refinement τ U V W iU iV H oU oV cover k=
    homologyMap (additionComplex τ U V) k ≫
      (smallHomologyIso τ (TwoOpenExcision.pairCover U V) (pair_open U V oU oV) (pair_cover U V cover) k).hom ≫
      induced W k := by
  let a := localMap τ U W iU
  let b := localMap τ V W iV
  have one := SignedCoverCone.original_square τ U V a b H iU oU oV cover k
  have two := SignedCoverCone.smallMap_restricts τ U V a b H iU k
  unfold refinement
  rw [← Category.assoc _ (SignedCoverCone.originalMap τ U V a b H iU oU oV cover k),one,
    ← Category.assoc,two,global_double,homologyMap_comp,homologyMap_comp,Category.assoc,
    Category.assoc,chainMap_homology,smallHomologyIso_hom]

theorem refinement_eq_zero : refinement τ U V W iU iV H oU oV cover 0=induced W 0 := by
  letI := addition_zero_epi τ U V
  let small := smallHomologyIso τ (TwoOpenExcision.pairCover U V) (pair_open U V oU oV)
    (pair_cover U V cover) 0
  apply (cancel_epi (homologyMap (additionComplex τ U V) 0 ≫ small.hom)).mp
  simpa only [Category.assoc] using refinement_on_double τ U V W iU iV H oU oV cover 0

section Rectangle

open ResidualHomologyPatch ResidualPatchOrientation FlagStarRows.ClosedIncidence

variable {M Z : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {F : M → Z} {a : M} {N : Set M} (E : ResidualCoordinates F a N) (G : Set M)
  (good : ∀ p∈E.chart.source,p∈G ↔ (E.chart p).2≠0)
  {s r : ℝ} (hs : 0<s) (hr : 0<r) (box : Box E s r)
  (pos : 0<c) (dim : Module.finrank ℝ Z=c)
  (A : Operator τ c (originalPair E G s r))
  (K : OverlapHomotopy τ U V A iU iV)

/-- Every choice of overlap prism for the restrictions of the original
rectangle operator preserves its map into original integral homology. -/
include good hs hr box pos dim in
theorem rectangle_refinement (k : ℕ) :
    refinement τ U V A iU iV K oU oV cover k=induced A k := by
  cases k with
  | zero => exact refinement_eq_zero τ U V A iU iV K oU oV cover
  | succ j =>
    have off : IsZero (Group (originalPair E G s r) (c+(j+1))) :=
      IsZero.of_iso (NormalHomologyDegrees.original_off Z c pos dim _ (by omega))
        (fullIso E G good s r hs hr box (c+(j+1)))
    exact off.eq_of_tgt _ _

open IntegralOrientationCover OriginalRectangleThom OriginalNormalProductComparison

variable {ι : Type} {L : (Gᶜ : Set M) → Type} [∀ x,AddCommGroup (L x)]
  (T : Atlas (ι := ι) L) (i : ι)
  (inside : ∀ v,stratumSection E G good hr box v∈T.domain i)
  (b : Module.Basis (Fin c) ℝ Z)

/-- Subdivision of the full physical chart by two invariant opens
preserves its integral Thom isomorphism, even for an independently
chosen overlap homotopy. The original zero section determines the
cover, and the basis determines the actual fiber class. -/
include hs in
theorem original_refinement_isIso :
    let f := stratumSection E G good hr box
    let D := T.pulled f f.continuous
    let e := fullChart (A := TopCat.of (Base (F := F) (a := a) s)) D i inside
    let p := SignedNormalCharts.base D i ≫ TopCat.ofHom e.toContinuousMap
    let τ₀ := SignedNormalCharts.deck D i
    let A₀ := original E G good τ₀ p (SignedNormalCharts.sign D i)
      (fun x => congrArg e (SignedNormalCharts.over_chart D i x)) (SignedNormalCharts.flip_chart D i)
      c pos (by simpa using Module.finrank_eq_card_basis b) ((SignedNormalCharts.normalRead Z pos b).symm 1) hr box
    ∀ (U₀ V₀ : Set (SignedNormalCharts.Sheets D i)) (u : Invariant τ₀ U₀) (v : Invariant τ₀ V₀)
      (hou : IsOpen U₀) (hov : IsOpen V₀) (all : U₀∪V₀=univ)
      (K₀ : OverlapHomotopy τ₀ U₀ V₀ A₀ u v) (k : ℕ),
      IsIso (refinement τ₀ U₀ V₀ A₀ u v K₀ hou hov all k) := by
  intro f D e p τ₀ A₀ U₀ V₀ u v hou hov all K₀ k
  rw [rectangle_refinement (τ := τ₀) (U := U₀) (V := V₀) (iU := u) (iV := v)
    (oU := hou) (oV := hov) (cover := all) (E := E) (G := G) (good := good)
    (hs := hs) (hr := hr) (box := box) (pos := pos)
    (dim := by simpa using Module.finrank_eq_card_basis b) (A := A₀) (K := K₀) k]
  exact OriginalRectangleThom.original_isIso E G good T i hs hr box inside c pos b k

end Rectangle

end CriticalEmbedding.Coefficients.RectangleThomUniqueness
