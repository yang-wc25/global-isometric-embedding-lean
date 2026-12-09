import CriticalEmbedding.Coefficients.NormalSlicePatches

/-! Naturality of the original pair map on retained open sets cut out by
two residual charts. The inclusions into both ambient pairs occur in a
single commuting square, before taking any homology groups. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalSlicePatches

open CategoryTheory Set Function Filter
open LocalRelativeHomology SingularChainComparison NormalProductPatches
open FlagStarRows.ClosedIncidence ResidualHomologyPatch NormalHomologyCostalk CostalkMapGerms
open scoped Classical Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {G : Set X} {H : Set Y}

/-- Inclusion of the restricted pair into the original ambient pair. -/
def ambientIn (G : Set X) (U : Set X) : neighborhoodPair G U ⟶ TopPair.ofSubset (X := TopCat.of X) G :=
  TopPair.ofHom (TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩)
    (TopCat.ofHom ⟨fun p => ⟨p.val.val,p.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩) rfl

def ambientMap (f : C(X,Y)) (pres : MapsTo f G H) :
    TopPair.ofSubset (X := TopCat.of X) G ⟶ TopPair.ofSubset (X := TopCat.of Y) H :=
  TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom ⟨fun p => ⟨f p.val,pres p.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩) rfl

def onPatch (f : C(X,Y)) (pres : MapsTo f G H) {U : Set X} {V : Set Y}
    (hit : MapsTo f U V) : neighborhoodPair G U ⟶ neighborhoodPair H V :=
  TopPair.ofHom (TopCat.ofHom ⟨fun p => ⟨f p.val,hit p.property⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun p => ⟨⟨f p.val.val,hit p.val.property⟩,pres p.property⟩,
      ((f.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩) rfl

theorem ambient_square (f : C(X,Y)) (pres : MapsTo f G H) {U : Set X} {V : Set Y} (hit : MapsTo f U V) :
    onPatch f pres hit ≫ ambientIn H V = ambientIn G U ≫ ambientMap f pres := by
  apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro p <;> rfl

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {W : Set X} {V : Set Y}
  (e : OpenPartialHomeomorph P X) (d : OpenPartialHomeomorph Q Y)
  {A : Set P} {B : Set Q} {U : Set P} {T : Set Q}
  (sA : U⊆e.source) (sB : T⊆d.source) (inA : MapsTo e U W) (inB : MapsTo d T V)
  (gA : ∀ p∈U,p∈A ↔ e p∈G) (gB : ∀ q∈T,q∈B ↔ d q∈H)

include sA inA gA in
def chartPair : neighborhoodPair A U ≅ neighborhoodPair (Subtype.val ⁻¹' G) (realized e W U) :=
  subsetEquiv (realizeChart e W U sA inA) _ _ (fun p => gA p.val p.property)

variable {x : P} {y : Q} (h : Germ A B x y) (within : U⊆h.domain) (hit : MapsTo h.f U T)
  (f : C(W,V)) (pres : MapsTo f (Subtype.val ⁻¹' G) (Subtype.val ⁻¹' H))
  (eq : ∀ p∈U,∀ keep : e p∈W,(f ⟨e p,keep⟩).val=d (h.f p))

include sB inA hit eq in
theorem realized_mapsTo : MapsTo f (realized e W U) (realized d V T) := by
  intro p hp
  let q := e.symm p.val
  have qU : q∈U := hp.2
  have pv : e q=p.val := e.right_inv hp.1
  have rep : (⟨e q,inA qU⟩ : W)=p := Subtype.ext pv
  have val : (f p).val=d (h.f q) :=
    (congrArg (fun w : W => (f w).val) rep.symm).trans (eq q qU (inA qU))
  have hq : h.f q∈T := hit qU
  have go : h.f q∈d.source := sB hq
  change (f p).val∈d.target ∧ d.symm (f p).val∈T
  rw [val,d.left_inv go]
  exact ⟨d.map_source go,hq⟩

include eq in
theorem realized_map_square (hf : MapsTo f (realized e W U) (realized d V T)) :
    (chartPair e sA inA gA).hom ≫ onPatch f pres hf =
      h.pairMap within hit ≫ (chartPair d sB inB gB).hom := by
  have commute (p : U) : (f ⟨e p.val,inA p.property⟩).val=d (h.f p.val) :=
    eq p.val p.property (inA p.property)
  apply MorphismProperty.Arrow.Hom.ext
  · apply TopCat.ext
    intro p
    exact Subtype.ext (Subtype.ext (Subtype.ext (commute p.val)))
  · apply TopCat.ext
    intro p
    exact Subtype.ext (Subtype.ext (commute p))

include sA sB inA inB gA gB eq in
theorem realized_map_isIso (hf : MapsTo f (realized e W U) (realized d V T))
    (k : ℕ) (iso : IsIso ((integral k).map (h.pairMap within hit))) :
    IsIso ((integral k).map (onPatch f pres hf)) := by
  let I := (integral k).mapIso (chartPair e sA inA gA)
  let J := (integral k).mapIso (chartPair d sB inB gB)
  let m := (integral k).map (h.pairMap within hit)
  let F := (integral k).map (onPatch f pres hf)
  letI : IsIso m := iso
  have sq := (integral k).congr_map (realized_map_square e d sA sB inA inB gA gB h within hit f pres eq hf)
  simp only [Functor.map_comp] at sq
  have law : I.hom ≫ F=m ≫ J.hom := sq
  have value : F=I.inv ≫ m ≫ J.hom := calc
    F = I.inv ≫ I.hom ≫ F := (Iso.inv_hom_id_assoc I F).symm
    _ = I.inv ≫ m ≫ J.hom := congrArg (fun u => I.inv ≫ u) law
  exact value.symm ▸ (inferInstance : IsIso (I.inv ≫ m ≫ J.hom))

section Cofinal

variable {P Q L : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {p : P} {q : Q} {K : P → L} {J : Q → L} {Ω : Set P} {Λ : Set Q}
  {A : Set P} {B : Set Q}

/-- An open patch in each prescribed original neighborhood with the
restriction of the actual ambient morphism as its relative isomorphism. -/
theorem cofinal_realized_slice
    (C : ResidualCoordinates K p Ω) (D : ResidualCoordinates J q Λ)
    (ga : ∀ v∈C.chart.source,v∈A ↔ (C.chart v).2≠0)
    (gb : ∀ v∈D.chart.source,v∈B ↔ (D.chart v).2≠0)
    (h : Germ A B p q) (same : J ∘ h.f =ᶠ[𝓝 p] K)
    (e : OpenPartialHomeomorph P X) (d : OpenPartialHomeomorph Q Y)
    {W : Set X} {V : Set Y} (w : W) (v : V) (f : C(W,V))
    (pres : MapsTo f (Subtype.val ⁻¹' G) (Subtype.val ⁻¹' H))
    (s₀ : p∈e.source) (t₀ : q∈d.source) (cw : e p=w.val) (cv : d q=v.val)
    (wo : W∈𝓝 w.val) (vo : V∈𝓝 v.val)
    (eq : ∀ᶠ u in 𝓝 p,∀ keep : e u∈W,(f ⟨e u,keep⟩).val=d (h.f u))
    (first : ∀ᶠ u in 𝓝 p,u∈A ↔ e u∈G) (second : ∀ᶠ u in 𝓝 q,u∈B ↔ d u∈H)
    (N : Neighborhood w) (M : Neighborhood v) :
    ∃ (U : Set W) (T : Set V),IsOpen U ∧ w∈U ∧ U⊆N.val ∧ IsOpen T ∧ v∈T ∧ T⊆M.val ∧
      ∃ hit : MapsTo f U T,∀ k,IsIso ((integral k).map (onPatch f pres hit)) := by
  let α := {u | u∈e.source ∧ e u∈W ∧ ∀ keep : e u∈W,(⟨e u,keep⟩ : W)∈N.val}
  let β := {u | u∈d.source ∧ d u∈V ∧ ∀ keep : d u∈V,(⟨d u,keep⟩ : V)∈M.val}
  let U₀ : Neighborhood p := ⟨α ∩ {u | u∈A ↔ e u∈G} ∩ {u | ∀ keep : e u∈W,(f ⟨e u,keep⟩).val=d (h.f u)},
    inter_mem (inter_mem (coordinate_neighborhood e W s₀ cw wo N) first) eq⟩
  let V₀ : Neighborhood q := ⟨β ∩ {u | u∈B ↔ d u∈H},inter_mem (coordinate_neighborhood d V t₀ cv vo M) second⟩
  obtain ⟨i,j,si,sj,within,hit,_,iso⟩ := cofinal_open_slice C D ga gb h same U₀ V₀
  let S := openPatch C i
  let Z := openPatch D j
  have sA : S⊆e.source := fun _ hu => (si hu).1.1.1
  have sB : Z⊆d.source := fun _ hu => (sj hu).1.1
  have inA : MapsTo e S W := fun _ hu => (si hu).1.1.2.1
  have inB : MapsTo d Z V := fun _ hu => (sj hu).1.2.1
  have gA : ∀ u∈S,u∈A ↔ e u∈G := fun _ hu => (si hu).1.2
  have gB : ∀ u∈Z,u∈B ↔ d u∈H := fun _ hu => (sj hu).2
  have sq : ∀ u∈S,∀ keep : e u∈W,(f ⟨e u,keep⟩).val=d (h.f u) := fun _ hu => (si hu).2
  have hf := realized_mapsTo e d sB inA h hit f sq
  refine ⟨realized e W S,realized d V Z,realized_open e W S (openPatch_open C i),
    realized_center e W S s₀ cw (openPatch_center C i),realized_subset e W S N.val (fun _ hu => (si hu).1.1.2.2),
    realized_open d V Z (openPatch_open D j),realized_center d V Z t₀ cv (openPatch_center D j),
    realized_subset d V Z M.val (fun _ hu => (sj hu).1.2.2),hf,?_⟩
  exact fun k => realized_map_isIso e d sA sB inA inB gA gB h within hit f pres sq hf k (iso k)

end Cofinal

#print axioms ambientIn
#print axioms ambientMap
#print axioms onPatch
#print axioms ambient_square
#print axioms chartPair
#print axioms realized_mapsTo
#print axioms realized_map_square
#print axioms realized_map_isIso
#print axioms cofinal_realized_slice
end CriticalEmbedding.Coefficients.NormalSlicePatches

