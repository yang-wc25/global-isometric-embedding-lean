import CriticalEmbedding.Coefficients.OriginalRectangleThom
import CriticalEmbedding.Coefficients.NormalThomCoverCone
import CriticalEmbedding.Coefficients.NormalHomologyCostalk

/-! A normal rectangle with its actual two lifted sheets. Identifying
the sheets and the tangential coordinate identifies the homology map
with the normal product on a contractible product chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.SplitRoomHomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open IntegralOrientationCover NormalHomologyCostalk FlagStarRows.ClosedIncidence
open NormalProductHomology NormalCycleTruncation NormalThomCoverCone
open SignedNormalChainComparison SignedSingular SingularSubdivision.Realization
open LocalRelativeHomology SingularChainComparison OriginalNormalProductComparison
open ResidualHomologyPatch ResidualPatchOrientation
open scoped Topology Classical Simplicial

section CoordinateBases
variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O) (G : Set P)
  (good : ∀ x∈H.chart.source,x∈G ↔ (H.chart x).2≠0) (i : RadiusPair H)

/-- The zero stratum of the full closed normal rectangle is its entire
open tangential ball. No restriction on the radius of the tangent is
needed beyond the original box containment. -/
def zeroBase : {p : (neighborhood H i).val // p.val∉G} ≃ₜ Base (F := F) (a := a) i.s := by
  let e := productCoordinates H i.s i.r i.box
  let z : NormalDisk.Disk Y i.r := ⟨0,Metric.mem_closedBall_self i.hr.le⟩
  let s (t : Base (F := F) (a := a) i.s) : (neighborhood H i).val := e.symm (t,z)
  have cs : Continuous s := e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have loss (t) : (s t).val∉G := by
    intro h
    have nz := (good _ (s t).property.1).mp h
    exact nz (congrArg (fun v : Base (F := F) (a := a) i.s × NormalDisk.Disk Y i.r => v.2.val)
      (e.apply_symm_apply (t,z)))
  refine ⟨⟨fun p => (e p.val).1,fun t => ⟨s t,loss t⟩,?_,?_⟩,
    continuous_fst.comp (e.continuous.comp continuous_subtype_val),cs.subtype_mk loss⟩
  · intro p
    apply Subtype.ext
    apply e.injective
    change e (e.symm ((e p.val).1,z))=e p.val
    rw [e.apply_symm_apply]
    apply Prod.ext
    · rfl
    apply Subtype.ext
    have normalZero : (H.chart p.val.val).2=0 := by
      by_contra nz
      exact p.property ((good _ p.val.property.1).mpr nz)
    exact normalZero.symm
  · intro t
    exact congrArg Prod.fst (e.apply_symm_apply (t,z))

end CoordinateBases

section Restriction
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  (e : X ≃ₜ Y) (p : X → B) (q : Y → B) («over» : ∀ x,q (e x)=p x) (V : Set B)

def restrictedCover : {x : X // p x∈V} ≃ₜ {y : Y // q y∈V} where
  toFun x := ⟨e x.val,(«over» x.val).symm ▸ x.property⟩
  invFun y := ⟨e.symm y.val,by
    rw [← «over» (e.symm y.val),e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact e.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact e.symm.continuous.comp continuous_subtype_val

end Restriction

section
variable {X Y B T : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace T]
  (e : X ≃ₜ Y) (p : X → B) (q : Y → B) (projects : ∀ x,q (e x)=p x)
  (V : Set B) (a : Bundle.Trivialization Sheet q) (sub : V ⊆ a.baseSet)
  (h : V ≃ₜ T)

/-- Lift the base coordinate chart through the same trivialization as the sheet. -/
def liftedBaseChart : {x : X // p x ∈ V} ≃ₜ T × Sheet :=
  (restrictedCover e p q projects V).trans
    ((a.preimageHomeomorph sub).trans (h.prodCongr (Homeomorph.refl Sheet)))

theorem liftedBaseChart_read (w : {x : X // p x ∈ V}) :
    liftedBaseChart e p q projects V a sub h w =
      (h ⟨p w.val,w.property⟩,(a (e w.val)).2) := by
  let u := restrictedCover e p q projects V w
  change (h (a.preimageHomeomorph sub u).1,(a.preimageHomeomorph sub u).2) = _
  rw [a.preimageHomeomorph_apply]
  refine Prod.ext (congrArg h (Subtype.ext ?_)) rfl
  exact projects w.val

end

theorem induced_moved_iso {X : TopCat.{0}} {τ : X ⟶ X} {c : ℕ} {P Q : TopPair.{0}}
    (j : P ≅ Q) (A : Operator τ c P) (k : ℕ) (h : IsIso (induced A k)) :
    IsIso (induced (move j.hom A) k) := by
  letI := h
  rw [OriginalRectangleThom.induced_move j.hom A k]
  infer_instance

section CoordinateChange
variable {X Y : TopCat.{0}} {τ : X ⟶ X} {υ : Y ⟶ Y} (e : X ≃ₜ Y)
  (eq : ∀ x,e (τ x)=υ (e x))
local notation "f" => TopCat.ofHom (⟨e,e.continuous⟩ : C(X,Y))
local notation "g" => TopCat.ofHom (⟨e.symm,e.symm.continuous⟩ : C(Y,X))

private theorem signed_id {T : TopCat.{0}} (σ : T ⟶ T) (j : T ⟶ T)
    (hj : σ ≫ j = j ≫ σ) (same : j=𝟙 T) : SignedChainComplex.mapComplex σ σ j hj = 𝟙 _ := by
  subst j
  exact SignedChainComplex.mapComplex_id σ hj

def signedHomeo : SignedChainComplex.complex τ ≅ SignedChainComplex.complex υ := by
  have hf : τ ≫ f=f ≫ υ := TopCat.ext eq
  have hg : υ ≫ g=g ≫ τ := TopCat.ext fun y => e.injective (calc
    e (e.symm (υ y)) = υ y := e.apply_symm_apply _
    _ = υ (e (e.symm y)) := congrArg (fun t : Y => υ t) (e.apply_symm_apply y).symm
    _ = e (τ (e.symm y)) := (eq _).symm)
  have fg : f ≫ g=𝟙 X := TopCat.ext e.symm_apply_apply
  have gf : g ≫ f=𝟙 Y := TopCat.ext e.apply_symm_apply
  refine ⟨SignedChainComplex.mapComplex τ υ f hf,SignedChainComplex.mapComplex υ τ g hg,?_,?_⟩
  · have comp : τ ≫ (f ≫ g)=(f ≫ g) ≫ τ := by rw [fg]; simp
    exact (SignedChainComplex.mapComplex_comp τ υ τ f g hf hg comp).symm.trans
      (signed_id τ _ comp fg)
  · have comp : υ ≫ (g ≫ f)=(g ≫ f) ≫ υ := by rw [gf]; simp
    exact (SignedChainComplex.mapComplex_comp υ τ υ g f hg hf comp).symm.trans
      (signed_id υ _ comp gf)

theorem pull_isIso {c : ℕ} {P : TopPair.{0}} (A : Operator υ c P) (k : ℕ) (iso : IsIso (induced A k)) :
    IsIso (induced (pull f (TopCat.ext eq) A) k) := by
  let e₀ := signedHomeo e eq
  haveI : IsIso (homologyMap (SignedChainComplex.mapComplex τ υ f (TopCat.ext eq)) k) :=
    (show IsIso ((homologyFunctor IntMod _ k).mapIso e₀).hom from inferInstance)
  letI := NormalCycleTruncation.chainMap_isIso A k iso
  rw [←chainMap_homology,pull_chainMap,homologyMap_comp]
  infer_instance

end CoordinateChange

private def constantAtlas (B : Type) [TopologicalSpace B] : Atlas (ι := Unit) (fun _ : B => ℤ) where
  domain _ := univ
  opens _ := isOpen_univ
  atPoint _ := ()
  contains _ := mem_univ _
  read _ _ := AddEquiv.refl _
  overlap _ _ _ _ := ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ => rfl⟩

variable {X : TopCat.{0}} (τ : X ⟶ X)
  {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : V → Y} {a : V} {N : Set V} (H : ResidualCoordinates F a N) (U : Set V)
  (good : ∀ v∈H.chart.source,v∈U ↔ (H.chart v).2≠0)
  {s r : ℝ} (hs : 0<s) (hr : 0<r) (box : Box H s r)
local notation "B₀" => TopCat.of (Base (F := F) (a := a) s)
local notation "R₀" => originalPair H U s r

variable (p : X ⟶ TopCat.of (Base (F := F) (a := a) s)) (χ : C(X,Sheet)) (same : ∀ x,p (τ x)=p x)
  (opposite : ∀ x,χ (τ x)=flip (χ x)) (c : ℕ) (pos : 0<c) (b : Module.Basis (Fin c) ℝ Y)

include hs in
theorem split_rectangle_isIso (e : X ≃ₜ B₀ × Sheet) (reads : ∀ x,e x=(p x,χ x)) (k : ℕ) :
    IsIso (induced (original H U good τ p χ same opposite c pos (by simpa using Module.finrank_eq_card_basis b)
      ((SignedNormalCharts.normalRead Y pos b).symm 1) hr box) k) := by
  let f := OriginalRectangleThom.stratumSection H U good hr box
  let T := constantAtlas (Uᶜ : Set V)
  let M := T.pulled f f.continuous
  have inside (v : B₀) : v∈M.domain () := mem_univ _
  let j := OriginalRectangleThom.fullChart (A := B₀) M () inside
  let Z : TopCat.{0} := SignedNormalCharts.Sheets M ()
  let κ : Z ⟶ Z := SignedNormalCharts.deck M ()
  let κbase : Z ⟶ B₀ := SignedNormalCharts.base M () ≫ TopCat.ofHom (⟨j,j.continuous⟩ : C(SignedNormalCharts.Patch M (),B₀))
  let κsign : C(Z,Sheet) := SignedNormalCharts.sign M ()
  let E : Z ≃ₜ B₀ × Sheet := (SignedNormalCharts.coordinates M ()).trans (j.prodCongr (Homeomorph.refl _))
  have val (z : Z) : E z=(κbase z,κsign z) := by
    change (j ((SignedNormalCharts.coordinates M () z).1),(SignedNormalCharts.coordinates M () z).2)=_
    rw [SignedNormalCharts.components]; rfl
  let φ : X ≃ₜ Z := e.trans E.symm
  have data (x : X) : (κbase (φ x),κsign (φ x))=(p x,χ x) :=
    (val (φ x)).symm.trans ((E.apply_symm_apply (e x)).trans (reads x))
  have baseRead (x : X) : κbase (φ x)=p x := congrArg Prod.fst (data x)
  have sheetRead (x : X) : κsign (φ x)=χ x := congrArg Prod.snd (data x)
  have deckBase (z : Z) : κbase (κ z)=κbase z := congrArg j (SignedNormalCharts.over_chart M () z)
  have deckSign (z : Z) : κsign (κ z)=flip (κsign z) := SignedNormalCharts.flip_chart M () z
  have comm (x : X) : φ (τ x)=κ (φ x) := by
    apply E.injective
    calc
      E (φ (τ x)) = (p (τ x),χ (τ x)) := (val _).trans (data _)
      _ = (p x,flip (χ x)) := Prod.ext (same x) (opposite x)
      _ = (κbase (κ (φ x)),κsign (κ (φ x))) :=
        Prod.ext ((deckBase _).trans (baseRead x)).symm
          ((deckSign _).trans (congrArg IntegralOrientationCover.flip (sheetRead x))).symm
      _ = E (κ (φ x)) := (val _).symm
  let dim : Module.finrank ℝ Y=c := by simpa using Module.finrank_eq_card_basis b
  let unit : (integral c).obj (normalPair Y) := (SignedNormalCharts.normalRead Y pos b).symm 1
  let A : Operator τ c R₀ := original H U good τ p χ same opposite c pos dim unit hr box
  let D : Operator κ c R₀ := original H U good κ κbase κsign deckBase deckSign c pos dim unit hr box
  let forward : X ⟶ Z := TopCat.ofHom (⟨φ,φ.continuous⟩ : C(X,Z))
  have equivariant : τ ≫ forward=forward ≫ κ := TopCat.ext comm
  let L : Operator τ c R₀ := pull forward equivariant D
  have isoD : IsIso (induced D k) :=
    OriginalRectangleThom.original_isIso H U good T () hs hr box inside c pos b k
  haveI : IsIso (induced L k) := pull_isIso φ comm D k isoD
  have sq : τ ≫ τ=𝟙 X := TopCat.ext fun x => e.injective (calc
    e (τ (τ x)) = (p (τ (τ x)),χ (τ (τ x))) := reads _
    _ = (p x,χ x) := Prod.ext ((same (τ x)).trans (same x))
      ((opposite (τ x)).trans ((congrArg IntegralOrientationCover.flip (opposite x)).trans (flip_flip _)))
    _ = e x := (reads x).symm)
  have free (x : X) : τ x≠x := fun h => flip_ne (χ x) ((opposite x).symm.trans (congrArg χ h))
  let cmp : Comparison A L := by
    apply on_rectangle H U good c pos dim s r hs hr box sq free A L
    intro σ
    have atPoint : atVertex L σ=atVertex D (post forward σ) := pull_vertex forward equivariant D σ
    rw [fullIso_hom,atPoint]
    rw [read_vertex H U good τ p χ same opposite c pos dim unit hr box σ,
      read_vertex H U good κ κbase κsign _ _ c pos dim unit hr box]
    apply congrArg (fun n : ℤ => n • unit)
    unfold LocalSignedNormalProduct.weight
    rw [post_map]
    exact (congrArg Subtype.val (sheetRead _)).symm
  change IsIso (induced A k)
  rw [homotopic_induced cmp k]
  infer_instance


include hs in
theorem split_moved_isIso {Q : TopPair.{0}} (j : R₀ ≅ Q) (e : X ≃ₜ B₀ × Sheet)
    (reads : ∀ x,e x=(p x,χ x)) (k : ℕ) :
    IsIso (induced (move j.hom (original H U good τ p χ same opposite c pos
      (by simpa using Module.finrank_eq_card_basis b)
      ((SignedNormalCharts.normalRead Y pos b).symm 1) hr box)) k) :=
  induced_moved_iso j _ k
    (split_rectangle_isIso τ H U good hs hr box p χ same opposite c pos b e reads k)

#print axioms liftedBaseChart
#print axioms liftedBaseChart_read
#print axioms induced_moved_iso
#print axioms split_moved_isIso

end CriticalEmbedding.Coefficients.SplitRoomHomology

