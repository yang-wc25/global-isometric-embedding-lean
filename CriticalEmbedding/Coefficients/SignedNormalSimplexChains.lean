import CriticalEmbedding.Coefficients.LocalSignedNormalProduct

/-!
# Reading the actual orientation cover on one chart

The restricted original cover is trivialized by its given bundle chart.
The positive section is an inverse on signed integral chains. The local
normal operator uses this reading and the original primitive at each
lifted point.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedNormalCharts

open CategoryTheory CategoryTheory.Limits Set Function
open SingularSubdivision SingularSubdivision.Realization SignedSingular SingularChainComparison NormalChains
open SignedNormalChainComparison IntegralOrientationCover
open scoped Classical BigOperators Topology Simplicial

variable {B : TopCat.{0}} {ι : Type} {L : B → Type} [∀ b,AddCommGroup (L b)]
variable (T : Atlas (ι := ι) L)

abbrev Patch (i : ι) : TopCat.{0} := TopCat.of (T.domain i)
abbrev Sheets (i : ι) : TopCat.{0} := TopCat.of {x : T.Total // T.proj x∈T.domain i}

def coordinates (i : ι) : Sheets T i ≃ₜ Patch T i × Sheet :=
  (T.core.localTriv i).preimageHomeomorph (s := T.domain i) (fun _ h => h)

theorem coordinates_apply (i : ι) (x : Sheets T i) :
    coordinates T i x=(⟨T.proj x.val,x.property⟩,(T.core.localTriv i x.val).2) :=
  (T.core.localTriv i).preimageHomeomorph_apply _ _

def base (i : ι) : Sheets T i ⟶ Patch T i :=
  TopCat.ofHom ⟨fun x => ⟨T.proj x.val,x.property⟩,
    (T.isCoveringMap.continuous.comp continuous_subtype_val).subtype_mk (fun x : Sheets T i => x.property)⟩

def deck (i : ι) : Sheets T i ⟶ Sheets T i :=
  TopCat.ofHom ⟨fun x => ⟨T.deck x.val,x.property⟩,
    (T.continuous_deck.comp continuous_subtype_val).subtype_mk (fun x : Sheets T i => x.property)⟩

def sign (i : ι) : C(Sheets T i,Sheet) :=
  ⟨fun x => (coordinates T i x).2,continuous_snd.comp (coordinates T i).continuous⟩

theorem over_chart (i : ι) (x : Sheets T i) : base T i (deck T i x)=base T i x := rfl

theorem flip_chart (i : ι) (x : Sheets T i) : sign T i (deck T i x)=flip (sign T i x) := by
  change (coordinates T i (deck T i x)).2=flip (coordinates T i x).2
  rw [coordinates_apply,coordinates_apply]
  exact T.chart_deck i x.val

theorem primitive_sheet (i : ι) (x : Sheets T i) :
    (sign T i x).val=T.read i (T.proj x.val) (T.primitive x.val).val := by
  change (coordinates T i x).2.val=_
  rw [coordinates_apply]
  exact T.chart_reads i x.val

def positive : Sheet := ⟨1,Or.inl rfl⟩

def sectionMap (i : ι) : Patch T i ⟶ Sheets T i :=
  TopCat.ofHom ⟨fun b => (coordinates T i).symm (b,positive),
    (coordinates T i).symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem section_coordinates (i : ι) (b : Patch T i) :
    coordinates T i (sectionMap T i b)=(b,positive) := (coordinates T i).apply_symm_apply _

theorem components (i : ι) (x : Sheets T i) : coordinates T i x=(base T i x,sign T i x) := by
  apply Prod.ext
  · rw [coordinates_apply]; rfl
  · rfl

theorem base_section (i : ι) : sectionMap T i ≫ base T i=𝟙 (Patch T i) := by
  apply TopCat.ext
  intro b
  exact congrArg Prod.fst ((components T i (sectionMap T i b)).symm.trans (section_coordinates T i b))

theorem section_sign (i : ι) (b : Patch T i) : sign T i (sectionMap T i b)=positive :=
  congrArg Prod.snd (section_coordinates T i b)

def read (i : ι) (k : ℕ) : ChainGroup (deck T i) k →ₗ[ℤ] SingularChain (Patch T i) k :=
  LocalSignedNormalProduct.forget (deck T i) (base T i) (sign T i) (over_chart T i) (flip_chart T i) k

def put (i : ι) (k : ℕ) : SingularChain (Patch T i) k →ₗ[ℤ] ChainGroup (deck T i) k :=
  (SignedSingular.projection (deck T i) k).comp (push (sectionMap T i) k)

theorem read_put (i : ι) (k : ℕ) (z : SingularChain (Patch T i) k) :
    read T i k (put T i k z)=z := by
  refine on_atoms ((read T i k).comp (put T i k)) LinearMap.id ?_ z
  intro σ
  change LocalSignedNormalProduct.weighted (base T i) (sign T i) k (push (sectionMap T i) k (atom σ))=atom σ
  rw [push_atom,LocalSignedNormalProduct.weighted_atom,post_comp,base_section,post_id]
  have one : LocalSignedNormalProduct.weight (sign T i) (post (sectionMap T i) σ)=1 := by
    unfold LocalSignedNormalProduct.weight
    rw [post_map]
    exact congrArg Subtype.val (section_sign T i _)
  rw [one,one_smul]

theorem put_read_atom (i : ι) (k : ℕ) (σ : Simplex (Sheets T i) k) :
    put T i k (read T i k (SignedSingular.projection (deck T i) k (atom σ)))=
      SignedSingular.projection (deck T i) k (atom σ) := by
  let w := LocalSignedNormalProduct.weight (sign T i) σ
  let a := TopCat.toSSetObjEquiv (Sheets T i) _ σ
  have same (u : Domain k) : (sign T i (a u)).val=w :=
    (LocalSignedNormalProduct.weight_at (sign T i) σ u).symm
  have cases : w=1 ∨ w= -1 := (sign T i (a (.single 0))).property
  change put T i k (LocalSignedNormalProduct.weighted (base T i) (sign T i) k (atom σ))=_
  rw [LocalSignedNormalProduct.weighted_atom,map_zsmul]
  change w • SignedSingular.projection (deck T i) k (push (sectionMap T i) k (atom (post (base T i) σ)))=_
  rw [push_atom]
  rcases cases with pos|neg
  · have he : post (sectionMap T i) (post (base T i) σ)=σ := by
      apply (TopCat.toSSetObjEquiv (Sheets T i) _).injective
      apply ContinuousMap.ext
      intro u
      rw [post_map,post_map]
      apply (coordinates T i).injective
      change coordinates T i (sectionMap T i (base T i (a u)))=coordinates T i (a u)
      rw [section_coordinates,components T i (a u)]
      exact Prod.ext rfl (Subtype.ext ((same u).trans pos).symm)
    rw [pos,one_smul,he]
  · have he : post (sectionMap T i) (post (base T i) σ)=post (deck T i) σ := by
      apply (TopCat.toSSetObjEquiv (Sheets T i) _).injective
      apply ContinuousMap.ext
      intro u
      rw [post_map,post_map,post_map]
      apply (coordinates T i).injective
      change coordinates T i (sectionMap T i (base T i (a u)))=coordinates T i (deck T i (a u))
      rw [section_coordinates,components,over_chart,flip_chart]
      refine Prod.ext ?_ ?_
      · rfl
      apply Subtype.ext
      change 1= -(sign T i (a u)).val
      rw [same,neg]
      norm_num
    rw [neg,neg_smul,one_smul,he,atom_deck_changes_sign,neg_neg]

theorem put_read (i : ι) (k : ℕ) (q : ChainGroup (deck T i) k) : put T i k (read T i k q)=q := by
  obtain ⟨z,rfl⟩ := projection_surjective _ k q
  exact on_atoms ((put T i k).comp ((read T i k).comp (SignedSingular.projection (deck T i) k)))
    (SignedSingular.projection (deck T i) k) (put_read_atom T i k) z

def chartEquiv (i : ι) (k : ℕ) : ChainGroup (deck T i) k ≃ₗ[ℤ] SingularChain (Patch T i) k :=
  LinearEquiv.ofBijective (read T i k)
    ⟨(show LeftInverse (put T i k) (read T i k) from put_read T i k).injective,
      (show RightInverse (put T i k) (read T i k) from read_put T i k).surjective⟩

theorem read_boundary (i : ι) (k : ℕ) (q : ChainGroup (deck T i) (k+1)) :
    differential (Patch T i) k (read T i (k+1) q)=read T i k (SignedSingular.boundary (deck T i) k q) :=
  LocalSignedNormalProduct.forget_boundary _ _ _ _ _ _ _

variable (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

def normalRead {c : ℕ} (pos : 0<c) (a : Module.Basis (Fin c) ℝ Y) :
    Group (LocalRelativeHomology.normalPair Y) c ≃+ ℤ :=
  (NormalOrientationClass.positiveClassIso pos a).trans
    (IncidenceOrientation.evaluate _ a IncidenceOrientation.basisSign_self IncidenceOrientation.basisSign_comp)

def product (i : ι) (c : ℕ) (pos : 0<c) (a : Module.Basis (Fin c) ℝ Y) :
    Operator (deck T i) c (NormalTube Y (Patch T i)) :=
  LocalSignedNormalProduct.product (deck T i) (base T i) (sign T i) (over_chart T i) (flip_chart T i)
    Y c pos (by simpa using Module.finrank_eq_card_basis a) ((normalRead Y pos a).symm 1)

theorem product_vertex (i : ι) (c : ℕ) (pos : 0<c) (a : Module.Basis (Fin c) ℝ Y)
    (σ : Simplex (Sheets T i) 0) :
    let x := TopCat.toSSetObjEquiv (Sheets T i) _ σ (.single 0)
    normalRead Y pos a ((LocalRelativeHomology.integral c).map (NormalProductPatches.projection (Patch T i) (deletedNormal Y))
      (classOf _ c (atVertex (product T Y i c pos a) σ)))=T.read i x.val.proj (T.primitive x.val).val := by
  let h := (normalRead Y pos a).symm 1
  let d : Module.finrank ℝ Y=c := by simpa using Module.finrank_eq_card_basis a
  have eq := LocalSignedNormalProduct.product_vertex_read (deck T i) (base T i) (sign T i)
    (over_chart T i) (flip_chart T i) Y c pos d h σ
  change normalRead Y pos a ((LocalRelativeHomology.integral c).map _ (classOf _ c (atVertex _ σ)))=_
  refine (congrArg (normalRead Y pos a) eq).trans ?_
  rw [map_zsmul]
  simp only [h,AddEquiv.apply_symm_apply,zsmul_eq_mul,mul_one]
  exact primitive_sheet T i (TopCat.toSSetObjEquiv (Sheets T i) _ σ (.single 0))

end CriticalEmbedding.Coefficients.SignedNormalCharts
