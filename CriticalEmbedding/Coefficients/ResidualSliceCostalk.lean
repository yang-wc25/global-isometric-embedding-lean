import CriticalEmbedding.Coefficients.CostalkMapGerms

/-! The map of relative homology groups induced by a slice which preserves
the defining residual. The comparison uses a common source patch inside the
preimage of the requested target patch. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.ResidualSliceCostalk

open CategoryTheory Set Function Filter
open LocalRelativeHomology SingularChainComparison FlagStarRows.ClosedIncidence
open ResidualHomologyPatch NormalHomologyCostalk CostalkMapGerms
open scoped Classical Topology

variable {P Q Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : P → Y} {K : Q → Y} {a : P} {b : Q} {O : Set P} {V : Set Q}
  (A : ResidualCoordinates F a O) (B : ResidualCoordinates K b V)
  {G : Set P} {H : Set Q}
  (ga : ∀ p∈A.chart.source,p∈G ↔ (A.chart p).2≠0)
  (hb : ∀ q∈B.chart.source,q∈H ↔ (B.chart q).2≠0)
  (f : Germ G H a b)

/-- Both maps of pairs read the same original residual on the common patch. -/
theorem patch_square (i : RadiusPair A) (j : RadiusPair B)
    (inside : (neighborhood A i).val ⊆ f.domain)
    (hit : MapsTo f.f (neighborhood A i).val (neighborhood B j).val)
    (same : ∀ p∈(neighborhood A i).val,K (f.f p) = F p) :
    f.pairMap inside hit ≫ read B H hb j.s j.r = read A G ga i.s i.r := by
  have eq (p : P) (hp : p ∈ (neighborhood A i).val) :
      (B.chart (f.f p)).2 = (A.chart p).2 :=
    (B.normal_coordinate _).trans ((same p hp).trans (A.normal_coordinate _).symm)
  apply MorphismProperty.Arrow.Hom.ext
  · apply TopCat.ext
    intro p
    apply Subtype.ext
    exact eq p.val.val p.val.property
  · apply TopCat.ext
    intro p
    exact eq p.val p.property

/-- The actual covariant map of the complete costalk agrees with the
identity on the normal pair, degree by degree. -/
theorem push_read (same : K ∘ f.f =ᶠ[𝓝 a] F) (k : ℕ) (v : costalk G a k) :
    costalkIso B H hb k (f.push k v) = costalkIso A G ga k v := by
  let j := (fit B (⟨univ,univ_mem⟩ : Neighborhood b)).val
  let V := neighborhood B j
  let N : Neighborhood a :=
    ⟨(f.pre V).val ∩ {p | K (f.f p)=F p},inter_mem (f.pre V).property same⟩
  let i := (fit A N).val
  let U := neighborhood A i
  have sub : U.val ⊆ N.val := (fit A N).property
  have inside : U.val ⊆ f.domain := fun _ h => (sub h).1.1
  have hit : MapsTo f.f U.val V.val := fun _ h => (sub h).1.2
  have eq : ∀ p∈U.val,K (f.f p)=F p := fun _ h => (sub h).2
  have sq := patch_square A B ga hb f i j inside hit eq
  have maps := ((integral k).map_comp (f.pairMap inside hit)
    (ResidualHomologyPatch.read B H hb j.s j.r)).symm.trans ((integral k).congr_map sq)
  have eval := congrArg (fun m : localGroup G U.val k ⟶ (integral k).obj (normalPair Y) =>
    m (v.val U)) maps
  rw [costalkIso_read B H hb j, costalkIso_read A G ga i]
  change (model B H hb j k).hom (f.inTarget k v V) = (model A G ga i k).hom (v.val U)
  rw [f.inTarget_on k v V U inside hit]
  simp only [model, fullIso_hom]
  exact eval

/-- The equivalence has the original slice map as its forward map. -/
def sliceIso (same : K ∘ f.f =ᶠ[𝓝 a] F) (k : ℕ) : costalk G a k ≃+ costalk H b k :=
  AddEquiv.ofBijective (f.push k) (by
    constructor
    · intro v w h
      apply (costalkIso A G ga k).injective
      rw [← push_read A B ga hb f same k v,← push_read A B ga hb f same k w,h]
    · intro w
      let v := (costalkIso A G ga k).symm (costalkIso B H hb k w)
      refine ⟨v,(costalkIso B H hb k).injective ?_⟩
      rw [push_read A B ga hb f same k]
      exact (costalkIso A G ga k).apply_symm_apply _)

theorem sliceIso_apply (same : K ∘ f.f =ᶠ[𝓝 a] F) (k : ℕ) (v : costalk G a k) :
    sliceIso A B ga hb f same k v = f.push k v := rfl

/-- In the top normal degree the transported orientation class retains
its sign in the shared residual coordinates. -/
theorem push_orientation (same : K ∘ f.f =ᶠ[𝓝 a] F)
    (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c) (v : costalk G a c) :
    orientationIso B H hb c pos dim (f.push c v)=orientationIso A G ga c pos dim v := by
  exact congrArg (NormalOrientationClass.positiveClassIso pos
    ((Module.finBasis ℝ Y).reindex (finCongr dim))) (push_read A B ga hb f same c v)

section GermTransfers

variable {X X' Z Z' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Z] [TopologicalSpace Z']
  {U : Set X} {U' : Set X'} {V : Set Z} {V' : Set Z'}
  {x : X} {x' : X'} {z : Z} {z' : Z'}

/-- A local equality of ambient maps already gives the functorial square
for the original relative homology groups at all four points. -/
theorem germ_square (h : Germ U V x z) (j : Germ U' V' x' z')
    (l : Germ U U' x x') (r : Germ V V' z z')
    (sq : r.f ∘ h.f =ᶠ[𝓝 x] j.f ∘ l.f) (k : ℕ) (v : costalk U x k) :
    r.push k (h.push k v) = j.push k (l.push k v) := by
  rw [← h.push_trans r,← l.push_trans j]
  exact (h.trans r).equal_on (l.trans j) sq k v

theorem conjugate_bijective (h : Germ U V x z) (j : Germ U' V' x' z')
    (l : Germ U U' x x') (r : Germ V V' z z')
    (sq : r.f ∘ h.f =ᶠ[𝓝 x] j.f ∘ l.f) (k : ℕ)
    (left : Bijective (l.push k)) (right : Bijective (r.push k)) (base : Bijective (h.push k)) :
    Bijective (j.push k) := by
  constructor
  · intro a b eq
    obtain ⟨a,rfl⟩ := left.surjective a
    obtain ⟨b,rfl⟩ := left.surjective b
    rw [← germ_square h j l r sq,← germ_square h j l r sq] at eq
    exact congrArg (l.push k) (base.injective (right.injective eq))
  · intro v
    obtain ⟨v,rfl⟩ := right.surjective v
    obtain ⟨v,rfl⟩ := base.surjective v
    exact ⟨l.push k v,(germ_square h j l r sq k v).symm⟩

theorem reflect_bijective (h : Germ U V x z) (j : Germ U' V' x' z')
    (l : Germ U U' x x') (r : Germ V V' z z')
    (sq : r.f ∘ h.f =ᶠ[𝓝 x] j.f ∘ l.f) (k : ℕ)
    (left : Bijective (l.push k)) (right : Bijective (r.push k)) (ambient : Bijective (j.push k)) :
    Bijective (h.push k) := by
  constructor
  · intro v w eq
    apply left.injective
    apply ambient.injective
    rw [← germ_square h j l r sq,← germ_square h j l r sq,eq]
  · intro w
    obtain ⟨v,hv⟩ := ambient.surjective (r.push k w)
    obtain ⟨u,hu⟩ := left.surjective v
    refine ⟨u,right.injective ?_⟩
    rw [germ_square h j l r sq,hu,hv]

/-- Restrict a continuous germ to a neighborhood where it carries good
points into good points. Its ambient function is retained verbatim. -/
def ofEventually (f : X → Z) (atCenter : f x=z)
    (near : ∀ᶠ p in 𝓝 x,p∈U → f p∈V)
    (C : Set X) (ne : C∈𝓝 x) (smooth : ContinuousOn f C) : Germ U V x z where
  f := f
  domain := C ∩ {p | p∈U → f p∈V}
  near := inter_mem ne near
  continuousOn := smooth.mono inter_subset_left
  center := atCenter
  preserves := fun _ hp => hp.2

/-- Both directions of the chart use their original ambient functions.
Only agreement of good sets near the center is required. -/
theorem chart_germs (e : OpenPartialHomeomorph X Z) (src : x∈e.source) (ctr : e x=z)
    (near : ∀ᶠ p in 𝓝 x,p∈U ↔ e p∈V) :
    ∃ (l : Germ U V x z) (r : Germ V U z x), l.f=e ∧ r.f=e.symm ∧
      (∀ k,Bijective (l.push k)) ∧ (∀ k,Bijective (r.push k)) := by
  subst z
  have tgt := e.map_source src
  have inv := e.left_inv src
  have back : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [inv] using (e.symm.continuousAt tgt).tendsto
  have other : ∀ᶠ q in 𝓝 (e x),q∈V → e.symm q∈U := by
    filter_upwards [back near,e.open_target.mem_nhds tgt] with q hq ht
    change e.symm q ∈ U ↔ e (e.symm q) ∈ V at hq
    rw [e.right_inv ht] at hq
    exact hq.mpr
  let l : Germ U V x (e x) := ofEventually e rfl
    (near.mono fun _ hp => hp.mp) e.source (e.open_source.mem_nhds src) e.continuousOn
  let r : Germ V U (e x) x := ofEventually e.symm inv other
    e.target (e.open_target.mem_nhds tgt) e.symm.continuousOn
  have left : r.f ∘ l.f =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds src] with p hp
    exact e.left_inv hp
  have right : l.f ∘ r.f =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds tgt] with p hp
    exact e.right_inv hp
  exact ⟨l,r,rfl,rfl,fun k => (germIso l r left right k).bijective,
    fun k => (germIso r l right left k).bijective⟩

/-- Inclusion of an open ambient neighborhood induces an equivalence on
the original costalk of its good subset. -/
def retainedInclusion (W G : Set X) (w : W) :
    Germ (Subtype.val ⁻¹' G) G w w.val where
  f := Subtype.val
  domain := univ
  near := univ_mem
  continuousOn := continuous_subtype_val.continuousOn
  center := rfl
  preserves := fun _ _ hp => hp

theorem retained_bijective (W G : Set X) (w : W) (ne : W∈𝓝 w.val) (k : ℕ) :
    Bijective ((retainedInclusion W G w).push k) := by
  classical
  let f := retainedInclusion W G w
  let g (p : X) : W := if hp : p∈W then ⟨p,hp⟩ else w
  have eq (p : X) (hp : p∈W) : (g p).val=p := by simp [g,hp]
  have continuous : ContinuousOn g W := by
    rw [continuousOn_iff_continuous_restrict]
    have id' : W.domRestrict g=id := by
      funext v
      exact Subtype.ext (eq v.val v.property)
    rw [id']
    exact continuous_id
  let j : Germ G (Subtype.val ⁻¹' G) w.val w :=
    ⟨g,W,ne,continuous,Subtype.ext (eq _ w.property),fun p hp hg => by
      change (g p).val∈G
      rwa [eq p hp]⟩
  have left : j.f ∘ f.f =ᶠ[𝓝 w] id := Eventually.of_forall fun p => Subtype.ext (eq p.val p.property)
  have right : f.f ∘ j.f =ᶠ[𝓝 w.val] id := by
    filter_upwards [ne] with p hp
    exact eq p hp
  exact (germIso f j left right k).bijective

end GermTransfers

end CriticalEmbedding.Coefficients.ResidualSliceCostalk
