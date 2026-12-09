import CriticalEmbedding.Coefficients.RelativeCarrierResolution

/-! Subdivision and its vertical prism preserve the good subspace in
each existing flag. They descend to the relative chain quotient and
commute with the original horizontal face and augmentation maps. -/

noncomputable section
set_option autoImplicit false
namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution
open CategoryTheory Function Set SingularSubdivision SingularSubdivision.Realization
open SingularSubdivision.SmallChains SignedSingular SupportedSingular NestedNormalFlags
open TwoOpenExcision (inside)
open scoped Classical Simplicial BigOperators

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M)
  {r k l : ℕ}
local notation "Γ" => nodes room
local notation "applyOnFlags" => NestedCarrierResolution.onSheets (𝟙 M) Γ
local notation "α" => NestedCarrierResolution.attach (𝟙 M) Γ
local notation "gen₀" => NestedCarrierResolution.gen (𝟙 M) Γ
local notation "genAt" => NestedCarrierResolution.labelAtom (𝟙 M) Γ
local notation "sheet" => NestedCarrierResolution.SheetAt (𝟙 M) Γ
local notation "vraw" => NestedCarrierResolution.vertical (𝟙 M) Γ
local notation "hraw" => NestedCarrierResolution.horizontal (𝟙 M) Γ
local notation "forget₀" => NestedCarrierResolution.forgetRaw (𝟙 M) Γ

theorem attach_inside (v : Flag I r) (c : SingularChain (sheet v) k)
    (hc : c∈inside (sheet v) (Subtype.val ⁻¹' G) k) : α v k c∈dropped G room r k := by
  refine map_supported _ (dropped G room r k) (α v k) ?_ c hc
  intro σ hσ
  rw [NestedCarrierResolution.attach_atom]
  apply gen_good
  rintro _ ⟨u,rfl⟩
  change TopCat.toSSetObjEquiv M _ (post (embed _) σ) u∈G
  rw [post_map]
  exact hσ (mem_range_self u)

variable (T : (Y : TopCat.{0}) → SingularChain Y k →ₗ[ℤ] SingularChain Y l)
  (localT : ∀ (Y : TopCat.{0}) (A : Set Y) z,z∈inside Y A k → T Y z∈inside Y A l)
  (natural : ∀ {Y Z : TopCat.{0}} (f : Y ⟶ Z) z,push f l (T Y z)=T Z (push f k z))

include localT in
theorem sheets_preserve (r : ℕ) (z : Raw room r k) (hz : z∈dropped G room r k) :
    applyOnFlags T r z∈dropped G room r l := by
  refine map_supported _ (dropped G room r l) (applyOnFlags T r) ?_ z hz
  intro a ha
  let σ := NestedCarrierResolution.liftAtom (𝟙 M) Γ a
  have eq : post (embed _) σ=a.simplex := post_lift _ _ a.fits
  have contained : range (TopCat.toSSetObjEquiv (sheet a.labels) _ σ)⊆Subtype.val ⁻¹' G := by
    rintro _ ⟨u,rfl⟩
    have h := ha (mem_range_self (f := TopCat.toSSetObjEquiv M _ a.simplex) u)
    rw [←eq,post_map] at h
    exact h
  rw [←NestedCarrierResolution.attach_lift (𝟙 M) Γ a,NestedCarrierResolution.onSheets_attach]
  exact attach_inside G room _ _ (localT _ _ _ (Finsupp.single_mem_supported ℤ 1 contained))

def onQuotient (r : ℕ) : Group G room r k →ₗ[ℤ] Group G room r l :=
  (dropped G room r k).mapQ (dropped G room r l) (applyOnFlags T r) (sheets_preserve G room T localT r)

def onAmbient : RelativeSmallChains.FullGroup G k →ₗ[ℤ] RelativeSmallChains.FullGroup G l :=
  (inside M G k).mapQ (inside M G l) (T M) (localT M G)

include natural in
theorem horizontal_operator (r : ℕ) (q : Group G room (r+1) k) :
    horizontal G room r l (onQuotient G room T localT (r+1) q)=
      onQuotient G room T localT r (horizontal G room r k q) := by
  obtain ⟨z,rfl⟩ := project_surjective G room (r+1) k q
  exact congrArg (project G room r l) (DFunLike.congr_fun
    (NestedCarrierResolution.onSheets_horizontal (𝟙 M) Γ T natural r) z)

include natural in
theorem forget_operator (q : Group G room 0 k) :
    forget G room l (onQuotient G room T localT 0 q)=onAmbient G T localT (forget G room k q) := by
  have eq : (forget₀ l).comp (applyOnFlags T 0)=(T M).comp (forget₀ k) := by
    apply NestedCarrierResolution.equal_on_labels
    intro v z
    simp only [LinearMap.comp_apply,NestedCarrierResolution.onSheets_attach,
      NestedCarrierResolution.attach_forget,natural]
  obtain ⟨z,rfl⟩ := project_surjective G room 0 k q
  exact congrArg (RelativeSmallChains.fullProjection G l) (DFunLike.congr_fun eq z)

def subdivide (m r k : ℕ) : Group G room r k →ₗ[ℤ] Group G room r k :=
  onQuotient G room (fun Y => refineChain Y m k) (fun _ _ _ hz => TwoOpenExcision.refine_inside m hz) r

def prism (m r k : ℕ) : Group G room r k →ₗ[ℤ] Group G room r (k+1) :=
  onQuotient G room (fun Y => deformation Y m k) (fun _ _ _ hz => TwoOpenExcision.deformation_inside m hz) r

def subdivideFull (m k : ℕ) :=
  onAmbient G (fun Y => refineChain Y m k) (fun _ _ _ hz => TwoOpenExcision.refine_inside m hz)
def prismFull (m k : ℕ) :=
  onAmbient G (fun Y => deformation Y m k) (fun _ _ _ hz => TwoOpenExcision.deformation_inside m hz)

theorem full_refine_boundary (m k : ℕ) (q : RelativeSmallChains.FullGroup G (k+1)) :
    RelativeSmallChains.fullBoundary G k (subdivideFull G m (k+1) q)=subdivideFull G m k (RelativeSmallChains.fullBoundary G k q) := by
  obtain ⟨z,rfl⟩ := (inside M G (k+1)).mkQ_surjective q
  exact congrArg (RelativeSmallChains.fullProjection G k) (refineChain_boundary M m k z)

theorem full_prism_zero (m : ℕ) (q : RelativeSmallChains.FullGroup G 0) :
    RelativeSmallChains.fullBoundary G 0 (prismFull G m 0 q)=q-subdivideFull G m 0 q := by
  obtain ⟨z,rfl⟩ := (inside M G 0).mkQ_surjective q
  exact (congrArg (RelativeSmallChains.fullProjection G 0) (deformation_zero M m z)).trans (map_sub _ _ _)

theorem full_prism_succ (m k : ℕ) (q : RelativeSmallChains.FullGroup G (k+1)) :
    RelativeSmallChains.fullBoundary G (k+1) (prismFull G m (k+1) q)+prismFull G m k (RelativeSmallChains.fullBoundary G k q)=
      q-subdivideFull G m (k+1) q := by
  obtain ⟨z,rfl⟩ := (inside M G (k+1)).mkQ_surjective q
  exact (map_add (RelativeSmallChains.fullProjection G (k+1)) _ _).symm.trans
    ((congrArg (RelativeSmallChains.fullProjection G (k+1)) (deformation_succ M m k z)).trans (map_sub _ _ _))

theorem subdivision_vertical (N r k : ℕ) (q : Group G room r (k+1)) :
    vertical G room r k (subdivide G room N r (k+1) q)=
      subdivide G room N r k (vertical G room r k q) := by
  let f := (vraw r k).comp (applyOnFlags (fun Y => refineChain Y N (k+1)) r)
  let g := (applyOnFlags (fun Y => refineChain Y N k) r).comp (vraw r k)
  have eq : f=g := by
    apply NestedCarrierResolution.equal_on_labels
    intro v z
    simp only [f,g,LinearMap.comp_apply,NestedCarrierResolution.onSheets_attach,NestedCarrierResolution.attach_vertical,refineChain_boundary]
  obtain ⟨z,rfl⟩ := project_surjective G room r _ q
  exact congrArg (project G room r k) (DFunLike.congr_fun eq z)

theorem prism_vertical_zero (N r : ℕ) (q : Group G room r 0) :
    vertical G room r 0 (prism G room N r 0 q)=q-subdivide G room N r 0 q := by
  let f := (vraw r 0).comp (applyOnFlags (fun Y => deformation Y N 0) r)
  let g := LinearMap.id-applyOnFlags (fun Y => refineChain Y N 0) r
  have eq : f=g := by
    apply NestedCarrierResolution.equal_on_labels
    intro v z
    simp only [f,g,LinearMap.comp_apply,NestedCarrierResolution.onSheets_attach,NestedCarrierResolution.attach_vertical,LinearMap.sub_apply,LinearMap.id_apply,
      SingularSubdivision.SmallChains.deformation_zero,map_sub]
  obtain ⟨z,rfl⟩ := project_surjective G room r _ q
  exact (congrArg (project G room r 0) (DFunLike.congr_fun eq z)).trans (map_sub _ _ _)

theorem prism_vertical_succ (N r k : ℕ) (q : Group G room r (k+1)) :
    vertical G room r (k+1) (prism G room N r (k+1) q)+
      prism G room N r k (vertical G room r k q)=q-subdivide G room N r (k+1) q := by
  let f := (vraw r (k+1)).comp (applyOnFlags (fun Y => deformation Y N (k+1)) r)+
    (applyOnFlags (fun Y => deformation Y N k) r).comp (vraw r k)
  let g := LinearMap.id-applyOnFlags (fun Y => refineChain Y N (k+1)) r
  have eq : f=g := by
    apply NestedCarrierResolution.equal_on_labels
    intro v z
    simp only [f,g,LinearMap.add_apply,LinearMap.comp_apply,NestedCarrierResolution.onSheets_attach,NestedCarrierResolution.attach_vertical,LinearMap.sub_apply,
      LinearMap.id_apply,← map_add,SingularSubdivision.SmallChains.deformation_succ,map_sub]
  obtain ⟨z,rfl⟩ := project_surjective G room r _ q
  exact ((project G room r (k+1)).map_add _ _).symm.trans
    ((congrArg (project G room r (k+1)) (DFunLike.congr_fun eq z)).trans (map_sub _ _ _))

end CriticalEmbedding.Coefficients.RelativeCarrierResolution
