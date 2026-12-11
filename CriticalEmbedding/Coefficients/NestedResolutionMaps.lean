import CriticalEmbedding.Coefficients.NestedCarrierSubdivision
import CriticalEmbedding.Coefficients.NestedFlagTransport

/-! A monotone map of carrier labels and an actual equivariant map of
sheet spaces induce a map of the signed double complexes. Forgetting
all labels gives precisely the signed map of the original spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedResolutionMaps

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open NestedCarrierResolution NestedNormalFlags NestedFlagTransport SignedSingular
  SingularSubdivision SingularSubdivision.Realization
open scoped Classical BigOperators Simplicial

variable {X Y M P : TopCat.{0}} (τ : X ⟶ X) (υ : Y ⟶ Y)
  {I J : Type} [Preorder I] [Preorder J] (N : I →o Carrier τ M) (K : J →o Carrier υ P)
  (ι : I →o J) (f : X ⟶ Y) (sends : ∀ i,MapsTo f (N i).val.1 (K (ι i)).val.1)
  (eq : τ ≫ f=f ≫ υ) {r k : ℕ}

def atomMap (s : Atom τ N r k) : Atom υ K r k :=
  ⟨ι.comp s.labels,post f s.simplex,by
    rintro _ ⟨z,rfl⟩
    rw [post_map]
    exact sends (s.labels 0) (s.fits (mem_range_self _))⟩

local notation "lifted" => atomMap τ υ N K ι f sends

def rawMap (r k : ℕ) : Raw τ N r k →ₗ[ℤ] Raw υ K r k :=
  Finsupp.linearCombination ℤ fun s => gen υ K (lifted s)

local notation "raw" => rawMap τ υ N K ι f sends

theorem raw_atom (s : Atom τ N r k) : raw r k (gen τ N s)=gen υ K (lifted s) := by simp [rawMap,gen]

private theorem on_generators {Z : Type*} [AddCommGroup Z] (A B : Raw τ N r k →ₗ[ℤ] Z)
    (same : ∀ s,A (gen τ N s)=B (gen τ N s)) : A=B := by
  apply Finsupp.lhom_ext
  intro s z
  have scaled : Finsupp.single s z=z • gen τ N s := by simp [gen,Finsupp.smul_single]
  rw [scaled,map_smul,map_smul,same]

theorem raw_horizontal (r k : ℕ) :
    (raw r k).comp (horizontal τ N r k)=(horizontal υ K r k).comp (raw (r+1) k) := by
  apply on_generators
  intro s
  simp only [LinearMap.comp_apply,horizontal_gen,raw_atom,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun a : Atom υ K r k => ((-1:ℤ)^i.val) • gen υ K a)
  exact Atom.ext rfl rfl

theorem raw_vertical (r k : ℕ) :
    (raw r k).comp (vertical τ N r k)=(vertical υ K r k).comp (raw r (k+1)) := by
  apply on_generators
  intro s
  simp only [LinearMap.comp_apply,vertical_gen,raw_atom,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun p : Atom υ K r k => ((-1:ℤ)^j.val) • gen υ K p)
  exact Atom.ext rfl (post_face f s.simplex j)

include eq in
theorem raw_flip (r k : ℕ) : (raw r k).comp (NestedCarrierResolution.flip τ N r k)=(NestedCarrierResolution.flip υ K r k).comp (raw r k) := by
  apply on_generators
  intro s
  simp only [LinearMap.comp_apply,flip_gen,raw_atom]
  apply congrArg (gen υ K)
  apply Atom.ext
  · rfl
  change post f (post τ s.simplex)=post υ (post f s.simplex)
  rw [post_comp,post_comp,eq]

def signedMap (r k : ℕ) : Signed τ N r k →ₗ[ℤ] Signed υ K r k :=
  SignedCoinvariant.descend _ _ (raw r k) (DFunLike.congr_fun (raw_flip τ υ N K ι f sends eq r k))

local notation "S" => signedMap τ υ N K ι f sends eq

theorem signed_horizontal (r k : ℕ) (q : Signed τ N (r+1) k) :
    S r k (horizontalD τ N r k q)=horizontalD υ K r k (S (r+1) k q) := by
  obtain ⟨u,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact congrArg (project υ K r k) (DFunLike.congr_fun (raw_horizontal τ υ N K ι f sends r k) u)

theorem signed_vertical (r k : ℕ) (q : Signed τ N r (k+1)) :
    S r k (verticalD τ N r k q)=verticalD υ K r k (S r (k+1) q) := by
  obtain ⟨u,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact congrArg (project υ K r k) (DFunLike.congr_fun (raw_vertical τ υ N K ι f sends r k) u)

def diagonalMap (n : ℕ) : diagonal τ N n →ₗ[ℤ] diagonal υ K n where
  toFun z := ⟨fun r k => S r k (z.val r k),fun r k off => by
    change S r k (z.val r k) = 0
    rw [z.property r k off,map_zero]⟩
  map_add' z w := Subtype.ext (funext fun r => funext fun k => (S r k).map_add (z.val r k) (w.val r k))
  map_smul' t z := Subtype.ext (funext fun r => funext fun k => (S r k).map_smul t (z.val r k))

local notation "dia" => diagonalMap τ υ N K ι f sends eq

def totalMap : total τ N ⟶ total υ K :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (dia n)) (fun n => by
    rw [total_d,total_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    funext r k
    change horizontalD υ K r k (S (r+1) k (z.val (r+1) k))+
      ((-1:ℤ)^r) • verticalD υ K r k (S r (k+1) (z.val r (k+1)))=
      S r k (horizontalD τ N r k (z.val (r+1) k)+((-1:ℤ)^r) • verticalD τ N r k (z.val r (k+1)))
    rw [map_add,map_smul,signed_horizontal,signed_vertical])

theorem forgetRaw_map (k : ℕ) :
    (forgetRaw υ K k).comp (raw 0 k)=(push f k).comp (forgetRaw τ N k) := by
  apply on_generators
  intro s
  simp only [LinearMap.comp_apply,raw_atom,forgetRaw_gen,push_atom] <;> rfl

theorem forget_map (k : ℕ) (q : Signed τ N 0 k) :
    forget υ K k (S 0 k q)=(SignedChainComplex.mapComplex τ υ f eq).f k (forget τ N k q) := by
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  exact congrArg (projection υ k) (DFunLike.congr_fun (forgetRaw_map τ υ N K ι f sends k) z)

theorem augmentation_square : totalMap τ υ N K ι f sends eq ≫ augmentation υ K=
    augmentation τ N ≫ SignedChainComplex.mapComplex τ υ f eq := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact forget_map τ υ N K ι f sends eq n (z.val 0 n)

local notation "localF" => onCover τ N υ K ι f sends

theorem raw_attach (v : Flag I r) (z : SingularChain (SheetAt τ N v) k) :
    raw r k (attach τ N v k z)=attach υ K (ι.comp v) k (push (localF (v 0)) k z) := by
  refine on_atoms ((raw r k).comp (attach τ N v k))
    ((attach υ K (ι.comp v) k).comp (push (localF (v 0)) k)) ?_ z
  intro σ
  let g : SheetAt τ N v ⟶ SheetAt υ K (ι.comp v) := localF (v 0)
  change raw r k (attach τ N v k (atom σ)) = attach υ K (ι.comp v) k (push g k (atom σ))
  rw [attach_atom,raw_atom,push_atom,attach_atom]
  apply congrArg (gen υ K)
  apply Atom.ext
  · rfl
  change post f (post (SupportedSingular.embed (N (v 0)).val.1) σ) =
    post (SupportedSingular.embed (K ((ι.comp v) 0)).val.1) (post g σ)
  rw [post_comp,post_comp] <;> rfl

#print axioms totalMap
#print axioms augmentation_square
end CriticalEmbedding.Coefficients.NestedResolutionMaps
