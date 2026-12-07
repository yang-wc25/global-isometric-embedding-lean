import CriticalEmbedding.Coefficients.SignedNormalSimplexChains
import CriticalEmbedding.Coefficients.SignedTopologicalHomotopy
import CriticalEmbedding.Coefficients.NativeReducedAmbientChains

/-!
# The local normal product on integral homology

The middle maps below are the original signed normal chain operators.
In degree zero the outgoing map is zero on the source, while each image
is a cycle in the actual normal degree. The construction retains that
condition when passing to the homology of the topological pair.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalProductHomology

open CategoryTheory CategoryTheory.Limits Function Set HomologicalComplex
open SingularChainComparison IntegralHomologyComparison NormalChains SignedNormalChainComparison
open SingularSubdivision.Realization SignedSingular ColorCarrier.SingularCone
open scoped Classical Simplicial BigOperators Topology

variable {X : TopCat.{0}} {τ : X ⟶ X} {c : ℕ} {P : TopPair.{0}}

abbrev SourceCut (τ : X ⟶ X) (k : ℕ) := (SignedChainComplex.complex τ).sc' (k+1) k (k-1)

private def right (A : Operator τ c P) : (k : ℕ) →
    (SignedChainComplex.complex τ).X (k-1) ⟶ (relative P).X (c+k-1)
  | 0 => 0
  | j+1 => ModuleCat.ofHom (A.value j)

def arrow (A : Operator τ c P) (k : ℕ) : SourceCut τ k ⟶ Cut P (c+k) where
  τ₁ := ModuleCat.ofHom (A.value (k+1))
  τ₂ := ModuleCat.ofHom (A.value k)
  τ₃ := right A k
  comm₁₂ := by
    change (SignedChainComplex.complex τ).d (k+1) k ≫ _=_
    rw [SignedChainComplex.complex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (A.boundary k x).symm
  comm₂₃ := by
    cases k with
    | zero =>
      change _ ≫ (0 : (SignedChainComplex.complex τ).X 0 ⟶ (relative P).X (c-1))=_
      rw [comp_zero]
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => (A.zero_cycle x).symm
    | succ j =>
      change (SignedChainComplex.complex τ).d (j+1) j ≫ _=_
      rw [SignedChainComplex.complex_d]
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => (A.boundary j x).symm

/-- The degree-c map to homology of the original topological pair. -/
def induced (A : Operator τ c P) (k : ℕ) : (SignedChainComplex.complex τ).homology k ⟶ Group P (c+k) :=
  (ShortComplex.homologyMapIso (chainAt _ k)).hom ≫ ShortComplex.homologyMap (arrow A k) ≫ (readIso P (c+k)).hom

def outputCycle (A : Operator τ c P) (k : ℕ) (z : (SourceCut τ k).g.hom.ker) : Cycle P (c+k) :=
  movedCycle (arrow A k) z

theorem output_val (A : Operator τ c P) (k : ℕ) (z : (SourceCut τ k).g.hom.ker) :
    (outputCycle A k z).val=A.value k z.val := rfl

theorem homotopic_induced {A D : Operator τ c P} (H : Comparison A D) (k : ℕ) :
    induced A k=induced D k := by
  have eq (z : (SourceCut τ k).g.hom.ker) :
      classOf P (c+k) (outputCycle A k z)=classOf P (c+k) (outputCycle D k z) := by
    apply (classOf_eq _ _ _ _).mpr
    refine ⟨H.hom k z.val,?_⟩
    cases k with
    | zero => exact H.at_zero z.val
    | succ j =>
      have hz := z.property
      change (SignedChainComplex.complex τ).d (j+1) j z.val=0 at hz
      rw [SignedChainComplex.complex_d] at hz
      exact compare_cycle A D H j z.val hz
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let e := ShortComplex.homologyMapIso (chainAt (SignedChainComplex.complex τ) k)
  obtain ⟨z,hz⟩ := represented_surjective (SourceCut τ k) (e.hom x)
  change (readIso P (c+k)).hom (ShortComplex.homologyMap (arrow A k) (e.hom x))=
    (readIso P (c+k)).hom (ShortComplex.homologyMap (arrow D k) (e.hom x))
  rw [← hz,represented_move,represented_move]
  exact eq z

theorem reduced_fill {B : TopCat.{0}} (b : B)
    (H : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const B b)) (𝟙 B))
    (a : SingularChain B 0) (zero : augment B a=0) : ∃ z,differential B 0 z=a := by
  let f := TopCat.ofHom (ContinuousMap.const B b)
  have constant : push f 0 a=anchored b a := by
    refine on_atoms (push f 0) (anchored b) ?_ a
    intro σ
    rw [push_atom]
    have one : post f σ=native (ContinuousMap.const _ b) := by
      apply (TopCat.toSSetObjEquiv B _).injective
      rw [post_map,native_read]
      rfl
    rw [one]
    simp [anchored,atom]
  have killed : push f 0 a=0 := by rw [constant,anchored_eq,zero,zero_smul]
  let K := EquivariantSingularHomotopy.integralHomotopy H.symm
  have hh := K.comm 0
  rw [_root_.Homotopy.dNext_zero_chainComplex,_root_.Homotopy.prevD_chainComplex,zero_add,complex_d] at hh
  have e := congrArg (fun F : (complex B).X 0 ⟶ (complex B).X 0 => F a) hh
  change push (𝟙 B) 0 a=differential B 0 ((K.hom 0 1) a)+push f 0 a at e
  rw [push_id,killed,add_zero] at e
  exact ⟨(K.hom 0 1) a,e.symm⟩

section Chart

open SignedNormalCharts

variable {B : TopCat.{0}} {ι : Type} {L : B → Type} [∀ b,AddCommGroup (L b)]
variable (T : IntegralOrientationCover.Atlas (ι := ι) L) (i : ι)

def signedChartIso : SignedChainComplex.complex (deck T i) ≅ complex (Patch T i) :=
  HomologicalComplex.Hom.isoOfComponents (fun k => (chartEquiv T i k).toModuleIso) (by
    intro u j eq
    obtain rfl : j+1=u := eq
    rw [SignedChainComplex.complex_d,complex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (read_boundary T i j x))

variable (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  (c : ℕ) (pos : 0<c) (a : Module.Basis (Fin c) ℝ Y)

private theorem projection_chains (h : Group (LocalRelativeHomology.normalPair Y) c) (q : SingularChain (Patch T i) 0) :
    (relativeMap (NormalProductPatches.projection (Patch T i) (deletedNormal Y))).f c
      (lift Y c 0 (firstCycle Y c h).val (Patch T i) q)=(augment (Patch T i) q) • (representative h).val := by
  let π := relativeMap (NormalProductPatches.projection (Patch T i) (deletedNormal Y))
  let scale := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (representative h).val
  refine on_integral_atoms ((π.f c).hom.comp (lift Y c 0 (firstCycle Y c h).val (Patch T i)))
    (scale.comp (augment (Patch T i))) ?_ q
  intro σ
  change (π.f c) (lift Y c 0 _ _ (atom σ))=augment (Patch T i) (atom σ) • (representative h).val
  rw [augment_atom,one_smul]
  exact project_first Y c h _ σ

def zeroOutput (q : ChainGroup (deck T i) 0) : Cycle (NormalTube Y (Patch T i)) c :=
  ⟨(product T Y i c pos a).value 0 q,(product T Y i c pos a).zero_cycle q⟩

theorem projection_read (q : ChainGroup (deck T i) 0) :
    normalRead Y pos a ((LocalRelativeHomology.integral c).map
      (NormalProductPatches.projection (Patch T i) (deletedNormal Y))
      (classOf _ c (zeroOutput T i Y c pos a q)))=augment (Patch T i) (read T i 0 q) := by
  let π := NormalProductPatches.projection (Patch T i) (deletedNormal Y)
  let h := (normalRead Y pos a).symm 1
  let n := augment (Patch T i) (read T i 0 q)
  have eq : send π c (zeroOutput T i Y c pos a q)=n • representative h := by
    apply Subtype.ext
    exact projection_chains T i Y c h (read T i 0 q)
  change normalRead Y pos a ((LocalRelativeHomology.integral c).map π (classOf _ c _))=n
  rw [← classOf_send,eq,signed_read,map_zsmul]
  simp only [h,AddEquiv.apply_symm_apply,zsmul_eq_mul,mul_one]

variable (b : Patch T i) (H : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const (Patch T i) b)) (𝟙 (Patch T i)))

private def patchIso (k : ℕ) : Group (NormalTube Y (Patch T i)) k ≅ Group (LocalRelativeHomology.normalPair Y) k :=
  NormalProductPatches.tubeIso (Patch T i) (deletedNormal Y) b H IntObject k

theorem zero_isIso :
    IsIso (induced (product T Y i c pos a) 0) := by
  let A := product T Y i c pos a
  let P := NormalTube Y (Patch T i)
  let τ := deck T i
  let e := patchIso T i Y b H c
  let coordinate := normalRead Y pos a
  have inj : Injective (fun h : Group P c => coordinate (e.hom h)) :=
    coordinate.injective.comp ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)
  have eval (q : ChainGroup τ 0) : coordinate (e.hom (classOf P c (zeroOutput T i Y c pos a q)))=
      augment (Patch T i) (read T i 0 q) := projection_read T i Y c pos a q
  have representatives (y : (Cut P c).g.hom.ker) : ∃ x : (SourceCut τ 0).g.hom.ker,
      ∃ w : (relative P).X (c+1),(relative P).d (c+1) c w=y.val-A.value 0 x.val := by
    let m := coordinate (e.hom (classOf P c y))
    let vertex : Simplex (Patch T i) 0 := native (ContinuousMap.const _ b)
    let q : ChainGroup τ 0 := put T i 0 (m • atom vertex)
    let x : (SourceCut τ 0).g.hom.ker := ⟨q,by
      change (SignedChainComplex.complex τ).d 0 0 q=0
      rw [(SignedChainComplex.complex τ).shape 0 0 (by decide)]
      rfl⟩
    refine ⟨x,(classOf_eq P c y (zeroOutput T i Y c pos a q)).mp (inj ?_)⟩
    rw [eval]
    change m=augment (Patch T i) (read T i 0 (put T i 0 (m • atom vertex)))
    rw [read_put,map_smul,augment_atom]
    simp
  have fillings (x : (SourceCut τ 0).g.hom.ker)
      (bound : ∃ w : (relative P).X (c+1),(relative P).d (c+1) c w=A.value 0 x.val) :
      ∃ v : ChainGroup τ 1,SignedSingular.boundary τ 0 v=x.val := by
    have zero := (classOf_eq_zero P c (zeroOutput T i Y c pos a x.val)).mpr bound
    have ha : augment (Patch T i) (read T i 0 x.val)=0 := by
      rw [← eval,zero,map_zero,map_zero]
    obtain ⟨v,hv⟩ := reduced_fill b H _ ha
    refine ⟨put T i 1 v,(chartEquiv T i 0).injective ?_⟩
    change read T i 0 (SignedSingular.boundary τ 0 (put T i 1 v))=read T i 0 x.val
    rw [← read_boundary,read_put,hv]
  letI : IsIso (ShortComplex.homologyMap (arrow A 0)) := isIso_of_representatives_and_fillings _
    representatives (fun x hx => by
      obtain ⟨v,hv⟩ := fillings x hx
      refine ⟨v,?_⟩
      change (SignedChainComplex.complex τ).d 1 0 v=x.val
      simpa only [SignedChainComplex.complex_d] using hv)
  change IsIso ((ShortComplex.homologyMapIso (chainAt _ 0)).hom ≫
    ShortComplex.homologyMap (arrow A 0) ≫ (readIso P c).hom)
  infer_instance

/-- On every actual chart admitting a contraction, the induced map
of the signed chain product is an isomorphism in each degree. -/
theorem product_isIso (k : ℕ) : IsIso (induced (product T Y i c pos a) k) := by
  cases k with
  | zero => exact zero_isIso T i Y c pos a b H
  | succ j =>
    have source : IsZero ((SignedChainComplex.complex (deck T i)).homology (j+1)) :=
      IsZero.of_iso (LocalRelativeHomology.isZero_of_contraction (Patch T i) b H IntObject j)
        ((homologyFunctor IntMod _ (j+1)).mapIso (signedChartIso T i ≪≫ chainIso (Patch T i)))
    have dim : Module.finrank ℝ Y=c := by simpa using Module.finrank_eq_card_basis a
    have target : IsZero (Group (NormalTube Y (Patch T i)) (c+(j+1))) :=
      IsZero.of_iso (NormalHomologyDegrees.original_off Y c pos dim _ (by omega))
        (patchIso T i Y b H _)
    exact ⟨⟨0,source.eq_of_src _ _,target.eq_of_src _ _⟩⟩

end Chart

end CriticalEmbedding.Coefficients.NormalProductHomology
