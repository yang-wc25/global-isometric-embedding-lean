import CriticalEmbedding.Coefficients.NativeSingularBoundaryFillings
import CriticalEmbedding.Coefficients.SingularChainComparison
import CriticalEmbedding.Coefficients.SmallMaterialTopology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The original ambient reduced integral homology

The chosen face-compatible geometric cones extend linearly on the genuine
singular generators. The signed cone identity fills every positive-degree
cycle in range and every augmentation-zero 0-chain. It also gives vanishing
in the actual categorical integral singular complex of a small presentation.
-/
noncomputable section
open Set Function Metric Manifold Convexity CategoryTheory CategoryTheory.Limits Opposite
open scoped Classical BigOperators Topology Simplicial ContDiff

namespace CriticalEmbedding.Coefficients.ColorCarrier.SingularCone

open SingularSubdivision SingularSubdivision.Realization SingularChainComparison

universe u
variable {X : TopCat.{u}} {k d : ℕ}

/-- Interpret the geometric simplex with its original singular-set type. -/
def native {k : ℕ} (v : C(Dom (k+1),X)) : Simplex X k := (TopCat.toSSetObjEquiv X _).symm v

@[simp] theorem native_read {k : ℕ} (v : C(Dom (k+1),X)) :
    TopCat.toSSetObjEquiv X _ (native v)=v := (TopCat.toSSetObjEquiv X _).apply_symm_apply _

def geometricCone (f : C(Dom (k+1),X) → C(Dom (k+2),X)) :
    SingularChain X k →ₗ[ℤ] SingularChain X (k+1) :=
  Finsupp.linearCombination ℤ (fun σ => atom (native (f (TopCat.toSSetObjEquiv X _ σ))))

theorem geometricCone_atom (f : C(Dom (k+1),X) → C(Dom (k+2),X)) (σ : Simplex X k) :
    geometricCone f (atom σ)=atom (native (f (TopCat.toSSetObjEquiv X _ σ))) := by simp [geometricCone,atom]

theorem first_native_face (P : ConePair X k) (σ : Simplex X k) :
    (TopCat.toSSet.obj X).δ 0 (native (P.next (TopCat.toSSetObjEquiv X _ σ)))=σ := by
  apply (TopCat.toSSetObjEquiv X _).injective
  apply ContinuousMap.ext
  intro u
  rw [singular_coface,native_read]
  exact P.opposite _ u

theorem next_native_face (P : ConePair X (k+1)) (σ : Simplex X (k+1)) (i : Fin (k+2)) :
    (TopCat.toSSet.obj X).δ i.succ (native (P.next (TopCat.toSSetObjEquiv X _ σ)))=
      native (P.previous (TopCat.toSSetObjEquiv X _ ((TopCat.toSSet.obj X).δ i σ))) := by
  apply (TopCat.toSSetObjEquiv X _).injective
  apply ContinuousMap.ext
  intro u
  rw [singular_coface,native_read,native_read]
  have eq : (TopCat.toSSetObjEquiv X _ σ).comp (faceMap i)=TopCat.toSSetObjEquiv X _ ((TopCat.toSSet.obj X).δ i σ) := by
    apply ContinuousMap.ext
    intro v
    exact (singular_coface X σ i v).symm
  exact (P.radial _ i u).trans (congrArg (fun f : C(Dom (k+1),X) => P.previous f u) eq)

/-- The signed chain identity, including degenerate simplices and any
coefficient cancellations in the integral chain. -/
theorem chain_boundary_cone (P : ConePair X (k+1)) (c : SingularChain X (k+1)) :
    differential X (k+1) (geometricCone P.next c)+geometricCone P.previous (differential X k c)=c := by
  refine on_atoms (((differential X (k+1)).comp (geometricCone P.next))+
    (geometricCone P.previous).comp (differential X k)) LinearMap.id ?_ c
  intro σ
  change differential X (k+1) (geometricCone P.next (atom σ))+geometricCone P.previous (differential X k (atom σ))=atom σ
  rw [geometricCone_atom,differential_atom,differential_atom,map_sum]
  simp only [map_zsmul,geometricCone_atom]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,first_native_face,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
    next_native_face,Finset.sum_neg_distrib]
  abel

def augment (X : TopCat.{u}) : SingularChain X 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => 1)

@[simp] theorem augment_atom (σ : Simplex X 0) : augment X (atom σ)=1 := by simp [augment,atom]

def anchored (o : X) : SingularChain X 0 →ₗ[ℤ] SingularChain X 0 :=
  Finsupp.linearCombination ℤ (fun _ => atom (native (ContinuousMap.const _ o)))

theorem anchored_eq (o : X) (c : SingularChain X 0) : anchored o c=augment X c • atom (native (ContinuousMap.const _ o)) := by
  let z := atom (native (X := X) (k := 0) (ContinuousMap.const _ o))
  let K : ℤ →ₗ[ℤ] SingularChain X 0 := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight z
  exact on_atoms (anchored o) (K.comp (augment X)) (fun σ => by simp [anchored,LinearMap.comp_apply,K,z,atom,augment]) c

theorem augmentation_cone (P : ConePair X 0) (o : X) (atApex : ∀ σ v,P.previous σ v=o) (c : SingularChain X 0) :
    differential X 0 (geometricCone P.next c)=c-augment X c • atom (native (ContinuousMap.const _ o)) := by
  rw [← anchored_eq]
  refine on_atoms ((differential X 0).comp (geometricCone P.next)) (LinearMap.id-anchored o) ?_ c
  intro σ
  have apex : (TopCat.toSSet.obj X).δ (1 : Fin 2) (native (P.next (TopCat.toSSetObjEquiv X _ σ)))=
      native (k := 0) (ContinuousMap.const _ o) := by
    apply (TopCat.toSSetObjEquiv X _).injective
    apply ContinuousMap.ext
    intro v
    rw [singular_coface,native_read,native_read]
    exact (P.radial _ (0 : Fin 1) v).trans (atApex _ _)
  change differential X 0 (geometricCone P.next (atom σ))=atom σ-anchored o (atom σ)
  rw [geometricCone_atom,differential_atom,Fin.sum_univ_two,first_native_face,apex]
  simp [anchored,atom,sub_eq_add_neg]

/-- A nonempty center is supplied by the ordinary zero-dimensional sphere
extension; the empty sphere has its unique continuous map to the target. -/
theorem nonempty_of_extensions {Z : Type*} [TopologicalSpace Z] (fill : DiskExtensions d Z) : Nonempty Z := by
  have no (s : Sphere 0) : False := by
    have eq : s.val=0 := Subsingleton.elim _ _
    have h := mem_sphere_zero_iff_norm.mp s.property
    rw [eq,norm_zero] at h
    norm_num at h
  let f : C(Sphere 0,Z) := ⟨fun s => (no s).elim,continuous_iff_continuousAt.mpr (fun s => (no s).elim)⟩
  obtain ⟨F,_⟩ := fill 0 (Nat.zero_le _) f
  exact ⟨F (origin 0)⟩

/-- The ordinary singular chain groups in positive degree and the augmented
chain group in degree zero satisfy the exact filling statements. -/
theorem fill_reduced_chains (fill : DiskExtensions d X) (pos : 0<d) :
    (∀ c : SingularChain X 0,augment X c=0 → ∃ y,differential X 0 y=c) ∧
    ∀ k,k+2≤d → ∀ c : SingularChain X (k+1),differential X k c=0 → ∃ y,differential X (k+1) y=c := by
  obtain ⟨o⟩ := nonempty_of_extensions fill
  obtain ⟨base,atApex⟩ := conePair_zero fill pos o
  refine ⟨fun c hc => ⟨geometricCone base.next c,?_⟩,?_⟩
  · rw [augmentation_cone base o atApex,hc,zero_smul,sub_zero]
  · intro k bound c hc
    obtain ⟨P⟩ := conePair_of_disks fill o (k+1) bound
    exact ⟨geometricCone P.next c,by simpa only [hc,map_zero,add_zero] using chain_boundary_cone P c⟩

/-- Vanishing in the library's actual integral singular homology, reached
via the existing chain isomorphism on the original singular generators. -/
theorem singularHomology_zero_of_disks (X : TopCat.{0}) (fill : DiskExtensions d X) (k : ℕ) (fee : k+2≤d) :
    IsZero ((TopCat.toSSet.obj X).homology IntObject (k+1)) := by
  let K := complex X
  have cycles := (fill_reduced_chains fill (by omega)).2 k fee
  have exactAt : K.ExactAt (k+1) := by
    apply (K.exactAt_iff' (k+2) (k+1) k (ChainComplex.prev ℕ (k+1)) (ChainComplex.next_nat_succ k)).mpr
    apply (K.sc' (k+2) (k+1) k).moduleCat_exact_iff.mpr
    intro c hc
    change (complex X).d (k+1) k c=0 at hc
    rw [complex_d] at hc
    obtain ⟨B,hB⟩ := cycles c hc
    refine ⟨B,?_⟩
    change (complex X).d (k+2) (k+1) B=c
    rwa [complex_d]
  let toLibrary := (HomologicalComplex.homologyFunctor IntMod _ (k+1)).mapIso (chainIso X)
  exact IsZero.of_iso ((K.exactAt_iff_isZero_homology _).mp exactAt) toLibrary.symm

theorem augmentation_exact (X : TopCat.{u}) (fill : DiskExtensions d X) (pos : 0<d) :
    (differential X 0).range=(augment X).ker := by
  ext c
  constructor
  · rintro ⟨v,rfl⟩
    change (augment X) (differential X 0 v)=0
    refine on_atoms ((augment X).comp (differential X 0)) 0 ?_ v
    intro σ
    change augment X (differential X 0 (atom σ))=0
    rw [differential_atom,Fin.sum_univ_two,map_add,map_zsmul,map_zsmul,augment_atom,augment_atom]
    norm_num
  · intro h
    exact (fill_reduced_chains fill pos).1 c h

theorem transport_extensions {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B)
    (fill : DiskExtensions d A) : DiskExtensions d B := by
  intro m fee f
  let back : C(B,A) := ⟨h.symm,h.symm.continuous⟩
  let forward : C(A,B) := ⟨h,h.continuous⟩
  obtain ⟨F,side⟩ := fill m fee (back.comp f)
  refine ⟨forward.comp F,?_⟩
  intro s
  change h (F (diskPoint s)) = f s
  exact (congrArg h (side s)).trans (h.apply_symm_apply (f s))

/-- The construction respects an arbitrary small presentation of the real
space. Its zero-degree assertion is the augmented chain exactness, and its
positive-degree assertion uses the library singular homology object. -/
theorem presented_reduced_vanishing {A : Type*} [TopologicalSpace A] (P : SmallMaterialTopology.Presentation A)
    (fill : DiskExtensions d A) (pos : 0<d) :
    (differential P.space 0).range=(augment P.space).ker ∧
      ∀ k,k+2≤d → IsZero ((TopCat.toSSet.obj P.space).homology IntObject (k+1)) := by
  let paid := transport_extensions P.homeo fill
  exact ⟨augmentation_exact _ paid pos,fun k hk => singularHomology_zero_of_disks _ paid k hk⟩

end CriticalEmbedding.Coefficients.ColorCarrier.SingularCone

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

open ColorCarrier

variable {f : M → ReferenceAmbient n} (x : M) {J : Type*} [Fintype J]
local notation "Nrm" => normalSpace (I := I₀) f
local notation "Small" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x))
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)

open ColorCarrier.SingularCone SmallMaterialTopology SingularChainComparison SingularSubdivision.Realization

/-- A size-zero presentation of the actual sphere product in the genuine
normal space, using the finite-dimensional ambient vector space. -/
def smallEnergyPresentation (R : OldLine n → ℝ) : Presentation (Small R) :=
  (SmallMaterialTopology.finiteReal (OldLine n → EnergyColumnSpace (Nrm x))).subset {a | ∀ i,‖a i‖=R i}

def largeEnergyPresentation (R : OldLine n → ℝ) : Presentation ((Small R) × Pol) :=
  (smallEnergyPresentation (f := f) x R).product (SmallMaterialTopology.finiteReal Pol)

/-- Both original ambient spaces have zero reduced integral homology
through `n+2`. The equality of image and augmentation kernel handles degree
zero. The chosen finite polynomial family and all physical radii are fixed. -/
theorem original_reduced_ambient_homology (hn : 3≤n) (hiRef : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
    (R : OldLine n → ℝ) (positive : ∀ i,0<R i) :
    let P := (smallEnergyPresentation (f := f) x R).space
    let Q := (largeEnergyPresentation (f := f) (J := J) x R).space
    ((differential P 0).range=(augment P).ker ∧ (differential Q 0).range=(augment Q).ker) ∧
      ∀ m,1≤m → m≤n+2 → IsZero ((TopCat.toSSet.obj P).homology IntObject m) ∧
        IsZero ((TopCat.toSSet.obj Q).homology IntObject m) := by
  intro P Q
  obtain ⟨small,large,_⟩ := original_ambient_extensions (f := f) (J := J) x hn hiRef R positive
  obtain ⟨so,sh⟩ := presented_reduced_vanishing (smallEnergyPresentation (f := f) x R) small (by omega)
  obtain ⟨lo,lh⟩ := presented_reduced_vanishing (largeEnergyPresentation (f := f) (J := J) x R) large (by omega)
  refine ⟨⟨so,lo⟩,?_⟩
  rintro (_|m) pos bound
  · omega
  · exact ⟨sh m (by omega),lh m (by omega)⟩

#print axioms CriticalEmbedding.Coefficients.ColorCarrier.SingularCone.chain_boundary_cone
#print axioms CriticalEmbedding.Coefficients.ColorCarrier.SingularCone.augmentation_cone
#print axioms CriticalEmbedding.Coefficients.ColorCarrier.SingularCone.singularHomology_zero_of_disks
#print axioms original_reduced_ambient_homology
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
