import CriticalEmbedding.SignedPencils.P03.AngularFailureBranchElection

/-! # The closed angular failure cone in the original material pencil

Exact-nullity charts of the canonical Riesz pencil cover its actual
failed normal at every low nullity. High nullities lie in the
exceptional set of the full material evaluation after the measured
compression election. Both parts are covered projectively. -/

noncomputable section
set_option maxHeartbeats 1200000

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set Filter Topology SignedPencilScratch GlobalEmbedding.Upgrade
open scoped ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (P : Submodule ℝ X)
local instance : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ

def materialAngularFailureCone : Set X := {x | ¬ Function.Surjective (intrinsicTerminalSchur W P C x)}

theorem materialAngularFailureCone_eq :
    materialAngularFailureCone W C P =
      schurFailureCone (materialKernelRieszPencil W C) ((materialKernelRieszPencil W C).comp P.subtypeL) := by
  ext x
  exact not_congr (materialKernelRieszPencil_normal W C P x).symm

theorem materialAngularFailureCone_closed : IsClosed (materialAngularFailureCone W C P) := by
  rw [materialAngularFailureCone_eq]
  exact schurFailureCone_closed _ _

theorem materialAngularFailureCone_smul {c : ℝ} (hc : c ≠ 0) (x : X) :
    c • x ∈ materialAngularFailureCone W C P ↔ x ∈ materialAngularFailureCone W C P :=
  not_congr (intrinsicTerminalSchur_smul_onto W P C x hc)

/-- Every low-nullity failed ray meets a genuine normalized smooth branch
of dimension less than t. The returned charts contain only failed points. -/
theorem low_angular_failure_projective_cover (R t : ℕ)
    (hsmall : ∀ r < R, AngularFailureBranchBound W C P r t) :
    ∃ (I : Type) (_ : Countable I) (d : I → ℕ) (U : ∀ i, Set (RealChartSpace (d i)))
      (γ : ∀ i, RealChartSpace (d i) → X),
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (γ i) (U i) ∧ d i<t ∧
        ∀ z ∈ U i, γ i z ∈ materialAngularFailureCone W C P) ∧
      ∀ x ∈ materialAngularFailureCone W C P, x ≠ 0 → finrank ℝ (rightAt W C x)<R →
        ∃ i z, z ∈ U i ∧ ∃ c : ℝ, c ≠ 0 ∧ c • x=γ i z := by
  classical
  let e := (finBasis ℝ X).equivFun.toContinuousLinearEquiv
  let A := materialKernelRieszPencil W C
  let B := A.comp e.symm.toContinuousLinearMap
  let D := A.comp P.subtypeL
  let Ix := Fin (finrank ℝ X) × Fin R
  choose I hI b hb using fun k : Ix => schurFailureCone_normalized_branches B D k.1 k.2.val
  letI (k : Ix) : Countable (I k) := hI k
  let Id := (k : Ix) × {i : I k // (b k i).domain.Nonempty}
  let b' := fun i : Id => b i.1 i.2.val
  let γ := fun i : Id => e.symm ∘ (b' i).map
  have hc (i : Id) (z) (hz : z ∈ (b' i).domain) :
      (b' i).map z i.1.1=1 ∧ finrank ℝ (rightAt W C (γ i z))=i.1.2.val ∧
        γ i z ∈ materialAngularFailureCone W C P := by
    have h : (b' i).map z ∈ ⋃ a, (b i.1 a).image := mem_iUnion.mpr ⟨i.2.val,mem_image_of_mem _ hz⟩
    rw [← hb i.1] at h
    refine ⟨h.1,?_,?_⟩
    · rw [← materialKernelRieszPencil_ker W C]
      exact h.2.1
    · rw [materialAngularFailureCone_eq]
      exact h.2.2
  have hana (i : Id) (z) (hz : z ∈ (b' i).domain) : AnalyticAt ℝ (γ i) z :=
    (e.symm.analyticAt _).comp ((b' i).analytic z hz)
  have hs (i : Id) : ContDiffOn ℝ ∞ (γ i) (b' i).domain := fun z h => (hana i z h).contDiffAt.contDiffWithinAt
  refine ⟨Id,inferInstance,fun i => (b' i).dim,fun i => (b' i).domain,γ,?_,?_⟩
  · intro i
    let ell := (ContinuousLinearMap.proj i.1.1 : RealChartSpace _ →L[ℝ] ℝ).comp e.toContinuousLinearMap
    refine ⟨(b' i).isOpen_domain,hs i,hsmall _ i.1.2.isLt _ _ _ ell (b' i).isOpen_domain
      i.2.property (hs i) ?_ ?_ (fun z h => (hc i z h).2.1) (fun z h => (hc i z h).2.2),fun z h => (hc i z h).2.2⟩
    · intro z hz
      change Function.Injective (fderiv ℝ (e.symm ∘ (b' i).map) z)
      rw [fderiv_comp z e.symm.differentiableAt ((b' i).analytic z hz).differentiableAt,e.symm.hasFDerivAt.fderiv]
      exact e.symm.injective.comp ((b' i).immersive z hz)
    · intro z hz
      change e (e.symm ((b' i).map z)) i.1.1 = 1
      rw [e.apply_symm_apply]
      exact (hc i z hz).1
  · intro x hx hne hlow
    have hn : e x ≠ 0 := fun h => hne (e.injective (h.trans e.map_zero.symm))
    obtain ⟨i,hi⟩ : ∃ i, e x i ≠ 0 := by by_contra! h; exact hn (funext h)
    let c := (e x i)⁻¹
    have hc' : c ≠ 0 := inv_ne_zero hi
    let k : Ix := (i,⟨finrank ℝ (rightAt W C x),hlow⟩)
    have hker : (A (c • x)).ker = (A x).ker := by
      rw [map_smul]; ext y; simp [LinearMap.mem_ker,hc']
    have hnorm : e (c • x) i=1 := by simp [c,hi,map_smul,Pi.smul_apply,smul_eq_mul]
    have hbad := (materialAngularFailureCone_smul W C P hc' x).mpr hx
    rw [materialAngularFailureCone_eq] at hbad
    have hmem : e (c • x) ∈ {v | v k.1=1 ∧ finrank ℝ (B v).ker=k.2.val ∧ v ∈ schurFailureCone B D} := by
      refine ⟨hnorm,?_,?_⟩
      · change finrank ℝ (A (e.symm (e (c • x)))).ker = _
        rw [e.symm_apply_apply,hker,materialKernelRieszPencil_ker]
      · change ¬ Function.Surjective ((rankQNormalBlock (A (e.symm (e (c • x))))).comp D)
        have hcong : ∀ y : X, y = c • x → ¬ Function.Surjective ((rankQNormalBlock (A y)).comp D) := by
          rintro _ rfl; exact hbad
        exact hcong _ (e.symm_apply_apply _)
    rw [hb k] at hmem
    obtain ⟨a,z,hz,heq⟩ := mem_iUnion.mp hmem
    exact ⟨⟨k,a,z,hz⟩,z,hz,c,hc',(e.symm_apply_apply _).symm.trans (congrArg e.symm heq.symm)⟩

/-- Combine the measured high-nullity exclusion with the two actual
projective covers. The resulting cone is closed by the unrestricted
normal criterion, independently of this decomposition by nullity. -/
theorem materialAngularFailure_projective_cover
    (hW : finrank ℝ W=2*finrank ℝ X-1)
    (hsym : ∀ v : W, ∀ x y : X, (v : LinearMap.BilinForm ℝ X) x y=(v : LinearMap.BilinForm ℝ X) y x)
    (J R t : ℕ) (hJ : J < t)
    (hsingle : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J)
    (hdouble : ∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J)
    (hhigh : ∀ u : X, u ≠ 0 → Function.Surjective (W.subtype.flip u) → finrank ℝ (rightAt W C u)<R)
    (hsmall : ∀ r < R, AngularFailureBranchBound W C P r t) :
    ∃ (I : Type) (_ : Countable I) (d : I → ℕ) (U : ∀ i, Set (RealChartSpace (d i)))
      (γ : ∀ i, RealChartSpace (d i) → X),
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (γ i) (U i) ∧ d i<t) ∧
      ∀ x ∈ materialAngularFailureCone W C P, x ≠ 0 →
        ∃ i z, z ∈ U i ∧ ∃ c : ℝ, c ≠ 0 ∧ c • x=γ i z := by
  classical
  obtain ⟨I,hI,m,U,γ,hγ,hcov⟩ := low_angular_failure_projective_cover W C P R t hsmall
  obtain ⟨L,hL,n,V,β,hβ,hfull⟩ := fullStressEvaluation_failure_projective_cover W hW hsym J hsingle hdouble
  letI : Countable I := hI
  letI : Countable L := hL
  let d : I ⊕ L → ℕ := Sum.elim m n
  let dom : (i : I ⊕ L) → Set (RealChartSpace (d i)) | .inl i => U i | .inr l => V l
  let f : (i : I ⊕ L) → RealChartSpace (d i) → X | .inl i => γ i | .inr l => β l
  refine ⟨I ⊕ L,inferInstance,d,dom,f,?_,?_⟩
  · rintro (i|l)
    · exact ⟨(hγ i).1,(hγ i).2.1,(hγ i).2.2.1⟩
    · exact ⟨(hβ l).1,(hβ l).2.1,(hβ l).2.2.trans_lt hJ⟩
  · intro x hx hne
    by_cases hs : Function.Surjective (W.subtype.flip x)
    · obtain ⟨i,z,hz,c,hc,he⟩ := hcov x hx hne (hhigh x hne hs)
      exact ⟨.inl i,z,hz,c,hc,he⟩
    · obtain ⟨l,z,hz,c,hc,he⟩ := hfull x hne hs
      exact ⟨.inr l,z,hz,c,hc,he⟩

end CriticalEmbedding.SignedPencils.P03
