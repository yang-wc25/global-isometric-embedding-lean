import CriticalEmbedding.Coefficients.OrientationTotalPullback

/-! An atlas of actual integral fibers can be constructed from chart
readings on different coordinate spaces by testing their signs against
one marked atlas. The total-space homeomorphism records its action on
primitive classes and commutes with the nontrivial deck transformation. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.IntegralOrientationCover.Atlas

open Set Filter
open scoped Classical Topology

variable {X B I J : Type*} [TopologicalSpace X] [TopologicalSpace B]
  {L : X → Type*} [∀ x,AddCommGroup (L x)]
  {N : B → Type*} [∀ x,AddCommGroup (N x)]
  (S : Atlas (ι := I) L) (μ : B → X) (cm : Continuous μ)
  (h : ∀ x,L (μ x) ≃+ N x) (V : J → Set B) (op : ∀ i, IsOpen (V i))
  (anchor : B → J) (covers : ∀ x,x∈V (anchor x)) (r : ∀ i x,N x ≃+ ℤ)

def readIn (i : I) (j : J) (x : B) : ℤ ≃+ ℤ :=
  (S.read i (μ x)).symm.trans ((h x).trans (r j x))

theorem chart_overlap_from_mark (i : I) (j k : J) (x : B) :
    (readIn S μ h r i j x).symm.trans (readIn S μ h r i k x)=(r j x).symm.trans (r k x) := by
  apply AddEquiv.ext
  intro t
  change r k x (h x ((S.read i (μ x)).symm (S.read i (μ x) ((h x).symm ((r j x).symm t)))))=r k x ((r j x).symm t)
  rw [AddEquiv.symm_apply_apply,AddEquiv.apply_symm_apply]

/-- The charts are the requested original open sets. Only the target
fiber coordinates enter their transition functions. -/
def refined (signs : ∀ (i : I) (j : J) (x : B),μ x∈S.domain i → x∈V j →
  ∀ᶠ y in 𝓝 x,readIn S μ h r i j y=readIn S μ h r i j x) : Atlas (ι := J) N where
  domain := V
  opens := op
  atPoint := anchor
  contains := covers
  read := r
  overlap := by
    intro i j x hx
    let k := S.atPoint (μ x)
    have hk : μ x∈S.domain k := S.contains _
    obtain ⟨U,sub,oU,center⟩ := mem_nhds_iff.mp ((signs k i x hk hx.1).and (signs k j x hk hx.2))
    refine ⟨U,oU,center,?_⟩
    intro y hy _
    exact (chart_overlap_from_mark S μ h r k i j y).symm.trans
      ((congrArg₂ (fun a d : ℤ ≃+ ℤ => a.symm.trans d) (sub hy).1 (sub hy).2).trans
        (chart_overlap_from_mark S μ h r k i j x))

variable (signs : ∀ (i : I) (j : J) (x : B),μ x∈S.domain i → x∈V j →
  ∀ᶠ y in 𝓝 x,readIn S μ h r i j y=readIn S μ h r i j x)

local notation "T" => refined S μ h V op anchor covers r signs

theorem compatible_refined : Compatible (S.pulled μ cm) T h := by
  intro x
  exact ⟨S.atPoint (μ x),anchor x,S.contains _,covers x,signs _ _ x (S.contains _) (covers x)⟩

/-- Projection, the deck involution, and the actual primitive in the
original fiber are preserved by one homeomorphism. -/
theorem realized_refinement :
    ∃ e : PullbackTotal S μ ≃ₜ (T).Total,
      (∀ a,(T).proj (e a)=a.val.1) ∧
      (∀ a,e (pullbackNeg S μ a)=(T).deck (e a)) ∧
      ∀ a,(⟨(T).proj (e a),((T).primitive (e a)).val⟩ : Σ x : B,N x)=
        ⟨a.val.1,h a.val.1 ((S.pulled μ cm).primitive (baseChangeInverse S μ cm a)).val⟩ := by
  let P := pullbackHomeomorph S μ cm
  let E := comparisonHomeomorph (S.pulled μ cm) T h (compatible_refined S μ cm h V op anchor covers r signs)
  refine ⟨P.symm.trans E,fun _ => rfl,?_,?_⟩
  · exact fun a => comparison_deck (S.pulled μ cm) T h (P.symm a)
  · intro a
    exact congrArg (fun v : N a.val.1 => Sigma.mk a.val.1 v) (comparison_sheet (S.pulled μ cm) T h (P.symm a))

end CriticalEmbedding.Coefficients.IntegralOrientationCover.Atlas
