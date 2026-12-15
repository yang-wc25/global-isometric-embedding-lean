import CriticalEmbedding.Feedback.FreshCenterGraph
import CriticalEmbedding.Endpoint.NativeUniformKernelPrices

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.NewBatch06
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n m : ℕ}
local notation "X₀" => CriticalEmbedding.E n
local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "I₀" => Fin n
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ

section Shifted
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]

theorem fresh_bank_iterate {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A → E₁) {x : A}
    (h : ContDiffAt ℝ ∞ f x) (i q : ℕ) :
    ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ q f) x‖ ≤ ‖iteratedFDeriv ℝ (q+i) f x‖ := by
  induction i generalizing q with
  | zero => simp only [norm_iteratedFDeriv_zero,Nat.add_zero,le_refl]
  | succ i ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q+1) => A) E₁
    have eq : fderiv ℝ (iteratedFDeriv ℝ q f) =
        L.toContinuousLinearEquiv.toContinuousLinearMap ∘ iteratedFDeriv ℝ (q+1) f :=
      fderiv_iteratedFDeriv
    let A₀ : (A [×(q+1)]→L[ℝ] E₁) →L[ℝ] A →L[ℝ] A [×q]→L[ℝ] E₁ :=
      L.toContinuousLinearEquiv.toContinuousLinearMap
    have dim : ‖A₀‖ ≤ 1 := by
      apply A₀.opNorm_le_bound zero_le_one
      intro t
      change ‖L t‖ ≤ _
      rw [L.norm_map,one_mul]
    rw [←norm_iteratedFDeriv_fderiv,eq]
    change ‖iteratedFDeriv ℝ i (A₀ ∘ iteratedFDeriv ℝ (q+1) f) x‖ ≤ _
    rw [A₀.iteratedFDeriv_comp_left (h.iteratedFDeriv_right (i:=q+1) (m:=∞) (by simp)) (by simp)]
    apply (A₀.norm_compContinuousMultilinearMap_le _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) dim).trans
    rw [show q+i.succ=q+1+i by omega]
    exact ih _

/-- An array of q+2 physical derivatives costs only q+1 buffer
powers because the first derivative of the graph projection is already
paid at scale b. Includes derivatives in the moving central point. -/
theorem fresh_bank_carrier (P : X₀ → E₁) (b : Pos₀) (O K : Set X₀)
    (op : IsOpen O) (inside : K ⊆ O) (sP : ContDiffOn ℝ ∞ P O)
    {s : ℕ} {A : ℝ} (paid : WeightedJetBound (m+s) b K (fderiv ℝ P) A)
    (j : Fin s) :
    let col := fun z => (b:ℝ)^(j.val+1) • iteratedFDeriv ℝ (j.val+2) P z
    ContDiffOn ℝ ∞ col O ∧ WeightedJetBound m b K col A := by
  intro col
  have reg : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ (j.val+2) P) O :=
    fun z hz => ((sP.contDiffAt (op.mem_nhds hz)).iteratedFDeriv_right (by simp)).contDiffWithinAt
  refine ⟨reg.const_smul _,paid.1,?_⟩
  intro l hl z hz
  have on := op.mem_nhds (inside hz)
  unfold col
  rw [iteratedFDeriv_const_smul_apply' ((reg.contDiffAt on).of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (pow_pos b.property _),←mul_assoc,←pow_add]
  apply (mul_le_mul_of_nonneg_left
    (fresh_bank_iterate P (sP.contDiffAt on) l (j.val+2)) (pow_nonneg b.property.le _)).trans
  rw [show j.val+2+l=l+(j.val+1)+1 by omega,←norm_iteratedFDeriv_fderiv]
  exact paid.2 _ (Nat.add_le_add hl (Nat.succ_le_of_lt j.isLt)) z hz

/-- The direction has offset one, the connection offset zero.
The latter keeps its spare buffer power, including grade zero. -/
theorem fresh_bank_lower (P : X₀ → E₁) (b : Pos₀) (small : (b:ℝ) ≤ 1) (O K : Set X₀)
    (op : IsOpen O) (inside : K ⊆ O) (sP : ContDiffOn ℝ ∞ P O)
    {s : ℕ} {A : ℝ} (paid : WeightedJetBound (m+s) b K P A)
    (j : Fin s) (q : ℕ) (hq : q ≤ 1) :
    let col := fun z => (b:ℝ)^(j.val+1) • iteratedFDeriv ℝ (j.val+q) P z
    ContDiffOn ℝ ∞ col O ∧ WeightedJetBound m b K col A := by
  intro col
  have reg : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ (j.val+q) P) O :=
    fun z hz => ((sP.contDiffAt (op.mem_nhds hz)).iteratedFDeriv_right (by simp)).contDiffWithinAt
  refine ⟨reg.const_smul _,paid.1,?_⟩
  intro l hl z hz
  have on := op.mem_nhds (inside hz)
  unfold col
  rw [iteratedFDeriv_const_smul_apply' ((reg.contDiffAt on).of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (pow_pos b.property _),←mul_assoc,←pow_add]
  apply (mul_le_mul (pow_le_pow_of_le_one b.property.le small
    (show j.val+q+l ≤ l+(j.val+1) by omega))
    (fresh_bank_iterate P (sP.contDiffAt on) l (j.val+q))
    (norm_nonneg _) (pow_nonneg b.property.le _)).trans
  exact paid.2 _ (by omega) z hz

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {O K : Set U} {w : Pos₀} {A B : ℝ}

private theorem fresh_bank_linear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : U → E₁} (op : IsOpen O) (live : K ⊆ O) (L : E₁ →L[ℝ] V)
    (le : ∀ v, ‖L v‖ ≤ ‖v‖) (paid : JetBudget m w O K F A) :
    JetBudget m w O K (L ∘ F) A := by
  have nl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v => by simpa only [one_mul] using le v
  refine ⟨L.contDiff.comp_contDiffOn paid.1,paid.2.1,?_⟩
  intro k hk z hz
  rw [L.iteratedFDeriv_comp_left (paid.1.contDiffAt (op.mem_nhds (live hz))) (by exact_mod_cast hk)]
  refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg w.property.le _)).trans (paid.2.2 k hk z hz)
  exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_of_le_one_left (norm_nonneg _) nl)

private theorem fresh_bank_evaluate (op : IsOpen O) (live : K ⊆ O)
    (l : ℕ) (H : U → X₀ [×l]→L[ℝ] E₁) (u : Fin l → U → X₀)
    (paid : JetBudget m w O K H A) (price : ∀ i, JetBudget m w O K (u i) B) :
    JetBudget m w O K (fun z => H z (fun i => u i z)) (((2:ℝ)^m*B)^l*A) := by
  induction l generalizing A with
  | zero =>
    let L := continuousMultilinearCurryFin0 ℝ X₀ E₁
    have pay := fresh_bank_linear op live L.toContinuousLinearEquiv.toContinuousLinearMap
      (fun h => (L.norm_map h).le) paid
    rw [pow_zero,one_mul]
    have eq : (fun z => H z (fun i => u i z)) =
        L.toContinuousLinearEquiv.toContinuousLinearMap ∘ H := by
      funext z
      have uniq : (fun i => u i z) = (0 : Fin 0 → X₀) := Subsingleton.elim _ _
      rw [uniq]
      rfl
    rw [eq]
    exact pay
  | succ l ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (l+1) => X₀) E₁
    let F := fun z => L (H z) (u 0 z)
    have pay : JetBudget m w O K F ((2:ℝ)^m*A*B) :=
      JetBudget.bilinear op live L.toContinuousLinearEquiv.toContinuousLinearMap
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
          change ‖L h‖ ≤ _
          rw [L.norm_map,one_mul]) paid (price 0)
    have eq : (fun z => H z (fun i => u i z)) =
        fun z => F z (fun i => Fin.tail u i z) := by
      funext z
      unfold F L
      rw [continuousMultilinearCurryLeftEquiv_apply]
      congr 1
      exact (Fin.cons_self_tail (fun i => u i z)).symm
    rw [eq]
    refine (ih F (Fin.tail u) pay (fun i => price i.succ)).le ?_
    exact le_of_eq (by rw [pow_succ]; ring)

/-- The coframe acts on every argument of the derivative tensor; the
chosen address, original pivot vector and phase stay frozen during that
derivative. They may then move together under the outer derivatives. -/
theorem fresh_bank_coframe (P : X₀ → E₁) (Ω : Set X₀) (opΩ : IsOpen Ω)
    (reg : ContDiffOn ℝ ∞ P Ω) (L : E₁ →L[ℝ] ℂ) (W : X₀ ≃L[ℝ] X₀)
    (x : X₀) (hx : x ∈ Ω) (b : ℝ) (j d : ℕ) (word : Fin d → I₀) :
    (b:ℂ)^(j+1) * iteratedFDeriv ℝ d (fun y => L (P (W.symm y))) (W x)
        (fun r => e₀ (word r)) =
      L ((b^(j+1) • iteratedFDeriv ℝ d P x) (fun r => W.symm (e₀ (word r)))) := by
  let R := W.symm.toContinuousLinearMap
  have inside : R (W x) ∈ Ω := by simpa [R] using hx
  have openR := opΩ.preimage R.continuous
  have smooth : ContDiffOn ℝ ∞ (P ∘ R) (R ⁻¹' Ω) :=
    reg.comp R.contDiff.contDiffOn (fun _ h => h)
  have pull := R.iteratedFDerivWithin_comp_right reg opΩ.uniqueDiffOn openR.uniqueDiffOn
    inside (by simp : (d:ℕ∞ω) ≤ ∞)
  rw [iteratedFDerivWithin_of_isOpen d openR inside,
    iteratedFDerivWithin_of_isOpen d opΩ inside] at pull
  change (b:ℂ)^(j+1) * iteratedFDeriv ℝ d (L ∘ P ∘ R) (W x)
    (fun r => e₀ (word r)) = _
  rw [L.iteratedFDeriv_comp_left (smooth.contDiffAt (openR.mem_nhds inside)) (by simp),pull,
    show R (W x)=x from W.symm_apply_apply x,
    ContinuousMultilinearMap.smul_apply,map_smul,Complex.real_smul, Complex.ofReal_pow]
  rfl

/-- The exact table in inverse coordinates. The direction word, pivot
reader and coframe are free to vary after the derivative at the fixed
address. Their costs are independent of the observation width. -/
theorem fresh_bank_read (P : X₀ → E₁) (Ω : Set X₀) (opΩ : IsOpen Ω)
    (reg : ContDiffOn ℝ ∞ P Ω) (op : IsOpen O) (live : K ⊆ O)
    (center : U →L[ℝ] X₀) (nc : ‖center‖ ≤ 1) (inΩ : MapsTo center O Ω)
    (L : U → E₁ →L[ℝ] ℂ) (W : U → X₀ ≃L[ℝ] X₀)
    (j d : ℕ) (word : Fin d → I₀) (C : ℝ)
    (pin : JetBudget m w O K L B)
    (frame : JetBudget m w O K (fun z => (W z).symm.toContinuousLinearMap) C)
    (charged : let F := fun x => (w:ℝ)^(j+1) • iteratedFDeriv ℝ d P x
       ContDiffOn ℝ ∞ F Ω ∧ WeightedJetBound m w (center '' K) F A) :
    JetBudget m w O K (fun z => ((w:ℝ):ℂ)^(j+1) *
      iteratedFDeriv ℝ d (fun y => L z (P ((W z).symm y))) (W z (center z))
        (fun r => e₀ (word r))) ((2:ℝ)^m * B * (((2:ℝ)^m*C)^d*A)) := by
  let F := fun x => (w:ℝ)^(j+1) • iteratedFDeriv ℝ d P x
  have sub : center '' K ⊆ Ω := by
    rintro _ ⟨z,hz,rfl⟩
    exact inΩ (live hz)
  have pull : JetBudget m w O K (F ∘ center) A :=
    ⟨(charged.1.comp center.contDiff.contDiffOn inΩ).of_le (by simp),
      weighted_jet_precompose_contraction center nc F opΩ charged.1 sub
        (fun _ h => mem_image_of_mem _ h) w m charged.2⟩
  let u := fun r z => (W z).symm (e₀ (word r))
  have up (r) : JetBudget m w O K (u r) C := by
    let ev := ContinuousLinearMap.apply ℝ X₀ (e₀ (word r))
    refine fresh_bank_linear op live ev ?_ frame
    intro G
    exact (G.le_opNorm _).trans (by rw [(e₀).orthonormal.1,mul_one])
  have budget := fresh_bank_evaluate op live d (F ∘ center) u pull up
  have total := JetBudget.bilinear op live (ContinuousLinearMap.id ℝ (E₁ →L[ℝ] ℂ))
    ContinuousLinearMap.norm_id_le pin budget
  let left := fun z => ((w:ℝ):ℂ)^(j+1) *
      iteratedFDeriv ℝ d (fun y => L z (P ((W z).symm y))) (W z (center z))
        (fun r => e₀ (word r))
  let raw := fun z => L z (F (center z) (fun r => u r z))
  have eq : EqOn left raw O := fun z hz => fresh_bank_coframe P Ω opΩ reg (L z) (W z)
    (center z) (inΩ hz) w j d word
  refine ⟨total.1.congr eq,total.2.1,?_⟩
  intro l hl z hz
  change _ * ‖iteratedFDeriv ℝ l left z‖ ≤ _
  rw [((eq.eventuallyEq_of_mem (op.mem_nhds (live hz))).iteratedFDeriv ℝ l).eq_of_nhds]
  exact total.2.2 l hl z hz
end Shifted

section Native
open Manifold IsManifold
variable {k s : ℕ} {S M κ U : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
  {σ : ℝ} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {o : CriticalEmbedding.E n}

local notation "MatR" => I₀ → I₀ → ℝ
local notation "Tag₀" => Unit ⊕ (Unit ⊕ I₀)
local notation "Pi₀" => S →L[ℝ] S
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)

def freshBankEntry (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (ξ : StrongDual ℝ X₀)
    (i : Fin n) : S →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X₀ (e₀ i)))

def freshBankRead (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (ξ : StrongDual ℝ X₀)
    (A : MatR) (i : Fin n) (angle : Option I₀) : S →L[ℝ] ℂ :=
  match angle with
  | none => Complex.I • freshBankEntry j ξ i
  | some l => ∑ t, (A l t:ℂ) • freshBankEntry j (InnerProductSpace.toDual ℝ X₀ (e₀ t)) i

def freshBankSlot (angle : Option I₀) : Tag₀ :=
  match angle with
  | none => .inl ()
  | some l => .inr (.inr l)

def freshBankOrder (angle : Option I₀) : ℕ :=
  match angle with
  | none => 2
  | some _ => 1

variable (N : NormalMeanChart S k F e σ)
    (c : KernelAtlasChart N.row (N.row o).ker o) (basis : Module.Basis κ ℝ (N.row o).ker)

/-- Both symbol families are tested on the *same* projection field.
The address contributes the covector, inverse coframe and the moving
kernel vector. The carrier (order two) and transformed direction (order
one) are not independent choices of stresses. -/
theorem fresh_bank_original (G : X₀ → Y₀) (z y : X₀) (ξ : StrongDual ℝ X₀)
    (A : MatR) (a : κ) (i : Fin n) (angle : Option I₀) :
    nativeGraphRawMatrix N c basis G ((z,ξ),A) (freshBankSlot angle) y a i =
    freshBankRead N.stress ξ A i angle ((graphMaterialProjection N y) (c.inclusion z (basis a))) := by
  cases angle with
  | none =>
    change Complex.I * (physicalKernelSymbol N.stress (nativeGraphRows N c basis z) ξ y a i) =
      Complex.I * ((freshBankEntry N.stress ξ i) _)
    rfl
  | some l =>
    change (∑ t,(A l t:ℂ)*physicalKernelSymbol N.stress (nativeGraphRows N c basis z)
      (InnerProductSpace.toDual ℝ X₀ (e₀ t)) y a i) = _
    simp only [freshBankRead,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rfl

theorem fresh_bank_symbols (G : X₀ → Y₀) (w : Pos₀) (w₁ : (w:ℝ) ≤ 1)
    (O K : Set U) (op : IsOpen O) (live : K ⊆ O)
    (center : U →L[ℝ] X₀) (nc : ‖center‖ ≤ 1) (domain : MapsTo center O N.domain)
    (ξ : U → StrongDual ℝ X₀) (A : U → MatR) (W : U → X₀ ≃L[ℝ] X₀)
    (a : κ) (i : Fin n) (angle : Option I₀) (j : Fin s)
    (word : Fin (j.val+freshBankOrder angle) → I₀)
    (C B P R : ℝ)
    (frame : JetBudget m w O K (fun z => (W z).symm.toContinuousLinearMap) C)
    (input : JetBudget m w O K (fun z => c.inclusion (center z) (basis a)) B)
    (head : JetBudget m w O K (fun z => freshBankRead N.stress (ξ z) (A z) i angle) R)
    (base : WeightedJetBound (m+s) w (center '' K) (graphMaterialProjection N) P)
    (slope : WeightedJetBound (m+s) w (center '' K) (fderiv ℝ (graphMaterialProjection N)) P) :
    let r := j.val+freshBankOrder angle
    JetBudget m w O K (fun z => ((w:ℝ):ℂ)^(j.val+1) *
      iteratedFDeriv ℝ r (fun y => nativeGraphRawMatrix N c basis G ((center z,ξ z),A z)
        (freshBankSlot angle) ((W z).symm y) a i) (W z (center z)) (fun l => e₀ (word l)))
      ((2:ℝ)^m * ((2:ℝ)^m*R*B) * (((2:ℝ)^m*C)^r*P)) := by
  intro r
  have inside : center '' K ⊆ N.domain := by
    rintro _ ⟨z,hz,rfl⟩
    exact domain (live hz)
  let proj := graphMaterialProjection N
  have reg : ContDiffOn ℝ ∞ proj N.domain := nativeKernelProjector_smooth N
  have charged :
      let F' := fun x => (w:ℝ)^(j.val+1) • iteratedFDeriv ℝ r proj x
      ContDiffOn ℝ ∞ F' N.domain ∧ WeightedJetBound m w (center '' K) F' P := by
    cases angle with
    | none => exact fresh_bank_carrier proj w _ _ N.openDomain inside reg slope j
    | some l => exact fresh_bank_lower proj w w₁ _ _ N.openDomain inside reg base j 1 le_rfl
  let γ := fun z => c.inclusion (center z) (basis a)
  let J := fun z => freshBankRead N.stress (ξ z) (A z) i angle
  let L := fun z => (J z).comp (ContinuousLinearMap.apply ℝ S (γ z))
  have fee : JetBudget m w O K L ((2:ℝ)^m*R*B) := by
    have gc : JetBudget m w O K (fun z => (ContinuousLinearMap.apply ℝ S (γ z) :
        (S →L[ℝ] S) →L[ℝ] S)) B := by
      refine fresh_bank_linear (V:=((S →L[ℝ] S) →L[ℝ] S)) op live (ContinuousLinearMap.apply ℝ S) ?_ input
      intro v
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      exact fun L => (L.le_opNorm _).trans_eq (mul_comm _ _)
    exact JetBudget.bilinear op live (ContinuousLinearMap.compL ℝ (Pi₀) S ℂ)
      (ContinuousLinearMap.norm_compL_le _ _ _ _) head gc
  have identity : (fun z => ((w:ℝ):ℂ)^(j.val+1) *
      iteratedFDeriv ℝ r (fun y => nativeGraphRawMatrix N c basis G ((center z,ξ z),A z)
        (freshBankSlot angle) ((W z).symm y) a i) (W z (center z)) (fun l => e₀ (word l))) =
        fun z => ((w:ℝ):ℂ)^(j.val+1) * iteratedFDeriv ℝ r
          (fun y => L z (proj ((W z).symm y))) (W z (center z)) (fun l => e₀ (word l)) := by
    funext z
    have fix : (fun y => nativeGraphRawMatrix N c basis G ((center z,ξ z),A z)
        (freshBankSlot angle) ((W z).symm y) a i) =
          (fun y => L z (proj ((W z).symm y))) := by
      funext y
      exact fresh_bank_original N c basis G (center z) ((W z).symm y) (ξ z) (A z) a i angle
    rw [fix]
  rw [identity]
  exact fresh_bank_read proj _ N.openDomain reg op live center nc domain L W j.val r
    word C fee frame charged

/-- The original connection charge retains the spare b. No derivative of
a freshly selected centre frame is inserted in the physical derivative. -/
theorem fresh_bank_connection (G : X₀ → Y₀) (w : Pos₀) (w₁ : (w:ℝ) ≤ 1)
    (O K : Set U) (op : IsOpen O) (live : K ⊆ O)
    (center : U →L[ℝ] X₀) (nc : ‖center‖ ≤ 1) (domain : MapsTo center O N.domain)
    (ξ : U → StrongDual ℝ X₀) (A : U → MatR) (W : U → X₀ ≃L[ℝ] X₀)
    (a : κ) (i : Fin n) (j : Fin s) (word : Fin (j.val+0) → I₀)
    (C B P R : ℝ)
    (frame : JetBudget m w O K (fun z => (W z).symm.toContinuousLinearMap) C)
    (input : JetBudget m w O K (fun z => c.inclusion (center z) (basis a)) B)
    (base : WeightedJetBound (m+s) w (center '' K) (graphMaterialProjection N) P)
    (stress : ForcingJet (m+s) w N.domain (center '' K)
      (homogeneousStress N.stress G (fun _ => e₀ i)) R) :
    JetBudget m w O K (fun z => ((w:ℝ):ℂ)^(j.val+1) *
      iteratedFDeriv ℝ (j.val+0) (fun y => nativeGraphRawMatrix N c basis G ((center z,ξ z),A z)
        (.inr (.inl ())) ((W z).symm y) a i) (W z (center z)) (fun l => e₀ (word l)))
      ((2:ℝ)^m * B * (((2:ℝ)^m*C)^(j.val+0)*((2:ℝ)^(m+s)*R*P))) := by
  have inside : center '' K ⊆ N.domain := by
    rintro _ ⟨z,hz,rfl⟩
    exact domain (live hz)
  let γ := fun z => c.inclusion (center z) (basis a)
  let L : S →L[ℝ] (StrongDual ℝ S →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ (StrongDual ℝ S) ℝ ℂ Complex.ofRealCLM).comp
      (ContinuousLinearMap.apply ℝ ℝ)
  have fee : JetBudget m w O K (L ∘ γ) B := by
    refine fresh_bank_linear (V:=(StrongDual ℝ S →L[ℝ] ℂ)) op live L ?_ input
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro q
    change ‖(q v:ℂ)‖ ≤ _
    rw [Complex.norm_real,mul_comm]
    exact q.le_opNorm _
  let row := fun x => (homogeneousStress N.stress G (fun _ => e₀ i) x).comp
    (graphMaterialProjection N x)
  have smooth : ContDiffOn ℝ ∞ (graphMaterialProjection N) N.domain := nativeKernelProjector_smooth N
  have pin : ForcingJet (m+s) w N.domain (center '' K) (graphMaterialProjection N) P :=
    ⟨smooth,smooth.of_le (by simp),base⟩
  have net : ForcingJet (m+s) w N.domain (center '' K) row ((2:ℝ)^(m+s)*R*P) :=
    ForcingJet.bilinear N.openDomain inside (ContinuousLinearMap.compL ℝ S S ℝ)
      (ContinuousLinearMap.norm_compL_le _ _ _ _) stress pin
  exact fresh_bank_read row _ N.openDomain net.smooth op live center nc domain (L ∘ γ) W
    j.val (j.val+0) word C fee frame
    (fresh_bank_lower row w w₁ _ _ N.openDomain inside net.smooth net.budget.2 j 0 zero_le_one)

end Native
#print axioms fresh_bank_symbols
#print axioms fresh_bank_connection
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
