import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedPulseBudget
import CriticalEmbedding.SignedPencils.P04.RegisteredFundedHeldWaves
import CriticalEmbedding.SignedPencils.P04.RegisteredPulseRange

/-! # A common derivative tolerance for all funded primitive waves

The measured first and every master first are differentiated in the
registered basis. The slow observer includes the earlier pulse, the
active site cutoffs and the complete measured-square Hessians. A single
pair of compact prices serves all primitive stresses and output rows.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Set Filter Topology GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Incidence CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {I J : Type*} [Fintype I] [Fintype J]
local notation "Idx" => Fin (Nat.choose (n+1) 2)
local notation "Cov" => StrongDual ℝ (Eu n)

/-- Contraction of a scaled covector square with the actual ordered
primitive stress entries, including both off-diagonal contributions. -/
def registeredWeightedPrimitiveSquare (b : Basis (Fin n) ℝ (Eu n)) (h : Idx) (g : ℝ) (ξ : Cov) : ℝ :=
  registeredPrimitiveMatrixRead (Pi.single h 1) (fun i j => g*(ξ (b i)*ξ (b j)))

private theorem weighted_square_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (b : Basis (Fin n) ℝ (Eu n)) (h : Idx) («D» : Set Z) (g : Z → ℝ) (ξ : Z → Cov)
    (hg : ContDiffOn ℝ ∞ g «D») (hξ : ContDiffOn ℝ ∞ ξ «D») :
    ContDiffOn ℝ ∞ (fun z => registeredWeightedPrimitiveSquare b h (g z) (ξ z)) «D» := by
  change ContDiffOn ℝ ∞ (fun z => ∑ i, ∑ j, g z * (ξ z (b i) * ξ z (b j)) *
    materialStressEntries n (Pi.single h 1) i j) «D»
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact (hg.mul ((hξ.clm_apply (contDiffOn_const (c:=b i))).mul
    (hξ.clm_apply (contDiffOn_const (c:=b j))))).mul contDiffOn_const

theorem registered_funded_wave_compact_budget (b : Basis (Fin n) ℝ (Eu n)) (K U : Set (Eu n))
    (compact : IsCompact K) (inside : K⊆U) (op : IsOpen U)
    (measured : I → Eu n → ℝ) (φ weight : I → J → Eu n → ℝ) (pulse : Eu n → ℝ)
    (diag : I → Eu n → Real.Angle → ℝ)
    (hg : ∀ i, ContDiffOn ℝ ∞ (measured i) U)
    (hφ : ∀ i j, ContDiffOn ℝ ∞ (φ i j) U)
    (hw : ∀ i j, ContDiffOn ℝ ∞ (weight i j) U) (hp : ContDiffOn ℝ ∞ pulse U)
    (ht : ∀ i, ContDiffOn ℝ ∞ (fun a : Eu n × ℝ => diag i a.1 (a.2 : Real.Angle)) (U ×ˢ univ)) :
    let old := fun i h r x => registeredWeightedPrimitiveSquare b h (diag i x ((pulse x/r : ℝ) : Real.Angle)) (fderiv ℝ (measured i) x)
    let amp := fun i h j x => registeredWeightedPrimitiveSquare b h (weight i j x) (fderiv ℝ (φ i j) x)
    ∃ C₀ C₁ : ℝ, 0<C₀ ∧ 0<C₁ ∧ ∀ η : ℝ, 0<η → ∃ reserve : ℝ, 0<reserve ∧
    ∀ (r s : ℝ), 0<r → 0<s → s<reserve → s/r<reserve →
    ∀ (c y : Eu n), c+s • y∈K → ∀ (i : I) (h : Idx),
      let p := fun t => c+s • t
      let x := p y
      let W := registeredHeldWaveBlock (old i h r) (amp i h)
      let jet := (W x).comp (registeredHeldWaveAngularJet (φ i) x s)
      let row := fun t => old i h r (p t) + ∑ j, amp i h j (p t)*(-Real.cos (φ i j (p t)/s))
      DifferentiableAt ℝ row y ∧ ‖fderiv ℝ row y-jet‖≤s*C₀+(s/r)*C₁ ∧ s*C₀+(s/r)*C₁<η := by
  intro old amp
  let O := U ×ˢ (univ : Set ℝ)
  let proj (j : Option J) : (Option J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let d := fun (k : I × Idx) x θ => registeredWeightedPrimitiveSquare b k.2 (diag k.1 x θ) (fderiv ℝ (measured k.1) x)
  let block := fun (k : I × Idx) x θ => d k x θ • proj none + ∑ j, amp k.1 k.2 j x • proj (some j)
  have hme i : ContDiffOn ℝ ∞ (fderiv ℝ (measured i)) U := (hg i).fderiv_of_isOpen op (by simp)
  have hγ i j : ContDiffOn ℝ ∞ (fderiv ℝ (φ i j)) U := (hφ i j).fderiv_of_isOpen op (by simp)
  have hAmp i h j : ContDiffOn ℝ ∞ (amp i h j) U :=
    weighted_square_smooth b h U _ _ (hw i j) (hγ i j)
  have hfst : MapsTo (Prod.fst : Eu n × ℝ → Eu n) O U := fun _ h => h.1
  have hd k : ContDiffOn ℝ ∞ (fun z : Eu n × ℝ => d k z.1 (z.2 : Real.Angle)) O :=
    weighted_square_smooth b k.2 O _ _ (ht k.1) ((hme k.1).comp contDiff_fst.contDiffOn hfst)
  have hblock k : ContDiffOn ℝ ∞ (fun z : Eu n × ℝ => block k z.1 (z.2 : Real.Angle)) O :=
    ((hd k).smul (contDiffOn_const (c:=proj none))).add (ContDiffOn.sum fun j _ =>
      ((hAmp k.1 k.2 j).comp contDiff_fst.contDiffOn hfst).smul (contDiffOn_const (c:=proj (some j))))
  obtain ⟨C₀,C₁,h₀,h₁,buy⟩ := registered_earlier_pulse_scale_budget block pulse K U compact inside op hblock hp
  refine ⟨C₀,C₁,h₀,h₁,?_⟩
  intro η hη
  obtain ⟨res,hr,good⟩ := buy η hη
  refine ⟨res,hr,?_⟩
  intro r s hpos hs narrow ratio c y hy i h p x W jet row
  have use := good r s hpos hs narrow ratio (i,h) x hy
  have nbh := op.mem_nhds (inside hy)
  have hpulse : DifferentiableAt ℝ pulse x := (hp.contDiffAt nbh).differentiableAt (by simp)
  have hratio : DifferentiableAt ℝ (fun z => pulse z / r) x := by
    rw [show (fun z => pulse z / r) = pulse * (fun _ => r⁻¹) by
      funext z
      exact div_eq_mul_inv (pulse z) r]
    exact hpulse.mul (differentiableAt_const (r⁻¹))
  have arg : DifferentiableAt ℝ (fun z : Eu n => (z,pulse z/r)) x :=
    differentiableAt_id.prodMk hratio
  have oldReg : DifferentiableAt ℝ (old i h r) x :=
    (((hd (i,h)).contDiffAt ((op.prod isOpen_univ).mem_nhds ⟨inside hy,mem_univ _⟩)).differentiableAt
      (by simp)).comp x arg
  have exactPrice := registered_held_wave_scale_error (old i h r) (amp i h) (φ i) c s hs y oldReg
    (fun j => ((hAmp i h j).contDiffAt nbh).differentiableAt (by simp))
    (fun j => ((hφ i j).contDiffAt nbh).differentiableAt (by simp))
  exact ⟨exactPrice.1,exactPrice.2.2.trans use.2.1,use.2.2⟩

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_funded_wave_compact_budget
