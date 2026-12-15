import CriticalEmbedding.Feedback.FreshCenterMaterial

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology ComplexOrder MatrixOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n m : ℕ}
local notation "X₀" => CriticalEmbedding.E n
local notation "Pos₀" => {v : ℝ // 0 < v}

section Native
open Module (Basis)
open MvPolynomial
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.NewBatch06
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.SignedPencils.P04
variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "N₀" => CriticalEmbedding.E k
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "P₀" => (ℝ × Z) × X₀

local notation "J₀" => P₀ × X₀
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ



set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
local notation "M₀" => Z × (ℝ × S × (I₀ → ℝ))

/-- All geometric inputs on the observer side are the exact physical
normal stress r and the scaled connection-plus-tangent K. -/
def freshReadColumn (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (H : Mat₀) (ξ : StrongDual ℝ X₀) (f : Col₀)
    (w : ℝ) (r : S) (K : I₀ → ℝ) (σ : Fin 3) : Pol₀ :=
  let T := physicalStressArrays j (fun _ : X₀ => (0:Y₀)) (fun _ (_:Unit) => r) ξ
  ![C Complex.I * ∑ i, C (T.carrier 0 () i) * f i,
    C (w:ℂ)*(∑ l, ∑ i, C (directionChange (nativeRoot H) (fun t => T.direction t 0) l () i) *
      envelopeRow 1 (whitenedHessian H) l (f i)),
    ∑ i, C (K i:ℂ) * f i] σ

def freshRawGraph (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (H : Z → Mat₀)
    (ξ : Z → StrongDual ℝ X₀) (f : Z → Col₀) («D» : ℕ) (σ : Fin 3) (z : M₀) : Pol₀ :=
  rebasePolynomial («D»+1) (normalizedPhysicalMatrix (H z.1))
    (freshReadColumn j (H z.1) (ξ z.1) (f z.1) z.2.1 z.2.2.1 z.2.2.2 σ)


/-- Separate the diagonal scaling calculation from the definition of the
moving normal frame. No changed field, axis or order in this step. -/
private theorem fresh_scaled_read (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (G : X₀ → Y₀) (rows : X₀ → A₀ → S) (ξ : StrongDual ℝ X₀) (x : X₀)
    (H : Mat₀) (tan : X₀ → A₀ → I₀ → ℝ) (a : A₀) (f : Col₀)
    (w : ℝ) (σ : Fin 3) :
    let K := fun i => w^2*(homogeneousStress j G (fun _ => e₀ i) x (rows x a) + tan x a i)
    ((w:ℂ)^σ.val) • (receiverPolynomial (physicalStressArrays j G rows ξ)
      H tan x a f σ) = freshReadColumn j H ξ f w (rows x a) K σ := by
  intro K
  let T := physicalStressArrays j G rows ξ
  let U := physicalStressArrays j (fun _ : X₀ => (0:Y₀)) (fun _ (_:Unit) => rows x a) ξ
  fin_cases σ
  · change (w:ℂ)^0 • (C Complex.I * ∑ i,C (T.carrier x a i)*f i) =
      C Complex.I * ∑ i,C (U.carrier 0 () i)*f i
    rw [pow_zero,one_smul]
    refine congrArg (C Complex.I * ·) (Finset.sum_congr rfl fun i _ => ?_)
    have h : T.carrier x a i = U.carrier 0 () i := rfl
    rw [h]
  · change (w:ℂ)^1 • (∑ l, ∑ i, C (directionChange (nativeRoot H)
      (fun t => T.direction t x) l a i) * envelopeRow 1 (whitenedHessian H) l (f i)) =
      C (w:ℂ)*(∑ l, ∑ i, C (directionChange (nativeRoot H)
      (fun t => U.direction t 0) l () i) * envelopeRow 1 (whitenedHessian H) l (f i))
    rw [pow_one,smul_eq_C_mul]
    refine congrArg (C (w:ℂ) * ·) (Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => ?_)
    have h : directionChange (nativeRoot H) (fun t => T.direction t x) l a i =
        directionChange (nativeRoot H) (fun t => U.direction t 0) l () i := rfl
    rw [h]
  · change (w:ℂ)^2 • (∑ i,C (T.connection x a i + (tan x a i:ℂ)) * f i) =
      ∑ i,C (K i:ℂ)*f i
    rw [smul_eq_C_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h : T.connection x a i = (homogeneousStress j G (fun _ => e₀ i) x (rows x a):ℂ) := rfl
    simp only [h,K,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add,map_mul,mul_assoc]

theorem fresh_center_graph (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (f : Z → Col₀) («D» : ℕ)
    (a : A₀) (σ : Fin 3) (x : X₀) (p : Z) (w : ℝ) (b : I₀ →₀ ℕ) :
    let r := nativeAmbientRows basis j μ G frame strength x a
    let K := fun i => w^2*freshQuadraticRow basis j μ G frame strength a i x
    (w:ℂ)^σ.val * (markedReceiverRow basis j μ G frame strength H ξ f «D» a σ (p,x)).coeff b =
      (freshRawGraph j H ξ f «D» σ (p,w,r,K)).coeff b := by
  intro r K
  have read : ((w:ℂ)^σ.val) •
      (nativeReceiverPolynomial basis j μ G frame strength (H p) (ξ p) x a (f p) σ) =
      freshReadColumn j (H p) (ξ p) (f p) w r K σ :=
    fresh_scaled_read j G (nativeAmbientRows basis j μ G frame strength) (ξ p) x (H p)
      (tangentialReceiver μ G) a (f p) w σ
  unfold markedReceiverRow freshRawGraph
  change _ = (rebasePolynomial («D»+1) (normalizedPhysicalMatrix (H p))
    (freshReadColumn j (H p) (ξ p) (f p) w r K σ)).coeff b
  rw [←read,rebasePolynomial_scale,smul_eq_C_mul,coeff_C_mul]

private theorem fresh_const_poly {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {O : Set U}
    {g : U → ℂ} (h : ContDiffOn ℝ ∞ g O) :
    SmoothCoefficientsOn («ι»:=Fin n) O (fun z => C (g z)) := by
  simpa only [smul_eq_C_mul,mul_one] using
    SmoothCoefficientsOn.scale h (SmoothCoefficientsOn.const (1:Pol₀))

theorem fresh_center_graph_smooth (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (f : Z → Col₀) (Ω : Set Z)
    (hH : ∀ i l, ContDiffOn ℝ ∞ (fun z => H z i l) Ω)
    (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (sf : SmoothColumnOn Ω f)
    («D» : ℕ) (σ : Fin 3) :
    SmoothCoefficientsOn (Ω ×ˢ (univ : Set (ℝ × S × (I₀ → ℝ))))
      (freshRawGraph j H ξ f «D» σ) := by
  let U : Set M₀ := Ω ×ˢ univ
  have fst {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Z → V}
      (h : ContDiffOn ℝ ∞ g Ω) : ContDiffOn ℝ ∞ (fun t : M₀ => g t.1) U :=
    h.comp contDiffOn_fst (fun _ h => h.1)
  have moved (a : Z → Pol₀) (h : SmoothCoefficientsOn Ω a) :
      SmoothCoefficientsOn U (fun t : M₀ => a t.1) := fun e => (h e).comp contDiffOn_fst (fun _ h => h.1)
  have cp (i:I₀) := moved _ (sf i)
  let rows := fun (q : M₀) (_ : X₀) (_ : Unit) => q.2.2.1
  have row : ContDiffOn ℝ ∞ (fun z : M₀ => z.2.2.1) U := by fun_prop
  have component (i:I₀) {v : M₀ → StrongDual ℝ X₀} (sv : ContDiffOn ℝ ∞ v U) :
      ContDiffOn ℝ ∞ (fun z : M₀ => physicalKernelSymbol j (rows z) (v z) 0 () i) U := by
    let cov := InnerProductSpace.toDual ℝ X₀ (e₀ i)
    let op := (contractionKernelCovectorOperator j.toLinearMap) cov
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (sv.clm_apply (op.contDiff.comp_contDiffOn row))
  have root := (nativeRoot_material_entries H Ω hH symm positive).1
  have hess := whitenedHessian_material_entries H Ω hH symm positive
  have derivative (l i : I₀) : ContDiffOn ℝ ∞ (fun z : M₀ =>
      directionChange (nativeRoot (H z.1)) (fun v =>
        physicalKernelSymbol j (rows z) (InnerProductSpace.toDual ℝ X₀ (e₀ v)) 0) l () i) U :=
    ContDiffOn.sum (s := Finset.univ) fun v _ =>
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (fst (root l v))).mul
        (component i contDiffOn_const)
  refine rebasePolynomial_smooth U («D»+1) (fun p => normalizedPhysicalMatrix (H p.1))
    (fun z => freshReadColumn j (H z.1) (ξ z.1) (f z.1) z.2.1 z.2.2.1 z.2.2.2 σ)
    (fun l i => contDiffOn_const.mul (fst (root l i))) ?_
  fin_cases σ
  · exact (SmoothCoefficientsOn.const _).mul (SmoothCoefficientsOn.sum Finset.univ _ fun i _ =>
      (fresh_const_poly (component i (fst hξ))).mul (cp i))
  · have w : ContDiffOn ℝ ∞ (fun z:M₀ => (z.2.1:ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (show ContDiffOn ℝ ∞ (fun z:M₀ => z.2.1) U by fun_prop)
    exact (fresh_const_poly w).mul (SmoothCoefficientsOn.sum Finset.univ _ fun l _ =>
      SmoothCoefficientsOn.sum Finset.univ _ fun i _ =>
        (fresh_const_poly (derivative l i)).mul (moved _
          (materialEnvelope_regular Ω (fun z => whitenedHessian (H z)) _ hess (sf i) l)))
  · have cost (i : I₀) : ContDiffOn ℝ ∞ (fun z:M₀ => (z.2.2.2 i:ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (show ContDiffOn ℝ ∞ (fun z:M₀ => z.2.2.2 i) U by fun_prop)
    exact SmoothCoefficientsOn.sum Finset.univ _ fun i _ =>
      (fresh_const_poly (cost i)).mul (cp i)

local notation "w₁" => (⟨1,one_pos⟩ : Pos₀)
section Price
variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {O : Set U} {t : U} {a b : ℝ}

private theorem fresh_graph_pull (P : U →L[ℝ] X₀) (normP : ‖P‖ ≤ 1)
    {f : X₀ → V} {Ω L : Set X₀} (x : X₀) (w : Pos₀)
    (op : IsOpen Ω) (sub : L ⊆ Ω) (ht : x + (w:ℝ) • P t ∈ L)
    (price : ForcingJet m w Ω L f a) :
    WeightedJetBound m w₁ {t} (fun z => f (x + (w:ℝ) • P z)) a := by
  refine ⟨price.budget.2.1,?_⟩
  intro k hk z hz
  have zz : z = t := hz
  subst z
  let tr := fun y : X₀ => x+y
  let B := (w:ℝ) • P
  have smooth : ContDiffOn ℝ ∞ (f ∘ tr) (tr ⁻¹' Ω) :=
    price.smooth.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ h => h)
  have op' : IsOpen (tr ⁻¹' Ω) := op.preimage (continuous_const.add continuous_id)
  have hit : B t ∈ tr ⁻¹' Ω := sub ht
  have eq := B.iteratedFDerivWithin_comp_right smooth op'.uniqueDiffOn
    (op'.preimage B.continuous).uniqueDiffOn hit (by simp : (k:ℕ∞ω) ≤ ∞)
  rw [iteratedFDerivWithin_of_isOpen k (op'.preimage B.continuous) hit,
    iteratedFDerivWithin_of_isOpen k op' hit] at eq
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k ((f ∘ tr) ∘ B) t‖ ≤ a
  rw [one_pow,one_mul,eq]
  apply ((iteratedFDeriv ℝ k (f ∘ tr) (B t)).norm_compContinuousLinearMap_le (fun _ => B)).trans
  have bound : ‖B‖ ≤ (w:ℝ) := by
    rw [show B = (w:ℝ) • P from rfl, norm_smul,Real.norm_eq_abs,abs_of_pos w.property]
    exact mul_le_of_le_one_right w.property.le normP
  change ‖iteratedFDeriv ℝ k (fun y => f (x+y)) (B t)‖*(∏ _ : Fin k, ‖B‖) ≤ _
  rw [iteratedFDeriv_comp_add_left,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) bound _) (norm_nonneg _)).trans
    (price.budget.2.2 k hk _ ht)

private theorem fresh_graph_pair {f : U → V} {g : U → W} (op : IsOpen O) (ht : t ∈ O)
    (sf : ContDiffOn ℝ ∞ f O) (sg : ContDiffOn ℝ ∞ g O)
    (pf : WeightedJetBound m w₁ {t} f a) (pg : WeightedJetBound m w₁ {t} g b) :
    WeightedJetBound m w₁ {t} (fun z => (f z,g z)) (max a b) := by
  refine ⟨pf.1.trans (le_max_left _ _),?_⟩
  intro k hk z hz
  have zz : z = t := hz
  subst z
  rw [iteratedFDeriv_prodMk (sf.contDiffAt (op.mem_nhds ht)) (sg.contDiffAt (op.mem_nhds ht))
    (by simp : (k:ℕ∞ω) ≤ ∞), ContinuousMultilinearMap.opNorm_prod]
  simp only [one_pow,one_mul]
  exact max_le_max (by simpa only [one_pow,one_mul] using pf.2 k hk t (mem_singleton t))
    (by simpa only [one_pow,one_mul] using pg.2 k hk t (mem_singleton t))

private theorem fresh_graph_vector {f : U → I₀ → ℝ} (op : IsOpen O) (ht : t ∈ O)
    (sf : ContDiffOn ℝ ∞ f O) (ha : 0 ≤ a)
    (pf : ∀ i, WeightedJetBound m w₁ {t} (fun z => f z i) a) :
    WeightedJetBound m w₁ {t} f a := by
  refine ⟨ha,?_⟩
  intro k hk z hz
  have zz : z = t := hz
  subst z
  simp only [one_pow,one_mul]
  apply ContinuousMultilinearMap.opNorm_le_bound ha
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let pr : (I₀ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have read : (iteratedFDeriv ℝ k f t v) i = iteratedFDeriv ℝ k (pr ∘ f) t v := by
    change pr.compContinuousMultilinearMap (iteratedFDeriv ℝ k f t) v = _
    rw [pr.iteratedFDeriv_comp_left (sf.contDiffAt (op.mem_nhds ht)) (by simp)]
  rw [read]
  have bound : ‖iteratedFDeriv ℝ k (pr ∘ f) t‖ ≤ a := by
    rw [show (pr ∘ f) = (fun z => f z i) from rfl]
    simpa only [one_pow,one_mul] using (pf i).2 k hk t (mem_singleton t)
  exact ((iteratedFDeriv ℝ k (pr ∘ f) t).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right bound (by positivity))
end Price

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "T₀" => ((ℝ × V) × X₀) × X₀


private theorem fresh_graph_price_bundle {I E₀ V₀ : Type*} [Fintype I]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    {K₀ O₀ : Set E₀} (compact : IsCompact K₀)
    (inside : K₀ ⊆ O₀) (opened : IsOpen O₀)
    (read : I → E₀ → ℂ) (regular : ∀ i, ContDiffOn ℝ ∞ (read i) O₀)
    (m : ℕ) (L₀ : ℝ) (hn : 0 ≤ L₀) :
    ∃ fee ≥ (0:ℝ), ∀ (raw : V₀ → E₀) (U : Set V₀) (q : V₀),
      IsOpen U → q ∈ U → MapsTo raw U O₀ → raw q ∈ K₀ →
      ContDiffOn ℝ ∞ raw U → WeightedJetBound m w₁ {q} raw L₀ →
      ∀ i, JetBudget m w₁ U {q} (read i ∘ raw) fee := by
  classical
  obtain ⟨C,cn,prices⟩ := exists_compact_coefficient_jet_price
    (fun _ : I => K₀) (fun _ => compact) read
    (fun i z hz => (regular i).contDiffAt (opened.mem_nhds (inside hz))) 0 m
  refine ⟨(m.factorial:ℝ)*C*(1+((m:ℝ)+1)*L₀)^m,by positivity,?_⟩
  intro raw U q opU hq maps hit rt charged i
  refine ⟨((regular i).comp rt maps).of_le (by simp),by positivity,?_⟩
  intro k hk z hz
  have zz : z = q := hz
  subst z
  exact weighted_spatial_operator_comp_price raw (read i) opU opened rt (regular i) q hq
    (mem_singleton q) (inside hit) w₁ m L₀ C charged
    (fun l hl => by simpa only [Nat.add_zero,zero_add] using prices i l hl (raw q) hit) k hk

private theorem fresh_graph_raw_price {A B R : ℝ} (bn : 0 ≤ B)
    (w : Pos₀) (w₀ : (w:ℝ) ≤ 1) (x : X₀) (O L : Set X₀)
    (op : IsOpen O) (subsetOL : L ⊆ O)
    (ρ : X₀ → S) (Q : I₀ → X₀ → ℝ)
    (row : ForcingJet m w O L ρ A) (quad : ∀ i, ForcingJet m w O L (Q i) B)
    (U : Set T₀) (q : T₀) (addr : T₀ → Z) (opU : IsOpen U) (hq : q ∈ U)
    (sa : ContDiffOn ℝ ∞ addr U) (pa : WeightedJetBound m w₁ {q} addr R)
    (site : MapsTo (fun z : T₀ => x+(w:ℝ) • z.1.2) U O)
    (live : x+(w:ℝ) • q.1.2 ∈ L) :
    let obs := fun z : T₀ => x+(w:ℝ) • z.1.2
    let raw := fun z => (addr z,(w:ℝ),ρ (obs z),fun i => Q i (obs z))
    ContDiffOn ℝ ∞ raw U ∧ WeightedJetBound m w₁ {q} raw (max R (max 1 (max A B))) ∧
    (raw q).2 ∈ Metric.closedBall (0:ℝ × S × (I₀ → ℝ)) (max 1 (max A B)) := by
  intro obs raw
  let T := max 1 (max A B)
  let P : T₀ →L[ℝ] X₀ := (ContinuousLinearMap.snd ℝ (ℝ × V) X₀).comp
    (ContinuousLinearMap.fst ℝ ((ℝ × V) × X₀) X₀)
  have np : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound zero_le_one
    intro z
    rw [one_mul]
    exact (norm_snd_le z.1).trans (norm_fst_le z)
  have ob : ContDiffOn ℝ ∞ obs U := by unfold obs; fun_prop
  let r := fun z => ρ (obs z)
  let conn := fun z i => Q i (obs z)
  let part := fun z => ((w:ℝ),r z,conn z)
  have sr : ContDiffOn ℝ ∞ r U := row.smooth.comp ob site
  have sc : ContDiffOn ℝ ∞ conn U :=
    contDiffOn_pi.mpr (fun i => (quad i).smooth.comp ob site)
  have sw : ContDiffOn ℝ ∞ (fun _ : T₀ => (w:ℝ)) U := contDiffOn_const
  have sp : ContDiffOn ℝ ∞ part U := sw.prodMk (sr.prodMk sc)
  have rt : ContDiffOn ℝ ∞ raw U := sa.prodMk sp
  have pr : WeightedJetBound m w₁ {q} r A :=
    fresh_graph_pull P np x w op subsetOL live row
  have pc : WeightedJetBound m w₁ {q} conn B :=
    fresh_graph_vector opU hq sc bn (fun i => fresh_graph_pull P np x w op subsetOL live (quad i))
  have pw : WeightedJetBound m w₁ {q} (fun _ : T₀ => (w:ℝ)) 1 := by
    refine ⟨zero_le_one,?_⟩
    intro l _ z _
    cases l with
    | zero => simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_pos w.property] using w₀
    | succ l => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (w:ℝ)]
  have pp : WeightedJetBound m w₁ {q} part T :=
    fresh_graph_pair opU hq sw (sr.prodMk sc) pw (fresh_graph_pair opU hq sr sc pr pc)
  have charged := fresh_graph_pair opU hq sa sp pa pp

  refine ⟨rt,charged,?_⟩
  change part q ∈ Metric.closedBall (0:ℝ × S × (I₀ → ℝ)) T
  rw [Metric.mem_closedBall,dist_zero_right]
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using pp.2 0 (Nat.zero_le _) q (mem_singleton q)
  
/-- Price the *actual* three coefficient lists before all later charts
and scales.  The remaining material input is the zoomed raw parameter
map ψ into one prepaid compact smooth table, not a price on the Gram,
or a derivative hypothesis on any marked receiver coefficient. -/
theorem fresh_center_graph_price (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (f : Z → Col₀)
    (Ω K : Set Z) (opΩ : IsOpen Ω) (ck : IsCompact K) (sub : K ⊆ Ω)
    (hH : ∀ i l, ContDiffOn ℝ ∞ (fun z => H z i l) Ω)
    (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (sf : SmoothColumnOn Ω f)
    («D» m : ℕ) (A B R : ℝ) (an : 0 ≤ A) (bn : 0 ≤ B) (rn : 0 ≤ R) :
    let cap := n*(«D»+1)
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (w : Pos₀), (w:ℝ) ≤ 1 →
      ∀ (μ : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀)
      (strength : X₀ → N₀ →L[ℝ] N₀) (a : A₀) (O L : Set X₀), IsOpen O → L ⊆ O →
      ForcingJet m w O L (fun x => nativeAmbientRows basis j μ G frame strength x a) A →
      (∀ i : I₀, ForcingJet m w O L
        ((w:ℝ)^2 • freshQuadraticRow basis j μ G frame strength a i) B) →
      ∀ (ψ : V → Z) (p : V) (x : X₀) (U : Set T₀) (q : T₀),
      let addr := fun z : T₀ => ψ (p+(w:ℝ) • z.1.1.2)
      let obs := fun z : T₀ => x+(w:ℝ) • z.1.2
      IsOpen U → q ∈ U → MapsTo obs U O → obs q ∈ L → MapsTo addr U Ω → addr q ∈ K →
      ContDiffOn ℝ ∞ addr U → WeightedJetBound m w₁ {q} addr R →
      ∀ (σ : Fin 3) (b : I₀ → Fin (cap+1)),
      JetBudget m w₁ U {q} (fun z => ((w:ℝ):ℂ)^σ.val *
        (markedReceiverRow basis j μ G frame strength (H ∘ ψ) (ξ ∘ ψ) (f ∘ ψ) «D»
          a σ (p+(w:ℝ) • z.1.1.2, obs z)).coeff (boundedMomentExponent cap b)) fee := by
  classical
  intro cap
  let I := Fin 3 × (I₀ → Fin (cap+1))
  let T := max 1 (max A B)
  let K₀ : Set M₀ := K ×ˢ Metric.closedBall 0 T
  let O₀ : Set M₀ := Ω ×ˢ univ
  have compact : IsCompact K₀ := ck.prod (isCompact_closedBall _ _)
  have inside : K₀ ⊆ O₀ := fun _ h => ⟨sub h.1,mem_univ _⟩
  have opened : IsOpen O₀ := opΩ.prod isOpen_univ
  let read (i:I) (z:M₀) := (freshRawGraph j H ξ f «D» i.1 z).coeff (boundedMomentExponent cap i.2)
  have regular (i:I) : ContDiffOn ℝ ∞ (read i) O₀ :=
    fresh_center_graph_smooth j H ξ f Ω hH symm positive hξ sf «D» i.1 _
  obtain ⟨fee,fn,charge⟩ := fresh_graph_price_bundle (V₀:=T₀) compact inside opened
    read regular m (max R T) (rn.trans (le_max_left _ _))
  refine ⟨fee,fn,?_⟩
  intro w w₀ μ G frame strength a O L op subsetOL row quad ψ p x U q addr obs opU hq
    site live points point sa pa σ b
  let ρ := fun y => nativeAmbientRows basis j μ G frame strength y a
  let Q := fun i => (w:ℝ)^2 • freshQuadraticRow basis j μ G frame strength a i
  let raw := fun z => (addr z,(w:ℝ),ρ (obs z),fun i => Q i (obs z))
  have data := fresh_graph_raw_price (m:=m) bn w w₀ x O L op subsetOL ρ Q row quad
    U q addr opU hq sa pa site live
  have hit : raw q ∈ K₀ := ⟨point,data.2.2⟩
  have maps : MapsTo raw U O₀ := fun _ h => ⟨points h,mem_univ _⟩
  let i : I := (σ,b)
  have paid := charge raw U q opU hq maps hit data.1 data.2.1 i
  have equality : (fun z : T₀ => ((w:ℝ):ℂ)^σ.val *
        (markedReceiverRow basis j μ G frame strength (H ∘ ψ) (ξ ∘ ψ) (f ∘ ψ) «D»
          a σ (p+(w:ℝ) • z.1.1.2, obs z)).coeff (boundedMomentExponent cap b)) =
      read i ∘ raw := by
    funext z
    exact fresh_center_graph basis j μ G frame strength H ξ f «D» a σ (obs z) (addr z)
      (w:ℝ) (boundedMomentExponent cap b)
  exact (congrArg (fun H => JetBudget m w₁ U {q} H fee) equality).mpr paid

end Native
#print axioms fresh_center_graph
#print axioms fresh_center_graph_smooth
#print axioms fresh_center_graph_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
