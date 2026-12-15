import CriticalEmbedding.Convergence.PhysicalReachedFrozenCoefficients

/-! The priced right inverse of the measured symbol supplies the two
missing envelopes of the ordinary solve. The signed pairs are not
reselected, and both residuals are evaluated on the whole original kernel. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module LineDeriv GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.ReachedNormal CriticalEmbedding.NewBatch08
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ComplexConjugate LineDeriv
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 6144
private abbrev principalReadNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Norm ((V→L[ℝ]ℂ)→L[ℝ] StrongDual ℝ V) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := V→L[ℝ]ℂ) (F := StrongDual ℝ V)
attribute [local instance 2450] principalReadNorm
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n

def measuredSignedRow (m:ℝ) (x f:Fin n→ℂ) (a:SchwartzMap Model ℂ) (z:Model) : ℂ :=
  (∑i,x i * fderiv ℝ (a:Model→ℂ) z (EuclideanSpace.single i (1:ℝ))) -
    Complex.I*(m:ℂ)*(∑i,f i*(z i:ℂ))*a z

private theorem frozenRow_read {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (m:ℝ) (x f:Fin n→K→L[ℝ]ℂ) (A:SchwartzMap Model ℂ) (y:Model) (q:K):
    frozenRow m x f A y q=measuredSignedRow m (fun i↦x i q) (fun i↦f i q) A y:=by
  have temp (i:Fin n):(fun z:Model↦(z i:ℂ)).HasTemperateGrowth:=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
  have l (i:Fin n) : firstStep n false i A = ∂_{EuclideanSpace.single i (1:ℝ)} A := rfl
  have r (i:Fin n) : firstStep n true i A = SchwartzMap.smulLeftCLM ℂ (fun z:Model↦(z i:ℂ)) A := rfl
  simp only [frozenRow,l,r,columnAttach,SchwartzMap.sum_apply,SchwartzMap.sub_apply,SchwartzMap.smul_apply,
    SchwartzMap.postcompCLM_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    SchwartzMap.smulLeftCLM_apply_apply (temp _),SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    measuredSignedRow]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
private theorem measuredColumns_read
    {S W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (stress:S≃ₗ[ℝ]SymmetricSquare Model) (metric:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis (Fin n) ℝ Model) (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ Model) (b:Fin 2→StrongDual ℝ Model) (l:Fin 2→S)
    (keep:∀i,l i∈C.ker) (i:Fin n) (k:Fin 2) :
    let columns:=measuredColumns stress metric basis C dC ξ b
    let pair:=nativePhysicalPair stress metric basis C dC ξ b l
    columns.1 i ⟨_,keep k⟩=pair.1 i k ∧ columns.2 i ⟨_,keep k⟩=pair.2 i k := by
  simp only [measuredColumns,nativePhysicalPair,openedRightTable,physicalRightColumns,
    Fintype.linearCombination_apply_single,one_smul,columnsOfRealImag,fullShapeJetTable,fullShapeJetTableFor]
  constructor <;> apply Complex.ext <;> simp

def paidRowRectangle (K J : ℕ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) :=
  (Finset.Iic (K,J) ∪ Finset.Iic (K+1,J+1)).biUnion fun i ↦ ids i.1 i.2

private theorem semantic_completion
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T:StrongDual ℝ V →L[ℝ] StrongDual ℝ Model)
    (M₀:StrongDual ℝ Model →ₗ[ℝ] StrongDual ℝ V)
    (q:Fin 2→V) (sectioned:∀ u:StrongDual ℝ V, (∀i,u (q i)=0) → M₀ (T u)=u)
    (r s:SchwartzMap Model (StrongDual ℝ V))
    (G:SchwartzMap Model (V→L[ℝ]ℂ))
    (readings:∀ i y, G y (q i)=(r y (q i):ℂ)+Complex.I*(s y (q i):ℂ)) :
    let re : (V→L[ℝ]ℂ)→L[ℝ]StrongDual ℝ V := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
    let im : (V→L[ℝ]ℂ)→L[ℝ]StrongDual ℝ V := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
    let er := r - SchwartzMap.postcompCLM (𝕜 := ℝ) (E := Model) re G
    let ei := s - SchwartzMap.postcompCLM (𝕜 := ℝ) (E := Model) im G
    let a := (2:ℝ)⁻¹ • SchwartzMap.postcompCLM (𝕜 := ℝ) (E := Model) T ei
    let b := (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM (𝕜 := ℝ) (E := Model) T er
    ∀ y (v:V), G y v + Complex.I*2*((M₀ (a y) v:ℂ)+Complex.I*(M₀ (b y) v:ℂ)) =
      (r y v : ℂ) + Complex.I * (s y v : ℂ) := by
  intro re im er ei a b y v
  have realPart : M₀ (T (er y)) = er y := by
    apply sectioned
    intro i
    change r y (q i)-(G y (q i)).re=0
    simp [readings]
  have imagPart : M₀ (T (ei y)) = ei y := by
    apply sectioned
    intro i
    change s y (q i)-(G y (q i)).im=0
    simp [readings]
  have left : M₀ (b y) v= (-(2:ℝ)⁻¹)*(r y v-(G y v).re) := by
    change M₀ ((-(2:ℝ)⁻¹) • T (er y)) v=_
    rw [map_smul,realPart]; rfl
  have right : M₀ (a y) v= (2:ℝ)⁻¹*(s y v-(G y v).im) := by
    change M₀ ((2:ℝ)⁻¹ • T (ei y)) v=_
    rw [map_smul,imagPart]; rfl
  rw [left,right]
  apply Complex.ext <;> simp <;> ring

private theorem measured_debit
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K J:ℕ) (m:ℝ) (hm : ‖m‖ = ‖(2:ℝ)⁻¹‖)
    (T:StrongDual ℝ V →L[ℝ] StrongDual ℝ Model)
    (reader:(V→L[ℝ]ℂ)→L[ℝ]StrongDual ℝ V)
    (u:SchwartzMap Model (StrongDual ℝ V)) (G:SchwartzMap Model (V→L[ℝ]ℂ))
    (L G₀:ℝ) (bound:‖T‖≤L) (image:rowRect (n:=n) K J (V→L[ℝ]ℂ) G≤G₀) :
    schwartzPacketPrice K J (m • SchwartzMap.postcompCLM (𝕜 := ℝ) (E := Model) T
      (u-SchwartzMap.postcompCLM (𝕜 := ℝ) (E := Model) reader G)) ≤
      (2:ℝ)^K * (‖(2:ℝ)⁻¹‖ * (L * ((2:ℝ)^K *
        (rowRect (n:=n) K J (StrongDual ℝ V) u + ‖reader‖*((2:ℝ)^K * G₀))))) := by
  have nL : 0≤L := T.opNorm_nonneg.trans bound
  refine (complementary_row_rectangle K J m T reader u G bound).trans ?_
  rw [hm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left image (by positivity)) reader.opNorm_nonneg)) (by positivity))
    nL) (norm_nonneg _)) (by positivity)

theorem measured_double_completion (n K J:ℕ)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (nn : ∀ k l, 0 ≤ fee k l) :
    let req := paidRowRectangle K J ids
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
    ∀ {S W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (j:S≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)) (met:S≃L[ℝ]StrongDual ℝ S)
      (basis:Basis (Fin n) ℝ (CriticalEmbedding.E n)) (C:S→L[ℝ]W) (dC:(CriticalEmbedding.E n)→L[ℝ]S→L[ℝ]W)
      (ξ:StrongDual ℝ (CriticalEmbedding.E n)) (β:Fin 2→StrongDual ℝ (CriticalEmbedding.E n)) (Q:Fin 2→S) (keep:∀i,Q i∈C.ker),
      let E₀ := C.ker
      let M₀ := mixedStressPencil j C ξ
      let q := fun i : Fin 2 ↦ (⟨Q i,keep i⟩ : E₀)
      let pair := nativePhysicalPair j met basis C dC ξ β Q
      let cols := measuredColumns j met basis C dC ξ β
      let neg := fun v : Fin n → E₀ →L[ℝ] ℂ ↦ fun i ↦ Complex.conjCLE.toContinuousLinearMap.comp (v i)
      let coeff := frozenCoefficient 2 cols.1 cols.2 + frozenCoefficient 2 (neg cols.1) (neg cols.2)
      let re : (E₀→L[ℝ]ℂ)→L[ℝ]StrongDual ℝ E₀ := (ContinuousLinearMap.compL ℝ E₀ ℂ ℝ) Complex.reCLM
      let im : (E₀→L[ℝ]ℂ)→L[ℝ]StrongDual ℝ E₀ := (ContinuousLinearMap.compL ℝ E₀ ℂ ℝ) Complex.imCLM
      let T := mixedStressRangeSection j C ξ
      let L := ContinuousLinearMap.opNorm (E := StrongDual ℝ E₀) (F := StrongDual ℝ (CriticalEmbedding.E n)) (σ₁₂ := RingHom.id ℝ) T
      ∀ (g : Fin 2 → SchwartzMap (CriticalEmbedding.E n) ℂ) (r s : SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ E₀)),
        (∀ i y, g i y = (r y (q i) : ℂ) + Complex.I * (s y (q i) : ℂ)) →
      ∀ (A B : SchwartzMap (CriticalEmbedding.E n) ℂ) (loss : ℝ), 0 ≤ loss →
        (∀ i y, measuredSignedRow 2 (pair.1.col i) (pair.2.col i) A y +
          measuredSignedRow 2 (fun l ↦ conj (pair.1 l i)) (fun l ↦ conj (pair.2 l i)) B y = g i y) →
        (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l * loss * ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ (CriticalEmbedding.E n) ℂ)) (g i)) →
        (∀ f:StrongDual ℝ E₀, (∀ i, f (q i)=0) → f∈M₀.range) →
      let G := frozenRow 2 cols.1 cols.2 A + frozenRow 2 (neg cols.1) (neg cols.2) B
      let total := c₁ * loss * ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ (CriticalEmbedding.E n) ℂ)) (g i)
      let G₀ := coeff * ((2:ℝ)^K * (c₂ * total))
      let rate := fun (u : SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ E₀)) (a : ℝ) ↦
        (2:ℝ)^K * (‖(2:ℝ)⁻¹‖ * (L * ((2:ℝ)^K *
          (rowRect (n:=n) K J (StrongDual ℝ E₀) u + a*((2:ℝ)^K * G₀)))))
      ∃ a b : SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n)),
        (∀ y (v : E₀), G y v +
          Complex.I*2*((M₀ (a y) v:ℂ)+Complex.I*(M₀ (b y) v:ℂ)) =
          (r y v : ℂ) + Complex.I * (s y v : ℂ)) ∧
        schwartzPacketPrice K J A + schwartzPacketPrice K J B ≤ (2:ℝ)^K * total ∧
        schwartzPacketPrice K J a ≤ rate s ‖im‖ ∧
        schwartzPacketPrice K J b ≤ rate r ‖re‖ ∧
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) T (s - SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) im G) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) T (r - SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) re G) ∧
        rowRect (n:=n) K J (E₀ →L[ℝ] ℂ) G ≤ G₀ := by
  classical
  obtain ⟨c₂,h₂,full⟩ := full_row_rectangle n K J
  let needed := Finset.Iic (K+1,J+1)
  let out := Finset.Iic (K,J) ∪ needed
  intro req
  let c₁ := 2 * ∑ i ∈ out, fee i.1 i.2
  refine ⟨c₁,c₂,mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ nn i.1 i.2),h₂,?_⟩
  intro S W _ _ _ _ _ _ j met basis C dC ξ β Q keep E₀ M₀ q pair cols neg coeff re im T L g r s val A B
    loss hl eq cost left G total G₀ rate
  have bound : ContinuousLinearMap.opNorm (E := StrongDual ℝ E₀) (F := StrongDual ℝ (CriticalEmbedding.E n)) (σ₁₂ := RingHom.id ℝ) T ≤ L := le_rfl
  have back : ∀ u ∈ M₀.range, M₀ (T u) = u := apply_mixedStressRangeSection j C ξ
  let family := schwartzSeminormFamily ℂ (CriticalEmbedding.E n) ℂ
  have signed : (out.sup family) A + (out.sup family) B ≤ total :=
    registered_signed_schwartz_cap out ids fee nn g A B hl le_rfl cost
  have subset (u : Finset (ℕ × ℕ)) (inc : u ⊆ out) : (u.sup family) A + (u.sup family) B ≤ total := by
    have smaller : u.sup family ≤ out.sup family := Finset.sup_mono inc
    exact (add_le_add (smaller A) (smaller B)).trans signed
  have rect : schwartzPacketPrice K J A + schwartzPacketPrice K J B ≤ (2:ℝ)^K * total := by
    have same (f : SchwartzMap (CriticalEmbedding.E n) ℂ) :
        schwartzPacketPrice K J f = (2:ℝ)^K * ((Finset.Iic (K,J)).sup family) f := by
      dsimp only [schwartzPacketPrice,family]
      rw [Seminorm.finset_sup_apply,Seminorm.finset_sup_apply]; rfl
    rw [same,same,← mul_add]
    exact mul_le_mul_of_nonneg_left (subset _ Finset.subset_union_left) (by positivity)
  have ncoeff (u v : Fin n → E₀ →L[ℝ] ℂ) : 0 ≤ frozenCoefficient 2 u v := by
    unfold frozenCoefficient
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ ContinuousLinearMap.opNorm_nonneg _)
      (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ ContinuousLinearMap.opNorm_nonneg _))
  have image : rowRect (n:=n) K J (E₀ →L[ℝ] ℂ) G ≤ G₀ := by
    exact (full 2 cols.1 cols.2 (neg cols.1) (neg cols.2) A B).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (subset needed Finset.subset_union_right) h₂) (by positivity))
          (add_nonneg (ncoeff _ _) (ncoeff _ _)))
  have readings (i : Fin 2) (y : (CriticalEmbedding.E n)) :
      G y (q i) = (r y (q i) : ℂ) + Complex.I * (s y (q i) : ℂ) := by
    have h := measuredColumns_read j met basis C dC ξ β Q keep
    rw [← val i y]
    have first (k : Fin n) : cols.1 k (q i) = pair.1 k i := (h k i).1
    have second (k : Fin n) : cols.2 k (q i) = pair.2 k i := (h k i).2
    simp only [G,SchwartzMap.add_apply,frozenRow_read,neg,
      ContinuousLinearMap.comp_apply,(show ∀ v : ℂ, Complex.conjCLE v = conj v from fun _ ↦ rfl),
      first,second]
    exact eq i y
  let er := r - SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) re G
  let ei := s - SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) im G
  let a := (2:ℝ)⁻¹ • SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) T ei
  let b := (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) T er
  refine ⟨a,b,?_,rect,?_,?_,rfl,rfl,image⟩
  · exact semantic_completion T M₀ q (fun u h ↦ back u (left u h)) r s G readings
  · exact measured_debit K J ((2:ℝ)⁻¹) rfl T im s G L G₀ bound image
  · exact measured_debit K J (-(2:ℝ)⁻¹) (norm_neg _) T re r G L G₀ bound image
#print axioms measured_double_completion
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
