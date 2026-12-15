import CriticalEmbedding.Convergence.PhysicalReachedWhitenedRows
import CriticalEmbedding.Correction.Phase1.AlgebraChecks

/-! Physical signed rows from the actual measured mark. The exceptional
columns, whitening and measured pencil are never independently chosen.
The phase separation is imposed on its native ratio exactly once. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter MeasureTheory Module LineDeriv MvPolynomial Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Convergence CriticalEmbedding.NewBatch08
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence.ReachedNormal
open scoped Matrix MatrixOrder ComplexConjugate ComplexOrder Classical BigOperators ContDiff Topology
  InnerProductSpace RealInnerProductSpace NNReal ENNReal LineDeriv
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 6144
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n


/-- Positive definiteness of the measured row Gram separates the two actual
left stresses. The first table is real linear in each left stress. -/
private theorem measured_stresses_independent
    {S V W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ι₀:Type*} [Fintype ι₀] [DecidableEq ι₀]
    (stress:S≃ₗ[ℝ]SymmetricSquare V) (metric:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis ι₀ ℝ V) (C:S→L[ℝ]W) (D₁:V→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ V) (right:Fin 2→StrongDual ℝ V) (left:Fin 2→S)
    (H:Matrix ι₀ ι₀ ℂ) (physical:NativePhysicalSampleAt stress metric basis C D₁ ξ right left H) :
    LinearIndependent ℝ (fun i:Fin 2↦(⟨left i,(physical.2.1 i).1⟩:C.ker)) := by
  classical
  let columns:=nativePhysicalPair stress metric basis C D₁ ξ right left
  let x (u:Fin 2) (k:ι₀):S→ₗ[ℝ]ℝ:=
    (basis.coord k).comp (contractionKernelCovectorOperator stress.toLinearMap (right u)).toLinearMap
  have read (k:ι₀) (i:Fin 2):
      columns.1 k i=Complex.mk (x 0 k (left i)) (x 1 k (left i)) := by
    simp only [columns,nativePhysicalPair,openedRightTable,physicalRightColumns,
      Fintype.linearCombination_apply_single,one_smul,fullShapeJetTable,fullShapeJetTableFor]
    rfl
  have independent:LinearIndependent ℝ left:=by
    apply Fintype.linearIndependent_iff.mpr
    intro coeff relation
    let v:Fin 2→ℂ:=fun i↦(coeff i:ℂ)
    have zero (u:Fin 2) (k:ι₀):∑i,coeff i*x u k (left i)=0:=by
      simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg (x u k) relation
    have xv:columns.1 *ᵥ v=0:=by
      funext k
      apply Complex.ext
      · simpa [Matrix.mulVec,dotProduct,v,read,Complex.re_sum,mul_comm] using zero 0 k
      · simpa [Matrix.mulVec,dotProduct,v,read,Complex.im_sum,mul_comm] using zero 1 k
    have gram : (phaseRowGram columns.1 columns.2).PosDef:=physical.2.2.2.2.2.2.1
    have cancel:(phaseRowGram columns.1 columns.2) *ᵥ v=0:=by
      rw [phaseRowGram_eq_weighted H columns.1 columns.2 physical.2.2.1 physical.2.2.2.1,
        ←Matrix.mulVec_mulVec,xv,Matrix.mulVec_zero]
    have eq:v=0:=gram.mulVec_injective (cancel.trans (Matrix.mulVec_zero _).symm)
    intro i
    exact Complex.ofReal_eq_zero.mp (congrFun eq i)
  exact LinearIndependent.of_comp C.ker.subtype independent


/-- Actual range for the immediately consumed section at the same mark. -/
theorem actual_left_range
    {S W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (j:S≃ₗ[ℝ]SymmetricSquare Model) (met:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis (Fin n) ℝ Model) (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ Model) (β:Fin 2→StrongDual ℝ Model) (Q:Fin 2→S)
    (H:Matrix (Fin n) (Fin n) ℂ) (data:NativePhysicalSampleAt j met basis C dC ξ β Q H)
    (square:finrank ℝ (StrongDual ℝ Model)=finrank ℝ C.ker)
    (corank:finrank ℝ (mixedStressPencil j C ξ).ker=2) :
    ∀ f:StrongDual ℝ C.ker,(∀i:Fin 2,f ⟨Q i,(data.2.1 i).1⟩=0) → f∈(mixedStressPencil j C ξ).range := by
  classical
  let K := C.ker
  let symbol:=mixedStressPencil j C ξ
  let q:=fun i:Fin 2↦(⟨Q i,(data.2.1 i).1⟩:K)
  have independent:LinearIndependent ℝ q:=measured_stresses_independent j met basis C dC ξ β Q H data
  have left (v:StrongDual ℝ Model) (i:Fin 2):symbol v (q i)=0:=(data.2.1 i).2 v
  have ranks:finrank ℝ symbol.ker=2:=corank
  have core:finrank ℝ (StrongDual ℝ Model)=finrank ℝ K:=square
  let read:StrongDual ℝ K→ₗ[ℝ](Fin 2→ℝ):=LinearMap.pi
    (fun i↦(ContinuousLinearMap.apply ℝ ℝ (q i)).toLinearMap)
  let combine:=Fintype.linearCombination ℝ q
  let extract:=combine.leftInverse
  have recover (i:Fin 2):extract (q i)=Pi.single i 1:=by
    have eq:=LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr independent.fintypeLinearCombination_injective) (Pi.single i (1:ℝ))
    simpa only [extract,combine,Fintype.linearCombination_apply_single,one_smul] using eq
  have onto:Function.Surjective read:=by
    intro v
    let f:K→L[ℝ]ℝ:=∑i:Fin 2,v i • (ContinuousLinearMap.proj i).comp extract.toContinuousLinearMap
    refine ⟨f,funext fun i↦?_⟩
    change f (q i)=v i
    fin_cases i <;> simp [f,ContinuousLinearMap.sum_apply,recover,Pi.single_apply]
  have included:symbol.range≤read.ker:=by
    rintro _ ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun i↦left v i)
  have rangeRead:finrank ℝ read.range=2:=by rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_pi,Fintype.card_fin]
  have dualDim:finrank ℝ K=finrank ℝ (StrongDual ℝ K):=
    (InnerProductSpace.toDual ℝ K).toContinuousLinearEquiv.toLinearEquiv.finrank_eq
  have eq:symbol.range=read.ker:=by
    apply Submodule.eq_of_le_of_finrank_eq included
    have h₁:=symbol.finrank_range_add_finrank_ker
    have h₂:=read.finrank_range_add_finrank_ker
    have both : finrank ℝ symbol.range + 2 = finrank ℝ read.ker + 2 := by
      calc
        _ = finrank ℝ symbol.range + finrank ℝ symbol.ker :=
          congrArg (fun x : ℕ ↦ finrank ℝ symbol.range + x) ranks.symm
        _ = finrank ℝ (StrongDual ℝ Model) := h₁
        _ = finrank ℝ K := core
        _ = finrank ℝ (StrongDual ℝ K) := dualDim
        _ = finrank ℝ read.range + finrank ℝ read.ker := h₂.symm
        _ = 2 + finrank ℝ read.ker :=
          congrArg (fun x : ℕ ↦ x + finrank ℝ read.ker) rangeRead
        _ = _ := Nat.add_comm _ _
    exact Nat.add_right_cancel both
  intro f ann
  change f ∈ symbol.range
  rw [eq]
  exact LinearMap.mem_ker.mpr (funext ann)

theorem signed_rows_at_measured_sample (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ fee : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ fee k l) ∧ ∀
      {S W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (j:S≃ₗ[ℝ]SymmetricSquare Model) (met:S≃L[ℝ]StrongDual ℝ S)
      (basis:Basis (Fin n) ℝ Model) (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W)
      (ξ:StrongDual ℝ Model) (β:Fin 2→StrongDual ℝ Model) (Q:Fin 2→S)
      (H:Matrix (Fin n) (Fin n) ℂ) (data:NativePhysicalSampleAt j met basis C dC ξ β Q H)
      (ε:ℝ), 0 < ε → SpectralSeparated (nativePhysicalRatio j met basis C dC ξ β Q H) ε →
      let damp := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      let realH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
      (∀x,floor*‖x‖^2≤damp x x) → ‖damp‖≤cap → ‖realH‖≤cap →
      let pair := nativePhysicalPair j met basis C dC ξ β Q
      let U := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
      ∀ g:Fin 2→SchwartzMap Model ℂ, ∃ A B:SchwartzMap Model ℂ,
        (∀ i y, measuredSignedRow 2 (pair.1.col i) (pair.2.col i) A y +
          measuredSignedRow 2 (fun a ↦ conj (pair.1 a i)) (fun a ↦ conj (pair.2 a i)) B y = g i y) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l * ordinaryDoubleLoss U ε *
            ∑ i : Fin 2, ((restoredSlot n k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let R := 2+cap+Real.sqrt (2*2*cap)+(Real.sqrt (2*2*floor))⁻¹
  have nonnegR := inv_nonneg.mpr (Real.sqrt_nonneg (2*2*floor))
  have sqR := Real.sqrt_nonneg (2*2*cap)
  have hp : 0 ≤ (2:ℝ)+cap := add_nonneg (by norm_num) upper
  have top : 2+cap+Real.sqrt (2*2*cap) ≤ R := le_add_of_nonneg_right nonnegR
  have below : 2+cap ≤ R := (le_add_of_nonneg_right sqR).trans top
  have big : 2 ≤ R := (le_add_of_nonneg_right upper).trans below
  have one : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 2) big
  have positive : 0 ≤ R := zero_le_one.trans one
  obtain ⟨fee,hC,priced⟩ := registered_transport_pair (n:=n) R one
  refine ⟨fee,hC,?_⟩
  intro V W _ _ _ _ _ _ j met basis C dC ξ β Q H data ε hε selected damp realH lo capQ capB pair U g
  let S := CFC.sqrt (H.map Complex.im)
  obtain ⟨e,read,energy,columns,_⟩ := physical_packet_whitening H data.2.2.1 data.2.2.2.2.1 2 (by norm_num)
  obtain ⟨he,hei⟩ := physical_whitening_norms damp e 2 floor cap (by norm_num) lower upper energy lo capQ
  have fwd : ‖e.toContinuousLinearMap‖ ≤ R := he.trans ((le_add_of_nonneg_left hp).trans top)
  have bwd : ‖e.symm.toContinuousLinearMap‖ ≤ R := hei.trans (le_add_of_nonneg_left (add_nonneg hp sqR))
  have parameters : ‖((2:ℝ),(0:StrongDual ℝ Model),realH,(0:Model))‖ ≤ R := by
    have bound : ‖realH‖ ≤ R := capB.trans ((le_add_of_nonneg_left (by norm_num : (0:ℝ)≤2)).trans below)
    simp only [Prod.norm_def,norm_zero,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),max_le_iff]
    exact ⟨big,positive,bound,positive⟩
  let tr := physicalSchwartzTransport 2 0 realH e (0:Model)
  let inv := physicalSchwartzUntransport 2 0 realH e (0:Model)
  have gram : twoColumnGram U = phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram H pair.1 pair.2
      data.2.2.1 data.2.2.2.1 data.2.2.2.2.1.posSemidef
  have definite : (twoColumnGram U).PosDef := gram.symm ▸ data.2.2.2.2.2.2.1
  have negative : spectralMinus (gramCross U) (gramDet U) < 0 := spectralMinus_neg (gramDet_pos_of_posDef U definite)
  have rate : nativePhysicalRatio j met basis C dC ξ β Q H =
      spectralPlus (gramCross U) (gramDet U) / |spectralMinus (gramCross U) (gramDet U)| := rfl
  have sep := (shiftedCurlFloor_of_diophantine hε negative rate selected).1
  obtain ⟨X,Y,eqn,cost⟩ := priced U definite ε hε negative sep realH e parameters fwd bwd g
  refine ⟨tr X,tr Y,?_,?_⟩
  · intro i y
    have first (f : SchwartzMap Model ℂ) :=
      measured_whitened_rows H data.2.2.1 pair.1 pair.2 data.2.2.2.1 2 e S read energy i f y
    have actual := congrArg (fun f : SchwartzMap Model ℂ ↦ tr f y) (eqn i)
    change (physicalSchwartzTransport 2 0 realH e (0:Model)
      (physicalSchwartzRow 2 (U.col i) false X - physicalSchwartzRow 2 (U.col i) true Y)) y =
      (physicalSchwartzTransport 2 0 realH e (0:Model)
        (physicalSchwartzUntransport 2 0 realH e (0:Model) (g i))) y at actual
    have weighted : U = S.map Complex.ofRealHom*pair.1 := columns pair.1
    rw [weighted,map_sub,SchwartzMap.sub_apply,(first X).1,(first Y).2,
      physicalSchwartzTransport_untransport,sub_neg_eq_add] at actual
    exact actual
  · exact cost

section SimultaneousCompletion
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private abbrev simultaneousReadNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Norm ((V→L[ℝ]ℂ)→L[ℝ] StrongDual ℝ V) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := V→L[ℝ]ℂ) (F := StrongDual ℝ V)
attribute [local instance 2450] simultaneousReadNorm

/-- Complete the signed solve on the entire measured kernel.  The two
exceptional fields are chosen before either observer order, and both
complementary fields use the same nominal section at every order. -/
theorem measured_joint_sample (floor cap : ℝ)
    (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ c₁ c₂ : ℕ → ℕ → ℝ, (∀ K J, 0 ≤ c₁ K J) ∧ (∀ K J, 0 ≤ c₂ K J) ∧ ∀
      {S : Type} {W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (j:S≃ₗ[ℝ]SymmetricSquare Model) (met:S≃L[ℝ]StrongDual ℝ S)
      (basis:Basis (Fin n) ℝ Model) (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W)
      (ξ:StrongDual ℝ Model) (β:Fin 2→StrongDual ℝ Model) (Q:Fin 2→S)
      (H:Matrix (Fin n) (Fin n) ℂ) (data:NativePhysicalSampleAt j met basis C dC ξ β Q H)
      (ε:ℝ), 0 < ε → SpectralSeparated (nativePhysicalRatio j met basis C dC ξ β Q H) ε →
      let damp := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      let realH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
      (∀x,floor*‖x‖^2≤damp x x) → ‖damp‖≤cap → ‖realH‖≤cap →
      let pair := nativePhysicalPair j met basis C dC ξ β Q
      let U := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
      let E₀ := C.ker
      let q := fun i : Fin 2 ↦ (⟨Q i,(data.2.1 i).1⟩ : E₀)
      let M₀ := mixedStressPencil j C ξ
      finrank ℝ (StrongDual ℝ Model)=finrank ℝ E₀ → finrank ℝ M₀.ker=2 →
      let cols := measuredColumns j met basis C dC ξ β
      let neg := fun v : Fin n → E₀ →L[ℝ] ℂ ↦ fun i ↦ Complex.conjCLE.toContinuousLinearMap.comp (v i)
      let coeff := frozenCoefficient 2 cols.1 cols.2 + frozenCoefficient 2 (neg cols.1) (neg cols.2)
      let T := mixedStressRangeSection j C ξ
      let re : (E₀→L[ℝ]ℂ)→L[ℝ]StrongDual ℝ E₀ := (ContinuousLinearMap.compL ℝ E₀ ℂ ℝ) Complex.reCLM
      let im : (E₀→L[ℝ]ℂ)→L[ℝ]StrongDual ℝ E₀ := (ContinuousLinearMap.compL ℝ E₀ ℂ ℝ) Complex.imCLM
      let L := ContinuousLinearMap.opNorm (E := StrongDual ℝ E₀) (F := StrongDual ℝ Model) (σ₁₂ := RingHom.id ℝ) T
      ∀ (g : Fin 2 → SchwartzMap Model ℂ) (r s : SchwartzMap Model (StrongDual ℝ E₀)),
        (∀ i y, g i y = (r y (q i) : ℂ) + Complex.I * (s y (q i) : ℂ)) →
      ∃ A B : SchwartzMap Model ℂ, ∃ a b : SchwartzMap Model (StrongDual ℝ Model),
        let G := frozenRow 2 cols.1 cols.2 A + frozenRow 2 (neg cols.1) (neg cols.2) B
        (∀ y (v : E₀), G y v +
          Complex.I*2*((M₀ (a y) v:ℂ)+Complex.I*(M₀ (b y) v:ℂ)) =
          (r y v : ℂ) + Complex.I * (s y v : ℂ)) ∧
        ∀ K J : ℕ,
        let req := paidRowRectangle K J (restoredSlot n)
        let total := c₁ K J * ordinaryDoubleLoss U ε * ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ Model ℂ)) (g i)
        let G₀ := coeff * ((2:ℝ)^K * (c₂ K J * total))
        let rate := fun (u : SchwartzMap Model (StrongDual ℝ E₀)) (a : ℝ) ↦
          (2:ℝ)^K * (‖(2:ℝ)⁻¹‖ * (L * ((2:ℝ)^K *
            (rowRect (n:=n) K J (StrongDual ℝ E₀) u + a*((2:ℝ)^K * G₀)))))
        schwartzPacketPrice K J A + schwartzPacketPrice K J B ≤ (2:ℝ)^K * total ∧
        schwartzPacketPrice K J a ≤ rate s ‖im‖ ∧
        schwartzPacketPrice K J b ≤ rate r ‖re‖ ∧
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) T (s - SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) im G) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) T (r - SchwartzMap.postcompCLM (𝕜 := ℝ) (E := CriticalEmbedding.E n) re G) ∧
        rowRect (n:=n) K J (E₀ →L[ℝ] ℂ) G ≤ G₀ := by
  classical
  obtain ⟨fee,nn,solve⟩ := signed_rows_at_measured_sample (n:=n) floor cap lower upper
  let full := fun (K J : ℕ) ↦ measured_double_completion n K J (restoredSlot n) fee nn
  let c₁ := fun K J ↦ (full K J).choose
  let c₂ := fun K J ↦ (full K J).choose_spec.choose
  have complete (K J : ℕ) := (full K J).choose_spec.choose_spec
  refine ⟨c₁,c₂,fun K J ↦ (complete K J).1,fun K J ↦ (complete K J).2.1,?_⟩
  intro S W _ _ _ _ _ _ j met basis C dC ξ β Q H data ε pos selected damp realH lo capQ capB pair U
    E₀ q M₀ square rank cols neg coeff T re im L g r s input
  obtain ⟨A,B,eqn,cost⟩ := solve j met basis C dC ξ β Q H data ε pos selected lo capQ capB g
  have hl : 0 ≤ ordinaryDoubleLoss U ε := by
    unfold ordinaryDoubleLoss
    dsimp only
    positivity
  have covered := actual_left_range j met basis C dC ξ β Q H data square rank
  have same (K J : ℕ) := (complete K J).2.2 j met basis C dC ξ β Q (fun i ↦ (data.2.1 i).1)
    g r s input A B (ordinaryDoubleLoss U ε) hl eqn cost covered
  obtain ⟨a,b,read,_,_,_,ha,hb,_⟩ := same 0 0
  refine ⟨A,B,a,b,?_⟩
  intro G
  refine ⟨read,?_⟩
  intro K J req total G₀ rate
  obtain ⟨a',b',_,AB,pa,pb,ha',hb',closed⟩ := same K J
  have ea : a' = a := ha'.trans ha.symm
  have eb : b' = b := hb'.trans hb.symm
  rw [ea] at pa
  rw [eb] at pb
  exact ⟨AB,pa,pb,ha,hb,closed⟩

end SimultaneousCompletion

#print axioms measured_joint_sample
#print axioms actual_left_range
#print axioms signed_rows_at_measured_sample
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
