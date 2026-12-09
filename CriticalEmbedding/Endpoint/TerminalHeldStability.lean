import CriticalEmbedding.Endpoint.CanonicalHeldRows
import CriticalEmbedding.SignedPencils.P04.PhysicalShapeSpectralTime
import CriticalEmbedding.SignedPencils.P04.MovingAngularJetFloor

/-!
# Physical donor errors in the full shape-jet norm

The zeroth and first native budgets of the normal shape rows are
pushed through the same finite stress and target frames. The value and
derivative estimates pay one radius in the spectral window of the
reference shape. In particular the stress belongs to the transported
kernel and the angular mark may move with the physical operator.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set Module Filter Topology GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.NewBatch09
open Correction.Phase1 Installation Installation.TerminalMetricBudget
open Installation.DonorGramJets Installation.NativeAccelerationJets
open SignedPencils.P04
open scoped ContDiff BigOperators InnerProductSpace Classical

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
abbrev NativeHeldForm (n : ℕ) := Eu n →L[ℝ] Eu n →L[ℝ] ℝ

private theorem clm_opNorm_sum_le {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → E →L[ℝ] F) :
    ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact le_of_eq ContinuousLinearMap.opNorm_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ContinuousLinearMap.opNorm_add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

private theorem terminalHeldCLMFinite {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] :
    FiniteDimensional ℝ (A →L[ℝ] B) :=
  Module.Finite.of_injective
    ({ toFun := ContinuousLinearMap.toLinearMap
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (A →L[ℝ] B) →ₗ[ℝ] (A →ₗ[ℝ] B))
    (fun _ _ h => ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x)

private local instance (priority := 2200) terminalHeldDualNorm (n : ℕ) :
    NormedAddCommGroup (Eu n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2200) terminalHeldDualSpace (n : ℕ) :
    NormedSpace ℝ (Eu n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private local instance (priority := 2200) terminalHeldFormNorm (n : ℕ) :
    NormedAddCommGroup (NativeHeldForm n) := ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2200) terminalHeldFormSpace (n : ℕ) :
    NormedSpace ℝ (NativeHeldForm n) := ContinuousLinearMap.toNormedSpace

private local instance (priority := 2200) terminalHeldFormFinite (n : ℕ) :
    FiniteDimensional ℝ (NativeHeldForm n) := by
  haveI : FiniteDimensional ℝ (Eu n →L[ℝ] ℝ) := terminalHeldCLMFinite
  exact terminalHeldCLMFinite

private local instance (priority := 2200) terminalHeldFormOpNorm (n : ℕ) {S N : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedAddCommGroup (NativeHeldForm n →L[ℝ] (S →L[ℝ] N)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2200) terminalHeldFormOpSpace (n : ℕ) {S N : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedSpace ℝ (NativeHeldForm n →L[ℝ] (S →L[ℝ] N)) :=
  ContinuousLinearMap.toNormedSpace

section Insert

variable {n : ℕ} {S N : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The actual tensor-coordinate evaluation followed by insertion along
one of the target vectors of the held block. -/
def stressAxisInsertion (b : Basis (Fin n) ℝ (Eu n)) (source : S →L[ℝ] PencilStressCoordinates n)
    (v : N) (i k : Fin n) : S →L[ℝ] N :=
  let c := terminalCovectorBasis b
  let read := ((pencilStressReading c).flip (c i)).flip (c k)
  (read.toContinuousLinearMap.comp source).smulRight v

/-- Transform one native shape form into its contribution to the actual
finite target stack. Its operator norm includes all costs of the chosen
basis, the stress coordinates, and the target vector. -/
def insertNativeHeldForm (b : Basis (Fin n) ℝ (Eu n)) (source : S →L[ℝ] PencilStressCoordinates n)
    (v : N) : NativeHeldForm n →L[ℝ] (S →L[ℝ] N) :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun A => ∑ i, ∑ k, A (b i) (b k) • stressAxisInsertion b source v i k
    map_add' := by intro A B; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intro a A; simp [Finset.smul_sum,smul_smul,smul_eq_mul] } :
      NativeHeldForm n →ₗ[ℝ] (S →L[ℝ] N))

theorem insertNativeHeldForm_apply (b : Basis (Fin n) ℝ (Eu n)) (source : S →L[ℝ] PencilStressCoordinates n)
    (v : N) (A : NativeHeldForm n) (s : S) :
    insertNativeHeldForm b source v A s =
      materialRowReading (terminalCovectorBasis b) (Matrix.of fun i k => A (b i) (b k))
        (pencilStressReading (terminalCovectorBasis b) (source s)) • v := by
  change (∑ i, ∑ k, A (b i) (b k) • stressAxisInsertion b source v i k) s = _
  simp [materialRowReading,stressAxisInsertion,ContinuousLinearMap.sum_apply,Finset.sum_smul,smul_smul]

/-- Inserting the terminal model rank recovers exactly its true donor
stress reading, with the sign and full physical strength. -/
theorem insertNativeHeldForm_donor {Lab Reg Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    {d a : ℕ} (w : Window Reg Lab Donor Copy n d a)
    (b : Basis (Fin n) ℝ (Eu n)) (source : S →L[ℝ] PencilStressCoordinates n) (v : N)
    (j : Donor) (y : Eu n) (s : S) :
    insertNativeHeldForm b source v (w.donorStrength j y • w.rank j y) s =
      (w.donorStrength j y * terminalDonorStressRead w b y j (source s)) • v := by
  rw [map_smul]
  change w.donorStrength j y • (insertNativeHeldForm b source v (w.rank j y) s) = _
  rw [insertNativeHeldForm_apply,smul_smul]
  rfl

end Insert

section Budget

variable {n d a J : ℕ} {Reg Lab Donor Copy S N : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup N] [NormedSpace ℝ N]
  {K Ω : Set (Eu n)} {initial : MainPacket.Event Lab d → ℝ}

def nativeDonorDiscrepancy (w : Window Reg Lab Donor Copy n d a) (j : Donor) (y : Eu n) : NativeHeldForm n :=
  normalizedNormalShapeRow w.μ w.old (w.donorColumn j) y - w.donorStrength j y • w.rank j y

/-- TB07 gives the actual native norm of the value and of its first
derivative at each observed point, in the same native coordinates. -/
theorem donorDiscrepancy_firstJet (w : Window Reg Lab Donor Copy n d a) (valid : w.Valid J K Ω initial)
    (hJ : 1 ≤ J) (j : Donor) (y : Eu n) (hy : y ∈ w.observations) :
    ‖nativeDonorDiscrepancy w j y‖ ≤ w.eOld*w.donorError j ∧
    ‖fderiv ℝ (nativeDonorDiscrepancy w j) y‖ ≤ w.eOld*w.donorError j ∧
    HasFDerivAt (nativeDonorDiscrepancy w j) (fderiv ℝ (nativeDonorDiscrepancy w j) y) y := by
  have bill := valid.donorRows j
  refine ⟨?_,?_,?_⟩
  · simpa only [nativeDonorDiscrepancy,nativeScale,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      bill.2.2 0 (Nat.zero_le _) y hy
  · have h1 := bill.2.2 1 hJ y hy
    simp only [nativeScale, one_pow, one_mul, norm_iteratedFDeriv_one] at h1
    exact h1
  · have hone : (1 : ℕ∞ω) ≤ J := by exact_mod_cast hJ
    exact ((bill.1.of_le hone).contDiffAt (valid.openDomain.mem_nhds (valid.observed hy))).differentiableAt_one.hasFDerivAt

/-- One finite basis entry, for comparison with a tested physical tensor
coordinate; arbitrary, nonorthonormal physical frames are allowed. -/
theorem donorDiscrepancy_twoVectors (w : Window Reg Lab Donor Copy n d a) (valid : w.Valid J K Ω initial)
    (j : Donor) (y : Eu n) (hy : y ∈ w.observations) (u v : Eu n) :
    ‖normalizedNormalShapeRow w.μ w.old (w.donorColumn j) y u v -
        w.donorStrength j y * w.rank j y u v‖ ≤ w.eOld*w.donorError j*‖u‖*‖v‖ := by
  let A := nativeDonorDiscrepancy w j y
  have paid : ‖A‖ ≤ w.eOld*w.donorError j := by
    simpa only [A,nativeDonorDiscrepancy,nativeScale,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      (valid.donorRows j).2.2 0 (Nat.zero_le _) y hy
  change ‖A u v‖ ≤ _
  exact ((A u).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((A.le_opNorm u).trans (mul_le_mul_of_nonneg_right paid (norm_nonneg u))) (norm_nonneg v))

def nativeDonorShapeBlock (w : Window Reg Lab Donor Copy n d a) (b : Basis (Fin n) ℝ (Eu n))
    (source : S →L[ℝ] PencilStressCoordinates n) (column : Donor → N) (y : Eu n) : S →L[ℝ] N :=
  ∑ j, insertNativeHeldForm b source (column j) (normalizedNormalShapeRow w.μ w.old (w.donorColumn j) y)

def modelDonorShapeBlock (w : Window Reg Lab Donor Copy n d a) (b : Basis (Fin n) ℝ (Eu n))
    (source : S →L[ℝ] PencilStressCoordinates n) (column : Donor → N) (y : Eu n) : S →L[ℝ] N :=
  ∑ j, insertNativeHeldForm b source (column j) (w.donorStrength j y • w.rank j y)

def donorShapeErrorPrice (w : Window Reg Lab Donor Copy n d a) (b : Basis (Fin n) ℝ (Eu n))
    (source : S →L[ℝ] PencilStressCoordinates n) (column : Donor → N) : ℝ :=
  ∑ j, ‖insertNativeHeldForm b source (column j)‖ * (w.eOld*w.donorError j)

theorem donorShapeErrorPrice_factor (w : Window Reg Lab Donor Copy n d a) (b : Basis (Fin n) ℝ (Eu n))
    (source : S →L[ℝ] PencilStressCoordinates n) (column : Donor → N) :
    donorShapeErrorPrice w b source column =
      w.eOld * ∑ j, ‖insertNativeHeldForm b source (column j)‖ * w.donorError j := by
  rw [donorShapeErrorPrice,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem modelDonorShapeBlock_reads (w : Window Reg Lab Donor Copy n d a) (b : Basis (Fin n) ℝ (Eu n))
    (source : S →L[ℝ] PencilStressCoordinates n) (column : Donor → N) (y : Eu n) (s : S) :
    modelDonorShapeBlock w b source column y s =
      ∑ j, (w.donorStrength j y*terminalDonorStressRead w b y j (source s)) • column j := by
  simp only [modelDonorShapeBlock,ContinuousLinearMap.sum_apply,insertNativeHeldForm_donor]

/-- Value and true derivative of the finite physical donor block
difference. The source chart and output axes are held fixed. -/
theorem nativeDonorShapeBlock_firstJet (w : Window Reg Lab Donor Copy n d a) (valid : w.Valid J K Ω initial)
    (hJ : 1 ≤ J) (b : Basis (Fin n) ℝ (Eu n)) (source : S →L[ℝ] PencilStressCoordinates n)
    (column : Donor → N) (y : Eu n) (hy : y ∈ w.observations) :
    let real := nativeDonorShapeBlock w b source column
    let model := modelDonorShapeBlock w b source column
    let bill := donorShapeErrorPrice w b source column
    ‖real y-model y‖ ≤ bill ∧ ‖fderiv ℝ (fun z => real z-model z) y‖ ≤ bill ∧
      HasFDerivAt (fun z => real z-model z) (fderiv ℝ (fun z => real z-model z) y) y := by
  intro real model bill
  let L := fun j => insertNativeHeldForm b source (column j)
  let output (z : Eu n) := ∑ j, L j (nativeDonorDiscrepancy w j z)
  have eqn : (fun z => real z-model z) = output := by
    funext z
    simp only [real,model,nativeDonorShapeBlock,modelDonorShapeBlock,output,L,nativeDonorDiscrepancy,map_sub,
      Finset.sum_sub_distrib]
  have budgets := fun j => donorDiscrepancy_firstJet w valid hJ j y hy
  have deriv : HasFDerivAt output (∑ j, (L j).comp (fderiv ℝ (nativeDonorDiscrepancy w j) y)) y := by
    apply HasFDerivAt.fun_sum
    intro j _
    exact (L j).hasFDerivAt.comp y (budgets j).2.2
  refine ⟨?_,?_,?_⟩
  · change ‖(fun z => real z-model z) y‖ ≤ bill
    rw [eqn]
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun j _ => ((L j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (budgets j).1 (norm_nonneg _))
  · rw [eqn,deriv.fderiv]
    apply (clm_opNorm_sum_le Finset.univ (fun j => L j ∘SL fderiv ℝ (nativeDonorDiscrepancy w j) y)).trans
    exact Finset.sum_le_sum fun j _ => ((L j).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (budgets j).2.1 (norm_nonneg _))
  · rw [eqn,deriv.fderiv]
    exact deriv

end Budget

section Complete

variable {n d a J : ℕ} {Reg Lab Donor Copy S N : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup N] [NormedSpace ℝ N]
  {K Ω : Set (Eu n)} {initial : MainPacket.Event Lab d → ℝ}

def physicalShapeJetAt (f : Eu n → S →L[ℝ] N) (y : Eu n) :
    (S →L[ℝ] N) × (Eu n →L[ℝ] S →L[ℝ] N) := (f y,fderiv ℝ f y)

/-- Assemble a true complete shape jet. The other output coordinates
have their own native value and derivative budgets. At a fixed-frame
point these include any cost of transferring a variable frame. -/
theorem nativeHeldStack_jetDistance (w : Window Reg Lab Donor Copy n d a) (valid : w.Valid J K Ω initial)
    (hJ : 1 ≤ J) (b : Basis (Fin n) ℝ (Eu n)) (source : S →L[ℝ] PencilStressCoordinates n)
    (column : Donor → N) (y : Eu n) (hy : y ∈ w.observations)
    (realOther modelOther : Eu n → S →L[ℝ] N) (otherBill : ℝ) :
    let model := fun z => modelOther z + modelDonorShapeBlock w b source column z
    let real := fun z => realOther z + nativeDonorShapeBlock w b source column z
    let diff := fun z => realOther z-modelOther z
    DifferentiableAt ℝ model y → DifferentiableAt ℝ diff y →
    ‖diff y‖ ≤ otherBill → ‖fderiv ℝ diff y‖ ≤ otherBill →
    dist (physicalShapeJetAt real y) (physicalShapeJetAt model y) ≤
      otherBill+donorShapeErrorPrice w b source column := by
  intro model real diff hm hd hv hdv
  let delta := fun z => nativeDonorShapeBlock w b source column z-modelDonorShapeBlock w b source column z
  obtain ⟨vShrink,dShrink,hdelt⟩ := nativeDonorShapeBlock_firstJet w valid hJ b source column y hy
  have hreal : real = fun z => model z + (diff z+delta z) := by
    funext z
    dsimp [real,model,diff,delta]
    abel
  have dre : HasFDerivAt real (fderiv ℝ model y+(fderiv ℝ diff y+fderiv ℝ delta y)) y := by
    rw [hreal]
    exact hm.hasFDerivAt.add (hd.hasFDerivAt.add hdelt)
  have hval : real y-model y = diff y + delta y := by rw [hreal]; dsimp only; abel
  have hder : fderiv ℝ real y-fderiv ℝ model y = fderiv ℝ diff y + fderiv ℝ delta y := by rw [dre.fderiv]; abel
  change max (dist (real y) (model y)) (dist (fderiv ℝ real y) (fderiv ℝ model y)) ≤ _
  have hvalDist : dist (real y) (model y) ≤ otherBill + donorShapeErrorPrice w b source column := by
    rw [dist_eq_norm, hval]
    exact (norm_add_le _ _).trans (add_le_add hv vShrink)
  have hderDist : dist (fderiv ℝ real y) (fderiv ℝ model y) ≤ otherBill + donorShapeErrorPrice w b source column := by
    with_unfolding_all
      calc
        dist (fderiv ℝ real y) (fderiv ℝ model y) = ‖fderiv ℝ real y - fderiv ℝ model y‖ :=
          @dist_eq_norm (Eu n →L[ℝ] S →L[ℝ] N) ContinuousLinearMap.toSeminormedAddCommGroup _ _
        _ = ‖fderiv ℝ diff y + fderiv ℝ delta y‖ := by rw [hder]
        _ ≤ ‖fderiv ℝ diff y‖ + ‖fderiv ℝ delta y‖ :=
          ContinuousLinearMap.opNorm_add_le (fderiv ℝ diff y) (fderiv ℝ delta y)
        _ ≤ otherBill + donorShapeErrorPrice w b source column := add_le_add hdv dShrink
  exact max_le hvalDist hderDist

/-- A fixed open-window radius can be paid by first bounding the sum of
the weighted physical row errors and then taking a sufficiently small
old-error parameter. Includes zero cost and an empty donor type. -/
theorem donorShapeErrorPrice_fit (w : Window Reg Lab Donor Copy n d a) (b : Basis (Fin n) ℝ (Eu n))
    (source : S →L[ℝ] PencilStressCoordinates n) (column : Donor → N)
    {ρ otherBill : ℝ} (hρ : 0<ρ) (other : otherBill ≤ ρ/2)
    (small : w.eOld ≤ (ρ/2)/(1+|∑ j, ‖insertNativeHeldForm b source (column j)‖*w.donorError j|))
    (nonneg : 0 ≤ w.eOld) : otherBill+donorShapeErrorPrice w b source column < ρ := by
  let K := ∑ j, ‖insertNativeHeldForm b source (column j)‖*w.donorError j
  have hs := (le_div_iff₀ (by positivity : 0 < 1+|K|)).mp small
  have ht : w.eOld*K < ρ/2 := by
    by_cases hz : w.eOld = 0
    · rw [hz,zero_mul]
      linarith
    · have hp : 0<w.eOld := lt_of_le_of_ne nonneg (Ne.symm hz)
      have hk := mul_le_mul_of_nonneg_left (le_abs_self K) nonneg
      nlinarith only [hs,hk,hp]
  rw [donorShapeErrorPrice_factor]
  change otherBill+w.eOld*K < ρ
  linarith

/-- Only the derivative of a moving insertion contributes to the discrepancy
beyond its frozen-frame bill at the observation. The vanishing at the
observation eliminates the term involving the derivative of the native row. -/
def movingDonorFrameRemainder (w : Window Reg Lab Donor Copy n d a)
    (b : Eu n → Basis (Fin n) ℝ (Eu n)) (source : Eu n → S →L[ℝ] PencilStressCoordinates n)
    (column : Eu n → Donor → N) (y z : Eu n) : S →L[ℝ] N :=
  ∑ j, (insertNativeHeldForm (b z) (source z) (column z j) -
    insertNativeHeldForm (b y) (source y) (column y j)) (nativeDonorDiscrepancy w j z)

private theorem flip_at_norm_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (u : F) : ‖L.flip u‖ ≤ ‖L‖*‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg L) (norm_nonneg u))
  intro v
  calc
    ‖L.flip u v‖ ≤ ‖L v‖*‖u‖ := (L v).le_opNorm u
    _ ≤ (‖L‖*‖v‖)*‖u‖ := mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg u)
    _ = (‖L‖*‖u‖)*‖v‖ := by ring

theorem movingDonorFrameRemainder_firstJet (w : Window Reg Lab Donor Copy n d a) (valid : w.Valid J K Ω initial)
    (hJ : 1 ≤ J) (b : Eu n → Basis (Fin n) ℝ (Eu n)) (source : Eu n → S →L[ℝ] PencilStressCoordinates n)
    (column : Eu n → Donor → N) (y : Eu n) (hy : y ∈ w.observations) :
    let L := fun (j : Donor) z => insertNativeHeldForm (b z) (source z) (column z j)
    (∀ j, DifferentiableAt ℝ (L j) y) →
    let R := movingDonorFrameRemainder w b source column y
    R y = 0 ∧ DifferentiableAt ℝ R y ∧
      ‖fderiv ℝ R y‖ ≤ ∑ j, ‖fderiv ℝ (L j) y‖*(w.eOld*w.donorError j) := by
  intro L smooth R
  have one (j : Donor) := donorDiscrepancy_firstJet w valid hJ j y hy
  have deriv : HasFDerivAt R (∑ j, (fderiv ℝ (L j) y).flip (nativeDonorDiscrepancy w j y)) y := by
    apply HasFDerivAt.fun_sum
    intro j _
    have term := ((smooth j).hasFDerivAt.sub_const (L j y)).clm_apply (one j).2.2
    simpa only [sub_self,ContinuousLinearMap.zero_comp,zero_add] using term
  refine ⟨?_,deriv.differentiableAt,?_⟩
  · simp [R,movingDonorFrameRemainder]
  · rw [deriv.fderiv]
    apply (clm_opNorm_sum_le Finset.univ (fun j => (fderiv ℝ (L j) y).flip (nativeDonorDiscrepancy w j y))).trans
    exact Finset.sum_le_sum fun j _ => (flip_at_norm_le _ _).trans
      (mul_le_mul_of_nonneg_left (one j).1 (norm_nonneg _))

/-- Identify the preceding remainder in the original physically moving
rows. It is exactly the difference of the moving and frozen donor errors
at every chart point, before differentiation. -/
theorem movingDonorFrameRemainder_eq (w : Window Reg Lab Donor Copy n d a)
    (b : Eu n → Basis (Fin n) ℝ (Eu n)) (source : Eu n → S →L[ℝ] PencilStressCoordinates n)
    (column : Eu n → Donor → N) (y z : Eu n) :
    nativeDonorShapeBlock w (b z) (source z) (column z) z -
      modelDonorShapeBlock w (b z) (source z) (column z) z =
    (nativeDonorShapeBlock w (b y) (source y) (column y) z -
      modelDonorShapeBlock w (b y) (source y) (column y) z) + movingDonorFrameRemainder w b source column y z := by
  simp only [nativeDonorShapeBlock,modelDonorShapeBlock,movingDonorFrameRemainder,
    nativeDonorDiscrepancy,ContinuousLinearMap.sub_apply,map_sub,Finset.sum_sub_distrib]
  abel

end Complete

section Spectral

open SignedPencilScratch
variable {V S N P ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [Fintype ι] [DecidableEq ι]

/-- The spectral row data retained at the physical time selected by
the actual shape jet. The time uses the same rational and constants
as the reference window for all nearby jets. -/
def HeldPhysicalSpectralMark (j : S ≃ₗ[ℝ] SymmetricSquare V) (e : Basis ι ℝ V)
    (C₀ C : S →L[ℝ] N) (σ : C₀.ker) (sign : ℝ) (guard : Set (StrongDual ℝ V))
    (q : ℚ) (k : ℝ) : Prop :=
  Function.Surjective C ∧ rankQKernelGraph C₀ C σ ∈ C.ker ∧
    ∃ ξ : StrongDual ℝ V, ∃ H : Matrix ι ι ℂ, ∃ U F : Matrix ι (Fin 2) ℂ,
      let Z := sqrtWeightedColumns (phaseImaginaryWeight H) U
      ξ ∈ guard ∧ finrank ℝ (mixedStressPencil j C ξ).ker = 2 ∧
      0 < sign*mixedStressCovector j ξ ξ (rankQKernelGraph C₀ C σ) ∧
      OpenedScalarCorrection e ξ H U F ∧ spectralRatio (gramCross Z) (gramDet Z) = quadraticSurd q ∧
      ∀ i l : ℕ, k/((i:ℝ)+1)^2 ≤ |((i:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z) +
        ((l:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)|

/-- Extract the usable ball in the norm on both entries of the shape
jet. Its constants and the rational are fixed before the nearby jet. -/
theorem heldSpectralMark_ball (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (u : StrongDual ℝ V)
    (D : P →L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (frame : Fin 2 → StrongDual ℝ V)
    (δ : ℝ) (guard : Set (StrongDual ℝ V))
    (win : FullShapeSpectralWindow j metric e C₀ d₀ u D σ sign frame δ guard) :
    ∃ ρ k : ℝ, ∃ q : ℚ, 0<ρ ∧ 0<k ∧
      ∀ jet : (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N), dist jet (C₀,d₀) ≤ ρ →
        HeldPhysicalSpectralMark j e C₀ jet.1 σ sign guard q k := by
  obtain ⟨p,r,Q,g,H,τ,q,L,R,η,ρ,μ,k,_,_,_,_,_,hρ,_,hk,window⟩ := win
  refine ⟨ρ,k,q,hρ,hk,?_⟩
  intro z hz
  obtain ⟨surj,correct,stress,_,_,_,along,atTime,atRatio,_,_,divisor,phase⟩ := window z hz ρ hρ le_rfl
  have atMark := along _ (Set.Ioo_subset_Icc_self atTime)
  obtain ⟨_,_,_,rank,signed,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,inside⟩ := atMark
  exact ⟨surj,stress,_,_,_,_,inside,rank,signed,phase,atRatio,divisor⟩

end Spectral

section Angular

open Coefficients.Continuation CriticalEmbedding.NewBatch07.Sublevel

variable {V S N P Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Same homogenized quadratics, test directions, reference stress and
strict floor at the physical operator. -/
def HeldMovingAngularTests (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ)
    (ψ : (S →L[ℝ] N) × Z → P) (z : Z) (rad : ℝ) (menu : Finset (ℕ × Z)) (order : ℕ) (floor : ℝ) : Prop :=
  (∀ x ∈ Metric.closedBall z rad,
    let ξ := chart (1,ψ (C,x))
    finrank ℝ (mixedStressPencil j C ξ).ker = 2 ∧
      0 < sign*mixedStressCovector j ξ ξ (rankQKernelGraph C₀ C σ)) ∧
    ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp chart.toLinearMap) = 1 →
      ∀ x ∈ Metric.closedBall z rad, ∃ h ∈ menu, h.1 ≤ order ∧
        floor < |iteratedFDeriv ℝ h.1 (fun t => Q (chart (1,ψ (C,t)))) x (fun _ => h.2)|

theorem heldMovingAngularTests_ball (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (p₀ : P)
    (ψ : (S →L[ℝ] N) × Z → P) (z : Z) (rad : ℝ) (menu : Finset (ℕ × Z)) (order : ℕ) (floor : ℝ)
    (held : MovingOrdinaryQuadraticFloorOn j C₀ chart σ sign p₀ ψ z rad menu order floor) :
    0<rad ∧ 0<floor ∧ ∃ ρ : ℝ, 0<ρ ∧ ∀ C : S →L[ℝ] N, dist C C₀ < ρ →
      HeldMovingAngularTests j C₀ C chart σ sign ψ z rad menu order floor := by
  obtain ⟨_,_,hrad,hc,near⟩ := held
  have guard : ∀ᶠ C in 𝓝 C₀, HeldMovingAngularTests j C₀ C chart σ sign ψ z rad menu order floor :=
    near.mono fun _ h => ⟨fun x hx => (h.2.2.1 x hx).2,h.2.2.2⟩
  obtain ⟨ρ,positive,inside⟩ := Metric.mem_nhds_iff.mp guard
  exact ⟨hrad,hc,ρ,positive,fun C hC => inside hC⟩

end Angular

section Physical

variable {n d a J : ℕ} {Reg Lab Donor Copy S N P Z ι : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Fintype ι] [DecidableEq ι]

/-- The reference first elects its genuine spectral branch and angular
menu. One absolute-in-the-later-window tolerance on the full jet suffices.
The model-to-reference distance is charged explicitly, allowing a model
already inside the open guard to be used without equality at its center. -/
theorem nativeHeldStack_stable_floors (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ (Eu n)) (C₀ : S →L[ℝ] N)
    (d₀ : Eu n →L[ℝ] S →L[ℝ] N) (u : StrongDual ℝ (Eu n)) (direction : P →L[ℝ] StrongDual ℝ (Eu n))
    (σ : C₀.ker) (sign : ℝ) (frame : Fin 2 → StrongDual ℝ (Eu n)) (δ : ℝ) (guard : Set (StrongDual ℝ (Eu n)))
    (win : FullShapeSpectralWindow j metric e C₀ d₀ u direction σ sign frame δ guard)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ (Eu n)) (p₀ : P)
    (ψ : (S →L[ℝ] N) × Z → P) (z : Z) (rad : ℝ) (menu : Finset (ℕ × Z)) (order : ℕ) (floor : ℝ)
    (angular : MovingOrdinaryQuadraticFloorOn j C₀ chart σ sign p₀ ψ z rad menu order floor) :
    ∃ ρ k : ℝ, ∃ q : ℚ, 0<ρ ∧ 0<k ∧ 0<rad ∧ 0<floor ∧
      ∀ (w : Window Reg Lab Donor Copy n d a) {K Ω : Set (Eu n)} {initial : MainPacket.Event Lab d → ℝ},
      w.Valid J K Ω initial → 1 ≤ J →
      ∀ (b : Basis (Fin n) ℝ (Eu n)) (source : S →L[ℝ] PencilStressCoordinates n) (column : Donor → N)
        (y : Eu n), y ∈ w.observations →
      ∀ (realOther modelOther : Eu n → S →L[ℝ] N) (otherBill : ℝ),
        let model := fun x => modelOther x + modelDonorShapeBlock w b source column x
        let real := fun x => realOther x + nativeDonorShapeBlock w b source column x
        let rem := fun x => realOther x-modelOther x
        DifferentiableAt ℝ model y → DifferentiableAt ℝ rem y →
        ‖rem y‖ ≤ otherBill → ‖fderiv ℝ rem y‖ ≤ otherBill →
        otherBill+donorShapeErrorPrice w b source column+dist (physicalShapeJetAt model y) (C₀,d₀) < ρ →
        HeldPhysicalSpectralMark j e C₀ (real y) σ sign guard q k ∧
          HeldMovingAngularTests j C₀ (real y) chart σ sign ψ z rad menu order floor := by
  obtain ⟨rs,k,q,hrs,hk,branch⟩ := heldSpectralMark_ball j metric e C₀ d₀ u direction σ sign frame δ guard win
  obtain ⟨hrad,hfloor,ra,hra,tests⟩ := heldMovingAngularTests_ball j C₀ chart σ sign p₀ ψ z rad menu order floor angular
  refine ⟨min rs ra,k,q,lt_min hrs hra,hk,hrad,hfloor,?_⟩
  intro w K Ω initial valid hJ b source column y hy realOther modelOther otherBill model real rem modelD remD val der small
  let actual := physicalShapeJetAt real y
  let reference := physicalShapeJetAt model y
  have pay : dist actual reference ≤ otherBill+donorShapeErrorPrice w b source column :=
    nativeHeldStack_jetDistance w valid hJ b source column y hy realOther modelOther otherBill modelD remD val der
  have close : dist actual (C₀,d₀) < min rs ra :=
    lt_of_le_of_lt ((dist_triangle actual reference (C₀,d₀)).trans (add_le_add pay le_rfl)) small
  have hfirst : dist (real y) C₀ ≤ dist actual (C₀,d₀) := le_max_left _ _
  exact ⟨branch actual (close.le.trans (min_le_left _ _)),tests _ (lt_of_le_of_lt hfirst (lt_of_lt_of_le close (min_le_right _ _)))⟩

end Physical

end CriticalEmbedding.Endpoint
