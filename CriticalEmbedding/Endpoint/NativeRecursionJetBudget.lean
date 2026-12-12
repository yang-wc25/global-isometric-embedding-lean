import CriticalEmbedding.Endpoint.NativeUniformKernelPrices
import CriticalEmbedding.Endpoint.NativeWhitenedMaterial
import CriticalEmbedding.Endpoint.NativeMaterialReceiverJets

/-!
# The price of the elected native transport history

The source parameter contains the original material center and both marked
null directions. One pivot is selected in the ordinary image before the
finite transport order. Buffer normalization adds an independent real
coordinate. Its closed unit interval, including zero, is priced before
sampling any lattice or evaluating any spatial observer.
-/
noncomputable section
open Set Filter Metric Matrix MvPolynomial Manifold Bundle
open scoped ContDiff Topology BigOperators Classical ComplexOrder MatrixOrder ComplexConjugate NNReal
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Phase1 CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P04 GlobalEmbedding.Paper GlobalEmbedding.Offline Convergence Convergence.Smoothing CriticalEmbedding.Installation
open PhysicalSiteSampling
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private theorem recursion_finite_margin {Z I : Type*} [TopologicalSpace Z] [Fintype I] [Nonempty I]
    (U K : Set Z) (op : IsOpen U) (compact : IsCompact K) (inside : K ⊆ U)
    (g : I → Z → ℝ) (cont : ∀ i, ContinuousOn (g i) U) (pos : ∀ i, ∀ p ∈ K, 0 < g i p) :
    ∃ O : Set Z, ∃ m > (0 : ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ ∀ p ∈ O, ∀ i, m < g i p := by
  classical
  have paid (i : I) : ∃ t > (0:ℝ), ∀ p ∈ K, t ≤ g i p := by
    by_cases ne : K.Nonempty
    · obtain ⟨p,hp,low⟩ := compact.exists_isMinOn ne ((cont i).mono inside)
      exact ⟨g i p,pos i p hp,isMinOn_iff.mp low⟩
    · exact ⟨1,zero_lt_one,fun p hp => False.elim (ne ⟨p,hp⟩)⟩
  choose t positive lower using paid
  obtain ⟨i₀,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset I) t Finset.univ_nonempty
  let V := fun i : I => U ∩ (g i) ⁻¹' Ioi (t i₀ / 2)
  have ov (i : I) : IsOpen (V i) := (cont i).isOpen_inter_preimage op isOpen_Ioi
  refine ⟨U ∩ ⋂ i, V i, t i₀ / 2, half_pos (positive i₀), op.inter (isOpen_iInter_of_finite ov),
    ?_, inter_subset_left, ?_⟩
  · intro q hq
    refine ⟨inside hq,mem_iInter.mpr (fun i => ⟨inside hq,?_⟩)⟩
    exact (half_lt_self (positive i₀)).trans_le ((least i (Finset.mem_univ i)).trans (lower i q hq))
  · intro q hq i
    exact (mem_iInter.mp hq.2 i).2

variable {n k : ℕ}
local notation "I₀" => Fin n
local notation "X₀" => E n
local notation "Y₀" => E (criticalDim n)
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "Mat" => Matrix I₀ I₀ ℂ
local notation "Column" => I₀ → MvPolynomial I₀ ℂ
local notation "Pos" => {r : ℝ // 0<r}

section Lists

/-- Buffer powers preserve the exact descending degree filtration, also
at zero buffer. The exponent belongs to the tail of the same history. -/
theorem normalizeHistory_graded (b : ℂ) (vs : List Column) (graded : GradedCoefficients vs) :
    GradedCoefficients (normalizeHistory b vs) := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨degree,tail⟩ := graded
    refine ⟨?_,ih tail⟩
    intro i
    change ((b^vs.length) • v i).totalDegree≤3*(normalizeHistory b vs).length
    rw [normalizeHistory_length]
    exact (totalDegree_smul_le _ _).trans (degree i)

/-- Every member of the same physical normalized list fits the fixed
Cartesian box. The degree bound is obtained before the member is chosen. -/
theorem normalizeHistory_member_degree (b : ℂ) (vs : List Column) (s : ℕ)
    (len : vs.length=s+1) (graded : GradedCoefficients vs) (f : Column)
    (mem : f∈normalizeHistory b vs) : RowDegree (3*s) f := by
  obtain ⟨u,rfl⟩ := List.mem_iff_get.mp mem
  have count : (normalizeHistory b vs).length≤s+1 := by rw [normalizeHistory_length,len]
  exact fun a => receiver_transport_cap (normalizeHistory b vs) (normalizeHistory_graded b vs graded) s count u a

/-- Scalar or chirp row of one actual normalized material column. -/
def recursionPolynomial {P : Type*} (H : P → Mat) (f : P → Column)
    (a : Option I₀) (i : I₀) (q : P) : MvPolynomial I₀ ℂ :=
  match a with
  | none => f q i
  | some l => envelopeRow 1 (H q) l (f q i)

theorem recursionPolynomial_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (U : Set P) (H : P → Mat) (sh : ∀ i j,ContDiffOn ℝ ∞ (fun q => H q i j) U)
    (f : P → Column) (sf : SmoothColumnOn U f) (a : Option I₀) (i : I₀) :
    SmoothCoefficientsOn U (recursionPolynomial H f a i) := by
  cases a with
  | none => exact sf i
  | some l => exact materialEnvelope_regular U H (fun q => f q i) sh (sf i) l

/-- All derivatives in the joint parameter (in particular center and
buffer), on all monomials of the column and chirp boxes, have a common
price. A positive shrinking scale for physical material coordinates can
be inserted after the purchase with its exact power. -/
theorem exists_recursion_coefficient_price {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (U K : Set P) (op : IsOpen U) (compact : IsCompact K) (inside : K⊆U)
    (H : P → Mat) (sh : ∀ i j,ContDiffOn ℝ ∞ (fun q => H q i j) U)
    (fs : List (P → Column)) (sf : ∀ f∈fs,SmoothColumnOn U f) (N «D» : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ f∈fs,∀ a i,∀ h : I₀ → Fin («D»+2),∀ j≤N,∀ q∈K,
      let row := fun t => (recursionPolynomial H f a i t).coeff (boundedMomentExponent («D»+1) h)
      ‖iteratedFDeriv ℝ j row q‖≤C ∧ ∀ v : Pos,∀ o : P,
        (v:ℝ)^j*‖iteratedFDeriv ℝ j (fun y => row ((v:ℝ)⁻¹ • (y-o))) (o+(v:ℝ) • q)‖≤C := by
  classical
  let A := Fin fs.length × Option I₀ × I₀
  have pay (t : A) := compact_cartesian_jet_fee (boundedMomentExponent (σ:=I₀) («D»+1))
    K compact inside op (recursionPolynomial H (fs.get t.1) t.2.1 t.2.2)
    (recursionPolynomial_smooth U H sh _ (sf _ (List.get_mem fs t.1)) t.2.1 t.2.2) N
  choose costs nonneg buy using pay
  let C := ∑ t : A,costs t
  refine ⟨C,Finset.sum_nonneg (fun t _ => nonneg t),?_⟩
  intro f hf a i h j hj q hq row
  obtain ⟨u,eq⟩ := List.mem_iff_get.mp hf
  let t : A := (u,a,i)
  have leaf := buy t h j hj q hq
  have le : costs t≤C := Finset.single_le_sum (fun t _ => nonneg t) (Finset.mem_univ t)
  have rowEq : recursionPolynomial H (fs.get u) a i=recursionPolynomial H f a i := by rw [eq]
  dsimp only [t] at leaf
  rw [rowEq] at leaf
  exact ⟨leaf.1.trans le,fun v o => (leaf.2 v o).trans le⟩

end Lists

section Materials

variable {S M Z : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable («D» : NormalMeanChart S k F e σ) {o : E n} (c : KernelAtlasChart «D».row («D».row o).ker o)

/-- The original smooth family of ordinary physical marks on a patch.
The two right covectors, two left stresses and Hessian are coordinates of
the same sample at its actual center. -/
structure OrdinaryRecursionMaterial (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  domain : Set Z
  opened : IsOpen domain
  center : Z → X₀
  frequency : Z → StrongDual ℝ X₀
  rightMark : Z → Fin 2 → StrongDual ℝ X₀
  leftMark : Z → Fin 2 → S
  hessian : Z → Mat
  center_inside : MapsTo center domain c.domain
  center_smooth : ContDiffOn ℝ ∞ center domain
  frequency_smooth : ContDiffOn ℝ ∞ frequency domain
  right_smooth : ∀ i,ContDiffOn ℝ ∞ (fun p => rightMark p i) domain
  left_smooth : ∀ i,ContDiffOn ℝ ∞ (fun p => leftMark p i) domain
  hessian_smooth : ∀ i j,ContDiffOn ℝ ∞ (fun p => hessian p i j) domain
  sample : ∀ p∈domain,NativePhysicalSampleAt «D».stress («D».metric (center p)) (e₀).toBasis
    («D».row (center p)) (fderiv ℝ «D».row (center p)) (frequency p) (rightMark p) (leftMark p) (hessian p)
  ordinary : ∀ p∈domain,Module.finrank ℝ (mixedStressPencil «D».stress («D».row (center p)) (frequency p)).ker=2

namespace OrdinaryRecursionMaterial
variable {«D» c} (T : OrdinaryRecursionMaterial «D» c Z) {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (basis : Module.Basis κ ℝ («D».row o).ker)

def arrays (p : Z) : PrimaryStressArrays n κ :=
  physicalStressArrays «D».stress (F ∘ (e.symm : X₀ → M)) (nativeGraphRows «D» c basis (T.center p)) (T.frequency p)

def symbol (p : Z) := Complex.I • (T.arrays basis p).carrier (T.center p)

def left (p : Z) : Matrix (Fin 2) κ ℂ := fun i a => (nativeGraphLeft «D» c basis (T.leftMark p) i a:ℂ)

def projected (p : Z) := nativeProjectedColumn (T.hessian p) (T.center p) (T.arrays basis p).direction
  (T.left basis p) (nativeRightColumn (T.rightMark p))

/-- The finite divisor condition is imposed on the actual whitened pair.
It is a property of the angular chart through this order. -/
def Divisors (s : ℕ) (p : Z) : Prop :=
  ∀ i≤3*s+n,∀ j≤3*s+n,
    let C := T.projected basis p
    ((i:ℝ)+1)*spectralPlus (gramCross C) (gramDet C)+
      ((j:ℝ)+1)*spectralMinus (gramCross C) (gramDet C)≠0

def coframe (p : Z) (hp : p∈T.domain) := physicalCoframe (T.hessian p) (T.sample p hp).2.2.1
  (T.sample p hp).2.2.2.2.1

def operator (p : Z) (hp : p∈T.domain) :=
  ((T.arrays basis p).inCoframe (T.coframe p hp) (nativeRoot (T.hessian p))).operators 1
    (whitenedHessian (T.hessian p)) (T.coframe p hp (T.center p))

-- Keep the chosen material and both pivot matrices in the declared
-- telescope, independently of inference of the complement matrix.
def sectionAt (T : OrdinaryRecursionMaterial «D» c Z)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
    (cols : Matrix (Fin n) τ ℂ) (p : Z) : Matrix (Fin n) κ ℂ :=
  pivotComplement (κ := κ) (ν := Fin n) (τ := τ) probe cols (symbol T basis p)

def history (T : OrdinaryRecursionMaterial «D» c Z)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
    (cols : Matrix (Fin n) τ ℂ)
    (s : ℕ) (p : Z) (hp : p∈T.domain) : List Column :=
  transportCoefficients (T.operator basis p hp) (T.symbol basis p) (T.left basis p)
    (nativeRightColumn (T.rightMark p)) 1 (T.projected basis p) s (sectionAt T basis probe cols p)

/-- The buffer parameter is an independent real coordinate, so the
polynomials and their material derivatives can be evaluated through zero. -/
def bufferedRows (T : OrdinaryRecursionMaterial «D» c Z)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
    (cols : Matrix (Fin n) τ ℂ)
    (s : ℕ) : List ((Z × ℝ) → Column) :=
  let Q := fun q : Z × ℝ => nativeWhitenedOperator (T.hessian q.1) (T.center q.1)
    (T.arrays basis q.1).carrier (T.arrays basis q.1).connection (T.arrays basis q.1).direction (q.2:ℂ)
  materialCoefficients Q (fun q => sectionAt T basis probe cols q.1) (fun q => T.left basis q.1)
    (fun q => nativeRightColumn (T.rightMark q.1)) 1 (fun q => T.projected basis q.1) (fun q => (q.2:ℂ)) s

theorem bufferedRows_read (T : OrdinaryRecursionMaterial «D» c Z)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
    (cols : Matrix (Fin n) τ ℂ)
    (s : ℕ) (p : Z) (hp : p∈T.domain) (b : ℝ) :
    (T.bufferedRows basis probe cols s).map (fun f => f (p,b))=
      normalizeHistory (b:ℂ) (T.history basis probe cols s p hp) :=
  native_whitened_same_physical_list (Z := Z × ℝ) (κ := κ) (ν := Fin n)
    (fun q : Z × ℝ => T.hessian q.1) (fun q => T.center q.1)
    (fun q => (T.arrays basis q.1).carrier) (fun q => (T.arrays basis q.1).connection)
    (fun q => (T.arrays basis q.1).direction) (fun q => sectionAt T basis probe cols q.1)
    (fun q => T.left basis q.1) (fun q => nativeRightColumn (T.rightMark q.1)) (fun q => (q.2:ℂ)) s (p,b)
    (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1

/-- Same-section physical cancellation and grading. The inverse acts
only on the original carrier image. -/
theorem history_equations (T : OrdinaryRecursionMaterial «D» c Z)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
    (cols : Matrix (Fin n) τ ℂ)
    (sub : c.domain⊆«D».domain)
    (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n)
    (s : ℕ) (p : Z) (hp : p∈T.domain) (reserve : T.Divisors basis s p)
    (sec : ∀ y∈(T.symbol basis p).mulVecLin.range,
      T.symbol basis p *ᵥ (sectionAt T basis probe cols p *ᵥ y)=y) :
    let vs := T.history basis probe cols s p hp
    vs.length=s+1 ∧ GradedCoefficients vs ∧ CoefficientsVanish (T.operator basis p hp) vs := by
  let z := T.center p
  have hz := T.center_inside hp
  let frame := nativeGraphFrame «D» c basis z hz
  have eqRows := nativeGraphRows_same «D» c basis z hz
  have sm := T.sample p hp
  have eqLeft := nativeGraphLeft_same «D» c basis z hz (T.leftMark p) (fun i => (sm.2.1 i).1)
  have pair := nativeGraph_projected_pair «D» c basis sub z hz (T.frequency p) (T.rightMark p)
    (T.leftMark p) (T.hessian p) sm
  let R := sectionAt T basis probe cols p
  have sectionEq : ∀ y∈(Complex.I • physicalKernelSymbol «D».stress (materialKernelRows «D» z frame)
    (T.frequency p) z).mulVecLin.range, (Complex.I • physicalKernelSymbol «D».stress
      (materialKernelRows «D» z frame) (T.frequency p) z) *ᵥ (R *ᵥ y)=y := by
    rw [← eqRows]
    exact sec
  have result := ordinary_whitened_physical_trace_with_section «D» s z (sub hz) (T.frequency p) (T.rightMark p)
    (T.leftMark p) (T.hessian p) sm frame (normalChart_cokernel_dimension «D» z (sub hz) balance)
    (T.ordinary p hp) R sectionEq (by
      intro i hi j hj
      rw [←pair.2.2.1,←pair.2.2.2]
      exact reserve i hi j hj)
  let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row z) frame
    (T.leftMark p) (fun i => (sm.2.1 i).1) i a:ℂ)
  have leftEq : T.left basis p=L := by
    ext i a
    exact congrArg Complex.ofReal (congrFun (congrFun eqLeft i) a)
  have actual := And.intro result.1 (And.intro result.2.1 result.2.2.1)
  dsimp only [history,operator,symbol,arrays,physicalStressArrays,PrimaryStressArrays.inCoframe,
    PrimaryStressArrays.operators,coframe]
  rw [eqRows,leftEq,show T.projected basis p=_ from pair.1]
  exact actual

end OrdinaryRecursionMaterial
end Materials

section BufferedPurchase

variable {S M Z : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable {«D» : NormalMeanChart S k F e σ} {o : E n} {c : KernelAtlasChart «D».row («D».row o).ker o}
namespace OrdinaryRecursionMaterial
variable (T : OrdinaryRecursionMaterial «D» c Z) {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (basis : Module.Basis κ ℝ («D».row o).ker)
private theorem recurse_material_fst {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω O : Set Z} (inside : O⊆Ω)
    {f : Z → E} (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (fun q : Z × P => f q.1) (O ×ˢ univ) :=
  hf.comp contDiffOn_fst (fun (q : Z × P) (hq : q∈O ×ˢ univ) => inside hq.1)

private theorem recurse_lift_observer {Ω O : Set Z} (inside : O⊆Ω) (V : Set X₀)
    {f : Z × X₀ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ω ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun q : (Z × ℝ) × X₀ => f (q.1.1,q.2)) ((O ×ˢ univ) ×ˢ V) := by
  exact hf.comp ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk contDiffOn_snd)
    (fun (q : (Z × ℝ) × X₀) (hq : q∈(O ×ˢ univ) ×ˢ V) => ⟨inside hq.1.1,hq.2⟩)

/-- Joint regularity in the original mark and an independent real
buffer. The actual matrix rows are differentiated in their observation
argument before insertion at the moving center. -/
theorem bufferedRows_smooth (T : OrdinaryRecursionMaterial «D» c Z)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
    (cols : Matrix (Fin n) τ ℂ)
    (sub : c.domain⊆«D».domain)
    (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : X₀ → M)) «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X₀ → M)) x))
    (U : Set Z) (V : Set X₀) (ou : IsOpen U) (ov : IsOpen V) (within : U⊆T.domain)
    (centers : MapsTo (fun p => nativeForwardPoint (T.hessian p) (T.center p)) U V)
    (observers : ∀ p∈U,∀ y∈V,nativeBackPoint (T.hessian p) y∈«D».domain)
    (unit : ∀ p∈U,(probe*T.symbol basis p*cols).det≠0)
    (s : ℕ) (reserve : ∀ p∈U,T.Divisors basis s p) :
    ∀ f : (Z × ℝ) → Column, f ∈ T.bufferedRows basis probe cols s →SmoothColumnOn (U ×ˢ (univ : Set ℝ)) f := by
  let H := fun q : Z × ℝ => T.hessian q.1
  let z := fun q : Z × ℝ => T.center q.1
  let A := fun q : Z × ℝ => T.arrays basis q.1
  let L := fun q : Z × ℝ => T.left basis q.1
  let B := fun q : Z × ℝ => nativeRightColumn (T.rightMark q.1)
  let b := fun q : Z × ℝ => (q.2:ℂ)
  let O := U ×ˢ (univ : Set ℝ)
  have positive (q : Z × ℝ) (hq : q∈O) :
      (twoColumnGram (nativeProjectedColumn (H q) (z q) (A q).direction (L q) (B q))).PosDef :=
    (nativeGraph_projected_pair «D» c basis sub _ (T.center_inside (within hq.1)) _ _ _ _ (T.sample _ (within hq.1))).2.1
  have sm := native_whitened_material_smooth (Z := Z × ℝ) (κ := κ) (ν := Fin n) (τ := τ)
    O (ou.prod isOpen_univ) «D».domain V ov s H z
    (fun q => (A q).carrier) (fun q => (A q).connection) (fun q => (A q).direction) probe cols L B b
    (fun i j => recurse_material_fst within (T.hessian_smooth i j))
    (recurse_material_fst within T.center_smooth)
    (fun q hq => (T.sample _ (within hq.1)).2.2.1)
    (fun q hq => (T.sample _ (within hq.1)).2.2.2.2.1)
    (fun q hq => centers hq.1) (fun q hq => observers _ hq.1)
    (fun a i => recurse_lift_observer within _ (nativeGraphSymbol_joint «D» c basis T.domain T.center
      T.frequency T.center_smooth T.center_inside T.frequency_smooth a i))
    (fun a i => recurse_lift_observer within _ (nativeGraphConnection_joint «D» c basis T.domain T.center
      T.center_smooth T.center_inside _ hG imm a i))
    (fun l a i => recurse_lift_observer within _ (nativeGraphSymbol_joint «D» c basis T.domain T.center
      (fun _ => InnerProductSpace.toDual ℝ X₀ (e₀ l)) T.center_smooth T.center_inside contDiffOn_const a i))
    (fun a i => recurse_material_fst within (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (nativeGraphLeft_smooth «D» c basis T.domain T.leftMark T.left_smooth a i)))
    (fun i => recurse_material_fst within (nativeRightColumn_smoothOn T.domain T.rightMark T.right_smooth i))
    (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_snd)
    (fun q hq => unit _ hq.1) positive (fun q hq => reserve _ hq.1)
  exact sm s le_rfl

/-- This jet is the derivative in the joint material and buffer
variables; in particular it covers the center directions encoded in
the material parameter. It uses the actual finite physical list. -/
def BufferCoefficientPrice (T : OrdinaryRecursionMaterial «D» c Z)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
    (cols : Matrix (Fin n) τ ℂ)
    (s N : ℕ) (K : Set Z) (C : ℝ) : Prop :=
  ∀ f : (Z × ℝ) → Column, f ∈ T.bufferedRows basis probe cols s →∀ a i,∀ h : I₀ → Fin (3*s+2),
    ∀ j≤N,∀ p∈K,∀ b∈Icc (0:ℝ) 1,
    let row := fun t : Z × ℝ => (recursionPolynomial (fun q => whitenedHessian (T.hessian q.1)) f a i t).coeff
      (boundedMomentExponent (3*s+1) h)
    ‖iteratedFDeriv ℝ j row (p,b)‖≤C ∧ ∀ v : Pos,∀ y : Z × ℝ,
      (v:ℝ)^j*‖iteratedFDeriv ℝ j (fun x => row ((v:ℝ)⁻¹ • (x-y))) (y+(v:ℝ) • (p,b))‖≤C

/-- The finite nonresonance test is made on the original compact
material set. Its positive minimum gives an open material collar at
that order. The argument uses no measure-zero exclusion at observers. -/
theorem exists_divisor_collar (sub : c.domain⊆«D».domain)
    (U K : Set Z) (op : IsOpen U) (within : U⊆T.domain)
    (compact : IsCompact K) (inside : K⊆U) (s : ℕ) (avoid : ∀ p∈K,T.Divisors basis s p) :
    ∃ O : Set Z,∃ margin > (0:ℝ),IsOpen O ∧ K⊆O ∧ O⊆U ∧
      ∀ p∈O,∀ i≤3*s+n,∀ j≤3*s+n,
        let A := T.projected basis p
        margin < |((i:ℝ)+1)*spectralPlus (gramCross A) (gramDet A)+
          ((j:ℝ)+1)*spectralMinus (gramCross A) (gramDet A)| := by
  classical
  let C := T.projected basis
  have reg (i a) : ContDiffOn ℝ ∞ (fun p => C p i a) T.domain :=
    nativeProjectedColumn_smoothOn T.domain «D».domain T.hessian T.center
      (fun p => (T.arrays basis p).direction) (T.left basis) (fun p => nativeRightColumn (T.rightMark p))
      T.hessian_smooth T.center_smooth (fun p hp => sub (T.center_inside hp))
      (fun p hp => (T.sample p hp).2.2.1) (fun p hp => (T.sample p hp).2.2.2.2.1)
      (fun l a i => nativeGraphSymbol_joint «D» c basis T.domain T.center
        (fun _ => InnerProductSpace.toDual ℝ X₀ (e₀ l)) T.center_smooth T.center_inside contDiffOn_const a i)
      (fun a i => Complex.ofRealCLM.contDiff.comp_contDiffOn (nativeGraphLeft_smooth «D» c basis T.domain
        T.leftMark T.left_smooth a i)) (nativeRightColumn_smoothOn T.domain T.rightMark T.right_smooth) i a
  have branches := physical_branches_smooth (U := C) reg (fun p hp =>
    (nativeGraph_projected_pair «D» c basis sub _ (T.center_inside hp) _ _ _ _ (T.sample p hp)).2.1)
  let I := Fin (3*s+n+1) × Fin (3*s+n+1)
  let g (i : I) (p : Z) := |((i.1.val:ℝ)+1)*spectralPlus (gramCross (C p)) (gramDet (C p))+
    ((i.2.val:ℝ)+1)*spectralMinus (gramCross (C p)) (gramDet (C p))|
  have cont (i : I) : ContinuousOn (g i) U :=
    (((continuousOn_const.mul branches.1.continuousOn).add
      (continuousOn_const.mul branches.2.continuousOn)).abs).mono within
  obtain ⟨O,margin,hm,opened,ko,ou,lower⟩ := recursion_finite_margin U K op compact inside g cont
    (fun i p hp => abs_pos.mpr (avoid p hp i.1 (Nat.le_of_lt_succ i.1.isLt)
      i.2 (Nat.le_of_lt_succ i.2.isLt)))
  refine ⟨O,margin,hm,opened,ko,ou,?_⟩
  intro q hq i hi j hj
  exact lower q hq (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩)

/-- One compact purchase supplies coefficient derivatives and the
observer estimates through independent orders N and J. The actual
angular window must avoid the finite divisors through s. Buffer zero
is a genuine endpoint of the purchase. -/
theorem exists_buffered_history_price (T : OrdinaryRecursionMaterial «D» c Z)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (basis : Module.Basis κ ℝ («D».row o).ker)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
    (cols : Matrix (Fin n) τ ℂ)
    (sub : c.domain⊆«D».domain)
    (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n)
    (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : X₀ → M)) «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X₀ → M)) x))
    (U : Set Z) (V : Set X₀) (ou : IsOpen U) (ov : IsOpen V) (within : U⊆T.domain)
    (centers : MapsTo (fun p => nativeForwardPoint (T.hessian p) (T.center p)) U V)
    (observers : ∀ p∈U,∀ y∈V,nativeBackPoint (T.hessian p) y∈«D».domain)
    (unit : ∀ p∈U,(probe*T.symbol basis p*cols).det≠0)
    (sec : ∀ p∈U,∀ y∈(T.symbol basis p).mulVecLin.range,
      T.symbol basis p *ᵥ (sectionAt T basis probe cols p *ᵥ y)=y)
    (K : Set Z) (compact : IsCompact K) (inside : K⊆U)
    (s J N : ℕ) (reserve : ∀ p∈U,T.Divisors basis s p) :
    ∃ A : ℝ,0≤A ∧ ∃ C : ℝ,0≤C ∧ T.BufferCoefficientPrice basis probe cols s N K C ∧
      ∀ p∈K,∀ hp : p∈T.domain,
        let vs := T.history basis probe cols s p hp
        vs.length=s+1 ∧ CoefficientsVanish (T.operator basis p hp) vs ∧
          ∀ b∈Icc (0:ℝ) 1,∀ Y : X₀,PrimaryColumnJets J 1 (whitenedHessian (T.hessian p))
            Y b vs (A*(1+‖Y‖)^(3*s+1)) := by
  let O := U ×ˢ (univ : Set ℝ)
  let Kb := K ×ˢ Icc (0:ℝ) 1
  let fs := T.bufferedRows basis probe cols s
  let H := fun q : Z × ℝ => whitenedHessian (T.hessian q.1)
  have openO : IsOpen O := ou.prod isOpen_univ
  have ck : IsCompact Kb := compact.prod isCompact_Icc
  have ko : Kb⊆O := fun q hq => ⟨inside hq.1,mem_univ _⟩
  have sm := T.bufferedRows_smooth basis probe cols sub hG imm U V ou ov within centers observers unit s reserve
  have hH (i j : I₀) : ContDiffOn ℝ ∞ (fun q => H q i j) O :=
    recurse_material_fst within (whitenedHessian_material_entries T.hessian T.domain T.hessian_smooth
      (fun p hp => (T.sample p hp).2.2.1) (fun p hp => (T.sample p hp).2.2.2.2.1) i j)
  obtain ⟨A,hA,rows⟩ := compact_column_spatial_jet Kb ck fs H 1 J (3*s)
    (fun f hf i e => (sm f hf i e).mono ko) (fun i j => (hH i j).mono ko)
  obtain ⟨C,hC,coeff⟩ := exists_recursion_coefficient_price O Kb openO ck ko H hH fs sm N (3*s)
  refine ⟨A,hA,C,hC,?_,?_⟩
  · intro f hf a i h j hj p hp b hb
    exact coeff f hf a i h j hj (p,b) ⟨hp,hb⟩
  · intro p hp hd vs
    have facts := T.history_equations basis probe cols sub balance s p hd (reserve p (inside hp)) (sec p (inside hp))
    refine ⟨facts.1,facts.2.2,?_⟩
    intro b hb Y f hf i
    have graded := normalizeHistory_member_degree (b:ℂ) vs s facts.1 facts.2.1 f hf
    have same := T.bufferedRows_read basis probe cols s p hd b
    change fs.map (fun g => g (p,b))=normalizeHistory (b:ℂ) vs at same
    rw [←same] at hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact rows g hg (p,b) ⟨hp,hb⟩ graded Y i

end OrdinaryRecursionMaterial
end BufferedPurchase

section GaussianRead

/-- The Gaussian damping is measured at the original physical offset.
The normalized observer has the additional square-root-of-two factor. -/
theorem primaryNormalized_damping (H : Mat) (sym : H.transpose=H)
    (pos : (phaseImaginaryWeight H).PosDef) (z x : X₀) (d : ℝ) :
    let W := physicalCoframe H sym pos
    ‖primaryNormalized 1 (W z) d (W x)‖^2=4*primaryDamping H (primaryOffset z d x) := by
  intro W
  have read : primaryOffset (W z) d (W x)=W (primaryOffset z d x) := by
    simp only [primaryOffset,map_smul,map_sub]
  have damp : ‖W (primaryOffset z d x)‖^2=2*primaryDamping H (primaryOffset z d x) :=
    physicalCoframe_damping H sym pos _
  rw [primaryNormalized,mul_one,read,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),damp]
  ring

/-- Keep a Gaussian half after paying every polynomial observer jet of
one normalized column or its chirp row. The multiplicative weight is
the modulus of the true carrier on the original ray. -/
theorem damped_primaryColumn_observation (H : Mat) (sym : H.transpose=H)
    (pos : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X₀)
    (z x : X₀) (d b : ℝ) (vs : List Column) (J s : ℕ) (A : ℝ) (hA : 0≤A) :
    let W := physicalCoframe H sym pos
    let Y := primaryNormalized 1 (W z) d (W x)
    let deg := 3*s+1
    PrimaryColumnJets J 1 (whitenedHessian H) Y b vs (A*(1+‖Y‖)^deg) →
    ∀ f∈normalizeHistory (b:ℂ) vs,∀ a i,∀ j≤J,
      let read := fun y : X₀ => MvPolynomial.eval (fun t => (y t:ℂ))
        (recursionPolynomial (fun _ : Unit => whitenedHessian H) (fun _ => f) a i ())
      ‖primaryCarrier H ξ z d x‖ * ‖iteratedFDeriv ℝ j read Y‖ ≤
        A*((deg.factorial:ℝ)*Real.exp 3)*Real.exp (-(primaryDamping H (primaryOffset z d x))/2) := by
  intro W Y deg cols f hf a i j hj read
  have jet : SpatialObserverJet J Y read (A*(1+‖Y‖)^deg) := by
    cases a with
    | none => exact (cols f hf i).1
    | some l => exact (cols f hf i).2 l
  have deriv : ‖iteratedFDeriv ℝ j read Y‖≤A*(1+‖Y‖)^deg := by
    simpa only [rayUnit,one_pow,one_mul] using jet.budget.2.2 j hj Y (mem_singleton _)
  have sq : ‖Y‖^2=4*primaryDamping H (primaryOffset z d x) := primaryNormalized_damping H sym pos z x d
  have absorb := GaussianPrimary.absorb_gaussian_power deg (by norm_num : (0:ℝ)<1/4) ‖Y‖ (norm_nonneg _)
  have exactExponent : -(1/4:ℝ)*‖Y‖^2= -primaryDamping H (primaryOffset z d x) := by linarith
  have halfExponent : -((1/4:ℝ)/2)*‖Y‖^2= -(primaryDamping H (primaryOffset z d x))/2 := by linarith
  rw [exactExponent,halfExponent,show 1+1/(2*(1/4:ℝ))=3 by norm_num] at absorb
  rw [primaryCarrier_norm]
  calc
    _ ≤ Real.exp (-primaryDamping H (primaryOffset z d x))*(A*(1+‖Y‖)^deg) :=
      mul_le_mul_of_nonneg_left deriv (Real.exp_pos _).le
    _ = A*((1+‖Y‖)^deg*Real.exp (-primaryDamping H (primaryOffset z d x))) := by ring
    _ ≤ A*((deg.factorial:ℝ)*Real.exp 3*Real.exp (-(primaryDamping H (primaryOffset z d x))/2)) :=
      mul_le_mul_of_nonneg_left absorb hA
    _ = _ := by ring

end GaussianRead

section Lattice

variable {S M Z Θ V : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable {«D» : NormalMeanChart S k F e σ} {o : E n} {c : KernelAtlasChart «D».row («D».row o).ker o}
namespace OrdinaryRecursionMaterial
variable (T : OrdinaryRecursionMaterial «D» c Z) {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (basis : Module.Basis κ ℝ («D».row o).ker)

structure ImageWindow {τ : Type*} [Fintype τ] [DecidableEq τ]
    (probe : Matrix τ κ ℂ) (cols : Matrix I₀ τ ℂ) where
  parameters : Set Z
  observers : Set X₀
  openParameters : IsOpen parameters
  openObservers : IsOpen observers
  inside : parameters⊆T.domain
  centers : MapsTo (fun p => nativeForwardPoint (T.hessian p) (T.center p)) parameters observers
  rays : ∀ p∈parameters,∀ y∈observers,nativeBackPoint (T.hessian p) y∈«D».domain
  det : ∀ p∈parameters,(probe*T.symbol basis p*cols).det≠0
  inverse_image : ∀ p∈parameters,∀ y∈(T.symbol basis p).mulVecLin.range,
    T.symbol basis p *ᵥ (sectionAt T basis probe cols p *ᵥ y)=y

/-- Elect a single pivot and observation window using the original
ordinary rank. Neither of them depends on the transport order or buffer. -/
theorem exists_imageWindow (sub : c.domain⊆«D».domain)
    (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n) (p₀ : Z) (hit : p₀∈T.domain) :
    let rank := Module.finrank ℂ (T.symbol basis p₀).mulVecLin.range
    ∃ (probe : Matrix (Fin rank) κ ℂ) (cols : Matrix I₀ (Fin rank) ℂ)
      (W : T.ImageWindow basis probe cols),p₀∈W.parameters := by
  obtain ⟨_,probe,cols,U,ou,here,within,unit,_,sec⟩ := exists_ordinary_material_pivot «D» c basis sub balance
    T.domain T.opened T.center T.frequency T.center_smooth T.center_inside T.frequency_smooth
    T.rightMark T.leftMark T.hessian T.sample T.ordinary p₀ hit
  obtain ⟨A,B,oa,ob,ha,ai,centers,observations⟩ := exists_native_whitened_window U ou «D».domain «D».openDomain
    T.hessian T.center (fun i j => (T.hessian_smooth i j).mono within) (T.center_smooth.mono within)
    (fun p hp => (T.sample p (within hp)).2.2.1) (fun p hp => (T.sample p (within hp)).2.2.2.2.1)
    p₀ here (sub (T.center_inside hit))
  exact ⟨probe,cols,⟨A,B,oa,ob,ai.trans within,centers,observations,
    fun p hp => unit p (ai hp),fun p hp => sec p (ai hp)⟩,ha⟩

/-- Purchase all derivative and observer bounds for the actual finite
history directly on its early compact body. The last estimate reads the
same physical carrier, including its strict Gaussian damping. -/
theorem ImageWindow.exists_history_observer_price {τ : Type*} [Fintype τ] [DecidableEq τ]
    {probe : Matrix τ κ ℂ} {cols : Matrix I₀ τ ℂ} (W : T.ImageWindow basis probe cols)
    (sub : c.domain⊆«D».domain) (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n)
    (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : X₀ → M)) «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X₀ → M)) x))
    (s J N : ℕ) (K : Set Z) (ck : IsCompact K) (ki : K⊆W.parameters)
    (avoid : ∀ p∈K,T.Divisors basis s p) :
    ∃ A : ℝ,0≤A ∧ ∃ P : ℝ,0≤P ∧ T.BufferCoefficientPrice basis probe cols s N K P ∧
    ∀ p∈K,∀ hd : p∈T.domain,
      let vs := T.history basis probe cols s p hd
      let H := T.hessian p
      let H' := whitenedHessian H
      let z := T.center p
      let w := T.coframe p hd
      vs.length=s+1 ∧ CoefficientsVanish (T.operator basis p hd) vs ∧
      (∀ b∈Icc (0:ℝ) 1,∀ Y : X₀,PrimaryColumnJets J 1 H' Y b vs (A*(1+‖Y‖)^(3*s+1))) ∧
      ∀ b∈Icc (0:ℝ) 1,∀ d : Pos,∀ x : X₀,∀ f∈normalizeHistory (b:ℂ) vs,
        ∀ a i,∀ j≤J,
          let Y := primaryNormalized 1 (w z) d (w x)
          let read := fun y : X₀ => MvPolynomial.eval (fun t => (y t:ℂ))
            (recursionPolynomial (fun _ : Unit => H') (fun _ => f) a i ())
          ‖primaryCarrier H (T.frequency p) z d x‖*‖iteratedFDeriv ℝ j read Y‖≤
            A*(((3*s+1).factorial:ℝ)*Real.exp 3)*Real.exp (-primaryDamping H (primaryOffset z d x)/2) := by
  obtain ⟨O,margin,positive,op,ko,ow,collar⟩ := T.exists_divisor_collar basis sub W.parameters K
    W.openParameters W.inside ck ki s avoid
  have nonzero (p : Z) (hp : p∈O) : T.Divisors basis s p := by
    intro i hi j hj
    exact abs_pos.mp (positive.trans (collar p hp i hi j hj))
  obtain ⟨A,hA,P,hP,coeff,rows⟩ := T.exists_buffered_history_price basis probe cols sub balance
    hG imm O W.observers op W.openObservers (ow.trans W.inside)
    (fun p hp => W.centers (ow hp)) (fun p hp => W.rays p (ow hp)) (fun p hp => W.det p (ow hp))
    (fun p hp => W.inverse_image p (ow hp)) K ck ko s J N nonzero
  refine ⟨A,hA,P,hP,coeff,?_⟩
  intro p hp hd vs H H' z w
  have row := rows p hp hd
  refine ⟨row.1,row.2.1,row.2.2,?_⟩
  intro b hb d x
  exact damped_primaryColumn_observation H (T.sample p hd).2.2.1 (T.sample p hd).2.2.2.2.1
    (T.frequency p) z x d b vs J s A hA (row.2.2 b hb _)

/-- The center key of each angular slot must be the actual physical
site. Its carrier, two projected directions, right section and transport
history are then fixed. A separate finite divisor window can be used
at each order inside the already elected material body. -/
theorem exists_recursion_lattice_metric (sub : c.domain⊆«D».domain)
    (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n)
    (α : ℝ) (nz : σ≠0)
    (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X₀ → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X₀ → M)) x))
    (χ : X₀ → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ) (oneχ : ∀ y,‖y‖<1 → χ y=1)
    (p₀ : Z) (hit : p₀∈T.domain) :
    let G := F ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (E k)
    let rank := Module.finrank ℂ (T.symbol basis p₀).mulVecLin.range
    ∃ (probe : Matrix (Fin rank) κ ℂ) (cols : Matrix I₀ (Fin rank) ℂ)
      (W : T.ImageWindow basis probe cols),p₀∈W.parameters ∧
      ∀ base : Set Z,IsCompact base → ∀ baseInside : base⊆W.parameters,
      ∃ radius > (0:ℝ),let U := ball o radius
        let K₀ := closedBall o (radius/2)
        ∀ (J s L N : ℕ) (K : Set Z),IsCompact K → ∀ inBase : K⊆base,
        (∀ p∈K,T.Divisors basis s p) →
        ∃ C > (0:ℝ),∃ P≥(0:ℝ),T.BufferCoefficientPrice basis probe cols s N K P ∧
        ∀ (r d v b : Pos),(r:ℝ)≤d → (d:ℝ)≤b → (b:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
        ∀ sites : Finset (I₀ → ℤ),(∀ i∈sites,physicalLatticeSite (r:ℝ) i∈K₀) →
        ∀ (count : ℕ) (R : PhysicalSiteSampling Θ V sites count) (key : ↥sites → Θ → Z),
        let p := fun l : Slot sites count => key l.1 ((R.rule l.1).node l.2)
        ∀ hp : ∀ l,p l∈K,
        let hd := fun l => W.inside (baseInside (inBase (hp l)))
        (∀ l,T.center (p l)=PhysicalSiteSampling.center r l.1) →
        ∀ (θ : X₀ → ℝ) (t : X₀ → ℝ≥0) (cap : ℝ),0≤cap → (∀ i,R.centerPrice r θ t i≤cap) →
        ∀ x∈K₀,∀ ρ∈Icc (0:ℝ) 1,∀ im : Bool,∀ u w : X₀,
        let q := fun l => physicalCutChannel χ (T.hessian (p l)) (T.sample _ (hd l)).2.2.1
          (T.sample _ (hd l)).2.2.2.2.1 (T.frequency (p l)) (PhysicalSiteSampling.center r l.1) d ρ
          (T.history basis probe cols s (p l) (hd l)) im
        let field := R.field r d θ t (fun i a => q (i,a))
        ForcingJet J v U {x} (primaryMetricVariation G (reconstructedPosition «D».stress σ G field «D».frame str) u w)
          (cap*Real.sqrt count*C*‖«D».stress.symm (symmetricSquareProduct X₀ u w)‖*
            ((d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L+1)))*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)) := by
  intro G str rank
  obtain ⟨probe,cols,W,pIn⟩ := T.exists_imageWindow basis sub balance p₀ hit
  refine ⟨probe,cols,W,pIn,?_⟩
  intro base compact bi
  have bd : base⊆T.domain := bi.trans W.inside
  obtain ⟨radius,hr,centerWindow,read⟩ := exists_uniform_ball_lattice_metric (Θ:=Θ) (V:=V)
    «D» c sub basis α nz phys imm T.domain base bd compact T.hessian T.frequency T.hessian_smooth
    T.frequency_smooth.continuousOn (fun p h => (T.sample p h).2.2.1)
    (fun p h => (T.sample p h).2.2.2.2.1) χ cχ sχ oneχ
  refine ⟨radius,hr,?_⟩
  intro U K₀ J s L N K ck kb avoid
  obtain ⟨A,hA,P,hP,coeff,rows⟩ := ImageWindow.exists_history_observer_price T basis W sub balance
    (fun x hx => (phys.regular x hx).contDiffWithinAt) imm s J N K ck (kb.trans bi) avoid
  obtain ⟨C,hC,metric⟩ := read J s L A hA
  refine ⟨C,hC,P,hP,coeff,?_⟩
  intro r d v b rd db b1 fast sites hz count R key p hp hd same θ t cap hc centers x hx ρ hρ im u w
  let vs := fun l => T.history basis probe cols s (p l) (hd l)
  refine metric r d v b rd db b1 fast sites hz count R key (fun l => kb (hp l)) θ t cap hc centers
    x hx ρ hρ vs ?_ im u w
  intro l W' H' rows' arrays' Y _
  have h := rows (p l) (hp l) (hd l)
  refine ⟨h.1,?_,h.2.2.1 (b:ℝ) ⟨b.property.le,b1⟩ Y⟩
  have cancel := h.2.1
  have eq : T.operator basis (p l) (hd l)=arrays'.operators 1 H' (W' (PhysicalSiteSampling.center r l.1)) := by
    dsimp only [operator,arrays]
    have hit : PhysicalSiteSampling.center r l.1 ∈ c.domain := centerWindow (hz l.1.val l.1.property)
    rw [same l,nativeGraphRows_same «D» c basis (PhysicalSiteSampling.center r l.1) hit]
    rfl
  rw [←eq]
  exact cancel

end OrdinaryRecursionMaterial
end Lattice
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end
