import CriticalEmbedding.Coefficients.NativeOptionalKernelCharts
import CriticalEmbedding.Stress.ReferenceNormalSprayLeadingRows
import CriticalEmbedding.Coefficients.NativeSmoothSmallEndpoint
import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import Mathlib.Geometry.Manifold.Instances.Icc

/-! # Physical held and optional rows for the normal sphere spray

Enumerating the two original batches gives the actual four-n labels used
by the sphere spray. The held-coordinate equivalence comes from the same
inventory. Normalized pulse time parametrizes the entire prescribed real
interval. The three master modes are evaluated using the same padded
integer vectors on the full basic register as their material potentials. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

/-- Concatenate the two actual old batches in order. -/
def sprayLabel (n : ℕ) : Fin (4*n) ≃ OldLine n :=
  (finCongr (show 4*n=2*n+2*n from Nat.add_mul 2 2 n)).trans finSumFinEquiv.symm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Angles" => (Fin (n/20) → Real.Angle)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ}

local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) «D» raw z m ρ θ d ds δ C code ε


open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

/-- The pulse is the distinguished final original held row. The
bijection changes only its name in the TB01 index set. -/
def sprayHeldIndex : HeldIndex ≃ Fin («D».beforePulse+1) :=
  finCongr (by rw [«D».heldCount,Nat.choose_two_right,show n-1-1=n-2 by omega,Nat.mul_comm (n-1) (n-2)])

def sprayPulse (lo hi : ℝ) (ord : lo≤hi) (t : Pulse) : Icc lo hi :=
  ⟨lo+(hi-lo)*(t:ℝ),by
    have a := mul_nonneg (sub_nonneg.mpr ord) t.property.1
    have b := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr ord)
    constructor <;> linarith⟩

@[simp] theorem sprayPulse_zero (ord : lo≤hi) : (sprayPulse lo hi ord 0).val=lo := by simp [sprayPulse]
@[simp] theorem sprayPulse_one (ord : lo≤hi) : (sprayPulse lo hi ord 1).val=hi := by simp [sprayPulse]

theorem sprayPulse_onto (ord : lo≤hi) : Surjective (sprayPulse lo hi ord) := by
  intro p
  rcases eq_or_lt_of_le ord with eq | lt
  · refine ⟨0,Subtype.ext ?_⟩
    rw [sprayPulse_zero]
    exact le_antisymm p.property.1 (p.property.2.trans_eq eq.symm)
  · let u : Pulse := ⟨(p.val-lo)/(hi-lo),div_nonneg (sub_nonneg.mpr p.property.1) (sub_nonneg.mpr ord),
      (div_le_one (sub_pos.mpr lt)).mpr (sub_le_sub_right p.property.2 _)⟩
    refine ⟨u,Subtype.ext ?_⟩
    change lo+(hi-lo)*((p.val-lo)/(hi-lo))=p.val
    field_simp [(sub_pos.mpr lt).ne']
    <;> ring

def spraySlow (ord : lo≤hi) (y : UnitSlow) : Slo := (y.1,sprayPulse lo hi ord y.2)
def sprayMark (ord : lo≤hi) (v : UnitMark) : Marks := (v.1.1,v.2,sprayPulse lo hi ord v.1.2)

theorem sprayMark_onto (ord : lo≤hi) : Surjective (sprayMark (M := M) (n := n) ord) := by
  rintro ⟨x,a,p⟩
  obtain ⟨t,rfl⟩ := sprayPulse_onto ord p
  exact ⟨((x,t),a),rfl⟩

theorem spraySlow_smooth (ord : lo≤hi) :
    ContMDiff UnitModel (ModelWithCorners.prod IM 𝓘(ℝ,ℝ)) ∞
      (fun y : UnitSlow => (y.1,(sprayPulse lo hi ord y.2).val)) := by
  have cv : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ (fun s : Pulse => s.val) := contMDiff_subtypeVal_Icc
  exact contMDiff_fst.prodMk (contMDiff_const.add (contMDiff_const.mul (cv.comp contMDiff_snd)))

/-- Integer extension by zero on every register outside its designated
master batch. The potential and the angle have the identical integer row. -/
def sprayMasterRow (a : Fin 2) (l : Fin (count n)) (i : Fin 2) (j : Fin (n/20)) : ℤ :=
  match (axis).symm j with
  | .inl r => if a=0 then z.elementary a (.inr (l,i),r) else 0
  | .inr (.inl r) => if a=0 then 0 else z.elementary a (.inr (l,i),r)
  | .inr (.inr _) => 0

local notation "Brow" => sprayMasterRow z

theorem sprayMaster_scalar (a : Fin 2) (l : Fin (count n)) (i : Fin 2) (x : M) :
    dotProduct (fun j => (Brow a l i j : ℝ)) (masterSlowMap axis raw x)=publicScalar axis z raw a l i x := by
  rw [publicScalar_eq,dotProduct,←(axis).sum_comp (fun j => (Brow a l i j : ℝ)*masterSlowMap axis raw x j)]
  fin_cases a <;> simp [sprayMasterRow,masterSlowMap,basicInput,Fintype.sum_sum_type]

theorem sprayMaster_angle (a : Fin 2) (l : Fin (count n)) (i : Fin 2) (v : Angles) :
    integerRowCharacter (Brow a l i) v=publicAngle axis z.elementary a l i v := by
  rw [integerRowCharacter_apply,←(axis).sum_comp (fun j => Brow a l i j • v j)]
  fin_cases a <;> simp [sprayMasterRow,publicAngle,integerRowCharacter_apply,Fintype.sum_sum_type] <;> rfl

private theorem char_add (a b : Fin (n/20) → ℤ) (v : Angles) :
    integerRowCharacter (a+b) v=integerRowCharacter a v+integerRowCharacter b v := by
  simp only [integerRowCharacter_apply,Pi.add_apply,add_smul,Finset.sum_add_distrib]

private theorem slow_add (a b : Fin (n/20) → ℤ) :
    (fun x => dotProduct (fun j => ((a+b) j : ℝ)) (masterSlowMap axis raw x)) =
      (fun x => dotProduct (fun j => (a j : ℝ)) (masterSlowMap axis raw x))+
      (fun x => dotProduct (fun j => (b j : ℝ)) (masterSlowMap axis raw x)) := by
  funext x
  simp only [Pi.add_apply,Int.cast_add,dotProduct,add_mul,Finset.sum_add_distrib]

def sprayHeld (ord : lo≤hi) (v : UnitMark) : Old v.1.1 →L[ℝ] (HeldIndex → ℝ) :=
  (Pi.compRightL ℝ (fun _ : Fin («D».beforePulse+1) => ℝ) (sprayHeldIndex «D»)).comp (Hold (sprayMark ord v))

def sprayRow (v : UnitMark) (i : Label) : Old v.1.1 →L[ℝ] ℝ :=
  originalMaskedOptional (I := IM) «D» raw z sf ds v.1.1 (sprayLabel n i)

local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Slow" r:max => (fun x => dotProduct (fun j => ((r j : ℤ) : ℝ)) (masterSlowMap axis raw x))

theorem sprayHeld_surjective (ord : lo≤hi) (onto : ∀ k : Marks,Surjective (Hold k)) (v : UnitMark) :
    Surjective (Held ord v) := by
  intro y
  obtain ⟨Q,hQ⟩ := onto (sprayMark ord v) (fun i => y ((sprayHeldIndex «D»).symm i))
  exact ⟨Q,funext fun i => (congrFun hQ ((sprayHeldIndex «D») i)).trans
    (congrArg y ((sprayHeldIndex «D»).symm_apply_apply i))⟩

theorem sprayHeld_ker (ord : lo≤hi) (v : UnitMark) : (Held ord v).ker=(Hold (sprayMark ord v)).ker := by
  ext Q
  change ((fun i => Hold (sprayMark ord v) Q ((sprayHeldIndex «D») i))=0) ↔ Hold (sprayMark ord v) Q=0
  constructor
  · intro h
    funext i
    obtain ⟨j,rfl⟩ := (sprayHeldIndex «D»).surjective i
    exact congrFun h j
  · intro h
    funext i
    exact congrFun h _

def sourceSquare (x : M) (φ : M → ℝ) (Q : Old x) : ℝ :=
  referenceNormalSprayStressQuadratic IM M x Q
    ((tangentSpaceCastModel 𝓘(ℝ,ℝ) (φ x)).toContinuousLinearMap.comp (mfderiv IM 𝓘(ℝ,ℝ) φ x))

private theorem square_eq (x : M) (φ : M → ℝ) (Q : Old x) :
    NativeStress.originalSquare (I := IM) x (mvfderiv IM φ x) Q=sourceSquare x φ Q := by
  rw [NativeStress.originalSquare_apply]
  exact ((referenceNormalSprayStressQuadratic_spec (I := IM) (M := M) x).2 Q _).symm

def sprayMode (v : UnitMark) (r : Fin (n/20) → ℤ) (Q : Old v.1.1) : ℝ :=
  (integerRowCharacter r v.2).cos * sourceSquare v.1.1 (Slow r) Q

set_option backward.isDefEq.respectTransparency false

/-- All three cosine modes, with their original signs and weights.
In particular the last mode evaluates the square of the sum potential. -/
theorem sprayHarmonic_value (ord : lo≤hi) (v : UnitMark) (a : Fin 2) (l : Fin (count n)) (Q : Old v.1.1) :
    originalPublicHarmonic (I := IM) (Prod.fst : Marks → M)
      (fun a l i (k : Marks) => publicAngle axis z.elementary a l i k.2.1)
      (publicScalar axis z raw) (ε,sprayMark ord v) a l Q =
      -(sprayMode «D» raw v (Brow a l 0) Q+sprayMode «D» raw v (Brow a l 1) Q+
        sprayMode «D» raw v (Brow a l 0+Brow a l 1) Q) := by
  have scalar (j : Fin 2) : Slow (Brow a l j)=publicScalar axis z raw a l j :=
    funext (sprayMaster_scalar «D» raw z a l j)
  let u := publicScalar axis z raw a l 0
  let w := publicScalar axis z raw a l 1
  let α := publicAngle axis z.elementary a l 0 v.2
  let β := publicAngle axis z.elementary a l 1 v.2
  let sq (φ : M → ℝ) := NativeStress.originalSquare (I := IM) v.1.1 (mvfderiv IM φ v.1.1) Q
  change (-α.cos) * sq u + (-β.cos) * sq w + (-(α + β).cos) * sq (u + w) = _
  simp only [sq, square_eq, sprayMode, char_add, slow_add «D» raw, sprayMaster_angle, scalar, u, w, α, β]
  ring

/-- The actual measuring potential is the scalar solved at ε. Its
diagonal and detector are indexed through the original inventory. -/
theorem sprayHeld_natural (ord : lo≤hi) (v : UnitMark) (Q : Old v.1.1) (i : HeldIndex) :
    let j := sprayHeldIndex «D» i
    let A := siteAmplitude (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) d j v.1.1
    let D₀ := pulseDiagonal (Fin.last «D».beforePulse) (sprayPulse lo hi ord v.1.2).val j
    Held ord v Q i=D₀*sourceSquare v.1.1 (fun x => Sol x j) Q-
      (δ*A)*∑ l,C.mulVec (Detector j) l *
        (sprayMode «D» raw v (Brow (recv j) l 0) Q+sprayMode «D» raw v (Brow (recv j) l 1) Q+
         sprayMode «D» raw v (Brow (recv j) l 0+Brow (recv j) l 1) Q) := by
  intro j A D₀
  change (Hold (sprayMark ord v)) Q j=_
  simp only [originalIntegerHeld,NativeStress.originalHeld,ContinuousLinearMap.pi_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,paidPulse,square_eq]
  conv_rhs => rw [sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (fun x y : ℝ => x+y) rfl ?_
  refine congrArg (fun y : ℝ => δ*A*y) ?_
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_neg]
  exact congrArg (fun y : ℝ => C.mulVec (Detector j) l * y)
    (sprayHarmonic_value «D» raw z ε ord v (recv j) l Q)

theorem sprayRow_natural (v : UnitMark) (Q : Old v.1.1) (i : Label) :
    Row v i Q=installedOptionalMask «D» sf ds (sprayLabel n i) v.1.1 *
      sourceSquare v.1.1 (Slow (z.oldRows (sprayLabel n i))) Q := by
  have scalar : installedOptionalScalar «D» raw z (sprayLabel n i)=Slow (z.oldRows (sprayLabel n i)) :=
    funext (oldScalar_eq_integer_read axis z raw _)
  simp only [sprayRow,originalMaskedOptional,ContinuousLinearMap.smul_apply,smul_eq_mul,scalar,square_eq]

section PhysicalSpray

open SmallEndpoint
variable {f : M → ReferenceAmbient n}
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb
local notation "Nrm" => normalSpace (I := IM) f
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

def sprayTwoReads (v : UnitMark) (i : Label) : Fin 2 → FourEnergy :=
  ![integerEnergyValue z.oldRows v.2 (ℓ i),
    accelerationEnergyCoordinates (fourHarmonicVelocity (markedIntegerAngle (z.oldRows (ℓ i)) v.2))]

/-- The whole raw ball, expressed with the elected old labels and
the original weak operator on the original held kernel. -/
def NativePhysicalSprayAt (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) : Prop :=
    let Ω := Ωat B radius ord
    ∃ hnΩ : ∀ q y i t,Ω q y i t∈Nrm y.1,
      let «G» := fun (v : UnitMark) (q : Raw) i j =>
        (Ω q v.1 i).codRestrict (Nrm v.1.1) (hnΩ q v.1 i) (sprayTwoReads z v i j)
      ContMDiff (𝓘(ℝ,Raw).prod UnitModel) 𝓘(ℝ,Raw) ∞ (fun t : Raw×UnitSlow => Ω t.1 t.2) ∧
      (∀ y i,Ω 0 y i= (Coeffs B ord) i y) ∧
      (∀ q y i,seedColumnEnergy (Ω q y i)= (Rads radius ord) i y ^ 2) ∧
      ∃ a : ℝ,0<a ∧ ∀ q∈Metric.ball (0:Raw) a,∀ v : UnitMark,
        (∀ i,3≤Module.finrank ℝ ((Ω q v.1 i).codRestrict (Nrm v.1.1) (hnΩ q v.1 i)).toLinearMap.range) ∧
        Surjective (wk (fun i => columnCoordinates (Ω q v.1 ((sprayLabel n).symm i))) (sprayMark ord v)) ∧
        HasFDerivAt («G» v) (fderiv ℝ («G» v) q) q ∧ Surjective (fderiv ℝ («G» v) q)

end PhysicalSpray

#print axioms sprayHeld_ker
#print axioms sprayHarmonic_value
#print axioms sprayHeld_natural
#print axioms sprayRow_natural

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
