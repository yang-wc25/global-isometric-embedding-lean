import CriticalEmbedding.SignedPencils.P03.FourPointCommonKernel
import CriticalEmbedding.SignedPencils.P03.RealSchurWitnessCharts
import CriticalEmbedding.SignedPencils.P03.DirectionTupleNeighborhood

/-! # Simultaneous normal readings and Schur witnesses at one material kernel

The same displacement of the single material kernel is evaluated at
every nominated left stress. The first block has all normal entries.
On directions preserving every original right vector and the entire
left radical the second block is exactly the sum of the witness rows.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set SignedPencilScratch
open scoped BigOperators

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E] [Module ℝ E] {G r : ℕ}
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (P : Submodule ℝ X)
  (u : Fin G → X) (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (u i)))
  (R : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (u i)))

local instance jointSchurWitnessRowsHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance jointSchurWitnessRowsSubspaceAddCommGroup (H : Submodule ℝ W) : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℝ

def jointSchurReadings : W →ₗ[ℝ] ((Fin G × Fin r) → ℝ) :=
  LinearMap.pi fun k => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X)

def jointSchurRows (i : Fin G) : Submodule ℝ W :=
  schurWitnessRowSpace W (jointSchurReadings W C u R) (u i)

theorem jointSchurReadings_onto
    (hR : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X))) :
    Function.Surjective (jointSchurReadings W C u R) := by
  let T := jointSchurReadings W C u R
  let A := fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X)
  have hi : LinearIndependent ℝ (fun k w => A k w) :=
    hR.map' (LinearMap.ltoFun ℝ W ℝ ℝ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have ht := span_flip_eq_top_iff_linearIndependent.mpr hi
  change span ℝ (T.range : Set ((Fin G × Fin r) → ℝ)) = ⊤ at ht
  apply LinearMap.range_eq_top.mp
  simpa only [Submodule.span_eq] using ht

def schurMarkedLeft (k : Fin G × Fin r) : C.ker := (L k.1 k.2 : C.ker)

abbrev SchurNormalArray (G r : ℕ) := Fin G → Matrix (Fin r) (Fin r) ℝ

/-- First variations in every exact-corank equation at fixed directions. -/
def normalRowDisplacement : (C.ker →ₗ[ℝ] W) →ₗ[ℝ] SchurNormalArray G r where
  toFun δ i a t := (jointSchurReadings W C u R (δ (schurMarkedLeft W C u L (i,a)))) (i,t)
  map_add' δ ε := by
    ext i a t
    exact congrFun (map_add (jointSchurReadings W C u R)
      (δ (schurMarkedLeft W C u L (i,a))) (ε (schurMarkedLeft W C u L (i,a)))) (i,t)
  map_smul' c δ := by
    ext i a t
    exact congrFun (map_smul (jointSchurReadings W C u R) c
      (δ (schurMarkedLeft W C u L (i,a)))) (i,t)

/-- The fixed physical axes and a single independent collection of left
stresses allow arbitrary normal matrices at all of the directions. -/
theorem normalRowDisplacement_onto
    (hL : LinearIndependent ℝ (schurMarkedLeft W C u L))
    (hR : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X))) :
    Function.Surjective (normalRowDisplacement W C u L R) := by
  classical
  let coords := markedKernelCoordinates (schurMarkedLeft W C u L) hL
  intro B
  choose w hw using fun k : Fin G × Fin r =>
    jointSchurReadings_onto W C u R hR (fun l : Fin G × Fin r => B k.1 k.2 l.2)
  refine ⟨coords.displacement w 0,?_⟩
  ext i a t
  change jointSchurReadings W C u R (coords.displacement w 0 (schurMarkedLeft W C u L (i,a))) (i,t) = _
  rw [coords.displacement_mark,hw]

variable (Λ : Fin G → Matrix (Fin r) (Fin r) ℝ)

def jointSchurRowVariation (i : Fin G) :
    (Fin r → jointSchurRows W C u R i) →ₗ[ℝ] Module.Dual ℝ P :=
  schurWitnessVariation W P (jointSchurRows W C u R i)
    (schurWitnessRightRows (rightAt W C (u i)) (R i) (Λ i))

def witnessRowDisplacement : (C.ker →ₗ[ℝ] W) →ₗ[ℝ] (Fin G → Module.Dual ℝ P) :=
  LinearMap.pi fun i => (schurWitnessRowsLinear W P (rightAt W C (u i)) (R i) (Λ i)).comp
    (LinearMap.pi fun a => LinearMap.applyₗ (R := ℝ) (schurMarkedLeft W C u L (i,a)))

/-- A kernel-preserving single displacement realizes every simultaneous
tuple of witness row values. It vanishes on all the common right
readings, and its nominated rows still annihilate their own directions. -/
theorem exists_schur_kernel_preserving_displacement
    (hL : LinearIndependent ℝ (schurMarkedLeft W C u L))
    (y : (i : Fin G) → (jointSchurRowVariation W C P u R Λ i).range) :
    ∃ δ : C.ker →ₗ[ℝ] W,
      (∀ q, jointSchurReadings W C u R (δ q) = 0) ∧
      (∀ i a, (W.subtype.flip (u i)) (δ (schurMarkedLeft W C u L (i,a))) = 0) ∧
      normalRowDisplacement W C u L R δ = 0 ∧
      witnessRowDisplacement W C P u L R Λ δ = fun i => (y i : Module.Dual ℝ P) := by
  classical
  let coords := markedKernelCoordinates (schurMarkedLeft W C u L) hL
  choose v hv using fun i => (y i).property
  let w (k : Fin G × Fin r) : W := (v k.1 k.2 : W)
  let δ := coords.displacement w 0
  have hd (k : Fin G × Fin r) : δ (schurMarkedLeft W C u L k) = w k := coords.displacement_mark w 0 k
  have hright (q : C.ker) : jointSchurReadings W C u R (δ q) = 0 := by
    change jointSchurReadings W C u R
      (Fintype.linearCombination ℝ w (coords.read q) + (0 : coords.read.ker →ₗ[ℝ] W) (coords.freePart q)) = 0
    rw [LinearMap.zero_apply,add_zero,Fintype.linearCombination_apply,map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_smul,show jointSchurReadings W C u R (w k) = 0 from (v k.1 k.2).property.1,smul_zero]
  refine ⟨δ,hright,?_,?_,?_⟩
  · intro i a
    rw [hd]
    exact (v i a).property.2
  · ext i a t
    exact congrFun (hright (schurMarkedLeft W C u L (i,a))) (i,t)
  · funext i
    change schurWitnessEquation W P (fun a => δ (schurMarkedLeft W C u L (i,a)))
      (rightAt W C (u i)) (R i) (Λ i) = _
    simp only [hd]
    refine (show schurWitnessEquation W P (fun a => w (i,a)) (rightAt W C (u i)) (R i) (Λ i) =
      jointSchurRowVariation W C P u R Λ i (v i) from ?_).trans (hv i)
    ext p
    simp [jointSchurRowVariation,schurWitnessEquation,schurWitnessVariation_apply,w,LinearMap.sum_apply]

section PacketRank

/-- Rank-nullity on the image of a paired map retains the entire first
output and every independent second output realized above its zero. -/
private theorem rank_pair_of_vertical_values {Z A H K : Type*} [AddCommGroup Z] [Module ℝ Z]
    [FiniteDimensional ℝ Z] [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K] (F : Z →ₗ[ℝ] A × H)
    (v : K →ₗ[ℝ] H) (hi : Function.Injective v)
    (hfirst : ∀ a, ∃ z, (F z).1 = a) (hsecond : ∀ y, ∃ z, F z = (0,v y)) :
    finrank ℝ A + finrank ℝ K ≤ finrank ℝ F.range := by
  let T := (LinearMap.fst ℝ A H).domRestrict F.range
  have hT : Function.Surjective T := by
    intro a
    obtain ⟨z,hz⟩ := hfirst a
    exact ⟨⟨F z,⟨z,rfl⟩⟩,hz⟩
  let incl : K →ₗ[ℝ] T.ker := {
    toFun := fun y => ⟨⟨(0,v y),hsecond y⟩,rfl⟩
    map_add' := fun x y => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext (zero_add 0).symm (map_add v x y)
    map_smul' := fun c x => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext (smul_zero c).symm (map_smul v c x) }
  have hinj : Function.Injective incl := by
    intro x y he
    exact hi (congrArg (fun z : T.ker => (z.val.val).2) he)
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  have ht := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hT,finrank_top] at ht
  omega

/-- The bound also applies to a true differential with moving bases:
only its first block on all displacements and its second block on the
kernel-preserving displacements are used. -/
theorem jointSchurJacobian_rank_lower {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (F : Z →ₗ[ℝ] (SchurNormalArray G r × (Fin G → Module.Dual ℝ P)))
    (realize : (C.ker →ₗ[ℝ] W) → Z)
    (hnorm : ∀ δ, (F (realize δ)).1 = normalRowDisplacement W C u L R δ)
    (hrows : ∀ δ, (∀ q, jointSchurReadings W C u R (δ q) = 0) →
      (∀ i a, (W.subtype.flip (u i)) (δ (schurMarkedLeft W C u L (i,a))) = 0) →
      (F (realize δ)).2 = witnessRowDisplacement W C P u L R Λ δ)
    (hL : LinearIndependent ℝ (schurMarkedLeft W C u L))
    (hR : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X))) :
    G*r*r + ∑ i, finrank ℝ (jointSchurRowVariation W C P u R Λ i).range ≤ finrank ℝ F.range := by
  let V := fun i => (jointSchurRowVariation W C P u R Λ i).range
  let v : ((i : Fin G) → V i) →ₗ[ℝ] (Fin G → Module.Dual ℝ P) :=
    LinearMap.pi fun i => (V i).subtype.comp (LinearMap.proj i)
  have hv : Function.Injective v := fun x y h => funext fun i => Subtype.ext (congrFun h i)
  have hsecond (y : (i : Fin G) → V i) : ∃ z, F z = (0,v y) := by
    obtain ⟨δ,hr,hl,hf,hw⟩ := exists_schur_kernel_preserving_displacement W C P u L R Λ hL y
    refine ⟨realize δ,Prod.ext ((hnorm δ).trans hf) ?_⟩
    change (F (realize δ)).2 = v y
    calc
      _ = witnessRowDisplacement W C P u L R Λ δ := hrows δ hr hl
      _ = fun i => (y i : Module.Dual ℝ P) := hw
      _ = v y := funext fun _ => rfl
  have hfirst (a : SchurNormalArray G r) : ∃ z : Z, (F z).1 = a := by
    obtain ⟨δ,hδ⟩ := normalRowDisplacement_onto W C u L R hL hR a
    exact ⟨realize δ,(hnorm δ).trans hδ⟩
  have h := rank_pair_of_vertical_values (Z := Z) (A := SchurNormalArray G r)
    (H := Fin G → Module.Dual ℝ P) (K := (i : Fin G) → ↥(V i))
    (F := F) (v := v) hv hfirst hsecond
  have hmatrix : finrank ℝ (Matrix (Fin r) (Fin r) ℝ) = r*r := by
    simpa only [Fintype.card_fin,Module.finrank_self,Nat.mul_one] using
      (Module.finrank_matrix (R := ℝ) (M := ℝ) (Fin r) (Fin r))
  have hnormal : finrank ℝ (SchurNormalArray G r) = G*r*r := by
    calc
      _ = ∑ _ : Fin G, finrank ℝ (Matrix (Fin r) (Fin r) ℝ) :=
        Module.finrank_pi_fintype ℝ (M := fun _ : Fin G => Matrix (Fin r) (Fin r) ℝ)
      _ = _ := by simp [hmatrix,Nat.mul_assoc]
  have hvertical : finrank ℝ ((i : Fin G) → ↥(V i)) = ∑ i, finrank ℝ (V i) := by
    letI : ∀ i : Fin G, Module.Free ℝ ↥(V i) := fun i => by
      letI : AddCommGroup ↥(V i) := Module.addCommMonoidToAddCommGroup ℝ
      exact Module.Free.of_divisionRing ℝ ↥(V i)
    exact Module.finrank_pi_fintype ℝ (M := fun i : Fin G => ↥(V i))
  calc
    _ = finrank ℝ (SchurNormalArray G r) + finrank ℝ ((i : Fin G) → ↥(V i)) :=
      congrArg₂ Nat.add hnormal.symm hvertical.symm
    _ ≤ _ := h

/-- The full angular cost for G simultaneous witnesses at one original
held kernel. Its (G r^2) normal entries come from the actual normal
map, and no basis-normalization cost is incurred. -/
theorem jointSchurJacobian_dimension_budget {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (F : Z →ₗ[ℝ] (SchurNormalArray G r × (Fin G → Module.Dual ℝ P)))
    (realize : (C.ker →ₗ[ℝ] W) → Z)
    (hnorm : ∀ δ, (F (realize δ)).1 = normalRowDisplacement W C u L R δ)
    (hrows : ∀ δ, (∀ q, jointSchurReadings W C u R (δ q) = 0) →
      (∀ i a, (W.subtype.flip (u i)) (δ (schurMarkedLeft W C u L (i,a))) = 0) →
      (F (realize δ)).2 = witnessRowDisplacement W C P u L R Λ δ)
    (hL : LinearIndependent ℝ (schurMarkedLeft W C u L))
    (hR : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X)))
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
    (hur : ∀ i, u i ∉ rightAt W C (u i)) (hne : ∀ i, Λ i ≠ 0) (J : ℕ)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (schurDoubleStressKernel W v w) ≤ J) :
    G*r*r + G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ F.range := by
  have h := jointSchurJacobian_rank_lower W C P u L R Λ F realize hnorm hrows hL hR
  have hcost (i : Fin G) : finrank ℝ P-(J+G*r+1) ≤
      finrank ℝ (jointSchurRowVariation W C P u R Λ i).range := by
    have hc := actual_schurWitness_dimension_budget W P (jointSchurReadings W C u R) (u i) hW hn
      (rightAt W C (u i)) (hur i) (R i) (Λ i) (hne i) J hdouble
    have hd : finrank ℝ ((Fin G × Fin r) → ℝ) = G*r := by simp
    change finrank ℝ P ≤ finrank ℝ (jointSchurRowVariation W C P u R Λ i).range + J +
      finrank ℝ ((Fin G × Fin r) → ℝ) + 1 at hc
    rw [hd] at hc
    omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcost i)
  exact (Nat.add_le_add_left (by simpa using hs) _).trans h

end PacketRank

end CriticalEmbedding.SignedPencils.P03
