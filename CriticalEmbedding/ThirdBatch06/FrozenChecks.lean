import CriticalEmbedding.ThirdBatch06.FrozenWitness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open CriticalEmbedding.ThirdBatch06

#check CriticalEmbedding.ThirdBatch06.frozenWeightedWitness
#check CriticalEmbedding.ThirdBatch06.frozenWitnessDirection
#check CriticalEmbedding.ThirdBatch06.frozenWitnessJointFiber
#check CriticalEmbedding.ThirdBatch06.frozenWitnessJointFiber_finrank

#print axioms CriticalEmbedding.ThirdBatch06.frozenWeightedWitness
#print axioms CriticalEmbedding.ThirdBatch06.frozenWitnessDirection
#print axioms CriticalEmbedding.ThirdBatch06.frozenWitnessJointFiber
#print axioms CriticalEmbedding.ThirdBatch06.frozenWitnessJointFiber_finrank

section

local notation "XYfreeze" => (LinearMap.fst ℚ ℚ ℚ)
local notation "XYscore" => (fun _ : Unit => LinearMap.snd ℚ ℚ ℚ)
local notation "XYweight" => (fun (_ : Unit) (t : Unit → ℚ) =>
  t () • (LinearMap.proj () : Module.Dual ℚ (Unit → ℚ)))
local notation "XYpoint" => (fun (x y : ℚ) (_ : Unit) => (x, y))
local notation "XYread" => (frozenWeightedWitness XYfreeze XYscore XYweight)

-- Both joint levels are evaluated on the very same map (x,y) ↦ xy.
example (B : Unit → ℚ × ℚ) :
    let level (x y : ℚ) := (XYfreeze).compLeft Unit B = (XYfreeze).compLeft Unit (XYpoint x y) ∧
      XYread B = XYread (XYpoint x y)
    (level 0 3 ↔ (B ()).1 = 0) ∧ (level 2 3 ↔ B () = (2, 3)) := by
  have hF (x y : ℚ) :
      (XYfreeze).compLeft Unit B = (XYfreeze).compLeft Unit (XYpoint x y) ↔ (B ()).1 = x :=
    ⟨fun h => congrFun h (), fun h => funext fun | () => h⟩
  have hW (x y : ℚ) : XYread B = XYread (XYpoint x y) ↔
      (B ()).1 * (B ()).2 = x * y :=
    ⟨fun h => congrFun h (), fun h => funext fun | () => h⟩
  dsimp only
  rw [hF, hW, hF, hW]
  constructor
  · exact ⟨And.left, fun h => ⟨h, by rw [h, zero_mul, zero_mul]⟩⟩
  · constructor
    · rintro ⟨hx, hxy⟩
      rw [hx] at hxy
      exact Prod.ext hx (mul_left_cancel₀ (by decide : (2 : ℚ) ≠ 0) hxy)
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩

-- The restricted operator has rank zero over x=0 and rank one over x=2.
-- Read the dimensions of the corresponding ambient directions from F4.
example :
    Module.finrank ℚ (frozenWitnessDirection XYfreeze XYscore XYweight (XYpoint 0 3)) = 1 ∧
    Module.finrank ℚ (frozenWitnessDirection XYfreeze XYscore XYweight (XYpoint 2 3)) = 0 := by
  let T (x : ℚ) := weightedReadings (fun j => (XYscore j).comp (XYfreeze).ker.subtype)
    (fun j => XYweight j ((XYfreeze).compLeft Unit (XYpoint x 3)))
  have hzero : T 0 = 0 := by
    apply LinearMap.ext
    intro d
    funext j
    cases j
    change (0 : ℚ) * (d ()).val.2 = 0
    exact zero_mul _
  have htwo : Function.Surjective (T 2) := by
    intro y
    refine ⟨fun i => (⟨(0, y i / 2), rfl⟩ : (XYfreeze).ker), ?_⟩
    funext j
    cases j
    change (2 : ℚ) * (y () / 2) = y ()
    ring
  have hT0 : Module.finrank ℚ (T 0).range = 0 := by simp [hzero]
  have hT2 : Module.finrank ℚ (T 2).range = 1 := by
    rw [LinearMap.range_eq_top.mpr htwo]
    simp [Module.finrank_fintype_fun_eq_card]
  have hF : Function.Surjective XYfreeze := fun y => ⟨(y, 0), rfl⟩
  have hFr : Module.finrank ℚ (XYfreeze).range = 1 := by
    rw [LinearMap.range_eq_top.mpr hF]
    simp
  have dim (x : ℚ) :
      Module.finrank ℚ (frozenWitnessDirection XYfreeze XYscore XYweight (XYpoint x 3)) +
        Module.finrank ℚ (T x).range + 1 = 2 := by
    have h := frozenWitnessJointFiber_finrank XYfreeze XYscore XYweight (XYpoint x 3)
    change Module.finrank ℚ (frozenWitnessDirection XYfreeze XYscore XYweight (XYpoint x 3)) +
      Module.finrank ℚ (T x).range + Fintype.card Unit * Module.finrank ℚ (XYfreeze).range =
        Fintype.card Unit * Module.finrank ℚ (ℚ × ℚ) at h
    simpa [hFr, Module.finrank_prod] using h
  have h0 := dim 0
  have h2 := dim 2
  rw [hT0] at h0
  rw [hT2] at h2
  omega

-- These two increments change different coordinates. Their sum shows why
-- the linear increment formula is restricted to displacements in ker F.
example : XYread (XYpoint 1 0 + XYpoint 0 1) ≠
    XYread (XYpoint 1 0) + XYread (XYpoint 0 1) := by
  intro h
  have he := congrFun h ()
  change ((1 : ℚ) + 0) * (0 + 1) = 1 * 0 + 0 * 1 at he
  norm_num at he

end
