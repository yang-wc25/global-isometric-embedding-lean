import CriticalEmbedding.ThirdBatch06.CubicWitness

/-!
# Joint fibers of frozen row readings and a weighted witness

The weights depend on the full table of linear readings. On each joint
level, the directions of all rows and the weighted constraints on those
directions can be computed on the original row space.
-/

namespace CriticalEmbedding.ThirdBatch06

variable {K S Y ρ J : Type*} [Field K]
  [AddCommGroup S] [Module K S] [AddCommGroup Y] [Module K Y]

/-- At each label, recompute its weight from the full row table and apply
that weight to the scores of the same rows. -/
def frozenWeightedWitness (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (w : J → (ρ → Y) → Module.Dual K (ρ → K)) (A : ρ → S) : J → K :=
  fun j => w j (F.compLeft ρ A) (fun a => q j (A a))

/-- Directions in the original row space that preserve both readings at A. -/
def frozenWitnessDirection (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (w : J → (ρ → Y) → Module.Dual K (ρ → K)) (A : ρ → S) :
    Submodule K (ρ → S) :=
  let T := weightedReadings (fun j => (q j).comp F.ker.subtype)
    (fun j => w j (F.compLeft ρ A))
  T.ker.map (F.ker.subtype.compLeft ρ)

/-- On a frozen table, the exact increment is linear. Its zero set gives
the entire joint fiber through A. -/
theorem frozenWitnessJointFiber (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (w : J → (ρ → Y) → Module.Dual K (ρ → K)) (A : ρ → S) :
    let T := weightedReadings (fun j => (q j).comp F.ker.subtype)
      (fun j => w j (F.compLeft ρ A))
    (∀ d : ρ → F.ker,
      frozenWeightedWitness F q w (A + F.ker.subtype.compLeft ρ d) =
        frozenWeightedWitness F q w A + T d) ∧
      {B : ρ → S | F.compLeft ρ B = F.compLeft ρ A ∧
        frozenWeightedWitness F q w B = frozenWeightedWitness F q w A} =
        (fun h : ρ → S => A + h) '' (frozenWitnessDirection F q w A : Set (ρ → S)) := by
  let inc := F.ker.subtype.compLeft ρ
  let T := weightedReadings (fun j => (q j).comp F.ker.subtype)
    (fun j => w j (F.compLeft ρ A))
  have hfreeze (d : ρ → F.ker) : F.compLeft ρ (A + inc d) = F.compLeft ρ A := by
    funext a
    change F (A a + (d a : S)) = F (A a)
    rw [map_add, LinearMap.mem_ker.mp (d a).property, add_zero]
  have hincrement (d : ρ → F.ker) :
      frozenWeightedWitness F q w (A + inc d) = frozenWeightedWitness F q w A + T d := by
    funext j
    have hscore : (fun a => q j ((A + inc d) a)) =
        (fun a => q j (A a)) + (fun a => q j (d a : S)) :=
      funext fun a => (q j).map_add (A a) (d a : S)
    change w j (F.compLeft ρ (A + inc d)) (fun a => q j ((A + inc d) a)) =
      w j (F.compLeft ρ A) (fun a => q j (A a)) +
      w j (F.compLeft ρ A) (fun a => q j (d a : S))
    rw [hfreeze, hscore, map_add]
  refine ⟨hincrement, Set.ext fun B => ?_⟩
  constructor
  · rintro ⟨hF, hw⟩
    let d : ρ → F.ker := fun a => ⟨B a - A a, by
      change F (B a - A a) = 0
      rw [map_sub, show F (B a) = F (A a) from congrFun hF a, sub_self]⟩
    have hB : A + inc d = B := by
      funext a
      change A a + (B a - A a) = B a
      abel
    have hsum : frozenWeightedWitness F q w A + T d = frozenWeightedWitness F q w A := by
      rw [← hincrement, hB]
      exact hw
    have hzero : T d = 0 := add_left_cancel (hsum.trans (add_zero _).symm)
    exact ⟨inc d, Submodule.mem_map.mpr ⟨d, hzero, rfl⟩, hB⟩
  · rintro ⟨h, hdir, rfl⟩
    obtain ⟨d, hd, rfl⟩ := Submodule.mem_map.mp hdir
    change T d = 0 at hd
    refine ⟨hfreeze d, ?_⟩
    rw [hincrement, hd, add_zero]

/-- The codimension of a joint fiber counts the frozen row readings and
the rank of the remaining weighted operator on their actual kernel. -/
theorem frozenWitnessJointFiber_finrank [Fintype ρ] [FiniteDimensional K S]
    (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (w : J → (ρ → Y) → Module.Dual K (ρ → K)) (A : ρ → S) :
    let T := weightedReadings (fun j => (q j).comp F.ker.subtype)
      (fun j => w j (F.compLeft ρ A))
    Module.finrank K (frozenWitnessDirection F q w A) +
        Module.finrank K T.range + Fintype.card ρ * Module.finrank K F.range =
      Fintype.card ρ * Module.finrank K S := by
  let inc := F.ker.subtype.compLeft ρ
  let T := weightedReadings (fun j => (q j).comp F.ker.subtype)
    (fun j => w j (F.compLeft ρ A))
  have hinc : Function.Injective inc := fun _ _ h => funext fun a => Subtype.ext (congrFun h a)
  have hdir : Module.finrank K (frozenWitnessDirection F q w A) = Module.finrank K T.ker :=
    (Submodule.equivMapOfInjective inc hinc T.ker).finrank_eq.symm
  have hrestricted : Module.finrank K T.ker + Module.finrank K T.range =
      Fintype.card ρ * Module.finrank K F.ker := by
    rw [add_comm, T.finrank_range_add_finrank_ker, Module.finrank_pi_fintype]
    simp
  change Module.finrank K (frozenWitnessDirection F q w A) + Module.finrank K T.range +
    Fintype.card ρ * Module.finrank K F.range = Fintype.card ρ * Module.finrank K S
  rw [hdir, hrestricted, ← Nat.mul_add, add_comm (Module.finrank K F.ker),
    F.finrank_range_add_finrank_ker]

end CriticalEmbedding.ThirdBatch06
