import CriticalEmbedding.Coefficients.NativePencilOpening

/-!
The corank-two opening is transported through the actual covector map and
stress reading before any manifold, installation or moving mark is supplied.
The same polar identity identifies both kernels and the signed quadratic
reading. The nominated right pair and the whole central path of left stresses
are retained.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03
  CriticalEmbedding.SignedPencils.P04 SignedPencilScratch
open scoped Classical ContDiff BigOperators Topology

private theorem transportedOpening_axis {J V Y K : Type*}
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid Y] [Module ℝ Y]
    (S : Submodule ℝ V) (e : (J → ℝ) ≃ₗ[ℝ] S) (R : V ≃ₗ[ℝ] Y)
    (read : V → K) (a c d : J → ℝ) (l : ℝ × ℝ → Fin 2 → Y)
    (axis : ∀ t, l (0,t) = ![R (e a).val, R (e c + t • e d).val]) :
    ∀ t, (fun i => read (R.symm (l (0,t) i))) =
      ![read (e a).val, read (e (c+t • d)).val] := by
  intro t
  rw [axis, map_add e, map_smul e]
  funext i
  fin_cases i <;> exact congrArg read (R.symm_apply_apply _)

section Transport

variable {X E V K : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℝ V]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance transportedOpeningFormsGroup : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E) (cot : X ≃ₗ[ℝ] V) (nat : C.ker → K)
  (polar : V → V → K → ℝ)
  (pair : ∀ Q v v', pencilAt W C v v' Q = polar (cot v) (cot v') (nat Q))

include pair

/-- The image of the original right kernel is exactly the annihilator of
all physical stresses. Surjectivity concerns this same stress reading. -/
theorem transportedOpening_right_iff (surNat : Surjective nat) (u : X) (η : V) :
    η ∈ (rightAt W C u).map cot.toLinearMap ↔
      ∀ t : K, polar (cot u) η t = 0 := by
  obtain ⟨v, rfl⟩ := cot.surjective η
  have mem : cot v ∈ (rightAt W C u).map cot.toLinearMap ↔ v ∈ rightAt W C u := by
    constructor
    · rintro ⟨v', hv, he⟩
      exact cot.injective he ▸ hv
    · exact fun h => ⟨v, h, rfl⟩
  refine mem.trans ?_
  constructor
  · intro hv t
    obtain ⟨Q, rfl⟩ := surNat t
    exact (pair Q u v).symm.trans
      (DFunLike.congr_fun (show pencilAt W C u v = 0 from hv) Q)
  · intro h
    change pencilAt W C u v = 0
    apply LinearMap.ext
    intro Q
    exact (pair Q u v).trans (h (nat Q))

/-- A nominated left stress annihilates every physical covector, with no
choice of a second stress or cotangent identification. -/
theorem transportedOpening_left_zero (u : X) (Q : C.ker)
    (left : Q ∈ leftAt W C u) (η : V) :
    polar (cot u) η (nat Q) = 0 := by
  obtain ⟨v, rfl⟩ := cot.surjective η
  have h : (kernelForm W C).flip u Q = 0 := left
  exact (pair Q u v).symm.trans (DFunLike.congr_fun h v)

/-- The sign of the original pencil is the sign of its actual diagonal
reading. The polar and diagonal identities use the same physical stress. -/
theorem transportedOpening_positive_iff
    (squareRead : V → K → ℝ) (diagonal : ∀ t v, polar v v t = squareRead v t)
    (τ : C.ker) (sign : ℝ) (v : X) :
    0 < sign * kernelForm W C τ v v ↔
      0 < sign * squareRead (cot v) (nat τ) := by
  have same : pencilAt W C v v τ = squareRead (cot v) (nat τ) :=
    (pair τ v v).trans (diagonal (nat τ) (cot v))
  change (0 < sign * pencilAt W C v v τ) ↔ _
  rw [same]

/-- Open the original pencil and transport its complete physical reading.
The affine plane, its normalization, both nominated right vectors and the
entire chosen left basis path are preserved by the one opening. -/
theorem transported_original_pencil_opening
    (surNat : Surjective nat)
    (squareRead : V → K → ℝ) (diagonal : ∀ t v, polar v v t = squareRead v t)
    (square : finrank ℝ C.ker = finrank ℝ X)
    (plane : Submodule ℝ X) (p : X →ₗ[ℝ] ℝ)
    (u : X) (τ : C.ker) (sign : ℝ)
    (inPlane : u ∈ plane) (gauge : p u = 1)
    (positive : 0 < sign * squareRead (cot u) (nat τ))
    (normal : Surjective (intrinsicTerminalSchur W (plane ⊓ p.ker) C u))
    (r₀ : Fin 2 → X) (inRight : ∀ i, r₀ i ∈ rightAt W C u)
    (indR : LinearIndependent ℝ r₀)
    {«ι» : Type*} [Fintype «ι»] (basis : Module.Basis «ι» ℝ (leftAt W C u)) :
    ∀ a₀ c₀ c₁ : «ι» → ℝ, LinearIndependent ℝ ![a₀, c₀] →
      ∃ (ψ : ℝ × ℝ → ↥(plane ⊓ p.ker))
        (r : ℝ × ℝ → Fin 2 → X)
        (l : ℝ × ℝ → Fin 2 → CubicKernelCoordinates (Module.Dual ℝ C.ker)),
        let ξ (y : ℝ × ℝ) := u + (ψ y : X)
        let left (y : ℝ × ℝ) (i : Fin 2) :=
          nat ((originalOpeningRiesz W C).symm (l y i))
        let right (y : ℝ × ℝ) := (rightAt W C (ξ y)).map cot.toLinearMap
        (∀ t, ξ (0,t) = u ∧ r (0,t) = r₀) ∧
        (∀ t, (fun i => left (0,t) i) =
          ![nat ((basis.equivFun.symm a₀ : leftAt W C u).val),
            nat ((basis.equivFun.symm (c₀ + t • c₁) : leftAt W C u).val)]) ∧
        ∀ᶠ y in 𝓝 ((0,0) : ℝ × ℝ), ContDiffAt ℝ ∞ ψ y ∧
          (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) y) ∧
          (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
          ξ y ∈ plane ∧ p (ξ y) = 1 ∧
          0 < sign * squareRead (cot (ξ y)) (nat τ) ∧
          (∀ i, cot (r y i) ∈ right y) ∧
          (∀ η, η ∈ right y ↔ ∀ t : K, polar (cot (ξ y)) η t = 0) ∧
          (∀ i η, polar (cot (ξ y)) η (left y i) = 0) ∧
          Surjective (intrinsicTerminalSchur W (plane ⊓ p.ker) C (ξ y)) ∧
          (y.1 ≠ 0 → finrank ℝ (right y) = 2) := by
  classical
  letI : AddCommGroup (leftAt W C u) := Module.addCommMonoidToAddCommGroup ℝ
  intro a₀ c₀ c₁ irows
  let rep := basis.equivFun.symm
  let r' (i : Fin 2) : rightAt W C u := ⟨r₀ i, inRight i⟩
  have ri : LinearIndependent ℝ r' :=
    LinearIndependent.of_comp (rightAt W C u).subtype indR
  have li : LinearIndependent ℝ ![rep a₀, rep c₀] := by
    have eq : rep ∘ ![a₀, c₀] = ![rep a₀, rep c₀] :=
      funext fun i => by fin_cases i <;> rfl
    exact eq ▸ (irows.map' rep.toLinearMap (LinearMap.ker_eq_bot.mpr rep.injective))
  have value := transportedOpening_positive_iff W C cot nat polar pair squareRead diagonal τ sign
  obtain ⟨ψ, r, l, start, startL, opened⟩ :=
    original_pencil_opening W C square (plane ⊓ p.ker) u τ sign
      ((value u).mpr positive) normal r' ri (rep a₀) (rep c₀) (rep c₁) li
  let riesz := originalOpeningRiesz W C
  let ξ (y : ℝ × ℝ) := u + (ψ y : X)
  let left (y : ℝ × ℝ) (i : Fin 2) := nat (riesz.symm (l y i))
  let right (y : ℝ × ℝ) := (rightAt W C (ξ y)).map cot.toLinearMap
  refine ⟨ψ, r, l, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, (start t).2⟩
    change u + (ψ (0,t) : X) = u
    simp only [(start t).1, Submodule.coe_zero, add_zero]
  · exact transportedOpening_axis (leftAt W C u) rep riesz nat a₀ c₀ c₁ l startL
  · filter_upwards [opened] with y hy
    obtain ⟨smooth, sr, sl, ysign, rs, ls, ontoH, rank⟩ := hy
    have iv := (ψ y).property
    refine ⟨smooth, sr, sl, plane.add_mem inPlane iv.1, ?_, (value _).mp ysign,
      ?_, ?_, ?_, ontoH, ?_⟩
    · change p (u + (ψ y : X)) = 1
      rw [map_add, show p (ψ y : X) = 0 from iv.2, add_zero]
      exact gauge
    · exact fun i => ⟨r y i, rs i, rfl⟩
    · exact fun η => transportedOpening_right_iff W C cot nat polar pair surNat (ξ y) η
    · exact fun i η => transportedOpening_left_zero W C cot nat polar pair
        (ξ y) (riesz.symm (l y i)) (ls i) η
    · intro notZero
      exact ((rightAt W C (ξ y)).equivMapOfInjective cot.toLinearMap cot.injective).finrank_eq.symm.trans
        (rank notZero)

end Transport

#print axioms transportedOpening_right_iff
#print axioms transportedOpening_left_zero
#print axioms transportedOpening_positive_iff
#print axioms transported_original_pencil_opening

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
