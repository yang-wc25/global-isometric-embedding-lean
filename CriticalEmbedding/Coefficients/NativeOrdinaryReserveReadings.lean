import CriticalEmbedding.Coefficients.NativeGroupOpeningReadings
import CriticalEmbedding.Coefficients.NativeOrdinaryCommonTables
import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumWindow
import CriticalEmbedding.Coefficients.NativeOrdinaryFormGroup

/-!
# The ordinary spectral interval on a fixed compressed pencil

A Schur opening retains the selected basis of left stresses. The same
multilinear position and velocity readings are used on the high columns
and at every point of the opened pair. The additional angular condition
can be imposed on any sufficiently small neighborhood of zero.
-/

noncomputable section
set_option cleanup.letToHave false
set_option quotPrecheck false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter CriticalEmbedding.SignedPencils
  CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
  SignedPencilScratch CriticalEmbedding.NewBatch06
open scoped Classical BigOperators ContDiff Topology Matrix ComplexOrder Matrix.Norms.Elementwise

/-- Rank and linear-independence condition on a pair of elected Gaussian tables,
written without `let` bindings. Definitionally equal to the `let pair / X / V` form. -/
def GoodGaussianPair {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (pair : (Fin 2 → Matrix I J ℝ) × (Fin 2 → Matrix I J ℝ)) : Prop :=
  9 ≤ ((phaseRowGram (columnsOfRealImag (pair.1 0) (pair.1 1))
        (columnsOfRealImag (pair.2 0) (pair.2 1))).map Complex.re).rank ∧
    ∃ v : J → ℝ, LinearIndependent ℝ
      (fun i => physicalReadingForms (columnsOfRealImag (pair.1 0) (pair.1 1))
        (columnsOfRealImag (pair.2 0) (pair.2 1)) i v)

variable {X E₀ V K I : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E₀] [Module ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V] [Module ℝ V] [Fintype I] [DecidableEq I]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

attribute [local instance] ordinaryFormAddGroup

variable (C : W →ₗ[ℝ] E₀) (cot : X ≃ₗ[ℝ] V) (nat : C.ker → K)
  (polar : V → V → K → ℝ) (squareRead : V → K → ℝ)
  (plane : Submodule ℝ X) (p : X →ₗ[ℝ] ℝ)
  (u : X) (τ : C.ker) (sign : ℝ) (r₀ : Fin 2 → X) (selected : Fin 96 → C.ker)

local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "R" => originalOpeningRiesz W C
local notation "Tang" => (plane ⊓ p.ker : Submodule ℝ X)
local notation "Two" => (Fin 2 → ℝ)
local notation "Rows" => (Two →ₗ[ℝ] Matrix I (Fin 2) ℝ)

private theorem transfer_reserve {P V P' V' : ℝ × ℝ → Rows}
    {b : Fin 2 → Two} {g : ℝ × ℝ → Prop} {r : ℝ}
    (hp : P = P') (hv : V = V') (h : OriginalOpeningReserve P V b g r) :
    OriginalOpeningReserve P' V' b g r :=
  hp ▸ hv ▸ h

omit [DecidableEq I] in
/-- Identify the two complete tables first. Substitution then transports
the Gram rank and the independent test rows together. -/
private theorem rank_of_column_pair {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Two →ₗ[ℝ] Matrix I J ℝ)
    (pair : (Fin 2 → Matrix I J ℝ) × (Fin 2 → Matrix I J ℝ))
    (same : ∀ i : Fin 2, A (Pi.single i 1) = pair.1 i ∧ B (Pi.single i 1) = pair.2 i)
    (good : let U := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9 ≤ ((phaseRowGram U V).map Complex.re).rank ∧
        ∃ v : J → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms U V i v)) :
    let e : Fin 2 → Two := fun i => Pi.single i (1:ℝ)
    let U := columnsOfRealImag (A (e 0)) (A (e 1))
    let V := columnsOfRealImag (B (e 0)) (B (e 1))
    9 ≤ ((phaseRowGram U V).map Complex.re).rank ∧
      ∃ v : J → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms U V i v) := by
  have ident : pair = (fun i => A (Pi.single i 1), fun i => B (Pi.single i 1)) :=
    Prod.ext (funext fun i => (same i).1.symm) (funext fun i => (same i).2.symm)
  subst pair
  exact good

set_option maxHeartbeats 900000 in
omit [FiniteDimensional ℝ E₀] in
/-- Buy the gain radius and the interval simultaneously. The witness on
the central axis uses the same ordered stresses as the elected high group. -/
theorem reserve_of_physical_opening
    (injective : Injective nat)
    (opened : physicalOpeningReadings W C cot nat polar squareRead plane p u τ sign r₀ selected)
    (pair : (Fin 2 → Matrix I (Fin 96) ℝ) × (Fin 2 → Matrix I (Fin 96) ℝ))
    (tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows)
    (compat : let ref : Fin 96 → Y := fun i => R (selected i)
      ∃ (A : I → X →L[ℝ] Y →L[ℝ] ℝ) (B : I → X →L[ℝ] X →L[ℝ] Y →L[ℝ] ℝ),
        (∀ ν : Fin 2, openingReadTable A r₀ ref (Pi.single ν 1) = pair.1 ν ∧
          openingReadTable (fun i => B i u) r₀ ref (Pi.single ν 1) = pair.2 ν) ∧
        ∀ (ξ : X) (r : Fin 2 → X) (l : Fin 2 → Y),
          openingReadTable A r l = (tables ξ r l).1 ∧
          openingReadTable (fun i => B i ξ) r l = (tables ξ r l).2)
    (test : ↥Tang → Prop → Prop)
    (keep : ∀ᶠ v in 𝓝 (0:Tang), ∀ g : Prop, g → test v g)
    (good : GoodGaussianPair pair) :
    ∃ (ψ : ℝ × ℝ → ↥Tang) (r : ℝ × ℝ → Fin 2 → X) (l : ℝ × ℝ → Fin 2 → Y)
      (d₂ : Two), (d₂ = Pi.single 1 1 ∨ d₂ = -Pi.single 1 1) ∧
      let ξ (y : ℝ × ℝ) := u + (ψ y : X)
      let right (y : ℝ × ℝ) := (rightAt W C (ξ y)).map cot.toLinearMap
      let left (y : ℝ × ℝ) (i : Fin 2) := nat ((R).symm (l y i))
      let tab (y : ℝ × ℝ) := tables (ξ y) (r y) (l y)
      (∀ t, ξ (0,t) = u ∧ r (0,t) = r₀) ∧
      ∃ (a c₀ c₁ : Fin 96 → ℝ) (radius gain : ℝ),
        LinearIndependent ℝ ![a,c₀] ∧ 0 < radius ∧ 0 < gain ∧
        (∀ t : ℝ, |t| ≤ radius → ∀ v : Fin 2 → ℝ, ‖v‖ = 1 →
          gain ≤ ‖∑ i,v i • ![a,c₀+t • c₁] i‖) ∧
        ((∀ t : ℝ,
          let ref := fun i => R (selected i)
          l (0,t) = ![∑ i,a i • ref i,∑ i,(c₀+t • c₁) i • ref i]) ∧
         (∀ y ∈ Metric.ball ((0,0):ℝ × ℝ) radius,
           ContDiffAt ℝ ∞ ψ y ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) y) ∧
             (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
             (∀ i,cot (r y i) ∈ right y) ∧
             ∀ i η, polar (cot (ξ y)) η (left y i) = 0)) ∧
        ∀ α : ℝ, 0 < α → OriginalOpeningReserve (fun y => (tab y).1) (fun y => (tab y).2)
          ![Pi.single 0 (1:ℝ),d₂] (fun y => test (ψ y) (ξ y ∈ plane ∧ p (ξ y) = 1 ∧
            0 < sign * squareRead (cot (ξ y)) (nat τ) ∧ finrank ℝ (right y) = 2 ∧
            (∀ i,cot (r y i) ∈ right y) ∧ (∀ η, η ∈ right y ↔ ∀ Q : K, polar (cot (ξ y)) η Q = 0) ∧
            (∀ i η, polar (cot (ξ y)) η (left y i) = 0) ∧
            Surjective (intrinsicTerminalSchur W Tang C (ξ y)))) (min α radius) := by
  obtain ⟨base,identified,openRows⟩ := opened
  let ref := fun i => R (selected i)
  obtain ⟨A,B,high,common⟩ := compat
  let T₀ := openingReadTable A r₀ ref
  let V₀ := openingReadTable (fun i => B i u) r₀ ref
  have rank := rank_of_column_pair T₀ V₀ pair high good
  obtain ⟨d₂,hd₂,a,c₀,c₁,ind,cross⟩ := elect_original_crossing_rows T₀ V₀ rank
  let oriented : Fin 2 → Two := ![Pi.single 0 (1:ℝ),d₂]
  obtain ⟨ψ,r,l,center,centralL,nearby⟩ := openRows a c₀ c₁ ind
  let ξ (v : ℝ × ℝ) := u + (ψ v : X)
  let T (v : ℝ × ℝ) := openingReadTable A (r v) (l v)
  let Vel (v : ℝ × ℝ) := openingReadTable (fun i => B i (ξ v)) (r v) (l v)
  let tab (v : ℝ × ℝ) := tables (ξ v) (r v) (l v)
  have peq : T = fun y => (tab y).1 := funext fun y => (common (ξ y) (r y) (l y)).1
  have veq : Vel = fun y => (tab y).2 := funext fun y => (common (ξ y) (r y) (l y)).2
  have axis := OrdinarySpectrumWindow.axis_coordinates (leftAt W C u)
    base selected identified R nat injective l a c₀ c₁ centralL
  have cent (t : ℝ) : ξ (0,t) = u ∧ r (0,t) = r₀ ∧
      l (0,t) = ![∑ i,a i • ref i,∑ i,(c₀+t • c₁) i • ref i] :=
    ⟨(center t).1,(center t).2,axis t⟩
  have sm : ∀ᶠ y in 𝓝 ((0,0):ℝ × ℝ), ContDiffAt ℝ ∞ ξ y ∧
      (∀ i,ContDiffAt ℝ ∞ (fun z => r z i) y) ∧ ∀ i,ContDiffAt ℝ ∞ (fun z => l z i) y := by
    filter_upwards [nearby] with y hy
    exact ⟨contDiffAt_const.add ((Tang).subtypeL.contDiff.contDiffAt.comp y hy.1),hy.2.1,hy.2.2.1⟩
  let right (y : ℝ × ℝ) := (rightAt W C (ξ y)).map cot.toLinearMap
  let left (y : ℝ × ℝ) (i : Fin 2) := nat ((R).symm (l y i))
  have frames : ∀ᶠ y in 𝓝 ((0,0):ℝ × ℝ), ContDiffAt ℝ ∞ ψ y ∧
      (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) y) ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
        (∀ i,cot (r y i) ∈ right y) ∧ ∀ i η, polar (cot (ξ y)) η (left y i) = 0 := by
    filter_upwards [nearby] with y hy
    obtain ⟨sψ,sr,sl,_,_,_,hr,_,hl,_⟩ := hy
    exact ⟨sψ,sr,sl,hr,hl⟩
  obtain ⟨rr,gain,hrr,pg,low,frameBall,buy⟩ :=
    OrdinarySpectrumWindow.reserve_of_opened_frames A B ξ r l u r₀ ref a c₀ c₁ ind cent sm oriented cross frames
  refine ⟨ψ,r,l,d₂,hd₂,center,a,c₀,c₁,rr,gain,ind,hrr,pg,low,⟨axis,frameBall⟩,?_⟩
  intro α hα
  change OriginalOpeningReserve (fun y => (tab y).1) (fun y => (tab y).2) oriented _ (min α rr)
  refine transfer_reserve peq veq (buy _ ?_ α hα)
  have zero : ψ ((0,0):ℝ × ℝ) = 0 := by
    apply Subtype.ext
    have h : u + ((ψ ((0,0):ℝ × ℝ)):X) = u + (0:X) := by
      simpa only [add_zero] using (center 0).1
    exact add_left_cancel h
  have remain : ∀ᶠ y in 𝓝 ((0,0):ℝ × ℝ), ∀ g : Prop, g → test (ψ y) g := by
    have cont : ContinuousAt ψ ((0,0):ℝ × ℝ) := nearby.self_of_nhds.1.continuousAt
    have inside : ∀ᶠ v in 𝓝 (ψ ((0,0):ℝ × ℝ)), ∀ g : Prop, g → test v g := by rwa [zero]
    exact cont.tendsto.eventually inside
  filter_upwards [nearby,remain] with y hy hyTest
  intro nz
  obtain ⟨_,_,_,inPlane,gauge,positive,rights,rightAll,leftAll,sur,two⟩ := hy
  exact hyTest _ ⟨inPlane,gauge,positive,two nz,rights,rightAll,leftAll,sur⟩

omit [FiniteDimensional ℝ E₀] in
/-- Scalar-entry wrapper around `reserve_of_physical_opening`.
Rebuilds the bilinear/trilinear operator tables inside this low-parameter module
so callers with large context never mention `openingReadTable` or nested
`ContinuousLinearMap` towers. -/
theorem reserve_of_physical_opening_from_scalar
    (injective : Injective nat)
    (opened : physicalOpeningReadings W C cot nat polar squareRead plane p u τ sign r₀ selected)
    (pair : (Fin 2 → Matrix I (Fin 96) ℝ) × (Fin 2 → Matrix I (Fin 96) ℝ))
    (tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows)
    {S : Type*} (read : Y → S) (row : I → X → S → ℝ) (speed : I → X → X → S → ℝ)
    (original : Fin 96 → S)
    (same : ∀ t, read (R (selected t)) = original t)
    (hlin :
      (∀ i u₁ u₂ l, row i (u₁ + u₂) (read l) = row i u₁ (read l) + row i u₂ (read l)) ∧
      (∀ i (c : ℝ) u l, row i (c • u) (read l) = c * row i u (read l)) ∧
      (∀ i u l₁ l₂, row i u (read (l₁ + l₂)) = row i u (read l₁) + row i u (read l₂)) ∧
      (∀ i (c : ℝ) u l, row i u (read (c • l)) = c * row i u (read l)) ∧
      (∀ i ξ₁ ξ₂ v l, speed i (ξ₁ + ξ₂) v (read l) = speed i ξ₁ v (read l) + speed i ξ₂ v (read l)) ∧
      (∀ i (c : ℝ) ξ v l, speed i (c • ξ) v (read l) = c * speed i ξ v (read l)) ∧
      (∀ i ξ v₁ v₂ l, speed i ξ (v₁ + v₂) (read l) = speed i ξ v₁ (read l) + speed i ξ v₂ (read l)) ∧
      (∀ i (c : ℝ) ξ v l, speed i ξ (c • v) (read l) = c * speed i ξ v (read l)) ∧
      (∀ i ξ v l₁ l₂, speed i ξ v (read (l₁ + l₂)) = speed i ξ v (read l₁) + speed i ξ v (read l₂)) ∧
      (∀ i (c : ℝ) ξ v l, speed i ξ v (read (c • l)) = c * speed i ξ v (read l)))
    (hp₁ : ∀ ν, Matrix.of (fun i t => row i (r₀ ν) (original t)) = pair.1 ν)
    (hp₂ : ∀ ν, Matrix.of (fun i t => speed i u (r₀ ν) (original t)) = pair.2 ν)
    (ht₁ : ∀ ξ r l, (Pi.basisFun ℝ (Fin 2)).constr ℝ
      (fun ν => Matrix.of (fun i t => row i (r ν) (read (l t)))) = (tables ξ r l).1)
    (ht₂ : ∀ ξ r l, (Pi.basisFun ℝ (Fin 2)).constr ℝ
      (fun ν => Matrix.of (fun i t => speed i ξ (r ν) (read (l t)))) = (tables ξ r l).2)
    (test : ↥Tang → Prop → Prop)
    (keep : ∀ᶠ v in 𝓝 (0:Tang), ∀ g : Prop, g → test v g)
    (good : GoodGaussianPair pair) :
    ∃ (ψ : ℝ × ℝ → ↥Tang) (r : ℝ × ℝ → Fin 2 → X) (l : ℝ × ℝ → Fin 2 → Y)
      (d₂ : Two), (d₂ = Pi.single 1 1 ∨ d₂ = -Pi.single 1 1) ∧
      let ξ (y : ℝ × ℝ) := u + (ψ y : X)
      let right (y : ℝ × ℝ) := (rightAt W C (ξ y)).map cot.toLinearMap
      let left (y : ℝ × ℝ) (i : Fin 2) := nat ((R).symm (l y i))
      let tab (y : ℝ × ℝ) := tables (ξ y) (r y) (l y)
      (∀ t, ξ (0,t) = u ∧ r (0,t) = r₀) ∧
      ∃ (a c₀ c₁ : Fin 96 → ℝ) (radius gain : ℝ),
        LinearIndependent ℝ ![a,c₀] ∧ 0 < radius ∧ 0 < gain ∧
        (∀ t : ℝ, |t| ≤ radius → ∀ v : Fin 2 → ℝ, ‖v‖ = 1 →
          gain ≤ ‖∑ i,v i • ![a,c₀+t • c₁] i‖) ∧
        ((∀ t : ℝ,
          let ref := fun i => R (selected i)
          l (0,t) = ![∑ i,a i • ref i,∑ i,(c₀+t • c₁) i • ref i]) ∧
         (∀ y ∈ Metric.ball ((0,0):ℝ × ℝ) radius,
           ContDiffAt ℝ ∞ ψ y ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) y) ∧
             (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
             (∀ i,cot (r y i) ∈ right y) ∧
             ∀ i η, polar (cot (ξ y)) η (left y i) = 0)) ∧
        ∀ α : ℝ, 0 < α → OriginalOpeningReserve (fun y => (tab y).1) (fun y => (tab y).2)
          ![Pi.single 0 (1:ℝ),d₂] (fun y => test (ψ y) (ξ y ∈ plane ∧ p (ξ y) = 1 ∧
            0 < sign * squareRead (cot (ξ y)) (nat τ) ∧ finrank ℝ (right y) = 2 ∧
            (∀ i,cot (r y i) ∈ right y) ∧ (∀ η, η ∈ right y ↔ ∀ Q : K, polar (cot (ξ y)) η Q = 0) ∧
            (∀ i η, polar (cot (ξ y)) η (left y i) = 0) ∧
            Surjective (intrinsicTerminalSchur W Tang C (ξ y)))) (min α radius) := by
  have entries := OrdinarySpectrumWindow.rebuild_bilinear_trilinear
    (fun i v l => row i v (read l)) (fun i ξ v l => speed i ξ v (read l))
    hlin.1 hlin.2.1 hlin.2.2.1 hlin.2.2.2.1 hlin.2.2.2.2.1
    hlin.2.2.2.2.2.1 hlin.2.2.2.2.2.2.1 hlin.2.2.2.2.2.2.2.1
    hlin.2.2.2.2.2.2.2.2.1 hlin.2.2.2.2.2.2.2.2.2
  have compat := OrdinarySpectrumWindow.common_tables_eq read row speed u r₀
    (fun i => R (selected i)) original pair.1 pair.2
    (fun ξ r l => (tables ξ r l).1) (fun ξ r l => (tables ξ r l).2)
    same entries hp₁ hp₂ ht₁ ht₂
  exact reserve_of_physical_opening W C cot nat polar squareRead plane p u τ sign r₀ selected
    injective opened pair tables compat test keep good

omit [FiniteDimensional ℝ E₀] in
/-- Flat 1-constructor bundle of the ordinary opening reserve witness so callers
can unpack all fields in one `Nonempty.elim` without nested `rcases` or monolithic
kernel `isDefEq` across 18 existential/conjunction layers. -/
structure OrdinaryReserveWitness
    (tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows)
    (test : ↥Tang → Prop → Prop) where
  ψ : ℝ × ℝ → ↥Tang
  r : ℝ × ℝ → Fin 2 → X
  l : ℝ × ℝ → Fin 2 → Y
  d₂ : Two
  hd₂ : d₂ = Pi.single 1 1 ∨ d₂ = -Pi.single 1 1
  center : ∀ t, u + (ψ (0, t) : X) = u ∧ r (0, t) = r₀
  a₀ : Fin 96 → ℝ
  c₀ : Fin 96 → ℝ
  c₁ : Fin 96 → ℝ
  gainRadius : ℝ
  gain : ℝ
  ind : LinearIndependent ℝ ![a₀, c₀]
  hgr : 0 < gainRadius
  hg : 0 < gain
  low : ∀ t : ℝ, |t| ≤ gainRadius → ∀ v : Fin 2 → ℝ, ‖v‖ = 1 →
    gain ≤ ‖∑ i, v i • ![a₀, c₀ + t • c₁] i‖
  hl : ∀ t : ℝ,
    let ref := fun i => R (selected i)
    l (0, t) = ![∑ i, a₀ i • ref i, ∑ i, (c₀ + t • c₁) i • ref i]
  hball : ∀ y ∈ Metric.ball ((0, 0) : ℝ × ℝ) gainRadius,
    ContDiffAt ℝ ∞ ψ y ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) y) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
      (∀ i, cot (r y i) ∈ (rightAt W C (u + (ψ y : X))).map cot.toLinearMap) ∧
      ∀ i η, polar (cot (u + (ψ y : X))) η (nat ((R).symm (l y i))) = 0
  hres : ∀ α : ℝ, 0 < α →
    OriginalOpeningReserve
      (fun y => (tables (u + (ψ y : X)) (r y) (l y)).1)
      (fun y => (tables (u + (ψ y : X)) (r y) (l y)).2)
      ![Pi.single 0 (1 : ℝ), d₂]
      (fun y => test (ψ y)
        (u + (ψ y : X) ∈ plane ∧ p (u + (ψ y : X)) = 1 ∧
          0 < sign * squareRead (cot (u + (ψ y : X))) (nat τ) ∧
          finrank ℝ ((rightAt W C (u + (ψ y : X))).map cot.toLinearMap) = 2 ∧
          (∀ i, cot (r y i) ∈ (rightAt W C (u + (ψ y : X))).map cot.toLinearMap) ∧
          (∀ η, η ∈ (rightAt W C (u + (ψ y : X))).map cot.toLinearMap ↔
            ∀ Q : K, polar (cot (u + (ψ y : X))) η Q = 0) ∧
          (∀ i η, polar (cot (u + (ψ y : X))) η (nat ((R).symm (l y i))) = 0) ∧
          Surjective (intrinsicTerminalSchur W Tang C (u + (ψ y : X)))))
      (min α gainRadius)

omit [FiniteDimensional ℝ E₀] in
/-- Flat 1-constructor bundle of the ordinary opening spectrum witness. -/
structure OrdinarySpectrumWitness
    (tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows)
    (test : ↥Tang → Prop → Prop) where
  ψ : ℝ × ℝ → ↥Tang
  r : ℝ × ℝ → Fin 2 → X
  l : ℝ × ℝ → Fin 2 → Y
  d₂ : Two
  hd₂ : d₂ = Pi.single 1 1 ∨ d₂ = -Pi.single 1 1
  center : ∀ t, u + (ψ (0, t) : X) = u ∧ r (0, t) = r₀
  hspec : ∀ α : ℝ, 0 < α →
    OriginalOpeningSpectrum
      (fun y => (tables (u + (ψ y : X)) (r y) (l y)).1)
      (fun y => (tables (u + (ψ y : X)) (r y) (l y)).2)
      ![Pi.single 0 (1 : ℝ), d₂]
      (fun y => test (ψ y)
        (u + (ψ y : X) ∈ plane ∧ p (u + (ψ y : X)) = 1 ∧
          0 < sign * squareRead (cot (u + (ψ y : X))) (nat τ) ∧
          finrank ℝ ((rightAt W C (u + (ψ y : X))).map cot.toLinearMap) = 2 ∧
          (∀ i, cot (r y i) ∈ (rightAt W C (u + (ψ y : X))).map cot.toLinearMap) ∧
          (∀ η, η ∈ (rightAt W C (u + (ψ y : X))).map cot.toLinearMap ↔
            ∀ Q : K, polar (cot (u + (ψ y : X))) η Q = 0) ∧
          (∀ i η, polar (cot (u + (ψ y : X))) η (nat ((R).symm (l y i))) = 0) ∧
          Surjective (intrinsicTerminalSchur W Tang C (u + (ψ y : X)))))
      α

omit [FiniteDimensional ℝ E₀] in
/-- Forget the interval while retaining the selected physical point. -/
def OrdinaryReserveWitness.toSpectrum
    {tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows}
    {test : ↥Tang → Prop → Prop}
    (w : OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables test) :
    OrdinarySpectrumWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      tables test where
  ψ := w.ψ
  r := w.r
  l := w.l
  d₂ := w.d₂
  hd₂ := w.hd₂
  center := w.center
  hspec := fun α hα => ((w.hres α hα).mono_radius (min_le_left _ _)).to_spectrum

omit [FiniteDimensional ℝ E₀] in
/-- Strengthen the pointwise test predicate on an `OrdinaryReserveWitness` without
re-unpacking the 18 witness fields. -/
def OrdinaryReserveWitness.map_test
    {tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows}
    {test₁ test₂ : ↥Tang → Prop → Prop}
    (w : OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables test₁)
    (hmap : ∀ y : ℝ × ℝ,
      test₁ (w.ψ y)
        (u + (w.ψ y : X) ∈ plane ∧ p (u + (w.ψ y : X)) = 1 ∧
          0 < sign * squareRead (cot (u + (w.ψ y : X))) (nat τ) ∧
          finrank ℝ ((rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap) = 2 ∧
          (∀ i, cot (w.r y i) ∈ (rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap) ∧
          (∀ η, η ∈ (rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap ↔
            ∀ Q : K, polar (cot (u + (w.ψ y : X))) η Q = 0) ∧
          (∀ i η, polar (cot (u + (w.ψ y : X))) η (nat ((R).symm (w.l y i))) = 0) ∧
          Surjective (intrinsicTerminalSchur W Tang C (u + (w.ψ y : X)))) →
      test₂ (w.ψ y)
        (u + (w.ψ y : X) ∈ plane ∧ p (u + (w.ψ y : X)) = 1 ∧
          0 < sign * squareRead (cot (u + (w.ψ y : X))) (nat τ) ∧
          finrank ℝ ((rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap) = 2 ∧
          (∀ i, cot (w.r y i) ∈ (rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap) ∧
          (∀ η, η ∈ (rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap ↔
            ∀ Q : K, polar (cot (u + (w.ψ y : X))) η Q = 0) ∧
          (∀ i η, polar (cot (u + (w.ψ y : X))) η (nat ((R).symm (w.l y i))) = 0) ∧
          Surjective (intrinsicTerminalSchur W Tang C (u + (w.ψ y : X))))) :
    OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables test₂ where
  ψ := w.ψ
  r := w.r
  l := w.l
  d₂ := w.d₂
  hd₂ := w.hd₂
  center := w.center
  a₀ := w.a₀
  c₀ := w.c₀
  c₁ := w.c₁
  gainRadius := w.gainRadius
  gain := w.gain
  ind := w.ind
  hgr := w.hgr
  hg := w.hg
  low := w.low
  hl := w.hl
  hball := w.hball
  hres := fun α hα => (w.hres α hα).map hmap

omit [FiniteDimensional ℝ E₀] in
/-- Shrink `gainRadius` by `ε' > 0` and strengthen the pointwise test predicate on
`Metric.ball (0, 0) ε'`. -/
def OrdinaryReserveWitness.shrink_map_test
    {tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows}
    {test₁ test₂ : ↥Tang → Prop → Prop}
    (w : OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables test₁)
    {ε' : ℝ} (hε' : 0 < ε')
    (hmap : ∀ y ∈ Metric.ball ((0, 0) : ℝ × ℝ) ε',
      test₁ (w.ψ y)
        (u + (w.ψ y : X) ∈ plane ∧ p (u + (w.ψ y : X)) = 1 ∧
          0 < sign * squareRead (cot (u + (w.ψ y : X))) (nat τ) ∧
          finrank ℝ ((rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap) = 2 ∧
          (∀ i, cot (w.r y i) ∈ (rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap) ∧
          (∀ η, η ∈ (rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap ↔
            ∀ Q : K, polar (cot (u + (w.ψ y : X))) η Q = 0) ∧
          (∀ i η, polar (cot (u + (w.ψ y : X))) η (nat ((R).symm (w.l y i))) = 0) ∧
          Surjective (intrinsicTerminalSchur W Tang C (u + (w.ψ y : X)))) →
      test₂ (w.ψ y)
        (u + (w.ψ y : X) ∈ plane ∧ p (u + (w.ψ y : X)) = 1 ∧
          0 < sign * squareRead (cot (u + (w.ψ y : X))) (nat τ) ∧
          finrank ℝ ((rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap) = 2 ∧
          (∀ i, cot (w.r y i) ∈ (rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap) ∧
          (∀ η, η ∈ (rightAt W C (u + (w.ψ y : X))).map cot.toLinearMap ↔
            ∀ Q : K, polar (cot (u + (w.ψ y : X))) η Q = 0) ∧
          (∀ i η, polar (cot (u + (w.ψ y : X))) η (nat ((R).symm (w.l y i))) = 0) ∧
          Surjective (intrinsicTerminalSchur W Tang C (u + (w.ψ y : X))))) :
    OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables test₂ where
  ψ := w.ψ
  r := w.r
  l := w.l
  d₂ := w.d₂
  hd₂ := w.hd₂
  center := w.center
  a₀ := w.a₀
  c₀ := w.c₀
  c₁ := w.c₁
  gainRadius := min w.gainRadius ε'
  gain := w.gain
  ind := w.ind
  hgr := lt_min w.hgr hε'
  hg := w.hg
  low := fun t ht => w.low t (ht.trans (min_le_left _ _))
  hl := w.hl
  hball := fun y hy => w.hball y (Metric.ball_subset_ball (min_le_left _ _) hy)
  hres := fun α hα => by
    let β := min α ε'
    have small := w.hres β (lt_min hα hε')
    have sameCap : min β w.gainRadius = min α (min w.gainRadius ε') := by
      simp only [β, min_assoc, min_left_comm, min_comm]
    rw [sameCap] at small
    exact OriginalOpeningReserve.map_in_ball small fun y hnear hg =>
      hmap y (Metric.ball_subset_ball
        ((min_le_right α (min w.gainRadius ε')).trans (min_le_right w.gainRadius ε')) hnear) hg

omit [FiniteDimensional ℝ E₀] in
/-- Package `reserve_of_physical_opening_from_scalar` into a flat
`OrdinaryReserveWitness`. -/
theorem reserve_witness_of_physical_opening_from_scalar
    (injective : Injective nat)
    (opened : physicalOpeningReadings W C cot nat polar squareRead plane p u τ sign r₀ selected)
    (pair : (Fin 2 → Matrix I (Fin 96) ℝ) × (Fin 2 → Matrix I (Fin 96) ℝ))
    (tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows)
    {S : Type*} (read : Y → S) (row : I → X → S → ℝ) (speed : I → X → X → S → ℝ)
    (original : Fin 96 → S)
    (same : ∀ t, read (R (selected t)) = original t)
    (hlin :
      (∀ i u₁ u₂ l, row i (u₁ + u₂) (read l) = row i u₁ (read l) + row i u₂ (read l)) ∧
      (∀ i (c : ℝ) u l, row i (c • u) (read l) = c * row i u (read l)) ∧
      (∀ i u l₁ l₂, row i u (read (l₁ + l₂)) = row i u (read l₁) + row i u (read l₂)) ∧
      (∀ i (c : ℝ) u l, row i u (read (c • l)) = c * row i u (read l)) ∧
      (∀ i ξ₁ ξ₂ v l, speed i (ξ₁ + ξ₂) v (read l) = speed i ξ₁ v (read l) + speed i ξ₂ v (read l)) ∧
      (∀ i (c : ℝ) ξ v l, speed i (c • ξ) v (read l) = c * speed i ξ v (read l)) ∧
      (∀ i ξ v₁ v₂ l, speed i ξ (v₁ + v₂) (read l) = speed i ξ v₁ (read l) + speed i ξ v₂ (read l)) ∧
      (∀ i (c : ℝ) ξ v l, speed i ξ (c • v) (read l) = c * speed i ξ v (read l)) ∧
      (∀ i ξ v l₁ l₂, speed i ξ v (read (l₁ + l₂)) = speed i ξ v (read l₁) + speed i ξ v (read l₂)) ∧
      (∀ i (c : ℝ) ξ v l, speed i ξ v (read (c • l)) = c * speed i ξ v (read l)))
    (hp₁ : ∀ ν, Matrix.of (fun i t => row i (r₀ ν) (original t)) = pair.1 ν)
    (hp₂ : ∀ ν, Matrix.of (fun i t => speed i u (r₀ ν) (original t)) = pair.2 ν)
    (ht₁ : ∀ ξ r l, (Pi.basisFun ℝ (Fin 2)).constr ℝ
      (fun ν => Matrix.of (fun i t => row i (r ν) (read (l t)))) = (tables ξ r l).1)
    (ht₂ : ∀ ξ r l, (Pi.basisFun ℝ (Fin 2)).constr ℝ
      (fun ν => Matrix.of (fun i t => speed i ξ (r ν) (read (l t)))) = (tables ξ r l).2)
    (test : ↥Tang → Prop → Prop)
    (keep : ∀ᶠ v in 𝓝 (0:Tang), ∀ g : Prop, g → test v g)
    (good : GoodGaussianPair pair) :
    Nonempty (OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables test) := by
  obtain ⟨ψ, r, l, d₂, hd₂, center, a₀, c₀, c₁, gainRadius, gain, ind, hgr, hg, low,
      ⟨hl, hball⟩, hres⟩ :=
    reserve_of_physical_opening_from_scalar W C cot nat polar squareRead plane p u τ sign r₀
      selected injective opened pair tables read row speed original same hlin
      hp₁ hp₂ ht₁ ht₂ test keep good
  exact ⟨⟨ψ, r, l, d₂, hd₂, center, a₀, c₀, c₁, gainRadius, gain, ind, hgr, hg, low,
    hl, hball, hres⟩⟩

#print axioms reserve_of_physical_opening
#print axioms reserve_of_physical_opening_from_scalar
#print axioms reserve_witness_of_physical_opening_from_scalar

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
