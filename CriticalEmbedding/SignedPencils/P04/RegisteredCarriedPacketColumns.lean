import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedGraphSeed
import CriticalEmbedding.Stress.ReferenceNormalSprayPacketColumns
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Regularity of the four carried physical columns

The finite material price applies to four vector fields on the material
chart. The chart identity for the terminal state yields the complete
four-column operator on that same open set. Its source is the actual
reference spray, transported by the horizontal graph inclusion and
the terminal state used for the two packet harmonics.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Installation CriticalEmbedding.Stress
open CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalMetricBudget
open scoped BigOperators Classical InnerProductSpace ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M : Type*} {n d m k q : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

/-- Four smooth material readings are sufficient even if the applied
operator on the rest of the ambient space has no material estimate. -/
theorem registered_carried_columns_contDiffOn {a N : ℕ}
    (st : State M N) (native : State (Eu n) N) (e : OpenPartialHomeomorph M (Eu n))
    (U : Set (Eu n)) (chart : st.InChart native e U) (B : Eu n → Eu a →L[ℝ] Eu N)
    (paid : ∀ i, ContDiffOn ℝ ∞ (native.read (fun x => B x (EuclideanSpace.basisFun (Fin a) ℝ i))) U) :
    ContDiffOn ℝ ∞ (fun x => (st.G (e.symm x)).comp (B x)) U := by
  apply contDiffOn_clm_apply.mpr
  intro z
  let b := EuclideanSpace.basisFun (Fin a) ℝ
  have smooth : ContDiffOn ℝ ∞ (fun x => ∑ i, b.repr z i • native.read (fun y => B y (b i)) x) U := by
    apply ContDiffOn.sum
    intro i _
    exact (contDiffOn_const (c := b.repr z i)).smul (paid i)
  apply smooth.congr
  intro x hx
  have eqn := congrArg (fun G : Eu N →L[ℝ] Eu N => G (B x z)) (chart.operator_eq hx)
  change st.G (e.symm x) (B x z) = _
  calc
    _ = native.G x (B x z) := eqn
    _ = ∑ i, b.repr z i • native.read (fun y => B y (b i)) x := by
      conv_lhs => rw [← b.sum_repr z]
      simp only [map_sum,map_smul,State.read]

/-- When C51 has priced the entire local weak frame, a raw velocity
family with smooth ambient coefficients is also priced for regularity.
The coordinate coefficients are the actual fiber inner products. -/
theorem registered_weak_velocity_contDiffOn {a «D» N r : ℕ}
    (S : Eu n → Submodule ℝ (Eu «D»)) (U : Set (Eu n))
    (frame : ∀ x, Eu r ≃ₗᵢ[ℝ] S x) (Q : ∀ x, S x →ₗᵢ[ℝ] Eu N)
    (B : ∀ x, Eu a →L[ℝ] S x)
    (source : ∀ j, ContDiffOn ℝ ∞ (fun x => (frame x (EuclideanSpace.basisFun (Fin r) ℝ j)).val) U)
    (raw : ContDiffOn ℝ ∞ (fun x => (S x).subtypeL.comp (B x)) U)
    (carried : ∀ j, ContDiffOn ℝ ∞ (fun x => Q x (frame x (EuclideanSpace.basisFun (Fin r) ℝ j))) U) :
    ContDiffOn ℝ ∞ (fun x => (Q x).toContinuousLinearMap.comp (B x)) U := by
  apply contDiffOn_clm_apply.mpr
  intro t
  let e := EuclideanSpace.basisFun (Fin r) ℝ
  have sm : ContDiffOn ℝ ∞ (fun x => ∑ j, inner ℝ (frame x (e j)).val (B x t).val •
      Q x (frame x (e j))) U := by
    apply ContDiffOn.sum
    intro j _
    exact ((source j).inner ℝ (raw.clm_apply (contDiffOn_const (c:=t)))).smul (carried j)
  apply sm.congr
  intro x _
  let basis := e.map (frame x)
  have exp := congrArg (Q x) (basis.sum_repr' (B x t))
  simp only [basis,map_sum,map_smul,OrthonormalBasis.map_apply] at exp
  change Q x (B x t) = ∑ j, inner ℝ (frame x (e j)) (B x t) • Q x (frame x (e j))
  exact exp.symm

/-- The actual four-column reader of the terminal split, with the same
graph and the same material chart as the post-pulse state. The smooth
coordinate readings on the right are precisely the vector fields to
put in C51's finite material inventory. -/
theorem realized_graph_packet_columns_contDiffOn (data : Recipe M m k) (P u : M → Eu d)
    (b : M → Eu (m+1)) (δ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u)
    (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b) (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → Eu d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=IM) P x)
    (weight : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x) = 1)
    (r : Fin m → FiniteInstallationFamily.Scale) (μ : Fin m → ℝ) (s : FiniteInstallationFamily.Scale) (up : ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (native : State (Eu n) (d+(m+1))) (U : Set (Eu n))
    (vel : (x : Eu n) → Eu 4 →L[ℝ] normalSpace (I:=IM) P (e.symm x)) :
    let F := referenceGraph u b δ
    let cols := actualGraphColumns data P u b δ hi door v hv
    let st := realize (n:=n) data cols F r μ s up
    let incl := graphRegisteredResidual data P u b δ hu hb hi door v hv
    let initial := fun x => (initialRegisteredResidual (n:=n) F cols (e.symm x)).subtypeL.comp
      ((incl (e.symm x)).toContinuousLinearMap.comp (vel x))
    ∀ (doors : ∀ i≤m, ProjectionDoor (n:=n) (st i).F (st (i+1)).F),
      let L := fun x => realizedTerminalSplit data P u b δ hu hb hi door v hv weight unit r μ s up doors (e.symm x)
      (st (m+1)).InChart native e U →
      (∀ i, ContDiffOn ℝ ∞ (native.read (fun x => initial x (EuclideanSpace.basisFun (Fin 4) ℝ i))) U) →
      ContDiffOn ℝ ∞ (fun x => (terminalWeakReader (L x)).toContinuousLinearMap.comp (vel x)) U := by
  intro F cols st incl initial doors L chart paid
  apply (registered_carried_columns_contDiffOn (st (m+1)) native e U chart initial paid).congr
  intro x _
  have split := (realizedTerminalSplit_registeredWeak data P u b δ hu hb hi door v hv weight unit
    r μ s up doors (e.symm x)).1
  apply ContinuousLinearMap.ext
  intro t
  exact DFunLike.congr_fun split (vel x t)

/-- Choose the physical graph seed once, then use the full C51 price
of this seed to carry every actual reference-normal velocity family.
The material chart, widths and post-pulse state are shared
by all its columns. -/
theorem exists_registered_packet_frame_transport (data : Recipe M m k) (P u : M → Eu d)
    (b : M → Eu (m+1)) (δ : ℝ) (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u)
    (hb : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ b) (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) u x))
    (hP : ContMDiff IM 𝓘(ℝ,Eu d) ∞ P) (hiP : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu d) P x))
    (door : ProjectionDoor (n:=n) P u) (v : Fin k → M → Eu d)
    (hv : ∀ i x, data.weight i x ≠ 0 → v i x ∈ normalSpace (I:=IM) P x)
    (weight : ∀ i x, |data.weight i x| ≤ 1)
    (unit : ∀ i x, data.weight i x ≠ 0 → inner ℝ (v i x) (v i x) = 1)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin (d-n))) (x₀ : M) :
    let F := referenceGraph u b δ
    let cols := actualGraphColumns data P u b δ hi door v hv
    let S := fun x => normalSpace (I:=IM) P x
    let U := {x | ‖(S x).starProjection - (S x₀).starProjection‖ < 1}
    IsOpen U ∧ x₀ ∈ U ∧
    ∃ seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x,
      recipeInitialColumns names F seed cols.weak = cols ∧
      (∀ i, ContMDiffOn IM 𝓘(ℝ,Eu (d+(m+1))) ∞
        (fun x => (seed x (EuclideanSpace.basisFun (Fin q) ℝ i)).val) U) ∧
      ∀ (e : OpenPartialHomeomorph M (Eu n)), e ∈ IsManifold.maximalAtlas IM ∞ M →
      ∀ O : Set (Eu n), O ⊆ e.target → MapsTo e.symm O U →
      ∀ (r : Fin m → FiniteInstallationFamily.Scale) (μ : Fin m → ℝ) (s : FiniteInstallationFamily.Scale) (up : ℝ),
      let st := realize (n:=n) data cols F r μ s up
      ∀ (doors : ∀ i≤m, ProjectionDoor (n:=n) (st i).F (st (i+1)).F)
        (native : State (Eu n) (d+(m+1))), (st (m+1)).InChart native e O →
      (∀ i, ContDiffOn ℝ ∞ (native.read (fun x => (seed (e.symm x) (EuclideanSpace.basisFun (Fin q) ℝ i)).val)) O) →
      ∀ vel : (x : Eu n) → Eu 4 →L[ℝ] S (e.symm x),
      ContDiffOn ℝ ∞ (fun x => (S (e.symm x)).subtypeL.comp (vel x)) O →
      let L := fun x => realizedTerminalSplit data P u b δ hu hb hi door v hv weight unit r μ s up doors (e.symm x)
      ContDiffOn ℝ ∞ (fun x => (terminalWeakReader (L x)).toContinuousLinearMap.comp (vel x)) O := by
  intro F cols S U
  obtain ⟨op,at₀,frame,seed,same,hframe,hseed,fields⟩ := exists_registered_carried_graph_seed data P u b
    δ hu hb hi hP hiP door v hv weight unit names x₀
  refine ⟨op,at₀,seed,same,hseed,?_⟩
  intro e he O htarget mapped r μ s up st doors native chart paid vel raw L
  let valid := actualGraphColumns_valid data P u b δ hu hb hi door v hv weight unit
  let carr := realize_carries data cols F r μ s up valid doors (m+1)
  refine registered_weak_velocity_contDiffOn (fun x => S (e.symm x)) O
    (fun x => frame (e.symm x)) (fun x => terminalWeakReader (L x)) vel ?_ raw ?_
  · intro j
    exact contMDiffOn_iff_contDiffOn.mp ((hframe j).comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono htarget) mapped)
  · intro j
    let k := names.symm (.inr (.inr j))
    apply (paid k).congr
    intro x hx
    let ej := EuclideanSpace.basisFun (Fin (d-n)) ℝ j
    have after := fields (st (m+1)) carr (e.symm x) j
    have split := (realizedTerminalSplit_registeredWeak data P u b δ hu hb hi door v hv weight unit
      r μ s up doors (e.symm x)).1
    calc
      terminalWeakReader (L x) (frame (e.symm x) ej) =
          (st (m+1)).G (e.symm x) (graphRegisteredResidual data P u b δ hu hb hi door v hv (e.symm x)
            (frame (e.symm x) ej)).val := DFunLike.congr_fun split _
      _ = recipeCarriedAxes F seed (st (m+1)) carr (e.symm x) (EuclideanSpace.basisFun (Fin q) ℝ k) :=
        after.symm
      _ = native.read (fun z => (seed (e.symm z) (EuclideanSpace.basisFun (Fin q) ℝ k)).val) x :=
        congrArg (fun G : Eu (d+(m+1)) →L[ℝ] Eu (d+(m+1)) => G (seed (e.symm x) (EuclideanSpace.basisFun (Fin q) ℝ k)).val)
          (chart.operator_eq hx)

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_carried_columns_contDiffOn
#print axioms CriticalEmbedding.SignedPencils.P04.realized_graph_packet_columns_contDiffOn

#print axioms CriticalEmbedding.SignedPencils.P04.registered_weak_velocity_contDiffOn

#print axioms CriticalEmbedding.SignedPencils.P04.exists_registered_packet_frame_transport
