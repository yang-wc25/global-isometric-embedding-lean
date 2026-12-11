import CriticalEmbedding.SignedPencils.P04.RegisteredWeakPacketRows

/-! # Actual weak packet rows in a local smooth complete graph frame

The complete frame is obtained on the original reference normal chart.
It serves every later terminal packet on that chart, so the same
frame reads all raw variations and both output blocks.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Manifold Module Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FiniteInstallationFamily CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Endpoint CriticalEmbedding.Incidence
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.SignedPencils.P03
open scoped Classical InnerProductSpace ContDiff BigOperators

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M : Type*} {n d m k q : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

theorem exists_registered_vector_residual_frame {Reg Ord Res Mode Ax Site Donor Copy : Type*}
    [Fintype Reg] [Fintype Donor] [Fintype Copy] {s t : ℕ} (data : Recipe M m k) (P u : M → Eu d)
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
    ∃ frame : ∀ x, Eu (d-n) ≃ₗᵢ[ℝ] S x,
    ∃ seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x,
      recipeInitialColumns names F seed cols.weak = cols ∧
      (∀ j, ContMDiffOn IM 𝓘(ℝ,Eu d) ∞
        (fun x => (frame x (EuclideanSpace.basisFun (Fin (d-n)) ℝ j)).val) U) ∧
      (∀ i, ContMDiffOn IM 𝓘(ℝ,Eu (d+(m+1))) ∞
        (fun x => (seed x (EuclideanSpace.basisFun (Fin q) ℝ i)).val) U) ∧
      ∀ (r : Fin m → FiniteInstallationFamily.Scale) (μ : Fin m → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ),
        let st := realize (n:=n) data cols F r μ rp up
        ∀ (doors : ∀ i≤m, ProjectionDoor (n:=n) (st i).F (st (i+1)).F)
          (inv : Eu n → M) (T : TerminalFourierData Reg Res Mode (Eu n) (fun z => S (inv z)))
          (four : FourPartData Ord Res Ax Mode Site (Eu n)) (recv : Ax → Fin (m+1)) (pay : Donor → Fin m)
          (phase strength : Fin (m+1) → Eu n → ℝ) (initial : Window Reg (Label four) Donor Copy n (d+(m+1)) (d+(m+1))),
          let valid := actualGraphColumns_valid data P u b δ hu hb hi door v hv weight unit
          let carries := realize_carries data cols F r μ rp up valid doors (m+1)
          let L := fun z => realizedTerminalSplit data P u b δ hu hb hi door v hv weight unit r μ rp up doors (inv z)
          let w := carriedTerminalWindow T four L recv pay phase strength ((st (m+1)).F ∘ inv) initial
          let axes := fun y => recipeCarriedAxes F seed (st (m+1)) carries (inv (w.point y))
          ∀ (order : Fin (verticalSlotCount n) ≃ Fin (m+1)) (χ : Fin m → M → ℝ) (accel : M → Eu (d+(m+1))),
          let f := recipeTerminalFrame names data χ inv w.point axes accel
          ∀ (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (primal : Basis (Fin n) ℝ (Eu n))
            (H : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ)
            (y : Eu n) (h : Fin ((n+1).choose 2)),
          let A := registeredNamedGroupData names order w f rows slots primal H first y
          let x := w.point y
          let coeff := fun (l : ↥four.residual) => materialSquareRow ((terminalCovectorBasis primal).equivFun
            (fderiv ℝ (T.read (T.residualRow l)) x)) h
          A.residual (Pi.single h 1) = (EuclideanSpace.equiv (Fin (d-n)) ℝ).symm
            (fun i => ∑ l : ↥four.residual, ∑ a : Fin 2,
              ((frame (inv x)).symm (registeredWeakFourierMode T four w y l a)) i * coeff l) := by
  intro F cols S U
  obtain ⟨op,inside,frame,seed,same,hs,ht,carry⟩ :=
    exists_registered_carried_graph_seed data P u b δ hu hb hi hP hiP door v hv weight unit names x₀
  refine ⟨op,inside,frame,seed,same,hs,ht,?_⟩
  intro r μ rp up st doors inv T four recv pay phase strength initial valid carries L w axes order χ accel
    f rows slots primal H first y h A x coeff
  have included := (realizedTerminalSplit_registeredWeak data P u b δ hu hb hi door v hv weight unit
    r μ rp up doors (inv x)).1
  refine registered_carried_weak_vector names order data χ inv axes accel T four L recv w rfl
    (fun z => frame (inv z)) y ?_ rows slots primal H first h
  intro i
  rw [show terminalWeakReader (L (w.point y)) = _ from included]
  exact carry (st (m+1)) carries (inv x) i

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_registered_vector_residual_frame
