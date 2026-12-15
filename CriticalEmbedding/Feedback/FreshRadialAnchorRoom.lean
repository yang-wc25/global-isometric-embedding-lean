import CriticalEmbedding.Feedback.FreshRadialAnchorColumns

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ
open Metric

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
variable {σ : ℝ} (N : NormalMeanChart S k F e σ) {o : CriticalEmbedding.E n}
variable (c : KernelAtlasChart N.row (N.row o).ker o)
variable (basis : Module.Basis κ ℝ (N.row o).ker)
open OrdinaryRecursionMaterial
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Carrier" => (κ → Fin n → ℂ)
local notation "Args" => ((κ → S) × StrongDual ℝ X)
open scoped Matrix.Norms.Elementwise MatrixOrder
local notation "Idx" => Fin n
local notation "HN" => Matrix (Fin n) (Fin n) ℂ
local notation "Wide" => (Fin n → Matrix κ (Fin n) ℂ)
local notation "Cases" => ((κ → S) × StrongDual ℝ X × (X →L[ℝ] S →L[ℝ] S) ×
  (X →L[ℝ] X) × (Fin n → Fin n → ℝ))
local notation "e₀" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "dual₀" => InnerProductSpace.toDual ℝ X


local notation "Block" => ((Fin n → Fin n → ℂ) × (Fin n → Fin 2 → ℂ))
local notation "Fees" => (Fin n → κ → ℂ)
local notation "Lens" => (Fin 2 → κ → ℂ)
local notation "Space₀" => (Block × Cases × Fees × Lens × (Fin n → ℂ))

def freshRadial_room (mat : Set Block) (phys : Set Cases) (sec : Set Fees)
    (left : Set Lens) (right : Set (Fin n → ℂ)) : Set Space₀ :=
  mat ×ˢ phys ×ˢ sec ×ˢ left ×ˢ right

namespace FreshRoom
def hessian (u : Space₀) : HN := fun i l => u.1.1 i l
def projection (u : Space₀) : Matrix Idx (Fin 2) ℂ := fun i l => u.1.2 i l
def carrier (j : S ≃ₗ[ℝ] SymmetricSquare X) (u : Space₀) : Wide :=
  (freshRadial_columns j u.2.1).1
def direction (j : S ≃ₗ[ℝ] SymmetricSquare X) (u : Space₀) : Wide :=
  (freshRadial_columns j u.2.1).2
def selector (u : Space₀) : Matrix (Fin n) κ ℂ := fun i a => u.2.2.1 i a
def left (u : Space₀) : Matrix (Fin 2) κ ℂ := fun i a => u.2.2.2.1 i a
def right (u : Space₀) : Fin n → ℂ := u.2.2.2.2

theorem control (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (mat : Set Block) (phys : Set Cases) (sec : Set Fees)
    (lhs : Set Lens) (rhs : Set (Fin n → ℂ))
    (cm : IsCompact mat) (cp : IsCompact phys) (cs : IsCompact sec)
    (cl : IsCompact lhs) (cr : IsCompact rhs) :
    let R := freshRadial_room mat phys sec lhs rhs
    IsCompact R ∧
    (∀ i t, ContDiffOn ℝ ∞ (fun x => hessian x i t) R) ∧
    (∀ i a t, ContDiffOn ℝ ∞ (fun x => carrier j x i a t) R) ∧
    (∀ i a t, ContDiffOn ℝ ∞ (fun x => direction j x i a t) R) ∧
    (∀ i a, ContDiffOn ℝ ∞ (fun x => selector x i a) R) ∧
    (∀ i a, ContDiffOn ℝ ∞ (fun x => left x i a) R) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun x => right x i) R) ∧
    (∀ i a, ContDiffOn ℝ ∞ (fun x => projection x i a) R) := by
  intro R
  have smooth : ContDiff ℝ ∞ (fun x : Space₀ => x.2.1) := contDiff_fst.comp contDiff_snd
  obtain ⟨principal,drift⟩ := freshRadial_columns_smooth (κ:=κ) j
  refine ⟨cm.prod (cp.prod (cs.prod (cl.prod cr))),?_,?_,?_,?_,?_,?_,?_⟩
  · intro i t
    change ContDiffOn ℝ ∞ (fun x : Space₀ => x.1.1 i t) R
    fun_prop
  · exact fun i a t => ((principal i a t).comp smooth).contDiffOn
  · exact fun i a t => ((drift i a t).comp smooth).contDiffOn
  · intro i a
    change ContDiffOn ℝ ∞ (fun x : Space₀ => x.2.2.1 i a) R
    fun_prop
  · intro i a
    change ContDiffOn ℝ ∞ (fun x : Space₀ => x.2.2.2.1 i a) R
    fun_prop
  · intro i
    change ContDiffOn ℝ ∞ (fun x : Space₀ => x.2.2.2.2 i) R
    fun_prop
  · intro i a
    change ContDiffOn ℝ ∞ (fun x : Space₀ => x.1.2 i a) R
    fun_prop

/-- The three charged arrays are on the same original physical sample. -/
theorem live (T : OrdinaryRecursionMaterial N c Z) (sub : c.domain ⊆ N.domain)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
    (cols : Matrix Idx τ ℂ) (p : Z) (hd : p ∈ T.domain)
    (mat : Set Block) (phys : Set Cases) (sec : Set Fees)
    (lhs : Set Lens) (rhs : Set (Fin n → ℂ)) :
    let z := T.center p
    let W := T.coframe p hd
    let A := nativeRoot (T.hessian p)
    let st := (T.arrays basis p).inCoframe W A
    let U := T.projected basis p
    let data : Cases := (fun a => c.inclusion z (basis a),T.frequency p,
      fderiv ℝ (graphMaterialProjection N) z,W.symm.toContinuousLinearMap,fun i l => A i l)
    (fun i l => whitenedHessian (T.hessian p) i l,fun i l => U i l) ∈ mat →
    data ∈ phys → (fun i a => sectionAt T basis probe cols p i a) ∈ sec →
    (fun i a => T.left basis p i a) ∈ lhs → nativeRightColumn (T.rightMark p) ∈ rhs →
    (twoColumnGram U).PosDef ∧
    (∃ x ∈ freshRadial_room mat phys sec lhs rhs,
      whitenedHessian (T.hessian p) = hessian x ∧
      spatialEntries st.carrier (W z) = carrier N.stress x ∧
      (fun i => st.direction i (W z)) = direction N.stress x ∧
      sectionAt T basis probe cols p = selector x ∧
      T.left basis p = left x ∧ nativeRightColumn (T.rightMark p) = right x ∧ U = projection x) := by
  intro z W A st U data hm hp hr hl hb
  let x : Space₀ := ((fun i l => whitenedHessian (T.hessian p) i l,fun i l => U i l),
    data,(fun i a => sectionAt T basis probe cols p i a),(fun i a => T.left basis p i a),
    nativeRightColumn (T.rightMark p))
  have actual := nativeGraph_projected_pair N c basis sub z (T.center_inside hd)
    (T.frequency p) (T.rightMark p) (T.leftMark p) (T.hessian p) (T.sample p hd)
  obtain ⟨d₁,d₂⟩ := freshRadial_columns_physical N c basis T sub p hd
  exact ⟨actual.2.1,x,⟨hm,hp,hr,hl,hb⟩,rfl,d₁,d₂,rfl,rfl,rfl,rfl⟩

theorem boxes (mat : Set Block) (sec : Set Fees) (C : ℝ)
    (cm : IsCompact mat) (cs : IsCompact sec) :
    let phys := closedBall (0:Cases) C
    let lhs := closedBall (0:Lens) C
    let rhs := closedBall (0:Fin n → ℂ) C
    IsCompact (freshRadial_room mat phys sec lhs rhs) := by
  letI := FiniteDimensional.proper ℝ Cases
  exact cm.prod ((isCompact_closedBall _ _).prod
    (cs.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))

end FreshRoom
#print axioms FreshRoom.control
#print axioms FreshRoom.live
#print axioms FreshRoom.boxes
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
