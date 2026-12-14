import CriticalEmbedding.Feedback.CentredSheetPrice

/-! Keep the site label, original integer index and atom number
through the finite sum. Zero masses are allowed and do not merge
different labelled sites. -/

noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped BigOperators ContDiff Topology Classical NNReal
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing CriticalEmbedding.Feedback Installation
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000
local notation "Pos" => {s : ℝ // 0 < s}


structure PhysicalStencil {Θ : Type*} [MeasurableSpace Θ] (law : Measure Θ) (n : ℕ) (r : Pos) where
  cut : E n → ℝ
  compact : HasCompactSupport cut
  V : Type*
  [norm : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  test : Θ → V
  count : ℕ
  rule : ∀ i : ↥(physicalLatticeSites (tsupport cut) compact r), PositiveMomentRule law test count

attribute [instance] PhysicalStencil.norm PhysicalStencil.inner PhysicalStencil.finite

namespace PhysicalStencil
variable {Θ I : Type*} [MeasurableSpace Θ] {law : Measure Θ} {n : ℕ} {r : {s : ℝ // 0 < s}}
  (A : PhysicalStencil law n r)

abbrev Sites := ↥(physicalLatticeSites (tsupport A.cut) A.compact r)
abbrev Points := A.Sites × Fin A.count

def centre (p : A.Points) : E n := physicalLatticeSite (r:ℝ) p.1.val
def angle (p : A.Points) : Θ := (A.rule p.1).node p.2
def weight (p : A.Points) : ℝ := (A.rule p.1).weight p.2

theorem centre_mem (p : A.Points) : A.centre p ∈ tsupport A.cut :=
  (mem_physicalLatticeSites _ A.compact r p.1.val).mp p.1.property

theorem weight_mem (p : A.Points) : A.weight p ∈ Ioc (0:ℝ) 1 := by
  let q := A.rule p.1
  exact ⟨q.positive _,(Finset.single_le_sum (s:=Finset.univ) (f:=q.weight)
    (fun j _ => (q.positive j).le) (Finset.mem_univ p.2)).trans_eq q.total⟩

#print axioms centre_mem
#print axioms weight_mem

variable (family : I → PhysicalStencil law n r)

abbrev Labels := Σ i, (family i).Points

def index (p : Labels family) : I × ℕ × (Fin n → ℤ) :=
  (p.1,p.2.2.val,p.2.1.val)

theorem index_injective : Injective (index family) := by
  rintro ⟨i,x,j⟩ ⟨i',x',j'⟩ eq
  have ep : i = i' := congrArg Prod.fst eq
  subst i'
  have ex : x = x' := Subtype.ext (congrArg (fun s => s.2.2) eq)
  have ej : j = j' := Fin.ext (congrArg (fun s => s.2.1) eq)
  rw [ex,ej]

#print axioms index_injective

theorem sum_labels [Fintype I] {B : Type*} [AddCommMonoid B] (f : Labels family → B) :
    (∑ p : Labels family, f p) = ∑ i, ∑ j : (family i).Sites,
      ∑ l, f ⟨i,j,l⟩ := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun i _ => Fintype.sum_prod_type _)

#print axioms sum_labels

end PhysicalStencil
end CriticalEmbedding.Endpoint
