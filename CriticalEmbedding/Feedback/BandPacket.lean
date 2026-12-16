import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! Superposition of finitely many complete physical bands. Each
correction has its own labels, centre count and angular choices. Only
the energy on its own slots is scaled. -/

noncomputable section
open Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

private local instance finiteBandMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

structure PhysicalBand (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] where
  count : ℕ
  primary : GlobalSamplingPrimary (Fin count) n M
  wavelength : Fin count → ℝ
  normals : ℕ
  field : Fin normals → QuarticMeanField n M

namespace PhysicalBand

variable {I : Type*} [Fintype I] (family : I → PhysicalBand n M) (s : I → ℝ)

abbrev Label := Σ i : I, Fin (family i).count

def read : Fin (Fintype.card (Label family)) ≃ Label family :=
  (Fintype.equivFin (Label family)).symm

def raw : GlobalSamplingPrimary (Fin (Fintype.card (Label family))) n M where
  realPosition i := (family (read family i).1).primary.realPosition (read family i).2
  imagPosition i := (family (read family i).1).primary.imagPosition (read family i).2
  realSmooth _ := (family _).primary.realSmooth _
  imagSmooth _ := (family _).primary.imagSmooth _

def mass (i : Fin (Fintype.card (Label family))) : ℝ := s (read family i).1

def wave (i : Fin (Fintype.card (Label family))) : ℝ := (family (read family i).1).wavelength (read family i).2

def total : Weight :=
  let cells := fixedLabelCells (Fintype.card (Label family))
  ⟨cells.weightField (primaryAtomicLaw (mass family s)) id (raw family) (wave family), sampledPrimaryLabel⟩

theorem positions (positive : ∀ i, 0 ≤ s i) :
    (fixedLabelCells (Fintype.card (Label family))).positions
      (primaryAtomicLaw (mass family s)) id (raw family) = (raw family).reweight (mass family s) := by
  have weights : (fixedLabelCells (Fintype.card (Label family))).weight
      (primaryAtomicLaw (mass family s)) = mass family s :=
    funext (primaryAtomicLaw_cell_weight _ (fun i => positive _))
  unfold MeanSamplingCells.positions
  rw [weights]
  rfl

/-- The total positive field uses the original address at each clock.
Enumerating its modes does not draw, merge, or change any occupied slot. -/
def totalAddress (Stations : I→Type*) (slot : ∀i,Fin (family i).count≃Stations i) :
    Fin (total family s).weight.count ≃ (Σ i,Stations i) :=
  (read family).trans (Equiv.sigmaCongrRight slot)

theorem total_uses_original_addresses (positive : ∀i,0≤s i)
    (Stations : I→Type*) (slot : ∀i,Fin (family i).count≃Stations i)
    (clock : I→ℝ) (clockEq : ∀i j,(family i).wavelength j=clock i)
    (body : (Σi,Stations i)→Set M)
    (realSupport : ∀i j,tsupport ((family i).primary.realPosition j)⊆body ⟨i,slot i j⟩)
    (imagSupport : ∀i j,tsupport ((family i).primary.imagPosition j)⊆body ⟨i,slot i j⟩) :
    let U:=total family s
    let addr:=totalAddress family s Stations slot
    ∀a:Fin U.weight.count,
      U.label a=sampledPrimaryLabel a ∧
      U.weight.wavelength a=clock (addr a).1 ∧
      tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a)⊆body (addr a) := by
  intro U addr a
  let p:=read family a
  have sameReal (x:M) : U.weight.realField a x=
      Real.sqrt (s p.1) • (family p.1).primary.realPosition p.2 x := by
    change ((fixedLabelCells (Fintype.card (Label family))).positions
      (primaryAtomicLaw (mass family s)) id (raw family)).realPosition a x=_
    rw [positions family s positive]
    rfl
  have sameImag (x:M) : U.weight.imagField a x=
      Real.sqrt (s p.1) • (family p.1).primary.imagPosition p.2 x := by
    change ((fixedLabelCells (Fintype.card (Label family))).positions
      (primaryAtomicLaw (mass family s)) id (raw family)).imagPosition a x=_
    rw [positions family s positive]
    rfl
  have supported {f g : M→Y} (same : ∀x,f x=Real.sqrt (s p.1) • g x) :
      tsupport f⊆tsupport g := by
    apply closure_mono
    intro x hx
    change f x≠0 at hx
    change g x≠0
    intro zero
    exact hx ((same x).trans (by rw [zero,smul_zero]))
  refine ⟨rfl,clockEq p.1 p.2,union_subset ?_ ?_⟩
  · exact (supported sameReal).trans (realSupport p.1 p.2)
  · exact (supported sameImag).trans (imagSupport p.1 p.2)

#print axioms total_uses_original_addresses

/-- Put the original per-clock closed bodies on the actual total positive
field. The active count is a sum over the same addresses, so the common
power of the amplitude is unchanged, and there is no extra room choice. -/
theorem total_cover_of_original_bodies {idx:Type*} [Fintype idx]
    (site:MixedPhysicalSite Key idx n M) (positive:∀i,0≤s i)
    (clock:I→ℝ) (clockEq:∀i j,(family i).wavelength j=clock i)
    (owner:∀i,Fin (family i).count→idx) (body:∀i,Fin (family i).count→Set X)
    (closed:∀i j,IsClosed ((site.chart (owner i j)).symm '' body i j))
    (inside:∀i j,(site.chart (owner i j)).symm '' body i j⊆site.window (owner i j))
    (realSupport:∀i j,tsupport ((family i).primary.realPosition j)⊆
      (site.chart (owner i j)).symm '' body i j)
    (imagSupport:∀i j,tsupport ((family i).primary.imagPosition j)⊆
      (site.chart (owner i j)).symm '' body i j)
    (rate:I→ℝ≥0) (loss:ℝ≥0)
    (paid:∀i o z,z∈site.obs o→
      ((activeIntegerPacketModes site.chart (owner i) (body i) o z).card:ℝ)≤
        (rate i:ℝ)*site.amplitude^(-(loss:ℝ))) :
    let U:=total family s
    ∃cover:MixedPrimaryCover site U,
      (∀a:Fin U.weight.count,let b:=read family a
        cover.primary a=Sum.inl a.val ∧ cover.source a=owner b.1 b.2 ∧
        cover.body a=body b.1 b.2 ∧
        (site.chart (cover.source a)).symm '' cover.body a⊆site.window (cover.source a) ∧
        U.weight.wavelength a=clock b.1) ∧
      cover.countRate=∑i,rate i ∧ cover.loss=loss := by
  classical
  intro U
  let own (a:Fin U.weight.count):=owner (read family a).1 (read family a).2
  let chosenBody (a:Fin U.weight.count):=body (read family a).1 (read family a).2
  let carrier (b:Label family):=(site.chart (owner b.1 b.2)).symm '' body b.1 b.2
  have fields := total_uses_original_addresses family s positive
    (fun i↦Fin (family i).count) (fun i↦Equiv.refl (Fin (family i).count))
    clock clockEq carrier realSupport imagSupport
  have count (o:idx) (z:X) (hz:z∈site.obs o) :
      ((activeIntegerPacketModes site.chart own chosenBody o z).card:ℝ)≤
        ((∑i,rate i:ℝ≥0):ℝ)*site.amplitude^(-(loss:ℝ)) := by
    have enumerated :
        ((activeIntegerPacketModes site.chart own chosenBody o z).card:ℝ)=
        ∑i,((activeIntegerPacketModes site.chart (owner i) (body i) o z).card:ℝ) := by
      let hit (b:Label family):Prop:=(site.chart o).symm z∈carrier b
      change ((Finset.univ.filter (fun a:Fin U.weight.count↦hit (read family a))).card:ℝ)=_
      calc
        _ = ∑ a:Fin U.weight.count,if hit (read family a) then (1:ℝ) else 0 := by
          rw [←Finset.sum_filter]
          simp
        _ = ∑ b:Label family,if hit b then (1:ℝ) else 0 :=
          (read family).sum_comp (fun b↦if hit b then (1:ℝ) else 0)
        _ = _ := by
          rw [Fintype.sum_sigma]
          apply Finset.sum_congr rfl
          intro i _
          change (∑ j:Fin (family i).count,if hit ⟨i,j⟩ then (1:ℝ) else 0)=
            ((Finset.univ.filter (fun j:Fin (family i).count↦hit ⟨i,j⟩)).card:ℝ)
          rw [←Finset.sum_filter]
          simp
    rw [enumerated,NNReal.coe_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _↦paid i o z hz
  let cover:MixedPrimaryCover site U :=
    { source:=own, body:=chosenBody, primary:=fun a↦Sum.inl a.val
      closed:=fun a↦closed (read family a).1 (read family a).2
      realBody:=fun a↦(subset_union_left.trans (fields a).2.2)
      imagBody:=fun a↦(subset_union_right.trans (fields a).2.2)
      label:=fun _↦Or.inl rfl
      countRate:=∑ i,rate i, loss:=loss, count:=count }
  exact ⟨cover,fun a↦⟨rfl,rfl,rfl,inside (read family a).1 (read family a).2,(fields a).2.1⟩,rfl,rfl⟩

#print axioms total_cover_of_original_bodies

def energy (b : PhysicalBand n M) (e : OpenPartialHomeomorph M X) (z u v : X) : ℝ :=
  ∑ l, b.primary.chartMean e l z u v

theorem diagonal (positive : ∀ i, 0 ≤ s i) (φ : Key → X → ℝ) (tune : Key → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    let A := total family s
    A.observedGram A φ tune e z u v = ∑ i, s i * (family i).energy e z u v := by
  intro A
  let term := fun p : Label family =>
    s p.1 * (family p.1).primary.chartMean e p.2 z u v
  have exactMean := sampled_registered_zero_coefficient
    (fixedLabelCells (Fintype.card (Label family))) (primaryAtomicLaw (mass family s))
    id (raw family) (wave family) φ tune e z u v
  dsimp only at exactMean
  rw [positions family s positive] at exactMean
  calc
    _ = ∑ i, ((raw family).reweight (mass family s)).chartMean e i z u v := exactMean
    _ = ∑ i, term (read family i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun T : ChartForm X => T u v)
        ((raw family).chartMean_reweight (mass family s) (fun _ => positive _) e i z)
    _ = ∑ p : Label family, term p := (read family).sum_comp term
    _ = _ := by
      unfold Label
      rw [Fintype.sum_sigma]
      simp only [term,energy,Finset.mul_sum]

#print axioms positions
#print axioms diagonal

abbrev NormalIndex := Σ i : I, Fin (family i).normals

def normalIndex : Fin (Fintype.card (NormalIndex family)) ≃ NormalIndex family :=
  (Fintype.equivFin (NormalIndex family)).symm

def means (l : Fin (Fintype.card (NormalIndex family))) : QuarticMeanField n M :=
  let p := normalIndex family l
  let P := (family p.1).field p.2
  ⟨s p.1 • P.field,contMDiff_const_rescale _ P.smooth _⟩

def strain (b : PhysicalBand n M) (F : M → Y) (σ : ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) : ℝ :=
  quarticPacketComponent e u v (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ b.field).field) z

theorem normal_sum (F : M → Y) (σ : ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    quarticPacketComponent e u v (linearStrain (I:=IM) σ F
      (finiteNormalMean Finset.univ (means family s)).field) z =
        ∑ i, s i * (family i).strain F σ e z u v := by
  let term := fun p : NormalIndex family => s p.1 * quarticPacketComponent e u v
    (linearStrain (I:=IM) σ F ((family p.1).field p.2).field) z
  have linear {A : Type} [Fintype A] (P : A → QuarticMeanField n M) :
      quarticPacketComponent e u v (linearStrain (I:=IM) σ F
        (finiteNormalMean Finset.univ P).field) z =
      ∑ i, quarticPacketComponent e u v (linearStrain (I:=IM) σ F (P i).field) z :=
    (finite_normal_mean_strain Finset.univ P F σ).2 (e.symm z)
      (inverseChartTangent e z u) (inverseChartTangent e z v)
  rw [linear]
  calc
    _ = ∑ l, term (normalIndex family l) := by
      apply Finset.sum_congr rfl
      intro l _
      let p := normalIndex family l
      exact primary_strain_smul F _ ((family p.1).field p.2).smooth σ (s p.1) e u v z
    _ = ∑ p : NormalIndex family, term p := (normalIndex family).sum_comp term
    _ = _ := by
      unfold NormalIndex
      rw [Fintype.sum_sigma]
      simp only [term,strain,linear,Finset.mul_sum]

#print axioms normal_sum

end PhysicalBand
end CriticalEmbedding.Feedback
