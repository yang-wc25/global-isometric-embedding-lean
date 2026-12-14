import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Feedback.BandAssembly

/-! Read the support of the replacement itself and pay its finite
multiplicity before the gain or the spectral directions are selected. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Manifold Convergence Endpoint
open scoped Classical ContDiff Manifold NNReal Topology

variable {n : ℕ}

def registeredClosedMultiplicity (n : ℕ) (charts : ℕ) : ℝ :=
  (charts:ℝ) * (2*(Real.sqrt (n:ℝ)+1)+5)^n

def registeredFineReplaceActive {M : Type*} [TopologicalSpace M] {d : ℕ}
    (A : Finset (Fin d)) (U V : Fin d → M → CriticalEmbedding.E (criticalDim n)) (x : M) :=
  A.filter fun i => x ∈ tsupport (U i) ∪ tsupport (V i)

section Supports

variable {L M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (R : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
  (source : Fin R.weight.count → L) (Z : Fin R.weight.count → Set (CriticalEmbedding.E n))

/-- Retain precisely the points of the source window whose inverse images
belong to one of the two positions of the selected slot. -/
def registeredActualPrimaryBody (i : Fin R.weight.count) : Set (CriticalEmbedding.E n) :=
  Z i ∩ (site.chart (source i)).symm ⁻¹'
    (tsupport (R.weight.realField i) ∪ tsupport (R.weight.imagField i))

theorem registered_actual_primary_body_image
    (placed : ∀ i, tsupport (R.weight.realField i) ∪ tsupport (R.weight.imagField i) ⊆
      (site.chart (source i)).symm '' Z i) (i : Fin R.weight.count) :
    (site.chart (source i)).symm '' registeredActualPrimaryBody site R source Z i =
      tsupport (R.weight.realField i) ∪ tsupport (R.weight.imagField i) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact hy.2
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := placed i hx
    exact ⟨y,⟨hy,hx⟩,rfl⟩

/-- Counting these closed images reads the very same active slots as
the simultaneous replacement table at the observation point. -/
theorem registered_actual_primary_active
    (placed : ∀ i, tsupport (R.weight.realField i) ∪ tsupport (R.weight.imagField i) ⊆
      (site.chart (source i)).symm '' Z i) (b : L) (z : CriticalEmbedding.E n) :
    activeIntegerPacketModes site.chart source (registeredActualPrimaryBody site R source Z) b z =
      registeredFineReplaceActive Finset.univ R.weight.realField R.weight.imagField
        ((site.chart b).symm z) := by
  apply Finset.ext
  intro i
  unfold activeIntegerPacketModes registeredFineReplaceActive
  rw [Finset.mem_filter,Finset.mem_filter,
    registered_actual_primary_body_image site R source Z placed i]

/-- The replacement keeps the sampled labels and the prepaid count rate and
loss. The closed bodies are formed from the two new fields. -/
def registeredActualPrimaryCover (named : R.label = sampledPrimaryLabel)
    (placed : ∀ i, tsupport (R.weight.realField i) ∪ tsupport (R.weight.imagField i) ⊆
      (site.chart (source i)).symm '' Z i)
    (rate loss : ℝ≥0)
    (counted : ∀ x : M,
      ((registeredFineReplaceActive Finset.univ R.weight.realField R.weight.imagField x).card : ℝ) ≤
        (rate:ℝ)*site.amplitude^(-(loss:ℝ))) :
    MixedPrimaryCover site R where
  source := source
  body := registeredActualPrimaryBody site R source Z
  primary := fun i => .inl i.val
  closed := by
    intro i
    rw [registered_actual_primary_body_image site R source Z placed i]
    exact (isClosed_tsupport _).union (isClosed_tsupport _)
  realBody := by
    intro i
    rw [registered_actual_primary_body_image site R source Z placed i]
    exact subset_union_left
  imagBody := by
    intro i
    rw [registered_actual_primary_body_image site R source Z placed i]
    exact subset_union_right
  label := by
    intro i
    rw [named]
    exact Or.inl rfl
  countRate := rate
  loss := loss
  count := by
    intro b z _
    rw [registered_actual_primary_active site R source Z placed b z]
    exact counted _

#print axioms registered_actual_primary_body_image
#print axioms registered_actual_primary_active
#print axioms registeredActualPrimaryCover

end Supports

section Count

variable {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
  (charts slots dim : ℕ) (power : {s : ℝ // 0 < s})

private theorem actual_primary_count_gap (hn : 0 < n) :
    0 < (((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power) : ℝ≥0) : ℝ) *
      (par.β+par.η) - (n:ℝ)*2*par.β := by
  have lower : (n:ℝ)*2 ≤ (((n:ℝ≥0)*2 +
      finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power) : ℝ≥0) : ℝ) := by
    have h : (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 +
        finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power) := le_add_of_nonneg_right (by positivity)
    exact_mod_cast h
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right lower (add_pos par.beta_pos par.eta_pos).le,
    mul_pos np par.eta_pos]

/-- The entry cap only uses the grid parameters and finite inventories.
It can be fixed before choosing the site, table, gain or amplitude. -/
def registeredActualPrimaryCap (hn : 0 < n) : {s : ℝ // 0 < s} :=
  let K := (slots:ℝ)*registeredClosedMultiplicity n charts*8
  let gap := (((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
    (fun _ => power) : ℝ≥0) : ℝ)*(par.β+par.η) - (n:ℝ)*2*par.β
  ⟨fixedSourceThreshold K gap 1,
    (fixedSourceThreshold_spec (show 0 ≤ K by unfold K registeredClosedMultiplicity; positivity)
      (actual_primary_count_gap par dim power hn) one_pos).1⟩

/-- Pay the angular multiplicity out of the gap between the spatial
exponent and the calibrated exponent. The count rate may vanish. -/
theorem registered_actual_primary_absorb (hn : 0 < n) (rate : ℝ≥0) {h : ℝ} (hp : 0 < h)
    (entered : h ≤ (registeredActualPrimaryCap par charts slots dim power hn : ℝ)) :
    (slots:ℝ)*(registeredClosedMultiplicity n charts*8*(rate:ℝ)*h^(-((n:ℝ)*2*par.β))) ≤
      (rate:ℝ)*h^(-((((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
        (fun _ => power) : ℝ≥0) : ℝ)*(par.β+par.η))) := by
  let K := (slots:ℝ)*registeredClosedMultiplicity n charts*8
  let target := (((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
    (fun _ => power) : ℝ≥0) : ℝ)*(par.β+par.η)
  let gap := target - (n:ℝ)*2*par.β
  have nn : 0 ≤ K := by unfold K registeredClosedMultiplicity; positivity
  have gp : 0 < gap := actual_primary_count_gap par dim power hn
  have buy := fixedSourceThreshold_spec nn gp one_pos
  have small : K*h^gap ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      buy.2.2 h 1 hp entered one_pos le_rfl 1 le_rfl K nn le_rfl
  calc
    _ = K*h^(-((n:ℝ)*2*par.β))*(rate:ℝ) := by unfold K; ring
    _ = (K*h^gap)*h^(-target)*(rate:ℝ) := by
      rw [mul_assoc K (h^gap),← Real.rpow_add hp,
        show gap + -target = -((n:ℝ)*2*par.β) by unfold gap; ring]
    _ ≤ h^(-target)*(rate:ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) small) rate.property
    _ = _ := mul_comm _ _

#print axioms registeredActualPrimaryCap
#print axioms registered_actual_primary_absorb

end Count
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
