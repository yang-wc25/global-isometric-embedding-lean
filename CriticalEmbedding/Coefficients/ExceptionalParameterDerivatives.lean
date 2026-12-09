import CriticalEmbedding.Coefficients.FixedSlowCompression
import CriticalEmbedding.Coefficients.MovedTwoMarkRank

/-! Actual parameter derivatives for the scalar incidence, its two-mark
product and its angular derivative. The same finite parameter supplies
all three terms when the moving frame or left vector is differentiated. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Frm" => (Fin (2*n-1) → ℝ)
local notation "Par" => NormalCoefficientParameters n
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Nrm" => normalSpace (I := Iₘ) f

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (x : M) {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] NormalCoefficientParameters n) (A : Matrix (OldLine n) (Fin (n/20)) ℤ)

def dualEntries (k : ℕ) : Module.Dual ℝ (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
  ((Pi.basisFun ℝ (Fin k)).constr ℝ).symm

theorem dualEntries_apply (k : ℕ) (l : Module.Dual ℝ (Fin k → ℝ)) (i : Fin k) :
    dualEntries k l i=l (Pi.single i 1) := by
  simp only [dualEntries,Module.Basis.constr_symm_apply,Pi.basisFun_apply]

def fixedMarkProfile (a : Par) (row : OldLine n → Module.Dual ℝ Frm) (l : Nrm x) (r : OldLine n → FourEnergy) : Frm :=
  dualEntries _ (scalarIncidenceVariation row l r (fun i => seed.parameterNormal x (a i)))

theorem fixedMarkProfile_ray (a u : Par) (row : OldLine n → Module.Dual ℝ Frm) (l : Nrm x) (r : OldLine n → FourEnergy) :
    HasDerivAt (fun t : ℝ => fixedMarkProfile seed x (a+t•u) row l r)
      (dualEntries _ (seed.movedReading a x row l r u)) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have same (t : ℝ) : fixedMarkProfile seed x (a+t•u) row l r i =
      ∑ j, row j (Pi.single i 1) * inner ℝ l.val (seed.deformed (a+t•u) j x (r j)) := by
    rw [fixedMarkProfile,dualEntries_apply,scalarIncidenceVariation_apply] <;> rfl
  have reading := seed.movedReading_hasDerivAt a u x row l r (Pi.single i 1)
  rw [dualEntries_apply]
  with_unfolding_all
    exact reading.congr_of_eventuallyEq (Filter.Eventually.of_forall same)

def mixedMarkProfile (a : Par) (row dr : OldLine n → Module.Dual ℝ Frm)
    (l dl : Nrm x) (ζ : Fin (n/20) → Real.Angle) («ω» : Ang) : Frm :=
  fixedMarkProfile seed x a dr l (integerEnergyValue A ζ) +
    fixedMarkProfile seed x a row dl (integerEnergyValue A ζ) +
    fixedMarkProfile seed x a row l (integerEnergyVelocity A ζ «ω»)

theorem mixedMarkProfile_ray (a u : Par) (row dr : OldLine n → Module.Dual ℝ Frm)
    (l dl : Nrm x) (ζ : Fin (n/20) → Real.Angle) («ω» : Ang) :
    HasDerivAt (fun t : ℝ => mixedMarkProfile seed x A (a+t•u) row dr l dl ζ «ω»)
      (dualEntries _ (seed.movedMixed a x row dr l dl A ζ «ω» u)) 0 := by
  have h₀ := fixedMarkProfile_ray seed x a u dr l (integerEnergyValue A ζ)
  have h₁ := fixedMarkProfile_ray seed x a u row dl (integerEnergyValue A ζ)
  have h₂ := fixedMarkProfile_ray seed x a u row l (integerEnergyVelocity A ζ «ω»)
  apply hasDerivAt_pi.mpr
  intro i
  have d₀ := hasDerivAt_pi.mp h₀ i
  have d₁ := hasDerivAt_pi.mp h₁ i
  have d₂ := hasDerivAt_pi.mp h₂ i
  simp only [mixedMarkProfile,UnitReferenceSeed.movedMixed,LinearMap.add_apply,map_add,Pi.add_apply]
  with_unfolding_all
    exact (d₀.add d₁).add d₂

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- The range of the actual affine parameter derivative contains the joint
range of the two coefficient variations, including for a family of moving
test maps depending on the other source variables. -/
theorem affine_joint_profile_rank (s : (Fin k → ℝ) × B)
    (eqn : (Fin k → ℝ) × B → Frm × Frm) (hd : DifferentiableAt ℝ eqn s)
    (L : Par →ₗ[ℝ] (Module.Dual ℝ Frm × Module.Dual ℝ Frm))
    (ray : ∀ u : Par,HasDerivAt (fun t : ℝ => eqn (s.1+t•coord.symm u,s.2))
      (dualEntries _ (L u).1,dualEntries _ (L u).2) 0) :
    Module.finrank ℝ L.range ≤ Module.finrank ℝ (fderiv ℝ eqn s).toLinearMap.range := by
  let e := (dualEntries (2*n-1)).prodCongr (dualEntries (2*n-1))
  have incl : L.range.map e.toLinearMap ≤ (fderiv ℝ eqn s).toLinearMap.range := by
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    let v : (Fin k → ℝ) × B := (coord.symm u,0)
    have hr : HasDerivAt (fun t : ℝ => s+t•v) v 0 := by
      rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
      refine (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun t => ?_
      change (0 : (Fin k → ℝ) × B) = (s+t•v) - (s+(0:ℝ)•v) - (t-0)•v
      simp
    have hbase : HasFDerivAt eqn (fderiv ℝ eqn s) (s+(0:ℝ)•v) := by simpa only [zero_smul,add_zero] using hd.hasFDerivAt
    have hs : (fun t : ℝ => eqn (s+t•v))=(fun t => eqn (s.1+t•coord.symm u,s.2)) := by
      funext t
      congr 1
      exact Prod.ext rfl (by change s.2+t•(0:B)=s.2; rw [smul_zero,add_zero])
    refine ⟨v,?_⟩
    apply (hbase.comp_hasDerivAt 0 hr).unique
    change HasDerivAt (fun t : ℝ => eqn (s+t•v)) (dualEntries _ (L u).1,dualEntries _ (L u).2) 0
    rw [hs]
    exact ray u
  have eq := (L.range.equivMapOfInjective e.toLinearMap e.injective).finrank_eq
  exact eq.trans_le (Submodule.finrank_mono incl)

/-- A fixed angular lift and arbitrary smooth charts in the remaining variables
leave the affine direction unchanged. -/
theorem affine_profile_ray (p : Fin k → ℝ) (off : Par) (u : Par)
    (row : OldLine n → Module.Dual ℝ Frm) (l : Nrm x) (r : OldLine n → FourEnergy) :
    HasDerivAt (fun t : ℝ => fixedMarkProfile seed x (coord (p+t•coord.symm u)+off) row l r)
      (dualEntries _ (seed.movedReading (coord p+off) x row l r u)) 0 := by
  have eq (t : ℝ) : coord (p+t•coord.symm u)+off=(coord p+off)+t•u := by rw [map_add,map_smul,coord.apply_symm_apply]; abel
  simpa only [eq] using fixedMarkProfile_ray seed x (coord p+off) u row l r

theorem affine_mixed_profile_ray (p : Fin k → ℝ) (off : Par) (u : Par)
    (row dr : OldLine n → Module.Dual ℝ Frm) (l dl : Nrm x) (ζ : Fin (n/20) → Real.Angle) («ω» : Ang) :
    HasDerivAt (fun t : ℝ => mixedMarkProfile seed x A (coord (p+t•coord.symm u)+off) row dr l dl ζ «ω»)
      (dualEntries _ (seed.movedMixed (coord p+off) x row dr l dl A ζ «ω» u)) 0 := by
  have eq (t : ℝ) : coord (p+t•coord.symm u)+off=(coord p+off)+t•u := by rw [map_add,map_smul,coord.apply_symm_apply]; abel
  simpa only [eq] using mixedMarkProfile_ray seed x A (coord p+off) u row dr l dl ζ «ω»

#print axioms affine_joint_profile_rank
#print axioms affine_mixed_profile_ray

end CriticalEmbedding.Coefficients.FlagStarRows

