import CriticalEmbedding.SignedPencils.P03.RegisteredMaterialGroupPatch
import CriticalEmbedding.SignedPencils.P03.MeasuredSignedInertia

/-!
# The two installed signs from one original material register

The registered raw election supplies the complete installed rows. At
the same point, the original material scalar register supplies all label
and inertia conditions. Both signs are then realized on the same full
physical operator for every nonzero stress in its kernel.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Manifold Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.SignedPencils.P04 SignedPencilScratch
open scoped ContDiff BigOperators

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n q m s v d p : ℕ} {S F Y Reg Lab Donor Copy Label : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype Lab] [Fintype Donor] [Fintype Copy] [Fintype Label]

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q m s v d p
local notation "Cov" => StrongDual ℝ (Eu n)

/-- A complete installed signed chart, with all original group marks in
its own carrier and the exact n/9-dimensional definite plane. -/
def RegisteredSignedSheet (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (a : InstalledPencilRows j (A.full j) (terminalCovectorBasis A.primal) A.held A.residual)
    (hC : Function.Surjective (A.full j)) (τ : (A.full j).ker) (sign : ℝ)
    (β : Label → Cov) (mask : Label → ℝ) : Prop :=
  ∃ (plane : Submodule ℝ Cov) (ell : StrongDual ℝ Cov) (pole : Cov)
    (patch : InstalledGroupChart j (A.full j) τ sign plane ell pole)
    (groups : InstalledGroupFrames a hC τ sign patch.carrier β mask),
    finrank ℝ plane=n/9 ∧ AnalyticOnNhd ℝ patch.φ patch.U ∧ ∀ g, (groups.mark g).u∈patch.carrier

section OriginalMaterial

variable {E H M Names Deletion Site : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold IM ∞ M]
    [Fintype Names] [Countable Deletion] {J : ℕ}
    {g : Names → M → ℝ} {joint : Fin (2*(n/2)) ↪ Names} {basic : Fin (n/20) ↪ Names}
    {color : Fin (2*(n/2)) → Bool} {count : Deletion → ℕ}
    {live : ∀ e, Fin (count e) ↪ Names} {active : Deletion → Finset Site}
    {name : Site → Finset (Fin (2*(n/2)))}

local instance (W : Submodule ℝ (LinearMap.BilinForm ℝ Cov)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- Apply the selected registered election to the original material
register and its surviving ordinary, singleton and pair rows. This
removes the label and signed-inertia antecedents of the registered
conclusion without changing its operator, parameter or stress.

The three C04 bounds concern this precise held table and residual.
They can be supplied by the real/complex recorded-row transfer. The
ordinary inertia rank cutoff is not used in place of the 97-percent
whole-rank bound. -/
theorem registered_signed_groups_of_original_material
    (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (hmaterial : MaterialRankInertia IM g joint basic color count live active name)
    (x : M) (omit : Deletion) (hg : ∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (g (basic i)) x)
    (σ : StrongDual ℝ (TangentSpace IM x) ≃ₗ[ℝ] Cov) (chars : Matrix Label (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ Label, ((chars.submatrix e id).map (Int.cast : ℤ → ℝ)).det≠0)
    (hcard : Fintype.card Label=4*n)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E₀ : V ≃ₗ[ℝ] PencilStressCoordinates n) (mask : Label → ℝ)
    (loss cost : ℕ) (hn : 6400*(cost+1)≤n)
    (hcost : loss^2≤cost*n) (hmask : (Finset.univ.filter fun i => mask i=0).card≤loss)
    (κ : ℝ) (hκ : 0<κ)
    (hfloor : let basis := terminalCovectorBasis A.primal
      let jet := fun i => (g (basic i) x,basis.equivFun (σ (mvfderiv IM (g (basic i)) x)))
      ∀ L : Finset Label, L.card=(31*n+9)/10 → ∀ q : V, A.held (E₀ q)=0 →
      κ*‖q‖^2≤∑ i∈L, (mask i*dotProduct (optionalCharacterRows chars id jet i) (E₀ q))^2)
    (hone : let W := measuredHeldForms (terminalCovectorBasis A.primal) A.held
      ∀ u : Cov, u≠0 → finrank ℝ (W.subtype.flip u).ker≤n-1+J)
    (htwo : let W := measuredHeldForms (terminalCovectorBasis A.primal) A.held
      ∀ u v : Cov, LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v)≤J)
    (hrank : let basis := terminalCovectorBasis A.primal
      let W := measuredHeldForms basis A.held
      let C := measuredHeldResidual basis A.held (A.residual.domRestrict A.held.ker)
      ∀ v : C.ker, v≠0 → 97*n/100≤finrank ℝ (kernelForm W C v).range)
    (hord : ∀ i, IsMeasuredSquare (terminalCovectorBasis A.primal) A.held
      (σ (mvfderiv IM (g (live omit i)) x)))
    (hsingle : ∀ i, ({i} : Finset _)∉(active omit).image name →
      IsMeasuredSquare (terminalCovectorBasis A.primal) A.held (σ (mvfderiv IM (g (joint i)) x)))
    (hpair : ∀ i k, i≠k → color i=color k → ({i,k} : Finset _)∉(active omit).image name →
      IsMeasuredSquare (terminalCovectorBasis A.primal) A.held
        (σ (mvfderiv IM (g (joint i)) x)+σ (mvfderiv IM (g (joint k)) x))) :
    let β := fun i => σ (mvfderiv IM
      (fun y => dotProduct (fun k => (chars i k : ℝ)) (fun k => g (basic k) y)) x)
    RegisteredMaterialGroupConclusion A j β mask J (n/20) ((31*n+9)/10) (n/20) →
    ∃ a : InstalledPencilRows j (A.full j) (terminalCovectorBasis A.primal) A.held A.residual,
      a.source=registeredStressCoordinates A.primal j ∧ a.target=A.split ∧ a.heldTensorEntries ∧
      ∃ hC : Function.Surjective (A.full j), ∀ τ : (A.full j).ker, τ≠0 →
        RegisteredSignedSheet A j a hC τ 1 β mask ∧ RegisteredSignedSheet A j a hC τ (-1) β mask := by
  intro β hselected
  let basis := terminalCovectorBasis A.primal
  let W := measuredHeldForms basis A.held
  let C := measuredHeldResidual basis A.held (A.residual.domRestrict A.held.ker)
  obtain ⟨hlo,hup,hspan,hcount,herase⟩ := physical_register_signed_inputs hmaterial x hg σ chars hdet hcard
    E₀ basis A.held mask loss cost hn hcost hmask κ hκ hfloor
  obtain ⟨a,hsource,htarget,hrows,hC,hgroups⟩ :=
    hselected hlo hup hspan hcount (fun L hL _ => herase L hL) hone htwo hrank
  refine ⟨a,hsource,htarget,hrows,hC,?_⟩
  intro τ hτ
  have hτ' : a.groupKernel τ≠0 := by
    intro hz
    exact hτ (a.groupKernel.injective (hz.trans a.groupKernel.map_zero.symm))
  obtain ⟨hp,hn⟩ := measured_material_stress_inertia hmaterial x omit σ basis A.held C
    hord hsingle hpair (a.groupKernel τ) hτ'
  rw [materialStressQuadratic,a.groupForm] at hp hn
  have hsize : n/9≤n/8 := by omega
  exact ⟨hgroups τ 1 (hsize.trans hp),hgroups τ (-1) (hsize.trans hn)⟩

end OriginalMaterial

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.registered_signed_groups_of_original_material
