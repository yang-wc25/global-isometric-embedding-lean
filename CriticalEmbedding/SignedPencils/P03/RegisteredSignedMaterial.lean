import CriticalEmbedding.SignedPencils.P03.RegisteredMaterialGroupPatch
import CriticalEmbedding.SignedPencils.P03.MeasuredSignedInertia
import CriticalEmbedding.SignedPencils.P03.MeasuredPencilCoordinateChange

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
open scoped ContDiff BigOperators Classical

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n q m s v d p : ℕ} {S F Y Reg Lab Donor Copy Label : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype Lab] [Fintype Donor] [Fintype Copy] [Fintype Label]

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q m s v d p
local notation "Cov" => StrongDual ℝ (Eu n)

private local instance {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ V)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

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

/-- Consume the original pointwise native estimates in its own cotangent
basis. The equality of held tables is a full operator equality; its
primitive columns are supplied by the physical registered-row comparison.
The coordinate change is forced by the two bases and all its label,
rank and inertia transports are proved here before applying the selected
registered election. No frame on the whole manifold is used. -/
theorem registered_signed_groups_from_local_coordinates
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (basis : Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (hB : A.held=B)
    (β : Label → X) (mask : Label → ℝ) (J b e l : ℕ)
    (hlow : n/20-1≤finrank ℝ (span ℝ (range β)))
    (hupp : finrank ℝ (span ℝ (range β))≤l)
    (hlabels : ∀ L : Finset Label, L.card=b → span ℝ (measuredTerminalLabel β '' (L : Set Label))=⊤)
    (hcount : e+b≤(Finset.univ.filter (fun i => mask i≠0)).card+1)
    (hsquares : ∀ L : Finset Label, L.card=e → (∀ i∈L, mask i≠0) →
      span ℝ (heldCubicSquare (measuredHeldForms basis B) (span ℝ (range β))
        (measuredTerminalLabel β) mask '' (L : Set Label))=⊤)
    (hone : ∀ u : X, u≠0 → finrank ℝ ((measuredHeldForms basis B).subtype.flip u).ker≤n-1+J)
    (htwo : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms basis B) u v)≤J)
    (hwhole : ∀ Q : measuredHeldForms basis B, Q≠0 →
      97*n/100≤finrank ℝ (Q : LinearMap.BilinForm ℝ X).range)
    (hindices : ∀ Q : measuredHeldForms basis B, Q≠0 →
      n/8≤signedInertiaIndex (Q : LinearMap.BilinForm ℝ X).toQuadraticMap 1 ∧
      n/8≤signedInertiaIndex (Q : LinearMap.BilinForm ℝ X).toQuadraticMap (-1)) :
    let γ := fun i => pencilBasisCoordinates basis (terminalCovectorBasis A.primal) (β i)
    RegisteredMaterialGroupConclusion A j γ mask J b e l →
    ∃ a : InstalledPencilRows j (A.full j) (terminalCovectorBasis A.primal) A.held A.residual,
      a.source=registeredStressCoordinates A.primal j ∧ a.target=A.split ∧ a.heldTensorEntries ∧
      ∃ hC : Function.Surjective (A.full j), ∀ τ : (A.full j).ker, τ≠0 →
        RegisteredSignedSheet A j a hC τ 1 γ mask ∧ RegisteredSignedSheet A j a hC τ (-1) γ mask := by
  subst B
  intro γ hselected
  let c := terminalCovectorBasis A.primal
  let W := measuredHeldForms c A.held
  let D := measuredHeldResidual c A.held (A.residual.domRestrict A.held.ker)
  obtain ⟨hlo,hup,hgen,hcard,herase⟩ := measured_signed_label_inputs_change_basis
    basis c A.held β mask b e l hlow hupp hlabels hcount hsquares
  obtain ⟨h₁,h₂,h₃⟩ := measured_residual_bounds_change_basis basis c A.held D J (97*n/100)
    hone htwo hwhole
  obtain ⟨a,hsource,htarget,hrows,hC,hgroups⟩ :=
    hselected hlo hup hgen hcard herase h₁ h₂ h₃
  refine ⟨a,hsource,htarget,hrows,hC,?_⟩
  intro τ hτ
  let T := measuredHeldBasisEquiv basis c A.held
  let w : measuredHeldForms basis A.held := T.symm (a.groupKernel τ : W)
  have hw : w≠0 := by
    intro hz
    have hy : (a.groupKernel τ : W)=0 := by
      calc
        (a.groupKernel τ : W)=T w := (T.apply_symm_apply (a.groupKernel τ : W)).symm
        _=0 := by rw [hz,map_zero]
    have hk : a.groupKernel τ=0 := Subtype.ext hy
    exact hτ (a.groupKernel.injective (hk.trans a.groupKernel.map_zero.symm))
  obtain ⟨hp,hn⟩ := hindices w hw
  have hindex (sign : ℝ) :
      signedInertiaIndex (physicalStressBilinear j (A.full j) τ).toQuadraticMap sign=
        signedInertiaIndex (w : LinearMap.BilinForm ℝ X).toQuadraticMap sign := by
    have h := measuredHeldBasisEquiv_signedIndex basis c A.held w sign
    change signedInertiaIndex (T (T.symm (a.groupKernel τ : W)) : LinearMap.BilinForm ℝ Cov).toQuadraticMap sign=
      signedInertiaIndex (w : LinearMap.BilinForm ℝ X).toQuadraticMap sign at h
    rw [T.apply_symm_apply] at h
    change signedInertiaIndex (kernelForm W D (a.groupKernel τ)).toQuadraticMap sign=
      signedInertiaIndex (w : LinearMap.BilinForm ℝ X).toQuadraticMap sign at h
    rw [a.groupForm] at h
    exact h
  have hsize : n/9≤n/8 := by omega
  constructor
  · apply hgroups τ 1
    rw [hindex]
    exact hsize.trans hp
  · apply hgroups τ (-1)
    rw [hindex]
    exact hsize.trans hn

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

/-- The actual register yields both signed sheets from its two-direction
bound. The one-direction estimate follows from symmetry of its held table. -/
theorem registered_signed_groups_of_original_material_of_double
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
  have hone := measured_single_stress_kernel_bound_of_double
    (terminalCovectorBasis A.primal) A.held (by omega) htwo
  exact registered_signed_groups_of_original_material A j hmaterial x omit hg σ chars hdet hcard
    E₀ mask loss cost hn hcost hmask κ hκ hfloor hone htwo hrank hord hsingle hpair

end OriginalMaterial

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.registered_signed_groups_of_original_material
#print axioms CriticalEmbedding.SignedPencils.P03.registered_signed_groups_from_local_coordinates
