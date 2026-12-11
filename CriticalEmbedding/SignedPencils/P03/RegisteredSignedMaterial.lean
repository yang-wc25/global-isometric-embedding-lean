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

set_option maxHeartbeats 1200000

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

/-- Transport the actual residual kernel between cotangent bases and apply
the positive and negative inertia estimates to the preimage of the same
installed stress. Only residual forms are tested for rank and inertia. -/
theorem registered_signed_groups_from_local_residual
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
    (htwo : ∀ u v : X, LinearIndependent ℝ ![u,v] →
      finrank ℝ (doubleStressKernel (measuredHeldForms basis B) u v)≤J)
    (hrank : let W := measuredHeldForms basis B
      let residualMap := measuredHeldResidual basis B (A.residual.domRestrict B.ker)
      ∀ w : residualMap.ker, w ≠ 0 → 97*n/100 ≤ finrank ℝ (kernelForm W residualMap w).range)
    (hindices : let W := measuredHeldForms basis B
      let residualMap := measuredHeldResidual basis B (A.residual.domRestrict B.ker)
      ∀ w : residualMap.ker, w ≠ 0 → n/9 ≤ signedInertiaIndex (materialStressQuadratic W residualMap w) 1 ∧
        n/9 ≤ signedInertiaIndex (materialStressQuadratic W residualMap w) (-1)) :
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
  let residualMap := measuredHeldResidual c A.held (A.residual.domRestrict A.held.ker)
  obtain ⟨hlo,hup,hgen,hcard,herase⟩ := measured_signed_label_inputs_change_basis
    basis c A.held β mask b e l hlow hupp hlabels hcount hsquares
  let e := pencilBasisCoordinates basis c
  have h₂ (u v : Cov) (h : LinearIndependent ℝ ![u,v]) :
      finrank ℝ (doubleStressKernel W u v) ≤ J := by
    have hi : LinearIndependent ℝ ![e.symm u,e.symm v] := by
      convert h.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective) using 1
      funext i
      fin_cases i <;> rfl
    have hd : finrank ℝ (doubleStressKernel W u v) =
        finrank ℝ (doubleStressKernel (measuredHeldForms basis A.held) (e.symm u) (e.symm v)) := by
      have hd' := measuredDoubleKernelBasis_finrank basis c A.held (e.symm u) (e.symm v)
      rw [show pencilBasisCoordinates basis c (e.symm u) = u from e.apply_symm_apply u,
          show pencilBasisCoordinates basis c (e.symm v) = v from e.apply_symm_apply v] at hd'
      exact hd'
    exact hd.trans_le (htwo _ _ hi)
  have h₁ := measured_single_stress_kernel_bound_of_double_all_dimensions c A.held h₂
  let K := measuredResidualBasisEquiv basis c A.held (A.residual.domRestrict A.held.ker)
  have h₃ (q : residualMap.ker) (hq : q ≠ 0) : 97*n/100 ≤ finrank ℝ (kernelForm W residualMap q).range := by
    obtain ⟨w,rfl⟩ := K.surjective q
    have hw : w ≠ 0 := fun hz => hq (hz ▸ K.map_zero)
    exact (hrank w hw).trans_eq
      (measuredResidualBasisEquiv_rank basis c A.held (A.residual.domRestrict A.held.ker) w).symm
  obtain ⟨a,hsource,htarget,hrows,hC,hgroups⟩ :=
    hselected hlo hup hgen hcard herase h₁ h₂ h₃
  refine ⟨a,hsource,htarget,hrows,hC,?_⟩
  intro τ hτ
  let w := K.symm (a.groupKernel τ)
  have hw : w ≠ 0 := by
    intro hz
    have hk := K.apply_symm_apply (a.groupKernel τ)
    change K w = a.groupKernel τ at hk
    rw [hz,K.map_zero] at hk
    exact hτ (a.groupKernel.injective (hk.symm.trans a.groupKernel.map_zero.symm))
  obtain ⟨hp,hn⟩ := hindices w hw
  let T := measuredHeldBasisEquiv basis c A.held
  have he : T w.val = (a.groupKernel τ : W) :=
    congrArg Subtype.val (K.apply_symm_apply (a.groupKernel τ))
  have hindex (sign : ℝ) :
      signedInertiaIndex (physicalStressBilinear j (A.full j) τ).toQuadraticMap sign =
        signedInertiaIndex (w.val : LinearMap.BilinForm ℝ X).toQuadraticMap sign := by
    have h := measuredHeldBasisEquiv_signedIndex basis c A.held w.val sign
    change signedInertiaIndex (T w.val : LinearMap.BilinForm ℝ Cov).toQuadraticMap sign = _ at h
    rw [he] at h
    change signedInertiaIndex (kernelForm W residualMap (a.groupKernel τ)).toQuadraticMap sign = _ at h
    rwa [a.groupForm] at h
  exact ⟨hgroups τ 1 (by rw [hindex]; exact hp),hgroups τ (-1) (by rw [hindex]; exact hn)⟩

open scoped MeasureTheory in
/-- One raw sample gives both signed sheets for every qualifying material mark.
Covering the held kernel determines the frame injection at that mark. The labels
and the residual stress estimates are those of the registered sample itself. -/
theorem ae_registered_signed_groups_from_local_residual {raw J b e l : ℕ} {Z V M : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    (c : ℝ) (hc : 0 ≤ c) (hn : measuredSignedGroupThreshold c hc ≤ n)
    (hJ : (J : ℝ) ≤ c * Real.sqrt (n : ℝ)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (anchor : Z →L[ℝ] Y) (hanchor : Function.Surjective anchor)
    (A : RealChartSpace raw × M → Data) (frame : M × V → Z →L[ℝ] PencilStressCoordinates n)
    (read : M × V → Cov →L[ℝ] (Fin n → ℝ))
    (β : M × V → Label → Cov) (mask : M × V → Label → ℝ) (second : RealChartSpace raw × M → V)
    (hZ : finrank ℝ Z = n+(n-1)) (hY : finrank ℝ Y = n-1) (hmarks : finrank ℝ M ≤ n+1+n/20)
    (O : Set (M × V)) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ frame O) (hr : ContDiffOn ℝ ∞ read O)
    (hβ : ∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O) (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace raw × M)) (hΩ : IsOpen Ω) (hl : l ≤ n/20) :
    let C := fun z : RealChartSpace raw × M => registeredResidualCompression (A z) (frame (z.2,second z))
    (∀ z ∈ Ω, (supportedKernelRightBlock (supportedRankKernelChartOperator anchor hanchor (C z))).IsInvertible) →
    ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph anchor hanchor (C z), second z)) Ω →
    (∀ z ∈ Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph anchor hanchor (C (q,z.2)), second (q,z.2))) z.1)) →
    ∀ᵐ t : RealChartSpace raw, ∀ m₀ : M, (t,m₀) ∈ Ω →
      let z := (t,m₀)
      let s₀ := (m₀,second z)
      let row := A z
      let basis := terminalCovectorBasis row.primal
      let W := measuredHeldForms basis row.held
      let residualMap := measuredHeldResidual basis row.held (row.residual.domRestrict row.held.ker)
      let H := span ℝ (range (β s₀))
      s₀ ∈ O → read s₀ = basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
      (frame s₀).range = row.held.ker →
      n/20-1 ≤ finrank ℝ H → finrank ℝ H ≤ l →
      (∀ L : Finset Label, L.card=b → span ℝ (measuredTerminalLabel (β s₀) '' (L : Set Label))=⊤) →
      e+b ≤ (Finset.univ.filter (fun i => mask s₀ i ≠ 0)).card+1 →
      (∀ L : Finset Label, L.card=e → (∀ i ∈ L, mask s₀ i ≠ 0) →
        span ℝ (heldCubicSquare W H (measuredTerminalLabel (β s₀)) (mask s₀) '' (L : Set Label))=⊤) →
      (∀ x y : Cov, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J) →
      (∀ w : residualMap.ker, w ≠ 0 → 97*n/100 ≤ finrank ℝ (kernelForm W residualMap w).range) →
      (∀ w : residualMap.ker, w ≠ 0 → n/9 ≤ signedInertiaIndex (materialStressQuadratic W residualMap w) 1 ∧
        n/9 ≤ signedInertiaIndex (materialStressQuadratic W residualMap w) (-1)) →
      ∃ a : InstalledPencilRows j (row.full j) basis row.held row.residual,
        a.source=registeredStressCoordinates row.primal j ∧ a.target=row.split ∧ a.heldTensorEntries ∧
        ∃ hC : Function.Surjective (row.full j), ∀ τ : (row.full j).ker, τ ≠ 0 →
          RegisteredSignedSheet row j a hC τ 1 (β s₀) (mask s₀) ∧
          RegisteredSignedSheet row j a hC τ (-1) (β s₀) (mask s₀) := by
  classical
  intro C hpivot hΨ hraw
  have hlarge := (Classical.choose_spec (absolute_measured_group_costs c hc) n hn J hJ).1
  have hall := ae_registered_material_group_patches (b := b) (e := e) c hc hn hJ j anchor hanchor
    A frame read β mask second hZ hY hmarks O hO hf hr hβ hmask Ω hΩ hl hpivot hΨ hraw
  filter_upwards [hall] with t hselected
  intro m₀ hm
  let z := (t,m₀)
  let s₀ := (m₀,second z)
  let row := A z
  let basis := terminalCovectorBasis row.primal
  change s₀ ∈ O → _
  intro hs hread hframe hlo hup hlabels hcount hsquares htwo hrank hindices
  have hinj := measured_frame_injective_of_range (n := n) (by omega) hZ row.held (frame s₀) hframe
  have hchosen := hselected m₀ hm hs hread hframe hinj
  have hlabels_eq : (fun i => pencilBasisCoordinates basis (terminalCovectorBasis row.primal) (β s₀ i)) =
      β s₀ := by
    funext i
    exact basis.equivFun.symm_apply_apply (β s₀ i)
  have h := registered_signed_groups_from_local_residual row j basis row.held rfl
    (β s₀) (mask s₀) J b e l hlo hup hlabels hcount hsquares htwo hrank hindices
    (by rw [hlabels_eq]; exact hchosen)
  rwa [hlabels_eq] at h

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
  have hsize : n/9 ≤ n/8 := by omega
  refine registered_signed_groups_from_local_residual A j basis B hB β mask J b e l hlow hupp hlabels
    hcount hsquares htwo ?_ ?_
  · dsimp only
    intro w hw
    exact hwhole w.val (fun hz => hw (Subtype.ext hz))
  · dsimp only
    intro w hw
    obtain ⟨hp,hn⟩ := hindices w.val (fun hz => hw (Subtype.ext hz))
    exact ⟨hsize.trans hp,hsize.trans hn⟩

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
    (x : M) («omit» : Deletion) (hg : ∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (g (basic i)) x)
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
      (σ (mvfderiv IM (g (live «omit» i)) x)))
    (hsingle : ∀ i, ({i} : Finset _)∉(active «omit»).image name →
      IsMeasuredSquare (terminalCovectorBasis A.primal) A.held (σ (mvfderiv IM (g (joint i)) x)))
    (hpair : ∀ i k, i≠k → color i=color k → ({i,k} : Finset _)∉(active «omit»).image name →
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
  obtain ⟨hp,hn⟩ := measured_material_stress_inertia hmaterial x «omit» σ basis A.held C
    hord hsingle hpair (a.groupKernel τ) hτ'
  rw [materialStressQuadratic,a.groupForm] at hp hn
  have hsize : n/9≤n/8 := by omega
  exact ⟨hgroups τ 1 (hsize.trans hp),hgroups τ (-1) (hsize.trans hn)⟩

/-- The actual register yields both signed sheets from its two-direction
bound. The one-direction estimate follows from symmetry of its held table. -/
theorem registered_signed_groups_of_original_material_of_double
    (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (hmaterial : MaterialRankInertia IM g joint basic color count live active name)
    (x : M) («omit» : Deletion) (hg : ∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (g (basic i)) x)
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
      (σ (mvfderiv IM (g (live «omit» i)) x)))
    (hsingle : ∀ i, ({i} : Finset _)∉(active «omit»).image name →
      IsMeasuredSquare (terminalCovectorBasis A.primal) A.held (σ (mvfderiv IM (g (joint i)) x)))
    (hpair : ∀ i k, i≠k → color i=color k → ({i,k} : Finset _)∉(active «omit»).image name →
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
  exact registered_signed_groups_of_original_material A j hmaterial x «omit» hg σ chars hdet hcard
    E₀ mask loss cost hn hcost hmask κ hκ hfloor hone htwo hrank hord hsingle hpair

open scoped MeasureTheory in
/-- Use the physical character derivatives as the raw label family. At each selected
mark the masked score floor supplies the label spans, and the rows surviving the
same deletion give both signs on every nonzero original residual stress. -/
theorem ae_registered_signed_groups_of_original_material {raw : ℕ} {Z V Slow V₀ : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Slow] [NormedSpace ℝ Slow] [FiniteDimensional ℝ Slow]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (c : ℝ) (hc : 0 ≤ c) (hn : measuredSignedGroupThreshold c hc ≤ n)
    (hJ : (J : ℝ) ≤ c * Real.sqrt (n : ℝ)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (anchor : Z →L[ℝ] Y) (hanchor : Function.Surjective anchor)
    (A : RealChartSpace raw × Slow → Data) (frame : Slow × V → Z →L[ℝ] PencilStressCoordinates n)
    (read : Slow × V → Cov →L[ℝ] (Fin n → ℝ)) (mask : Slow × V → Label → ℝ)
    (second : RealChartSpace raw × Slow → V)
    (hZ : finrank ℝ Z = n+(n-1)) (hY : finrank ℝ Y = n-1) (hmarks : finrank ℝ Slow ≤ n+1+n/20)
    (O : Set (Slow × V)) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ frame O) (hr : ContDiffOn ℝ ∞ read O)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun s => mask s i) O)
    (Ω : Set (RealChartSpace raw × Slow)) (hΩ : IsOpen Ω)
    (hmaterial : MaterialRankInertia IM g joint basic color count live active name)
    (point : Slow × V → M) (σ : ∀ s, StrongDual ℝ (TangentSpace IM (point s)) ≃ₗ[ℝ] Cov)
    (chars : Matrix Label (Fin (n/20)) ℤ)
    (hdet : ∀ e : Fin (n/20) ↪ Label, ((chars.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hcard : Fintype.card Label = 4*n)
    (E₀ : V₀ ≃ₗ[ℝ] PencilStressCoordinates n) (loss cost : ℕ) (hsize : 6400*(cost+1) ≤ n)
    (hcost : loss^2 ≤ cost*n) (κ : ℝ) (hκ : 0 < κ) :
    let β := fun s i => σ s (mvfderiv IM
      (fun y => dotProduct (fun k => (chars i k : ℝ)) (fun k => g (basic k) y)) (point s))
    let C := fun z : RealChartSpace raw × Slow => registeredResidualCompression (A z) (frame (z.2,second z))
    (∀ i, ContDiffOn ℝ ∞ (fun s => β s i) O) →
    (∀ z ∈ Ω, (supportedKernelRightBlock (supportedRankKernelChartOperator anchor hanchor (C z))).IsInvertible) →
    ContDiffOn ℝ ∞ (fun z => (supportedRankKernelGraph anchor hanchor (C z), second z)) Ω →
    (∀ z ∈ Ω, Function.Surjective (fderiv ℝ
      (fun q => (supportedRankKernelGraph anchor hanchor (C (q,z.2)), second (q,z.2))) z.1)) →
    ∀ᵐ t : RealChartSpace raw, ∀ m₀ : Slow, (t,m₀) ∈ Ω →
      let z := (t,m₀)
      let s₀ := (m₀,second z)
      let row := A z
      let basis := terminalCovectorBasis row.primal
      let x := point s₀
      let W := measuredHeldForms basis row.held
      let residualMap := measuredHeldResidual basis row.held (row.residual.domRestrict row.held.ker)
      s₀ ∈ O → read s₀ = basis.equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
      (frame s₀).range = row.held.ker → ∀ «omit» : Deletion,
      (∀ i, MDifferentiableAt IM 𝓘(ℝ,ℝ) (g (basic i)) x) →
      (Finset.univ.filter (fun i => mask s₀ i = 0)).card ≤ loss →
      (let jet := fun i => (g (basic i) x, basis.equivFun (σ s₀ (mvfderiv IM (g (basic i)) x)))
       ∀ L : Finset Label, L.card=(31*n+9)/10 → ∀ v : V₀, row.held (E₀ v)=0 →
         κ*‖v‖^2 ≤ ∑ i∈L, (mask s₀ i*dotProduct (optionalCharacterRows chars id jet i) (E₀ v))^2) →
      (∀ u v : Cov, LinearIndependent ℝ ![u,v] → finrank ℝ (doubleStressKernel W u v) ≤ J) →
      (∀ w : residualMap.ker, w ≠ 0 → 97*n/100 ≤ finrank ℝ (kernelForm W residualMap w).range) →
      (∀ i, IsMeasuredSquare basis row.held (σ s₀ (mvfderiv IM (g (live «omit» i)) x))) →
      (∀ i, ({i} : Finset _) ∉ (active «omit»).image name →
        IsMeasuredSquare basis row.held (σ s₀ (mvfderiv IM (g (joint i)) x))) →
      (∀ i k, i ≠ k → color i=color k → ({i,k} : Finset _) ∉ (active «omit»).image name →
        IsMeasuredSquare basis row.held
          (σ s₀ (mvfderiv IM (g (joint i)) x) + σ s₀ (mvfderiv IM (g (joint k)) x))) →
      ∃ a : InstalledPencilRows j (row.full j) basis row.held row.residual,
        a.source=registeredStressCoordinates row.primal j ∧ a.target=row.split ∧ a.heldTensorEntries ∧
        ∃ hC : Function.Surjective (row.full j), ∀ τ : (row.full j).ker, τ ≠ 0 →
          RegisteredSignedSheet row j a hC τ 1 (β s₀) (mask s₀) ∧
          RegisteredSignedSheet row j a hC τ (-1) (β s₀) (mask s₀) := by
  classical
  intro β C hβ hpivot hΨ hraw
  have hall := ae_registered_signed_groups_from_local_residual (b := n/20) (e := (31*n+9)/10)
    (l := n/20) c hc hn hJ j anchor hanchor A frame read β mask second hZ hY hmarks
    O hO hf hr hβ hmask Ω hΩ le_rfl hpivot hΨ hraw
  filter_upwards [hall] with t hchosen
  intro m₀ hm
  let z := (t,m₀)
  let s₀ := (m₀,second z)
  let row := A z
  let basis := terminalCovectorBasis row.primal
  let residualMap := measuredHeldResidual basis row.held (row.residual.domRestrict row.held.ker)
  change s₀ ∈ O → _
  intro hs hread hframe «omit» hg hloss hfloor htwo hrank hord hsingle hpair
  obtain ⟨hlo,hup,hgen,hcount,herase⟩ := physical_register_signed_inputs hmaterial (point s₀) hg
    (σ s₀) chars hdet hcard E₀ basis row.held (mask s₀) loss cost hsize hcost hloss κ hκ hfloor
  refine hchosen m₀ hm hs hread hframe hlo hup hgen hcount (fun L hL _ => herase L hL) htwo hrank ?_
  intro w hw
  obtain ⟨hp,hm⟩ := measured_material_stress_inertia hmaterial (point s₀) «omit» (σ s₀) basis
    row.held residualMap hord hsingle hpair w hw
  have hk : n/9 ≤ n/8 := by omega
  exact ⟨hk.trans hp,hk.trans hm⟩

end OriginalMaterial

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.registered_signed_groups_of_original_material
#print axioms CriticalEmbedding.SignedPencils.P03.registered_signed_groups_from_local_coordinates
