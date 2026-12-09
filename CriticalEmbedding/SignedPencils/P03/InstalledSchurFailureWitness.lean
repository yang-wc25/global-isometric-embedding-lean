import CriticalEmbedding.SignedPencils.P03.InstalledGroupFrames
import CriticalEmbedding.SignedPencils.P03.SchurFailureStratification
import CriticalEmbedding.SignedPencils.P03.SchurWitnessCodimension
import CriticalEmbedding.SignedPencils.P03.DirectionTupleNeighborhood

/-! # The physical Schur failure gives the original material row equation

The matrix coordinates use every vector in each nominated basis. The
orthogonal projection disappears upon pairing with a true left stress.
Consequently a failed normal in the installed pencil determines a
nonzero matrix witness in any pair of its held material kernel bases.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open SignedPencilScratch
open scoped InnerProductSpace

private def transposeEntries {ι κ : Type*} : (ι → κ → ℝ) ≃ₗ[ℝ] (κ → ι → ℝ) where
  toFun f a t := f t a
  invFun f t a := f a t
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Coordinates

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Coordinates of an operator in an arbitrary right basis and the readings
against an arbitrary left basis. Orthogonality of the bases is unnecessary. -/
def normalFrameEntries (L : Basis ι ℝ H) (R : Basis κ ℝ V) :
    (V →L[ℝ] H) ≃ₗ[ℝ] (ι → κ → ℝ) :=
  let c := (readingRiesz (E := H)).symm.trans (L.constr ℝ).symm
  LinearMap.toContinuousLinearMap.symm.trans ((R.constr ℝ).symm.trans
    ((LinearEquiv.piCongrRight fun _ => c).trans transposeEntries))

theorem normalFrameEntries_apply (L : Basis ι ℝ H) (R : Basis κ ℝ V)
    (T : V →L[ℝ] H) (i : ι) (t : κ) :
    normalFrameEntries L R T i t = ⟪T (R t),L i⟫_ℝ := by
  let d := readingRiesz (E := H)
  change d.symm (T (R t)) (L i) = _
  have h := readingRiesz_inner (d.symm (T (R t))) (L i)
  change ⟪d (d.symm (T (R t))),L i⟫_ℝ = _ at h
  rw [d.apply_symm_apply] at h
  exact h.symm

private theorem surjective_iff_normal_frame_readings {T : Type*}
    (L : Basis ι ℝ H) (R : Basis κ ℝ V) (N : T → V →L[ℝ] H) (F : T → ι → κ → ℝ)
    (h : ∀ p i t, ⟪N p (R t), L i⟫_ℝ = F p i t) :
    Function.Surjective N ↔ Function.Surjective F := by
  let e := normalFrameEntries L R
  have he (p : T) : e (N p) = F p := by
    funext i t
    exact (normalFrameEntries_apply L R (N p) i t).trans (h p i t)
  constructor
  · intro hs y
    obtain ⟨p,hp⟩ := hs (e.symm y)
    exact ⟨p,(he p).symm.trans ((congrArg e hp).trans (e.apply_symm_apply y))⟩
  · intro hs y
    obtain ⟨p,hp⟩ := hs (e y)
    exact ⟨p,e.injective ((he p).trans hp)⟩

end Coordinates

variable {n : ℕ} {X S F Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
  {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
  {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
  {D : PencilStressCoordinates n →ₗ[ℝ] Y} (a : InstalledPencilRows j C b B D)

local notation "Cov" => StrongDual ℝ X
local notation "W₀" => measuredHeldForms b B
local notation "C₀" => measuredHeldResidual b B (D.domRestrict B.ker)
local notation "M" => mixedStressRieszPencil j C

include a in
/-- Equivalence between the true restricted angular normal in the installed
full shape and the array of the material evaluations in the held kernels. -/
theorem installed_schur_onto_iff_framed {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Submodule ℝ Cov) (u : Cov) (L : Basis ι ℝ (leftAt W₀ C₀ u))
    (R : Basis κ ℝ (rightAt W₀ C₀ u)) :
    Function.Surjective ((rankQNormalBlock (M u)).comp ((M).comp P.subtypeL)) ↔
      Function.Surjective (restrictedCubicSchur W₀ P (fun i => ((L i : (C₀).ker) : W₀))
        (fun t => (R t : Cov))) := by
  let Lh : Basis ι ℝ (M u).rangeᗮ := L.map (installedGroupLeftEquiv a u).symm
  let Rh : Basis κ ℝ (M u).ker := R.map (installedGroupRightEquiv a u)
  let N : P → (M u).ker →L[ℝ] (M u).rangeᗮ := (rankQNormalBlock (M u)).comp ((M).comp P.subtypeL)
  let F₀ : P → ι → κ → ℝ :=
    restrictedCubicSchur W₀ P (fun i => ((L i : (C₀).ker) : W₀)) (fun t => (R t : Cov))
  refine surjective_iff_normal_frame_readings (V := ↥((M u).ker)) (H := ↥((M u).rangeᗮ))
    Lh Rh N F₀ ?_
  intro p i t
  change ⟪(M u).rangeᗮ.orthogonalProjectionOnto (M (p : Cov) (Rh t : Cov)),Lh i⟫_ℝ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  let q : C.ker := (Lh i : (M u).rangeᗮ)
  have hq : a.groupKernel q = (L i : (C₀).ker) := by
    rw [← a.groupLeft_val u (Lh i)]
    exact congrArg Subtype.val ((a.groupLeft u).apply_symm_apply (L i))
  have hr : (Rh t : Cov) = (R t : Cov) := rfl
  rw [hr]
  change ⟪(InnerProductSpace.toDual ℝ C.ker).symm (mixedStressPencil j C (p : Cov) (R t)),q⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  have hf := a.groupForm q
  rw [hq] at hf
  exact congrArg (fun Q : LinearMap.BilinForm ℝ Cov => Q (p : Cov) (R t)) hf.symm

include a in
/-- A point of the actual Schur failure cone supplies a nonzero witness
for the original symmetric rows in the very same material kernel. -/
theorem installed_schurFailure_witness {r : ℕ} (P : Submodule ℝ Cov) (u : Cov)
    (L : Basis (Fin r) ℝ (leftAt W₀ C₀ u)) (R : Basis (Fin r) ℝ (rightAt W₀ C₀ u))
    (hu : u ∈ schurFailureCone (P := ↥P) M ((M).comp (P.subtypeL : P →L[ℝ] Cov))) :
    ∃ Λ : Matrix (Fin r) (Fin r) ℝ, Λ ≠ 0 ∧
      schurWitnessEquation W₀ P (fun i => ((L i : (C₀).ker) : W₀)) (rightAt W₀ C₀ u) R Λ = 0 := by
  apply exists_nonzero_witness_of_schur_failure
  · intro i v w
    exact installedHeld_symm _ v w
  · exact fun h => hu ((installed_schur_onto_iff_framed a P u L R).mpr h)

/-- A genuine tuple at one installed shape. Its two direct sums and its
nonzero witnesses use the same nominated material bases. -/
def InstalledSchurFailureTuple {r G : ℕ} (P : Submodule ℝ Cov) (u : Fin G → Cov) : Prop :=
  ∃ (L : (g : Fin G) → Basis (Fin r) ℝ (leftAt W₀ C₀ (u g)))
    (R : (g : Fin G) → Basis (Fin r) ℝ (rightAt W₀ C₀ (u g)))
    (Λ : Fin G → Matrix (Fin r) (Fin r) ℝ),
    LinearIndependent ℝ (fun k : Fin G × Fin r => (L k.1 k.2 : (C₀).ker)) ∧
    LinearIndependent ℝ (fun k : Fin G × Fin r => materialDirectionReading W₀ (u k.1) (R k.1 k.2)) ∧
    ∀ g, Λ g ≠ 0 ∧ schurWitnessEquation W₀ P (fun i => ((L g i : (C₀).ker) : W₀))
      (rightAt W₀ C₀ (u g)) (R g) (Λ g) = 0

include a in
/-- All normalized failed directions at the given corank are covered.
Every branch whose dimension exceeds the two directness budgets supplies
an open, immersed product of actual original incidence tuples. -/
theorem installed_schurFailure_branch_fibers {r G : ℕ} (P : Submodule ℝ Cov) (j₀ : Fin n)
    (hW : finrank ℝ W₀ = 2*finrank ℝ Cov-1) (hsq : finrank ℝ (C₀).ker = finrank ℝ Cov)
    (J k : ℕ) (hsingle : ∀ u : Cov, u ≠ 0 → finrank ℝ ((W₀).subtype.flip u).ker ≤ finrank ℝ Cov-1+J)
    (hdouble : ∀ v w : Cov, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W₀ v w) ≤ J)
    (hrank : ∀ q : C.ker, q ≠ 0 → k ≤ finrank ℝ (physicalStressBilinear j C q).range) :
    let e := b.equivFun.toContinuousLinearEquiv
    ∃ (I : Type) (_ : Countable I) (B₀ : I → RealAnalyticBranch n),
      {x : RealChartSpace n | x j₀ = 1 ∧ finrank ℝ (M (e.symm x)).ker = r ∧
        e.symm x ∈ schurFailureCone (P := ↥P) M ((M).comp (P.subtypeL : P →L[ℝ] Cov))} = (⋃ i, (B₀ i).image) ∧
      ∀ i, (B₀ i).domain.Nonempty → r*G+finrank ℝ Cov < (B₀ i).dim+k →
        r*G+J < (B₀ i).dim →
        let T := fun z : Fin G → RealChartSpace (B₀ i).dim => fun g => e.symm ((B₀ i).map (z g))
        ∃ O : Set (Fin G → RealChartSpace (B₀ i).dim), IsOpen O ∧ O.Nonempty ∧
          finrank ℝ (Fin G → RealChartSpace (B₀ i).dim) = G * (B₀ i).dim ∧
          ∀ z ∈ O, Function.Injective (fderiv ℝ T z) ∧
            InstalledSchurFailureTuple (b := b) (B := B) (D := D) (r := r) P (T z) := by
  classical
  letI : AddCommGroup W₀ := Module.addCommMonoidToAddCommGroup ℝ
  let e := b.equivFun.toContinuousLinearEquiv
  let A := (M).comp e.symm.toContinuousLinearMap
  obtain ⟨I,hI,B₀,hB⟩ := schurFailureCone_normalized_branches (P := ↥P)
    A ((M).comp (P.subtypeL : P →L[ℝ] Cov)) j₀ r
  refine ⟨I,hI,B₀,hB,?_⟩
  intro i hne hleft hright
  let φ := e.symm ∘ (B₀ i).map
  let ell := (ContinuousLinearMap.proj j₀ : RealChartSpace n →L[ℝ] ℝ).comp e.toContinuousLinearMap
  have hpt (v) (hv : v ∈ (B₀ i).domain) :
        (B₀ i).map v j₀ = 1 ∧ finrank ℝ (M (φ v)).ker = r ∧
          φ v ∈ schurFailureCone (P := ↥P) M ((M).comp (P.subtypeL : P →L[ℝ] Cov)) := by
    have h : (B₀ i).map v ∈ ⋃ j, (B₀ j).image := mem_iUnion.mpr ⟨i,mem_image_of_mem _ hv⟩
    rw [← hB] at h
    exact h
  have hφ (v) (hv : v ∈ (B₀ i).domain) : AnalyticAt ℝ φ v :=
    (e.symm.analyticAt _).comp ((B₀ i).analytic v hv)
  have hi (v) (hv : v ∈ (B₀ i).domain) : Function.Injective (fderiv ℝ φ v) := by
    change Function.Injective (fderiv ℝ (e.symm ∘ (B₀ i).map) v)
    rw [fderiv_comp v e.symm.differentiableAt ((B₀ i).analytic v hv).differentiableAt,e.symm.hasFDerivAt.fderiv]
    exact e.symm.injective.comp ((B₀ i).immersive v hv)
  have hnorm (v) (hv : v ∈ (B₀ i).domain) : ell (φ v) = 1 := by
    change e (e.symm ((B₀ i).map v)) j₀ = 1
    rw [e.apply_symm_apply]
    exact (hpt v hv).1
  have hlevel (v) (hv : v ∈ (B₀ i).domain) : finrank ℝ (rightAt W₀ C₀ (φ v)) = r :=
    (installedGroupRightEquiv a (φ v)).finrank_eq.trans (hpt v hv).2.1
  have hK (q : (C₀).ker) (hq : q ≠ 0) : k ≤ finrank ℝ (kernelForm W₀ C₀ q).range := by
    obtain ⟨t,rfl⟩ := a.groupKernel.surjective q
    rw [a.groupForm]
    have hzero : a.groupKernel (0 : C.ker) = (0 : (C₀).ker) := a.groupKernel.map_zero
    exact hrank t (fun ht => hq ((congrArg (fun q : C.ker => a.groupKernel q) ht).trans hzero))
  obtain ⟨O,hO,ho,hd,ht⟩ := exists_open_independent_projective_direction_tuples W₀ C₀ hW hsq
    installedHeld_symm J k hsingle hdouble hK (B₀ i).domain (B₀ i).isOpen_domain hne φ
    (fun v hv => (hφ v hv).contDiffAt.contDiffWithinAt) hi ell hnorm hlevel G hleft hright
  refine ⟨O,hO,ho,hd,?_⟩
  intro z hz
  obtain ⟨hmem,hinj,L,R,hL,hR⟩ := ht z hz
  choose Λ hΛ he using fun g => installed_schurFailure_witness a P (φ (z g)) (L g) (R g) (hpt _ (hmem g)).2.2
  exact ⟨hinj,L,R,Λ,hL,hR,fun g => ⟨hΛ g,he g⟩⟩

end CriticalEmbedding.SignedPencils.P03
