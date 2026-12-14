import CriticalEmbedding.Coefficients.NativePencilOpening
import CriticalEmbedding.NewBatch01.ActualHosts.Projective
import CriticalEmbedding.NewBatch01.Continuation.ProjectivePencil

/-! Ambient ordinary charts for the angular pencil of a winning material
group. The direction variable ranges over the full normalized cotangent
hyperplane. Both angular labels in the mixed test are physical covectors. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

section Projective

variable {X Y K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]

/-- Include the radial coefficient explicitly, using the selected
direction as its section. The free variables are the full pivot kernel. -/
def originalAngularChart (piv : CubicWitnessPivot X ℝ) (u : X) (hu : piv.read u=1) :
    (ℝ×piv.read.ker) ≃L[ℝ] X :=
  let e : (ℝ×piv.read.ker) ≃ₗ[ℝ] X := {
    toFun := fun s => s.1 • u+(s.2:X)
    invFun := fun x => (piv.read x,⟨x-piv.read x • u,by simp [hu]⟩)
    left_inv := by
      rintro ⟨t,v⟩
      have hzero : piv.read (v:X)=0 := v.property
      apply Prod.ext
      · simp [hu,hzero]
      · apply Subtype.ext
        simp [hu,hzero]
    right_inv := by
      intro x
      change piv.read x • u + (x-piv.read x • u)=x
      abel
    map_add' := by
      rintro ⟨t,v⟩ ⟨t',v'⟩
      change (t+t') • u+((v+v':piv.read.ker):X)=(t • u+(v:X))+(t' • u+(v':X))
      simp only [add_smul,Submodule.coe_add]
      abel
    map_smul' := by
      rintro a ⟨t,v⟩
      change (a*t) • u+((a • v:piv.read.ker):X)=a • (t • u+(v:X))
      simp only [Submodule.coe_smul,smul_add,smul_smul] }
  e.toContinuousLinearEquiv

theorem originalAngularChart_affine (piv : CubicWitnessPivot X ℝ) (u : X) (hu : piv.read u=1)
    (x : piv.read.ker) : originalAngularChart piv u hu (1,x)=u+(x:X) := by
  change (1:ℝ) • u+(x:X)=_
  rw [one_smul]

variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance signedHostFormGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] K)

local notation "Coord" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "Op" => originalDirectionOperator W C
local notation:max "Display" r:arg d:arg => (RectPivotData (r-2) 2 2 × (Fin d → ℝ))

/-- A closed neighborhood in an analytic chart of the whole ordinary
sheet. The same finite list tests every normalized physical quadratic. -/
def OriginalOrdinaryJetAt {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (r : ℕ) (co : (ℝ×U) ≃L[ℝ] Y) (ordinary : Set U) (domain : Set U) (x : U) : Prop :=
  ∃ d : ℕ,∃ H : OpenPartialHomeomorph (Display r d) ordinary,∃ z : Display r d,∃ rad : ℝ,
    ∃ menu : Finset (ℕ×Display r d),∃ order : ℕ,∃ price : ℝ,
      finrank ℝ (Display r d)+5=finrank ℝ Y ∧ 0 < rad ∧ z∈H.source ∧ (H z).val=x ∧
      IsCompact (Metric.closedBall z rad) ∧ Metric.closedBall z rad⊆H.source ∧
      (∀ t∈Metric.closedBall z rad,(H t).val∈domain) ∧
      AnalyticOnNhd ℝ (fun t => (H t).val) H.source ∧ 0<price ∧
      ∀ Q : QuadraticForm ℝ Y,homogeneousCoefficientNorm (Q.comp co.toLinearMap)=1 →
        ∀ t∈Metric.closedBall z rad,∃ m∈menu,m.1≤order ∧
          price < |iteratedFDeriv ℝ m.1 (fun v => Q (co (1,(H v).val))) t (fun _ => m.2)|

private theorem ordinary_two_quadratic_tests {P : Type*} [TopologicalSpace P]
    (co : P → Y) (O : Set P)
    (singles : ∀ G : Set P,IsOpen G → (G∩O).Nonempty → ∀ Q : QuadraticForm ℝ Y,Q≠0 →
      ∃ p∈G∩O,Q (co p)≠0)
    (G G' : Set P) (g : IsOpen G) (g' : IsOpen G') (hit : (G∩O).Nonempty) (hit' : (G'∩O).Nonempty)
    (B : QuadraticMap ℝ Y (QuadraticForm ℝ Y)) (nz : B≠0) :
    ∃ p∈G∩O,∃ p'∈G'∩O,B (co p) (co p')≠0 := by
  obtain ⟨x,hx⟩ : ∃ x,B x≠0 := by
    by_contra! h
    exact nz (DFunLike.ext _ _ h)
  obtain ⟨y,hy⟩ : ∃ y,B x y≠0 := by
    by_contra! h
    exact hx (DFunLike.ext _ _ h)
  let ev : QuadraticForm ℝ Y →ₗ[ℝ] ℝ := {
    toFun := fun Q => Q y
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have neQ : ev.compQuadraticMap B≠0 := fun hz => hy (DFunLike.congr_fun hz x)
  obtain ⟨p,pm,pv⟩ := singles G g hit _ neQ
  have neB : B (co p)≠0 := fun hz => pv (DFunLike.congr_fun hz y)
  obtain ⟨p',pm',pv'⟩ := singles G' g' hit' _ neB
  exact ⟨p,pm,p',pm',pv'⟩

private theorem normalSurjectionAlongEquiv
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : X →L[ℝ] X →L[ℝ] V) (co : X ≃L[ℝ] Y) (plane : Submodule ℝ X)
    (R S : X →L[ℝ] V) (eq : R = S)
    (onto : Surjective ((rankQNormalBlock S).comp (A.comp plane.subtypeL))) :
    Surjective ((rankQNormalBlock R).comp (A.comp co.symm.toContinuousLinearMap)) := by
  subst R
  intro t
  obtain ⟨w,hw⟩ := onto t
  refine ⟨co (w:X),?_⟩
  change rankQNormalBlock S (A (co.symm (co (w:X))))=t
  rw [co.symm_apply_apply]
  exact hw

/-- Restrict the two homogeneous pencil tests and the finite jet menu
to the same guarded open set. Only the equality of ordinary sets is used. -/
private theorem quadraticProjectiveWindow
    {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {r : ℕ} (hr : 4≤r) (L : Y →L[ℝ] X →L[ℝ] V) (chart : (ℝ × P) ≃L[ℝ] Y)
    (sr : finrank ℝ X=finrank ℝ V) (hcor : finrank ℝ (L (chart (1,0))).ker=r)
    (hN : Surjective ((rankQNormalBlock (L (chart (1,0)))).comp L))
    (guard : Set P) (opGuard : IsOpen guard) (center : 0∈guard)
    (ordinary : Set P) (sets : {p : P | finrank ℝ (L (chart (1,p))).ker=2} = ordinary) :
    ∃ U : Set P,IsOpen U ∧ 0∈U ∧ U⊆guard ∧ (0:P)∈closure (U∩ordinary) ∧
      (∀ x∈U∩ordinary,OriginalOrdinaryJetAt r chart ordinary U x) ∧
      (∀ O : Set P,IsOpen O → (O∩(U∩ordinary)).Nonempty →
        ∀ Q : QuadraticForm ℝ Y,Q≠0 → ∃ p∈O∩(U∩ordinary),Q (chart (1,p))≠0) ∧
      ∀ O O' : Set P,IsOpen O → IsOpen O' →
        (O∩(U∩ordinary)).Nonempty → (O'∩(U∩ordinary)).Nonempty →
        ∀ B : QuadraticMap ℝ Y (QuadraticForm ℝ Y),B≠0 →
          ∃ p∈O∩(U∩ordinary),∃ p'∈O'∩(U∩ordinary),B (chart (1,p)) (chart (1,p'))≠0 := by
  classical
  obtain ⟨d,J,oJ,zJ,dim,acc,jets⟩ := exists_homogeneous_pencil_host_jet_floor hr L chart sr hcor hN
  obtain ⟨V,oV,zV,tests⟩ := ordinary_test_of_homogeneous_square_pencil hr L chart sr hcor hN
  let U := (J∩V)∩guard
  have oU : IsOpen U := (oJ.inter oV).inter opGuard
  have zU : (0:P)∈U := ⟨⟨zJ,zV⟩,center⟩
  let old := {p : P | finrank ℝ (L (chart (1,p))).ker=2}
  change old=ordinary at sets
  change (0:P)∈closure old at acc
  have hitO : (0:P)∈closure (U∩ordinary) := by
    rw [sets,mem_closure_iff] at acc
    rw [mem_closure_iff]
    intro O hO h₀
    obtain ⟨p,⟨hp,inU⟩,ord⟩ := acc (O∩U) (hO.inter oU) ⟨h₀,zU⟩
    exact ⟨p,hp,inU,ord⟩
  have single (O : Set P) (oO : IsOpen O) (hit : (O∩(U∩ordinary)).Nonempty)
      (Q : QuadraticForm ℝ Y) (nz : Q≠0) : ∃ p∈O∩(U∩ordinary),Q (chart (1,p))≠0 := by
    obtain ⟨x,hx,hU,ord⟩ := hit
    have oldx : x∈old := sets.symm ▸ ord
    obtain ⟨p,hp,ordinaryP,nonzero⟩ := tests (O∩U) (oO.inter oU) ⟨x,⟨⟨hx,hU⟩,hU.1.2⟩,oldx⟩ Q nz
    exact ⟨p,⟨hp.1.1,hp.1.2,sets ▸ (show p∈old from ordinaryP)⟩,nonzero⟩
  refine ⟨U,oU,zU,fun _ h => h.2,hitO,?_,single,ordinary_two_quadratic_tests (fun p => chart (1,p)) _ single⟩
  intro x hx
  have oldx : x∈old := sets.symm ▸ hx.2
  obtain ⟨H,z,rad,menu,N,c,hrad,hz,atx,_,sub,_,regular,cp,floors⟩ := jets x hx.1.1.1 oldx
  let F := H.transHomeomorph (Homeomorph.setCongr sets)
  have atx' : (F z).val=x := atx
  have insideU : (F z).val ∈ U := atx'.symm ▸ hx.1
  have nearU : ∀ᶠ v in 𝓝 z, (F v).val ∈ U := (continuous_subtype_val.continuousAt.comp (F.continuousAt hz)).eventually
    (oU.mem_nhds insideU)
  obtain ⟨η,hη,neighborhood⟩ := Metric.mem_nhds_iff.mp nearU
  let rad' := min rad η/2
  have pos : 0 < rad' := half_pos (lt_min hrad hη)
  have smaller : rad'≤rad := (half_le_self (lt_min hrad hη).le).trans (min_le_left _ _)
  have strict : rad'<η := (half_lt_self (lt_min hrad hη)).trans_le (min_le_right _ _)
  have into := Metric.closedBall_subset_closedBall (x := z) smaller
  exact ⟨d,F,z,rad',menu,N,c,dim,pos,hz,atx',isCompact_closedBall z _,into.trans sub,
    fun t ht => neighborhood (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp ht).trans_lt strict)),
    regular,cp,fun Q hQ t ht => floors Q hQ t (into ht)⟩

/-- Start with any genuine surjective Schur normal on a permitted
variation subspace. The high and ordinary nullities, the two tests and
the finite jet list refer to the entire original pencil. -/
theorem original_quadratic_host (piv : CubicWitnessPivot X ℝ) (u : X) (hu : piv.read u=1)
    (co : X ≃L[ℝ] Y) (plane : Submodule ℝ X)
    (square : finrank ℝ C.ker=finrank ℝ X) {r : ℕ} (hr : 4≤r)
    (rank : finrank ℝ (rightAt W C u)=r) (onto : Surjective (intrinsicTerminalSchur W plane C u))
    (guard : Set piv.read.ker) (opGuard : IsOpen guard) (center : 0∈guard) :
    let chart := (originalAngularChart piv u hu).trans co
    let ordinary := {p : piv.read.ker | finrank ℝ (rightAt W C (u+(p:X)))=2}
    ∃ U : Set piv.read.ker,IsOpen U ∧ 0∈U ∧ U⊆guard ∧ (0:piv.read.ker)∈closure (U∩ordinary) ∧
      (∀ x∈U∩ordinary,OriginalOrdinaryJetAt r chart ordinary U x) ∧
      (∀ O : Set piv.read.ker,IsOpen O → (O∩(U∩ordinary)).Nonempty →
        ∀ Q : QuadraticForm ℝ Y,Q≠0 → ∃ p∈O∩(U∩ordinary),Q (chart (1,p))≠0) ∧
      ∀ O O' : Set piv.read.ker,IsOpen O → IsOpen O' →
        (O∩(U∩ordinary)).Nonempty → (O'∩(U∩ordinary)).Nonempty →
        ∀ B : QuadraticMap ℝ Y (QuadraticForm ℝ Y),B≠0 →
          ∃ p∈O∩(U∩ordinary),∃ p'∈O'∩(U∩ordinary),B (chart (1,p)) (chart (1,p'))≠0 := by
  classical
  intro chart ordinary
  let L : Y →L[ℝ] X →L[ℝ] Coord := (Op).comp co.symm.toContinuousLinearMap
  have pull (p : piv.read.ker) : L (chart (1,p))=Op (u+(p:X)) := by
    change Op (co.symm (co (originalAngularChart piv u hu (1,p))))=_
    rw [co.symm_apply_apply,originalAngularChart_affine]
  have radial : L (chart (1,0))=Op u := by simpa only [Submodule.coe_zero,add_zero] using pull 0
  have rk (p : piv.read.ker) : (L (chart (1,p))).ker=rightAt W C (u+(p:X)) := by
    rw [pull,originalDirectionOperator_ker]
  have sr : finrank ℝ X=finrank ℝ Coord :=
    square.symm.trans (Subspace.dual_finrank_eq.symm.trans (cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)).finrank_eq)
  have hcor : finrank ℝ (L (chart (1,0))).ker=r := by rw [radial,originalDirectionOperator_ker,rank]
  have hN := normalSurjectionAlongEquiv (Op) co plane _ (Op u) radial
    ((original_schur_normal_onto_iff W C square plane u).mpr onto)
  refine quadraticProjectiveWindow hr L chart sr hcor hN guard opGuard center ordinary ?_
  ext p
  change finrank ℝ (L (chart (1,p))).ker=2 ↔ _
  rw [rk]
  rfl

end Projective
#print axioms original_quadratic_host

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
