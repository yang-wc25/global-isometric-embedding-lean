import CriticalEmbedding.Coefficients.SimpleRootNeighborhood
import CriticalEmbedding.Coefficients.IncidenceNormalQuotient

/-!
# Normal quotients of the original held incidence

Every derivative below belongs to the original coefficient sphere chart
and to a genuine smooth frame of the measured held kernel. The parameter
derivative is proved onto using rank-three sphere tangents. The radial
mark kernel is removed algebraically, so that the projective codimension
contains exactly one subtraction for the left representative.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Frm" => (Fin (2*n-1) → ℝ)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (x : M)

/-- Surjectivity uses tangent vectors to the very sphere matrices at a,
then lifts those vectors through the original global finite parameter.
No independent normal coefficient family is introduced. -/
theorem UnitReferenceSeed.movedReading_onto (a : Par)
    (row : OldLine n → Module.Dual ℝ Frm) (l : Nrm x) (hl : l≠0)
    (r : OldLine n → FourEnergy) (hr : ∀ i,r i≠0)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (detect : ∀ w : Frm,(∀ i,row i w=0) → w=0) :
    Surjective (seed.movedReading a x row l r) := by
  intro t
  obtain ⟨c,hc⟩ := exists_tensor_sum_of_detects row detect t
  choose H ht hv using fun i => exists_rank_three_scalar_reading
    (seed.parameterNormal x (a i)) l hl (r i) (hr i)
    (seed.moved_normal_rank a x i (rank i)) (c i)
  obtain ⟨v,hv'⟩ := seed.normalVelocity_lifts a x H (fun i _ => ht i)
  refine ⟨v,?_⟩
  ext w
  change scalarIncidenceVariation row l r (seed.normalVelocity a x v) w=t w
  rw [hv',scalarIncidenceVariation_apply]
  exact (Finset.sum_congr rfl fun i _ => congrArg (fun q : ℝ => row i w*q) (hv i)).trans (hc w)

/-- The derivative with only the coefficient parameter varied, expressed
in the fixed coordinates of the same equation space. -/
theorem fixedMarkProfile_parameter_derivative (a v : Par)
    (row : OldLine n → Frm →L[ℝ] ℝ) (l : Nrm x) (r : OldLine n → FourEnergy) :
    fderiv ℝ (fun p : Par => fixedMarkProfile seed x p (fun i => (row i).toLinearMap) l r) a v =
      dualEntries (2*n-1) (seed.movedReading a x (fun i => (row i).toLinearMap) l r v) := by
  let S (p : Par) := fixedMarkProfile seed x p (fun i => (row i).toLinearMap) l r
  have smooth : ContDiffOn ℝ ∞ S univ :=
    fixedMarkProfile_smooth seed x contDiff_id.contDiffOn contDiffOn_const
      (fun _ => contDiffOn_const) (fun _ => contDiffOn_const)
  have ds : DifferentiableAt ℝ S a :=
    (smooth.contDiffAt (isOpen_univ.mem_nhds (mem_univ a))).differentiableAt (by simp)
  have path : HasDerivAt (fun t : ℝ => a+t•v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add a
  have base : HasFDerivAt S (fderiv ℝ S a) (a+(0:ℝ)•v) := by
    simpa only [zero_smul,add_zero] using ds.hasFDerivAt
  exact (base.comp_hasDerivAt 0 path).unique
    (fixedMarkProfile_ray seed x a v (fun i => (row i).toLinearMap) l r)

theorem fixedMarkProfile_parameter_onto (a : Par)
    (row : OldLine n → Frm →L[ℝ] ℝ) (l : Nrm x) (hl : l≠0)
    (r : OldLine n → FourEnergy) (hr : ∀ i,r i≠0)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (detect : ∀ w : Frm,(∀ i,row i w=0) → w=0) :
    Surjective (fderiv ℝ (fun p : Par => fixedMarkProfile seed x p (fun i => (row i).toLinearMap) l r) a) := by
  intro t
  obtain ⟨v,hv⟩ := seed.movedReading_onto x a (fun i => (row i).toLinearMap) l hl r hr rank detect
    ((dualEntries (2*n-1)).symm t)
  refine ⟨v,?_⟩
  rw [fixedMarkProfile_parameter_derivative seed x a v row l r,hv]
  exact (dualEntries (2*n-1)).apply_symm_apply t

variable (D : NativeInventory Iₘ M n pos) {Nmin : Fin 2 → ℕ}
  (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric Iₘ ∞ (CriticalEmbedding.E n) (TangentSpace Iₘ : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (pulse : Icc lo hi)

/-- Parameter derivative of the actual local held section. -/
def originalParameterDerivative (a : Par)
    (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (u : Ang×Nrm x) : Par →ₗ[ℝ] Frm :=
  (fderiv ℝ (fun p : Par => markedFrameSection seed D raw z sf ds b lo hi x pulse p fr u) a).toLinearMap

/-- Mark derivative before quotienting out the nonzero left representative. -/
def originalMarkDerivative (a : Par)
    (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (u : Ang×Nrm x) : Ang×Nrm x →ₗ[ℝ] Frm :=
  (fderiv ℝ (markedFrameSection seed D raw z sf ds b lo hi x pulse a fr) u).toLinearMap

theorem originalParameterDerivative_onto (a : Par)
    (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (u : Ang×Nrm x) (hu : u.2≠0)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (detect : ∀ w : Frm,
      (∀ i,frameOptionalRow D raw z sf ds b x fr i (extChartAt Iₘ x x,u.1,pulse.val) w=0) → w=0) :
    Surjective (originalParameterDerivative seed x D raw z sf ds b lo hi pulse a fr u) := by
  exact fixedMarkProfile_parameter_onto seed x a
    (fun i => frameOptionalRow D raw z sf ds b x fr i (extChartAt Iₘ x x,u.1,pulse.val))
    u.2 hu (integerEnergyValue z.oldRows (fun j => (u.1 j : Real.Angle)))
    (fun _ => (fourHarmonic_energy_coordinates accelerationEnergyCoordinates).1 _) rank detect

/-- The joint equation derivative splits into these exact parameter and
mark derivatives. Thus the kernel used in IncidenceNormal is the actual
tangent equation, not a dimensionally similar surrogate. -/
theorem original_joint_derivative (a : Par)
    (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (u : Ang×Nrm x)
    (smooth : DifferentiableAt ℝ
      (fun q : Par×(Ang×Nrm x) => markedFrameSection seed D raw z sf ds b lo hi x pulse q.1 fr q.2) (a,u)) :
    (fderiv ℝ (fun q : Par×(Ang×Nrm x) =>
      markedFrameSection seed D raw z sf ds b lo hi x pulse q.1 fr q.2) (a,u)).toLinearMap =
      IncidenceNormal.joint
        (originalParameterDerivative seed x D raw z sf ds b lo hi pulse a fr u)
        (originalMarkDerivative seed x D raw z sf ds b lo hi pulse a fr u) := by
  let S (q : Par×(Ang×Nrm x)) := markedFrameSection seed D raw z sf ds b lo hi x pulse q.1 fr q.2
  let L := fderiv ℝ S (a,u)
  have left : fderiv ℝ (fun p : Par => S (p,u)) a=L.comp (ContinuousLinearMap.inl ℝ Par (Ang×Nrm x)) :=
    (smooth.hasFDerivAt.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a u)).fderiv
  have right : fderiv ℝ (fun v : Ang×Nrm x => S (a,v)) u=L.comp (ContinuousLinearMap.inr ℝ Par (Ang×Nrm x)) :=
    (smooth.hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) a u)).fderiv
  ext q
  change L q=(fderiv ℝ (fun p : Par => S (p,u)) a) q.1+(fderiv ℝ (fun v : Ang×Nrm x => S (a,v)) u) q.2
  rw [left,right]
  change L q=L (q.1,0)+L (0,q.2)
  rw [← map_add]
  congr 1
  exact Prod.ext (add_zero _) (zero_add _)

/-- At an actual simple root the entire mark kernel is its radial line.
The criterion uses all curves in the original moving held kernel. -/
theorem originalMarkDerivative_ker (a : Par) (u : Ang×Nrm x)
    (root : fixedSlowRoot seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a u)
    (simple : ∀ v : Ang×Nrm x,
      heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a u v →
      v.1=0 ∧ v.2∈Submodule.span ℝ {u.2})
    (U : Set Host) (ho : IsOpen U) (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (hs : ∀ i,ContDiffOn ℝ ∞ (fr i) U)
    (hy : (extChartAt Iₘ x x,u.1,pulse.val)∈U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧
      Submodule.span ℝ (range fun i => fr i y)=
        (nativeIntegerHeldChart b x D raw z m ρ θ d ds δ C code ε y).ker)
    (hr : ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b x fr i) U) :
    (originalMarkDerivative seed x D raw z sf ds b lo hi pulse a fr u).ker=
      Submodule.span ℝ {(0,u.2)} := by
  let S := markedFrameSection seed D raw z sf ds b lo hi x pulse a fr
  let mark (v : Ang×Nrm x) : Host := (extChartAt Iₘ x x,v.1,pulse.val)
  have hm : ContDiff ℝ ∞ mark := contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)
  have op : IsOpen (mark ⁻¹' U) := ho.preimage hm.continuous
  have hS : ContDiffOn ℝ ∞ S (mark ⁻¹' U) :=
    fixedMarkProfile_smooth seed x contDiffOn_const contDiff_snd.contDiffOn
      (fun i => ((integerEnergyValue_lift_smooth z.oldRows i).comp contDiff_fst).contDiffOn)
      (fun i => (hr i).comp hm.contDiffOn (fun _ h => h))
  have dz := (hS.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
  have zero : S u=0 := fixedSlowRoot.frame_zero seed D raw z m ρ sf θ d ds b
    lo hi ε δ C code x pulse a u.1 u.2 fr (ker _ hy).2 root
  apply IncidenceNormal.mark_ker_eq_radial
  · exact markedFrameSection_radial seed D raw z sf ds b lo hi x pulse fr zero dz
  · intro v hv
    exact simple v ((heldRootDirection_iff_markedFrameSection_fderiv seed D raw z m ρ sf θ d ds b
      lo hi ε δ C code x pulse root U ho fr hs hy ker hr).mpr hv)

/-- The original normal quotient, with the exact projective codimension.
The only geometric assumptions are the actual immersion, native frame
data and the stated simple root on the rank-three coefficient chart. -/
theorem original_incidence_normal_dimension (hn : 1≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (a : Par) (u : Ang×Nrm x) (hu : u.2≠0)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (root : fixedSlowRoot seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a u)
    (simple : ∀ v : Ang×Nrm x,
      heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a u v →
      v.1=0 ∧ v.2∈Submodule.span ℝ {u.2})
    (U : Set Host) (ho : IsOpen U) (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (hs : ∀ i,ContDiffOn ℝ ∞ (fr i) U)
    (hy : (extChartAt Iₘ x x,u.1,pulse.val)∈U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧
      Submodule.span ℝ (range fun i => fr i y)=
        (nativeIntegerHeldChart b x D raw z m ρ θ d ds δ C code ε y).ker)
    (hr : ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b x fr i) U)
    (detect : ∀ w : Frm,
      (∀ i,frameOptionalRow D raw z sf ds b x fr i (extChartAt Iₘ x x,u.1,pulse.val) w=0) → w=0) :
    let A := originalParameterDerivative seed x D raw z sf ds b lo hi pulse a fr u
    let B := originalMarkDerivative seed x D raw z sf ds b lo hi pulse a fr u
    Module.finrank ℝ (Par ⧸ IncidenceNormal.projectedTangent A B)=n+1-n/20 := by
  intro A B
  have onto := originalParameterDerivative_onto seed x D raw z sf ds b lo hi pulse a fr u hu rank detect
  have hker := originalMarkDerivative_ker seed x D raw z m ρ sf θ d ds b lo hi ε δ C code pulse
    a u root simple U ho fr hs hy ker hr
  have radial : B (0,u.2)=0 := by
    change (0,u.2)∈B.ker
    rw [hker]
    exact Submodule.subset_span (mem_singleton _)
  have simple' (v : Ang×Nrm x) (hv : B v=0) : v.1=0 ∧ v.2∈Submodule.span ℝ {u.2} := by
    have mem : v∈B.ker := hv
    rw [hker] at mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    rw [← hc]
    exact ⟨smul_zero _,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩⟩
  exact IncidenceNormal.original_normal_codimension A B onto u.2 hu radial simple' n hn
    (Module.finrank_fin_fun ℝ) (referenceHorizontalNormal_finrank (I := Iₘ) f
      (by simp [CriticalEmbedding.E]) x hiRef) (Module.finrank_fin_fun ℝ)

/-- Native C05 frame production supplies all local hypotheses and the
full-row detector at once, while preserving the original root and point. -/
theorem NativeOptionalFramesOn.simple_root_normal (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (a : Par) (u : Ang×Nrm x) (hu : u.2≠0)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (root : fixedSlowRoot seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a u)
    (simple : ∀ v : Ang×Nrm x,
      heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a u v →
      v.1=0 ∧ v.2∈Submodule.span ℝ {u.2}) :
    ∃ fr : Fin (2*n-1) → Host → StressCoordinateModel n,
      let A := originalParameterDerivative seed x D raw z sf ds b lo hi pulse a fr u
      let B := originalMarkDerivative seed x D raw z sf ds b lo hi pulse a fr u
      Surjective A ∧ B.ker=Submodule.span ℝ {(0,u.2)} ∧
        Module.finrank ℝ (Par ⧸ IncidenceNormal.projectedTangent A B)=n+1-n/20 := by
  obtain ⟨U,ho,hy,_,fr,hs,ker,hr,_,span,_,_,_⟩ :=
    frames x x (mem_extChartAt_source (I := Iₘ) x) u.1 pulse
  have count : (31*n+9)/10≤(Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
    omega
  have detect (w : Frm)
      (hw : ∀ i,frameOptionalRow D raw z sf ds b x fr i (extChartAt Iₘ x x,u.1,pulse.val) w=0) : w=0 :=
    detect_of_span (fun i => (frameOptionalRow D raw z sf ds b x fr i
      (extChartAt Iₘ x x,u.1,pulse.val)).toLinearMap) Finset.univ
      (span _ count) w (fun i => hw i.val)
  refine ⟨fr,originalParameterDerivative_onto seed x D raw z sf ds b lo hi pulse a fr u hu rank detect,?_,?_⟩
  · exact originalMarkDerivative_ker seed x D raw z m ρ sf θ d ds b lo hi ε δ C code pulse
      a u root simple U ho fr hs hy ker hr
  · exact original_incidence_normal_dimension seed x D raw z m ρ sf θ d ds b lo hi ε δ C code pulse
      (by omega) hiRef a u hu rank root simple U ho fr hs hy ker hr detect

#print axioms UnitReferenceSeed.movedReading_onto
#print axioms originalParameterDerivative_onto
#print axioms original_joint_derivative
#print axioms original_incidence_normal_dimension
#print axioms NativeOptionalFramesOn.simple_root_normal

end CriticalEmbedding.Coefficients.FlagStarRows

