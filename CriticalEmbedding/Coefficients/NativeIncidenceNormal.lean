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
  apply LinearMap.ext
  intro w
  change scalarIncidenceVariation row l r (seed.normalVelocity a x v) w=t w
  rw [hv',scalarIncidenceVariation_apply]
  exact (Finset.sum_congr rfl fun i _ => congrArg (fun q : ℝ => row i w*q) (hv i)).trans (hc w)

set_option synthInstance.maxHeartbeats 80000 in
/-- The derivative with only the coefficient parameter varied, expressed
in the fixed coordinates of the same equation space. -/
theorem fixedMarkProfile_parameter_derivative (a v : Par)
    (row : OldLine n → Frm →L[ℝ] ℝ) (l : Nrm x) (r : OldLine n → FourEnergy) :
    fderiv ℝ (fun p : Par => fixedMarkProfile seed x p (fun i => (row i).toLinearMap) l r) a v =
      dualEntries (2*n-1) (seed.movedReading a x (fun i => (row i).toLinearMap) l r v) := by
  let S (p : Par) : Frm := fixedMarkProfile seed x p (fun i => (row i).toLinearMap) l r
  have smooth : ContDiffOn ℝ ∞ S univ :=
    fixedMarkProfile_smooth (n := n) (M := M) (f := f) seed x (p := fun p : Par => p)
      (l := fun _ => l) (r := fun i _ => r i) (row := fun i _ => row i)
      contDiff_id.contDiffOn contDiffOn_const
      (fun _ => contDiffOn_const) (fun _ => contDiffOn_const)
  have ds : DifferentiableAt ℝ S a :=
    (smooth.contDiffAt (isOpen_univ.mem_nhds (mem_univ a))).differentiableAt (by simp)
  have path : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have base : HasFDerivAt S (fderiv ℝ S a) (a + (0 : ℝ) • v) := by
    have h0 : a + (0 : ℝ) • v = a := by ext i w; simp
    rw [h0]
    exact ds.hasFDerivAt
  have hcomp : HasDerivAt (S ∘ fun t : ℝ => a + t • v) (fderiv ℝ S a v) 0 :=
    base.comp_hasDerivAt 0 path
  exact hcomp.unique (fixedMarkProfile_ray seed x a v (fun i => (row i).toLinearMap) l r)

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

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
  (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (pulse : Icc lo hi)

/-- Parameter derivative of the actual local held section. -/
def originalParameterDerivative (a : NormalCoefficientParameters n)
    (fr : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n)
    (u : (Fin (n/20) → ℝ) × normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) : Par →ₗ[ℝ] Frm :=
  (fderiv ℝ (fun p : Par => markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed D raw z sf ds b lo hi x pulse p fr u) a).toLinearMap

/-- Mark derivative before quotienting out the nonzero left representative. -/
def originalMarkDerivative (a : NormalCoefficientParameters n)
    (fr : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n)
    (u : (Fin (n/20) → ℝ) × normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) : Ang×Nrm x →ₗ[ℝ] Frm :=
  (fderiv ℝ (markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed D raw z sf ds b lo hi x pulse a fr) u).toLinearMap

theorem originalParameterDerivative_onto (a : Par)
    (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (u : Ang×Nrm x) (hu : u.2≠0)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (detect : ∀ w : Frm,
      (∀ i,frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i (extChartAt Iₘ x x,u.1,pulse.val) w=0) → w=0) :
    Surjective (originalParameterDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed x D raw z sf ds b lo hi pulse a fr u) := by
  exact fixedMarkProfile_parameter_onto seed x a
    (fun i => frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i (extChartAt Iₘ x x,u.1,pulse.val))
    u.2 hu (integerEnergyValue z.oldRows (fun j => (u.1 j : Real.Angle)))
    (fun _ => (fourHarmonic_energy_coordinates accelerationEnergyCoordinates).1 _) rank detect

set_option synthInstance.maxHeartbeats 80000 in
/-- The joint equation derivative splits into these exact parameter and
mark derivatives. Thus the kernel used in IncidenceNormal is the actual
tangent equation, not a dimensionally similar surrogate. -/
theorem original_joint_derivative (a : Par)
    (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (u : Ang×Nrm x)
    (smooth : DifferentiableAt ℝ
      (fun q : Par×(Ang×Nrm x) => markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed D raw z sf ds b lo hi x pulse q.1 fr q.2) (a,u)) :
    (fderiv ℝ (fun q : Par×(Ang×Nrm x) =>
      markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed D raw z sf ds b lo hi x pulse q.1 fr q.2) (a,u)).toLinearMap =
      IncidenceNormal.joint
        (originalParameterDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed x D raw z sf ds b lo hi pulse a fr u)
        (originalMarkDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed x D raw z sf ds b lo hi pulse a fr u) := by
  let S (q : Par×(Ang×Nrm x)) : Frm := markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed D raw z sf ds b lo hi x pulse q.1 fr q.2
  let L : Par×(Ang×Nrm x) →L[ℝ] Frm := fderiv ℝ S (a,u)
  have hS : HasFDerivAt S L (a, u) := smooth.hasFDerivAt
  have hleft := HasFDerivAt.comp a hS (hasFDerivAt_prodMk_left (𝕜 := ℝ) a u)
  have left : fderiv ℝ (fun p : Par => S (p, u)) a = L.comp (ContinuousLinearMap.inl ℝ Par (Ang × Nrm x)) :=
    hleft.fderiv
  have hright := HasFDerivAt.comp u hS (hasFDerivAt_prodMk_right (𝕜 := ℝ) a u)
  have right : fderiv ℝ (fun v : Ang × Nrm x => S (a, v)) u = L.comp (ContinuousLinearMap.inr ℝ Par (Ang × Nrm x)) :=
    hright.fderiv
  apply LinearMap.ext
  intro q
  change L q=(fderiv ℝ (fun p : Par => S (p,u)) a) q.1+(fderiv ℝ (fun v : Ang×Nrm x => S (a,v)) u) q.2
  rw [left,right]
  change L q=L (q.1,0)+L (0,q.2)
  have pair : q=(q.1,0)+(0,q.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  exact (congrArg (fun p : Par×(Ang×Nrm x) => L p) pair).trans (L.map_add _ _)

/-- At an actual simple root the entire mark kernel is its radial line.
The criterion uses all curves in the original moving held kernel. -/
theorem originalMarkDerivative_ker (a : Par) (u : Ang×Nrm x)
    (root : fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u)
    (simple : ∀ v : Ang×Nrm x,
      heldRootDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u v →
      v.1=0 ∧ v.2∈Submodule.span ℝ {u.2})
    (U : Set Host) (ho : IsOpen U) (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (hs : ∀ i,ContDiffOn ℝ ∞ (fr i) U)
    (hy : (extChartAt Iₘ x x,u.1,pulse.val)∈U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧
      Submodule.span ℝ (range fun i => fr i y)=
        (nativeIntegerHeldChart (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
          (code := code) b x D raw z m ρ θ d ds δ C ε y).ker)
    (hr : ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i) U) :
    (originalMarkDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed x D raw z sf ds b lo hi pulse a fr u).ker=
      Submodule.span ℝ {(0,u.2)} := by
  let S : Ang×Nrm x → Frm := markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed D raw z sf ds b lo hi x pulse a fr
  let mark (v : Ang×Nrm x) : Host := (extChartAt Iₘ x x,v.1,pulse.val)
  have hm : ContDiff ℝ ∞ mark := contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)
  have op : IsOpen (mark ⁻¹' U) := ho.preimage hm.continuous
  have hS : ContDiffOn ℝ ∞ S (mark ⁻¹' U) :=
    fixedMarkProfile_smooth (n := n) (M := M) (f := f) seed x
      (p := fun _ : Ang×Nrm x => a) (l := fun v => v.2)
      (r := fun i v => integerEnergyValue z.oldRows (fun j => (v.1 j : Real.Angle)) i)
      (row := fun i v => frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i (mark v))
      contDiffOn_const contDiff_snd.contDiffOn
      (fun i => ((integerEnergyValue_lift_smooth z.oldRows i).comp contDiff_fst).contDiffOn)
      (fun i => (hr i).comp hm.contDiffOn (fun _ h => h))
  have dz : DifferentiableAt ℝ S u := (hS.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
  have zero : S u=0 := fixedSlowRoot.frame_zero (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b
    lo hi ε δ C x pulse a u.1 u.2 fr (ker _ hy).2 root
  apply IncidenceNormal.mark_ker_eq_radial (originalMarkDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    seed x D raw z sf ds b lo hi pulse a fr u) u.2
  · exact markedFrameSection_radial (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed D raw z sf ds b lo hi x pulse fr zero dz
  · intro v hv
    exact simple v ((heldRootDirection_iff_markedFrameSection_fderiv (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b
      lo hi ε δ C x pulse root U ho fr hs hy ker hr).mpr hv)

/-- The original normal quotient, with the exact projective codimension.
The only geometric assumptions are the actual immersion, native frame
data and the stated simple root on the rank-three coefficient chart. -/
theorem original_incidence_normal_dimension (hn : 1≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (a : Par) (u : Ang×Nrm x) (hu : u.2≠0)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (root : fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u)
    (simple : ∀ v : Ang×Nrm x,
      heldRootDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u v →
      v.1=0 ∧ v.2∈Submodule.span ℝ {u.2})
    (U : Set Host) (ho : IsOpen U) (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (hs : ∀ i,ContDiffOn ℝ ∞ (fr i) U)
    (hy : (extChartAt Iₘ x x,u.1,pulse.val)∈U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧
      Submodule.span ℝ (range fun i => fr i y)=
        (nativeIntegerHeldChart (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
          (code := code) b x D raw z m ρ θ d ds δ C ε y).ker)
    (hr : ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i) U)
    (detect : ∀ w : Frm,
      (∀ i,frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i (extChartAt Iₘ x x,u.1,pulse.val) w=0) → w=0) :
    let A := originalParameterDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed x D raw z sf ds b lo hi pulse a fr u
    let B := originalMarkDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed x D raw z sf ds b lo hi pulse a fr u
    Module.finrank ℝ (Par ⧸ IncidenceNormal.projectedTangent A B)=n+1-n/20 := by
  intro A B
  have onto : Surjective A := originalParameterDerivative_onto (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed x D raw z sf ds b lo hi pulse a fr u hu rank detect
  have hker : B.ker=Submodule.span ℝ {(0,u.2)} := originalMarkDerivative_ker (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse
    a u root simple U ho fr hs hy ker hr
  have radial : B (0,u.2)=0 := by
    change (0,u.2)∈B.ker
    rw [hker]
    exact Submodule.subset_span (mem_singleton _)
  have simple' (v : Ang×Nrm x) (hv : B v=0) : v.1=0 ∧ v.2∈Submodule.span ℝ {u.2} := by
    have mem : v∈B.ker := hv
    rw [hker] at mem
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    have first : c • (0 : Ang)=v.1 := congrArg Prod.fst hc
    have second : c • u.2=v.2 := congrArg Prod.snd hc
    exact ⟨first.symm.trans (smul_zero _),Submodule.mem_span_singleton.mpr ⟨c,second⟩⟩
  have angleDim : Module.finrank ℝ Ang=n/20 := by simp only [Module.finrank_fin_fun]
  have leftDim : Module.finrank ℝ (Nrm x)=n-1 :=
    referenceHorizontalNormal_finrank (I := Iₘ) f (by simp [CriticalEmbedding.E]) x hiRef
  have frameDim : Module.finrank ℝ Frm=2*n-1 := by simp only [Module.finrank_fin_fun]
  exact IncidenceNormal.original_normal_codimension A B onto u.2 hu radial simple' n hn
    angleDim leftDim frameDim

/-- Native C05 frame production supplies all local hypotheses and the
full-row detector at once, while preserving the original root and point. -/
theorem NativeOptionalFramesOn.simple_root_normal (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (a : Par) (u : Ang×Nrm x) (hu : u.2≠0)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (root : fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u)
    (simple : ∀ v : Ang×Nrm x,
      heldRootDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u v →
      v.1=0 ∧ v.2∈Submodule.span ℝ {u.2}) :
    ∃ fr : Fin (2*n-1) → Host → StressCoordinateModel n,
      let A := originalParameterDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        seed x D raw z sf ds b lo hi pulse a fr u
      let B := originalMarkDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        seed x D raw z sf ds b lo hi pulse a fr u
      Surjective A ∧ B.ker=Submodule.span ℝ {(0,u.2)} ∧
        Module.finrank ℝ (Par ⧸ IncidenceNormal.projectedTangent A B)=n+1-n/20 := by
  obtain ⟨U,ho,hy,_,fr,hs,ker,hr,_,span,_,_,_⟩ :=
    frames x x (mem_extChartAt_source (I := Iₘ) x) u.1 pulse
  have count : (31*n+9)/10≤(Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
    omega
  let foot : Host := (extChartAt Iₘ x x,u.1,pulse.val)
  let row (i : OldLine n) : Frm →L[ℝ] ℝ := frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i foot
  have detect (w : Frm) (hw : ∀ i,row i w=0) : w=0 :=
    detect_of_span (fun i => (row i).toLinearMap) Finset.univ (span _ count) w (fun i => hw i.val)
  refine ⟨fr,originalParameterDerivative_onto (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed x D raw z sf ds b lo hi pulse a fr u hu rank detect,?_,?_⟩
  · exact originalMarkDerivative_ker (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse
      a u root simple U ho fr hs hy ker hr
  · exact original_incidence_normal_dimension (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse
      (by omega) hiRef a u hu rank root simple U ho fr hs hy ker hr detect

#print axioms UnitReferenceSeed.movedReading_onto
#print axioms originalParameterDerivative_onto
#print axioms original_joint_derivative
#print axioms original_incidence_normal_dimension
#print axioms NativeOptionalFramesOn.simple_root_normal

end CriticalEmbedding.Coefficients.FlagStarRows


