import CriticalEmbedding.Convergence.PhysicalAppendedPaidPair

/-! Motion of one actual measured angular mark in the raw state. Both
measurements use the same displaced frequency, including the radial factor.
The angular body need not be convex: only the raw coordinate is moved. -/
noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module MeasureTheory MeasureTheory.Measure
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch07.Sublevel
open scoped MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] mixedMarkHaar
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open MeasuredCluster
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
variable {n h m N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
variable {A S F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Yout" => CriticalEmbedding.E h
local notation "RawOut" => (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)
variable {f : M → CriticalEmbedding.E N} {B : Set A} {mat : A → M}
    {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))}

namespace ReferenceOutputRoom.SamplingTemplate

variable {i : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {packet : A → S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {angular : A → (CriticalEmbedding.E n) →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {σ : A → S} {sg : A → ℝ} {μ : B → ∀ d,Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d,Set (NativeMarkSource 96 d)} {ρ : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L ρ)
local notation "ProbeRaw" => (A × (Yout →L[ℝ] Yout)) ×
  ((S →L[ℝ] Yout) × (Model →L[ℝ] S →L[ℝ] Yout))

open Metric

private theorem marked_uniform_segment {Z P V : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K W : Set Z) (D₀ : Set P) (ck : IsCompact K) (cd : IsCompact D₀) (inside : W ⊆ K)
    (r : ℝ) (rp : 0 < r) (g : Z × P → V)
    (smooth : ∀ w : Z, (∃ v ∈ W, dist w v ≤ r) → ∀ p ∈ D₀, ContDiffAt ℝ ∞ g (w,p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Z, (∃ v ∈ W, dist w v ≤ r/4) →
      ∀ p ∈ D₀, ‖g (w,p)‖ ≤ C ∧
      ∀ w' : Z, (∃ v ∈ W, dist w' v ≤ r/4) →
        dist (g (w',p)) (g (w,p)) ≤ C*dist w' w := by
  let tube := {w : Z | ∃ v ∈ W, dist w v ≤ r/2}
  have compact : IsCompact (closure tube) := by
    have wide : IsCompact (Metric.cthickening (r/2) K) := ck.cthickening
    apply wide.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ wide.isClosed
    rintro w ⟨v,hv,near₀⟩
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ (inside hv) near₀
  let target := closure tube ×ˢ D₀
  have full : ∀ x ∈ target, ContDiffAt ℝ ∞ g x := by
    rintro ⟨w,p⟩ ⟨hw,hp⟩
    obtain ⟨u,⟨v,hv,fit⟩,close₀⟩ := Metric.mem_closure_iff.mp hw (r/2) (half_pos rp)
    exact smooth w ⟨v,hv,(dist_triangle _ u _).trans
      ((add_le_add close₀.le fit).trans_eq (add_halves r))⟩ p hp
  obtain ⟨A₀,value⟩ := (compact.prod cd).exists_bound_of_continuousOn
    (f:=g) (fun z hz => (full z hz).continuousAt.continuousWithinAt)
  obtain ⟨B₀,rate⟩ := (compact.prod cd).exists_bound_of_continuousOn
    (f:=fderiv ℝ g) (fun z hz => ((full z hz).fderiv_right (m:=0)
      (by simp)).continuousAt.continuousWithinAt)
  let C := max 0 (max A₀ (max B₀ ((2*A₀)/(r/4))))
  have cn : 0 ≤ C := le_max_left _ _
  have val : A₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have bnd : max B₀ ((2*A₀)/(r/4)) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,cn,?_⟩
  rintro w ⟨v,hv,near₀⟩ p hp
  have inner (w₁ : Z) (h : dist w₁ w ≤ r/4) : w₁ ∈ closure tube :=
    subset_closure ⟨v,hv,(dist_triangle _ w _).trans
      ((add_le_add h near₀).trans_eq (by ring))⟩
  have ws : w ∈ closedBall w (r/4) := Metric.mem_closedBall_self (by positivity)
  have here : ‖g (w,p)‖ ≤ A₀ := value (w,p) ⟨inner w (Metric.mem_closedBall.mp ws),hp⟩
  refine ⟨here.trans val,?_⟩
  rintro w' ⟨v',hv',near₁⟩
  by_cases local₀ : dist w' w ≤ r/4
  · let segment₀ := closedBall w (r/4) ×ˢ ({p} : Set P)
    have convex₀ : Convex ℝ segment₀ :=
      (convex_closedBall w (r/4)).prod (convex_singleton p)
    have sub : segment₀ ⊆ target := by
      rintro ⟨u,q⟩ ⟨hu,hq⟩
      exact ⟨inner u (Metric.mem_closedBall.mp hu),(Set.mem_singleton_iff.mp hq).symm ▸ hp⟩
    have estimate := convex₀.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (full z (sub hz)).differentiableAt (by simp))
      (fun z hz => (rate z (sub hz)).trans ((le_max_left _ _).trans bnd))
      (show (w,p) ∈ segment₀ from ⟨ws,rfl⟩)
      (show (w',p) ∈ segment₀ from ⟨Metric.mem_closedBall.mpr local₀,rfl⟩)
    rw [←dist_eq_norm,←dist_eq_norm] at estimate
    change dist (g (w',p)) (g (w,p)) ≤ C * max (dist w' w) (dist p p) at estimate
    simpa only [dist_self,max_eq_left (dist_nonneg : 0 ≤ dist w' w)] using estimate
  · have there : ‖g (w',p)‖ ≤ A₀ := value (w',p)
      ⟨subset_closure ⟨v',hv',near₁.trans (by linarith only [rp])⟩,hp⟩
    have far : 2*A₀ ≤ C*(r/4) :=
      (div_le_iff₀ (by positivity : 0 < r/4)).mp ((le_max_right _ _).trans bnd)
    exact (dist_le_norm_add_norm _ _).trans ((add_le_add there here).trans
      ((show A₀+A₀ = 2*A₀ from (two_mul _).symm).trans_le
        (far.trans (mul_le_mul_of_nonneg_left (le_of_not_ge local₀) cn))))

private theorem marked_jet_distance {Z : Type*} [NormedAddCommGroup Z] (x y : Z) :
    dist x y = ‖x-y‖ := dist_eq_norm _ _

theorem probe_window_motion [FiniteDimensional ℝ A]
    (cp : ContinuousOn packet B) (ca : ContinuousOn angular B)
    (k : T.centers) (unit : L (T.probeSheet k) (T.cell k).d = nativeSamplingUnitBall (T.cell k).d) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ τ : ℝ, τ ≤ ρ/4 →
    let domain := nativeRawCoverBody (outputOrbitShape (i.shape packet)) (outputOrbitJet (i.jet angular))
      (T.window k) τ
    ∀ w ∈ domain, ∀ a ∈ Icc (0:ℝ) ρ, ∀ t ∈ nativeSamplingUnitBall (T.cell k).d,
      ∀ z ∈ mixedRadialInterval,
      ‖(1+a*(z+1/2)) • T.probeAngular k w a t‖ ≤ C ∧
      ∀ w' ∈ domain,
        dist ((1+a*(z+1/2)) • T.probeAngular k w' a t)
          ((1+a*(z+1/2)) • T.probeAngular k w a t) ≤ C*dist w' w := by
  letI : ProperSpace ProbeRaw := FiniteDimensional.proper ℝ ProbeRaw
  let anchors := i.core ×ˢ orthogonalOutputActions Yout
  let nominal := fun z : A × (Yout →L[ℝ] Yout) =>
    (z,(outputOrbitShape (i.shape packet) z,outputOrbitJet (i.jet angular) z))
  have ck : ContinuousOn (i.shape packet) i.core :=
    i.continuousCarrier.clm_comp (cp.mono i.subset)
  have cj : ContinuousOn (i.jet angular) i.core :=
    ((ContinuousLinearMap.compL ℝ S RawOut Yout).continuous.comp_continuousOn i.continuousCarrier).clm_comp
      (ca.mono i.subset)
  have lift (u : A × (Yout →L[ℝ] Yout)) (hu : u ∈ anchors) : u.1 ∈ i.core := hu.1
  have c₀ : ContinuousOn (outputOrbitShape (i.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn lift)
  have d₀ : ContinuousOn (outputOrbitJet (i.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ S Yout Yout).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn lift)
  have regular : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have compact : IsCompact (nominal '' anchors) :=
    (i.compact.prod (isCompact_orthogonalOutputActions (N:=Yout))).image_of_continuousOn regular
  let family := (fun z : anchors => nominal z.val) '' T.window k
  have sub : family ⊆ nominal '' anchors := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  let cell := T.cell k
  let ProbeArgs := ℝ × NativeMarkSource 96 cell.d × ℝ
  let marks : Set ProbeArgs := Icc (0:ℝ) ρ ×ˢ nativeSamplingUnitBall cell.d ×ˢ mixedRadialInterval
  have mk : IsCompact marks := isCompact_Icc.prod ((nativeSamplingUnitBall_compact _).prod isCompact_Icc)
  let read := fun p : ProbeRaw × (ℝ × NativeMarkSource 96 cell.d × ℝ) =>
    (p.1,cell.sectionPoint p.1 + p.2.1 • p.2.2.1)
  let g := fun p : ProbeRaw × (ℝ × NativeMarkSource 96 cell.d × ℝ) =>
    (1+p.2.1*(p.2.2.2+1/2)) • (T.source k.val).chart (1,cell.angle (read p))
  have valid (w : ProbeRaw) (hit : ∃ v ∈ family, dist w v ≤ ρ) (a : ProbeArgs) (ha : a ∈ marks) :
      ContDiffAt ℝ ∞ g (w,a) := by
    obtain ⟨_,_,scale,_,og,rg,test⟩ := T.paid k
    obtain ⟨_,⟨z,hz,rfl⟩,hw⟩ := hit
    have dp : dist w.1 z.val ≤ ρ := (le_max_left _ _).trans hw
    have dc : ‖w.2.1-outputOrbitShape (i.shape packet) z.val‖ ≤ ρ := by
      simpa only [dist_eq_norm] using
        (show dist w.2.1 (outputOrbitShape (i.shape packet) z.val) ≤ ρ from
          (le_max_left _ _).trans ((le_max_right _ _).trans hw))
    have dj : ‖w.2.2-outputOrbitJet (i.jet angular) z.val‖ ≤ ρ := by
      have h : dist w.2.2 (outputOrbitJet (i.jet angular) z.val) ≤ ρ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hw)
      with_unfolding_all exact (marked_jet_distance w.2.2 _).symm.le.trans h
    have paid := (test z hz w.1 dp w.2.1 dc w.2.2 dj
      (outputOrbitStress (i.shape packet) (i.stress packet σ T.null) z : S)
      (by simpa only [sub_self,norm_zero] using T.positive.le)
      (sg z.val.1) (by simpa only [sub_self,abs_zero] using T.positive.le)).1
    have body : read (w,a) ∈ cell.guard := by
      change (w,cell.sectionPoint w+a.1 • a.2.1) ∈ cell.guard
      rcases eq_or_lt_of_le ha.1.1 with h₀|pos
      · rw [←h₀,zero_smul,add_zero]
        exact paid.1
      · have ht : a.2.1 ∈ L (T.probeSheet k) cell.d := by rw [unit]; exact ha.2.1
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := paid
        exact (fiber a.1 pos (ha.1.2.trans scale)).1 ht
    have rd : ContDiffAt ℝ ∞ read (w,a) := by
      have core : ContDiffAt ℝ ∞
          (fun p : ProbeRaw × (ℝ × NativeMarkSource 96 cell.d × ℝ) => cell.sectionPoint p.1) (w,a) :=
        paid.2.1.comp _ contDiffAt_fst
      have offset : ContDiffAt ℝ ∞
          (fun p : ProbeRaw × (ℝ × NativeMarkSource 96 cell.d × ℝ) => p.2.1 • p.2.2.1) (w,a) := by
        fun_prop
      exact contDiffAt_fst.prodMk (core.add offset)
    have smooth : ContDiffAt ℝ ∞ (fun p => cell.angle (read p)) (w,a) :=
      (rg.2.2.2.contDiffAt (og.mem_nhds body)).comp _ rd
    have cov : ContDiffAt ℝ ∞ (fun p => (T.source k.val).chart (1,cell.angle (read p))) (w,a) :=
      (T.source k.val).chart.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk smooth)
    exact (show ContDiffAt ℝ ∞
      (fun p : ProbeRaw × (ℝ × NativeMarkSource 96 cell.d × ℝ) => 1+p.2.1*(p.2.2.2+1/2))
      (w,a) by fun_prop).smul cov
  obtain ⟨C,cp₀,control⟩ :=
    marked_uniform_segment (nominal '' anchors) family marks compact mk sub ρ T.positive g valid
  refine ⟨C,cp₀,?_⟩
  intro τ small domain w hw a ha t ht z hz
  have local₀ (w : ProbeRaw) (hw : w ∈ domain) : ∃ v ∈ family, dist w v ≤ ρ/4 := by
    obtain ⟨b,hb,ds,dc,dj⟩ := hw
    refine ⟨nominal b.val,⟨b,hb,rfl⟩,le_trans ?_ small⟩
    change max (dist w.1 b.val) (max
      (dist w.2.1 (outputOrbitShape (i.shape packet) b.val))
      (dist w.2.2 (outputOrbitJet (i.jet angular) b.val))) ≤ τ
    refine max_le ds (max_le (by rwa [dist_eq_norm]) ?_)
    with_unfolding_all exact (marked_jet_distance w.2.2 _).le.trans dj
  have obtained := control w (local₀ w hw) (a,t,z) ⟨ha,ht,hz⟩
  exact ⟨obtained.1,fun w' hw' => obtained.2 w' (local₀ w' hw')⟩
#print axioms probe_window_motion

/-- The same index and the same angular/radial node on the entire selected
tube. The observation operator is fixed in this difference. -/
theorem probe_node_motion [FiniteDimensional ℝ A]
    (cp : ContinuousOn packet B) (ca : ContinuousOn angular B)
    (drawing : ∀ k, NativeMarkSource 96 (k+1) ≃L[ℝ] NativeMarkSource 96 k × ℝ)
    {b : ℕ} (tag : Fin b → T.centers) (l : Fin b)
    (unit : L (T.probeSheet (tag l)) (T.probeArity tag l) =
      nativeSamplingUnitBall (T.probeArity tag l)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, τ ≤ ρ/4 →
    let domain := nativeRawCoverBody (outputOrbitShape (i.shape packet)) (outputOrbitJet (i.jet angular))
      (T.window (tag l)) τ
    ∀ a : ℝ, 0 < a → a ≤ ρ →
    ∀ z : mixedClusterBody drawing (T.probeArity tag), ∀ w ∈ domain,
      ‖T.probeNode drawing tag l w a z‖ ≤ C ∧ ∀ w' ∈ domain,
      let old := T.probeNode drawing tag l w a z
      let now := T.probeNode drawing tag l w' a z
      dist now old ≤ C*dist w' w ∧
      ∀ chart : StrongDual ℝ Model →L[ℝ] StrongDual ℝ Model, ∀ c : ℝ, ‖chart‖ ≤ c →
        dist (chart now) (chart old) ≤ (c*C)*dist w' w := by
  obtain ⟨C,pc,ctl⟩ := T.probe_window_motion cp ca (tag l) unit
  refine ⟨C,pc,?_⟩
  intro τ small domain a pa ua z w hw
  let x := drawing (T.probeArity tag l) (z.val l)
  have member : x ∈ (nativeSamplingUnitBall (T.probeArity tag l)) ×ˢ mixedRadialInterval :=
    z.property l (mem_univ l)
  have full (u : ProbeRaw) (hu : u ∈ domain) : u ∈ T.probeDomain (tag l) := by
    obtain ⟨v,hv,ds,dc,dj⟩ := hu
    have broad : τ ≤ ρ := by linarith only [small,T.positive]
    exact ⟨v,hv,ds.trans broad,dc.trans broad,dj.trans broad⟩
  have selected := ctl τ small w hw a ⟨pa.le,ua⟩ x.1 member.1 x.2 member.2
  refine ⟨?_,?_⟩
  · rw [T.probeNode_read drawing tag l w (full w hw) a pa ua unit z]
    exact selected.1
  intro w' hw' old now
  have move : dist now old ≤ C*dist w' w := by
    dsimp only [now,old]
    rw [T.probeNode_read drawing tag l w' (full w' hw') a pa ua unit z,
        T.probeNode_read drawing tag l w (full w hw) a pa ua unit z]
    exact selected.2 w' hw'
  refine ⟨move,?_⟩
  intro chart c bound
  rw [dist_eq_norm,←map_sub,mul_assoc]
  exact (chart.le_of_opNorm_le bound _).trans
    (mul_le_mul_of_nonneg_left (by rw [←dist_eq_norm]; exact move) ((norm_nonneg chart).trans bound))
#print axioms probe_node_motion

end ReferenceOutputRoom.SamplingTemplate
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
