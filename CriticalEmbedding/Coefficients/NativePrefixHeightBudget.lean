import CriticalEmbedding.Convergence.ManifoldScalarSmoothing
import CriticalEmbedding.Endpoint.PhysicalAssembly
import CriticalEmbedding.Installation.FiniteInstallationFamily

/-! The actual complete history with a prescribed projected height.
The initial chart floor is taken in the chosen physical atlas and all
position and derivative bounds are for the same realized maps. -/

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Bundle Manifold GlobalEmbedding.Paper
open scoped BigOperators ContDiff InnerProductSpace Topology NNReal

open scoped Bundle
/-- The operator norms in the material histories use the prescribed fiber metric.
On Euclidean targets this is the standard tangent metric of the vector space. -/
private local instance (priority := 2100) prefixHeightRiemannianTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Convergence Convergence.Smoothing GlobalEmbedding.Offline
open Installation Installation.FiniteInstallationFamily GlobalEmbedding.NormalPolar
open scoped Bundle Manifold
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

variable {n m k h : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold (IM n) ∞ M] [CompactSpace M] [T2Space M]

/-- The chart supports that control the terminal differential cover the
original manifold. In particular it suffices to buy that differential
on the compact cutoff supports, even for overlaps of several charts. -/
theorem buffered_cutoff_cover [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M) (x : M) :
    ∃ i : «ι»,∃ y∈tsupport (atlas.cutoff i),(atlas.chart i).symm y=x := by
  obtain ⟨i,pos⟩ := atlas.part.exists_pos_of_mem (mem_univ x)
  have active : x∈tsupport (atlas.part i) := subset_tsupport _ pos.ne'
  have one := atlas.plateau i x active (Metric.mem_ball_self atlas.radius_pos)
  exact ⟨i,atlas.chart i x,subset_tsupport _ (ne_of_eq_of_ne one one_ne_zero),
    (atlas.chart i).left_inv (atlas.subordinate i active)⟩

/-- Append one performed terminal position to the physical history.
Only the values past the installation length are extended constantly. -/
abbrev nativeInstalledHistory (data : Recipe M m k) (columns : InitialColumns M (criticalDim n) m k)
    (initial : M → Eu (criticalDim n)) (r : Fin m → FiniteInstallationFamily.Scale) (σ : Fin m → ℝ)
    (pulse : FiniteInstallationFamily.Scale) (μp : ℝ) (last : M → Eu (criticalDim n)) (j : ℕ) : M → Eu (criticalDim n) :=
  if j≤m+1 then historyMap (n:=n) data columns initial r σ pulse μp j else last

/-- If consecutive positions are both priced relative to the raw map,
the projected difference costs at most twice that price. Use a single
chart lift of the input vector in the estimates for both positions. -/
private theorem projected_chart_step (g : Reference.Draft.Metric n M)
    (P : Eu (criticalDim n) →L[ℝ] Eu h) (normP : ‖P‖≤1)
    (raw F G : M → Eu (criticalDim n))
    (hraw : ContMDiff (IM n) (IM (criticalDim n)) ∞ raw)
    (hF : ContMDiff (IM n) (IM (criticalDim n)) ∞ F)
    (hG : ContMDiff (IM n) (IM (criticalDim n)) ∞ G)
    (e : «ι» → OpenPartialHomeomorph M (Eu n)) (U : «ι» → Set (Eu n))
    (he : ∀ i,e i∈IsManifold.maximalAtlas (IM n) ∞ M) (target : ∀ i,U i⊆(e i).target)
    (covers : ∀ x,∃ i,∃ y∈U i,(e i).symm y=x)
    (a B : ℝ) (ha : 0<a) (hn : 0≤B)
    (half : ∀ x v,|originalResidual g raw x v v|≤(1/2:ℝ)*g.inner x v v)
    (floor : ∀ i z,z∈U i → ∀ v : Eu n,a*‖v‖≤‖fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z v‖)
    (gapF : ∀ i z,z∈U i → ‖fderiv ℝ (F ∘ ((e i).symm : Eu n → M)) z-
      fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z‖≤B)
    (gapG : ∀ i z,z∈U i → ‖fderiv ℝ (G ∘ ((e i).symm : Eu n → M)) z-
      fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z‖≤B) :
    letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ x, ‖mfderiv (IM n) (IM h) (P ∘ (G-F)) x‖≤2*((2/a)*B) := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro x
  obtain ⟨i,z,hz,rfl⟩ := covers x
  have hit := target i hz
  have de : (e i).MDifferentiable (IM n) (IM n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas (he i)).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas (he i)).mdifferentiableOn (by simp)⟩
  let lift := fun w : Eu n => mfderiv (IM n) (IM n) ((e i).symm : Eu n → M) z
    ((tangentSpaceCastModel (IM n) z).symm w)
  have onto : Function.Surjective lift := (de.symm.mfderiv_bijective hit).surjective.comp
    (tangentSpaceCastModel (IM n) z).symm.surjective
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  obtain ⟨w,hw⟩ := onto v
  let read (Q : M → Eu (criticalDim n)) := fderiv ℝ (Q ∘ ((e i).symm : Eu n → M)) z
  have chartRead (Q : M → Eu (criticalDim n)) (reg : ContMDiff (IM n) (IM (criticalDim n)) ∞ Q) :
      read Q w = mvfderiv (IM n) Q ((e i).symm z) v := by
    unfold read
    rw [fderiv_chart_repr_apply Q (e i) (he i) hit ((reg _).mdifferentiableAt (by simp)) w]
    change mvfderiv (IM n) Q ((e i).symm z) (lift w) = _
    rw [hw]
  have upper : ‖read raw w‖ ≤ 2*‖v‖ := by
    rw [chartRead raw hraw]
    have low := (abs_le.mp (half ((e i).symm z) v)).1
    change -((1/2:ℝ)*g.inner ((e i).symm z) v v) ≤ g.inner ((e i).symm z) v v-
      inner ℝ (mvfderiv (IM n) raw ((e i).symm z) v) (mvfderiv (IM n) raw ((e i).symm z) v) at low
    have metric : g.inner ((e i).symm z) v v=‖v‖^2 := real_inner_self_eq_norm_sq v
    rw [metric,real_inner_self_eq_norm_sq] at low
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg v))).mp
    nlinarith only [low,sq_nonneg ‖v‖]
  have size : ‖w‖ ≤ (2/a)*‖v‖ := calc
    ‖w‖ ≤ (2*‖v‖)/a := (le_div_iff₀ ha).mpr (by
      simpa only [mul_comm ‖w‖ a] using (floor i z hz w).trans upper)
    _ = _ := by ring
  have gap : ‖read G-read F‖≤2*B := by
    rw [show read G-read F=(read G-read raw)-(read F-read raw) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add (gapG i z hz) (gapF i z hz)).trans_eq (by ring))
  have df := (hF ((e i).symm z)).mdifferentiableAt (by simp)
  have dg := (hG ((e i).symm z)).mdifferentiableAt (by simp)
  have value : mvfderiv (IM n) (P ∘ (G-F)) ((e i).symm z) v=P ((read G-read F) w) := by
    have post : mvfderiv (IM n) (P ∘ (G-F)) ((e i).symm z) v =
        P (mvfderiv (IM n) (G-F) ((e i).symm z) v) :=
      congrArg (fun T : TangentSpace (IM n) ((e i).symm z) →L[ℝ] Eu h => T v)
        (Reference.mvfderiv_linear_postcomp (u:=G-F) P
          (((hG.sub hF) ((e i).symm z)).mdifferentiableAt (by simp)))
    refine post.trans (congrArg P ?_)
    simp only [mvfderiv_sub dg df, ContinuousLinearMap.sub_apply, chartRead G hG, chartRead F hF]
  rw [norm_tangentSpace_vectorSpace (v:=mfderiv (IM n) (IM h) (P ∘ (G-F)) ((e i).symm z) v)]
  change ‖mvfderiv (IM n) (P ∘ (G-F)) ((e i).symm z) v‖≤_
  rw [value]
  apply (P.le_opNorm _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) normP).trans
  exact ((read G-read F).le_opNorm w).trans
    ((mul_le_mul gap size (norm_nonneg w) (by positivity)).trans_eq (by ring))

/-- Add the actual last displacement to the actual pulse. The material
width occurs in the value estimate. Its factor cancels in the physical
derivative. The observations may refine the original finite atlas. -/
private theorem height_terminal_sum {N : ℕ} (F pre next : M → Eu N)
    (e : «ι» → OpenPartialHomeomorph M (Eu n)) (he : ∀ l,e l∈IsManifold.maximalAtlas (IM n) ∞ M)
    (S : «ι» → Set (Eu n)) (target : ∀ l,S l⊆(e l).target)
    (hpre : ContMDiff (IM n) (IM N) ∞ pre) (hnext : ContMDiff (IM n) (IM N) ∞ next)
    (Kpre Kterm A μ : ℝ) (kn : 0≤Kterm) (μnn : 0≤μ) (small : μ≤A)
    (r₀ s : FiniteInstallationFamily.Scale) (width : (s:ℝ)≤r₀)
    (pv : ∀ x, ‖pre x-F x‖≤Kpre*A*(r₀:ℝ))
    (pd : ∀ l z, z∈S l → ‖fderiv ℝ (pre ∘ ((e l).symm : Eu n → M)) z-
      fderiv ℝ (F ∘ ((e l).symm : Eu n → M)) z‖≤Kpre*A)
    (tv : ∀ x, ‖(next-pre) x‖≤(s:ℝ)*μ*Kterm)
    (td : ∀ l z, z∈S l → ‖fderiv ℝ ((next-pre) ∘ ((e l).symm : Eu n → M)) z‖≤μ*Kterm) :
    (∀ x, ‖next x-F x‖≤(Kpre+Kterm)*A*(r₀:ℝ)) ∧
    ∀ l z, z∈S l → ‖fderiv ℝ (next ∘ ((e l).symm : Eu n → M)) z-
      fderiv ℝ (F ∘ ((e l).symm : Eu n → M)) z‖≤(Kpre+Kterm)*A := by
  constructor
  · intro x
    have sum : next x-F x=(pre x-F x)+(next-pre) x := by
      change next x-F x=(pre x-F x)+(next x-pre x)
      abel
    have weights := mul_le_mul_of_nonneg_right (mul_le_mul width small μnn r₀.property.le) kn
    rw [sum]
    exact (norm_add_le _ _).trans (((add_le_add (pv x) ((tv x).trans weights))).trans_eq (by ring))
  · intro l z hz
    let inv := ((e l).symm : Eu n → M)
    have differentiable (G : M → Eu N) (reg : ContMDiff (IM n) (IM N) ∞ G) : DifferentiableAt ℝ (G ∘ inv) z :=
      ((reg _).comp z (contMDiffAt_symm_of_mem_maximalAtlas (he l) (target l hz))).contDiffAt.differentiableAt (by simp)
    have diff : fderiv ℝ ((next-pre) ∘ inv) z=fderiv ℝ (next ∘ inv) z-fderiv ℝ (pre ∘ inv) z :=
      fderiv_sub (differentiable next hnext) (differentiable pre hpre)
    have sum : fderiv ℝ (next ∘ inv) z-fderiv ℝ (F ∘ inv) z=
        (fderiv ℝ (pre ∘ inv) z-fderiv ℝ (F ∘ inv) z)+fderiv ℝ ((next-pre) ∘ inv) z := by rw [diff]; abel
    change ‖fderiv ℝ (next ∘ inv) z-fderiv ℝ (F ∘ inv) z‖≤_
    rw [sum]
    exact (norm_add_le _ _).trans ((add_le_add (pd l z hz) ((td l z hz).trans
      (mul_le_mul_of_nonneg_right small kn))).trans_eq (by ring))

/-- Price all the consecutive changes of the vertical height from
relative bounds on the original full maps. The installed length and
each of its steps are the ones in the physical schedule. -/
theorem install_projected_history (g : Reference.Draft.Metric n M)
    (P : Eu (criticalDim n) →L[ℝ] Eu h) (normP : ‖P‖≤1)
    (data : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k)
    (raw last : M → Eu (criticalDim n)) (r : Fin m → FiniteInstallationFamily.Scale) (σ : Fin m → ℝ)
    (pulse : FiniteInstallationFamily.Scale) (μp : ℝ) (r₀ «term» : FiniteInstallationFamily.Scale) (μ A Kpre Kterm a cb db : ℝ)
    (hA : 0<A) (ha : 0<a) (np : 0≤Kpre) (nt : 0≤Kterm)
    (unit : (r₀:ℝ)≤1) (width : («term»:ℝ)≤r₀) (μnn : 0≤μ) (slope : μ≤A)
    (e : «ι» → OpenPartialHomeomorph M (Eu n)) (U : «ι» → Set (Eu n))
    (he : ∀ i,e i∈IsManifold.maximalAtlas (IM n) ∞ M) (target : ∀ i,U i⊆(e i).target)
    (covers : ∀ x,∃ i,∃ y∈U i,(e i).symm y=x)
    (half : ∀ x v,|originalResidual g raw x v v|≤(1/2:ℝ)*g.inner x v v)
    (floor : ∀ i z,z∈U i → ∀ v : Eu n,a*‖v‖≤‖fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z v‖) :
    let K := Kpre+Kterm
    let maps := historyMap (n:=n) data bank raw r σ pulse μp
    let pre := maps (m+1)
    let F := nativeInstalledHistory (n:=n) data bank raw r σ pulse μp last
    (((m+2:ℕ):ℝ)*(2*((2/a)*(K*A)))≤cb/2 ∧ ((m+2:ℕ):ℝ)*(2*(K*A))≤db/4) →
    (∀ j≤m+1,ContMDiff (IM n) (IM (criticalDim n)) ∞ (maps j)) →
    (∀ j≤m+1,∀ x,‖maps j x-raw x‖≤Kpre*A*(r₀:ℝ)) →
    (∀ j≤m+1,∀ i z,z∈U i → ‖fderiv ℝ (maps j ∘ ((e i).symm : Eu n → M)) z-
      fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z‖≤Kpre*A) →
    ContMDiff (IM n) (IM (criticalDim n)) ∞ last →
    (∀ x,‖(last-pre) x‖≤(«term»:ℝ)*μ*Kterm) →
    (∀ i z,z∈U i → ‖fderiv ℝ ((last-pre) ∘ ((e i).symm : Eu n → M)) z‖≤μ*Kterm) →
    ∃ I : FiniteInstallationTo g (P ∘ raw) P last (cb/2) (db/4),
      I.K=m+2 ∧ I.F=F ∧ I.U=(fun j => F (j+1)-F j) := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro K maps pre F paid reg val der lastReg lastVal lastDer
  have atPre (j : ℕ) (hj : j≤m+1) : F j=maps j := by
    change (if j≤m+1 then maps j else last) = maps j
    exact if_pos hj
  have atEnd : F (m+2)=last := by
    change (if m+2≤m+1 then maps (m+2) else last) = last
    exact if_neg (by omega)
  have begins : F 0=raw := by
    rw [atPre 0 (Nat.zero_le _)]
    exact congrArg State.F (realize_zero (n:=n) data bank raw r σ pulse μp)
  have rawReg : ContMDiff (IM n) (IM (criticalDim n)) ∞ raw := by
    rw [← begins,atPre 0 (Nat.zero_le _)]; exact reg _ (Nat.zero_le _)
  have regF (j : ℕ) (hj : j≤m+2) : ContMDiff (IM n) (IM (criticalDim n)) ∞ (F j) := by
    by_cases old : j≤m+1
    · rw [atPre j old]; exact reg j old
    · rw [show j=m+2 by omega,atEnd]; exact lastReg
  have lastPaid := height_terminal_sum raw pre last e he U target (reg (m+1) le_rfl) lastReg
    Kpre Kterm A μ nt μnn slope r₀ «term» width (val (m+1) le_rfl) (der (m+1) le_rfl) lastVal lastDer
  have preCost : Kpre*A≤K*A := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right nt) hA.le
  have kn : 0≤K*A := mul_nonneg (add_nonneg np nt) hA.le
  have vals (j : ℕ) (hj : j≤m+2) (x : M) : ‖F j x-raw x‖≤K*A := by
    apply le_trans _ (mul_le_of_le_one_right kn unit)
    by_cases h : j≤m+1
    · rw [atPre j h]; exact (val j h x).trans (mul_le_mul_of_nonneg_right preCost r₀.property.le)
    · rw [show j=m+2 by omega,atEnd]; exact lastPaid.1 x
  have gaps (j : ℕ) (hj : j≤m+2) :
      ∀ i z,z∈U i → ‖fderiv ℝ (F j ∘ ((e i).symm : Eu n → M)) z-
        fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z‖≤K*A := by
    intro i z hz
    by_cases h : j≤m+1
    · rw [atPre j h]
      exact (der j h i z hz).trans preCost
    · rw [show j=m+2 by omega,atEnd]
      exact lastPaid.2 i z hz
  let charge : ℝ≥0 := ⟨2*((2/a)*(K*A)),by positivity⟩
  let cert : FiniteInstallationTo g (P ∘ raw) P last (cb/2) (db/4) := {
    K := m+2
    F := F
    U := fun j => F (j+1)-F j
    lip := fun _ => charge
    value := fun _ => 2*(K*A)
    rawHeight := fun x => congrArg (fun Q : M → Eu (criticalDim n) => P (Q x)) begins
    installed := atEnd
    step := by
      intro j _ x
      change F (j+1) x=F j x+(F (j+1) x-F j x)
      abel
    regular := fun j hj => (P.contMDiff.comp ((regF (j+1) (by omega)).sub (regF j hj.le))).of_le (by simp)
    derivativeBound := fun j hj =>
      projected_chart_step g P normP raw (F j) (F (j+1)) rawReg (regF j hj.le) (regF (j+1) (by omega))
        e U he target covers a (K*A) ha kn half floor (gaps j hj.le) (gaps (j+1) (by omega))
    valueBound := by
      intro j hj x
      change ‖P (F (j+1) x-F j x)‖≤2*(K*A)
      apply (P.le_opNorm _).trans
      apply (mul_le_of_le_one_left (norm_nonneg _) normP).trans
      rw [show F (j+1) x-F j x=(F (j+1) x-raw x)-(F j x-raw x) by abel]
      exact (norm_sub_le _ _).trans ((add_le_add (vals (j+1) (by omega) x) (vals j hj.le x)).trans_eq (by ring))
    derivativeBudget := by
      have coeCharge : (charge : ℝ) = 2*((2/a)*(K*A)) := rfl
      simpa only [coeCharge, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using paid.1
    valueBudget := by simpa using paid.2 }
  exact ⟨cert,rfl,rfl,rfl⟩

/-- The geometric conclusion for the distance of the original metric. -/
theorem installed_projected_height (g : Reference.Draft.Metric n M)
    (P : Eu (criticalDim n) →L[ℝ] Eu h) (base : M → Eu h) (last : M → Eu (criticalDim n))
    (cb db : ℝ) (I : FiniteInstallationTo g base P last (cb/2) (db/4))
    (smooth : ContMDiff (IM n) (IM (criticalDim n)) ∞ last) :
    letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist (IM n) x y).toReal
    Reference.Draft.heightMargins base d cb db →
      Reference.Draft.heightMargins (P ∘ last) d (cb/2) (db/2) ∧ Topology.IsClosedEmbedding last := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d margin
  have retain : Reference.Draft.heightMargins (P ∘ last) d (cb/2) (db/2) := by
    simpa only [Function.comp_def,show cb-cb/2=cb/2 by ring,show db-2*(db/4)=db/2 by ring] using
      I.heightMargins (cb:=cb) (db:=db) margin (by linarith only [margin.1])
        (by linarith only [margin.2.1])
  exact ⟨retain, Reference.isClosedEmbedding_of_projected_heightMargins smooth.continuous P retain⟩

#print axioms install_projected_history
#print axioms installed_projected_height

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
