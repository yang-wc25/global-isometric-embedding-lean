import CriticalEmbedding.Endpoint.NativeInstallationEntry

/-! The actual complete history with a prescribed projected height.
The initial chart floor is taken in the chosen physical atlas and all
position and derivative bounds are for the same realized maps. -/

noncomputable section

open Set Filter Function Bundle Manifold GlobalEmbedding.Paper
open scoped BigOperators ContDiff InnerProductSpace Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget
open Convergence Convergence.Smoothing Installation.FirstJetClass Correction.Phase1 GlobalEmbedding.Offline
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

/-- Price all the consecutive changes of the vertical height from
relative bounds on the original full maps. The installed length and
each of its steps are the ones in the physical schedule. -/
theorem install_projected_history (g : Reference.Draft.Metric n M)
    (P : Eu (criticalDim n) →L[ℝ] Eu h) (normP : ‖P‖≤1)
    (data : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k)
    (raw last : M → Eu (criticalDim n)) (r : Fin m → Installation.FiniteInstallationFamily.Scale) (σ : Fin m → ℝ)
    (pulse : Installation.FiniteInstallationFamily.Scale) (μp : ℝ) (r₀ term : Installation.FiniteInstallationFamily.Scale) (μ A Kpre Kterm a cb db : ℝ)
    (hA : 0<A) (ha : 0<a) (np : 0≤Kpre) (nt : 0≤Kterm)
    (unit : (r₀:ℝ)≤1) (width : (term:ℝ)≤r₀) (μnn : 0≤μ) (slope : μ≤A)
    (e : «ι» → OpenPartialHomeomorph M (Eu n)) (U : «ι» → Set (Eu n))
    (he : ∀ i,e i∈IsManifold.maximalAtlas (IM n) ∞ M) (target : ∀ i,U i⊆(e i).target)
    (covers : ∀ x,∃ i,∃ y∈U i,(e i).symm y=x)
    (half : ∀ x v,|originalResidual g raw x v v|≤(1/2:ℝ)*g.inner x v v)
    (floor : ∀ i z,z∈U i → ∀ v : Eu n,a*‖v‖≤‖fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z v‖) :
    let K := Kpre+Kterm
    let maps := historyMap (n:=n) data bank raw r σ pulse μp
    let pre := maps (m+1)
    let F := nativeInstalledHistory data bank raw r σ pulse μp last
    (((m+2:ℕ):ℝ)*(2*((2/a)*(K*A)))≤cb/2 ∧ ((m+2:ℕ):ℝ)*(2*(K*A))≤db/4) →
    (∀ j≤m+1,ContMDiff (IM n) (IM (criticalDim n)) ∞ (maps j)) →
    (∀ j≤m+1,∀ x,‖maps j x-raw x‖≤Kpre*A*(r₀:ℝ)) →
    (∀ j≤m+1,∀ i z,z∈U i → ‖fderiv ℝ (maps j ∘ ((e i).symm : Eu n → M)) z-
      fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z‖≤Kpre*A) →
    ContMDiff (IM n) (IM (criticalDim n)) ∞ last →
    (∀ x,‖(last-pre) x‖≤(term:ℝ)*μ*Kterm) →
    (∀ i z,z∈U i → ‖fderiv ℝ ((last-pre) ∘ ((e i).symm : Eu n → M)) z‖≤μ*Kterm) →
    ∃ I : FiniteInstallationTo g (P ∘ raw) P last (cb/2) (db/4),
      I.K=m+2 ∧ I.F=F ∧ I.U=(fun j => F (j+1)-F j) := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro K maps pre F paid reg val der lastReg lastVal lastDer
  have begins : F 0=raw := nativeInstalledHistory_first data bank raw r σ pulse μp last
  have atPre (j : ℕ) (hj : j≤m+1) : F j=maps j := if_pos hj
  have atEnd : F (m+2)=last := if_neg (by omega)
  have rawReg : ContMDiff (IM n) (IM (criticalDim n)) ∞ raw := by
    rw [← begins,atPre 0 (Nat.zero_le _)]; exact reg _ (Nat.zero_le _)
  have regF (j : ℕ) (hj : j≤m+2) : ContMDiff (IM n) (IM (criticalDim n)) ∞ (F j) := by
    by_cases old : j≤m+1
    · rw [atPre j old]; exact reg j old
    · rw [show j=m+2 by omega,atEnd]; exact lastReg
  have lastPaid := terminal_prefix_combined_c1 raw pre last e he U target (reg (m+1) le_rfl) lastReg
    Kpre Kterm A μ nt μnn slope r₀ term width (val (m+1) le_rfl) (der (m+1) le_rfl) lastVal lastDer
  have preCost : Kpre*A≤K*A := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right nt) hA.le
  have kn : 0≤K*A := mul_nonneg (add_nonneg np nt) hA.le
  have vals (j : ℕ) (hj : j≤m+2) (x : M) : ‖F j x-raw x‖≤K*A := by
    apply le_trans _ (mul_le_of_le_one_right kn unit)
    by_cases h : j≤m+1
    · rw [atPre j h]; exact (val j h x).trans (mul_le_mul_of_nonneg_right preCost r₀.property.le)
    · rw [show j=m+2 by omega,atEnd]; exact lastPaid.1 x
  have derivatives (j : ℕ) (hj : j≤m+2) :
      ∀ x, ‖mfderiv (IM n) (IM (criticalDim n)) (F j-raw) x‖≤(2/a)*(K*A) := by
    apply prefix_intrinsic_difference g raw (F j) rawReg (regF j hj) e he U target covers a (K*A) ha kn half floor
    intro i z hz
    by_cases h : j≤m+1
    · rw [atPre j h]; exact (der j h i z hz).trans preCost
    · rw [show j=m+2 by omega,atEnd]; exact lastPaid.2 i z hz
  have cert := native_finite_installation_of_prefixes g P
    normP F (m+2) raw begins _ _ _ _
    (mul_nonneg (div_nonneg (by norm_num) ha.le) kn) regF vals (paid).1 (paid).2 derivatives
  rw [atEnd] at cert
  exact cert

/-- The geometric conclusion for the distance of the original metric. -/
theorem installed_projected_height (g : Reference.Draft.Metric n M)
    (P : Eu (criticalDim n) →L[ℝ] Eu h) (base : M → Eu h) (last : M → Eu (criticalDim n))
    (cb db : ℝ) (I : FiniteInstallationTo g base P last (cb/2) (db/4))
    (smooth : ContMDiff (IM n) (IM (criticalDim n)) ∞ last) :
    letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist (IM n) x y).toReal
    Reference.Draft.heightMargins base d cb db →
      Reference.Draft.heightMargins (P ∘ last) d (cb/2) (db/2) ∧ IsClosedEmbedding last := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d margin
  have retain : Reference.Draft.heightMargins (P ∘ last) d (cb/2) (db/2) := by
    simpa only [Function.comp_def,show cb-cb/2=cb/2 by ring,show db-2*(db/4)=db/2 by ring] using
      I.heightMargins margin (by linarith only [margin.1]) (by linarith only [margin.2.1])
  refine ⟨retain,smooth.continuous.isClosedEmbedding ?_⟩
  intro x y hxy
  exact Reference.injective_of_heightMargins retain (congrArg P hxy)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
