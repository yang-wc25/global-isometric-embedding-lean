import CriticalEmbedding.Endpoint.NativePrefixHeightAssembly
import CriticalEmbedding.Endpoint.TerminalReferenceJets
import CriticalEmbedding.Convergence.PhysicalTerminalEntry

/-!
# The installed graph as the first physical correction state

The finite path keeps every ordinary state, the pulse state and the actual
terminal update. Its vertical projection reads the fixed height of the
initial H2 graph for every horizontal witness. The metric entrance groups
the earlier Gram errors before taking their norm, retaining both slots
of the actual terminal measurement.
-/

noncomputable section
namespace CriticalEmbedding.Endpoint

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open Function Set Filter Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.DonorGramJets
open Installation.NativeAccelerationJets Installation.FirstJetClass Installation.PulseStageMetricBudget
open Convergence Convergence.Smoothing Correction.Phase1
open scoped BigOperators ContDiff InnerProductSpace Topology NNReal

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
open scoped Bundle
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance 2200] finiteInstallationRiemannianTangentNorm
private abbrev EntryScale := {r : ℝ // 0<r}

section VerticalReadout

/-- The coordinate isometry used by the physical two-block installation. -/
def nativeEntryBlocks {a d N : ℕ} (size : a+d=N) :
    WithLp 2 (Eu a × Eu d) ≃ₗᵢ[ℝ] Eu N :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin a ⊕ Fin d => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv.trans (finCongr size)))

private def entryJoin {a d N : ℕ} (size : a+d=N) : (Eu a × Eu d) ≃L[ℝ] Eu N :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Eu a) (Eu d)).symm.trans (nativeEntryBlocks size).toContinuousLinearEquiv

private def entryRight {a d N : ℕ} (h : a+d=N) : Eu N →L[ℝ] Eu d :=
  (ContinuousLinearMap.snd ℝ (Eu a) (Eu d)).comp (entryJoin h).symm.toContinuousLinearMap

private def entryLeft {a d N : ℕ} (h : a+d=N) : Eu N →L[ℝ] Eu a :=
  (ContinuousLinearMap.fst ℝ (Eu a) (Eu d)).comp (entryJoin h).symm.toContinuousLinearMap

private theorem entryLeft_read {a d N : ℕ} (h : a+d=N) (p : Eu a × Eu d) :
    entryLeft h (entryJoin h p)=p.1 :=
  congrArg Prod.fst ((entryJoin h).symm_apply_apply p)

private theorem entryRight_read {a d N : ℕ} (h : a+d=N) (p : Eu a × Eu d) :
    entryRight h (entryJoin h p)=p.2 :=
  congrArg Prod.snd ((entryJoin h).symm_apply_apply p)

private theorem entryLeft_le {a d N : ℕ} (h : a+d=N) (z : Eu N) :
    ‖entryLeft h z‖≤‖z‖ := by
  obtain ⟨p,rfl⟩ := (entryJoin h).surjective z
  rw [entryLeft_read]
  change ‖p.1‖≤‖nativeEntryBlocks h (WithLp.toLp 2 p)‖
  rw [LinearIsometryEquiv.norm_map]
  exact WithLp.norm_fst_le (Eu a) (WithLp.toLp 2 p)

private theorem entryRight_le {a d N : ℕ} (h : a+d=N) (z : Eu N) :
    ‖entryRight h z‖≤‖z‖ := by
  obtain ⟨p,rfl⟩ := (entryJoin h).surjective z
  rw [entryRight_read]
  change ‖p.2‖≤‖nativeEntryBlocks h (WithLp.toLp 2 p)‖
  rw [LinearIsometryEquiv.norm_map]
  exact WithLp.norm_snd_le (Eu a) (WithLp.toLp 2 p)

private theorem entryRight_graph {a d N : ℕ} {M : Type*} (h : a+d=N) (δ : ℝ)
    (u : M → Eu a) (b : M → Eu d) (x : M) :
    entryRight h (initialHeightGraph h δ u b x)=δ • b x := by
  have blocks : initialHeightGraph h δ u b x =
      entryJoin h (u x,0) + entryJoin h (δ • ((0,b x) : Eu a × Eu d)) := rfl
  rw [blocks, map_add, entryRight_read, entryRight_read]
  change (0 : Eu d)+δ • b x = _
  exact zero_add _

private theorem entryLeft_pad {d q : ℕ} {M : Type*} (hd : d ≤ q) (b : M → Eu d) (x : M) :
    entryLeft (Nat.add_sub_of_le hd) (padHeight hd b x)=b x :=
  entryLeft_read (Nat.add_sub_of_le hd) (b x,0)

/-- Read the vertical block and discard only its padding. -/
def nativeInstalledHeightProjection (n : ℕ) (hn : 7≤n) : Eu (criticalDim n) →L[ℝ] Eu (2*n+1) :=
  (entryLeft (Nat.add_sub_of_le (Reference.Phase1Check.reference_inventory n hn).2.2.1)).comp
    (entryRight (Reference.Phase1Check.reference_inventory n hn).1)

theorem nativeInstalledHeightProjection_contraction (n : ℕ) (hn : 7≤n) :
    ‖nativeInstalledHeightProjection n hn‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul, nativeInstalledHeightProjection, ContinuousLinearMap.comp_apply]
  exact (entryLeft_le _ _).trans (entryRight_le _ _)

theorem nativeInstalledHeightProjection_initial {n : ℕ} (hn : 7≤n) {M : Type*}
    (δ : ℝ) (u : M → Eu (2*n-1)) (b : M → Eu (2*n+1)) (x : M) :
    nativeInstalledHeightProjection n hn (initialCriticalGraph hn δ u b x)=δ • b x := by
  let hd := (Reference.Phase1Check.reference_inventory n hn).2.2.1
  rw [nativeInstalledHeightProjection, ContinuousLinearMap.comp_apply]
  have h := entryRight_graph (Reference.Phase1Check.reference_inventory n hn).1 δ u (padHeight hd b) x
  exact (congrArg (entryLeft (Nat.add_sub_of_le hd)) h).trans
    ((map_smul (entryLeft (Nat.add_sub_of_le hd)) δ (padHeight hd b x)).trans
      (congrArg (fun y => δ • y) (entryLeft_pad hd b x)))

end VerticalReadout

section PhysicalPath

variable {n m k a : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]

/-- Append one performed terminal position to the physical history.
Only the values past the installation length are extended constantly. -/
def nativeInstalledHistory (data : Recipe M m k) (columns : InitialColumns M (criticalDim n) m k)
    (initial : M → Eu (criticalDim n)) (r : Fin m → EntryScale) (σ : Fin m → ℝ)
    (pulse : EntryScale) (μp : ℝ) (last : M → Eu (criticalDim n)) (j : ℕ) : M → Eu (criticalDim n) :=
  if j≤m+1 then historyMap (n:=n) data columns initial r σ pulse μp j else last

theorem nativeInstalledHistory_first (data : Recipe M m k) (columns : InitialColumns M (criticalDim n) m k)
    (initial : M → Eu (criticalDim n)) (r : Fin m → EntryScale) (σ : Fin m → ℝ)
    (pulse : EntryScale) (μp : ℝ) (last : M → Eu (criticalDim n)) :
    nativeInstalledHistory data columns initial r σ pulse μp last 0=initial := by
  simp only [nativeInstalledHistory, Nat.zero_le, if_true,historyMap,realize_zero,start]

private theorem projected_relative_step (g : Reference.Draft.Metric n M)
    (P : Eu (criticalDim n) →L[ℝ] Eu a) (normP : ‖P‖≤1)
    (F G initial : M → Eu (criticalDim n)) (hF : ContMDiff (IM n) (IM (criticalDim n)) ∞ F)
    (hG : ContMDiff (IM n) (IM (criticalDim n)) ∞ G)
    (hI : ContMDiff (IM n) (IM (criticalDim n)) ∞ initial) (B : ℝ) (nn : 0≤B) :
    letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ x, ‖mfderiv (IM n) (IM (criticalDim n)) (F-initial) x‖≤B) →
    (∀ x, ‖mfderiv (IM n) (IM (criticalDim n)) (G-initial) x‖≤B) →
    ∀ x, ‖mfderiv (IM n) (IM a) (P ∘ (G-F)) x‖≤2*B := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro f g' x
  have raw (H : M → Eu (criticalDim n)) (pr : ‖mfderiv (IM n) (IM (criticalDim n)) H x‖≤B)
      (v : TangentSpace (IM n) x) : ‖mvfderiv (IM n) H x v‖≤B*‖v‖ := by
    have h := ((mfderiv (IM n) (IM (criticalDim n)) H x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right pr (norm_nonneg v))
    rwa [norm_tangentSpace_vectorSpace] at h
  have restore : G-F=(G-initial)-(F-initial) := by abel
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [norm_tangentSpace_vectorSpace]
  change ‖mvfderiv (IM n) (P ∘ (G-F)) x v‖≤_
  rw [Reference.mvfderiv_linear_postcomp (u:=G-F) (x:=x) P (((hG.sub hF) x).mdifferentiableAt (by simp)),restore]
  have gg : MDifferentiableAt (IM n) (IM (criticalDim n)) (G-initial) x :=
    ((hG.sub hI) x).mdifferentiableAt (by simp)
  have ff : MDifferentiableAt (IM n) (IM (criticalDim n)) (F-initial) x :=
    ((hF.sub hI) x).mdifferentiableAt (by simp)
  rw [mvfderiv_sub gg ff]
  change ‖P (mvfderiv (IM n) (G-initial) x v-mvfderiv (IM n) (F-initial) x v)‖≤_
  exact (P.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) normP).trans
    ((norm_sub_le _ _).trans ((add_le_add (raw _ (g' x) v) (raw _ (f x) v)).trans_eq (by ring))))

/-- Uniform relative estimates on physical prefixes pay every consecutive
increment. The installed length and every stored difference are specified. -/
theorem native_finite_installation_of_prefixes (g : Reference.Draft.Metric n M)
    (P : Eu (criticalDim n) →L[ℝ] Eu a) (normP : ‖P‖≤1) (F : ℕ → M → Eu (criticalDim n)) (length : ℕ)
    (raw : M → Eu (criticalDim n)) (first : F 0=raw) (L η B V : ℝ) (bpos : 0≤B)
    (regular : ∀ j≤length, ContMDiff (IM n) (IM (criticalDim n)) ∞ (F j))
    (val : ∀ j≤length, ∀ x, ‖F j x-raw x‖≤V)
    (payD : (length:ℝ)*(2*B)≤L) (payV : (length:ℝ)*(2*V)≤η) :
    letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ j≤length, ∀ x, ‖mfderiv (IM n) (IM (criticalDim n)) (F j-raw) x‖≤B) →
    ∃ I : FiniteInstallationTo g (P ∘ raw) P (F length) L η,
      I.K=length ∧ I.F=F ∧ I.U=(fun j => F (j+1)-F j) := by
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro der
  have hRaw : ContMDiff (IM n) (IM (criticalDim n)) ∞ raw := first ▸ regular 0 (Nat.zero_le _)
  let fee : ℝ≥0 := ⟨2*B,by positivity⟩
  let I : FiniteInstallationTo g (P ∘ raw) P (F length) L η := {
    K := length
    F := F
    U := fun j => F (j+1)-F j
    lip := fun _ => fee
    value := fun _ => 2*V
    rawHeight := fun x => congrArg (fun f : M → Eu (criticalDim n) => P (f x)) first
    installed := rfl
    step := fun j _ x => by change F (j+1) x=F j x+(F (j+1) x-F j x); abel
    regular := fun j hj => (P.contMDiff.comp ((regular (j+1) (by omega)).sub (regular j hj.le))).of_le (by simp)
    derivativeBound := fun j hj => projected_relative_step g P normP (F j) (F (j+1)) raw
      (regular j hj.le) (regular (j+1) (by omega)) hRaw B bpos (der j hj.le) (der (j+1) (by omega))
    valueBound := by
      intro j hj x
      change ‖P (F (j+1) x-F j x)‖≤2*V
      have d := P.le_opNorm (F (j+1) x-F j x)
      apply d.trans ((mul_le_of_le_one_left (norm_nonneg _) normP).trans ?_)
      rw [show F (j+1) x-F j x=(F (j+1) x-raw x)-(F j x-raw x) by abel]
      exact (norm_sub_le _ _).trans ((add_le_add (val (j+1) (by omega) x) (val j hj.le x)).trans_eq (by ring))
    derivativeBudget := by
      have coeFee : (fee : ℝ) = 2*B := rfl
      simpa only [coeFee, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using payD
    valueBudget := by simpa using payV }
  exact ⟨I,rfl,rfl,rfl⟩

/-- For a prescribed pair of margins the amplitude is chosen before the
H2 horizontal witness or any pulse width. The finite number of performed
increments appears only in this late amplitude decision. -/
theorem native_installation_amplitude (count : ℕ) (a K cb db : ℝ) (ha : 0<a)
    (nn : 0≤K) (hc : 0<cb) (hd : 0<db) :
    ∃ α>0, α≤1 ∧ ∀ A : ℝ, 0<A → A<α →
      (count:ℝ)*(2*((2/a)*(K*A)))≤cb/2 ∧ (count:ℝ)*(2*(K*A))≤db/4 := by
  let «D» := (count:ℝ)*(2*((2/a)*K))
  let V := (count:ℝ)*(2*K)
  have d : 0≤«D» := by dsimp only [«D»]; positivity
  have v : 0≤V := by dsimp only [V]; positivity
  have denD : 0<1+«D» := by linarith
  have denV : 0<1+V := by linarith
  let α := min 1 (min ((cb/2)/(1+«D»)) ((db/4)/(1+V)))
  refine ⟨α,lt_min zero_lt_one (lt_min (div_pos (half_pos hc) denD) (div_pos (by linarith) denV)),
    min_le_left _ _,?_⟩
  intro A hp small
  have inner := small.trans_le (min_le_right _ _)
  have dpaid := (lt_div_iff₀ denD).mp (inner.trans_le (min_le_left _ _))
  have vpaid := (lt_div_iff₀ denV).mp (inner.trans_le (min_le_right _ _))
  dsimp only [«D»] at dpaid
  dsimp only [V] at vpaid
  constructor <;> nlinarith only [dpaid,vpaid,hp]

end PhysicalPath

section GraphInstallation

set_option Elab.async false in
/-- Reserve the margins and the common amplitude before specifying a last
position. The whole history, including its final increment, is literal. -/
private theorem native_installation_for_position.{uM,uPatch}
    {n m k : ℕ} {M : Type uM} {Patch : Type uPatch}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
    (hn : 7≤n) (g : Reference.Draft.Metric n M)
    (b : M → Eu (2*n+1)) (hb : ContMDiff (IM n) (IM (2*n+1)) ∞ b) (binj : Injective b)
    (bimm : ∀ x, Injective (mfderiv (IM n) (IM (2*n+1)) b x)) (δ : ℝ) (δpos : 0<δ) :
    letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distG := fun x y : M => (riemannianEDist (IM n) x y).toReal
    let P : Eu (criticalDim n) →L[ℝ] Eu (2*n+1) := nativeInstalledHeightProjection n hn
    ∃ cb db : ℝ, Reference.Draft.heightMargins (fun x => δ • b x) distG cb db ∧
      ∀ a Kpre Kterm : ℝ, 0<a → 0≤Kpre → 0≤Kterm → ∃ α>0, α≤1 ∧
      ∀ A : ℝ, 0<A → A<α → ∀ (u : M → Eu (2*n-1)) (data : Recipe M m k)
        (bank : InitialColumns M (criticalDim n) m k) (r : Fin m → EntryScale) (σ : Fin m → ℝ)
        (pulse r₀ term : EntryScale) (μp μ : ℝ), (r₀:ℝ)≤1 → (term:ℝ)≤r₀ → 0≤μ → μ≤A →
        let raw : M → Eu (criticalDim n) := initialCriticalGraph hn δ u b
        let maps : ℕ → M → Eu (criticalDim n) := historyMap (n:=n) data bank raw r σ pulse μp
        let pre : M → Eu (criticalDim n) := maps (m+1)
        ∀ last : M → Eu (criticalDim n),
        let F : ℕ → M → Eu (criticalDim n) := nativeInstalledHistory (n:=n) data bank raw r σ pulse μp last
        ∀ (e : Patch → OpenPartialHomeomorph M (Eu n)) (U : Patch → Set (Eu n)),
        (∀ i, e i∈IsManifold.maximalAtlas (IM n) ∞ M) → (∀ i,U i⊆(e i).target) →
        (∀ x, ∃ i, ∃ z∈U i,(e i).symm z=x) →
        (∀ x v, |originalResidual g raw x v v|≤(1/2:ℝ)*g.inner x v v) →
        (∀ i z, z∈U i → ∀ v : Eu n, a*‖v‖≤‖fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z v‖) →
        (∀ j≤m+1, ContMDiff (IM n) (IM (criticalDim n)) ∞ (maps j)) →
        (∀ j≤m+1, ∀ x, ‖maps j x-raw x‖≤Kpre*A*(r₀:ℝ)) →
        (∀ j≤m+1, ∀ i z, z∈U i → ‖fderiv ℝ (maps j ∘ ((e i).symm : Eu n → M)) z-
          fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z‖≤Kpre*A) →
        ContMDiff (IM n) (IM (criticalDim n)) ∞ last →
        (∀ x, ‖(last-pre) x‖≤(term:ℝ)*μ*Kterm) →
        (∀ i z, z∈U i → ‖fderiv ℝ ((last-pre) ∘ ((e i).symm : Eu n → M)) z‖≤μ*Kterm) →
        ∃ I : FiniteInstallationTo g (fun x => δ • b x) P last (cb/2) (db/4),
          I.K=m+2 ∧ I.F=F ∧ I.U=(fun j => F (j+1)-F j) ∧
          (∀ j≤m+1, I.F j=maps j) ∧ I.F (m+2)=last ∧
          Reference.Draft.heightMargins (P ∘ last) distG (cb/2) (db/2) ∧
          Topology.IsClosedEmbedding last := by
  classical
  letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distG P
  refine (Reference.exists_heightMargins_of_injective_immersion g b (hb.of_le (by simp)) binj bimm).elim ?_
  intro c below
  refine below.elim ?_
  intro d hb₀
  have height : Reference.Draft.heightMargins (fun x => δ • b x) distG (δ*c) (δ*d) :=
    Reference.heightMargins_scaled_isometry hb₀ δpos (LinearIsometry.id : Eu (2*n+1) →ₗᵢ[ℝ] Eu (2*n+1))
  refine ⟨δ*c,δ*d,height,?_⟩
  intro a Kpre Kterm ha np nt
  let K := Kpre+Kterm
  refine (native_installation_amplitude (m+2) a K (δ*c) (δ*d) ha (add_nonneg np nt)
    height.1 height.2.1).elim ?_
  intro α paid
  have pay := paid.2.2
  refine ⟨α,paid.1,paid.2.1,?_⟩
  intro A hA less u data bank r σ pulse r₀ term μp μ unit width μnn slope raw maps pre last F
    e U he target covers half floor reg val der lastReg lastVal lastDer
  have atPre (j : ℕ) (hj : j≤m+1) : F j=maps j := by
    dsimp only [F, nativeInstalledHistory]
    exact if_pos hj
  have atEnd : F (m+2)=last := by
    dsimp only [F, nativeInstalledHistory]
    exact if_neg (show ¬m+2≤m+1 by omega)
  have begins : F 0=raw := nativeInstalledHistory_first (n:=n) data bank raw r σ pulse μp last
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
    (nativeInstalledHeightProjection_contraction n hn) F (m+2) raw begins (δ*c/2) (δ*d/4) ((2/a)*(K*A)) (K*A)
    (mul_nonneg (div_nonneg (by norm_num) ha.le) kn) regF vals (pay A hA less).1 (pay A hA less).2 derivatives
  have projected : P ∘ raw=(fun x => δ • b x) := funext (nativeInstalledHeightProjection_initial hn δ u b)
  rw [projected,atEnd] at cert
  obtain ⟨I,hI,same,moves⟩ := cert
  have retained : Reference.Draft.heightMargins (P ∘ last) distG ((δ*c)/2) ((δ*d)/2) := by
    simpa only [Function.comp_def,show δ*c-δ*c/2=δ*c/2 by ring,show δ*d-2*(δ*d/4)=δ*d/2 by ring] using
      I.heightMargins (cb:=δ*c) (db:=δ*d) height (by linarith only [height.1]) (by linarith only [height.2.1])
  refine ⟨I,hI,same,moves,?_,?_,retained,
    Reference.isClosedEmbedding_of_projected_heightMargins lastReg.continuous P retained⟩
  · intro j hj; rw [same,atPre j hj]
  · rw [same,atEnd]

private abbrev entryTerminalUpdate.{uM,uReg,uRes,uAx,uMode,uSite,uDonor,uCopy,uW}
    {n m : ℕ} {M : Type uM} {Reg : Type uReg}
    {Res : Type uRes} {Ax : Type uAx} {Mode : Type uMode} {Site : Type uSite}
    {Donor : Type uDonor} {Copy : Type uCopy}
    [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
    [Fintype Reg] [Fintype Donor] [Fintype Copy]
    {W : M → Type uW} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    (T : TerminalFourierData Reg Res Mode M W) («D» : SlowDebit.FourPartData (Fin m) Res Ax Mode Site M)
    (L : ∀ x : M, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu (criticalDim n)) (receive : Ax → Fin (m+1))
    (mat : TerminalReceiverMaterials (physicalTerminalLabels «D») Donor Copy M n (criticalDim n) (criticalDim n))
    (pre : M → Eu (criticalDim n)) (term : EntryScale) (μ C : ℝ) : M → Eu (criticalDim n) :=
  terminalInstalledMap (n:=n) (N:=criticalDim n) (W:=W) T «D» (fun x : M => terminalWeakReader (L x))
    (fun (i : Ax) (x : M) => terminalNamedAxis (L x) (receive i)) mat pre term μ C

private abbrev everyEntryTerminal.{uM,uReg,uRes,uAx,uMode,uSite,uDonor,uCopy,uW}
    {n m : ℕ} {M : Type uM} {Reg : Type uReg}
    {Res : Type uRes} {Ax : Type uAx} {Mode : Type uMode} {Site : Type uSite}
    {Donor : Type uDonor} {Copy : Type uCopy}
    [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
    [Fintype Reg] [Fintype Donor] [Fintype Copy]
    {W : M → Type uW} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    (pre : M → Eu (criticalDim n)) (term : EntryScale) (μ C : ℝ)
    (property : (M → Eu (criticalDim n)) → Prop) : Prop :=
  ∀ (T : TerminalFourierData Reg Res Mode M W) («D» : SlowDebit.FourPartData (Fin m) Res Ax Mode Site M)
    (L : ∀ x : M, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu (criticalDim n)) (receive : Ax → Fin (m+1))
    (mat : TerminalReceiverMaterials (physicalTerminalLabels «D») Donor Copy M n (criticalDim n) (criticalDim n)),
    let last : M → Eu (criticalDim n) := entryTerminalUpdate (n:=n) (m:=m) (W:=W) T «D» L receive mat pre term μ C
    property last

set_option Elab.async false in
/-- Reserve the entire finite installation in the actual vertical
height before choosing the horizontal graph or the stage scales.
Both geometric separation clauses are retained. -/
theorem native_terminal_finite_installation.{uM,uPatch,uReg,uRes,uAx,uMode,uSite,uDonor,uCopy,uW}
    {n m k : ℕ} {M : Type uM} {Patch : Type uPatch} {Reg : Type uReg}
    {Res : Type uRes} {Ax : Type uAx} {Mode : Type uMode} {Site : Type uSite}
    {Donor : Type uDonor} {Copy : Type uCopy}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
    [Fintype Reg] [Fintype Donor] [Fintype Copy]
    {W : M → Type uW} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    (hn : 7≤n) (g : Reference.Draft.Metric n M)
    (b : M → Eu (2*n+1)) (hb : ContMDiff (IM n) (IM (2*n+1)) ∞ b) (binj : Injective b)
    (bimm : ∀ x, Injective (mfderiv (IM n) (IM (2*n+1)) b x)) (δ : ℝ) (δpos : 0<δ) :
    let distG : M → M → ℝ :=
      letI : RiemannianBundle (TangentSpace (IM n) : M → Type _) := ⟨g.toRiemannianMetric⟩
      fun x y : M => (riemannianEDist (IM n) x y).toReal
    let P : Eu (criticalDim n) →L[ℝ] Eu (2*n+1) := nativeInstalledHeightProjection n hn
    ∃ cb db : ℝ, Reference.Draft.heightMargins (fun x => δ • b x) distG cb db ∧
      ∀ a Kpre Kterm : ℝ, 0<a → 0≤Kpre → 0≤Kterm → ∃ α>0, α≤1 ∧
      ∀ A : ℝ, 0<A → A<α → ∀ (u : M → Eu (2*n-1)) (data : Recipe M m k)
        (bank : InitialColumns M (criticalDim n) m k) (r : Fin m → EntryScale) (σ : Fin m → ℝ)
        (pulse r₀ term : EntryScale) (μp μ C : ℝ), (r₀:ℝ)≤1 → (term:ℝ)≤r₀ → 0≤μ → μ≤A →
        let raw : M → Eu (criticalDim n) := initialCriticalGraph hn δ u b
        let maps : ℕ → M → Eu (criticalDim n) := historyMap (n:=n) data bank raw r σ pulse μp
        let pre : M → Eu (criticalDim n) := maps (m+1)
        everyEntryTerminal (Reg:=Reg) (Res:=Res) (Ax:=Ax) (Mode:=Mode) (Site:=Site)
          (Donor:=Donor) (Copy:=Copy) (n:=n) (m:=m) (W:=W) pre term μ C fun last =>
        let F : ℕ → M → Eu (criticalDim n) := nativeInstalledHistory (n:=n) data bank raw r σ pulse μp last
        ∀ (e : Patch → OpenPartialHomeomorph M (Eu n)) (U : Patch → Set (Eu n)),
        (∀ i, e i∈IsManifold.maximalAtlas (IM n) ∞ M) → (∀ i,U i⊆(e i).target) →
        (∀ x, ∃ i, ∃ z∈U i,(e i).symm z=x) →
        (∀ x v, |originalResidual g raw x v v|≤(1/2:ℝ)*g.inner x v v) →
        (∀ i z, z∈U i → ∀ v : Eu n, a*‖v‖≤‖fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z v‖) →
        (∀ j≤m+1, ContMDiff (IM n) (IM (criticalDim n)) ∞ (maps j)) →
        (∀ j≤m+1, ∀ x, ‖maps j x-raw x‖≤Kpre*A*(r₀:ℝ)) →
        (∀ j≤m+1, ∀ i z, z∈U i → ‖fderiv ℝ (maps j ∘ ((e i).symm : Eu n → M)) z-
          fderiv ℝ (raw ∘ ((e i).symm : Eu n → M)) z‖≤Kpre*A) →
        ContMDiff (IM n) (IM (criticalDim n)) ∞ last →
        (∀ x, ‖(last-pre) x‖≤(term:ℝ)*μ*Kterm) →
        (∀ i z, z∈U i → ‖fderiv ℝ ((last-pre) ∘ ((e i).symm : Eu n → M)) z‖≤μ*Kterm) →
        ∃ I : FiniteInstallationTo g (fun x => δ • b x) P last (cb/2) (db/4),
          I.K=m+2 ∧ I.F=F ∧ I.U=(fun j => F (j+1)-F j) ∧
          (∀ j≤m+1, I.F j=maps j) ∧ I.F (m+2)=last ∧
          Reference.Draft.heightMargins (P ∘ last) distG (cb/2) (db/2) ∧
          Topology.IsClosedEmbedding last := by
  intro distG P
  refine (native_installation_for_position (m:=m) (k:=k) (Patch:=Patch) hn g b hb binj bimm δ δpos).elim ?_
  intro cb second
  refine second.elim ?_
  intro db retained
  refine ⟨cb,db,retained.1,?_⟩
  intro a Kpre Kterm ha np nt
  refine (retained.2 a Kpre Kterm ha np nt).elim ?_
  intro α paid
  have install := paid.2.2
  refine ⟨α,paid.1,paid.2.1,?_⟩
  intro A hA less u data bank r σ pulse r₀ term μp μ C unit width μnn slope raw maps pre
  unfold everyEntryTerminal
  intro T «D» L receive mat last
  exact install A hA less u data bank r σ pulse r₀ term μp μ unit width μnn slope
    last

variable {n m k : ℕ} {M Patch Reg Res Ax Mode Site Donor Copy : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- The four purchased diagonal terms are squares. In the actual terminal
family the pulse coefficient is its reference energy, and the residual
coefficient is the sum of the two physical Fourier quadratures. -/
theorem installed_four_part_nonnegative (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData (Fin m) Res Ax Mode Site M) (P : M → Eu (2*n-1))
    (recipe : Recipe M m k) (v : Fin k → M → Eu (2*n-1))
    (hv : ∀ i x, recipe.weight i x≠0 → v i x∈normalSpace (I:=IM n) P x)
    (pulse : ∀ x,«D».pulseEnergy x=referencePulseEnergy recipe P v hv x (2*Real.pi))
    (A : ℝ) (x : M) (q : TangentSpace (IM n) x) :
    0≤(T.install «D»).family A x q q := by
  let actualDebit := T.install «D»
  have ep : 0≤actualDebit.pulseEnergy x := by
    change 0≤«D».pulseEnergy x
    rw [pulse]
    exact PulseCompanion.energy_nonneg _ _
  have er (j : Res) : 0≤actualDebit.residualEnergy j x := by
    change 0≤(1/2:ℝ)*∑ i : Fin 2, (‖T.cosAccel j x i‖^2+‖T.sinAccel j x i‖^2)/(TerminalFourierData.harmonicOrder i:ℝ)^2
    positivity
  change 0≤actualDebit.family A x q q
  rw [SlowDebit.FourPartData.family_apply]
  apply mul_nonneg (sq_nonneg _)
  apply add_nonneg
  · apply add_nonneg
    · apply add_nonneg
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_self_nonneg _)
      · exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ep) (mul_self_nonneg _)
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (er i)) (mul_self_nonneg _)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
        (sq_nonneg _)) (sq_nonneg _)) (mul_self_nonneg _)

theorem actual_h2_graph_strictly_short (hn : 7≤n) (g : Reference.Draft.Metric n M)
    (u P : M → Eu (2*n-1)) (b : M → Eu (2*n+1)) (δ A : ℝ)
    (T : TerminalFourierData Reg Res Mode M W) («D» : SlowDebit.FourPartData (Fin m) Res Ax Mode Site M)
    (recipe : Recipe M m k) (v : Fin k → M → Eu (2*n-1))
    (hv : ∀ i x, recipe.weight i x≠0 → v i x∈normalSpace (I:=IM n) P x)
    (pulse : ∀ x,«D».pulseEnergy x=referencePulseEnergy recipe P v hv x (2*Real.pi))
    (gap : ∀ x q, q≠0 → 0<originalResidual g (initialCriticalGraph hn δ u b) x q q-
      (T.install «D»).family A x q q) :
    ∀ x q, q≠0 → inducedMetric (I:=IM n) (initialCriticalGraph hn δ u b) x q q<g.inner x q q := by
  intro x q nonzero
  have paid := installed_four_part_nonnegative T «D» P recipe v hv pulse A x q
  have free := gap x q nonzero
  change 0<(g.inner x q q-inducedMetric (I:=IM n) (initialCriticalGraph hn δ u b) x q q)-_ at free
  linarith

end GraphInstallation

section TwoSlotInvoice

variable {n m k : ℕ} {M Reg Ord Res Ax Mode Site : Type*} [Fintype Reg]
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- Pull the terminal portion of the four-part invoice back through the
actual inverse chart. The master phases are the same registered integer
readings in both charts. Off-diagonal test arguments are independent. -/
theorem native_terminal_debit_pullback (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData Ord Res Ax Mode Site M) (sep : T.RowSeparation «D»)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (A : ℝ) (z : Eu n) (hz : z∈e.target) (p q : Eu n) :
    let inv := (e.symm : Eu n → M)
    let I := inverseChartTangent e z
    terminalDebit (terminalFourierChartData T inv) (terminalDebitChartData «D» inv) A z p q =
      formalTrigMean (T.residualGram «D» A (inv z) (I p) (I q)) +
        ∑ i∈«D».axes, formalTrigMean (T.masterGram «D» A i (inv z) (I p) (I q)) := by
  intro inv I
  let T' := terminalFourierChartData T inv
  let localDebit := terminalDebitChartData «D» inv
  have sep' : T'.RowSeparation localDebit := ⟨sep.master,sep.masterOpp,sep.residual,sep.residualOpp⟩
  have registered (row : Reg → ℤ) : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (T.read row) := by
    change ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (fun x => ∑ i : Reg, (row i : ℝ) * T.slow x i)
    apply ContMDiff.sum
    intro i _
    exact (show ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (row i : ℝ)) from contMDiff_const).mul
      ((contMDiff_pi_module_iff.mp slow) i)
  have pull (row : Reg → ℤ) (v : Eu n) :
      mvfderiv (IM n) (T'.read row) z v=mvfderiv (IM n) (T.read row) (inv z) (I v) := by
    rw [mvfderiv_eq_fderiv]
    exact (chartPhase_apply (T.read row) (registered row) e he z hz v).symm
  have residual : formalTrigMean (T'.residualGram localDebit A z p q)=
      formalTrigMean (T.residualGram «D» A (inv z) (I p) (I q)) := by
    rw [T'.residualMean_of_separated localDebit A z p q sep'.residual sep'.residualOpp,
      T.residualMean_of_separated «D» A (inv z) (I p) (I q) sep.residual sep.residualOpp]
    apply congrArg (fun a : ℝ => A^2 * a)
    apply Finset.sum_congr rfl
    intro j _
    change _ * (mvfderiv (IM n) (T'.read (T.residualRow j)) z p *
      mvfderiv (IM n) (T'.read (T.residualRow j)) z q) = _
    simp only [pull] <;> rfl
  have master (i : Ax) (hi : i∈«D».axes) : formalTrigMean (T'.masterGram localDebit A i z p q)=
      formalTrigMean (T.masterGram «D» A i (inv z) (I p) (I q)) := by
    rw [T'.masterMean_of_axis_separation localDebit A i z p q (sep'.master i hi) (sep'.masterOpp i hi),
      T.masterMean_of_axis_separation «D» A i (inv z) (I p) (I q) (sep.master i hi) (sep.masterOpp i hi)]
    apply congrArg (fun a : ℝ => A^2 * a)
    apply Finset.sum_congr rfl
    intro pair _
    rw [T'.masterPhase_eq_integerRead localDebit,T.masterPhase_eq_integerRead «D»,pull,pull] <;> rfl
  have subtractBackground (b r m : ℝ) : (b+r+m)-b=r+m := by ring
  calc
    _ = formalTrigMean (T'.residualGram localDebit A z p q)+
        ∑ i∈localDebit.axes, formalTrigMean (T'.masterGram localDebit A i z p q) := subtractBackground _ _ _
    _ = _ := congrArg₂ (·+·) residual (Finset.sum_congr rfl master)

/-- The two earlier entries are exactly the ordinary sum and the pulse
energy term in the preterminal Gram estimate. -/
def nativePrefixDebitCoordinates (recipe : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k)
    (raw : M → Eu (criticalDim n)) (r : Fin m → EntryScale) (σ : Fin m → ℝ) (μp : ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (z : Eu n) : ChartForm (Eu n) :=
  let chart := recipe.inChart e
  let old := ordinaryPrefix (n:=n) recipe bank raw r σ m
  (∑ i, (σ i)^2 • ordinaryDebit (chart.amplitude i) (chart.phase i) z) +
    μp^2 • PulseStageMetricBudget.debit (fun p : Eu n × ℝ => pulseK recipe bank old (e.symm p.1,p.2))
      chart.pulseAmplitude chart.pulsePhase z

theorem native_prefix_purchases_apply (recipe : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k)
    (raw : M → Eu (criticalDim n)) (r : Fin m → EntryScale) (σ : Fin m → ℝ) (s : EntryScale) (μp : ℝ)
    (φ : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.phase j)) (ψ : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ recipe.pulsePhase)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (z : Eu n) (hz : z∈e.target) (p q : Eu n) :
    nativePrefixDebitCoordinates recipe bank raw r σ μp e z p q =
      ∑ j∈Finset.range (m+1), historyDebit (n:=n) recipe bank raw r σ s μp j (e.symm z)
        (inverseChartTangent e z p) (inverseChartTangent e z q) := by
  rw [Finset.sum_range_succ,← Fin.sum_univ_eq_sum_range]
  simp only [nativePrefixDebitCoordinates,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro i _
    exact (historyDebit_ordinary_chart recipe bank raw r σ s μp i e he z hz (φ i) p q).symm
  · have h := historyDebit_pulse_chart recipe bank raw r σ s μp e he z hz ψ p q
    simp only [realize, if_pos (Nat.le_refl m)] at h
    exact h.symm

theorem native_window_two_slot_purchase (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData (Fin m) Res Ax Mode Site M) (sep : T.RowSeparation «D»)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (recipe : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k) (raw : M → Eu (criticalDim n))
    (r : Fin m → EntryScale) (σ : Fin m → ℝ) (s : EntryScale) (μp A : ℝ)
    (φ : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.phase j)) (ψ : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ recipe.pulsePhase)
    (book : ∀ x v w, (T.install «D»).family A x v w -
      (∑ j∈Finset.range (m+1),historyDebit (n:=n) recipe bank raw r σ s μp j x v w)=
      formalTrigMean (T.residualGram «D» A x v w)+∑ i∈«D».axes,formalTrigMean (T.masterGram «D» A i x v w))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (z : Eu n) (hz : z∈e.target) (p q : Eu n) :
    (T.install «D»).family A (e.symm z) (inverseChartTangent e z p) (inverseChartTangent e z q)=
      nativePrefixDebitCoordinates recipe bank raw r σ μp e z p q +
      terminalDebit (terminalFourierChartData T (e.symm : Eu n → M)) (terminalDebitChartData «D» (e.symm : Eu n → M)) A z p q := by
  rw [native_prefix_purchases_apply recipe bank raw r σ s μp φ ψ e he z hz,
    native_terminal_debit_pullback T «D» sep slow e he A z hz]
  exact (sub_eq_iff_eq_add.mp (book _ _ _)).trans (add_comm _ _)

end TwoSlotInvoice

section InstalledGram

variable {n m k : ℕ} {M Reg Res Ax Mode Site Donor Copy : Type*}
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) nativeEntryFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

/-- Signed error of the entire ordinary and pulse prefix, before dividing
by the terminal slope. This expression is the Family preterminal budget. -/
def nativePrefixGramError (recipe : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k)
    (raw : M → Eu (criticalDim n)) (r : Fin m → EntryScale) (σ : Fin m → ℝ) (s : EntryScale) (μp : ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (z : Eu n) : ChartForm (Eu n) :=
  let pre := historyMap (n:=n) recipe bank raw r σ s μp (m+1)
  nativeChartGramForm (fderiv ℝ (pre ∘ (e.symm : Eu n → M)) z) -
    nativeChartGramForm (fderiv ℝ (raw ∘ (e.symm : Eu n → M)) z) -
    nativePrefixDebitCoordinates recipe bank raw r σ μp e z

theorem native_prefix_gram_price (recipe : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k)
    (raw : M → Eu (criticalDim n)) (r : Fin m → EntryScale) (σ : Fin m → ℝ) (s : EntryScale) (μp : ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (O : Set (Eu n)) (J : ℕ) (η μ : ℝ) :
    let d := recipe.inChart e
    let old := ordinaryPrefix (n:=n) recipe bank raw r σ m
    let pre := historyMap (n:=n) recipe bank raw r σ s μp (m+1)
    JetBudget J s O O (fun z => nativeChartGramForm (fderiv ℝ (pre ∘ (e.symm : Eu n → M)) z) -
      nativeChartGramForm (fderiv ℝ (raw ∘ (e.symm : Eu n → M)) z) -
      (∑ i, (σ i)^2 • ordinaryDebit (d.amplitude i) (d.phase i) z) -
      μp^2 • PulseStageMetricBudget.debit (fun q : Eu n × ℝ => pulseK recipe bank old (e.symm q.1,q.2))
        d.pulseAmplitude d.pulsePhase z) (η*μ^2) →
      JetBudget J s O O (nativePrefixGramError recipe bank raw r σ s μp e) (η*μ^2) := by
  intro d old pre paid
  have same : nativePrefixGramError recipe bank raw r σ s μp e =
      (fun z => nativeChartGramForm (fderiv ℝ (pre ∘ (e.symm : Eu n → M)) z) -
      nativeChartGramForm (fderiv ℝ (raw ∘ (e.symm : Eu n → M)) z) -
      (∑ i, (σ i)^2 • ordinaryDebit (d.amplitude i) (d.phase i) z) -
      μp^2 • PulseStageMetricBudget.debit (fun q : Eu n × ℝ => pulseK recipe bank old (e.symm q.1,q.2))
        d.pulseAmplitude d.pulsePhase z) := by
    funext z
    dsimp only [nativePrefixGramError,nativePrefixDebitCoordinates]
    rw [sub_add_eq_sub_sub]
  rw [same]
  exact paid

private theorem chartGram_original (G : M → Eu (criticalDim n)) (sg : ContMDiff (IM n) (IM (criticalDim n)) ∞ G)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (z : Eu n) (hz : z∈e.target) (p q : Eu n) :
    nativeChartGramForm (fderiv ℝ (G ∘ (e.symm : Eu n → M)) z) p q =
      inducedMetric (I:=IM n) G (e.symm z) (inverseChartTangent e z p) (inverseChartTangent e z q) := by
  change inner ℝ (fderiv ℝ (G ∘ _) z p) (fderiv ℝ (G ∘ _) z q)=_
  rw [fderiv_chart_repr_apply G e he hz ((sg _).mdifferentiableAt (by simp)) p,
    fderiv_chart_repr_apply G e he hz ((sg _).mdifferentiableAt (by simp)) q]
  rfl

/-- Equality of the three native tensor fields on the *open* terminal
window. The change in centering of the final position is a constant.
The sign of both purchased Gram errors is negative. -/
theorem native_window_entry_balance (T : TerminalFourierData Reg Res Mode M W)
    («D» : SlowDebit.FourPartData (Fin m) Res Ax Mode Site M) (sep : T.RowSeparation «D»)
    (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (recipe : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k)
    (raw : M → Eu (criticalDim n)) (r : Fin m → EntryScale) (σ : Fin m → ℝ) (pulse : EntryScale) (μp A : ℝ)
    (φ : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.phase j)) (ψ : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ recipe.pulsePhase)
    (book : ∀ x v w, (T.install «D»).family A x v w -
      (∑ j∈Finset.range (m+1),historyDebit (n:=n) recipe bank raw r σ pulse μp j x v w)=
      formalTrigMean (T.residualGram «D» A x v w)+∑ i∈«D».axes,formalTrigMean (T.masterGram «D» A i x v w))
    (g g' : Reference.Draft.Metric n M) (u : M → Eu (2*n-1))
    (hraw : ContMDiff (IM n) (IM (criticalDim n)) ∞ raw)
    (background : ∀ x p q, originalResidual g raw x p q=g'.inner x p q-inducedMetric (I:=IM n) u x p q)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (w : Window Reg (physicalTerminalLabels «D») Donor Copy n (criticalDim n) (criticalDim n))
    (last : M → Eu (criticalDim n)) (offset : Eu (criticalDim n))
    (hnew : ContMDiff (IM n) (IM (criticalDim n)) ∞ last)
    (opened : IsOpen w.domain) (target : MapsTo w.point w.domain e.target) (positive : 0<w.μ)
    (paid : ∀ y∈w.domain, ∀ p q, w.μ^2*w.main.mean (w.point y) p q=
      terminalDebit (terminalFourierChartData T (e.symm : Eu n → M))
        (terminalDebitChartData «D» (e.symm : Eu n → M)) A (w.point y) p q) :
    let pre := historyMap (n:=n) recipe bank raw r σ pulse μp (m+1)
    let H := (T.install «D»).family (n:=n) A
    ContMDiff (IM n) (IM (criticalDim n)) ∞ pre →
    EqOn (nativePosition (pre ∘ (e.symm : Eu n → M)) w.center w.scale) w.old w.domain →
    EqOn (nativePosition (last ∘ (e.symm : Eu n → M)) w.center w.scale)
      (fun y => (w.old+w.Z) y-offset) w.domain →
    EqOn (fun y => chartHistoryTensor g w.μ last e (w.point y))
      (fun y => (w.μ^2)⁻¹ • initialSlowDefectCoordinates g' H u e (w.point y) -
        (w.μ^2)⁻¹ • nativePrefixGramError recipe bank raw r σ pulse μp e (w.point y) - w.residual y) w.domain := by
  intro pre H reg old next y hy
  let z := w.point y
  let x := e.symm z
  let I := inverseChartTangent e z
  have zmem := target hy
  have oldD : fderiv ℝ (nativePosition (pre ∘ (e.symm : Eu n → M)) w.center w.scale) y =
      fderiv ℝ w.old y := (old.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq
  have newD : fderiv ℝ (nativePosition (last ∘ (e.symm : Eu n → M)) w.center w.scale) y =
      fderiv ℝ (fun z => (w.old+w.Z) z-offset) y := (next.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq
  rw [fderiv_sub_const] at newD
  apply ContinuousLinearMap.ext
  intro p
  apply ContinuousLinearMap.ext
  intro q
  have preW : inner ℝ (fderiv ℝ (nativePosition (pre ∘ (e.symm : Eu n → M)) w.center w.scale) y p)
      (fderiv ℝ (nativePosition (pre ∘ (e.symm : Eu n → M)) w.center w.scale) y q)=
      inducedMetric (I:=IM n) pre x (I p) (I q) := native_inducedMetric_apply pre reg e he w.center w.scale y zmem p q
  have lastW : inner ℝ (fderiv ℝ (nativePosition (last ∘ (e.symm : Eu n → M)) w.center w.scale) y p)
      (fderiv ℝ (nativePosition (last ∘ (e.symm : Eu n → M)) w.center w.scale) y q)=
      inducedMetric (I:=IM n) last x (I p) (I q) := native_inducedMetric_apply last hnew e he w.center w.scale y zmem p q
  rw [oldD] at preW
  rw [newD] at lastW
  have oldGram := chartGram_original raw hraw e he z zmem p q
  have preGram := chartGram_original pre reg e he z zmem p q
  have buy := native_window_two_slot_purchase T «D» sep slow recipe bank raw r σ pulse μp A φ ψ book e he z zmem p q
  have payment := paid y hy p q
  have graph := background x (I p) (I q)
  change g.inner x (I p) (I q)-inducedMetric (I:=IM n) raw x (I p) (I q)=_ at graph
  change H x (I p) (I q)=_+_ at buy
  change w.μ^2*w.main.mean z p q = terminalDebit (terminalFourierChartData T (e.symm : Eu n → M))
    (terminalDebitChartData «D» (e.symm : Eu n → M)) A z p q at payment
  rw [← payment] at buy
  change (w.μ^2)⁻¹*(g.inner x (I p) (I q)-inducedMetric (I:=IM n) last x (I p) (I q)) =
    (w.μ^2)⁻¹*(g'.inner x (I p) (I q)-H x (I p) (I q)-inducedMetric (I:=IM n) u x (I p) (I q)) -
    (w.μ^2)⁻¹*(nativeChartGramForm (fderiv ℝ (pre ∘ (e.symm : Eu n → M)) z) p q -
      nativeChartGramForm (fderiv ℝ (raw ∘ (e.symm : Eu n → M)) z) p q - nativePrefixDebitCoordinates recipe bank raw r σ μp e z p q) -
    ((w.μ^2)⁻¹*(inner ℝ (fderiv ℝ (w.old+w.Z) y p) (fderiv ℝ (w.old+w.Z) y q)-
      inner ℝ (fderiv ℝ w.old y p) (fderiv ℝ w.old y q))-w.main.mean z p q)
  rw [oldGram,preGram,lastW,preW,buy]
  have algebra (a b c d f h j k μ : ℝ) (ne : μ ≠ 0) (hg : a-b=c-d) :
      (μ^2)⁻¹*(a-f) = (μ^2)⁻¹*(c-(h+μ^2*j)-d) - (μ^2)⁻¹*(k-b-h) -
        ((μ^2)⁻¹*(f-k)-j) := by
    field_simp [ne]
    linarith only [hg]
  exact algebra _ _ _ _ _ _ _ _ _ positive.ne' graph

end InstalledGram

section SampleEstimate

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) nativeSampleFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

/-- Transfer a physical weighted jet to any smaller sampling radius,
including order zero. The center and the sampled point are arbitrary. -/
private theorem entry_affine_price {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : Eu n → Z) (c : Eu n) (s r : EntryScale) (down : (s:ℝ)≤r) (z : Eu n) (j : ℕ) (B : ℝ)
    (bill : (r:ℝ)^j*‖iteratedFDeriv ℝ j v (c+(s:ℝ) • z)‖≤B) :
    ‖iteratedFDeriv ℝ j (fun y => v (c+(s:ℝ) • y)) z‖≤B := by
  have pull := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling v c (inv_ne_zero s.property.ne') j z
  simp only [inv_inv] at pull
  rw [pull,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg s.property.le j)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le down j) (norm_nonneg _)).trans bill

private theorem entry_scaled_price {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : Eu n → Z) (y : Eu n) (j : ℕ) (μ prior : ℝ) (hp : 0 < μ)
    (reg : ContDiffAt ℝ j v y) (cost : ‖iteratedFDeriv ℝ j v y‖ ≤ prior * μ^2) :
    ‖iteratedFDeriv ℝ j ((μ^2)⁻¹ • v) y‖ ≤ prior := by
  rw [iteratedFDeriv_const_smul_apply reg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_left cost (inv_nonneg.mpr (sq_nonneg _))).trans_eq (by field_simp [hp.ne'])

/-- The slow graph field is smooth already. This local argument uses the
equalities on the whole open window, and in particular does not
differentiate an identity known only on a compact set of samples. -/
theorem native_entry_sample_estimate {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    (w : Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (g : Reference.Draft.Metric n M) (last : M → Eu (criticalDim n))
    (reg : ContMDiff (IM n) (IM (criticalDim n)) ∞ last) (μ : ℝ) (μpos : 0<μ)
    (s rp : EntryScale) (c y : Eu n) (width : (s:ℝ)≤rp) (lastWidth : w.scale=s) (slope : w.μ=μ)
    (slow early : Eu n → ChartForm (Eu n)) (U : Set (Eu n)) (opened : IsOpen U)
    (wOpen : IsOpen w.domain) (inside : w.observations⊆w.domain)
    (target : MapsTo w.point w.domain e.target) (zMem : c+(s:ℝ) • y∈U)
    (seen : terminalObservation w.center w.scale c s y∈w.observations)
    (J j : ℕ) (hj : j≤J) (pre tail initial : ℝ)
    (slowJet : ‖iteratedFDeriv ℝ j (fun z => slow (c+(s:ℝ) • z)) y‖≤ initial)
    (earlyPrice : JetBudget J rp U U early (pre*μ^2))
    (finalPrice : JetBudget J nativeScale w.domain w.observations w.residual tail)
    (balance : EqOn (fun z => chartHistoryTensor g w.μ last e (w.point z))
      (fun z => slow (w.point z)-(μ^2)⁻¹ • early (w.point z)-w.residual z) w.domain) :
    ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((s:ℝ)*μ) last (nativeChart e c s)) y‖≤ initial+pre+tail := by
  let shift := (s:ℝ)⁻¹ • (c-w.center)
  let atW := fun z : Eu n => shift+z
  let physical := fun z : Eu n => c+(s:ℝ) • z
  have sameShift (z : Eu n) : terminalObservation w.center w.scale c s z=atW z := by
    simp only [terminalObservation,lastWidth,div_self s.property.ne',one_smul,atW,shift]
  have exactPoint (z : Eu n) : w.point (atW z)=physical z := by
    change w.center+(w.scale:ℝ) • ((s:ℝ)⁻¹ • (c-w.center)+z)=c+(s:ℝ) • z
    rw [lastWidth,smul_add,smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
    abel
  rw [sameShift] at seen
  have aff : ContDiff ℝ ∞ physical := contDiff_const.add (contDiff_id.const_smul _)
  have affineShift : ContDiff ℝ ∞ atW := contDiff_const.add contDiff_id
  have oldAt := earlyPrice.1.contDiffAt (opened.mem_nhds zMem)
  have termAt := finalPrice.1.contDiffAt (wOpen.mem_nhds (inside seen))
  let S := slow ∘ physical
  let P := fun z => (μ^2)⁻¹ • early (physical z)
  let E := w.residual ∘ atW
  let H := chartHistoryTensor g μ last e ∘ physical
  have regP : ContDiffAt ℝ j P y := ((oldAt.comp y (aff.contDiffAt.of_le (by simp))).const_smul _).of_le (by exact_mod_cast hj)
  have regE : ContDiffAt ℝ j E y := (termAt.comp y (affineShift.contDiffAt.of_le (by simp))).of_le (by exact_mod_cast hj)
  have zt : physical y∈e.target := exactPoint y ▸ target (inside seen)
  have regH : ContDiffAt ℝ j H y := (((chartHistoryTensor_contDiffOn g μ last reg e he).contDiffAt
    (e.open_target.mem_nhds zt)).comp y aff.contDiffAt).of_le (by simp)
  have equal : H =ᶠ[𝓝 y] S-P-E := by
    filter_upwards [affineShift.continuous.continuousAt.preimage_mem_nhds (wOpen.mem_nhds (inside seen))] with z hz
    simpa only [H,S,P,E,Pi.sub_apply,Function.comp_apply,exactPoint,slope] using balance hz
  have smoothS : ContDiffAt ℝ j S y := ((regH.add regE).add regP).congr_of_eventuallyEq (by
    filter_upwards [equal] with z hz
    change S z=(H z+E z)+P z
    change H z=S z-P z-E z at hz
    rw [hz]; abel)
  have earlyBound := entry_affine_price early c s rp width y j (pre*μ^2) (earlyPrice.2.2 j hj _ zMem)
  have pricedP : ‖iteratedFDeriv ℝ j P y‖≤pre :=
    entry_scaled_price (early ∘ physical) y j μ pre μpos
      ((oldAt.comp y (aff.contDiffAt.of_le (by simp))).of_le (by exact_mod_cast hj)) earlyBound
  have pricedE : ‖iteratedFDeriv ℝ j E y‖≤tail := by
    have bound := entry_affine_price w.residual shift nativeScale nativeScale le_rfl y j tail (by
      simpa only [nativeScale,one_pow,one_mul,one_smul,atW] using finalPrice.2.2 j hj _ seen)
    simpa only [nativeScale,one_smul,E,atW,Function.comp_def] using bound
  rw [physicalMultiplier_nativeHistory_jet g last μ e he c s (show y∈(nativeChart e c s).target from zt) j]
  change ‖iteratedFDeriv ℝ j H y‖≤_
  have smoothSP : ContDiffAt ℝ j (S - P) y := smoothS.sub regP
  rw [(equal.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_sub_apply smoothSP regE,
    iteratedFDeriv_sub_apply smoothS regP]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add slowJet pricedP)) pricedE)

end SampleEstimate

section Entry

variable {n m k : ℕ} {M «ι» Reg Res Ax Mode Site Donor Copy : Type*}
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M]
  [Fintype «ι»] [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) nativeBookedFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

/-- Price the slow H2 allowance before its graph and the height of
the spatial scale after this one graph. Every smaller terminal radius
uses the same table even if all chart centers subsequently change. -/
theorem native_graph_entry_allowance (atlas : BufferedScalarAtlas «ι» n M) (g' : Reference.Draft.Metric n M)
    (h : ℝ) (hp : 0<h) : ∃ η>0, η≤h/4 ∧
      ∀ (g : Reference.Draft.Metric n M) (raw : M → Eu (criticalDim n)) (u : M → Eu (2*n-1))
        (H : Phase1.CovariantTwoTensorField n M) (μ η₀ : ℝ), 0<μ → 0≤η₀ →
        η₀≤η*μ^2/((m:ℝ)+2) → ContMDiff (IM n) (IM (2*n-1)) ∞ u → Phase1.IsSmoothSymmetricTensor H →
        (∀ x v w, originalResidual g raw x v w=g'.inner x v w-inducedMetric (I:=IM n) u x v w) →
        (∀ x v, v≠0 → 0<originalResidual g raw x v v-H x v v ∧ originalResidual g raw x v v-H x v v<η₀*g'.inner x v v) →
        ∀ (J : ℕ) (cap : ℝ), 0<cap → ∃ r : EntryScale, (r:ℝ)≤cap ∧ (r:ℝ)≤1 ∧
          RawHorizontalNativeTables atlas g' H u μ h J r := by
  obtain ⟨B,bp,chart⟩ := exists_rawHorizontalMetricPrice atlas g'
  have pos : 0<1+B^2 := by positivity
  let η := min (h/4) ((h/2)/(1+B^2))
  refine ⟨η,lt_min (by positivity) (div_pos (half_pos hp) pos),min_le_left _ _,?_⟩
  intro g raw u H μ η₀ μp nn quota regular smooth gram strict J cap cpos
  have epos : 0≤η := le_min (by positivity) (div_nonneg (half_pos hp).le pos.le)
  have small : η*B^2≤h/2 := by
    have hnum := (le_div_iff₀ pos).mp (show η≤(h/2)/(1+B^2) from min_le_right _ _)
    nlinarith only [hnum,epos]
  have den : 1≤(m:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have rawPrice : η₀≤η*μ^2 := quota.trans (div_le_self (mul_nonneg epos (sq_nonneg _)) den)
  apply native_tables_of_realized_graph atlas g g' raw u regular H smooth gram η₀ nn strict B chart μ h μp hp _ J cap cpos
  apply (div_le_iff₀ (sq_pos_of_pos μp)).mpr
  calc
    η₀*B^2 ≤ (η*μ^2)*B^2 := mul_le_mul_of_nonneg_right rawPrice (sq_nonneg _)
    _ = (η*B^2)*μ^2 := by ring
    _ ≤ (h/2)*μ^2 := mul_le_mul_of_nonneg_right small (sq_nonneg _)

/-- The lower-order geometric guard is booked before the installation.
The zero correction is measured in the true order-three chart norm,
and the same ball pays the smoothed correction on every admissible
smoothing width and every later smoothing order. -/
theorem native_initial_correction_ball (atlas : BufferedScalarAtlas «ι» n M)
    (g : Reference.Draft.Metric n M) (request : ℝ) (req : 0<request) :
    ∃ metricCap>0, metricCap≤1/2 ∧ WeightMetricAllowance g atlas metricCap ∧
      ∃ ρ>0, ρ≤1 ∧ ∀ (c : «ι» → Eu n) (s : EntryScale), (s:ℝ)≤1 →
        ∀ (J : ℕ) (width : ℝ), 0<width → 2*width≤atlas.radius →
        ∀ p : PhysicalIterationState (n:=n) (M:=M), ‖p.low atlas c s‖≤ρ →
          ‖p.low atlas c s‖<request ∧
          ‖atlas.lowPosition c s (atlas.smoothMap c s J width p.position)
            (atlas.smoothMap_contMDiff c s J width p.smooth)‖<request := by
  obtain ⟨cap,cp,half,geom,_⟩ := exists_prepaid_weight_geometry g atlas
  obtain ⟨ρ,rp,unit,prices⟩ := atlas.exists_common_lowPosition_radius (F:=Eu (criticalDim n)) req
  exact ⟨cap,cp,half,geom,ρ,rp,unit,fun c s hs j b hb hcap p low =>
    prices c s hs j b hb hcap p.position p.smooth low⟩

private theorem nativeEntryStrictZero {X : Type*} [SeminormedAddCommGroup X] {r : ℝ}
    (hr : 0 < r) (v : X) (hz : v = 0) : ‖v‖ < r := by
  rw [hz, norm_zero]
  exact hr

private theorem nativeEntryAmplitudeSpec (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (analytic : ℕ → ℝ) (hα : ∀ r, 0 < analytic r) (ρ : ℝ) (hρ : 0 < ρ) :
    let h := installedQuarticAmplitude A B analytic ρ hρ
    0 < h ∧ h < 1 ∧ h ≤ finiteExitCap A B analytic ρ hρ 0 := by
  intro h
  have pos := fun r ↦ (finiteExitCap_spec A B (fun _ ↦ 0) ⟨1, zero_lt_one⟩ le_rfl analytic hα ρ hρ r).1
  have seed := physicalInitialAmplitude_spec A B.block (finiteExitCap A B analytic ρ hρ) ρ hρ pos
  exact ⟨seed.1, seed.2.1.trans_lt (by norm_num), seed.2.2.trans (min_le_left _ _)⟩

/-- The correction receives the installed position itself. The slow
budget uses its own H2 table, the preterminal term is the entire
physical ordinary/pulse estimate, and the terminal cost and mean come
from the same open material reading. No later path enters this statement. -/
theorem native_installed_correction_entry (atlas : BufferedScalarAtlas «ι» n M)
    (blocks : PhysicalTransferBlocks atlas) (g g' : Reference.Draft.Metric n M)
    (metricCap : ℝ) (geometry : WeightMetricAllowance g atlas metricCap) (analytic : ℕ → ℝ)
    (positive : ∀ i,0<analytic i) (cap0 : analytic 0≤metricCap) (ρ : ℝ) (ρpos : 0<ρ)
    (T : TerminalFourierData Reg Res Mode M W) («D» : SlowDebit.FourPartData (Fin m) Res Ax Mode Site M)
    (sep : T.RowSeparation «D») (slow : ContMDiff (IM n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (recipe : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k)
    (raw : M → Eu (criticalDim n)) (r : Fin m → EntryScale) (σ : Fin m → ℝ) (pulse term : EntryScale)
    (u : M → Eu (2*n-1)) (μp A μ C : ℝ) (μpos : 0<μ) (smallμ : μ≤1)
    (down : (term:ℝ)≤pulse) (small : (term:ℝ)≤1) (c : «ι» → Eu n)
    (φ : ∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.phase j)) (ψ : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ recipe.pulsePhase)
    (book : ∀ x v w, (T.install «D»).family A x v w -
      (∑ j∈Finset.range (m+1),historyDebit (n:=n) recipe bank raw r σ pulse μp j x v w)=
      formalTrigMean (T.residualGram «D» A x v w)+∑ i∈«D».axes,formalTrigMean (T.masterGram «D» A i x v w))
    (rawReg : ContMDiff (IM n) (IM (criticalDim n)) ∞ raw)
    (gram : ∀ x v w, originalResidual g raw x v w=g'.inner x v w-inducedMetric (I:=IM n) u x v w)
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu (criticalDim n)) (receive : Ax → Fin (m+1))
    (mat : TerminalReceiverMaterials (physicalTerminalLabels «D») Donor Copy M n (criticalDim n) (criticalDim n)) :
    let h := installedQuarticAmplitude atlas blocks analytic ρ ρpos
    let seed := nativeEntryAmplitudeSpec atlas blocks analytic positive ρ ρpos
    let J := (blocks.block 0).grade
    let H := (T.install «D»).family (n:=n) A
    let pre := historyMap (n:=n) recipe bank raw r σ pulse μp (m+1)
    let Fnew := terminalInstalledMap T «D» (fun x => terminalWeakReader (L x))
      (fun i x => terminalNamedAxis (L x) (receive i)) mat pre term μ C
    let start := PhysicalIterationState.first (n:=n) (M:=M) h seed.1 seed.2.1
    ContMDiff (IM n) (IM (criticalDim n)) ∞ pre → ContMDiff (IM n) (IM (criticalDim n)) ∞ Fnew →
    ∀ slowRadius : ℝ, (term:ℝ)≤slowRadius → RawHorizontalNativeTables atlas g' H u μ h J slowRadius →
    ∀ (U : «ι» → Set (Eu n)) (η : ℝ), (∀ a,IsOpen (U a)) → η≤h/4 →
    (∀ a, JetBudget J pulse (U a) (U a) (nativePrefixGramError recipe bank raw r σ pulse μp (atlas.chart a)) (η*μ^2)) →
    (∀ a y, y∈atlas.observationSet c term a →
      c a+(term:ℝ) • y∈U a ∧
      ∃ (w : Window Reg (physicalTerminalLabels «D») Donor Copy n (criticalDim n) (criticalDim n))
        (offset : Eu (criticalDim n)) (cost : ℝ),
        w.scale=term ∧ w.μ=μ ∧ IsOpen w.domain ∧ w.observations⊆w.domain ∧ MapsTo w.point w.domain (atlas.chart a).target ∧
        terminalObservation w.center w.scale (c a) term y∈w.observations ∧
        EqOn (nativePosition (pre ∘ ((atlas.chart a).symm : Eu n → M)) w.center w.scale) w.old w.domain ∧
        EqOn (nativePosition (Fnew ∘ ((atlas.chart a).symm : Eu n → M)) w.center w.scale)
          (fun z => (w.old+w.Z) z-offset) w.domain ∧
        JetBudget J nativeScale w.domain w.observations w.residual cost ∧
        (∀ z∈w.domain, ∀ p q, w.μ^2*w.main.mean (w.point z) p q=
          terminalDebit (terminalFourierChartData T ((atlas.chart a).symm : Eu n → M))
            (terminalDebitChartData «D» ((atlas.chart a).symm : Eu n → M)) A (w.point z) p q) ∧ cost≤h/4) →
    (∀ a y, y∈atlas.observationSet c term a → ∀ j≤J,
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((term:ℝ)*μ) Fnew (atlas.nativeCharts c term a)) y‖≤h) ∧
      BlockEntrance (PhysicalIterationStandard atlas c term small blocks.block g Fnew ((term:ℝ)*μ))
        PhysicalIterationState.amplitude (PhysicalIterationState.low atlas c term) 0
        (finiteExitCap atlas blocks analytic ρ ρpos) ρ 0 start ∧
      CurrentPhysicalEllipticity g Fnew ∧ start.low atlas c term=0 ∧ ‖start.low atlas c term‖<ρ := by
  intro h seed J H pre Fnew start preReg newReg radius within slowData U η openU cheap early cover
  have table (a : «ι») (y : Eu n) (hy : y∈atlas.observationSet c term a) (j : ℕ) (hj : j≤J) :
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((term:ℝ)*μ) Fnew (atlas.nativeCharts c term a)) y‖≤h := by
    obtain ⟨atU,w,off,cost,scale,amp,opened,observed,chart,seen,old,newPos,termRow,debit,lastPrice⟩ := cover a y hy
    have physical : c a+(term:ℝ) • y∈tsupport (atlas.cutoff a) := by
      change y∈tsupport (nativeOuterCutoff (atlas.cutoff a) (c a) term) at hy
      rwa [nativeOuterCutoff_tsupport] at hy
    let S := fun z => (μ^2)⁻¹ • initialSlowDefectCoordinates g' H u (atlas.chart a) z
    have actual := native_window_entry_balance T «D» sep slow recipe bank raw r σ pulse μp A φ ψ book g g' u
      rawReg gram (atlas.chart a) (atlas.smoothChart a) w Fnew off newReg opened chart
      (amp.symm ▸ μpos) debit preReg old newPos
    have same : EqOn (fun z => chartHistoryTensor g w.μ Fnew (atlas.chart a) (w.point z))
        (fun z => S (w.point z)-(μ^2)⁻¹ • nativePrefixGramError recipe bank raw r σ pulse μp (atlas.chart a) (w.point z)-
          w.residual z) w.domain := by
      intro z hz
      simpa only [S,amp] using actual hz
    have bound := native_entry_sample_estimate w (atlas.chart a) (atlas.smoothChart a) g Fnew newReg μ μpos term pulse (c a)
      y down scale amp S _ (U a) (openU a) opened observed chart atU seen J j hj η cost (h/2)
      (slowData.tensor a (c a) term within y physical j hj) (early a) termRow same
    exact bound.trans (by linarith only [cheap,lastPrice])
  have std : PhysicalIterationStandard atlas c term small blocks.block g Fnew ((term:ℝ)*μ) 0 start := by
    apply physicalIterationStandard_first atlas c term small blocks.block g Fnew ((term:ℝ)*μ) newReg h seed.1 seed.2.1
    intro a y hy j hj
    exact table a y (atlas.native_window_subset_cutoff c term small a (subset_closure hy)) j hj
  have low : start.low atlas c term=0 := PhysicalIterationState.first_low atlas c term h seed.1 seed.2.1
  have metricBound : start.amplitude≤metricCap := seed.2.2.trans
    ((finiteExitCap_le_uniform atlas blocks analytic ρ ρpos 0).trans ((min_le_left _ _).trans cap0))
  have geom := geometry c term small blocks.block Fnew μ μpos smallμ 0 start std metricBound
  have sameMap : installedPosition Fnew start.position ((term:ℝ)*μ)=Fnew := by
    funext x; simp [start,PhysicalIterationState.first,installedPosition]
  rw [sameMap] at geom
  refine ⟨table,⟨std,seed.1,seed.2.1,seed.2.2,?_⟩,geom,low,?_⟩
  · rw [low]; simp
  · exact nativeEntryStrictZero ρpos (start.low atlas c term) low

end Entry

section TerminalReceipt

variable {n : ℕ} {Reg Res Ord Ax Mode Site Donor Copy : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- Retain the two readings needed by the correction on exactly the same
terminal window. The terminal strength and held history are priced before
all six late ordinary/pulse fields and ratios. -/
theorem native_four_part_entry_receipt (J : ℕ) (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (sep : T.RowSeparation base)
    (initial : MainPacket.Event (Label base) (criticalDim n) → ℝ) (K U : Set (Eu n))
    (compact : IsCompact K) (opened : IsOpen U) (inside : K⊆U)
    (ph : ∀ i,ContDiffOn ℝ ∞ (materialPhase T base i) U)
    (event : ∀ o,ContDiffOn ℝ ∞ (materialEventPhase T base o) U) (nn : ∀ o,0 ≤ initial o) :
    ∃ K₀>0, ∀ C≥(1:ℝ), ∀ history : HistoryPrices, ∃ KC>0,
      ∀ (weights : Ord → Eu n → ℝ) (pulseAmp energy : Eu n → ℝ) (ord : Ord → ℝ) (up term : ℝ),
        let data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n) := {base with
          ordinaryWeight:=weights, pulseAmplitude:=pulseAmp, pulseEnergy:=energy,
          ordinaryRatio:=ord, pulseRatio:=up, terminalRatio:=term}
        ∀ (w : Window Reg (Label data) Donor Copy n (criticalDim n) (criticalDim n)) (A : ℝ)
          (a b : Res → (x : Eu n) → Fin 2 → W x) (Q : ∀ x, W x →ₗᵢ[ℝ] Eu (criticalDim n))
          (axis : Ax → Eu n → Eu (criticalDim n)) (size phase : Ax → Eu n → ℝ),
          T.PreservesEnergy a b → w.main=packet {T with cosAccel:=a,sinAccel:=b} data Q axis →
          w.receiverSize=receivingScale data axis size →
          w.receiverFirst=receivingFirst data (fun i => fderiv ℝ (phase i)) →
          w.C=C → w.μ=A*term →
          (∀ x∈w.point '' w.domain, Orthonormal ℝ (fun i : ↥data.axes => axis i x)) →
          (∀ x∈w.point '' w.domain, ∀ i : ↥data.axes, ∀ v : W x, inner ℝ (Q x v) (axis i x)=0) →
          w.Valid J K U initial → history.Covers w →
          let cost := K₀/C ^ 2 + KC*(w.eOld+w.t+w.μ)
          JetBudget J nativeScale w.domain w.observations w.residual cost ∧
            ∀ y∈w.domain, ∀ p q, w.μ^2*w.main.mean (w.point y) p q=terminalDebit T data A (w.point y) p q := by
  obtain ⟨K₀,pos,buy⟩ := exists_four_part_terminal_metric_budget_uniform_ratios.{_,_,_,_,_,_,_,_,_,0}
    (κ:=Donor) (G:=Copy)
    J T base sep initial K U compact opened inside ph event nn
  refine ⟨K₀,pos,?_⟩
  intro C hC history
  obtain ⟨KC,cpos,estimate⟩ := buy C hC history
  refine ⟨KC,cpos,?_⟩
  intro weights pulseAmp energy ord up term data w A a b Q axis size phase preserved
    packetEq sized first sameC sameμ ortho perp valid covered cost
  have result := estimate weights pulseAmp energy ord up term w A a b Q axis size phase preserved
    packetEq sized first sameC sameμ ortho perp valid covered
  exact ⟨result.1,fun y hy p q => (result.2.2.1 y hy p q).1.trans (result.2.2.1 y hy p q).2⟩

/-- The last stage of a history with m ordinary stages and one pulse
uses its own slope as the dividing slope. Its original tolerance
therefore pays the terminal share in the grouped entrance. -/
theorem native_last_material_share (m : ℕ) (slope : ℕ → ℝ) (μ h : ℝ) (pos : 0<μ)
    (own : slope (m+1)=μ) (nn : 0≤h) :
    initialStageTolerance μ slope (m+2) (h/2) (m+1)=h/(2*((m:ℝ)+3)) ∧
      h/(2*((m:ℝ)+3))≤h/4 := by
  constructor
  · rw [initialStageTolerance,own,div_self pos.ne',one_pow,one_mul]
    rw [show ((m+2:ℕ):ℝ)+1=(m:ℝ)+3 by push_cast; ring,div_div]
  · have den : (0:ℝ)<2*((m:ℝ)+3) := by positivity
    apply (div_le_iff₀ den).mpr
    nlinarith only [nn,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) nn]

end TerminalReceipt

section AbsoluteHeight

open Coefficients Coefficients.Continuation Coefficients.FlagStarRows Coefficients.NativeStress
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.SharpBaseline
open Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.PhysicalRegister
open Installation.ElectedHarmonics Stress Incidence.DetectorElection
open scoped AtlasParameterInstances

/-- The original inventory determines the number of actual ordinary
prefixes. The absolute dimension premise precedes the manifold, the
metric, the atlas, and all costs appearing in this installation. -/
abbrev absolute_native_installed_history
    {n : ℕ} (tail : absoluteTerminalPaymentThreshold≤n) {M Patch Reg Res Ax Mode Site Donor Copy : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (Eu n) M] [IsManifold (IM n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (IM n) M] [Fintype Reg] [Fintype Donor] [Fintype Copy] {W : M → Type*}
    [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    {pos : 0<n} (inventory : NativeInventory (IM n) M n pos) (k : ℕ) (g : Reference.Draft.Metric n M)
    (b : M → Eu (2*n+1)) (hb : ContMDiff (IM n) (IM (2*n+1)) ∞ b) (binj : Injective b)
    (bimm : ∀ x, Injective (mfderiv (IM n) (IM (2*n+1)) b x)) (δ : ℝ) (δpos : 0<δ) :=
  native_terminal_finite_installation (Patch:=Patch) (Reg:=Reg) (Res:=Res) (Ax:=Ax) (Mode:=Mode)
    (Site:=Site) (Donor:=Donor) (Copy:=Copy) (W:=W) (m:=inventory.beforePulse) (k:=k)
    (absolute_native_family_room inventory tail).1 g b hb binj bimm δ δpos

end AbsoluteHeight
end CriticalEmbedding.Endpoint
