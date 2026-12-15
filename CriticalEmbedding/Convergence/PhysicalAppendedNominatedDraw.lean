import CriticalEmbedding.Convergence.PhysicalAppendedPreflight
import CriticalEmbedding.Convergence.PhysicalAppendedMomentWindows

/-! Nominate an ordered pair before the physical graph or the angular rule is read. -/
noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module MeasureTheory MeasureTheory.Measure
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


open CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
namespace MeasuredCluster
local notation "Pos" => {t : ℝ // 0 < t}
open CriticalEmbedding.Correction.IntegerCarriers
open scoped MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] mixedMarkHaar
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Word₀" => ((ℕ ⊕ ℕ) →₀ ℤ)

/-- A single preselected ordered pair, not an estimate uniform over
all graphs that can tie for the shortest wave. -/
structure FastNomination {Key : Type*} [DecidableEq Key] (stage : ℕ) (h : ℝ)
    (wave : Key → ℝ) (r : Key →₀ ℤ) where
  fst : Key
  snd : Key
  left : fst ∈ r.support
  right : snd ∈ r.support
  different : fst ≠ snd
  earliest : ∀ i ∈ r.support, wave fst ≤ wave i
  unit : 1 ≤ |(r fst:ℝ)*(wave fst/wave fst)|
  ratios : ∀ i ∈ r.support,
    h^(2*fourthExitSlope stage) ≤ |(r i:ℝ)*(wave fst/wave i)| ∧
    |(r i:ℝ)*(wave fst/wave i)| ≤ 4

theorem nominate_mixed {Key : Type*} [Fintype Key] [DecidableEq Key]
    (stage : ℕ) {h : ℝ} (hp : 0 < h) (wave : Key → ℝ) (zone : Key → Finset Key)
    (band : ∀ r ∈ preflightRows zone, ∀ i ∈ r.support,
      h^(blockExponent stage+2*fourthExitSlope stage) ≤ wave i ∧ wave i ≤ h^(blockExponent stage)) :
    Nonempty (∀ r ∈ preflightRows zone, FastNomination stage h wave r) := by
  classical
  refine ⟨fun r hr => Classical.choice ?_⟩
  obtain ⟨a,ha,b,hb,ne,est⟩ := fourth_site_fastest_pair (e:=blockExponent stage)
    (γ:=fourthExitSlope stage) r wave hp (preflight_entry hr).1 (band r hr) (preflight_entry hr).2.1
  exact ⟨⟨a,b,ha,hb,ne,fun i hi => (est.2 i hi).1,est.1,fun i hi => (est.2 i hi).2⟩⟩
#print axioms nominate_mixed

/-- Select the moment arity and the protected window mass *before*
paying the determinant or ordinary events. Each word only uses the
frame nominated for it. Old and new physical tables are read afterwards. -/
theorem nominated_draw {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (drawing : ∀ k, NativeMarkSource 96 (k+1) ≃L[ℝ] NativeMarkSource 96 k × ℝ)
    (countCap arityCap degree n stage : ℕ) (np : 0 < n) (K : ℝ) (hk : 0 ≤ K) (cover : (n:ℝ) ≤ K) :
    ∃ slots : ℕ, 0 < slots ∧ ∃ reserve : ℝ≥0, 0 < reserve ∧ ∃ velocity : ℝ, 0 < velocity ∧
    ∀ zones angleCost radiusCost : ℝ, 0 ≤ zones → 0 ≤ angleCost → 0 ≤ radiusCost →
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (entry:ℝ) →
    let par := physicalSamplingParameters n stage K hk
    let β := par.β
    let power := (12*(n:ℝ)+1)*β
    ∀ (cap : ℕ) (price : ℝ≥0),
    (cap:ℝ) ≤ zones*h^(-((n:ℝ)*(3*β))) →
    (price:ℝ) ≤ angleCost*h^power + radiusCost*h^(par.η/(4*(n:ℝ))-2*β) →
    ∀ (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
    ∀ (sheets : I → ℕ) (arity : ∀ i, Fin (sheets i) → ℕ),
    (∀ i, sheets i ≤ countCap) → (∀ i j, arity i j ≤ arityCap) →
    let Key := Σ _i : I, Fin slots
    let Θ := fun a : Key => ↥(mixedClusterBody drawing (arity a.1))
    let μ := fun a : Key => mixedClusterHaar drawing (arity a.1)
    let Rule := fun i => PositiveMomentRule (samplingProbability (mixedClusterHaar drawing (arity i)))
      (jointMomentRows drawing (arity i) degree) slots
    (∀ i, Real.sqrt ((mixedClusterHaar drawing (arity i)).real univ)*Real.sqrt slots ≤ velocity) ∧
    ∃ window : ∀ a, Set (Θ a),
    (∀ a, IsOpen (window a) ∧ (reserve:ℝ≥0∞)+(reserve:ℝ≥0∞) ≤ μ a (window a)) ∧
    ∀ (zone : Key → Finset Key) (wave : Key → ℝ),
    let tests := preflightRows zone
    (∀ a, (zone a).card ≤ cap) →
    (∀ r ∈ tests, ∀ i ∈ r.support,
      h^(blockExponent stage+2*fourthExitSlope stage) ≤ wave i ∧ wave i ≤ h^(blockExponent stage)) →
    ∃ nominate : ∀ r ∈ tests, FastNomination stage h wave r,
    ∀ (forbidden : ∀ a, Set (Θ a)) (tol : ℝ) (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
      (basis : (Key →₀ ℤ) → J → StrongDual ℝ (CriticalEmbedding.E n)) (rows : (Key →₀ ℤ) → J → S)
      (freq : (Key →₀ ℤ) → ∀ a, Θ a → StrongDual ℝ (CriticalEmbedding.E n))
      (fast : (Key →₀ ℤ) → ℝ),
    (∀ a, μ a (forbidden a) ≤ (reserve:ℝ≥0∞)) →
    (∀ m ∈ tests, ∀ a, Measurable (freq m a)) →
    (∀ m, ∀ hm : m ∈ tests, fast m = wave (nominate m hm).fst) →
    (∀ m, ∀ hm : m ∈ tests,
      let a := (nominate m hm).fst
      let b := (nominate m hm).snd
      let c := fun i => (m i:ℝ)*(wave a/wave i)
      ∀ shift : StrongDual ℝ (CriticalEmbedding.E n),
      ((μ a).prod (μ b)).real {z | |(nativeRegisteredPencilMatrix tensor (basis m) (rows m)
        (shift + c a • freq m a z.1 + c b • freq m b z.2)).det| ≤ tol} ≤ (price:ℝ)) →
    ∃ Q : ∀ i, Rule i,
      let read := fun a : Key => (Q a.1).node a.2
      (∀ i, jointAccepted drawing (arity i) degree slots (Q i)) ∧
      (∀ a, read a ∈ window a ∧ read a ∉ forbidden a) ∧
      ∀ (addr : Key₀ → Key) (trueWave : Key₀ → ℝ)
        (P : Finset Key₀) (k : ℕ) (O : Set (CriticalEmbedding.E n))
        (source : CriticalEmbedding.E n → CriticalEmbedding.E n → CriticalEmbedding.E n →
          (Word₀ →₀ ℝ) × (Word₀ →₀ ℝ)) (m : Word₀),
      m ∈ selectedReturnWordSet P k O source → k ≤ 4 → 1 < m.support.card →
      Set.InjOn addr m.support →
      (∀ a ∈ m.support, ∀ b ∈ m.support, addr b ∈ zone (addr a)) →
      (∀ a ∈ m.support, wave (addr a) = trueWave a) →
      let r := m.mapDomain addr
      let ref := fun a => freq r a (read a)
      let sum := ∑ a ∈ r.support, ((r a:ℝ)*(fast r/wave a)) • ref a
      tol < |(nativeRegisteredPencilMatrix tensor (basis r) (rows r) sum).det| ∧
      sum = ∑ a ∈ m.support, ((m a:ℝ)*(fast r/trueWave a)) • ref (addr a) ∧
      ∀ (actual : (ℕ ⊕ ℕ) → StrongDual ℝ (CriticalEmbedding.E n))
        (err : ℝ), 0 ≤ err →
        (∀ a ∈ m.support, dist (actual a) (ref (addr a)) ≤ err) →
        dist (∑ a ∈ m.support, ((m a:ℝ)*(fast r/trueWave a)) • actual a) sum ≤ 4*err := by
  classical
  obtain ⟨slots,sp,reserve,rp,velocity,vp,body⟩ :=
    mixed_moment_windows drawing countCap arityCap degree
  refine ⟨slots,sp,reserve,rp,velocity,vp,?_⟩
  intro zones angleCost radiusCost z₀ a₀ r₀
  obtain ⟨entry,entry_ok⟩ := mixed_bank_threshold n stage np K hk cover reserve rp
    zones angleCost radiusCost z₀ a₀ r₀
  refine ⟨entry,?_⟩
  intro h hp hs hl par β power cap price hcap hprice I J fi di fj dj sheets arity lengths caps
    Key Θ μ Rule
  have valid (i : I) := body (sheets i) (lengths i) (arity i) (caps i)
  refine ⟨fun i => (valid i).1,?_⟩
  choose U opened realize using fun i => (valid i).2
  let window : ∀ a : Key, Set (Θ a) := fun a => U a.1 a.2
  refine ⟨window,fun a => opened a.1 a.2,?_⟩
  intro zone wave tests localCount band
  obtain ⟨nominate⟩ := nominate_mixed stage hp wave zone band
  refine ⟨nominate,?_⟩
  intro forbidden tol tensor basis rows freq fast ordinary mf earliest pair
  letI (a : Key) : IsFiniteMeasure (μ a) := mixedClusterHaar_finite drawing (arity a.1)
  have screening (m : Key →₀ ℤ) (hm : m ∈ tests) :
      let c := fun a => (m a:ℝ)*(fast m/wave a)
      ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : StrongDual ℝ (CriticalEmbedding.E n),
        ((μ a).prod (μ b)).real {z | |(nativeRegisteredPencilMatrix tensor (basis m) (rows m)
          (shift + c a • freq m a z.1 + c b • freq m b z.2)).det| ≤ tol} ≤ (price:ℝ) := by
    let f₀ := nominate m hm
    rw [earliest m hm]
    exact ⟨f₀.fst,f₀.left,f₀.snd,f₀.right,f₀.different,pair m hm⟩
  obtain ⟨x,good,hit⟩ := mixed_draw Θ μ window forbidden
    (fun a => (opened a.1 a.2).1.measurableSet) reserve rp
    (fun a => (opened a.1 a.2).2) ordinary tests zone
    (fun m hm => (preflight_entry hm).2.1) (fun m hm => (preflight_entry hm).2.2)
    cap localCount tensor basis rows freq mf wave fast tol price screening
    (entry_ok h hp hs hl cap price hcap hprice)
  choose Q exactNode accepted using fun i =>
    realize i (fun j => x ⟨i,j⟩) (fun j => (good ⟨i,j⟩).1)
  refine ⟨Q,?_⟩
  intro read
  have sameNode : read = x := by
    funext a
    exact congrFun (exactNode a.1) a.2
  rw [sameNode]
  refine ⟨accepted,good,?_⟩
  intro addr trueWave P k O source m selected order several pin visible same r ref sum
  have hr : r ∈ tests := preflight_selected zone addr selected order several pin visible
  have visible₁ (i) (hi : i ∈ m.support) : addr i ∈ r.support := by
    change addr i ∈ (m.mapDomain addr).support
    rw [Finsupp.mapDomain_support_of_injOn m pin]
    exact Finset.mem_image_of_mem _ hi
  let nom := nominate r hr
  have fp : 0 < fast r := by
    rw [earliest r hr]
    exact (Real.rpow_pos_of_pos hp _).trans_le (band r hr nom.fst nom.left).1
  have realClock : ∀ a ∈ m.support, fast r ≤ trueWave a := by
    intro i hi
    rw [earliest r hr,←same i hi]
    exact nom.earliest _ (visible₁ i hi)
  have size : (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4 :=
    (selectedReturnWordSet_spec selected).2.2.1.trans (by exact_mod_cast order)
  have drift := compressed_frequency_drift (n := n) (fun _ : I => slots) m trueWave addr pin wave same fp realClock size
  refine ⟨hit r hr,?_,?_⟩
  · exact (drift (ref ∘ addr) ref 0 le_rfl (fun a _ => by simp)).1
  · intro actual err nonneg nearby
    exact (drift actual ref err nonneg nearby).2
#print axioms nominated_draw
end MeasuredCluster
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
