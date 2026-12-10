import CriticalEmbedding.Endpoint.CompleteFramePrices

/-! # The complete reader after the paid ordinary and pulse history

The weighted weak entries in the ordinary inventory suffice even when
their material weights vanish. They give the geometry used by the pulse
estimate, with the same post-state that supplies its fitted shape error.
-/

noncomputable section
open Set Filter Function Manifold Bundle GlobalEmbedding.Paper
open scoped Topology ContDiff BigOperators Classical InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.DonorGramJets Installation.NativeAccelerationJets Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Endpoint Convergence Convergence.Smoothing

variable {n p m k q J : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E p
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

variable (data : Recipe M m k) (bank : InitialColumns M p m k) (F : M→(CriticalEmbedding.E p))
  (e : OpenPartialHomeomorph M (CriticalEmbedding.E n))

/-- Cancel a nonzero weight only in the active summand. The ordinary
inner products and the true original unit conditions then give exactly
the bounds and the full normality of the current pulse acceleration. -/
theorem paid_pulse_seed_geometry (valid : bank.Valid (n:=n) data F)
    {Ω : ℕ → Set (CriticalEmbedding.E n)} {base : FiniteInstallationFamily.Scale} {width : Fin m→FiniteInstallationFamily.Scale} {slope B a err C : ℝ}
    (old : FiniteInstallationFamily.OrdinaryPrefixBound J m (data.inChart e) (bank.inChart e) (fun (i : Fin k) x => (data.inChart e).weight i x • (bank.inChart e).weak i x) (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) Ω base width slope B a err C) :
    let st := FiniteInstallationFamily.ordinaryPrefix (n:=n) (data.inChart e) (bank.inChart e) (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) width (fun i => slope*(width i:ℝ)) m
    let spare := st.read (bank.inChart e).spare
    let weak := fun j : Fin k => st.read ((bank.inChart e).weak j)
    ∀ x∈Ω m, (inner ℝ (spare x) (spare x)=1 ∧ (∀ i,|(data.inChart e).weight i x|≤1) ∧
      ∀ i,(data.inChart e).weight i x≠0 → inner ℝ (spare x) (weak i x)=0 ∧ inner ℝ (weak i x) (weak i x)=1) ∧
      ∀ θ : ℝ, FiniteInstallationFamily.pulseK (data.inChart e) (bank.inChart e) st (x,θ)∈firstJetNormal (fderiv ℝ st.F x) := by
  intro st spare weak x hx
  let inventory := ordinaryInventory (bank.inChart e) (fun (i : Fin k) x => (data.inChart e).weight i x • (bank.inChart e).weak i x)
  let s₀ : Fin m ⊕ (Unit ⊕ Fin k) := .inr (.inl ())
  let z₀ := fun i : Fin k => (.inr (.inr i) : Fin m ⊕ (Unit ⊕ Fin k))
  let H := firstJetNormal (fderiv ℝ st.F x)
  have pair (j) (i : Fin k) (nz : (data.inChart e).weight i x≠0) :
      inner ℝ (st.read (inventory j) x) (weak i x)=inner ℝ (inventory j x) ((bank.inChart e).weak i x) := by
    have h := old.inner j (z₀ i) x hx
    have paid : st.read (inventory (z₀ i)) x = (data.inChart e).weight i x • weak i x := map_smul (st.G x) _ _
    rw [paid] at h
    change inner ℝ (st.read (inventory j) x) ((data.inChart e).weight i x • weak i x)=
      inner ℝ (inventory j x) ((data.inChart e).weight i x • (bank.inChart e).weak i x) at h
    simp only [real_inner_smul_right] at h
    exact mul_left_cancel₀ nz h
  have readWeak (i : Fin k) : st.read (inventory (z₀ i)) x=(data.inChart e).weight i x • weak i x := map_smul (st.G x) _ _
  have sp : spare x∈H := (old.materials s₀).2.2 x hx
  have wk (i : Fin k) (h : (data.inChart e).weight i x≠0) : weak i x∈H := by
    have mem := (old.materials (z₀ i)).2.2 x hx
    rw [readWeak] at mem
    simpa only [smul_smul,inv_mul_cancel₀ h,one_smul] using H.smul_mem ((data.inChart e).weight i x)⁻¹ mem
  constructor
  · refine ⟨(old.inner s₀ s₀ x hx).trans (valid.spare_inner (e.symm x)),fun i => valid.weight_abs i (e.symm x),?_⟩
    intro i nz
    have h := pair (z₀ i) i nz
    rw [readWeak] at h
    change inner ℝ ((data.inChart e).weight i x • weak i x) (weak i x)=
      inner ℝ ((data.inChart e).weight i x • (bank.inChart e).weak i x) ((bank.inChart e).weak i x) at h
    simp only [real_inner_smul_left] at h
    exact ⟨(pair s₀ i nz).trans (valid.spare_weak i (e.symm x) nz),
      (mul_left_cancel₀ nz h).trans (valid.weak_inner i (e.symm x) nz)⟩
  · intro θ
    change PulseWindowAcceleration.acceleration (spare x) (fun i => (data.inChart e).weight i x) (fun i => weak i x) θ∈H
    rw [← PulseRotationBudget.modelAcceleration_actual]
    apply H.add_mem sp
    apply Submodule.sum_mem
    intro i _
    apply H.add_mem (H.smul_mem _ sp)
    apply H.smul_mem
    by_cases h : (data.inChart e).weight i x=0
    · simp [h]
    · exact H.smul_mem _ (wk i h)

private theorem clip_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j l : ℕ} {s : FiniteInstallationFamily.Scale} {U : Set X} {f : X→E} {v : ℝ} (le : j≤l) (h : WeightedJetBound l s U f v) :
    WeightedJetBound j s U f v := ⟨h.1,fun k hk y hy => h.2 k (hk.trans le) y hy⟩

/-- The early cap bounds every axis of the original post-pulse state.
The current first derivative and its gap come directly from the same
paid PrefixChartReadings. -/
theorem paid_complete_frame_from_gap (J : ℕ) (φ : Fin m→X→ℝ) (ψ : X→ℝ) (Ω : ℕ→Set X)
    (K : Fin m→Set X) (oΩ : ∀ i,IsOpen (Ω i)) (hK : ∀ i,IsCompact (K i))
    (inside : ∀ i,K i⊆Ω i.val) (nest : ∀ i,Ω (i.val+1)⊆K i)
    (ph : ∀ i,ContDiffOn ℝ ∞ (φ i) (Ω 0)) (Kp : Set X) (compact : IsCompact Kp)
    (ends : Kp⊆Ω m) (ps : ContDiffOn ℝ ∞ ψ (Ω m)) (B a R col : ℝ)
    (ha : 0<a) (hR : 0≤R) (hcol : 0≤col) :
    ∃ fee>0,∃ maxA>0,∀ (data : Recipe M m k) (bank : InitialColumns M p m k) (F : M→Y)
      (e : OpenPartialHomeomorph M X),
      let d := data.inChart e
      let b := bank.inChart e
      let init := F ∘ (e.symm : X→M)
      let weak := fun j x => d.weight j x • b.weak j x
      d.phase=φ → d.pulsePhase=ψ → bank.Valid (n:=n) data F →
      ∀ (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
        (base : FiniteInstallationFamily.Scale) (width : Fin m→FiniteInstallationFamily.Scale) (pulse : FiniteInstallationFamily.Scale) (A err stage : ℝ) (O : Set X),
      let L := A/(base:ℝ)
      let slope := fun i => L*(width i:ℝ)
      let pr := previousWidth base width m
      let axes := fun (i : Fin q) x => (S (e.symm x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
      let post := pulseStep (n:=n) d b (ordinaryPrefix (n:=n) d b init width slope m) pulse (L*(pulse:ℝ))
      (base:ℝ)≤1 → 0<A → A≤maxA → (∀ i,(width i:ℝ)≤previousWidth base width i.val) → (pulse:ℝ)≤pr →
      IsOpen O → O⊆Kp → OrdinaryStart J d b weak init (Ω 0) base L B a R err →
      (∀ i,ContDiffOn ℝ ∞ (axes i) (Ω 0) ∧ WeightedJetBound (ordinaryGrade J m 0) base (Ω 0) (axes i) (max R 2) ∧
        ∀ x∈Ω 0,axes i x∈firstJetNormal (fderiv ℝ init x)) →
      (∀ i,ContDiffOn ℝ ∞ (d.weight i) (Ω m) ∧ WeightedJetBound J pr O (d.weight i) R) →
      ContDiffOn ℝ ∞ d.pulseAmplitude (Ω m) → WeightedJetBound J pr O d.pulseAmplitude R →
      OrdinaryPrefixBound J m d b weak init Ω base width L B a err stage →
      ContDiffOn ℝ ∞ post.F O →
      WeightedJetBound (J+2) pulse O (fderiv ℝ post.F) col →
      (∀ x∈O, ‖fderiv ℝ post.F x - fderiv ℝ
        (ordinaryPrefix (n:=n) d b init width slope m).F x‖ < (ordinaryReserves B a m).2/6) →
      ∀ i,ContDiffOn ℝ ∞ (post.read (axes i)) O ∧ WeightedJetBound J pulse O (post.read (axes i)) fee := by
  obtain ⟨fee,pos,maxA,apos,buy⟩ := exists_completePreterminalFrame_prices (p:=p) (q:=q) (k:=k)
    J φ ψ Ω K oΩ hK inside nest ph Kp compact ends ps B a R col ha hR hcol
  refine ⟨fee,pos,maxA,apos,?_⟩
  intro data bank F e d b init weak hφ hψ valid S base width pulse A err stage O L slope pr axes post
    unit positive small down pd openO sub start readAxes weights amp ampBudget prefix postSmooth firstBound derivGap
  have geom := paid_pulse_seed_geometry data bank F e valid prefix
  have eq : realize (n:=n) d b init width slope pulse (L*(pulse:ℝ)) (m+1)=post := by
    simp only [post,realize,if_neg (Nat.not_succ_le_self m)]
  have value := buy d hφ hψ base width pulse A err unit positive small down pd b init axes O openO sub
    start readAxes weights amp ampBudget (fun x hx => (geom x hx).1) (fun x hx => (geom x (ends (sub hx))).2)
    (by simpa only [eq] using postSmooth)
    (by simpa only [eq] using clip_weighted (show J≤J+2 by omega) firstBound)
    (fun x hx => by simpa only [eq] using (derivGap x hx).le)
  simpa only [eq] using value

section CompleteWindow

variable {Reg Lab Donor Copy Rest : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy] [Fintype Rest]
variable {d : ℕ}

/-- The current full reader and the raw held-tensor error are priced on
one actual post-pulse history. The error is the fitted second fundamental
tensor from the prefix reading, with the two frame arguments quantified
before its derivative is taken. -/
theorem paid_complete_held_from_charts (w : Window Reg Lab Donor Copy n d p)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (baseData : Recipe M m k) (χ : Fin m→M→ℝ)
    (F : M→Y) (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
    (weak : Fin k→M→Y) (width : Fin m→FiniteInstallationFamily.Scale) (pulse : FiniteInstallationFamily.Scale) (slope : ℝ)
    (e : OpenPartialHomeomorph M X) (he : e∈IsManifold.maximalAtlas IM ∞ M)
    (O : Set X) (opened : IsOpen O) (inside : O⊆e.target) (maps : MapsTo w.point w.domain O)
    (wd : IsOpen w.domain) (obs : w.observations⊆w.domain) (small : (w.scale:ℝ)≤pulse)
    (strong : 1≤w.C) (axisBill cutBill cap : ℝ) (hcut : 0≤cutBill) :
    let data := strengthRecipe baseData χ w.C
    let cols := recipeInitialColumns names F S weak
    let height := fun i => slope*(width i:ℝ)
    let u := slope*(pulse:ℝ)
    let st := realize (n:=n) data cols F width height pulse u
    let bank := cols.inChart e
    let cd := data.inChart e
    let prior := ordinaryPrefix (n:=n) cd bank (F ∘ (e.symm : X→M)) width height m
    let post := pulseStep (n:=n) cd bank prior pulse u
    let axes := fun (i : Fin q) x => (S (e.symm x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
    ∀ (valid : cols.Valid (n:=n) data F) (doors : ∀ j≤m,ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
      (st m).InChart prior e O → (st (m+1)).InChart post e O →
      ContDiffOn ℝ ∞ prior.F O → ContDiffOn ℝ ∞ post.F O →
      JetBudget (J+1) pulse O O (oldError post.F slope (pulseFittedArray cd bank prior pulse u)) cap →
      (∀ i, ContDiffOn ℝ ∞ (post.read (axes i)) O ∧ WeightedJetBound J pulse O (post.read (axes i)) axisBill) →
      (∀ i, JetBudget J pulse O (w.point '' w.observations) (χ i ∘ (e.symm : X→M)) cutBill) →
      (∀ i,ContDiffOn ℝ ∞ (cd.phase i) O) → ContDiffOn ℝ ∞ cd.pulsePhase O →
      let frame := realizedRecipeFrame names baseData χ w.C F S weak width height pulse u e.symm w.point valid doors
      JetBudget J nativeScale w.domain w.observations (frame.reader w.C) ((q:ℝ)*((2:ℝ)^J*(1+cutBill)*axisBill)) ∧
        JetBudget J pulse O (w.point '' w.observations)
          (oldError ((st (m+1)).F ∘ (e.symm : X→M)) slope (heldPhysicalArray w frame)) cap := by
  intro data cols height u st bank cd prior post axes valid doors before after oldSmooth postSmooth shape rows cuts phase pulsePhase frame
  have seen : w.point '' w.observations⊆O := by
    rintro _ ⟨y,hy,rfl⟩
    exact maps (obs hy)
  let carry := realize_carries data cols F width height pulse u valid doors (m+1)
  have jet (i : Fin q) : JetBudget J pulse O (w.point '' w.observations) (post.read (axes i)) axisBill :=
    ⟨(rows i).1.of_le (by simp), (rows i).2.1,fun j hj x hx => (rows i).2.2 j hj x (seen hx)⟩
  constructor
  · exact actualCompleteFrame_reader w names data χ
      (fun x => pulseK data cols (st m) (x,(pulse:ℝ)⁻¹*data.pulsePhase x)) F S (st (m+1)) carry post e O
      after pulse small maps wd obs strong axisBill cutBill hcut jet cuts
  · exact realizedShapeHistory_fittedBudget w names baseData χ F S weak width slope pulse e he O opened inside
      seen cap valid doors before after oldSmooth postSmooth phase pulsePhase shape

end CompleteWindow

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
