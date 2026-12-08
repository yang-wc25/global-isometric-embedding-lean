import CriticalEmbedding.Coefficients.NativeFourierElection
import CriticalEmbedding.Installation.StrongCoefficientBudget

/-! The finite-order installation estimate in material charts uses the
two old harmonics and the three true integer primary readings. The
amplitude bound precedes the choice of the preceding derivative budgets.
Every chart uses the same scale ratio for those budgets. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister
  Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding Continuation Installation Installation.ElectedHarmonics
  Installation.DonorGramJets Installation.NativeCircleJets Installation.NativeAccelerationJets
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n q : ℕ} {I₀ E H M : Type*} [Fintype I₀]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

abbrev NativeCarrier (n : ℕ) := (OldLine n × Fin 2) ⊕ (PublicMode n × Fin 3)

def carrierPhase {pos : 0<n} {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (raw : Original n I₀ (MasterRegister n) (RemainingRegister n) ⊕ Supplies pos → M → ℝ) : NativeCarrier n → M → ℝ
  | .inl (l,i) => (TerminalFourierData.harmonicOrder i : ℝ) •
      characterPhysicalFields (Iso := I₀) (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j)) (.inl (.inl l))
  | .inr (mode,k) =>
      let u := publicScalar (fundedTorusAxis n) z raw mode.1 mode.2 0
      let v := publicScalar (fundedTorusAxis n) z raw mode.1 mode.2 1
      ![u,v,u+v] k

theorem carrierPhase_smooth {pos : 0<n} {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (raw : Original n I₀ (MasterRegister n) (RemainingRegister n) ⊕ Supplies pos → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j)) (i : NativeCarrier n) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (carrierPhase z raw i) := by
  have hG (v : PhysicalVertices n I₀) : ContMDiff I 𝓘(ℝ,ℝ) ∞
      (characterPhysicalFields (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j)) v) :=
    linearMaterialPotential_smooth _ _ (fun _ => hf _)
  rcases i with ⟨l,k⟩ | ⟨mode,k⟩
  · change ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x : M => (TerminalFourierData.harmonicOrder k : ℝ) *
      characterPhysicalFields (z.integerRead (fundedTorusAxis n))
        (fun j => raw (.inl j)) (.inl (.inl l)) x)
    exact (contMDiff_const : ContMDiff I 𝓘(ℝ,ℝ) ∞
      (fun _ : M => (TerminalFourierData.harmonicOrder k : ℝ))).mul (hG _)
  · have h (k : Fin 2) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (publicScalar (fundedTorusAxis n) z raw mode.1 mode.2 k) := hG _
    fin_cases k
    · exact h 0
    · exact h 1
    · exact (h 0).add (h 1)

section Scaled

variable {L : Type*}

local notation "Y" => EuclideanSpace ℝ (Fin n)

/-- Conditions on a variable previous-scale envelope. The phase and
physical parameter scale occur in the actual TB07 conclusion. -/
def RescaledPhaseEstimate (J : ℕ) (names : Finset L) (φ : L → Y → ℝ) (K Ω : Set Y)
    (height price : L → ℝ) (ratio B : ℝ) : Prop :=
  ∀ (c : Y) (s : {w : ℝ // 0<w}) (r : L → {w : ℝ // 0<w}),
    (s : ℝ) ≤ 1 → (∀ i ∈ names, (s : ℝ)/(r i : ℝ) ≤ ratio) →
    ∀ (U S : Set Y) (a : L → Y → ℝ) (angle : L → ℝ),
      let point := fun y : Y => c + (s : ℝ) • y
      IsOpen U → S ⊆ U → MapsTo point U Ω → MapsTo point S K →
      (∀ i ∈ names, ContDiffOn ℝ (J+1 : ℕ) (a i) Ω) →
      (∀ i ∈ names, ∀ y ∈ point '' S, |a i y| ≤ height i) →
      (∀ i ∈ names, ∀ k : ℕ, 1 ≤ k → k ≤ J+1 → ∀ y ∈ point '' S,
        (r i : ℝ)^k * ‖iteratedFDeriv ℝ k (a i) y‖ ≤ price i) →
      JetBudget (J+1) nativeScale U S
        (fun y => ∑ i ∈ names, a i (point y) * Real.cos (angle i + nativePhase (φ i) c s y)) B

theorem RescaledPhaseEstimate.mono {J : ℕ} {names : Finset L} {φ : L → Y → ℝ} {K Ω : Set Y}
    {height price : L → ℝ} {ratio A B : ℝ} (h : RescaledPhaseEstimate J names φ K Ω height price ratio A)
    (hle : A ≤ B) : RescaledPhaseEstimate J names φ K Ω height price ratio B := by
  intro c s r hs hratio U S a angle point hU hS hmap hobs hreg hval hder
  exact JetBudget.le (h c s r hs hratio U S a angle hU hS hmap hobs hreg hval hder) hle

end Scaled

local notation "Y" => EuclideanSpace ℝ (Fin n)

def chartModel (b : Module.Basis (Fin n) ℝ E) : E ≃L[ℝ] Y :=
  b.equivFun.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

def modelPhase (b : Module.Basis (Fin n) ℝ E) (c : M) (φ : M → ℝ) : Y → ℝ :=
  (φ ∘ (extChartAt I c).symm) ∘ (chartModel b).symm

theorem modelPhase_smooth (b : Module.Basis (Fin n) ℝ E) (c : M) (φ : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ φ) :
    ContDiffOn ℝ ∞ (modelPhase (I := I) b c φ) ((chartModel b).symm ⁻¹' (extChartAt I c).target) := by
  have h := (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) c)).contDiffOn
  exact h.comp (chartModel b).symm.contDiff.contDiffOn (fun _ hx => hx)

/-- Applies to any material buffer family, including the particular one
in the common positive coupling window. The one bound and the one scale
ratio apply across all the selected charts. -/
theorem installed_carrier_jet_budget {pos : 0<n} {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (raw : Original n I₀ (MasterRegister n) (RemainingRegister n) ⊕ Supplies pos → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (b : Module.Basis (Fin n) ℝ E)
    (centers : Finset M) (K : centers → Set M) (hK : ∀ c, IsCompact (K c))
    (hc : ∀ c, K c ⊆ (extChartAt I (c : M)).source) (J : ℕ)
    (live : Finset (NativeCarrier n)) (height : NativeCarrier n → ℝ) (hv : ∀ i ∈ live, 0 ≤ height i) :
    ∃ B > (0 : ℝ), ∀ price : NativeCarrier n → ℝ, (∀ i ∈ live, 0 ≤ price i) →
      ∃ ratio > (0 : ℝ), ratio = (1+∑ i ∈ live, price i)⁻¹ ∧ ratio ≤ 1 ∧ ∀ c : centers,
        let e := extChartAt I (c : M)
        RescaledPhaseEstimate J live (fun i => modelPhase (I := I) b (c : M) (carrierPhase z raw i))
          ((chartModel b) '' (e '' K c)) ((chartModel b).symm ⁻¹' e.target) height price ratio B := by
  let chart := chartModel b
  let e (c : centers) := extChartAt I (c : M)
  let Ω (c : centers) := chart.symm ⁻¹' (e c).target
  let L (c : centers) := chart '' (e c '' K c)
  have hΩ (c) : IsOpen (Ω c) := (isOpen_extChartAt_target (I := I) (c : M)).preimage chart.symm.continuous
  have hL (c) : IsCompact (L c) := ((hK c).image_of_continuousOn
    ((continuousOn_extChartAt (I := I) (c : M)).mono (hc c))).image chart.continuous
  have hsub (c) : L c ⊆ Ω c := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change chart.symm (chart ((e c) x)) ∈ (e c).target
    rw [chart.symm_apply_apply]
    exact (e c).map_source (hc c hx)
  let φ (c : centers) (i : NativeCarrier n) := modelPhase (I := I) b (c : M) (carrierPhase z raw i)
  have hφ (c i) : ContDiffOn ℝ ∞ (φ c i) (Ω c) :=
    modelPhase_smooth b (c : M) _ (carrierPhase_smooth z raw hf i)
  choose B hB good using fun c : centers => ThirdBatch07.strong_coefficient_budget_consumer J live (φ c)
    (L c) (Ω c) (hL c) (hΩ c) (hsub c) (fun i _ => hφ c i) height hv
  obtain ⟨A,hA⟩ := (Set.finite_range B).bddAbove
  refine ⟨max 1 A,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro price hprice
  let ratio : ℝ := (1+∑ i ∈ live, price i)⁻¹
  have hmass := Finset.sum_nonneg hprice
  have hp : 0 < 1+∑ i ∈ live, price i := by linarith
  refine ⟨ratio,inv_pos.mpr hp,rfl,(inv_le_one₀ hp).mpr (by linarith),?_⟩
  intro c
  obtain ⟨δ,_,heq,_,work⟩ := good c price hprice
  subst δ
  exact RescaledPhaseEstimate.mono work ((hA (mem_range_self c)).trans (le_max_right _ _))

/-- Slow coefficient of one public group on a particular physical held
axis, including the shared material amplitude and corrected detector. -/
def fittedMasterEnvelope {Site : Type*} [Fintype Site] (target : Site → Fin q) (cut : Site → M → ℝ)
    (recv : Fin q → Fin 2) (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (det : Fin q → Fin (colors n) → ℝ) (i : Fin q) : NativeCarrier n → M → ℝ
  | .inl _ => 0
  | .inr (l,_) => if recv i = l.1 then fun x => (δ*siteAmplitude target cut i x)*(C.mulVec (det i) l.2) else 0

theorem fittedMasterEnvelope_smooth {Site : Type*} [Fintype Site] (target : Site → Fin q) (cut : Site → M → ℝ)
    (hcut : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (cut s)) (recv : Fin q → Fin 2)
    (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (det : Fin q → Fin (colors n) → ℝ)
    (i : Fin q) (j : NativeCarrier n) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fittedMasterEnvelope target cut recv δ C det i j) := by
  cases j with
  | inl _ => exact contMDiff_const
  | inr p =>
    obtain ⟨l,k⟩ := p
    by_cases h : recv i = l.1
    · simp only [fittedMasterEnvelope,if_pos h]
      exact (contMDiff_const.mul (siteAmplitude_contMDiff target cut hcut i)).mul contMDiff_const
    · simp only [fittedMasterEnvelope,if_neg h]
      change ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0 : ℝ))
      exact contMDiff_const

/-- For the installed master coefficients all preceding amplitude and
derivative budgets are paid here on the elected material charts. The
resulting common native constant applies to every held axis and every
angle lift on those charts. -/
theorem fitted_master_jet_budget {pos : 0<n} {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (raw : Original n I₀ (MasterRegister n) (RemainingRegister n) ⊕ Supplies pos → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j)) (b : Module.Basis (Fin n) ℝ E)
    (name : Fin q ≃ FullPositions n pos I₀) (cut : RetainedSite n q → M → ℝ)
    (hcut : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (cut s))
    (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin (q*colors n) → ℝ)
    (centers : Finset M) (K : centers → Set M) (hK : ∀ c, IsCompact (K c))
    (hc : ∀ c, K c ⊆ (extChartAt I (c : M)).source) (J : ℕ) :
    let det := restoredMasterCode z name (fundedReceiver name) (rowCode code)
    let envelope := fittedMasterEnvelope upperSiteLabel cut (fundedReceiver name) δ C det
    ∃ B > (0:ℝ), ∃ width > (0:ℝ), width ≤ 1 ∧ ∀ (chart : centers) (i : Fin q) (c : Y)
      (s : {w : ℝ // 0<w}), (s : ℝ) ≤ width → ∀ (U S : Set Y) (angle : NativeCarrier n → ℝ),
      let e := extChartAt I (chart : M)
      let point := fun y : Y => c+(s : ℝ) • y
      IsOpen U → S ⊆ U → MapsTo point U ((chartModel b).symm ⁻¹' e.target) →
      MapsTo point S ((chartModel b) '' (e '' K chart)) →
      JetBudget (J+1) nativeScale U S (fun y => ∑ label : NativeCarrier n,
        modelPhase (I := I) b (chart : M) (envelope i label) (point y) *
          Real.cos (angle label + nativePhase (modelPhase (I := I) b (chart : M) (carrierPhase z raw label)) c s y)) B := by
  intro det envelope
  let e (c : centers) := extChartAt I (c : M)
  let Ω (c : centers) := (chartModel b).symm ⁻¹' (e c).target
  let obs (c : centers) := (chartModel b) '' (e c '' K c)
  let Index := centers × Fin q × NativeCarrier n
  let env (k : Index) := modelPhase (I := I) b (k.1 : M) (envelope k.2.1 k.2.2)
  have sm (i j) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (envelope i j) :=
    fittedMasterEnvelope_smooth upperSiteLabel cut hcut (fundedReceiver name) δ C det i j
  have hcpt (k : Index) : IsCompact (obs k.1) := ((hK k.1).image_of_continuousOn
    ((continuousOn_extChartAt (I := I) (k.1 : M)).mono (hc k.1))).image (chartModel b).continuous
  have hop (k : Index) : IsOpen (Ω k.1) := (isOpen_extChartAt_target (I := I) (k.1 : M)).preimage
    (chartModel b).symm.continuous
  have inside (k : Index) : obs k.1 ⊆ Ω k.1 := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change (chartModel b).symm ((chartModel b) ((e k.1) x)) ∈ (e k.1).target
    rw [(chartModel b).symm_apply_apply]
    exact (e k.1).map_source (hc k.1 hx)
  have henv (k : Index) : ContDiffOn ℝ ∞ (env k) (Ω k.1) := modelPhase_smooth b (k.1 : M) _ (sm _ _)
  obtain ⟨A,hA,der⟩ := compactChartFiniteOrders (J+1) env (fun k => obs k.1) (fun k => Ω k.1)
    hcpt hop inside (fun k => (henv k).of_le (by simp))
  obtain ⟨B,hB,cost⟩ := installed_carrier_jet_budget z raw hf b centers K hK hc J Finset.univ (fun _ => A)
    (fun _ _ => hA.le)
  obtain ⟨width,hwidth,_,hw1,per⟩ := cost (fun _ => A) (fun _ _ => hA.le)
  refine ⟨B,hB,width,hwidth,hw1,?_⟩
  intro chart i c s hs U S angle e' point hU hS hmap hobs
  apply per chart c s (fun _ => ⟨1,zero_lt_one⟩) (hs.trans hw1) (fun _ _ => by simpa using hs)
    U S (fun l => env (chart,i,l)) angle hU hS hmap hobs
  · exact fun l _ => (henv (chart,i,l)).of_le (by simp)
  · intro l _ y hy
    obtain ⟨x,hx,rfl⟩ := hy
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using der (chart,i,l) 0 (by omega) (point x) (hobs hx)
  · intro l _ k _ hk y hy
    obtain ⟨x,hx,rfl⟩ := hy
    simpa only [one_pow,one_mul] using der (chart,i,l) k hk (point x) (hobs hx)

#print axioms carrierPhase_smooth
#print axioms installed_carrier_jet_budget
#print axioms fitted_master_jet_budget

end CriticalEmbedding.Coefficients.FlagStarRows

