import CriticalEmbedding.Endpoint.NativeTerminalGeometry

/-!
# Physical coefficients of the paid signed occurrences

The ambient transport of the last ordinary and pulse stages is
isometric on the reference normal. All four weak Gram contractions,
including the mixed sine channels, can therefore be evaluated on
the original reference. A primary uses only its named axis. A
receiver charge uses its scalar radial strength and the same axis
in both slots of the complete ambient-coordinate sum.
-/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Endpoint

open Function Set Filter Bundle Manifold Matrix GlobalEmbedding.Paper
open Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.ElectedHarmonics
open Coefficients Coefficients.FlagStarRows Coefficients.Continuation Coefficients.NativeStress
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline Incidence.ActualCopies
open Convergence Convergence.Smoothing Stress
open scoped Classical Topology ContDiff BigOperators InnerProductSpace AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The four signed quadratures of an ordered pair, on their original
channel numbering. The last two channels retain the order of the
cosine and sine columns. -/
def signedInvoiceGram (cc ss cs sc : ℝ) (ch : Fin 4) : ℝ :=
  ![(cc+ss)/2,(cc-ss)/2,(sc-cs)/2,(sc+cs)/2] ch

section Atoms

variable {n N m : ℕ} {Reg Ord Res Ax Mode Site : Type*} [Fintype Reg]
  {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Unsliced reference-ambient weak velocity atoms. The sine
acceleration gives the negative cosine velocity and the cosine
acceleration gives the positive sine velocity. -/
def weakInvoiceAtom (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (place : ∀ x, W x →ₗᵢ[ℝ] Y) (j : ↥data.residual) (h : Fin 2) (sin : Bool) (x : Eu n) : Y :=
  let freq := (TerminalFourierData.harmonicOrder h : ℝ)⁻¹
  if sin then data.residualMask j x • (freq • place x (T.cosAccel j x h))
  else data.residualMask j x • ((-freq) • place x (T.sinAccel j x h))


private theorem weakInvoiceAtom_of_spray (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (place : ∀ x, W x →ₗᵢ[ℝ] Y)
    (i : ↥data.residual) (h : Fin 2) (Ω : Set (Eu n))
    (B : ∀ x, FourEnergy →L[ℝ] W x)
    (hs : ∀ x, T.sinAccel i.val x h = pairSin (B x) h)
    (hc : ∀ x, T.cosAccel i.val x h = pairCos (B x) h)
    (mask : ContDiffOn ℝ ∞ (data.residualMask i) Ω)
    (read : ∀ v, ContDiffOn ℝ ∞ (fun x => place x (B x v)) Ω) (tag : Bool) :
    ContDiffOn ℝ ∞ (weakInvoiceAtom T data place i h tag) Ω := by
  let scale := Real.sqrt 2 * (TerminalFourierData.harmonicOrder h : ℝ)
  let freq := (TerminalFourierData.harmonicOrder h : ℝ)⁻¹
  have column (v : FourEnergy) (c : ℝ) : ContDiffOn ℝ ∞
      (fun x => data.residualMask i x • (c • place x (scale • B x v))) Ω := by
    simp only [map_smul]
    exact mask.smul (((read v).const_smul scale).const_smul c)
  cases tag
  · apply (column (EuclideanSpace.single (![1,3] h) 1) (-freq)).congr
    intro x _
    simp only [weakInvoiceAtom,Bool.false_eq_true,if_false,hs,pairSin,freq,scale]
  · apply (column (EuclideanSpace.single (![0,2] h) 1) freq).congr
    intro x _
    simp only [weakInvoiceAtom,if_true,hc,pairCos,freq,scale]

/-- The four inner products are independent of both physical placements,
even when the normal fiber changes with the material point. -/
theorem weakInvoiceAtom_inner {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (place : ∀ x, W x →ₗᵢ[ℝ] Y) (other : ∀ x, W x →ₗᵢ[ℝ] Z)
    (i j : ↥data.residual) (h k : Fin 2) (left right : Bool) (x : Eu n) :
    inner ℝ (weakInvoiceAtom T data place i h left x) (weakInvoiceAtom T data place j k right x) =
      inner ℝ (weakInvoiceAtom T data other i h left x) (weakInvoiceAtom T data other j k right x) := by
  cases left <;> cases right <;> simp only [weakInvoiceAtom,Bool.false_eq_true,if_false,if_true,
    real_inner_smul_left,real_inner_smul_right,LinearIsometry.inner_map_map]

private theorem actual_weak_invoice_atoms
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (i : ↥data.residual) (h : Fin 2) (x : Eu n) :
    let p := carriedMainPacket T data L receive
    let Q := fun x => terminalWeakReader (L x)
    p.atomCos (.inl i,h) x=weakInvoiceAtom T data Q i h false x ∧
      p.atomSin (.inl i,h) x=weakInvoiceAtom T data Q i h true x := by
  intro p Q
  have fix (z : W x) : (Q x).toContinuousLinearMap.adjoint (Q x z)=z :=
    congrArg (fun A : W x →L[ℝ] W x => A z) (Q x).adjoint_comp_self
  constructor <;> change _ • Q x ((Q x).toContinuousLinearMap.adjoint (_ • Q x _))=_ <;>
    simp only [map_smul,fix,weakInvoiceAtom,Bool.false_eq_true,if_false,if_true] <;> rfl

theorem residual_pair_signed_gram
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (ref : ∀ x, W x →ₗᵢ[ℝ] Y) (i j : ↥data.residual) (h k : Fin 2) (ch : Fin 4) (x : Eu n) :
    let weak := weakInvoiceAtom T data ref
    (carriedMainPacket T data L receive).quadCoeff (((.inl i,h),(.inl j,k)),ch) x =
      signedInvoiceGram (inner ℝ (weak i h false x) (weak j k false x))
        (inner ℝ (weak i h true x) (weak j k true x)) (inner ℝ (weak i h false x) (weak j k true x))
        (inner ℝ (weak i h true x) (weak j k false x)) ch := by
  intro weak
  let p := carriedMainPacket T data L receive
  let Q := fun y => terminalWeakReader (L y)
  obtain ⟨ci,si⟩ := actual_weak_invoice_atoms T data L receive i h x
  obtain ⟨cj,sj⟩ := actual_weak_invoice_atoms T data L receive j k x
  change signedInvoiceGram (inner ℝ (p.atomCos (.inl i,h) x) (p.atomCos (.inl j,k) x))
    (inner ℝ (p.atomSin (.inl i,h) x) (p.atomSin (.inl j,k) x))
    (inner ℝ (p.atomCos (.inl i,h) x) (p.atomSin (.inl j,k) x))
    (inner ℝ (p.atomSin (.inl i,h) x) (p.atomCos (.inl j,k) x)) ch=_
  rw [ci,si,cj,sj]
  congr 1 <;> exact weakInvoiceAtom_inner T data Q ref i j h k _ _ x

def masterInvoiceScalar (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (i : MasterEntry data) (h : Fin 2) (x : Eu n) : ℝ :=
  if h=0 then data.cutoff i.2.1 x * (-(data.masterAmplitude*data.code i.1 i.2.2.1)) else 0

theorem master_pair_signed_gram (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (i j : MasterEntry data) (h k : Fin 2) (ch : Fin 4) (x : Eu n) :
    (carriedMainPacket T data L receive).quadCoeff (((.inr i,h),(.inr j,k)),ch) x =
      signedInvoiceGram 0 (if receive i.1=receive j.1 then masterInvoiceScalar data i h x *
        masterInvoiceScalar data j k x else 0) 0 0 ch := by
  classical
  let p := carriedMainPacket T data L receive
  let U (i : MasterEntry data) := terminalNamedAxis (L x) (receive i.1)
  have cols (a : MasterEntry data) (t : Fin 2) :
      p.atomCos (.inr a,t) x=0 ∧ p.atomSin (.inr a,t) x=masterInvoiceScalar data a t x • U a := by
    have read := (Stress.installedPacket_master_phase_and_columns T data (fun x => terminalWeakReader (L x))
      (fun j x => terminalNamedAxis (L x) (receive j)) a).2 x t
    refine ⟨read.2.2.1,?_⟩
    by_cases zero : t=0
    · simpa only [p,carriedMainPacket,masterInvoiceScalar,if_pos zero,terminalNamedAxis_norm,one_pow,
        mul_one,smul_smul,U] using read.2.2.2
    · simpa only [p,carriedMainPacket,masterInvoiceScalar,if_neg zero,zero_smul] using read.2.2.2
  obtain ⟨ci,si⟩ := cols i h
  obtain ⟨cj,sj⟩ := cols j k
  change signedInvoiceGram (inner ℝ (p.atomCos (.inr i,h) x) (p.atomCos (.inr j,k) x))
    (inner ℝ (p.atomSin (.inr i,h) x) (p.atomSin (.inr j,k) x))
    (inner ℝ (p.atomCos (.inr i,h) x) (p.atomSin (.inr j,k) x))
    (inner ℝ (p.atomSin (.inr i,h) x) (p.atomCos (.inr j,k) x)) ch=_
  by_cases same : receive i.1=receive j.1 <;>
    simp only [ci,si,cj,sj,inner_zero_left,inner_zero_right,real_inner_smul_left,real_inner_smul_right,U,
      terminalNamedAxis_inner,same,if_true,if_false,mul_one,mul_zero] <;>
      rw [mul_comm (masterInvoiceScalar data j k x) (masterInvoiceScalar data i h x)]

/-- All ambient receiver coordinates contract to the single strength
of the same carried physical axis. This identity is valid for the
original varying radial amplitude of the pulse. -/
theorem receiver_signed_scalar (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (strength : Ax → Eu n → ℝ) (i : MasterEntry data) (h : Fin 2) (sine : Bool) (x : Eu n) :
    let axis (a : Ax) (y : Eu n) := terminalNamedAxis (L y) (receive a)
    (carriedMainPacket T data L receive).receiverCoeff (receivingScale data axis strength) ((.inr i,h),sine) x =
      if h=0 ∧ sine=false then -2*data.masterAmplitude*data.code i.1 i.2.2.1*data.cutoff i.2.1 x*strength i.1 x else 0 := by
  intro axis
  let U := axis i.1 x
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  let A := data.masterAmplitude*data.code i.1 i.2.2.1
  have normU : ‖U‖=1 := terminalNamedAxis_norm _ _
  cases sine
  · by_cases hz : h=0
    · subst h
      calc
        _ = (2*data.cutoff i.2.1 x)*∑ j : Fin N, inner ℝ (e j) ((-A) • U) *
            (inner ℝ U (e j)*strength i.1 x) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              change 2*data.cutoff i.2.1 x * (((TerminalFourierData.harmonicOrder 0:ℝ)⁻¹)^2) *
                inner ℝ (e j) ((if (0:Fin 2)=0 then (-A) • U else 0)) *
                (inner ℝ U (e j)*strength i.1 x) = _
              norm_num [TerminalFourierData.harmonicOrder] <;> ring
        _ = (2*data.cutoff i.2.1 x)*(strength i.1 x*inner ℝ U ((-A) • U)) := by
              congr 1
              rw [← e.sum_inner_mul_inner U ((-A) • U),Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = _ := by simp [real_inner_smul_right,real_inner_self_eq_norm_sq,normU,A] <;> ring
    · simp [MainPacket.receiverCoeff,MainPacket.receiverPart,carriedMainPacket,packet,hz]
  · simp [MainPacket.receiverCoeff,MainPacket.receiverPart,carriedMainPacket,packet]

end Atoms

section Smooth

variable {n N m : ℕ} {Reg Ord Res Ax Mode Site : Type*} [Fintype Reg]
  {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem signedInvoiceGram_smooth {Ω : Set (Eu n)} (a b c d : Eu n → ℝ)
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω) (hc : ContDiffOn ℝ ∞ c Ω) (hd : ContDiffOn ℝ ∞ d Ω)
    (h : Fin 4) : ContDiffOn ℝ ∞ (fun x => signedInvoiceGram (a x) (b x) (c x) (d x) h) Ω := by
  fin_cases h <;>
    first | exact (ha.add hb).div_const 2 | exact (ha.sub hb).div_const 2 |
      exact (hd.sub hc).div_const 2 | exact (hd.add hc).div_const 2

/-- Regularity of the full signed event amplitude is determined by the
untransported weak velocities, cutoff functions, and the cutoff times
the physical receiving strength. The material placement may be any
family of isometries. -/
theorem amplitude_smooth_from_material
    (T : TerminalFourierData Reg Res Mode (Eu n) W) (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (ref : ∀ x, W x →ₗᵢ[ℝ] Y) (strength : Ax → Eu n → ℝ) (Ω : Set (Eu n))
    (weak : ∀ i h tag, ContDiffOn ℝ ∞ (weakInvoiceAtom T data ref i h tag) Ω)
    (cut : ∀ i : MasterEntry data, ContDiffOn ℝ ∞ (data.cutoff i.2.1) Ω)
    (cutStrength : ∀ i : MasterEntry data, ContDiffOn ℝ ∞ (fun x => data.cutoff i.2.1 x*strength i.1 x) Ω) :
    let p := carriedMainPacket T data L receive
    let size := receivingScale data (fun i x => terminalNamedAxis (L x) (receive i)) strength
    ∀ o, ContDiffOn ℝ ∞ (p.amplitude size o) Ω := by
  classical
  intro p size o
  cases o with
  | inr r =>
    rcases r with ⟨⟨j,h⟩,side⟩
    cases j with
    | inl i =>
      have zero : p.amplitude size (.inr ((.inl i,h),side))=(fun _ => 0) := by
        funext x
        simp [p,size,MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,receivingScale]
      rw [zero]
      exact contDiffOn_const
    | inr i =>
      have idn : p.amplitude size (.inr ((.inr i,h),side))=fun x =>
          if h=0 ∧ side=false then
            (-2*data.masterAmplitude*data.code i.1 i.2.2.1)*(data.cutoff i.2.1 x*strength i.1 x) else 0 := by
        funext x
        rw [MainPacket.amplitude,receiver_signed_scalar]
        split_ifs <;> ring
      rw [idn]
      by_cases live : h=0 ∧ side=false
      · simpa only [if_pos live] using
          (contDiffOn_const.mul (cutStrength i) : ContDiffOn ℝ ∞
            (fun x => (-2*data.masterAmplitude*data.code i.1 i.2.2.1)*(data.cutoff i.2.1 x*strength i.1 x)) Ω)
      · simp only [if_neg live]
        exact contDiffOn_const
  | inl q =>
    by_cases row : p.eventRow (.inl q)=0
    · have eq0 : p.amplitude size (.inl q) = fun _ => 0 := by
        funext x
        simp only [MainPacket.amplitude,if_pos row]
      rw [eq0]
      exact contDiffOn_const
    · have eqQ : p.amplitude size (.inl q) = fun x => p.quadCoeff q x := by
        funext x
        simp only [MainPacket.amplitude,if_neg row]
      rw [eqQ]
      rcases q with ⟨⟨⟨r,h⟩,⟨s,k⟩⟩,ch⟩
      cases r with
      | inl i =>
        cases s with
        | inl j =>
          simp_rw [show p=carriedMainPacket T data L receive from rfl,
            residual_pair_signed_gram T data L receive ref]
          exact signedInvoiceGram_smooth _ _ _ _
            ((weak i h false).inner ℝ (weak j k false)) ((weak i h true).inner ℝ (weak j k true))
            ((weak i h false).inner ℝ (weak j k true)) ((weak i h true).inner ℝ (weak j k false)) ch
        | inr j =>
          exact contDiffOn_const.congr (fun x _ => (mixed_pair_invoices_zero T data L receive i j h k ch x).1)
      | inr i =>
        cases s with
        | inl j =>
          exact contDiffOn_const.congr (fun x _ => (mixed_pair_invoices_zero T data L receive j i k h ch x).2)
        | inr j =>
          have master (a : MasterEntry data) (f : Fin 2) :
              ContDiffOn ℝ ∞ (masterInvoiceScalar data a f) Ω := by
            change ContDiffOn ℝ ∞ (fun x => if f = 0 then
              data.cutoff a.2.1 x * (-(data.masterAmplitude*data.code a.1 a.2.2.1)) else 0) Ω
            by_cases hz : f=0
            · simp only [if_pos hz]
              exact (cut a).mul contDiffOn_const
            · simp only [if_neg hz]
              exact contDiffOn_const
          have both : ContDiffOn ℝ ∞ (fun x => if receive i.1=receive j.1 then
              masterInvoiceScalar data i h x*masterInvoiceScalar data j k x else 0) Ω := by
            split_ifs
            · exact (master i h).mul (master j k)
            · exact contDiffOn_const
          simp_rw [show p=carriedMainPacket T data L receive from rfl,master_pair_signed_gram]
          exact signedInvoiceGram_smooth _ _ _ _ contDiffOn_const both contDiffOn_const contDiffOn_const ch

end Smooth

section Native

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Nmin : Fin 2 → ℕ} {f : M → ReferenceAmbient n}
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)

/-- The same physical bound does not depend on the late donor strength:
on the true support of every ordinary master the material switch has
already reached the value one. The pulse always reads its true scalar. -/
theorem cutoff_times_paid_strength (d σ : Site → M → ℝ)
    (marked : ∀ s, tsupport (d s)⊆interior {x | σ s x=1}) (C : ℝ) (pulse : M → ℝ)
    (s : Site) (x : M) :
    d s x*paidHistoryStrength «D» σ C pulse (retainedTerminalTarget «D» s) x =
      d s x*(if retainedTerminalTarget «D» s=Fin.last «D».beforePulse then pulse x else 1) := by
  classical
  generalize here : retainedTerminalTarget «D» s=i
  revert here
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro _
    simp [paidHistoryStrength]
  · intro ord
    simp only [paidHistoryStrength,Fin.lastCases_castSucc,Fin.castSucc_ne_last,if_false,mul_one]
    by_cases active : d s x=0
    · rw [active,zero_mul]
    · have «on» := interior_subset (marked s (subset_tsupport _ active))
      change σ s x = 1 at «on»
      have own : physicalDonorWeight σ upperSiteLabel C j.castSucc x=1 := by
        rw [← ord]
        exact physicalDonorWeight_on_mark σ upperSiteLabel C s x «on»
      rw [own,mul_one]

omit [T2Space M] [IsManifold (IM n) ∞ M] [BoundarylessManifold (IM n) M] [CompactSpace M] in
private theorem chart_read_smooth {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (Ω : Set (Eu n)) (inside : Ω⊆e.target) (h : M → Y) (smooth : ContMDiff (IM n) 𝓘(ℝ,Y) ∞ h) :
    ContDiffOn ℝ ∞ (h ∘ (e.symm : Eu n → M)) Ω := by
  exact ((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono inside

private theorem invoice_deformed_read (seed : UnitReferenceSeed (E:=Eu n) f)
    (smooth : ContMDiff (IM n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (inj : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (a : NormalCoefficientParameters n) (e : OpenPartialHomeomorph M (Eu n))
    (he : e∈IsManifold.maximalAtlas (IM n) ∞ M) (Ω : Set (Eu n)) (inside : Ω⊆e.target)
    (j : OldLabel n) (v : FourEnergy) :
    ContDiffOn ℝ ∞ (fun x => seed.deformed a j (e.symm x) v) Ω := by
  have slice : ContMDiff (IM n) ((𝓘(ℝ,NormalCoefficientParameters n)).prod (IM n)) ∞
      (fun x : M => (a,x)) := (contMDiff_const (c := a)).prodMk contMDiff_id
  have base : ContMDiff (IM n) 𝓘(ℝ,FourEnergy →L[ℝ] ReferenceAmbient n) ∞
      (fun x : M => seed.deformed a j x) :=
    (seed.deformed_smooth smooth inj j).comp slice
  exact chart_read_smooth e he Ω inside (fun x => seed.deformed a j x v)
    (base.clm_apply (contMDiff_const (c:=v)))

/-- Take all weak atoms in the horizontal reference ambient. No
derivatives of a trivialization of its normal bundle occur. -/
theorem native_weak_invoice_atoms_smooth {Ord : Type*} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (seed : UnitReferenceSeed (E:=Eu n) f) (smooth : ContMDiff (IM n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (inj : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,ReferenceAmbient n) f x)) (a : NormalCoefficientParameters n)
    {Pulse : Type*} (pulse : Eu n → Pulse) (e : OpenPartialHomeomorph M (Eu n))
    (he : e∈IsManifold.maximalAtlas (IM n) ∞ M) (Ω : Set (Eu n)) (inside : Ω⊆e.target)
    (data : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (masks : ∀ i, ContDiffOn ℝ ∞ (data.residualMask i) Ω) :
    let inv := (e.symm : Eu n → M)
    let T := paidNativeFourier «D» raw z seed inv pulse a
    let incl := fun x : Eu n => (normalSpace (I:=IM n) f (inv x)).subtypeₗᵢ
    ∀ (i : ↥data.residual) h tag, ContDiffOn ℝ ∞ (weakInvoiceAtom T data incl i h tag) Ω := by
  intro inv T incl i h tag
  refine weakInvoiceAtom_of_spray T data incl i h Ω (terminalSpray seed inv pulse a i.val)
    (fun _ => rfl) (fun _ => rfl) (masks i) ?_ tag
  intro v
  apply (invoice_deformed_read seed smooth inj a e he Ω inside i.val v).congr
  exact fun x _ => terminalSpray_same_parameter seed inv pulse a i.val x v

end Native

section Pulse

variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]

/-- The paid pulse reads the length of the original weighted waveform.
Only weighted weak fields need be smooth globally. No estimate on the
derivative of a transported weak vector at an inactive site is used. -/
theorem incoming_pulse_invoice_smooth (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Eu N) (valid : cols.Valid (n:=n) data F) (st : State M N) (carry : Carries (n:=n) F st)
    (spare : ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ cols.spare)
    (weights : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (data.weight i))
    (weak : ∀ i, ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ (fun x => data.weight i x • cols.weak i x))
    (phase : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (Ω : Set (Eu n)) (inside : Ω⊆e.target) (rp : Installation.FiniteInstallationFamily.Scale) :
    let inv := (e.symm : Eu n → M)
    let radial (x : M) := ‖pulseK data cols st (x,(rp:ℝ)⁻¹*data.pulsePhase x)‖
    ContDiffOn ℝ ∞ (radial ∘ inv) Ω ∧
      ∀ x : M, materialPulseLower k<radial x ∧ radial x<materialPulseUpper k := by
  intro inv radial
  let startK (x : M) := pulseK data cols (start F) (x,(rp:ℝ)⁻¹*data.pulsePhase x)
  have smoothK : ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ startK :=
    (Installation.PulseWindowGlobalBudget.acceleration_smooth cols.spare data.weight cols.weak spare weights weak).comp
      (contMDiff_id.prodMk ((contMDiff_const (c:=(rp:ℝ)⁻¹)).mul phase))
  have smoothChart := chart_read_smooth e he Ω inside _ smoothK
  have nz (x : Eu n) (_ : x∈Ω) : startK (inv x)≠0 := by
    apply norm_pos_iff.mp
    exact (materialPulseInterval k).1.trans
      (incomingPulse_bounds data cols F (start F) valid (start_carries F) (inv x) _).1
  have same : radial ∘ inv=fun x => ‖startK (inv x)‖ := by
    funext x
    exact pulseK_carried_norm data cols F valid st carry _ _
  constructor
  · rw [same]
    have h := (smoothChart.inner ℝ smoothChart).sqrt (fun y hy => by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (nz y hy)))
    simp only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  · intro x
    have b := incomingPulse_bounds data cols F st valid carry x ((rp:ℝ)⁻¹*data.pulsePhase x)
    exact ⟨b.1,b.2.1⟩

end Pulse

section Occurrences

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Nmin : Fin 2 → ℕ} {f : M → ReferenceAmbient n}
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable {Ord : Type*}

/-- No derivative of a copy-selector intersection is required. At
a fixed old pair the partition is constant. A primary pair uses the
two copies of its unordered group and a receiver uses its funded group. -/
theorem native_invoice_partitions_smooth (z : NativeInteger n pos Nmin) (choices : MasterChoices n)
    (raw : «D».Inputs → M → ℝ) (R : Group → Set M)
    (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M (R g)) (ε : ℝ)
    (data : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (Ω : Set (Eu n)) (inside : Ω⊆e.target) :
    let inv := (e.symm : Eu n → M)
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) data
    ∀ evt c, ContDiffOn ℝ ∞ (plan.partition evt c) Ω := by
  intro inv plan evt c
  have copy (g : Group) : ContDiffOn ℝ ∞ (fun x : Eu n => ψ g c (inv x)) Ω :=
    chart_read_smooth e he Ω inside _ ((ψ g c).contMDiff)
  cases evt with
  | inr o =>
    rcases o with ⟨⟨a,j⟩,s⟩
    cases a with
    | inl i => exact contDiffOn_const
    | inr i => exact copy (invoiceCopyGroup «D» i)
  | inl o =>
    rcases o with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
    cases a with
    | inl u =>
      cases b with
      | inl v => exact contDiffOn_const
      | inr v => exact contDiffOn_const
    | inr u =>
      cases b with
      | inl v => exact contDiffOn_const
      | inr v =>
        let bank := u.2.2.1.val.1
        let i := invoicePrimary «D» u
        let j := invoicePrimary «D» v
        change ContDiffOn ℝ ∞ (fun x => primaryPairPartition bank i j c
          (fun b s t => ψ (b,.inr s) t (inv x))) Ω
        by_cases lt : i < j
        · simpa only [primaryPairPartition,dif_pos lt] using copy (bank,.inr ⟨(i,j),lt⟩)
        by_cases gt : j < i
        · simpa only [primaryPairPartition,dif_neg lt,dif_pos gt] using copy (bank,.inr ⟨(j,i),gt⟩)
        simp only [primaryPairPartition,dif_neg lt,dif_neg gt]
        exact contDiffOn_const

/-- All paid amplitudes of the actual normal spray on the actual site
menu are regular. Even the receiver using a common old axis retains its
own mask, so at that site the ordinary strength cancels exactly. -/
theorem paid_native_invoice_regular (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (choices : MasterChoices n) (seed : UnitReferenceSeed (E:=Eu n) f)
    (smooth : ContMDiff (IM n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (inj : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,ReferenceAmbient n) f x)) (a : NormalCoefficientParameters n)
    (sf : OldLine n → M → ℝ) (d ds σ : Site → M → ℝ)
    (hsf : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (ds s))
    (hd : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (d s))
    (marked : ∀ s, tsupport (d s)⊆interior {x | σ s x=1})
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (V : Ax → Fin (colors n) → ℝ)
    (R : Group → Set M) (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M (R g))
    (ε strength : ℝ) {Pulse : Type*} (pulse : Eu n → Pulse) (radial : M → ℝ)
    (base : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (Ω : Set (Eu n)) (inside : Ω⊆e.target)
    (hr : ContDiffOn ℝ ∞ (radial ∘ (e.symm : Eu n → M)) Ω) :
    let inv := (e.symm : Eu n → M)
    let H := nativeSiteMenu «D» (withNativeResidualMasks «D» base sf ds inv) d inv C V
    let T := paidNativeFourier «D» raw z seed inv pulse a
    let plan := nativeInvoicePlan (N:=N) «D» z choices raw inv ε (fun g c x => ψ g c x) H
    ∀ L : ∀ x : Eu n, WithLp 2 (Eu («D».beforePulse+1) × normalSpace (I:=IM n) f (inv x)) →ₗᵢ[ℝ] Eu N,
      let p := carriedMainPacket T H L id
      let size := receivingScale H (fun i x => terminalNamedAxis (L x) i)
        (fun i => paidHistoryStrength «D» σ strength radial i ∘ inv)
      ∀ i : plan.Entry, ContDiffOn ℝ ∞ (plan.slowCharge (p.amplitude size) i) Ω := by
  intro inv H T plan L p size
  let incl := fun x : Eu n => (normalSpace (I:=IM n) f (inv x)).subtypeₗᵢ
  have mask (i : OldLabel n) : ContDiffOn ℝ ∞ (H.residualMask i) Ω :=
    chart_read_smooth e he Ω inside _ (installedOptionalMask_smooth «D» sf ds hsf hds i)
  have cut (i : MasterEntry H) : ContDiffOn ℝ ∞ (H.cutoff i.2.1) Ω :=
    chart_read_smooth e he Ω inside _ (hd i.2.1.val)
  have sizes (i : MasterEntry H) : ContDiffOn ℝ ∞
      (fun x => H.cutoff i.2.1 x*((paidHistoryStrength «D» σ strength radial i.1) ∘ inv) x) Ω := by
    let s := i.2.1.val
    have owner : retainedTerminalTarget «D» s=i.1 :=
      (retained_site_of_fromCode «D» (withNativeResidualMasks «D» base sf ds inv) (fun s => d s ∘ inv)
        C V i.1 s).mp i.2.1.property
    have read (x : Eu n) : H.cutoff i.2.1 x*((paidHistoryStrength «D» σ strength radial i.1) ∘ inv) x=
        H.cutoff i.2.1 x*(if retainedTerminalTarget «D» s=Fin.last «D».beforePulse then radial (inv x) else 1) := by
      change d s (inv x)*paidHistoryStrength «D» σ strength radial i.1 (inv x) =
        d s (inv x)*(if retainedTerminalTarget «D» s=Fin.last «D».beforePulse then radial (inv x) else 1)
      rw [← owner]
      exact cutoff_times_paid_strength «D» d σ marked strength radial s (inv x)
    simp_rw [read]
    by_cases last : retainedTerminalTarget «D» s=Fin.last «D».beforePulse
    · simp only [if_pos last]
      exact (cut i).mul hr
    · simp only [if_neg last,mul_one]
      exact cut i
  have amps := amplitude_smooth_from_material T H L id incl
    (fun i => paidHistoryStrength «D» σ strength radial i ∘ inv) Ω
    (native_weak_invoice_atoms_smooth «D» raw z seed smooth inj a pulse e he Ω inside H mask) cut sizes
  have pieces := native_invoice_partitions_smooth (N:=N) «D» z choices raw R ψ ε H e he Ω inside
  intro i
  exact ((pieces i.1 i.2.1).mul (amps i.1)).mul contDiffOn_const

end Occurrences

section Width

open Installation.NativeJointFrameJets

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Compact joint jets for a periodic field defined on a source chart.
The chart needs no extension beyond its own target. Translation in the
angular coordinate is a genuine period also for the full mixed tensors. -/
private theorem invoice_cylinder_price (A : X × ℝ → Y) (Ω K : Set X)
    (opened : IsOpen Ω) (compact : IsCompact K) (inside : K⊆Ω)
    (smooth : ContDiffOn ℝ ∞ A (Ω ×ˢ univ))
    (per : ∀ x, Periodic (fun θ => A (x,θ)) (2*Real.pi)) (J : ℕ) :
    ∃ B>0, ∀ x∈K, ∀ θ : ℝ, ∀ j≤J, ‖iteratedFDeriv ℝ j A (x,θ)‖≤B := by
  let T := 2*Real.pi
  have pos : 0<T := by dsimp [T]; positivity
  have U : IsOpen (Ω ×ˢ (univ : Set ℝ)) := opened.prod isOpen_univ
  have sub : K ×ˢ Icc 0 T ⊆ Ω ×ˢ (univ : Set ℝ) :=
    fun _ h => ⟨inside h.1,mem_univ _⟩
  obtain ⟨b,nonneg,bd⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    (compact.prod isCompact_Icc) U sub A smooth
  let B := 1+∑ i∈Finset.range (J+1), b i
  have nn : 0≤∑ i∈Finset.range (J+1),b i := Finset.sum_nonneg fun i _ => nonneg i
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro x hx θ j hj
  let q := toIcoMod pos 0 θ
  let k := toIcoDiv pos 0 θ
  let v : X × ℝ := (0,k • T)
  have translate : (fun z : X × ℝ => A (z+v))=A := by
    funext z
    change A (z.1+0,z.2+k • T)=A (z.1,z.2)
    simpa only [add_zero] using (per z.1).zsmul k z.2
  have posn : (x,θ)=(x,q)+v := by simp [q,k,v]
  rw [posn,← iteratedFDeriv_comp_add_right j v (x,q),translate]
  have hq := toIcoMod_mem_Ico' pos θ
  have slot := Finset.single_le_sum (s:=Finset.range (J+1)) (f:=b) (fun i _ => nonneg i)
    (Finset.mem_range.mpr (by omega : j<J+1))
  exact (bd j (x,q) ⟨hx,hq.1,hq.2.le⟩).trans (by dsimp [B]; linarith)

/-- Price the real, unscaled slow function at the actual preceding
pulse width. The same price works for every such width. In degree zero
this gives the earlier height needed before buying the terminal widths. -/
theorem invoice_periodic_material_price (A : X × ℝ → Y) (φ : X → ℝ) (Ω K : Set X)
    (opened : IsOpen Ω) (compact : IsCompact K) (inside : K⊆Ω)
    (smooth : ContDiffOn ℝ ∞ A (Ω ×ˢ univ))
    (per : ∀ x, Periodic (fun θ => A (x,θ)) (2*Real.pi))
    (phase : ContDiffOn ℝ ∞ φ Ω) (J : ℕ) :
    ∃ H>0, ∀ rp : Installation.TerminalMetricBudget.Scale, (rp:ℝ)≤1 →
      ∀ j≤J, ∀ x∈K, (rp:ℝ)^j*‖iteratedFDeriv ℝ j
        (fun y => A (y,(rp:ℝ)⁻¹*φ y)) x‖≤H := by
  obtain ⟨B,hB,joint⟩ := invoice_cylinder_price A Ω K opened compact inside smooth per J
  obtain ⟨p,hp,bp⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    compact opened inside φ phase
  obtain ⟨a,ha,ba⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    compact opened inside (id : X → X) contDiffOn_id
  let «D» := 1+∑ i∈Finset.range (J+1), (p i+a i)
  have nn : 0≤∑ i∈Finset.range (J+1), (p i+a i) := Finset.sum_nonneg fun i _ => add_nonneg (hp i) (ha i)
  have one : 1≤«D» := by dsimp [«D»]; linarith
  have subs (i : ℕ) (hi : i≤J) : p i≤«D» ∧ a i≤«D» := by
    have slot := Finset.single_le_sum (s:=Finset.range (J+1)) (f:=fun i => p i+a i)
      (fun k _ => add_nonneg (hp k) (ha k)) (Finset.mem_range.mpr (by omega : i<J+1))
    dsimp [«D»]
    constructor <;> linarith [hp i,ha i]
  refine ⟨(J.factorial:ℝ)*B*«D»^J,by positivity,?_⟩
  intro rp small j hj x hx
  let d := «D»/(rp:ℝ)
  have d1 : 1≤d := (le_div_iff₀ rp.property).mpr (by simpa using small.trans one)
  have Dd : «D»≤d := (le_div_iff₀ rp.property).mpr
    (by simpa using mul_le_mul_of_nonneg_left small (zero_le_one.trans one))
  let raw (y : X) := (y,(rp:ℝ)⁻¹*φ y)
  have rawφ := phase.contDiffAt (opened.mem_nhds (inside hx))
  have ang : ContDiffAt ℝ ∞ (fun y => (rp:ℝ)⁻¹*φ y) x := contDiffAt_const.mul rawφ
  have rows (i : ℕ) (hi : 1 ≤ i) (hij : i≤j) : ‖iteratedFDeriv ℝ i raw x‖≤d^i := by
    have bound := subs i (hij.trans hj)
    have hpow : d≤d^i := le_self_pow₀ d1 (by omega)
    have dFirst : ‖iteratedFDeriv ℝ i (id : X → X) x‖≤d^i :=
      (ba i x hx).trans (bound.2.trans (Dd.trans hpow))
    have dSecond : ‖iteratedFDeriv ℝ i (fun y => (rp:ℝ)⁻¹*φ y) x‖≤d^i := by
      change ‖iteratedFDeriv ℝ i (fun y => (rp:ℝ)⁻¹ • φ y) x‖≤d^i
      rw [iteratedFDeriv_const_smul_apply' (rawφ.of_le (by simp)),norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr rp.property.le)]
      calc
        _ ≤ (rp:ℝ)⁻¹*«D» := mul_le_mul_of_nonneg_left ((bp i x hx).trans bound.1) (inv_nonneg.mpr rp.property.le)
        _ = d := by simp [d,div_eq_mul_inv,mul_comm]
        _ ≤ _ := hpow
    change ‖iteratedFDeriv ℝ i (fun y => (id y,(rp:ℝ)⁻¹*φ y)) x‖≤d^i
    rw [iteratedFDeriv_prodMk contDiffAt_id ang (by simp)]
    apply ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg (zero_le_one.trans d1) _)
    intro v
    rw [ContinuousMultilinearMap.prod_apply,Prod.norm_mk]
    exact max_le ((ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right dFirst (by positivity)))
      ((ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right dSecond (by positivity)))
  have outer := smooth.contDiffAt ((opened.prod isOpen_univ).mem_nhds
    (show raw x∈Ω ×ˢ (univ : Set ℝ) from ⟨inside hx,mem_univ _⟩))
  have h := local_comp_bound j A raw x B d (outer.of_le (by simp))
    ((contDiffAt_id.prodMk ang).of_le (by simp))
    (fun i hi => joint x hx _ i (hi.trans hj)) rows
  have fac : (j.factorial:ℝ)≤J.factorial := by exact_mod_cast Nat.factorial_le hj
  calc
    _ ≤ (rp:ℝ)^j*((j.factorial:ℝ)*B*d^j) := mul_le_mul_of_nonneg_left h (pow_nonneg rp.property.le _)
    _ = (j.factorial:ℝ)*B*«D»^j := by
      dsimp [d]
      rw [← mul_assoc, mul_comm ((rp:ℝ)^j), mul_assoc, ← mul_pow]
      rw [show (rp:ℝ) * («D»/(rp:ℝ)) = «D» by field_simp [rp.property.ne']]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right fac hB.le) (pow_le_pow_right₀ one hj)
      (pow_nonneg (zero_le_one.trans one) _) (by positivity)

end Width

section Reconstruction

variable {n N m : ℕ} {Reg Ord Res Mode Site : Type*} [Fintype Reg]
  {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem signed_pair_same_reader (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (L R : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (ref : ∀ x, W x →ₗᵢ[ℝ] Y)
    (o : MainPacket.PairEvent (Label H)) (x : Eu n) :
    (carriedMainPacket T H L id).quadCoeff o x=(carriedMainPacket T H R id).quadCoeff o x := by
  rcases o with ⟨⟨⟨a,h⟩,⟨b,k⟩⟩,ch⟩
  cases a with
  | inl a =>
    cases b with
    | inl b => rw [residual_pair_signed_gram T H L id ref,residual_pair_signed_gram T H R id ref]
    | inr b =>
      exact (mixed_pair_invoices_zero T H L id a b h k ch x).1.trans
        (mixed_pair_invoices_zero T H R id a b h k ch x).1.symm
  | inr a =>
    cases b with
    | inl b =>
      exact (mixed_pair_invoices_zero T H L id b a k h ch x).2.trans
        (mixed_pair_invoices_zero T H R id b a k h ch x).2.symm
    | inr b => rw [master_pair_signed_gram,master_pair_signed_gram]

/-- Only the pulse receiver depends on the previous angular mark. Its
dependence is exactly affine, also after allocation to its real signed
copy and payer. Two frozen material evaluations determine the entire
function, including derivatives, without differentiating any moving
isometry. Both evaluations use the same pending finite plan. -/
theorem paid_invoice_two_readings {Donor Copy : Type*} [Fintype Donor] [Fintype Copy]
    (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m+1)) Mode Site (Eu n))
    (plan : CopyPlan (MainPacket.Event (Label H) N) Donor Copy n)
    (ref : ∀ x, W x →ₗᵢ[ℝ] Y)
    (base L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (strength zero one : Fin (m+1) → Eu n → ℝ) (radial : Eu n → ℝ)
    (onSite : ∀ (i : MasterEntry H) x,
      H.cutoff i.2.1 x*strength i.1 x =
        H.cutoff i.2.1 x*zero i.1 x +
          (H.cutoff i.2.1 x*one i.1 x-H.cutoff i.2.1 x*zero i.1 x)*radial x) :
    let amp (F : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (u : Fin (m+1) → Eu n → ℝ) :=
      (carriedMainPacket T H F id).amplitude (receivingScale H (fun i x => terminalNamedAxis (F x) i) u)
    ∀ (j : plan.Entry) (x : Eu n),
      plan.slowCharge (amp L strength) j x =
        plan.slowCharge (amp base zero) j x +
          (plan.slowCharge (amp base one) j x-plan.slowCharge (amp base zero) j x)*radial x := by
  intro amp
  have raw (o : MainPacket.Event (Label H) N) (x : Eu n) :
      amp L strength o x=amp base zero o x+(amp base one o x-amp base zero o x)*radial x := by
    cases o with
    | inl o =>
      have row : (carriedMainPacket T H L id).eventRow (.inl o)=(carriedMainPacket T H base id).eventRow (.inl o) := rfl
      simp only [amp,MainPacket.amplitude,row,signed_pair_same_reader T H L base ref o x,sub_self,zero_mul,add_zero]
      by_cases hz : (carriedMainPacket T H base id).eventRow (.inl o)=0
      · simp only [if_pos hz]
      · simp only [if_neg hz]
    | inr o =>
      rcases o with ⟨⟨a,h⟩,side⟩
      cases a with
      | inl i =>
        simp [amp,MainPacket.amplitude,MainPacket.receiverCoeff,MainPacket.receiverPart,receivingScale]
      | inr i =>
        have val (F : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (u : Fin (m+1) → Eu n → ℝ) :
            (carriedMainPacket T H F id).receiverCoeff
              (receivingScale H (fun a x => terminalNamedAxis (F x) a) u) ((.inr i,h),side) x =
            (if h=0 ∧ side=false then -2*H.masterAmplitude*H.code i.1 i.2.2.1*H.cutoff i.2.1 x*u i.1 x else 0) :=
          receiver_signed_scalar T H F id u i h side x
        simp only [amp,MainPacket.amplitude,val]
        split_ifs
        · linear_combination (-2*H.masterAmplitude*H.code i.1 i.2.2.1)*(onSite i x)
        · ring
  intro j x
  dsimp only [CopyPlan.slowCharge]
  rw [raw j.1 x]
  ring

end Reconstruction

section Prepaid

open Installation.PulseRotationBudget
open Installation.TerminalShapeBudget

variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]

/-- The unsliced, same-seed waveform is smooth in source and angle
through its strict radial reserve at *every* angle. Periodicity is an
identity on the whole chart function, including outside the compact
observation set. -/
theorem initial_invoice_radial_profile (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Eu N) (valid : cols.Valid (n:=n) data F)
    (spare : ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ cols.spare)
    (weights : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (data.weight i))
    (weak : ∀ i, ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ (fun x => data.weight i x • cols.weak i x))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (Ω : Set (Eu n)) (inside : Ω⊆e.target) :
    let inv := (e.symm : Eu n → M)
    let K (z : Eu n × ℝ) := ‖pulseK data cols (start F) (inv z.1,z.2)‖
    ContDiffOn ℝ ∞ K (Ω ×ˢ univ) ∧ ∀ x, Periodic (fun t => K (x,t)) (2*Real.pi) := by
  intro inv K
  let O := Ω ×ˢ (univ : Set ℝ)
  have first : MapsTo (Prod.fst : Eu n × ℝ → Eu n) O Ω := fun _ h => h.1
  have p : ContDiffOn ℝ ∞ (fun z : Eu n × ℝ => cols.spare (inv z.1)) O :=
    (chart_read_smooth e he Ω inside _ spare).comp contDiff_fst.contDiffOn first
  have w (i : Fin k) : ContDiffOn ℝ ∞ (fun z : Eu n × ℝ => data.weight i (inv z.1)) O :=
    (chart_read_smooth e he Ω inside _ (weights i)).comp contDiff_fst.contDiffOn first
  have v (i : Fin k) : ContDiffOn ℝ ∞ (fun z : Eu n × ℝ => data.weight i (inv z.1) • cols.weak i (inv z.1)) O :=
    (chart_read_smooth e he Ω inside _ (weak i)).comp contDiff_fst.contDiffOn first
  let prepared (z : Eu n × ℝ) : Inputs (Eu N) k :=
    (cols.spare (inv z.1),fun i => data.weight i (inv z.1),
      fun i => data.weight i (inv z.1) • cols.weak i (inv z.1),z.2)
  have exactK (z : Eu n × ℝ) :
      pulseK data cols (start F) (inv z.1,z.2)=modelAcceleration (prepared z) :=
    (modelAcceleration_actual _ _ _ _).symm
  have acc : ContDiffOn ℝ ∞ (fun z => modelAcceleration (prepared z)) O := by
    unfold modelAcceleration
    refine p.add (ContDiffOn.sum (s := Finset.univ) (fun i _ => ?_))
    have q : ContDiff ℝ ∞ (fun z : Eu n × ℝ => PulseWindows.profile i z.2) :=
      (PulseWindows.profile_smooth i).comp contDiff_snd
    exact ((((w i).mul contDiffOn_const).mul (q.contDiffOn.pow 2)).smul p).add (q.contDiffOn.smul (v i))
  constructor
  · dsimp only [K]
    simp_rw [exactK]
    have radial := (acc.inner ℝ acc).sqrt (fun z _ => by
      rw [real_inner_self_eq_norm_sq,← exactK]
      exact pow_ne_zero _ ((materialPulseInterval k).1.trans
        (incomingPulse_bounds data cols F (start F) valid (start_carries F) _ _).1).ne')
    simp only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] at radial
    exact radial
  · intro x t
    simp only [K,exactK,modelAcceleration,prepared]
    simp only [PulseWindows.profile_periodic _ t]

/-- Repay a signed material pair or a receiver from its two frozen
readings. Prices come from one physical seed and precede every carried
history, its pulse radius, center, terminal width and observations. -/
theorem native_affine_invoice_price (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → Eu N) (valid : cols.Valid (n:=n) data F)
    (spare : ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ cols.spare)
    (weights : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (data.weight i))
    (weak : ∀ i, ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ (fun x => data.weight i x • cols.weak i x))
    (phase : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (Ω K : Set (Eu n)) (opened : IsOpen Ω) (compact : IsCompact K) (inside : K⊆Ω) (chart : Ω⊆e.target)
    (A B : Eu n → ℝ) (ha : ContDiffOn ℝ ∞ A Ω) (hb : ContDiffOn ℝ ∞ B Ω) (J : ℕ) :
    ∃ H>0, ∀ (st : State M N), Carries (n:=n) F st → ∀ rp : Installation.TerminalMetricBudget.Scale,
      (rp:ℝ)≤1 → let inv := (e.symm : Eu n → M)
      let h (x : Eu n) := A x+(B x-A x)*‖pulseK data cols st (inv x,(rp:ℝ)⁻¹*data.pulsePhase (inv x))‖
      (∀ j≤J, ∀ x∈K, (rp:ℝ)^j*‖iteratedFDeriv ℝ j h x‖≤H) ∧
        ContDiffOn ℝ ∞ h Ω ∧ ∀ x∈K, |h x|≤H := by
  let inv := (e.symm : Eu n → M)
  let pulse (z : Eu n × ℝ) := ‖pulseK data cols (start F) (inv z.1,z.2)‖
  obtain ⟨ps,per⟩ := initial_invoice_radial_profile data cols F valid spare weights weak e he Ω chart
  let field (z : Eu n × ℝ) := A z.1+(B z.1-A z.1)*pulse z
  have first : MapsTo (Prod.fst : Eu n × ℝ → Eu n) (Ω ×ˢ univ) Ω := fun _ h => h.1
  have mat : ContDiffOn ℝ ∞ field (Ω ×ˢ univ) :=
    (ha.comp contDiff_fst.contDiffOn first).add (((hb.sub ha).comp contDiff_fst.contDiffOn first).mul ps)
  have cycle (x : Eu n) : Periodic (fun t => field (x,t)) (2*Real.pi) := by
    intro t
    dsimp only [field]
    rw [show pulse (x,t+2*Real.pi)=pulse (x,t) from per x t]
  have φ := chart_read_smooth e he Ω chart _ phase
  obtain ⟨H,pos,h⟩ := invoice_periodic_material_price field (data.pulsePhase ∘ inv) Ω K opened compact inside
    mat cycle φ J
  refine ⟨H,pos,?_⟩
  intro st carry rp small inv' h'
  have fixed : h'=fun x => field (x,(rp:ℝ)⁻¹*(data.pulsePhase ∘ inv) x) := by
    funext x
    dsimp only [h',inv',field,pulse]
    rw [pulseK_carried_norm data cols F valid st carry] <;> rfl
  rw [fixed]
  have prices := h rp small
  refine ⟨prices,mat.comp (contDiffOn_id.prodMk (contDiffOn_const.mul φ)) (fun _ h => ⟨h,mem_univ _⟩),?_⟩
  intro x hx
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using prices 0 (Nat.zero_le _) _ hx

end Prepaid

section RealPayment

variable {n N k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Nmin : Fin 2 → ℕ} {f : M → ReferenceAmbient n}
local notation "Ax" => Fin («D».beforePulse+1)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))

/-- Buy the actual paid entries of one elected table *before* donor
strength, pulse or terminal width, physical isometry, and transport
history. The zero and unit evaluations in the proof are material
readings of a single signed amplitude. The conclusion is about the
original per-copy charge with its original funding coefficient. -/
theorem native_paid_occurrence_prices {Ord Pulse : Type*}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (seed : UnitReferenceSeed (E:=Eu n) f) (smooth : ContMDiff (IM n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (inj : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,ReferenceAmbient n) f x)) (a : NormalCoefficientParameters n)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds σ : Site → M → ℝ)
    (hsf : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (ds s))
    (hd : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (d s)) (marked : ∀ s, tsupport (d s)⊆interior {x | σ s x=1})
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (V : Ax → Fin (colors n) → ℝ)
    (R : Group → Set M) (ψ : (g : Group) → SmoothPartitionOfUnity (Fin 2) (IM n) M (R g))
    (ε : ℝ) (weight : Fin k → M → ℝ)
    (cols : InitialColumns M N «D».beforePulse k) (F : M → Eu N)
    (spare : ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ cols.spare)
    (weights : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (weight i))
    (weak : ∀ i, ContMDiff (IM n) 𝓘(ℝ,Eu N) ∞ (fun x => weight i x • cols.weak i x))
    (base : SlowDebit.FourPartData Ord (OldLabel n) Ax (PublicMode n) Site (Eu n))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (K Ω : Set (Eu n)) (compact : IsCompact K) (opened : IsOpen Ω) (inside : K⊆Ω) (chart : Ω⊆e.target) (J : ℕ) :
    let recipe (C : ℝ) := innerPulseRecipe «D» raw z m ρ θ ds σ ε C weight
    cols.Valid (n:=n) (recipe 1) F → ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe 1).pulsePhase →
    let inv := (e.symm : Eu n → M)
    let H := nativeSiteMenu «D» (withNativeResidualMasks «D» base sf ds inv) d inv C V
    let plan := nativeInvoicePlan (N:=N) «D» z m raw inv ε (fun g c x => ψ g c x) H
    ∃ price : plan.Entry → ℝ, (∀ j, 0<price j) ∧
      ∀ (strength : ℝ) (pulse : Eu n → Pulse) (st : State M N), Carries (n:=n) F st →
      ∀ rp : Installation.TerminalMetricBudget.Scale, (rp:ℝ)≤1 →
      ∀ L : ∀ x : Eu n, WithLp 2 (Eu («D».beforePulse+1) × normalSpace (I:=IM n) f (inv x)) →ₗᵢ[ℝ] Eu N,
        let radial (x : M) := ‖pulseK (recipe strength) cols st (x,(rp:ℝ)⁻¹*(recipe strength).pulsePhase x)‖
        let T := paidNativeFourier «D» raw z seed inv pulse a
        let p := carriedMainPacket T H L id
        let size := receivingScale H (fun i x => terminalNamedAxis (L x) i)
          (fun i => paidHistoryStrength «D» σ strength radial i ∘ inv)
        let charge := plan.slowCharge (p.amplitude size)
        ∀ j : plan.Entry, ContDiffOn ℝ (J+1 : ℕ) (charge j) Ω ∧
          (∀ x∈K, |charge j x|≤price j) ∧
          ∀ r≤J+1, ∀ x∈K, (rp:ℝ)^r*‖iteratedFDeriv ℝ r (charge j) x‖≤price j := by
  classical
  intro recipe valid phase inv H plan
  let Place := ∀ x : Eu n, WithLp 2 (Eu («D».beforePulse+1) × normalSpace (I:=IM n) f (inv x)) →ₗᵢ[ℝ] Eu N
  by_cases inhabited : Nonempty Place
  · let baseL : Place := Classical.choice inhabited
    let constantPulse := fun _ : Eu n => ()
    let T := paidNativeFourier «D» raw z seed inv constantPulse a
    let seedSize (c : ℝ) := fun i : Ax => paidHistoryStrength «D» σ 1 (fun _ => c) i ∘ inv
    let amp (L : Place) (size : Ax → Eu n → ℝ) :=
      (carriedMainPacket T H L id).amplitude (receivingScale H (fun i x => terminalNamedAxis (L x) i) size)
    let fixed (c : ℝ) := plan.slowCharge (amp baseL (seedSize c))
    have reg (c : ℝ) : ∀ j : plan.Entry, ContDiffOn ℝ ∞ (fixed c j) Ω :=
      paid_native_invoice_regular «D» raw z m seed smooth inj a sf d ds σ hsf hds hd marked C V R ψ ε
        1 constantPulse (fun _ => c) base e he Ω chart contDiffOn_const baseL
    have each (j : plan.Entry) := native_affine_invoice_price (recipe 1) cols F valid spare weights weak phase
      e he Ω K opened compact inside chart (fixed 0 j) (fixed 1 j) (reg 0 j) (reg 1 j) (J+1)
    choose price hprice bound using each
    refine ⟨price,hprice,?_⟩
    intro strength pulse st carry rp small L radial actualT p size charge j
    let strengthAt := fun i => paidHistoryStrength «D» σ strength radial i ∘ inv
    have site (i : MasterEntry H) (x : Eu n) :
        H.cutoff i.2.1 x*strengthAt i.1 x=H.cutoff i.2.1 x*seedSize 0 i.1 x+
          (H.cutoff i.2.1 x*seedSize 1 i.1 x-H.cutoff i.2.1 x*seedSize 0 i.1 x)*radial (inv x) := by
      let s := i.2.1.val
      have owner : retainedTerminalTarget «D» s=i.1 :=
        (retained_site_of_fromCode «D» (withNativeResidualMasks «D» base sf ds inv) (fun s => d s ∘ inv)
          C V i.1 s).mp i.2.1.property
      change d s (inv x)*paidHistoryStrength «D» σ strength radial i.1 (inv x)=
        d s (inv x)*paidHistoryStrength «D» σ 1 (fun _ => 0) i.1 (inv x)+
        (d s (inv x)*paidHistoryStrength «D» σ 1 (fun _ => 1) i.1 (inv x)-
          d s (inv x)*paidHistoryStrength «D» σ 1 (fun _ => 0) i.1 (inv x))*radial (inv x)
      rw [← owner]
      simp only [cutoff_times_paid_strength «D» d σ marked]
      split_ifs <;> ring
    let incl := fun x : Eu n => (normalSpace (I:=IM n) f (inv x)).subtypeₗᵢ
    have equality : charge j=fun x => fixed 0 j x+(fixed 1 j x-fixed 0 j x)*
        ‖pulseK (recipe 1) cols st (inv x,(rp:ℝ)⁻¹*(recipe 1).pulsePhase (inv x))‖ := by
      funext x
      exact paid_invoice_two_readings T H plan incl baseL L strengthAt (seedSize 0) (seedSize 1)
        (radial ∘ inv) site j x
    rw [equality]
    have b := bound j st carry rp small
    exact ⟨b.2.1.of_le (by simp),b.2.2,b.1⟩
  · refine ⟨fun _ => 1,fun _ => zero_lt_one,?_⟩
    intro strength pulse st carry rp small L
    exact (inhabited ⟨L⟩).elim

/-- Literal passage from the initial source menu used for pricing to the
late four-part debit used for the metric. The earlier ratios, scalar
weights and pulse energy are allowed to change. The equality is on the
original dependent payer entries, before taking derivatives. -/
theorem native_invoice_late_debit (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : Site → M → ℝ)
    (ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ord : Fin «D».beforePulse → ℝ) (rp rt : ℝ) (weight : Fin «D».beforePulse → M → ℝ)
    (pulseAmp pulseEnergy : M → ℝ) (inv : Eu n → M) (ψ : Group → Fin 2 → M → ℝ)
    (seed : UnitReferenceSeed (E:=Eu n) f) (a : NormalCoefficientParameters n) {Pulse : Type*} (pulse : Eu n → Pulse)
    (L : ∀ x : Eu n, WithLp 2 (Eu («D».beforePulse+1) × normalSpace (I:=IM n) f (inv x)) →ₗᵢ[ℝ] Eu N)
    (strength : Ax → Eu n → ℝ) :
    let V := restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code)
    let early := chartTerminalDebit (nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code
      (fun _ => 1) 1 1 (fun _ _ => 1) (fun _ => 1) (fun _ => 1)) inv
    let H₀ := nativeSiteMenu «D» (withNativeResidualMasks «D» early sf ds inv) d inv C V
    let H := chartTerminalDebit (nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code
      ord rp rt weight pulseAmp pulseEnergy) inv
    let T := paidNativeFourier «D» raw z seed inv pulse a
    let plan₀ := nativeInvoicePlan (N:=N) «D» z m raw inv ε ψ H₀
    let plan := nativeInvoicePlan (N:=N) «D» z m raw inv ε ψ H
    let amp₀ := (carriedMainPacket T H₀ L id).amplitude
      (receivingScale H₀ (fun i x => terminalNamedAxis (L x) i) strength)
    let amp := (carriedMainPacket T H L id).amplitude
      (receivingScale H (fun i x => terminalNamedAxis (L x) i) strength)
    let sameScheme (o : MainPacket.Event (Label H) N) (c : Fin 2) :
        plan.scheme o c = plan₀.scheme o c := by
      rcases o with ⟨⟨⟨r,h⟩,⟨s,k⟩⟩,ch⟩ | ⟨⟨r,h⟩,side⟩
      · cases r <;> cases s <;> rfl
      · cases r <;> rfl
    ∀ j : plan.Entry, plan.slowCharge amp j = plan₀.slowCharge amp₀
      ⟨j.1,j.2.1,Fin.cast (congrArg Funding.count (sameScheme j.1 j.2.1)) j.2.2⟩ := by
  intro V early H₀ H T plan₀ plan amp₀ amp sameScheme j
  have weightEq {s t : Funding (Fin «D».beforePulse)} (h : s=t) (l : Fin s.count) :
      s.weight l = t.weight (Fin.cast (congrArg Funding.count h) l) := by
    cases h
    rfl
  have part (o : MainPacket.Event (Label H) N) (c : Fin 2) : plan.partition o c = plan₀.partition o c := by
    rcases o with ⟨⟨⟨r,h⟩,⟨s,k⟩⟩,ch⟩ | ⟨⟨r,h⟩,side⟩
    · cases r <;> cases s <;> rfl
    · cases r <;> rfl
  have sameAmp (o : MainPacket.Event (Label H) N) (x : Eu n) : amp o x = amp₀ o x := by
    cases o with
    | inl o =>
      have row : (carriedMainPacket T H L id).eventRow (.inl o) =
          (carriedMainPacket T H₀ L id).eventRow (.inl o) := by
        rcases o with ⟨⟨⟨r,h⟩,⟨s,k⟩⟩,ch⟩
        cases r <;> cases s <;> rfl
      have quad : (carriedMainPacket T H L id).quadCoeff o x =
          (carriedMainPacket T H₀ L id).quadCoeff o x := by
        rcases o with ⟨⟨⟨r,h⟩,⟨s,k⟩⟩,ch⟩
        cases r <;> cases s <;> rfl
      by_cases hz : (carriedMainPacket T H₀ L id).eventRow (.inl o) = 0 <;>
        simp only [amp,amp₀,MainPacket.amplitude,row,quad,hz,ite_true,ite_false]
    | inr o =>
      rcases o with ⟨⟨r,h⟩,side⟩
      cases r <;> rfl
  funext x
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrFun (part j.1 j.2.1) x) (sameAmp j.1 x))
    (weightEq (sameScheme j.1 j.2.1) j.2.2)

end RealPayment

section TerminalWidth

variable {n : ℕ} {Event Donor Copy : Type*} [Fintype Event] [Fintype Copy] [Fintype Donor]

/-- The aggregate on each original event buys the earlier amplitude
height, while the sum of all paid entries bounds the single last width.
Events with no paid positions are included and cost zero. -/
theorem actual_invoice_terminal_width (plan : CopyPlan Event Donor Copy n) (H : plan.Entry → ℝ)
    (positive : ∀ j, 0<H j) (rp : Installation.TerminalMetricBudget.Scale) :
    let cap (o : Event) := ∑ j : plan.Entry, if j.1=o then H j else 0
    (∀ o, 0≤cap o) ∧ (∀ j : plan.Entry, H j≤cap j.1) ∧
      ∃ limit>0, ∀ s : Installation.TerminalMetricBudget.Scale, (s:ℝ)≤limit →
        ∀ j, (s:ℝ)/(rp:ℝ)≤(1+H j)⁻¹ := by
  classical
  intro cap
  have total : 0≤∑ j : plan.Entry, H j := Finset.sum_nonneg fun j _ => (positive j).le
  refine ⟨fun o => Finset.sum_nonneg (fun i _ => by split_ifs; exact (positive i).le; exact le_rfl),?_,?_⟩
  · intro j
    have single := Finset.single_le_sum (s:=Finset.univ) (f:=fun i : plan.Entry => if i.1=j.1 then H i else 0)
      (fun i _ => by split_ifs; exact (positive i).le; exact le_rfl) (Finset.mem_univ j)
    simpa [cap] using single
  · refine ⟨(rp:ℝ)/(1+∑ j : plan.Entry,H j),div_pos rp.property (by linarith),?_⟩
    intro s small j
    have hj : H j≤∑ i : plan.Entry,H i := Finset.single_le_sum (fun i _ => (positive i).le) (Finset.mem_univ j)
    have a : 0<1+H j := by linarith [positive j]
    have b : 0<1+∑ i : plan.Entry,H i := by linarith
    apply (div_le_iff₀ rp.property).mpr
    rw [mul_comm,← div_eq_mul_inv]
    exact small.trans (div_le_div_of_nonneg_left rp.property.le a (by linarith))

end TerminalWidth

end CriticalEmbedding.Endpoint
