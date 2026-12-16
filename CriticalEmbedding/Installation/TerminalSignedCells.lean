import CriticalEmbedding.Foundations.Target
import CriticalEmbedding.Installation.TerminalSampleGauge
import CriticalEmbedding.SignedPencils.P04.NativeSampledStressWindow

/-!
# A signed sampling cover for the perturbed unit kernel

The initial centers are chosen on the compact graph of the unperturbed
kernel at energy one. Each perturbed test is compared with a center on
the same base fiber. The selected law, compact body, section and strict
sign margin then persist on a spatial neighborhood of the actual row.
-/

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Function Module MeasureTheory Measure Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace ENNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n

/-- A finite choice of cells with a common perturbation radius and the
original (possibly larger) local radii for the open signed tests. -/
abbrev NativeSignedUnitCellBook
    {P X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S) (e : Module.Basis (Fin n) ℝ Model)
    (K : P→Set X) (C : P→X→S→L[ℝ] N) (D₁ : P→X→Model→L[ℝ] S→L[ℝ] N)
    (E : ∀ i,(↥(K i))×S→ℝ) (sign : P→ℝ)
    (μ : ∀ (i:P),X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : ∀ (i:P),X×S→∀ d,Set (NativeMarkSource 96 d)) : Prop :=
  let B := fun i => {z : X×S | ∃ hx : z.1∈K i,E i (⟨z.1,hx⟩,z.2)=1 ∧ C i z.1 z.2=0}
  ∃ (ell : ∀ i,↥(B i)→StrongDual ℝ (StrongDual ℝ Model))
    (s : ∀ i (z : B i),NativeCubicCenter 96 j gm e (C i z.val.1) (D₁ i z.val.1)
      (ell i z).ker (ell i z).ker (Fin 96))
    (labels : ∀ i,Finset (↥(B i)))
    (cell : ∀ i (l : ↥(labels i)),NativeMarkedCell 96 (X×S) (ell i l.val).ker Model S N (Fin n)),
    ∃ ρ>0,∃ δ>0,(∀ i (z:B i),((s i z).stress:S)=z.val.2 ∧ (s i z).sign=sign i) ∧
    (∀ i (l:↥(labels i)), IsOpen (cell i l).guard ∧ (cell i l).smoothOnGuard ∧
      ρ≤(cell i l).scale ∧ 0<(cell i l).constant) ∧
    (∃ (U : ∀ i,↥(labels i) → Set (↥(B i))) (r : P → ℝ),
      (∀ i,0<r i ∧ ρ≤r i) ∧
      (∀ i (z:↥(B i)),∃ l,z∈U i l) ∧
      (∀ i (l:↥(labels i)),IsOpen (U i l) ∧ l.val∈U i l ∧ r i≤(cell i l).scale ∧
        ∀ z∈U i l,∀ p : X×S,Dist.dist p z.val≤r i →
        ∀ F : S→L[ℝ] N,‖F-C i z.val.1‖≤r i →
        ∀ jet : Model→L[ℝ] S→L[ℝ] N,‖jet-D₁ i z.val.1‖≤r i →
        ∀ test : S,‖test-z.val.2‖≤r i → ∀ sg:ℝ,|sg-sign i|≤r i →
          let c := cell i l
          let anchor := s i l.val
          c.works j gm e anchor (μ i l.val.val c.d) (L i l.val.val c.d) (p,(F,jet)) ∧
          ∀ a:ℝ,0≤a → a≤r i → ∀ t∈L i l.val.val c.d,
            r i<c.sampledStress j anchor.chart (p,(F,jet)) test sg a t) ∧
      ∀ i x (hx:x∈K i) (F:S→L[ℝ] N) (jet:Model→L[ℝ] S→L[ℝ] N) (v:S),
        v∈F.ker → E i (⟨x,hx⟩,v)=1 → ‖F-C i x‖<min ρ δ → ‖jet-D₁ i x‖<ρ →
        ∃ (z:↥(B i)) (l:↥(labels i)),z∈U i l ∧ z.val.1=x ∧
          Dist.dist (x,v) z.val<r i ∧ ‖v-z.val.2‖<r i ∧
          ‖F-C i z.val.1‖<r i ∧ ‖jet-D₁ i z.val.1‖<r i ∧
          let c := cell i l
          let anchor := s i l.val
          c.works j gm e anchor (μ i l.val.val c.d) (L i l.val.val c.d) ((x,v),(F,jet)) ∧
          ∀ a : ℝ,0≤a → a≤r i → ∀ t∈L i l.val.val c.d,
            r i<c.sampledStress j anchor.chart ((x,v),(F,jet)) v (sign i) a t) ∧
    ∀ i x (hx : x∈K i) (F : S→L[ℝ] N) (jet : Model→L[ℝ] S→L[ℝ] N) (v : S), v∈F.ker → E i (⟨x,hx⟩,v)=1 →
      ‖F-C i x‖≤min ρ δ → ‖jet-D₁ i x‖≤ρ →
      ∃ l : ↥(labels i),
        let c := cell i l
        let center := s i l.val
        c.works j gm e center (μ i l.val.val c.d) (L i l.val.val c.d) ((x,v),(F,jet)) ∧
        ∀ a:ℝ,0≤a → a≤ρ → ∀ t∈L i l.val.val c.d,
          ρ<c.sampledStress j center.chart ((x,v),(F,jet)) v (sign i) a t

section Selection

local notation "IM" => 𝓘(ℝ,Model)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M] [IsManifold IM ∞ M]
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

include g in
/-- Compact recovery and the finite subcover give one tolerance before
the perturbed row and its unit stress have been specified. -/
theorem native_funded_signed_current_cells
    {P X S N : Type*} [Fintype P] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S)
    (pg : ∀ v:S,v≠0 → 0<gm v v) (e : Module.Basis (Fin n) ℝ Model)
    (dim : Module.finrank ℝ S=Module.finrank ℝ N+Module.finrank ℝ Model)
    (K : P→Set X) (compact : ∀ i,IsCompact (K i))
    (C : P→X→S→L[ℝ] N) (D₁ : P→X→Model→L[ℝ] S→L[ℝ] N)
    (hc : ∀ i,ContinuousOn (C i) (K i)) (hd : ∀ i,ContinuousOn (D₁ i) (K i))
    (sur : ∀ i x,x∈K i → Surjective (C i x))
    (E : ∀ i,(↥(K i))×S→ℝ) (ce : ∀ i,Continuous (E i))
    (positive : ∀ i x (v:S),v≠0 → 0<E i (x,v))
    (quad : ∀ i x (v:S) (r:ℝ),E i (x,r • v)=r*r*E i (x,v))
    (sign : P→ℝ)
    (elect : ∀ i x (hx : x∈K i) (v : (C i x).ker),E i (⟨x,hx⟩,(v:S))=1 →
      InstalledCubicSuccess j gm e (C i x) (D₁ i x) v (sign i))
    (base : P→X×S→M) (reg : ∀ i,ContMDiff 𝓘(ℝ,X×S) IM ∞ (base i))
    (μ : ∀ (i:P),X×S→∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i z d,(μ i z d).IsAddHaarMeasure)
    (L : ∀ (i:P),X×S→∀ d,Set (NativeMarkSource 96 d)) (hL : ∀ i z d,IsCompact (L i z d)) :
    NativeSignedUnitCellBook j gm e K C D₁ E sign μ L := by
  classical
  unfold NativeSignedUnitCellBook
  intro B
  let τ (i : P) (z : X×S) : (C i z.1).ker := if h:C i z.1 z.2=0 then ⟨z.2,h⟩ else 0
  have val (i : P) (z : X×S) (hz : z∈B i) : (τ i z:S)=z.2 := by
    obtain ⟨_,_,h⟩ := hz
    simp only [τ,dif_pos h]
  have prep (i : P) := CriticalEmbedding.Installation.TerminalSampledShape.native_compact_unit_kernel_graph gm pg (K i) (compact i)
    (C i) (hc i) (sur i) (E i) (ce i) (positive i) (quad i)
  have buy (i : P) : SmoothNativeSignedSamplingCover j gm e (B i)
      (fun z => C i z.1) (fun z => D₁ i z.1) (τ i) (fun _ => sign i)
      (fun z d => μ i z.val d) (fun z d => L i z.val d) := by
    have into : MapsTo Prod.fst (B i) (K i) := by
      intro z hz
      obtain ⟨hk,_⟩ := hz
      exact hk
    refine compact_smooth_native_sampled_stress_cover j gm pg e dim _ (prep i).1 _ _
      ((hc i).comp continuous_fst.continuousOn into) ((hd i).comp continuous_fst.continuousOn into)
      (τ i) (fun _ => sign i) (continuous_snd.continuousOn.congr (val i)) continuousOn_const
      ?_ g (base i) (reg i) _ (fun z => haar i z.val) _ (fun z => hL i z.val)
    intro z hz
    have vz := val i z hz
    obtain ⟨hk,unit,_⟩ := hz
    exact elect i z.1 hk (τ i z) (by simpa only [vz] using unit)
  unfold SmoothNativeSignedSamplingCover at buy
  choose ell s hmark labels cell U r hr cover cells using buy
  choose d hδ back using fun i => (prep i).2 (r i) (hr i)
  obtain ⟨ρ,hρ,ρle⟩ := positive_floor_on_finset r hr Finset.univ
  obtain ⟨δ,hd₀,δle⟩ := positive_floor_on_finset d hδ Finset.univ
  have rr (i:P) : ρ≤r i := ρle i (Finset.mem_univ i)
  have dd (i:P) : δ≤d i := δle i (Finset.mem_univ i)
  refine ⟨ell,s,labels,cell,ρ,hρ,δ,hd₀,?_,?_,?_,?_⟩
  · intro i z
    exact ⟨(congrArg Subtype.val (hmark i z).1).trans (val i z.val z.property),(hmark i z).2⟩
  · intro i l
    obtain ⟨_,_,sc,ct,op,sm,_⟩ := cells i l
    exact ⟨op,sm,(rr i).trans sc,ct⟩
  · have useOn (i : P) (l : ↥(labels i)) (z : ↥(B i)) (owner : z∈U i l)
        (p : X×S) (rawAt : Dist.dist p z.val≤r i)
        (F : S→L[ℝ] N) (fAt : ‖F-C i z.val.1‖≤r i)
        (jet : Model→L[ℝ] S→L[ℝ] N) (jAt : ‖jet-D₁ i z.val.1‖≤r i)
        (test : S) (testAt : ‖test-z.val.2‖≤r i) (sg : ℝ) (sgAt : |sg-sign i|≤r i) :=
      (cells i l).2.2.2.2.2.2 z owner p rawAt F fAt jet jAt test
        (by simpa only [val i z.val z.property] using testAt) sg sgAt
    refine ⟨U,r,fun i => ⟨hr i,rr i⟩,cover,?_,?_⟩
    · intro i l
      obtain ⟨op,owner,sc,_,_,_,_⟩ := cells i l
      exact ⟨op,owner,sc,useOn i l⟩
    · intro i x hx F jet v hv unit cf df
      obtain ⟨z,zx,sv,«near»⟩ := back i x hx F
        (cf.le.trans ((min_le_right _ _).trans (dd i))) v hv unit
      obtain ⟨l,owner⟩ := cover i z
      have nearF : ‖F-C i z.val.1‖<r i := by
        rw [zx]; exact cf.trans_le ((min_le_left _ _).trans (rr i))
      have nearJ : ‖jet-D₁ i z.val.1‖<r i := by
        rw [zx]; exact df.trans_le (rr i)
      have selfSign : |sign i-sign i|≤r i := by
        simpa only [sub_self,abs_zero] using (hr i).le
      exact ⟨z,l,owner,zx,«near»,sv,nearF,nearJ,
        useOn i l z owner (x,v) «near».le F nearF.le jet nearJ.le v sv.le (sign i) selfSign⟩
  · intro i x hx F jet v hv unit fnear dnear
    obtain ⟨z,zx,vs,raw⟩ := back i x hx F
      (fnear.trans ((min_le_right _ _).trans (dd i))) v hv unit
    obtain ⟨l,owners⟩ := cover i z
    obtain ⟨_,_,_,_,_,_,use⟩ := cells i l
    have cf : ‖F-C i z.val.1‖≤r i := by rw [zx]; exact fnear.trans ((min_le_left _ _).trans (rr i))
    have df : ‖jet-D₁ i z.val.1‖≤r i := by rw [zx]; exact dnear.trans (rr i)
    have sv : ‖v-(τ i z.val:S)‖≤r i := by rw [val i z.val z.property]; exact vs.le
    obtain ⟨paid,margin⟩ := use z owners (x,v) raw.le F cf jet df v sv (sign i)
      (by simpa only [sub_self,abs_zero] using (hr i).le)
    exact ⟨l,paid,fun a ha hcap t ht => (rr i).trans_lt (margin a ha (hcap.trans (rr i)) t ht)⟩

#print axioms native_funded_signed_current_cells

end Selection

/-- The physical pair, fiber integration data and the open region where
the same chosen owner continues to work. -/
abbrev native_signed_physical_cell_receipt
    {P X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S)
    (e : Module.Basis (Fin n) ℝ Model)
    (K : P→Set X) (C : P→X→S→L[ℝ] N) (D₁ : P→X→Model→L[ℝ] S→L[ℝ] N)
    (E : ∀ i,(↥(K i))×S→ℝ) (sign : P→ℝ)
    (μ : ∀ (i:P),X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : ∀ (i:P),X×S→∀ d,Set (NativeMarkSource 96 d))
    (bought : NativeSignedUnitCellBook j gm e K C D₁ E sign μ L)
    (i : P) (O : Set Model) (x : Model) (liftY : Model→X) (key : X)
    (test actual : Model→S→L[ℝ] N) (met : Model→S ≃L[ℝ] StrongDual ℝ S)
    (σ : S) : Prop :=
    let shell := fun k => {z : X×S | ∃ hz : z.1∈K k,E k (⟨z.1,hz⟩,z.2)=1 ∧ C k z.1 z.2=0}
    let centers := bought.choose_spec.choose
    let labels := bought.choose_spec.choose_spec.choose
    let cell := bought.choose_spec.choose_spec.choose_spec.choose
    let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
    let ρ := prices.choose
    let rest := prices.choose_spec.2
    let δ := rest.choose
    let facts := rest.choose_spec.2
    let tubes := facts.2.2.1
    let U := tubes.choose
    let r := tubes.choose_spec.choose
    let rawY := fun y : Model => ((liftY y,σ),(test y,fderiv ℝ test y))
    ∃ (z : ↥(shell i)) (l : ↥(labels i)),z∈U i l ∧ z.val.1=key ∧
      Dist.dist (key,σ) z.val<r i ∧ ‖σ-z.val.2‖<r i ∧
      ‖test x-C i z.val.1‖<r i ∧ ‖fderiv ℝ test x-D₁ i z.val.1‖<r i ∧
      let c := cell i l
      let center := centers i l.val
      let μc := μ i l.val.val c.d
      let support := L i l.val.val c.d
      let inc := fun t : Model×NativeMarkSource 96 c.d => (rawY t.1,t.2)
      let guard := (Prod.fst ⁻¹' O) ∩ (inc ⁻¹' c.guard)
      let ξ := fun t => center.chart (1,c.angle (inc t))
      let right := fun t => c.right (inc t)
      let left := fun t => c.left (inc t)
      let hess := fun t => c.hessian (inc t)
      c.works j gm e center μc support (rawY x) ∧
      (∀ a:ℝ,0≤a → a≤r i → ∀ t∈support,r i<c.sampledStress j center.chart (rawY x) σ (sign i) a t) ∧
      IsOpen guard ∧ (x,c.sectionPoint (rawY x))∈guard ∧
      (∀ t∈guard,nativePhysicalPair j (met t.1) e (actual t.1) (fderiv ℝ actual t.1)
            (ξ t) (right t) (left t) =
          nativePhysicalPair j (met t.1) e (test t.1) (fderiv ℝ test t.1) (ξ t) (right t) (left t) ∧
        NativePhysicalSampleAt j (met t.1) e (actual t.1) (fderiv ℝ actual t.1)
          (ξ t) (right t) (left t) (hess t)) ∧
      NativeFiberSampling μc (fun t => nativePhysicalRatio j (met t.1) e (actual t.1)
        (fderiv ℝ actual t.1) (ξ t) (right t) (left t) (hess t))
        x (c.sectionPoint (rawY x)) guard support c.scale c.constant c.cutoff ∧
      ∃ W : Set Model, IsOpen W ∧ x∈W ∧ W⊆O ∧
        (∀ y∈W,c.works j gm e center μc support (rawY y)) ∧
        ContDiffOn ℝ ∞ (fun y => c.sectionPoint (rawY y)) W ∧
        (∀ y∈W,∀ a:ℝ,0<a → a≤r i →
          MapsTo (fun t => (y,c.sectionPoint (rawY y)+a • t)) support guard) ∧
        ∀ y∈W,∀ v:S,‖v-z.val.2‖<r i → ∀ a:ℝ,0≤a → a≤r i → ∀ t∈support,
          r i<c.sampledStress j center.chart (rawY y) v (sign i) a t

/-- Keep the purchased owner, angular law and body on one spatial neighborhood. -/
theorem native_signed_owner_window
    {P X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S)
    (e : Module.Basis (Fin n) ℝ Model) (K : P→Set X)
    (C : P→X→S→L[ℝ] N) (D₁ : P→X→Model→L[ℝ] S→L[ℝ] N)
    (E : ∀ i,(↥(K i))×S→ℝ) (sign : P→ℝ)
    (μ : ∀ (i:P),X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : ∀ (i:P),X×S→∀ d,Set (NativeMarkSource 96 d))
    (bought : NativeSignedUnitCellBook j gm e K C D₁ E sign μ L)
    (i : P) (O : Set Model) (op : IsOpen O) (x : Model) (hx : x∈O)
    (liftY : Model→X) (test : Model→S→L[ℝ] N) (σ : S)
    (reg : ContDiffOn ℝ ∞ (fun y : Model => (liftY y,(test y,fderiv ℝ test y))) O) :
    let shell := fun k => {z : X×S | ∃ hz : z.1∈K k,E k (⟨z.1,hz⟩,z.2)=1 ∧ C k z.1 z.2=0}
    let centers := bought.choose_spec.choose
    let labels := bought.choose_spec.choose_spec.choose
    let cell := bought.choose_spec.choose_spec.choose_spec.choose
    let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
    let facts := prices.choose_spec.2.choose_spec.2
    let tubes := facts.2.2.1
    let U := tubes.choose
    let r := tubes.choose_spec.choose
    let rawY := fun y : Model => ((liftY y,σ),(test y,fderiv ℝ test y))
    ∀ (z : ↥(shell i)) (l : ↥(labels i)),z∈U i l →
      Dist.dist (liftY x,σ) z.val<r i → ‖σ-z.val.2‖<r i →
      ‖test x-C i z.val.1‖<r i → ‖fderiv ℝ test x-D₁ i z.val.1‖<r i →
      let c := cell i l
      let center := centers i l.val
      let law := μ i l.val.val c.d
      let body := L i l.val.val c.d
      let inc := fun t : Model×NativeMarkSource 96 c.d => (rawY t.1,t.2)
      let guard := (Prod.fst ⁻¹' O) ∩ (inc ⁻¹' c.guard)
      ∃ W : Set Model,IsOpen W ∧ x∈W ∧ W⊆O ∧
        (∀ y∈W,c.works j gm e center law body (rawY y)) ∧
        ContDiffOn ℝ ∞ (fun y => c.sectionPoint (rawY y)) W ∧
        (∀ y∈W,∀ a:ℝ,0<a → a≤r i →
          MapsTo (fun t => (y,c.sectionPoint (rawY y)+a • t)) body guard) ∧
        ∀ y∈W,∀ v:S,‖v-z.val.2‖<r i → ∀ a:ℝ,0≤a → a≤r i → ∀ t∈body,
          r i<c.sampledStress j center.chart (rawY y) v (sign i) a t := by
  classical
  intro shell centers labels cell prices facts tubes U r rawY z l owner pClose vClose fClose dClose
    c center law body inc guard
  let box : Set ((X×S)×((S→L[ℝ] N)×(Model→L[ℝ] S→L[ℝ] N))) :=
    {w | Dist.dist w.1 z.val<r i ∧ ‖w.2.1-C i z.val.1‖<r i ∧ ‖w.2.2-D₁ i z.val.1‖<r i}
  have boxOp : IsOpen box := by
    exact (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      ((isOpen_lt ((continuous_fst.comp continuous_snd).sub continuous_const).norm continuous_const).inter
        (isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).norm continuous_const))
  have regRaw : ContDiffOn ℝ ∞ rawY O :=
    (reg.fst.prodMk contDiffOn_const).prodMk reg.snd
  let W := O ∩ rawY ⁻¹' box
  have sub : W⊆O := fun _ h => h.1
  have openW : IsOpen W := regRaw.continuousOn.isOpen_inter_preimage op boxOp
  have inW : x∈W := ⟨hx,pClose,fClose,dClose⟩
  have useAt := (tubes.choose_spec.choose_spec.2.2.1 i l).2.2.2
  have radius := (tubes.choose_spec.choose_spec.1 i).1
  have ownerAt (y : Model) (hy : y∈W) (v:S) (close : ‖v-z.val.2‖<r i) :=
    useAt z owner (rawY y).1 hy.2.1.le (test y) hy.2.2.1.le (fderiv ℝ test y)
      hy.2.2.2.le v close.le (sign i) (by simpa only [sub_self,abs_zero] using radius.le)
  have work (y : Model) (hy : y∈W) : c.works j gm e center law body (rawY y) :=
    (ownerAt y hy σ vClose).1
  refine ⟨W,openW,inW,sub,work,?_,?_,?_⟩
  · intro y hy
    exact ((work y hy).2.1.comp y (regRaw.contDiffAt (op.mem_nhds (sub hy)))).contDiffWithinAt
  · intro y hy a ha har t ht
    have scale := (tubes.choose_spec.choose_spec.2.2.1 i l).2.2.1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := work y hy
    exact ⟨sub hy,(fiber a ha (har.trans scale)).1 ht⟩
  · intro y hy v close
    exact (ownerAt y hy v close).2

#print axioms native_signed_owner_window

/-- Spend the same early cell on the actual current jet and retain its full fiber law. -/
theorem native_signed_unit_cell_physical_sampling
    {P X S N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (gm : S ≃L[ℝ] StrongDual ℝ S)
    (pos₀ : ∀ v:S,v≠0 → 0<gm v v) (e : Module.Basis (Fin n) ℝ Model)
    (K : P→Set X) (C : P→X→S→L[ℝ] N) (D₁ : P→X→Model→L[ℝ] S→L[ℝ] N)
    (E : ∀ i,(↥(K i))×S→ℝ) (sign : P→ℝ)
    (μ : ∀ (i:P),X×S→∀ d,Measure (NativeMarkSource 96 d))
    (L : ∀ (i:P),X×S→∀ d,Set (NativeMarkSource 96 d))
    (bought : NativeSignedUnitCellBook j gm e K C D₁ E sign μ L)
    (i : P) (O : Set Model) (op : IsOpen O) (x : Model) (hx : x∈O)
    (liftY : Model→X) (key : X) (hk : key∈K i) (atKey : liftY x=key)
    (test actual : Model→S→L[ℝ] N) (named : Model→N ≃ₗᵢ[ℝ] N)
    (reg : ContDiffOn ℝ ∞ (fun y : Model => (liftY y,(test y,fderiv ℝ test y))) O)
    (met : Model→S ≃L[ℝ] StrongDual ℝ S) (pos : ∀ y∈O,∀ v:S,v≠0 → 0<met y v v)
    (whole : ∀ y∈O,Surjective (test y) ∧
      (∀ v:S,actual y v=(named y).symm (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ actual y h v=(named y).symm (fderiv ℝ test y h v))
    (σ : S) (kernel : σ∈(test x).ker) (unit : E i (⟨key,hk⟩,σ)=1) :
    let shell := fun k => {z : X×S | ∃ hz : z.1∈K k,E k (⟨z.1,hz⟩,z.2)=1 ∧ C k z.1 z.2=0}
    let centers := bought.choose_spec.choose
    let labels := bought.choose_spec.choose_spec.choose
    let cell := bought.choose_spec.choose_spec.choose_spec.choose
    let prices := bought.choose_spec.choose_spec.choose_spec.choose_spec
    let ρ := prices.choose
    let rest := prices.choose_spec.2
    let δ := rest.choose
    let facts := rest.choose_spec.2
    let tubes := facts.2.2.1
    let U := tubes.choose
    let r := tubes.choose_spec.choose
    let rawY := fun y : Model => ((liftY y,σ),(test y,fderiv ℝ test y))
    ‖test x-C i key‖<min ρ δ → ‖fderiv ℝ test x-D₁ i key‖<ρ →
    native_signed_physical_cell_receipt j gm e K C D₁ E sign μ L bought
      i O x liftY key test actual met σ := by
  classical
  intro shell centers labels cell prices ρ rest δ facts tubes U r rawY smallF smallJ
  have spend := tubes.choose_spec.choose_spec.2.2.2
  obtain ⟨z,l,owner,zx,nearRaw,nearStress,nearF,nearJ,works,margin⟩ :=
    spend i key hk (test x) (fderiv ℝ test x) σ kernel unit smallF smallJ
  refine ⟨z,l,owner,zx,nearRaw,nearStress,nearF,nearJ,?_⟩
  intro c center μc support inc guard ξ right left hess
  have atRaw : rawY x=((key,σ),(test x,fderiv ℝ test x)) := by
    change ((liftY x,σ),(test x,fderiv ℝ test x))=_
    rw [atKey]
  have paidNow : c.works j gm e center μc support (rawY x) := by
    rw [atRaw]
    exact works
  have regRaw : ContDiffOn ℝ ∞ rawY O :=
    (reg.fst.prodMk contDiffOn_const).prodMk reg.snd
  have ownerWindow := native_signed_owner_window j gm e K C D₁ E sign μ L bought
    i O op x hx liftY test σ reg z l owner
    (show Dist.dist (liftY x,σ) z.val<r i by
      simpa only [atKey] using nearRaw) nearStress nearF nearJ
  obtain ⟨openGuard,hit,samples,fee⟩ :=
    CriticalEmbedding.Installation.TerminalSampledShape.native_purchased_cell_on_physical_jet
      j gm pos₀ e center c (facts.2.1 i l).1 μc support O op x hx rawY regRaw.continuousOn
      met pos (fun y hy => (whole y hy).1) paidNow actual (fderiv ℝ actual)
      (fun y hy => ⟨(named y).symm.toContinuousLinearEquiv,(whole y hy).2.1,(whole y hy).2.2⟩)
  refine ⟨paidNow,?_,openGuard,hit,samples,fee,ownerWindow⟩
  intro a ha hr t ht
  rw [atRaw]
  exact margin a ha hr t ht

#print axioms native_signed_unit_cell_physical_sampling

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
