import CriticalEmbedding.Endpoint.NativeKernelMaterial

/-!
# Joint materials in the actual whitened observation coordinates

Both real coordinate maps below are the literal positive matrix root
and its inverse. They are total functions, so the physical coframe proofs
do not enter material differentiation. On the positive symmetric domain
they agree with the coframe used in the original physical wave.

An open product window is chosen around the moving whitened center.
The original source, connection and direction arrays are pulled back
there as jointly smooth functions. The same early image section then
appears in their normalized recursion and in the physical coefficient
list, including at zero normalization width.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix MvPolynomial Manifold Bundle
open scoped ContDiff Topology BigOperators Classical ComplexOrder MatrixOrder ComplexConjugate
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 GlobalEmbedding.Paper CriticalEmbedding.Convergence

variable {n : ℕ}
local notation "I₀" => Fin n
local notation "X₀" => E n
local notation "MatR" => Matrix I₀ I₀ ℝ
local notation "MatC" => Matrix I₀ I₀ ℂ

/-- Coordinates of the actual real positive root, without proof fields. -/
def nativeForwardPoint (H : MatC) (x : X₀) : X₀ :=
  (EuclideanSpace.equiv I₀ ℝ).symm (nativeRoot H *ᵥ WithLp.ofLp x)

def nativeBackPoint (H : MatC) (x : X₀) : X₀ :=
  (EuclideanSpace.equiv I₀ ℝ).symm (nativeBack H *ᵥ WithLp.ofLp x)

theorem nativeForwardPoint_same (H : MatC) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (x : X₀) :
    nativeForwardPoint H x=physicalCoframe H hs hp x := by
  apply (EuclideanSpace.equiv I₀ ℝ).injective
  change nativeRoot H *ᵥ WithLp.ofLp x=WithLp.ofLp (physicalCoframe H hs hp x)
  exact (physicalCoframe_apply H hs hp x).symm

theorem nativeBackPoint_same (H : MatC) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (x : X₀) :
    nativeBackPoint H x=(physicalCoframe H hs hp).symm x := by
  apply (EuclideanSpace.equiv I₀ ℝ).injective
  change nativeBack H *ᵥ WithLp.ofLp x=WithLp.ofLp ((physicalCoframe H hs hp).symm x)
  exact (physicalCoframe_back H hs hp x).symm

theorem nativeBackPoint_forward (H : MatC) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (x : X₀) :
    nativeBackPoint H (nativeForwardPoint H x)=x := by
  rw [nativeBackPoint_same H hs hp,nativeForwardPoint_same H hs hp]
  exact (physicalCoframe H hs hp).symm_apply_apply x

theorem nativeForwardPoint_back (H : MatC) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (x : X₀) :
    nativeForwardPoint H (nativeBackPoint H x)=x := by
  rw [nativeForwardPoint_same H hs hp,nativeBackPoint_same H hs hp]
  exact (physicalCoframe H hs hp).apply_symm_apply x

section SmoothCoordinates
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem matrixPoint_smoothOn (Ω : Set Z) (A : Z → MatR) (x : Z → X₀)
    (hA : ∀ i j,ContDiffOn ℝ ∞ (fun p => A p i j) Ω) (hx : ContDiffOn ℝ ∞ x Ω) :
    ContDiffOn ℝ ∞ (fun p => (EuclideanSpace.equiv I₀ ℝ).symm (A p *ᵥ WithLp.ofLp (x p))) Ω := by
  have coord (j : I₀) : ContDiffOn ℝ ∞ (fun p => x p j) Ω :=
    ((ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv I₀ ℝ).toContinuousLinearMap).contDiff.comp_contDiffOn hx
  have whole : ContDiffOn ℝ ∞ (fun p => A p *ᵥ WithLp.ofLp (x p)) Ω :=
    contDiffOn_pi.mpr fun i => ContDiffOn.sum (s := Finset.univ) fun j _ => (hA i j).mul (coord j)
  exact (EuclideanSpace.equiv I₀ ℝ).symm.contDiff.comp_contDiffOn whole

/-- The material derivatives of the coframe and the point being acted
on are both retained. No eigenbasis or frozen root appears. -/
theorem nativeCoordinatePoint_smoothOn (Ω : Set Z) (H : Z → MatC) (x : Z → X₀)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (hx : ContDiffOn ℝ ∞ x Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef) :
    ContDiffOn ℝ ∞ (fun p => nativeForwardPoint (H p) (x p)) Ω ∧
      ContDiffOn ℝ ∞ (fun p => nativeBackPoint (H p) (x p)) Ω := by
  have roots := nativeRoot_material_entries H Ω hH symm pos
  exact ⟨matrixPoint_smoothOn Ω _ x roots.1 hx,matrixPoint_smoothOn Ω _ x roots.2 hx⟩

theorem nativeCoordinatePoint_joint (Ω : Set Z) (H : Z → MatC)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef) :
    ContDiffOn ℝ ∞ (fun p : Z × X₀ => nativeForwardPoint (H p.1) p.2) (Ω ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun p : Z × X₀ => nativeBackPoint (H p.1) p.2) (Ω ×ˢ univ) :=
  nativeCoordinatePoint_smoothOn (Ω ×ˢ univ) (fun p => H p.1) Prod.snd
    (fun i j => (hH i j).comp contDiffOn_fst (fun p hp => hp.1)) contDiffOn_snd
    (fun p hp => symm p.1 hp.1) (fun p hp => pos p.1 hp.1)

private theorem continuous_product_window {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    (Ω : Set P) (opΩ : IsOpen Ω) (O : Set Y) (opO : IsOpen O)
    (f : P → Y) (g : P × Y → Y) (hf : ContinuousOn f Ω)
    (hg : ContinuousOn g (Ω ×ˢ (univ : Set Y)))
    (p₀ : P) (h₀ : p₀ ∈ Ω) (hgf : g (p₀, f p₀) ∈ O) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ p₀ ∈ U ∧ U ⊆ Ω ∧ MapsTo f U V ∧
      ∀ p ∈ U, ∀ y ∈ V, g (p,y) ∈ O := by
  let T : Set (P × Y) := (Ω ×ˢ univ) ∩ g ⁻¹' O
  have ot : IsOpen T := hg.isOpen_inter_preimage (opΩ.prod isOpen_univ) opO
  have hit : (p₀, f p₀) ∈ T := ⟨⟨h₀, mem_univ _⟩, hgf⟩
  obtain ⟨A,V,oa,ov,ha,hv,sub⟩ := isOpen_prod_iff.mp ot p₀ (f p₀) hit
  have aΩ : A ⊆ Ω := by
    intro p hp
    exact (@sub (p,f p₀) ⟨hp,hv⟩).1.1
  have ou : IsOpen (A ∩ f ⁻¹' V) := (hf.mono aΩ).isOpen_inter_preimage oa ov
  refine ⟨A ∩ f ⁻¹' V, V, ou, ov, ⟨ha,hv⟩, ?_, ?_, ?_⟩
  · intro p hp
    exact aΩ hp.1
  · intro p hp
    exact hp.2
  · intro p hp y hy
    exact (@sub (p,y) ⟨hp.1,hy⟩).2

set_option maxHeartbeats 800000 in
/-- A genuine product observation window works for every nearby
material point and contains all their moving whitened centers. The
window is selected before any numerical derivative or transport order. -/
theorem exists_native_whitened_window (Ω : Set Z) (opΩ : IsOpen Ω) (O : Set X₀) (opO : IsOpen O)
    (H : Z → MatC) (center : Z → X₀)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (hc : ContDiffOn ℝ ∞ center Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (p₀ : Z) (here : p₀∈Ω) (source : center p₀∈O) :
    ∃ U V,IsOpen U ∧ IsOpen V ∧ p₀∈U ∧ U⊆Ω ∧
      MapsTo (fun p => nativeForwardPoint (H p) (center p)) U V ∧
      ∀ p∈U,∀ y∈V,nativeBackPoint (H p) y∈O := by
  refine continuous_product_window Ω opΩ O opO
    (fun p => nativeForwardPoint (H p) (center p))
    (fun q : Z × X₀ => nativeBackPoint (H q.1) q.2)
    (nativeCoordinatePoint_smoothOn Ω H center hH hc symm pos).1.continuousOn
    (nativeCoordinatePoint_joint Ω H hH symm pos).2.continuousOn p₀ here ?_
  exact (congrArg (fun x : X₀ => x ∈ O)
    (nativeBackPoint_forward (H p₀) (symm p₀ here) (pos p₀ here) (center p₀))).mpr source

end SmoothCoordinates

section Arrays
variable {κ ν : Type*} [Fintype κ] [Fintype ν]

def nativeSource (H : MatC) (q : X₀ → Matrix κ ν ℂ) (y : X₀) : Matrix κ ν ℂ :=
  q (nativeBackPoint H y)

def nativeDirections (H : MatC) (q : I₀ → X₀ → Matrix κ ν ℂ) (i : I₀) (y : X₀) : Matrix κ ν ℂ :=
  directionChange (nativeRoot H) (fun l => q l (nativeBackPoint H y)) i

theorem nativeSource_same (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (q : X₀ → Matrix κ ν ℂ) : nativeSource H q=sourceCoordinates (physicalCoframe H hs hp) q := by
  funext y
  change q (nativeBackPoint H y)=q ((physicalCoframe H hs hp).symm y)
  rw [nativeBackPoint_same H hs hp]

theorem nativeDirections_same (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (q : I₀ → X₀ → Matrix κ ν ℂ) :
    nativeDirections H q=directionCoordinates (physicalCoframe H hs hp) (nativeRoot H) q := by
  funext i y
  change directionChange (nativeRoot H) (fun l => q l (nativeBackPoint H y)) i=
    directionChange (nativeRoot H) (fun l => q l ((physicalCoframe H hs hp).symm y)) i
  rw [nativeBackPoint_same H hs hp]

theorem nativeSource_at_center (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (q : X₀ → Matrix κ ν ℂ) (center : X₀) :
    nativeSource H q (nativeForwardPoint H center)=q center := by
  change q (nativeBackPoint H (nativeForwardPoint H center))=q center
  rw [nativeBackPoint_forward H hs hp]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Pullback of the original observation array, jointly in the entire
material parameter and observation point, on an actually valid window. -/
theorem nativeSource_joint (Ω : Set Z) (O V : Set X₀) (H : Z → MatC)
    (q : Z → X₀ → Matrix κ ν ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sq : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => q p.1 p.2 a i) (Ω ×ˢ O))
    (inside : ∀ p∈Ω,∀ y∈V,nativeBackPoint (H p) y∈O) (a : κ) (i : ν) :
    ContDiffOn ℝ ∞ (fun p : Z × X₀ => nativeSource (H p.1) (q p.1) p.2 a i) (Ω ×ˢ V) := by
  have back := (nativeCoordinatePoint_joint Ω H hH symm pos).2.mono
    (fun (p : Z × X₀) (hp : p ∈ Ω ×ˢ V) => ⟨hp.1,mem_univ _⟩)
  exact (sq a i).comp (contDiffOn_fst.prodMk back) (fun p hp => ⟨hp.1,inside p.1 hp.1 p.2 hp.2⟩)

theorem nativeDirections_joint (Ω : Set Z) (O V : Set X₀) (H : Z → MatC)
    (q : Z → I₀ → X₀ → Matrix κ ν ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sq : ∀ l a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => q p.1 l p.2 a i) (Ω ×ˢ O))
    (inside : ∀ p∈Ω,∀ y∈V,nativeBackPoint (H p) y∈O) (l : I₀) (a : κ) (i : ν) :
    ContDiffOn ℝ ∞ (fun p : Z × X₀ => nativeDirections (H p.1) (q p.1) l p.2 a i) (Ω ×ˢ V) := by
  have root := (nativeRoot_material_entries H Ω hH symm pos).1
  exact ContDiffOn.sum (s := Finset.univ) fun t _ =>
    (Complex.ofRealCLM.contDiff.comp_contDiffOn ((root l t).comp contDiffOn_fst (fun (p : Z × X₀) (hp : p ∈ Ω ×ˢ V) => hp.1))).mul
      (nativeSource_joint Ω O V H (fun p => q p t) hH symm pos (sq t) inside a i)

end Arrays

section ProjectedMaterials
variable {κ ν Z : Type*} [Fintype κ] [Fintype ν] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The forward pair is computed from the same directions, left rows
and complex right null vector as in the original interpolation. -/
def nativeProjectedColumn (H : MatC) (center : X₀) (dir : I₀ → X₀ → Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) : Matrix I₀ (Fin 2) ℂ :=
  realMatrixC (nativeRoot H)*(L*symbolColumns (fun i => dir i center) B).transpose

theorem nativeProjectedColumn_smoothOn (Ω : Set Z) (O : Set X₀) (H : Z → MatC)
    (center : Z → X₀) (dir : Z → I₀ → X₀ → Matrix κ ν ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (hc : ContDiffOn ℝ ∞ center Ω)
    (inside : MapsTo center Ω O)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sd : ∀ l a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => dir p.1 l p.2 a i) (Ω ×ˢ O))
    (hL : ∀ a i,ContDiffOn ℝ ∞ (fun p => L p a i) Ω)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun p => B p i) Ω) (i : I₀) (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun p => nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p) i a) Ω := by
  have root := (nativeRoot_material_entries H Ω hH symm pos).1
  have directions (l t j) : ContDiffOn ℝ ∞ (fun p => dir p l (center p) t j) Ω :=
    (sd l t j).comp (contDiffOn_id.prodMk hc) (fun p hp => ⟨hp,inside hp⟩)
  exact ContDiffOn.sum (s := Finset.univ) fun l _ =>
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (root i l)).mul
      (ContDiffOn.sum (s := Finset.univ) fun t _ => (hL a t).mul
        (ContDiffOn.sum (s := Finset.univ) fun j _ => (directions l t j).mul (hB j)))

theorem nativeRightColumn_smoothOn (Ω : Set Z) (b : Z → Fin 2 → StrongDual ℝ X₀)
    (hb : ∀ a,ContDiffOn ℝ ∞ (fun p => b p a) Ω) (i : I₀) :
    ContDiffOn ℝ ∞ (fun p => nativeRightColumn (b p) i) Ω :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn ((hb 0).clm_apply contDiffOn_const)).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn ((hb 1).clm_apply contDiffOn_const)).mul contDiffOn_const)

end ProjectedMaterials

section SameRecursion
variable {κ ν Z : Type*} [Fintype κ] [Fintype ν] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "ColN" => ν → MvPolynomial I₀ ℂ

/-- Literal material functions for the whitened operator. The image
section is still a section of the original, unwhitened carrier. -/
def nativeWhitenedOperator (H : MatC) (center : X₀) (car conn : X₀ → Matrix κ ν ℂ)
    (dir : I₀ → X₀ → Matrix κ ν ℂ) (b : ℂ) : ℕ → ColN → (κ → MvPolynomial I₀ ℂ) :=
  nativeMaterialOperator 1 (whitenedHessian H) (nativeForwardPoint H center)
    (nativeSource H car) (nativeSource H conn) (nativeDirections H dir) b

/-- One fixed positive point gives exactly the existing physical list,
with the same explicit R. This equality does not require a nonzero
normalization width and cannot replace R by a separately chosen section. -/
theorem native_whitened_same_physical_list (H : Z → MatC) (center : Z → X₀)
    (car conn : Z → X₀ → Matrix κ ν ℂ) (dir : Z → I₀ → X₀ → Matrix κ ν ℂ)
    (R : Z → Matrix ν κ ℂ) (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ)
    (b : Z → ℂ) (s : ℕ) (p : Z) (hs : (H p).transpose=H p)
    (hp : (phaseImaginaryWeight (H p)).PosDef) :
    let Q := fun z => nativeWhitenedOperator (H z) (center z) (car z) (conn z) (dir z) (b z)
    let U := fun z => nativeProjectedColumn (H z) (center z) (dir z) (L z) (B z)
    let W := physicalCoframe (H p) hs hp
    let P := stressOperators 1 (whitenedHessian (H p)) (W (center p))
      (sourceCoordinates W (car p)) (sourceCoordinates W (conn p))
      (directionCoordinates W (nativeRoot (H p)) (dir p))
    (materialCoefficients Q R L B 1 U b s).map (fun f => f p)=
      normalizeHistory (b p) (transportCoefficients P (Complex.I • car p (center p))
        (L p) (B p) 1 (U p) s (R p)) := by
  intro Q U W P
  have same := materialCoefficients_same_physical_wave 1 (fun z => whitenedHessian (H z))
    (fun z => nativeForwardPoint (H z) (center z)) (fun z => nativeSource (H z) (car z))
    (fun z => nativeSource (H z) (conn z)) (fun z => nativeDirections (H z) (dir z))
    R L B U b s p
  change (materialCoefficients Q R L B 1 U b s).map (fun f => f p)=_ at same
  rw [nativeSource_at_center (H p) hs hp (car p) (center p),
    nativeForwardPoint_same (H p) hs hp,nativeSource_same (H p) hs hp (car p),
    nativeSource_same (H p) hs hp (conn p),nativeDirections_same (H p) hs hp (dir p)] at same
  exact same

/-- The real source families, their original open physical domain,
and the actual root produce smooth normalized transport coefficients.
In particular no smoothness of an abstract operator action, image
inverse, projected pair, or globally extended matrix is an input. -/
theorem native_whitened_material_smooth {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Ω : Set Z) (opΩ : IsOpen Ω) (O V : Set X₀) (opV : IsOpen V)
    (s : ℕ) (H : Z → MatC) (center : Z → X₀)
    (car conn : Z → X₀ → Matrix κ ν ℂ) (dir : Z → I₀ → X₀ → Matrix κ ν ℂ)
    (probe : Matrix τ κ ℂ) (cols : Matrix ν τ ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (b : Z → ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (hc : ContDiffOn ℝ ∞ center Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (centered : MapsTo (fun p => nativeForwardPoint (H p) (center p)) Ω V)
    (inside : ∀ p∈Ω,∀ y∈V,nativeBackPoint (H p) y∈O)
    (sc : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => car p.1 p.2 a i) (Ω ×ˢ O))
    (sg : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => conn p.1 p.2 a i) (Ω ×ˢ O))
    (sd : ∀ l a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => dir p.1 l p.2 a i) (Ω ×ˢ O))
    (hL : ∀ a i,ContDiffOn ℝ ∞ (fun p => L p a i) Ω)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun p => B p i) Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (unit : ∀ p∈Ω,(probe*(Complex.I • car p (center p))*cols).det≠0)
    (positive : ∀ p∈Ω,(twoColumnGram (nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p))).PosDef)
    (reserve : ∀ p∈Ω,∀ u≤3*s+n,∀ v≤3*s+n,
      let U := nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p)
      ((u:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
        ((v:ℝ)+1)*spectralMinus (gramCross U) (gramDet U)≠0) :
    let Q := fun p => nativeWhitenedOperator (H p) (center p) (car p) (conn p) (dir p) (b p)
    let R := fun p => pivotComplement probe cols (Complex.I • car p (center p))
    let U := fun p => nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p)
    ∀ j≤s,∀ f∈materialCoefficients Q R L B 1 U b j,SmoothColumnOn Ω f := by
  intro Q R U
  have original : MapsTo center Ω O := by
    intro p hp
    have h := inside p hp _ (centered hp)
    rwa [nativeBackPoint_forward (H p) (symm p hp) (pos p hp)] at h
  have hR : ∀ i a,ContDiffOn ℝ ∞ (fun p => R p i a) Ω :=
    pivotComplement_smooth probe cols (fun a i => contDiffOn_const.mul
      ((sc a i).comp (contDiffOn_id.prodMk hc) (fun p hp => ⟨hp,original hp⟩))) unit
  have hU (i a) := nativeProjectedColumn_smoothOn Ω O H center dir L B hH hc original symm pos sd hL hB i a
  have hQ (j : ℕ) (f : Z → ColN) (hf : SmoothColumnOn Ω f) :
      SmoothColumnOn Ω (fun p => Q p j (f p)) := by
    apply nativeMaterialOperator_smoothOn Ω V opΩ opV 1 (fun p => whitenedHessian (H p))
      (fun p => nativeForwardPoint (H p) (center p)) (fun p => nativeSource (H p) (car p))
      (fun p => nativeSource (H p) (conn p)) (fun p => nativeDirections (H p) (dir p)) b
      (whitenedHessian_material_entries H Ω hH symm pos)
      (nativeCoordinatePoint_smoothOn Ω H center hH hc symm pos).1 centered
      (nativeSource_joint Ω O V H car hH symm pos sc inside)
      (nativeSource_joint Ω O V H conn hH symm pos sg inside)
      (nativeDirections_joint Ω O V H dir hH symm pos sd inside) hb j f hf
  exact materialCoefficients_smooth s Q R L B 1 zero_lt_one U b
    (fun j _ _ f hf => hQ j f hf) hR hL hB hU hb positive (by simpa only [Fintype.card_fin] using reserve)

end SameRecursion

section NativeProjectedPair
variable {k : ℕ} {S M κ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype κ] [DecidableEq κ]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable («D» : NormalMeanChart S k F e σ) {z₀ : E n}
variable (c : KernelAtlasChart «D».row («D».row z₀).ker z₀) (basis : Module.Basis κ ℝ («D».row z₀).ker)
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ

/-- The projected pair of the varying graph frame is the pair already
paid by the actual native sample. Positivity and the two spectral scalars
therefore come from that sample, not from separate material assumptions. -/
theorem nativeGraph_projected_pair (sub : c.domain⊆«D».domain) (z : X₀) (hz : z∈c.domain)
    (ξ : StrongDual ℝ X₀) (b : Fin 2 → StrongDual ℝ X₀) (l : Fin 2 → S) (H : MatC)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z) (e₀).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l H) :
    let rows := nativeGraphRows «D» c basis z
    let L : Matrix (Fin 2) κ ℂ := fun i a => (nativeGraphLeft «D» c basis l i a:ℂ)
    let dir := fun i => physicalKernelSymbol «D».stress rows (InnerProductSpace.toDual ℝ X₀ (e₀ i))
    let pair := nativePhysicalPair «D».stress («D».metric z) (e₀).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l
    let U := nativeProjectedColumn H z dir L (nativeRightColumn b)
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
    U=realMatrixC (nativeRoot H)*pair.1 ∧ (twoColumnGram U).PosDef ∧
      gramCross U=gramCross Z ∧ gramDet U=gramDet Z := by
  intro rows L dir pair U Z
  let β := nativeGraphFrame «D» c basis z hz
  have hD := sub hz
  have rowEq : rows=materialKernelRows «D» z β := nativeGraphRows_same «D» c basis z hz
  have leftEq : L=fun i a => (actualLeftCoordinates («D».row z) β l (fun i => (sample.2.1 i).1) i a:ℂ) := by
    ext i a
    exact congrArg Complex.ofReal (congrFun (congrFun
      (nativeGraphLeft_same «D» c basis z hz l (fun i => (sample.2.1 i).1)) i) a)
  have ⟨base,sm,within⟩ := materialKernelRows_spec «D» z hD β
  have table := (native_physical_symbol_tables «D».stress («D».metric z) («D».positive z hD) «D».row z
    («D».onto z hD) ((«D».rowSmooth.contDiffAt («D».openDomain.mem_nhds hD)).differentiableAt (by simp)) β
    (materialKernelRows «D» z β) base
    (fun a => ((sm a).contDiffAt («D».openDomain.mem_nhds hD)).differentiableAt (by simp)) within
    ξ b l sample.1 (fun i => (sample.2.1 i).1)).1
  have same : U=realMatrixC (nativeRoot H)*pair.1 := by
    change realMatrixC (nativeRoot H)*(L*symbolColumns (fun i => dir i z) (nativeRightColumn b)).transpose=_
    rw [leftEq]
    dsimp only [dir]
    rw [rowEq,table]
  have hs : H.transpose=H := sample.2.2.1
  have hp : (phaseImaginaryWeight H).PosDef := sample.2.2.2.2.1
  refine ⟨same,?_,?_,?_⟩
  · rw [same,nativeRoot_gram H hs hp,sqrtWeightedColumns_gram_eq_phaseRowGram H _ _ hs sample.2.2.2.1 hp.posSemidef]
    exact sample.2.2.2.2.2.2.1
  · rw [same]
    exact (nativeRoot_spectrum H hs hp pair.1).1
  · rw [same]
    exact (nativeRoot_spectrum H hs hp pair.1).2.1

end NativeProjectedPair

section EarlyRecursionWindow
variable {κ ν τ Z : Type*} [Fintype κ] [Fintype ν] [Fintype τ] [DecidableEq τ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Select the physical observation window once. Every subsequent
finite order and smooth normalization width uses that same window,
the same original image pivot and the same projected material pair. -/
theorem exists_native_whitened_recursion_window (Ω : Set Z) (opΩ : IsOpen Ω) (O : Set X₀) (opO : IsOpen O)
    (H : Z → MatC) (center : Z → X₀)
    (car conn : Z → X₀ → Matrix κ ν ℂ) (dir : Z → I₀ → X₀ → Matrix κ ν ℂ)
    (probe : Matrix τ κ ℂ) (cols : Matrix ν τ ℂ) (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (hc : ContDiffOn ℝ ∞ center Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sc : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => car p.1 p.2 a i) (Ω ×ˢ O))
    (sg : ∀ a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => conn p.1 p.2 a i) (Ω ×ˢ O))
    (sd : ∀ l a i,ContDiffOn ℝ ∞ (fun p : Z × X₀ => dir p.1 l p.2 a i) (Ω ×ˢ O))
    (hL : ∀ a i,ContDiffOn ℝ ∞ (fun p => L p a i) Ω)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun p => B p i) Ω)
    (unit : ∀ p∈Ω,(probe*(Complex.I • car p (center p))*cols).det≠0)
    (positive : ∀ p∈Ω,(twoColumnGram (nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p))).PosDef)
    (p₀ : Z) (here : p₀∈Ω) (source : center p₀∈O) :
    ∃ U V,IsOpen U ∧ IsOpen V ∧ p₀∈U ∧ U⊆Ω ∧
      MapsTo (fun p => nativeForwardPoint (H p) (center p)) U V ∧
      (∀ p∈U,∀ y∈V,nativeBackPoint (H p) y∈O) ∧
      ∀ s : ℕ,∀ b : Z → ℂ,ContDiffOn ℝ ∞ b U →
        (∀ p∈U,∀ u≤3*s+n,∀ v≤3*s+n,
          let C := nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p)
          ((u:ℝ)+1)*spectralPlus (gramCross C) (gramDet C)+
            ((v:ℝ)+1)*spectralMinus (gramCross C) (gramDet C)≠0) →
        let Q := fun p => nativeWhitenedOperator (H p) (center p) (car p) (conn p) (dir p) (b p)
        let R := fun p => pivotComplement probe cols (Complex.I • car p (center p))
        let C := fun p => nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p)
        ∀ j≤s,∀ f∈materialCoefficients Q R L B 1 C b j,SmoothColumnOn U f := by
  obtain ⟨U,V,ou,ov,hit,sub,centers,observations⟩ := exists_native_whitened_window Ω opΩ O opO H center hH hc symm pos p₀ here source
  refine ⟨U,V,ou,ov,hit,sub,centers,observations,?_⟩
  intro s b hb reserve
  exact native_whitened_material_smooth U ou O V ov s H center car conn dir probe cols L B b
    (fun i j => (hH i j).mono sub) (hc.mono sub)
    (fun p hp => symm p (sub hp)) (fun p hp => pos p (sub hp)) centers observations
    (fun a i => (sc a i).mono (fun p hp => ⟨sub hp.1,hp.2⟩))
    (fun a i => (sg a i).mono (fun p hp => ⟨sub hp.1,hp.2⟩))
    (fun l a i => (sd l a i).mono (fun p hp => ⟨sub hp.1,hp.2⟩))
    (fun a i => (hL a i).mono sub) (fun i => (hB i).mono sub) hb
    (fun p hp => unit p (sub hp)) (fun p hp => positive p (sub hp)) reserve

end EarlyRecursionWindow

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end
