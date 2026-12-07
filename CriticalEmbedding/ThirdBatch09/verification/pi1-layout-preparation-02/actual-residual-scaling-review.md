# Existing APIs that fix the two-slot coefficient scale

This is a source-level deduction for existing TB09.PI1 and B09 interfaces. It adds no declaration, claim, compiled result or successful native receipt.

Let x be in the fixed maximal chart source, e(x)=c+s y, s>0, and μ≠0. Write D=mvfderiv e x for the forward chart derivative and L=s⁻¹D. Fix the same map F and the same ordered material columns U_i(y). Set B_i(Q)=⟨U_i(y),II_x(Q)⟩ and let S_i be the μ-normalized row of the installed native map. NativeShapeTransform and the actual PI1 v2 proof give
B_i(v⊙w)=sμ S_i(Lv,Lw),
S_i(Dv,Dw)=(s/μ) B_i(v⊙w).

Write A=normalRowEntryMap and c=inImageNormalCoefficient. Under the existing injectivity and image hypotheses, B09 proves 2 normalRowSynthesis(c)=W as complete bilinear maps. Thus, for N=Σ_i c_i U_i(y),
⟨N,II_x(v⊙w)⟩=(sμ/2) W(y)(Lv,Lw)
                  =(μ/(2s)) W(y)(Dv,Dw).
These equalities concern the complete tensor and all pairs v,w. A selected finite set of readings is insufficient unless the existing faithful bilinearEntries interface supplies the full tensor equality.

For an actual coordinate factorization, W(y)(Lv,Lw)=Σ_i z_i B_i(v⊙w) gives A(2c)=A(sμ z). Injectivity gives c=(sμ/2)z. For the same material rows B_ph=B/μ, the conditional equation W(y)(Lv,Lw)=2β_L(B_ph(v⊙w)) gives c=sβ_L. The conditional equation W(y)(Dv,Dw)=2β_D(B_ph(v⊙w)) gives c=β_D/s. These are alternative coordinate descriptions. If both describe the same W with injective A, then β_D=s²β_L; they are not two equalities with an unchanged covector unless those stronger premises happen to hold.

The existing NativeResidual API resolves the slot choice for its actual native residual. Its local variable named D is the inverse chart derivative; call it J here to distinguish it from the forward D above. The source statements fderiv_nativePosition, native_inducedMetric_apply and native_originalResidual_apply evaluate both metric arguments along J, with no extra s in the first derivative. The residual identity is W_native(a,b)=R_phys(Ja,Jb). Combining the true chart inverse derivative with J(Dv)=v gives W_native(Dv,Dw)=R_phys(v,w). Hence a component that has actually been factored as R_phys(v,w)=2β_D(B_ph(v⊙w)), using those same columns and slots, falls under c=β_D/s. This does not prove that the original metric residual lies in the row image, that a particular projection has that factorization, or that distinct projection metrics agree off the image.

The existing strengthened-frame bridge also records the required coordinate transport. For U_i=frame(strength(e_i)), normalizedNormalShapeRow_frame_apply reads the row as (strength.adjoint(frame.adjoint(H)))_i/μ. normalizedNormalShapeRow_selfAdjoint_frame_apply removes the strength adjoint only under the explicit equality strength.adjoint=strength. A given U must first be identified with those columns. An arbitrary ambient normal vector is not determined merely by its pairings with II unless a genuine span or surjectivity condition has been supplied; the explicitly synthesized N above needs no such extra identification.

Root read the complete five source files at fixed target commit 2ca603ab9d1cd65b0b87389a1f0700065d2da32a:
- CriticalEmbedding/Installation/NativeResidual.lean: 5211 B; Git 780e21b19e9b278da7e7bb15555e6c6503db21dd.
- CriticalEmbedding/Installation/NativeShapeTransform.lean: 8047 B; Git e0e82b29972b2467250b7a925808c89d2b90d0ef.
- CriticalEmbedding/NewBatch09/Normal/InImageNormalStrain.lean: 4754 B; Git 271f2e18c8e814031977974148f304e672980786.
- CriticalEmbedding/NewBatch09/Normal/ShapeRowSynthesis.lean: 3563 B; Git 038a4c1c4586eaa20541bb61622fd69db74e9a28.
- CriticalEmbedding/NewBatch09/Normal/StrengthenedFrameShape.lean: 2155 B; Git 8363174b676ae1dd4ec028fcedb2008c77f0fb02.

The original smoothness, open-domain, normality and injectivity hypotheses of the eventual strain theorem remain in force. No connectedness or orientation assumption is introduced by this calculation. Theorem 1 and the concrete mixed/mean/pure forcing identifications remain open. Python/Lean execution and current filesystem checks are all zero in this offline review.
