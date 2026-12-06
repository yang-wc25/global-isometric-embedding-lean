# N01.C2 在真实二列换帧下的常数

**同一全片可沿用 α/(1+U)³。** 记 b=Im T₀₁，d=Re det T>0，u=2b/√d，并令 R(v)=spectralRatio v 4。B06 的平方公式给 R(u)=spectralRatio b d。写 β(v)=(v+√(v²+4))/2，则 R=β² 且 β(v)β(−v)=1，故 R(−v)=R(v)⁻¹。E 的冻结头对两张实际表同时右乘同一个实 A，给 b̃=δb、d̃=δ²d，其中 δ=det A≠0。因此 √d̃=|δ|√d，ũ=(δ/|δ|)u。[B06 谱比，第 23–28、76–93 行，blob 3b50d716d522684150ce03b75f94220609168e6b](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/5dbe31fd/CriticalEmbedding/NewBatch06/SpectralRatio.lean#L76) · [E 规格，第 7–18 行，blob 388dce8f6364c4873dbf15b9006107ccc42ccac0](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/0982920bc3d4c1da4d26384507e78ffe2558767b/CriticalEmbedding/ThirdBatch08/Specifications/OrientedPhysicalGram.lean.txt#L7)

在每个 (y,t) 上，须先识别两张真实表沿 t 的**环境邻域**满足该换帧恒等式。若 δ 在 t 连续且 δ(t)≠0，其符号在某邻域恒定为 s∈{−1,+1}。于是 ũ(y,·) 与 s·u(y,·) 有同一 germ；两者范数给 |ũ|=|u|、|∂ₜũ|=|∂ₜu|。只用局部符号恒定，不用对 A 求导，也不必所有横截 y 采用同一符号。当 |u|≤U、|∂ₜu|≥α>0 在每个完整闭片成立，C2 的 R′(v)≥(1+U)⁻³ 同时覆盖 v=u 和 −u。两种定向下最终谱比导数都至少有同一绝对值地板；反向时最终谱比导数的绝对值实际上还乘 R(u)⁻²，二者通常不相等。[N01.C2 登记全文及实际无体头，blob ce6bdb92464868decf6198dd75ea8912c8731953](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464546208) · [Mathlib 同 germ 导数，第 611、639 行](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L639)

仅在中心点换帧不能识别导数。即使每个点的 det 都非零，仅有逐点换帧也不能保证符号恒定：取 u(t)=t，δ(t) 在 t<0 为 −1、在 t≥0 为 +1，则 ũ(t)=|t|，其在 0 的环境导数不存在；Lean 的总化 deriv 在此为 0。端点仅有 Icc 内相等或限制律几乎处处相等，亦不能充作环境导数相等。若已独立构造全闭片上有地板的可测模型，限制律几乎处处相等仍可用来转移其推前测度。

C2 的匿名头只结算同一限制乘积律的推前，并要求输入在整个乘积上可测；各 t 纤维的局部符号性质本身不证明联合可测。#8 仍须给正开口实际波的同一列 germ、d>0、全片地板和真实联合取样律支配。随后可对最终谱比直接估算条件 A 的坏事件。若该律的支撑已有 |ũ|≤U，则最终谱比在 [R(−U),R(U)] 内，ε≤R(−U) 可供同一对有符号谱根的 C/J1 保护条件。整个对接不需把一帧中已抽中的 Diophantine 好点传给倒数帧。此票仅核数学复用和登记的规格。
