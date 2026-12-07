# C4 原始谱比不必全域连续的计算

在实参数 e 上取两行两列的复矩阵
`X=I₂，A(e)=((1,i),(-i,1+e))，F(e)=iA(e)`，其中括号依次表示矩阵的两行。X、F 的每个条目都连续。项目固定提交 `29351dba8920dc806f96f2702897a6ad2dbf48f9` 的 `CriticalEmbedding/NewBatch06/PhysicalGram.lean:18–19` 给 T=phaseRowGram(X,F)=(2i)⁻¹(XᴴF−FᴴX)。

A(e) 的对角线实，且 A₁₀=conj(A₀₁)，故 Aᴴ=A。因 Xᴴ=X=I₂，有 XᴴF=iA，FᴴX=conj(i)Aᴴ=−iA。于是 T=(2i)⁻¹(2iA)=A。读数逐项为 b=Im(T₀₁)=Im(i)=1，d=Re(det T)=Re(1·(1+e)−i·(−i))=e。

同项目 `CriticalEmbedding/NewBatch06/SpectralRatio.lean:23–30,76–77` 定义两支 spectralPlus=2(b+√(b²+d))、spectralMinus=2(b−√(b²+d))，并用前者除以后者的绝对值。d>0 时两支分别为正和负。当 e=0 时两根是 4 和 0，Lean 的实数总除法给 raw(0)=4/0=0。对于 e>0，令 s=√(1+e)>1，则
`raw(e)=2(1+s)/|2(1−s)|=(1+s)/(s−1)=(1+s)²/e`，
最后一步来自 (s−1)(s+1)=e。故 e·raw(e)=(1+√(1+e))²→4，且 raw(e)≥4/e→+∞。这样从正侧便已否定在 e=0 的连续性。

这个族用来检验全域可测代表所用的运算。X=I₂ 使 HX=F 强迫 H=F，而 F 的非对角元依次为 −1 和 1。因此 F 不是转置对称；若这类样本获得正的限制源测度，就不满足 C4 的几乎处处相位前提。该计算解释 C4 为什么直接证明 raw 可测，不构成 C4 条件结论或论文的反例。本票仅为固定定义下的代数与极限核对，未执行 Lean。
