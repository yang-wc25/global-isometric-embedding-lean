# C3 候选 02 的分母与导数等式

核对 5374 B 的 `SpectralRatioColumnJetCheck.lean` 第 70–110 行，Git blob `3e67b40dc3dbe0b8d6c095a89ebb094c76a1251e`，SHA-256 `a427f3b4c411925c9412455dbb51092224b898e02ef975ef8e69e2dcb700dc32`。线下归档与私有构建视图中的源码逐字相同。以下为固定 Mathlib 提交 `56a005855ea17e0b0958f73ec801ae140b0a1679` 的源码、符号代数静审。

取中心处的真实读数 b、d 及沿切片的导数 b′、d′，其中 d>0。令 q=√(b²+d)，p=b+q。第 71–74 行由 b²≥0 得到 b²+d>0、q>0 及 q²=b²+d。第 75–86 行先对 b²+d、再对 p² 求导。固定 `Mathlib/Analysis/Calculus/Deriv/Pow.lean:109–111` 的幂导数为 n·f(t)^(n−1)·f′。`Mathlib/Analysis/SpecialFunctions/Sqrt.lean:84–86` 的前提是被开方数在中心非零，给出分母 2√(b²+d)。这里 harg.ne′ 支付其前提，hq.ne′ 与实数 2 非零保证 2q 非零。

原 B06 `CriticalEmbedding/NewBatch06/SpectralRatio.lean:76–77` 给 d>0 时的平方公式。第 87–90 行按 `div_pow`、`Real.sq_sqrt` 得 R=p²/d。第 93 行用 `Mathlib/Analysis/Calculus/Deriv/Inv.lean:169–170`，其商导数为 (c′·d−c·d′)/d²，前提 d≠0 直接由 hd₀.ne′ 给出。`Mathlib/Analysis/Calculus/Deriv/Basic.lean:600` 要求「规则算出的导数 = 声明要求的导数」，与第 94–96 行同向。写这两个表达式为

    L = [2p·(b′+(2b·b′+d′)/(2q))·d − p²·d′] / d²
    R₁ = (p²/d)·(2d·b′−b·d′)/(d·q).

候选第 98 行给 discharger 的非零项是 d 和 q。固定 `Mathlib/Tactic/FieldSimp.lean:649–657,672–688` 将方括号参数用于分母证明，`Mathlib/Tactic/FieldSimp/Discharger.lean:53–63` 包含数值非零判定。表中全部分母仅用这两项和 2。可直接核的公共倍数是 2d²q，约去数字 2 后得到

    d²q·(L−R₁)
      = 2p·d·q·b′ + p·d·(2b·b′+d′) − p²·q·d′ − p²·(2d·b′−b·d′)
      = p·d′·(d+b²−q²).

b′ 的系数是 2pd(q+b−p)=0。d′ 的系数是 p[d+p(b−q)]=p(d+b²−q²)。第 99 行由 hq_sq 得 d=q²−b²；视 b²、q² 为原子后这一步是线性等式。代入最后的多项式就得到 0，任意 b、b′、d′ 均可，过程中没有除以 p。另在 Python/SymPy 中独立对上述有理式执行 cancel、factor，并代入 d=q²−b²，结果同为零。这只复核代数恒等式。

第 101–110 行还须同一下游函数的环境芽。`Mathlib/Analysis/Calculus/Deriv/Basic.lean:607–609` 的方向是新函数在邻域内等于已求导函数。这里 hdet 的连续性给邻域内 det>0；与原 hphase 取交，在每点将实际 Z 的 Gram 读数改写成同一 gram，再使用该点的平方公式。没有把中心等式当作邻域等式。

未发现遗漏的非零条件、商导数符号或芽方向错误。仍须由实际 Lean 检查第 98 行生成的目标、第 99 行的匹配、后续 ring 及严格警告。本次没有运行 Lean，也未改候选 02 或其冻结头。
