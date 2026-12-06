# N01 合成矩形切片的导数下界

令 s(v)=√(v²+4)，β(v)=(v+s(v))/2，R(v)=β(v)²。s>|v|，因为 s²−v²=4 且双方非负；因而 s−v 和 β 都严格正。(s−v)(s+v)=4 得 β=2/(s−v)。真实实导数为 s′=v/s，β′=(1+v/s)/2=β/s，R′=2R/s；在 v=0 处 R′(0)=1。

给定 0≤U 与 |v|≤U，平方得到 s≤|v|+2≤U+2，故 s−v≤2(U+1)，所以 β≥1/(U+1)。独立用 s≤U+2≤2(U+1)，给 R′≥1/(U+1)³。在 U=0,v=0 恰取等号。不能仅由较粗的 s≤2(U+1) 推 β 的这个下界，还需要 s−v 的界。

固定 Mathlib 的 Analysis/SpecialFunctions/Sqrt.lean 84 中 HasDerivAt.sqrt 要求内函数在所用点非零；此处 v²+4>0。配合 hasDerivAt_id、HasDerivAt.pow、add_const、div_const 与 pow，可从实际 HasDerivAt 得上述 R′。Analysis/Real/Sqrt.lean 227 的 Real.sqrt_le_iff 可证 s≤|v|+2，非负方用 Real.sq_sqrt；使用 abs_le 与 sq_abs 后的实代数即可。原参数 R 是全域连续，包括在 v=0；这里不是复平方根或有分支奇点的映射。

令 v(y,t) 是原可测标量坐标。仅在 B×Icc lo hi 需 |v(y,t)|≤U 及 0<α≤|deriv (v(y,·)) t|。后者推出导数非零，以 differentiableAt_of_deriv_ne_zero（Deriv/Basic.lean 245）得真正的环境 DifferentiableAt，转 HasDerivAt 后与 R 的 HasDerivAt.comp 得乘法链式法则。绝对值乘法及 R′>0 给全 Icc 下界 c=α/(1+U)³>0。端点需环境总化 deriv 的真实非零下界；仅相对端点的单侧导数不能直接冒充这一前提。闭区间为空或单点时亦与原 N01 量词相容。

对 R∘v 的全域可测性由 Real.continuous_sqrt、四则连续与 Measurable.comp 支付，和 B 外无导数假设并行。CriticalEmbedding.ThirdBatch10.map_restrict_prod_Icc_le_of_abs_deriv_ge 直接以同一 μ、B、lo、hi 和上述 c 得支配系数 μ(B)·(ENNReal.ofReal c)⁻¹。物理归一化迹是否就是 v、横截导数 α 如何取得均未假定。此条只审已有 API 的数值消费者，不新设公共定理、未拟证明体或运行 Lean。
