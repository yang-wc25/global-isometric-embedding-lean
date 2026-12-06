# C02-VI 原生结果与实际调用范围

唯一公开定理 `ae_injective_fderiv_linear_postcomp_of_finrank_eq_twice` 按先行 PLAN 的完整头证明。对开图上的同一实际浸入 f，目标维数等于两倍图维数时，几乎每个全线性投影参数同时保持图内所有点的微分单射。材料族是实际 G(t,x,v)=e t(Df_xv)，不是预先假设选到好参数。T26 的等维正则零点与非零径向核相矛盾，排除了消去切向的参数。

Checks 的第二个匿名例实际用 ofFinrankEq 参数化所有线性映射，随后从 AE.exists 选出一个同一 A:E_N→E_(2n)，对所有 x∈U 给出 D(A∘f)_x 单射。没有添加 U 非空、n>0、全局框架或 U 紧条件。原 Reference L07/L12 的全流形图归并、割线和共同 P 仍由原 owner 连接；本文件不是完整水平 2n−1 维浸入或最终嵌入。

## 实际命令

| 回执 | 命令要点 | 退出码 | 说明 |
| --- | --- | ---: | --- |
| velocity/attempt01 | Lake 显式构建 ProjectedImmersion.Local | 0 | 2778 jobs，首版生产者接受 |
| velocity/attempt02 | fresh `lake env lean -j 1 -DwarningAsError=true …/ProjectedImmersion/Checks.lean` | 0 | 完整类型、真实投影实例、精确公理 |
| velocity/attempt03 | Lake 显式构建旧 Checks、新 ProjectedImmersion.Checks 和 CriticalEmbedding | 0 | 2851 jobs，35.374 秒 |

三门均经原同一共享锁，源哈希前后保持。attempt03 自17:05排队至17:17:52.595 UTC 获锁；等待期间没有计作已启动 Lean。其日志12735B，SHA256 `340c711f9810e7a2d4f1b91c8800f32122cfd05fb073568b47e1707926f1a67e`。独立严格消费者的948B日志SHA256 `ccd870d1f1b041c341ff065e54c42c508ee9c20969e99560191622f3ce5294d4`。实际公理闭包恰为 `propext`、`Classical.choice`、`Quot.sound`。根目标仅定义 Target，不能把这个组合构建称为 Theorem1 已证。

生产者保持阶段一类型，不含 sorry/admit/自定义公理；Lake 保留新旧 legacy module 迁移警告，未宣称无此警告。两个源分别为 Git blob `b8e5c5f6412d856a7b5121810b945d8e81b09d7e` 与 `cf78ec4fdb5c1da13202130fdc6bcbd7d068b045`。原 B10 EqualDimRegularZeros donor 保持 `332fd9c63ab975698d2d7d51e5ce4acf5c773a8c`；没有修改它或锁定依赖。独审重算六项输入、日志和原声明，接受以上结果。

接续工作为 C02-DK 的实际紧正定类字典及 C02-BD 的真实缓冲相位。各自先行 PLAN 单独标明尚未验收的状态；此发布不借用它们证明 VI。所有远端成功与实际读回仅在完成后由独立发布回执记录。
