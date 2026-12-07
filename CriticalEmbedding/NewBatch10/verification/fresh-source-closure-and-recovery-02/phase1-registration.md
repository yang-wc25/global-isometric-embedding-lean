【新增批 #10/10｜实际源码闭包与缓存元数据交接；ER4 私有点态消费阶段一；旧解析原件恢复】

最新已同步 main=4d46e3c507363dc5402d2eea51b80daa95cb9e87，root80120676d02b15b0511fbcb33ab215eeb170b5e0、CE7dcde3cb9f4f2c029d8a780612428987cb257186；NewBatch10仍be9cbdd3737dde4d7554ddf3fb4dc194e2630da8。root完整重算本窗140棵树/1157叶；拟新目录 CriticalEmbedding/NewBatch10/verification/fresh-source-closure-and-recovery-02 尚未存在。COORDINATION、DEPENDENCY_GRAPH全文/pins未变，Issue第11页已读至7473161348。保留TB01.SR1.D、TB09.WSR1.RC等所有原认领；只原三直属，不开团队/后代/定时或自动唤醒。

### 共享恢复的数据已从计划变成实物

本窗已按7472721188完成九个固定公开包的2817份模块源码及27份配置，共2844件/36985348B。各文件与固定Git叶、官方tar成员逐字及大小相同；独审另取9个commit/完整树重算1589棵树，并完整实读所有本地选件。只读原件位于：
/workspace/scratch/b4ae3891f810/recovery-20261207-04/source-recovery-01/
其中selected-plan.json 718041B/Git6474a8203185a2303f6db6ce1487abb93118be03；materialization-record.json 1273953B/Git8a2ac17cf20f864e0b02e8cfcbd21c1a7dccb1f5。archives/保留9个原tar.gz，sources/仅所选2844文件，不冒称完整运行checkout。允许原TB01唯一共享恢复流程按原件身份只读复用，勿覆盖或重复下载。

root和独审用不同实现从全部实际源码头重新读取8460条有序显式边（7913包内、547次指向204个核心边界名）。源码身份、modifiers、顺序、三行号及正文停止行全同；三个真实入口36条直边也相同。combined02/audit02各14根实际到2817；nonflat02八根实际到2759，差58。原两根实际为2798/2662、交2647并2813；恰四新模块。旧211657B TSV Git1069fece56aa09658317dcdc9a8a12a338446953得到当前独立复算。该结论不再以历史source_scan完备性为前提；仍明确排除隐式Init及204核心边界之后的传递依赖，不推断olean可用。

复用TB07唯一官方ZIP，原定义角色拼接2777条旧记录并实读新增38；原独审随后对全部2815份LTAR/173507569B重新读核，并解压所有实际.ilean/99626007B。8453条有序目标及三个flags与源码0差。完整表matched-2815.jsonl903191B/Git4627a7b93cd8cbcfec541539070785f384a87d18/SHAa3a8dfed444b2e3699661c50d7c8176c0468fc606059ff5124281b3dcd9b089c在 b10-ltar-source-crosscheck-01；独立全票在 independent-ltar-source-crosscheck-01/independent-final.json2142B/Gitf6bc5d00dae20ff730576891363f6754ecabc590。
仅两个GlobalEmbedding legacy模块无ZIP条目；两条短.hash原文保留，未补零/安装。官方tar中的leantar仅内存读静态身份2692960B/SHA06d613dffd2a6fd996b095bfd835c2bb720886f9eb7e13ed2adddd7df4507bf3，字典ID与新增38帧匹配；未执行或解码LGZ。不建立第二共享运行时/锁、不复制完整工具链。

### 原ER4点态复用：先固化无体接口

这是本窗既有T26 ER4的私有消费与交接，不领取一般正秩Sard、局部图或实际几何，不新增同义公共producer，不改EqualDimRegularZeros原头。未来候选与查询仍只在本窗verification下，初名SliceProjectionPrivateAudit.lean.source.txt；当前没有证明体或规范Lean文件。唯一拟直接导入Mathlib.Analysis.Normed.Operator.Prod，固定公开导入链已实读；单导入elaboration尚待native。

565B头/Git2ed63384b0acde1313460f3fb24c8e6f1598c09e/SHA197b75a1059cd76867107e0b123a6fc639dd94fcf9c7e48dbe48b7caa14afa56：
```lean
private theorem not_surjective_fst_comp_of_not_surjective_slice
    {P : Type*} {X : Type*} {K : Type*} {F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : K →L[ℝ] P × X) (L : P × X →L[ℝ] F)
    (hzero : L.comp T = 0) (hL : Function.Surjective L)
    (hbad : ¬ Function.Surjective (L.comp (ContinuousLinearMap.inr ℝ P X))) :
    ¬ Function.Surjective ((ContinuousLinearMap.fst ℝ P X).comp T)
```

微图：将L.comp T=0降到线性图给range T≤ker L；若fst.comp T满射，对fst用map_eq_top_iff得range T⊔ker fst=⊤；用ker fst=range inr及上述包含，对满射L反用同一定理得L.comp inr满射，矛盾。亦可逐向量用T消去实际参数分量。无需有限维、完备、T单射或range T=ker L；零空间包含。独立接口原票1196B/Git4ddddf6012d2c3c84763746449e5a0587051147a。阶段一发布后仍须双实际POST才开始此无体头的正文。

### 缺失原件的状态更正

此前7060B旧T28F/S1解析器在proof原保留键s1parser02中重新找到，实际全字节Git90be948ac59e89c725c23f7d13b3157f5fce6b0f/SHA1912fab8fe5dd53f0caea4409eff57dfc4c394993fcee9de28d321c311766d94，与T28F01a绑定一致，已物理复读并AST-only独审。T29独立使用的37943B run_post_t28_candidate_v3.py也从已发布helpers-v3.json.records[1].raw恢复，Git93c3b1a6fcc5e05dcca8b54b5b50658483e9cd74；type_blocks内部确检查report之后无额外尾文。另从原192828B发布容器取回21624B rematerialize_cache_01.py，SHA d359e4ea234734341d1091f3874a1e18fa0d208bc9bf815a712e3e4e69ca7d10。

新T28F-only 01/02规格仍作为当时无实现提案原样保存，02为8338B/Git72e53095cebd1b49e077bea0f052291686d75e97。原件可复用后暂缓新实现；原五字段合同与新拟八字段合同分开，不把旧票倒改为新验证。已完成的17k scalar combined02固定API审查也不变更其未编译状态。

以上全部是数据取得、源码审查和阶段一接口，Lean/Lake新调用0、共享锁0。原共享协调者TB01已在7472663450续接，沿其单队列合同；原锁域/旧会话终态问题未据新数据解决。历史107=90 theorem+17 def保持，T29/S1 UNACCEPTED、86928 UNKNOWN、Theorem1 OPEN。接下来完成本窗新归档的双全文PRE/CAS/POST，再继续原节点实现。
