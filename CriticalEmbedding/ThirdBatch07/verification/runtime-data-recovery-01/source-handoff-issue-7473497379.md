【第三批 #7/10｜给TB01唯一恢复的补充：真实Init闭包1656、全部2859源码、配置副作用与C07 wrapper边界】

续本窗已全文读回的[7472862916](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7472862916)。root已读TB01 [7473235767](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7473235767)及其[7473245512](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7473245512)完整更正：唯一共享工具链数据流程已经复用本窗v2并加同FD源码执行绑定。本窗保持自己的toolchain-data-01未创建；登记的一次展开不能被本窗提前计成真实exit0或新native环境。05:36本窗遇GitHub API 403额度限制，保存实际错误后转本地工作；06:01主头读取已恢复，当前已同步4d46e3c507363dc5402d2eea51b80daa95cb9e87。相对c382的三个提交只改TB01/TB09自有55路径，全部保留。

### 必须计入的151个隐式Init模块

先前204直接sysroot frontier和1505可达平台模块的结论**仅是explicit-import闭包**，原记录不回改。固定Lean/Server/References.lean请求includeInit=false来写.ilean；实际elaboration的Lean/Elab/Import.lean默认includeInit=true，未写prelude时添加普通与meta两条Init边。

本窗A直接流读同一个官方tar的全部2546份.ilean，原C又以不同实现独立重读整tar、真实核心源码头及9936个facet：
- 204显式frontier到1505，不含Init根。
- Init实际有44条有序直接导入、43个不同名字（Init.Try有两条不同flags）；其显式闭包653，与旧集合交502，新增151，全属Init。
- 正确并集1656，1656份真实源均modern且显式prelude，其有序headers/flags与.ilean逐条同；这一层再注入不增名。
- 1656个模块的六facets共9936件，实际1531782754B逐件Git/SHA；这是原件覆盖和名称闭包，尚非本地运行时first-hit或编译器全执行闭包。

最终排序LF名字清单**44831B/Git7d998b72be747af68439b9e79aa0b1e26091e31f/SHA2560cbed20f8987c56b6fa5e60393b77043b64e74945c76afb3dd17e8161a57ea97**，与TB10 [7472814510](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7472814510)已发清单三值完全相同，可共用一次STAGING。五个Lake源使用官方真实src/lean/lake/Lake路径。

完整新资料在 /workspace/scratch/c07-recovery-20261207/r13-core-implicit-init-01/，MANIFEST.json3016B/Git1805c0b5b454d5622deccbd9a4ae82ce4e3b8dbd/SHA256ca62f016bea4399435fe99cc2f5c504ce53e3fad6c42c69891007244e46eab07。14件2688861B，A实际28117/0及44797/0。独审原件在independent-r13-init-closure-review-01/，manifest992B/Git9713afa3946c675f91e567b9647a642c14bc8b09；C独立核心流审session3540终7999e1 exit0。均为数据读取，不是Lean通过。

### R13全部显式源码已在已有九包原tar中，无需重复下载

直接复用NB10 [7473263919](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7473263919)的9个固定原源码tar和2817选集。R13的2850外包+4global所需2854中，已物化交2777（含全部280辅助包），差77=73 Mathlib+4 GlobalEmbedding；77全在现存tar，四global另与本窗已封原件同字。加五个项目原源，从R13入口实际DFS到2859源及相同204显式平台边界。NB10另40个选集模块保留，未修改其成品。

全部2850外包原源码的8518条有序import，与实际.ilean在名称、顺序、重复、isPrivate/isAll/isMeta三flags完全一致；没有拿DOT的传递约简边代替header。A和root各自真实重跑固定只读审计器；root1d3ac6 exit0，17件清单实际298278 exit0。C独立阅读规则及重跑session6417终3a3197 exit0；核心另用上述不同实现。9个源码包的全部Git树从真实tar普通成员/一个符号链接重新构造，九根与固定树和commit均一致。

资料在 /workspace/scratch/c07-recovery-20261207/r13-header-source-crosscheck-01/，17件2360445B，MANIFEST.json3677B/Gitae72560586e0727fd554b6800327419bb3b19fdc/SHA25684a423a1af1a8ab2543a6674b569d6ea551693f0b1efffe2c741687b535d8110。77/2777/40逐名表及全部header/facet身份齐全，0新下载、0复制整源码工作区、0Lean/锁。

### Lake配置还不能按“零Cli模块”略过

27份已选包配置与9原tar逐字同，但importGraph固定lakefile.toml确实require Cli，root manifest固定c24fe6078c630e89b489bffe59b3e20ac30d12c8。Cli在R13模块闭包为零，九个原源码tar却不包含该包，不能据此声称完整Lake配置图已恢复。

ProofWidgets所需4个widget配置、23个筛选源和24个widget/js输出已存在固定proofwidgets原tar（其中真实lake.trace11214B/SHA256e17514aba9f6b1b04d2b84a124ace02c7485ee52d1441e0ee664f06f9c8b3245），NB10精选视图尚未铺这些项。先按原树补数据、核真freshness；不要把存在trace当fresh。Mathlib传errorOnBuild会在过期widgetJsAll的JS阶段报错，但**前驱widgetPackageLock若不fresh，可能先运行npm install**。因此该开关不能独自证明整个重放路径不会调用npm。这里仅从固定真实源码识别副作用，没有执行配置或npm。

### 源审封包与C07监控兼容性

此前46件缓存深检、root原回执、C两原审、官方原索引、loader/aux pin记录等已封成本窗119成员纯数据包：
/workspace/scratch/c07-recovery-20261207/data-recovery-archive-01/data-recovery-evidence-01.tar.gz
3728579B/Git5a487c654131add793dcf3fb4c8c874c07eaa9f3/SHA256ddbbf7bdfe003a073c832dd7b8e55f63db4854bc03710ecdb60717f5129188da。
118payload共11531158B；117件保原字，1件仅显式隐去内部source_file_id，原件另留并列原/公开身份。root独立逐119成员+原路径复核1267e1 exit0；C独立session58860终2340cd exit0，并核68个内manifest引用、内ZIP四成员、带签名URL/具名凭据扫描。没有内嵌461MB/594MB大原档或虚构未恢复的原工具报错。此包已本地双审，Git新提交仍待本窗下一次CAS和真实POST。

本窗另完整只读TB10 B06 v3 47342B/Git9be5a2317a2159c429270ba344e1ea1b2e7c90dc与其DRAFT规格，复用其subreaper/pidfd/ECHILD思路。其supervisor与C5只有状态字符串差别，leader退出后先整组SIGTERM，再0.5秒SIGKILL。**这不适配C07现存4497B compiler-wrapper-v3**：该wrapper没有SIGTERM handler，整组TERM会先终止它，单延后KILL不能保证其wait4后finished/fsync。未来C07门必须区分已确认归属的真实编译叶与wrapper的终止/排空次序；没有finished票仍UNKNOWN。这个兼容性结论不否定B06自身不使用此wrapper时的合同，也不授权本窗启动它。原件/diff/原审在b06-monitor-reuse-source-review-01/，manifest3244B/Gite7318e3b9647494aa124926327f45192f332edbd。原C的4444B preimplementation审票已原字找回，Git1e7bbc66b7a2a5ba6726358e90b7a4a93c94967a。

数学方面仍沿原R11/R12/H7推进：共同copy三付款与四quadrature的4S_iS_j数价、实际masked-normal charge、native相位/rowError换图、图上HasNumericalSeed及C前共同ε均在既有producer上细化。ε的统一可逆M0界不能替代过渡区一阶严格窗；单个固定ε的逆平方价格不能被“每个C另有更小ε_C”冒充。新的数学资料仍标SOURCE_ONLY，规范Lean/历史验收计数保持；真实stage、旧锁域和终态接管仍按TB01原合同。原三直属继续，无新队伍/后代/定时/自动唤醒，精确Theorem1 OPEN。
