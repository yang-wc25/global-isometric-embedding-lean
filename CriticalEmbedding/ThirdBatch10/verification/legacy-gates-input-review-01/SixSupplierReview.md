# 旧17门的六束供件独审

本窗 IntegerCarrierJets 的15件、305927字节可进入单独的私有数据物化。B06五束43件、1644838字节继续作为有实物的候选供件保存。没有执行 Lean、Lake、锁探针或供件复制。combined-01 记录主锁忙，17门均未运行。

完整读取 legacy17-project-module-inputs.json（94028B，Git 70c973a852cbcb859346e8d5348134933bfa87ea，SHA256 5edaff651896f2b3faa692ac7b8078896f23eb11fb78f31d780931a5f4ed6ef6）及 legacy17-project-module-groups.md（3776B，Git a4b85a35f357710e3ff36d0caeea1e37614c6349，SHA256 798df63f6b421084d9c1e441120e4be3f28c0212cd912e3319e67e779911c6ff）。重读10份绑定，48个冻结输入在原位置和私有位置都按字节数、Git、SHA256匹配，17个argv依次等同原spec。

|模块|实物件/字节|历史4526源码/trace身份|实际setup模块/路径|可比且相同/供方现不可读|
|---|---:|---|---:|---:|
|IntegerCarrierJets|15/305927|均有且trace相同|2157/8628|8588/40|
|SpectralRatio|15/560499|有源码，无trace身份|2058/8232|1140/7092|
|GramSpectrum|7/492854|均无|2357/11785|1915/9870|
|GramEigenvaluePair|7/210570|均无|2565/12821|1961/10860|
|GramTransport|7/209315|均无|2799/13987|2647/11340|
|PhysicalGram|7/171600|均无|2800/13988|2648/11340|

逐个读取58件1950765字节，重新计算三重身份。15件束各有7个产物、7个真实sidecar及1份Lake trace，7件束各为3+3+1。逐份检查非合成trace所宣告的产物列表及对应16位十六进制sidecar原字。目标58个路径均缺席。六个模块供者、私有视图的源逐字一致，三个项目控制文件也逐字相同。当前原本窗和私有视图的十个包HEAD固定，逐一git status的已跟踪文件干净。

IntegerCarrierJets 的真实trace为3350B，Git e89e264c1e1857f0a465f0635f5b3af1e1ad1eaf，SHA256 e4b597ba12978e53475756991e45f72f0c7f9069742439adf3c93889e1bf5740。原4526库存的 project_trace_id 三项完全相同。5752B源码Git a37c7b0978e710ce6af9c4ce8e98c7d459ec9cb0，SHA256 d779be772f2907128d3c0c4a57ab3958b24b53ed5ab67fc154bc8e14d8648ea8，对应原作者02五门真实exit0及 ff8092bc7c110148c670df412abf8a82831fc7c7 的源发布。允许只复制该15件至原先不存在的私有路径；遗留setup中40条供方路径不可复读须保留。

B06五份原owner严格源码检查均为真实exit0。独立从固定 f31479e853d68c84181cabf7ffb9907973319449 完整取五个源码及以下原日志，逐一检查 -DwarningAsError=true、退出码及开头/末尾源码SHA。下列文件均在 CriticalEmbedding/NewBatch06/logs/attempts/。

|模块|日志文件|日志Git|
|---|---|---|
|SpectralRatio|20261205T161714.462227Z-SpectralRatio.log|71c3ddc05d7bb3a5a1b419b8b0d0bced57244efc|
|GramSpectrum|20261205T161754.998368Z-GramSpectrum.log|7cae276329fb5c2d3bbc754442b23889a7144c93|
|GramEigenvaluePair|20261205T161802.333843Z-GramEigenvaluePair.log|26966eefc6afaeefe07b519b9f7a2b7dd7c24adc|
|GramTransport|20261205T162152.985914Z-GramTransport.log|a57fd3dfcb03e0b68ff5852ad35a3167f4e524b8|
|PhysicalGram|20261205T163209.938898Z-PhysicalGram.log|18f86b848ebb50e2ddd4f827e49312f6ff3ea764|

这些日志给出331958c84fb6与f5a7ae6d542e下的编时路径，两处原repo现均缺席。现43件供者是5af0eac9da0c的ThirdBatch06使用方，其十个包HEAD相符，但九个包当前有已跟踪差异（mathlib 9397条）；globalEmbedding已跟踪文件干净。这一现时观察不能回推编译时的工作树状态。该使用方20261206T170736.429641Z-frozen-rebase-build-02实际返回0，日志对GramSpectrum和GramTransport明确记为Replayed。五个原owner日志没有登记现43件产物全部字节哈希。

对六个setup的importArts逐条映射并比较实际文件，去重22616对；11236对可比较且相同，11380对供方当前不可读。表内三种B06中间/上层模块的相同数分别含6、7、8条项目内部引用，按已核供件解析，因为当前私有视图尚无这些项目产物。没有观察到两边都可读而内容不同的路径。未取回的旧供方路径不能当作逐字相同。补证可用与早期构建绑定的对应trace/产物摘要，或在干净固定私有视图真实构建两叶SpectralRatio及GramSpectrum，然后依照依赖处理GramEigenvaluePair、GramTransport、PhysicalGram。原列名十个根独立核P04.QuadraticPhase的.olean/.trace均缺席；复用员另列四个挂载区检索范围。P04可作为独立源目标。

此次只判定数据来源、当前可比性与后续门的边界；C5、旧17门及原论文Theorem 1不增加验收。此票先按云端原字交付，本地写盘尚待工作环境恢复。
