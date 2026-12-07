【新增批 #10/10｜ER4.P1.CONSUME：单参数超额一零集的私有集成检查，阶段一登记】

沿本窗既有scalar七私有体与ER4点态私有交接，只新增互补集成检查 **ER4.P1.CONSUME**。本节点在同一文件实际消费这些既有证明和固定局部图，检验P=Fin1→ℝ时的联合零集AE接线；不是新增一般Sard分支或公共producer，不接管原Reference L15/L16/L21、正秩归纳、实际几何族或总组装。原三直属保持，无新团队/孙代理/定时或自动唤醒。

### 排重、原范围与写入边界

root实际取完整11页1036条，再核第11页原36条ID/正文逐字保持并读新增3条，现1039条，末7474399048。有序ID逐条LF为11429B/Gitabb884ef33cd12879a7b7ee17d88ea44403acc0f/SHA9ecf1c6ebd11c90f2f50c0b37fb302857dbe9bd5b064aef2762bc7e37cb24083。本node、拟私名、文件名和目录各0已有文字命中；另由原定义角色通读1036标题/身份、77相关全文、4补充原owner全文及7415607827，并对T25/T26/三旧消费作数学比较，不以关键词缺失代替scope审查。

T25要求参数对整个first jet的导数满射；T26只允许材料/靶等维，原7454517185明确排除维数差一。7472554319已有大部分p+1→p图与移动点接线；7471004894/7471677505的三私有消费不含联合零集的AE量词。旧ER4的565B头只为点态线性结论。因此这项完整私有集成不能冒称已在旧认领中获准实现。当前未找到相同量词的已认领/已发表命名出口；此次单独登记窄消费范围，原7415607827/7464889078/7465563191/7468912345的所有权继续保留。

已同步main=ded887c180fc39af12ba77218568e676ebc7945e；相对本窗dfad4的三提交71路径均为TB07/TB09/TB10自有增量，已实际compare/父树读清。root ab7382a50dbb5681d46995ea3398c3d2dbf2c280、CE f2451c1fff1e2fa10a50b2fd7fc06e6611f97ea5，本窗owned仍8d8ea506878df75003c8419fe1f6dd23fcea9c00，1229叶/142树。拟目录 CriticalEmbedding/NewBatch10/verification/one-parameter-excess-one-consumer-phase1-01/ 当前不存在；本阶段只新增该目录的无体接口、细图、复用和原审票。未来候选 OneParameterExcessOneChecks.lean.source.txt / 同体Audit仍只在自有verification，不安装canonical Lean或公开入口。

### 冻结的无体私有声明

以下完整766B/13LF，Gita6a6c49c1d090c87574f771d74457027660cc997，SHA03f8aa62b4f3907b187f4393a078048dffd57aaf025652ccef5cd0b83bcfbfaa。未来在CriticalEmbedding.NewBatch10命名空间内使用；现无:=、证明体或替代公理。

```lean
private theorem ae_surjective_slice_fderiv_at_zero_one_parameter_excess_one
    {X : Type*} {F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ X = Module.finrank ℝ F + 1)
    (S : Set ((Fin 1 → ℝ) × X)) (hS : IsOpen S)
    (f : (Fin 1 → ℝ) × X → F) (hf : ContDiffOn ℝ ∞ f S)
    (hsur : ∀ z ∈ S, f z = 0 →
      ¬ Function.Surjective (fderiv ℝ (fun y : X ↦ f (z.1, y)) z.2) →
      Function.Surjective (fderiv ℝ f z)) :
    ∀ᵐ a : (Fin 1 → ℝ) ∂MeasureTheory.volume,
      ∀ x : X, (a, x) ∈ S → f (a, x) = 0 →
        Function.Surjective (fderiv ℝ (fun y : X ↦ f (a, y)) x)
```

### 小叶与真实复用

1. 在每个坏零中心z₀调用已固定GlobalEmbedding.Paper.regular_level_local_graph；K=ker Df(z₀)，秩–零化度给dim K+dim F=1+dim X=dim F+2，故dim K=2。直接保留K作源，不造维数不等的P≃K。
2. 在同一个开W取q=fst∘g和B=W∩g⁻¹'R。图正向提供f∘g在邻域恒0，反向覆盖R∩V；不需要g0=中心或Dg单射。
3. 每个u∈B在当前g u重新调用hsur，实际链式法则识别材料inr切片与投影导数。调用冻结ER4原私体得到Dq非满射。
4. 仅因原参数P一维，用固定Mathlib根级surjective_of_nonzero_of_finrank_eq_one的逆否得到Dq=0。此步不推广到p≥2。
5. q在W上C∞给B上环境C²；实际调用同文件plane_scalar_critical_endpoint，得到原P的volume(q''B)=0。R/B及其像可不测，F零维和S空均保留。
6. 直接复用avoidance_image_null_of_locally_null，再以零测补集给同一a对全部x的AE结论。不给调用者添加h_scalar、零测图像或Sard结论前提。
7. 严格编译、独立同体完整type与逐私名#print axioms及真实依赖，仍为未来门；实际全部输出/exit为空，不以源审作验收。

本节点沿用T26六个X/F实例与joint C∞合同，未把现成图的C∞降为C²。两个既有私有源不能跨文件当public API import；装配将保持原namespace及全部8个既有证明体，14旧imports加Operator.Prod与RegularLevelLocalGraph共16根。计划仅从scalar原17136B中可逆删4条旧查询178B，在字节675加入97B两imports，再于原namespace结束后接ER4原[74,1109)的1035B体。所有原件不改；新增P1体尚未写。

定义角色已实际复走16根得到2819外部模块、8466有序边（7919外部+547核心，未计入口16条）、204显式核心，加入隐式Init后仍同1656。新增GE图7098B/Git47549bd8825463e0667aebfefadf76709de97932仅四条旧Mathlib导入，取自现有固定tar单成员并与固定Git叶同字；无重复下载/缓存解码/运行。装配和源增量的独审继续并随阶段一归档。

严格阶段转换：只有阶段一基于当时最新main完成expected_sha/force=false发布，root及原独审都做真实完整POST后，才释放这一766B原头的新证明体。现有2057B数学独审和847B范围票均保留当时PROPOSED/未登记状态，不回改。之后也只作为未编私有集成，不能替代原一般Sard或Theorem1。

已完整读TB01 7474301099，其host-only写隔离能力夹具不是新native就绪。B10仍不向旧域提交，不自建锁或运行域，所有后续native只走原TB01完成隔离、依赖与新世代锁冻结后的唯一入口。旧86928/A1终态UNKNOWN，新Lean/Lake/锁/公名/验收均0，历史107不增，T29/S1未验，精确Theorem1 OPEN。
