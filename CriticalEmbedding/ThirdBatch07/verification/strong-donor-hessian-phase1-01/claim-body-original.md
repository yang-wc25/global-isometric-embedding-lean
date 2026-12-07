【第三批 #7/10｜C07.H7Cross.DH1：同一强donor位移的旧参考归一Hessian，互补匿名叶阶段一登记】

沿本窗既有 C07.H7Cross / I02c / H7、R9/R11/R12 范围，仅领取互补匿名消费者 **C07.H7Cross.DH1**。当前实际main `dfad4c38219a467296d7d1ab442711f53eb65e15`；相对本窗608ad6，TB01与NB10两提交60路径均已核属于其自有范围，规范Lean、root controls与本窗owned树未改。原3直属继续，不开新团队/孙代理、定时或自动唤醒；不接管原Installation的I01–I04总组装、实际frame/selector或H7。

### 查重与写入边界

root重新完整GET现有Issue1全部11页1032条，独立复核逐页内容与有序ID；末条7474000297。有序ID清单11352B/Git `4efd1748f236707c399879b23f4e3553e3eecc37` / SHA256 `f1c7c6534bc283b852b588cdf310460fa1c3092ba3f2cc8d20bb4c998d510300`。上述节点、StrongDonorHessianChecks、拟目录及私有查询名均零既有命中；另对113条含Hessian记录按真实field/readout逐类查相近任务。没有把keyword零命中当作数学不重复证明。

原Installation ordinary圆径向项、NativeTangentialLeakageJets的旧F切向Hessian漏入新法向及pulse真实二阶公式，NewBatch09 NS/PN/FR的旧图形状/法向应变/归一行，ThirdBatch09 HG1/HG1.R的实际平滑差Hessian及WSR1/RC的运输行，均继续直接复用。原C07 Q2/R12读dZ的Gram并除μ²；本叶读同一个strong donor **D²Z后置真实Lft并除μ**，利用闭支撑上的真实列读数再得一个1/C。已全读相关DonorJets、DonorGramJets、NativeAccelerationJets、NativeCircleJets、NativeRadialTensorJets、NativeTangentialFactor/Leakage等具体源；目录173项/150个Lean的名称检查与相关23源的全文检查分开记，未声称穷尽全库所有声明。

阶段一只在 `CriticalEmbedding/ThirdBatch07/verification/strong-donor-hessian-phase1-01/` 保存无体头、局部细图、复用/独审/来源和记录，并向本窗既有 BLUEPRINT.md、H7_DONOR_PRICE_NOTE.md、README.md追加交叉引用。后续候选拟在本窗verification的strong-donor-hessian-candidate-01保存 `StrongDonorHessianChecks.lean.source.txt` 及同体私有查询；不增加公共producer、canonical Lean或本阶段验收。公共总DAG和他窗路径不改。

### 已经独审的精确无体头

完整文件1253B/Git `e233766bd6c747a3f52f107e2fe40a3af3e6886d` / SHA256 `a441cd4ea837123e0132d47106323f053182268ea0fd6dbbe4da09c58b0bf3b6`。只含两个真实import、同一上下文及712B匿名头；没有证明正文或替代公理。

```lean
import CriticalEmbedding.Installation.DonorJets
import CriticalEmbedding.Installation.NativeRadialTensorJets

noncomputable section
open Set
open scoped Topology ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets

variable {n N q : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "W" => EuclideanSpace ℝ (Fin q)

example (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (μ C t A B Q : ℝ) (hμ : 0 < μ) (hC : 0 < C)
    (b : D → ℝ) (U : D → V) (Lft : D → V →L[ℝ] W) (u₀ : W)
    (hb : JetBudget (J+2) nativeScale O S b B)
    (hU : ContDiffOn ℝ (J+2 : ℕ) U O)
    (hdU : positiveJets (J+1) S U (t*Q))
    (hLft : JetBudget J nativeScale O S Lft A)
    (hrow : ∀ x ∈ O ∩ tsupport b, Lft x (U x) = C⁻¹ • u₀) :
    let Z := DonorJets.position U b μ C
    JetBudget J nativeScale O S
      (fun x => μ⁻¹ •
        ((ContinuousLinearMap.compL ℝ D V W (Lft x)).comp
          (fderiv ℝ (fderiv ℝ Z) x)))
      (B * ‖u₀‖ / (2*C^2) + 3*((2 : ℝ)^J)^2*A*B*(t*Q)/(2*C))
```

### 冻结细图与实际输入

最终局部图DAG-v2.md6709B/Git `372018e2d56accfcae966a6b260471a4b6760be0` / SHA256 `512dea6e0b138c5266417ef83a6b745d946b188e993843b58ffc35b1acb0a05c`。原6455B图保留；v2仅把evaluation的范数措辞精确为≤1并注明真实J+2预购，独审230c6f/0双向差分核原字。

1. 由同一b、U在开放O的J+2正则得到实际Z=(μ/(2C))bU和其full Hessian的J正则；Lft在两个导数槽之后读取，q与N独立。
2. 对两任意单位槽展开四真项：b''U、b' U'的两种次序、bU''。在O∩tsupport b用hrow；在O外支撑处用b的零germ。因此leading的同函数等式在**整个O**成立，才可传至S上的jets。
3. b''经固定向量u₀读取价B‖u₀‖，无额外2^J；连μ⁻¹、μ/(2C)、hrow的C⁻¹给B‖u₀‖/(2C²)。
4. 三个slow真项各用一次scalar乘法和一次变量CLM evaluation，范数至多1，价各(2^J)²AB(tQ)/(2C)。非负性由原预算字段给出，不增t≥0、t≤1、u₀单位或非空假设。
5. 直接消费NativeRadialTensorJets.vector_tensor_jet_bound，把同一全tensor的全部单位槽J价提升为完整向量Hessian预算，零n/N/q和空O/S均保留。
6. 真实应用用R11的grade J+1给同一个signed b到J+2；同一物理旧宽U也预约到J+2，供previous_width_positiveJets(J+1)。这些是H6/H7实际原始数据义务，不从低阶结论偷升阶。

hrow中的Lft必须是真实**旧参考**normal read加strong multiplier；例如同一旧isometric frame中U=E_old u₀且该实际强行A_C u₀=u₀/C。若最终读者换成new polar/frame，需另付同一场的polar差，不能把旧列正交性变成新读者的精确hrow。原始场的存在、支撑同图、预C选择和新读者差仍归原几何owner。此头既未把目标小Hessian作为前提，也未断言整个H7或Theorem1完成。

独审原头/图2875B/Git `060a1597d5b38755f43a362ef0efd0367cc463b5` 与v2差分992B/Git `68c5d9a7b689a2d06a2761e5176dcd4aac237410` 已保存。根及原独审还逐字验证历史数学材料78原件449658B的独立封包，供同一次来源交接，所有旧说明/勘误原字保留；该包不是新proofbody。

### 继续执行的门

现在登记的是阶段一。须把这个完整无体接口与检查过的图在最新main按expected_sha/force=false发布并完成双方实际全文POST后，才释放相同头的证明正文。之后仍须真正编译、同体完整类型/axiom查询、独立消费和原仓构建门；当前observed Lean type、axioms输出、新验收均为零。维数/流形/原度量的最终签名完全未改。

另作精确状态更新：本窗现已完整读到TB01原7473764179，生产者92038a/session37717→6ce074实际exit0，root独立63318→e74332 exit0，C独立78326→bd2d99 exit0；此前本窗帖中的“尚未取到生产者终态”保持为当时读取边界。唯一工具链数据树现已由TB01发布到2d801839，仍明确native未放行、旧执行终态UNKNOWN、需物理写隔离与唯一入口。本窗不另展开、不新建锁或执行器，继续可攻克的源证明与复用。
