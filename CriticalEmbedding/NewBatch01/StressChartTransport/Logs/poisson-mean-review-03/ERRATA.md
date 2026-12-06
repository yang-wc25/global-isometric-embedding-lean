# 验收计数元数据更正

## 已发布字段的撤回

在 d769577b2b53cfdacf1d600d1223a4de02b23c35 的 [Gaussian–Schwartz STATUS.json](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d769577b2b53cfdacf1d600d1223a4de02b23c35/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/gaussian-schwartz-review-02/STATUS.json) 中，字段 B01_proof_state.last_actual_public_count 被写成 29。这个值不能作为 B01 累计已验收公开声明数量；该字段在此明确撤回。本记录不另猜一个累计总数。

证据来自同一项目的历史第二包。[Continuation/Exports.json](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f19a61260201345cc11fd2fd2a2abdd66ba22964/CriticalEmbedding/NewBatch01/Continuation/Exports.json)，Git blob f669c3f5fc881b2aecdf720485a3ac54efc77c3d，明确列出 public_declarations=70。[对应 exact-axiom-review.json](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/f19a61260201345cc11fd2fd2a2abdd66ba22964/CriticalEmbedding/NewBatch01/Logs/lake-continuation-01/exact-axiom-review.json)，Git blob 3bb53b60a0a3ca2c57c0c33c69f878cfebf3278e，记录 canonical-axioms 的 own_queries=70、exit_code=0；该记录同时标明 actual_main_theorem_proof=false。这些都是过去的实际收据，本轮没有重跑这些命令。两个文件已由 root 和独审分别读回。

## 本轮发布前的修正

本轮最初的待发布 packet b0eadf3fd5a05aec6ad36654f40d4b75ae27e30b 重复了错误，字段为 STATUS.json 的 native_status.B01_accepted_public_names=29。独审在 CAS 前阻止了这一版发布。该 packet 从未进入 main；修订版删除累计字段，保留“本次新增公开名称 0”、最新已验收 AH38 及其提交、四份 AH39 候选仍未编译等分别可核的状态。

原三方已经批准的 HANDOFF.md v3 一字未改；其数学估计、原 #8/B08 所有权和实际输入缺口不受此次元数据更正影响。本目录携带的 d769 发布后 root 与独审收据也逐字保留。这里更正的是本窗记录，未声称论文发生新的数学错误或原生证明通过。

本轮另外修订过文稿初版的一维误差上界措辞、自然数衰减指数、离散／连续差域条件和 atlas 组内重数。那些初版均未发布，具体版本及改动保留在 REVIEW.json。最终数学文稿身份为 b1eb1fbef4a8214b9d3fee0fe807e33e5d8944cb / SHA-256 d911f205d1380b86ba7e684a9663053e4d9cc65adc3cdf14fd8b04b16aca3f6b。
