# Cli 固定上游源码独立复核

本窗独立读取 B06CliFixedSource01/CliFixedSourceTexts.json 全部 124856 B（Git f9a9d519cf4dca79e108f23ca6b0319c00107947，SHA-256 ee1c677305ce48c40574e58081efb5b20c0774b653b2cf9e04d987b818b074d5）及 Receipt.md 全部 2030 B（Git 211cfea7c07a217d72f6a712beb0ebbf53c8f032，SHA-256 c922375e51c2ae2478165325978383c06363cbafbf63a3cd241a5373115471a8）。

独立向 leanprover/lean4-cli 的固定 c24fe6078c630e89b489bffe59b3e20ac30d12c8 取新 12/12 完整正文、commit 与递归树。逐一将封存 UTF-8 重编码，核路径、100644 mode、bytes、Git blob、SHA-256 与新读正文及上游树，全同。总 115346 B。交接作者新读九件 115030 B，含 LICENSE 1062 B；三份旧配置合 316 B，独立同 TB07 已保存的原始返回逐字相等。本独审新读范围是全 12 件，两次来源计数分别保留。

从 basename、mode、实际 blob 的 20 字节散列按 Git 顺序拼接，重新得到五棵树及其原始树字节的 SHA-256。四个子树为 .github/workflows 9bcba829fd939eaa2fbb9a8fba828f4fadfa33f1，.github 3f1a10c964abe8fecacf028aab16f6a9d53d928d，Cli 7b9807094463d065ff22d68c0ab439eca2c5805f，CliTest 4999f6a7968057c34a28c8956f28f0f97ab8fceb。根 915a71e36b9b7067b2bdf21c7362ec883bcbb214 与固定上游提交和 TB01 的既有完整清单吻合，路径集合无缺项或额外项。

该票确定 Cli 的固定源码可逐字恢复。包管理器在继任私有工作区实际解析该提交、十个包的 pin、真实构建仍需各自在场的回执。本次只读，未创建 .git、HEAD、工作树、队列或运行 Lean。
