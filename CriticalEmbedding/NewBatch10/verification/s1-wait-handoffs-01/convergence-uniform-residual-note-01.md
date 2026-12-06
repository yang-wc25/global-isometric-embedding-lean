# 同一物理槽的跨块残差常数

固定物理点 \(x\)、覆盖它的一张内图 \(e\) 和两个坐标基向量 \(k,l\)。每个实际状态都满足 TeX 3499–3505 的 \(|D_j|_{u_j,M}\le1\)：首步由原初始价，留在当前块由 3566–3569、3582–3587，换块由 3646–3653。取零阶即得同一实际张量的槽界。在所观察的固定图中，两协变槽的换基至多给一个固定 \(K_{xkl}\)，可用两向量坐标的 ℓ¹ 范数之积；已经是标准观测槽时取 1。固定有限图的重叠比较也可给共同常数。\((\mu^2h_j)^{-1}(g-\gamma(F_j))\) 的物理槽与同点的 native Gram 差值相等，由 `Convergence.physicalDividedResidual_native_component`（`PhysicalResidualBounds.lean:88–104`）给出。\(c_j+s y_j=e(x)\) 允许不同中心表示同一点；所用物理图、槽和尺度须固定，或已购买统一的换图估计。由此对所有 \(j\) 得到同一槽界，足以代入 `fixedChartResidualBounds_of_native_gram`（`Endpoint/NativeSeriesEndpoint.lean:42–57`）。

若改走同文件第 85–95 行 `fixedChartResidualBounds_of_outgoing_estimates`，量词是每槽存在 \(C\)，对充分大的 \(j\) 存在 \(A_j\)。归一化界直接允许 \(A_j=K_{xkl}h_j^{-1/64}\)：\(A_jh_j^{q+1/64}=K_{xkl}h_{j+1}\)，\(A_jh_j^{1/64}=K_{xkl}\)。另一种用法保留第 3569 行的低阶真实转移价，取 \(A_j=K_{xkl}C'_r\)，在定好该块标准类后把 \(t_r\) 再限于 \(\max(1,C'_r)^{-64}\)。首块常数依原始已预定的首块数据；随后各块依已得参考与自己的标准类。这两种接线都无需在选择 \(t_0\) 时知道未来起点的高阶 \(C''_{\rm start}\)。单有逐块有限 \(C'_r\) 并不能给跨块共同 \(C\)。

`Convergence/BlockSchedule.lean:85–95` 的等待常数在同一起点的全部 `Continuing` 前缀与每个合法后继之前选定。若等待指标 \(N=0\)，第 47–59 行仍以一条实际步的出步状态作测试，块长为 1。以上为已存源码合同核对；未运行原生验证。
