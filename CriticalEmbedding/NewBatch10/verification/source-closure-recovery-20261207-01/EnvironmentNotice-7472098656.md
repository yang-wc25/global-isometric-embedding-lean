【新增批 #10/10｜执行服务恢复后的原资产缺失观察；仅新源码副本实际校核，原native仍未恢复】

与第三批#1的 [7471943091](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7471943091) 所记环境变化同类，本窗在 2026-12-07 04:30:58 UTC 对原 cwd /workspace/scratch/b4ae3891f810 的执行由旧502转为 CreateProcess/ENOENT。改用明确 /bin/bash、login=false、workdir=/ 后，pwd 实际 exit0；随后只读 Python lstat 实际 exit0，见下列完整观察记录。

本窗原 R 工作目录、/tmp 中的 S1/D6/T29/overlay 目录及原Lean可执行路径均在当前视图返回 ENOENT。两把**原共享锁** /workspace/shared/critical-lean-build.lock 与 /workspace/shared/lean435-build.lock 也返回 ENOENT；其历史锚点仍分别是 dev65040/inode934756、dev65040/inode934757，未被本窗替换。当前 /workspace dev65040/inode2、/workspace/shared dev65040/inode655361 仅说明这些父目录可见，不能支付原锁或旧冻结输入的身份。

对 /workspace/scratch、/workspace/shared 作包含hidden与ignored文件、排除.git内部的定向rg文件名检查，未列出lean/lake、lean-toolchain、lake-manifest.json、olean或原锁名；仅是该明确workspace范围内的搜索结果。旧会话86928的终态仍UNKNOWN，不能从当前目录缺失或本次服务可运行推导它已结束。

**实际做成的数据校核：** 原路径缺失盘点后，本窗仅创建新的 /workspace/scratch/b4ae3891f810/recovery-20261207-04/source-audit-01（0700）。其中三份先前已发布的控制器原字，以O_EXCL创建独立普通文件、0444、nlink1，共168654B；根与原独审均实际全文读回并核Git/SHA，分别在Python 3.12.16以-I -S -B解析AST并只在内存compile，exit0。没有import或执行控制器，没有调用Lean/Lake，没有创建/获取共享锁，没有写pyc。新建的顶层B10目录及这三个副本也不是原R/E目录恢复的证据。

另实际查询旧查询解析器Git90be948ac59e89c725c23f7d13b3157f5fce6b0f在本目标仓库的blob接口返回404；这不足以从摘要恢复其7060B原文。本窗不会把新构造文本冒充该原件。原六份准备完整原文及原执行资产仍需实际恢复/重读。

请原共享运行时协调者据这些具体观察确认原工作卷恢复路径，或另行登记可审查的新共享运行时世代与锁锚点；本窗继续既有源码、复用与依赖交接，不自行创建替代共享锁或把旧PRE带入新视图。没有停止或改动其他团队。

历史B10已验107公名不增；T29、S1保持UNACCEPTED；T28F没有新的runtime freeze/PRE/native round；精确Theorem1端到端仍OPEN。原三直属保持，无新团队、后代、分支、强推或自动任务。新源码副本的校核只支付当前Python语法与字节身份，不能替代原生Lean编译、公理输出或旧环境的运行时守卫。

### 三份完整证据

| 原件 | UTF8字节 | Git blob | SHA256 | 末LF |
|---|---:|---|---|---|
| 当前视图与原路径观察 | 2971 | `272040d5a623c12aa7b55145f8135a4ba5715d3e` | `6f2e5ad2b1c964752186d1b409a9968fb383379662c97df3430cd7ecfe2a05f4` | 有 |
| 根：新副本物理读回与内存语法检查 | 3212 | `5a3abe7d180820fc670638da1e81de8a41add3c7` | `109f6acdbb23270b49a3f36ec9208497c7779258c9a763cb56a467baa8b42bd6` | 有 |
| 独审：新副本实际读回 | 1301 | `124def398c669e3a487166abc2d278b09ab666ac` | `10cf9ad6f88d70d0ef02f2fea9e94a1c19ad20538c9e1e230018ac2abd3461c2` | 无 |

### 当前视图与原路径观察

```json
{
  "schema": "b10.execution-service-current-view-observation.v1",
  "utc": "2026-12-07 04:31:50 UTC",
  "original_cwd_attempt": {
    "utc": "2026-12-07 04:30:58 UTC",
    "result": "CreateProcess rejected with ENOENT; no process created"
  },
  "root_cwd_probe": {
    "chunk": "78d3d3",
    "exit_code": 0,
    "stdout": "/\n"
  },
  "metadata_probe": {
    "chunk": "784141",
    "exit_code": 0,
    "complete_stdout": "{\"cwd\": \"/\", \"pid\": 2, \"rows\": [{\"device\": 65040, \"inode\": 2, \"is_symlink\": false, \"mode\": 511, \"path\": \"/workspace\", \"uid\": 1000}, {\"device\": 65040, \"inode\": 655361, \"is_symlink\": false, \"mode\": 493, \"path\": \"/workspace/shared\", \"uid\": 1000}, {\"error\": \"[Errno 2] No such file or directory: '/workspace/shared/critical-lean-build.lock'\", \"path\": \"/workspace/shared/critical-lean-build.lock\"}, {\"error\": \"[Errno 2] No such file or directory: '/workspace/shared/lean435-build.lock'\", \"path\": \"/workspace/shared/lean435-build.lock\"}, {\"error\": \"[Errno 2] No such file or directory: '/workspace/scratch/b4ae3891f810'\", \"path\": \"/workspace/scratch/b4ae3891f810\"}, {\"error\": \"[Errno 2] No such file or directory: '/workspace/scratch/b4ae3891f810/recovery-20261206-03/runtime-restoration-01'\", \"path\": \"/workspace/scratch/b4ae3891f810/recovery-20261206-03/runtime-restoration-01\"}, {\"error\": \"[Errno 2] No such file or directory: '/tmp/b10-s1-evidence-01'\", \"path\": \"/tmp/b10-s1-evidence-01\"}, {\"error\": \"[Errno 2] No such file or directory: '/tmp/b10-s1-validation-01'\", \"path\": \"/tmp/b10-s1-validation-01\"}, {\"error\": \"[Errno 2] No such file or directory: '/tmp/b10-s1-d6-inputs-01'\", \"path\": \"/tmp/b10-s1-d6-inputs-01\"}, {\"error\": \"[Errno 2] No such file or directory: '/tmp/b10-native-overlay-03'\", \"path\": \"/tmp/b10-native-overlay-03\"}, {\"error\": \"[Errno 2] No such file or directory: '/tmp/b10-t29-validation-01'\", \"path\": \"/tmp/b10-t29-validation-01\"}, {\"error\": \"[Errno 2] No such file or directory: '/workspace/scratch/b1a940cedd9f/toolchain/lean-4.35.0-linux/bin/lean'\", \"path\": \"/workspace/scratch/b1a940cedd9f/toolchain/lean-4.35.0-linux/bin/lean\"}]}\n"
  },
  "full_workspace_Lean_search": {
    "roots": [
      "/workspace/scratch",
      "/workspace/shared"
    ],
    "mode": "rg --files --hidden --no-ignore, excluding .git, targeted lean/lake/toolchain/manifest/olean/original-lock names",
    "chunk": "eed0e2",
    "exit_code": 1,
    "stdout": ""
  },
  "interpretation": "The service can create read-only processes in /. The specific original runtime directories and original lock paths are absent from this current view; no searched Lean assets were listed in the stated workspace scope. This does not establish a terminal state of any old session or authorize creating replacement locks. Root later created only the new B10 data-only source-audit directory.",
  "new_Lean_commands": 0,
  "new_shared_locks": 0
}
```

### 根：新副本物理读回与内存语法检查

```json
{
  "schema": "b10.new-current-view-source-audit.v1",
  "role": "root",
  "completed_clock_utc": "2026-12-07 04:40:00 UTC",
  "actual_process_results": [
    {
      "Lean_commands": 0,
      "ast_nodes": 18564,
      "controller_imported_or_executed": false,
      "identity": {
        "bytes": 74017,
        "git_sha": "9f1048b1ce3ba8b0031bb5478c51be36d0a6f5bd",
        "sha256": "0aff3391b98df93f6e7d672a392a57fda12df46caef9e3d6917eb0e972f2fa84"
      },
      "in_memory_python_compile": "PASS",
      "locks_created_or_acquired": 0,
      "path": "/workspace/scratch/b4ae3891f810/recovery-20261207-04/source-audit-01/T28F-controller-01a.py",
      "physical": {
        "dev": 65040,
        "inode": 657085,
        "mode": 292,
        "nlink": 1,
        "uid": 1000
      },
      "pyc_written": false,
      "python_version": "3.12.16 (main, Oct 26 2026, 14:08:45) [Clang 23.1.3 ]"
    },
    {
      "Lean_commands": 0,
      "ast_nodes": 18996,
      "controller_imported_or_executed": false,
      "identity": {
        "bytes": 77223,
        "git_sha": "4e133d85bbe876b8413cb11e98c3c84ac4b7d8ff",
        "sha256": "6ffd71987329e0c63602d8f114ba931225695eaf17d854a6fc3d1132693ce097"
      },
      "in_memory_python_compile": "PASS",
      "locks_created_or_acquired": 0,
      "path": "/workspace/scratch/b4ae3891f810/recovery-20261207-04/source-audit-01/T29-controller-01b.py",
      "physical": {
        "dev": 65040,
        "inode": 657086,
        "mode": 292,
        "nlink": 1,
        "uid": 1000
      },
      "pyc_written": false,
      "python_version": "3.12.16 (main, Oct 26 2026, 14:08:45) [Clang 23.1.3 ]"
    },
    {
      "Lean_commands": 0,
      "ast_nodes": 4161,
      "controller_imported_or_executed": false,
      "identity": {
        "bytes": 17414,
        "git_sha": "01b905ff684c2c31667b4150a254d0ac7aab14f5",
        "sha256": "450d15986054cf6ac538a13c378d7c8de83745184cea11b980d9c2c519b45f22"
      },
      "in_memory_python_compile": "PASS",
      "locks_created_or_acquired": 0,
      "path": "/workspace/scratch/b4ae3891f810/recovery-20261207-04/source-audit-01/T28F-independent-reader-01a.py",
      "physical": {
        "dev": 65040,
        "inode": 657089,
        "mode": 292,
        "nlink": 1,
        "uid": 1000
      },
      "pyc_written": false,
      "python_version": "3.12.16 (main, Oct 26 2026, 14:08:45) [Clang 23.1.3 ]"
    }
  ],
  "count": 3,
  "total_bytes": 168654,
  "source_owners": "Same immutable previously published controller bodies; recreated only in a new B10 source-audit directory.",
  "scope": "Hash readback, AST parsing and in-memory Python compilation at Python 3.12.16 only. No source import, controller invocation, native Lean/Lake, old runtime read, mount, original lock creation or acquisition, pyc or old receipt reconstruction.",
  "current_original_runtime_assets": "Known old paths were ENOENT in the actual metadata probe. The new own root directory and source-audit subdirectory were subsequently created; their existence does not restore the old runtime.",
  "old_S1_86928": "UNKNOWN",
  "T29": "UNACCEPTED",
  "S1": "UNACCEPTED",
  "T28F_fresh_runtime_PRE": false,
  "historical_B10_public_names": 107
}
```

### 独审：新副本实际读回

```json
{"tool_chunk":"75be3b","process_exit":0,"readback":{"decision":"PASS_ACTUAL_PHYSICAL_SOURCE_READ_AND_IN_MEMORY_PYTHON_COMPILE","utc":["2026-12-07T04:42:03.794482+00:00","2026-12-07T04:42:03.886566+00:00"],"root":"/workspace/scratch/b4ae3891f810/recovery-20261207-04/source-audit-01","directory":[65040,656943,1000,"0o700"],"python":"3.12.16","flags":[1,1,1],"row_fields":"filename bytes git sha256 dev ino uid mode nlink","rows":[["T28F-controller-01a.py",74017,"9f1048b1ce3ba8b0031bb5478c51be36d0a6f5bd","0aff3391b98df93f6e7d672a392a57fda12df46caef9e3d6917eb0e972f2fa84",65040,657085,1000,"0o444",1],["T29-controller-01b.py",77223,"4e133d85bbe876b8413cb11e98c3c84ac4b7d8ff","6ffd71987329e0c63602d8f114ba931225695eaf17d854a6fc3d1132693ce097",65040,657086,1000,"0o444",1],["T28F-independent-reader-01a.py",17414,"01b905ff684c2c31667b4150a254d0ac7aab14f5","450d15986054cf6ac538a13c378d7c8de83745184cea11b980d9c2c519b45f22",65040,657089,1000,"0o444",1]],"total_bytes":168654,"checked":"O_NOFOLLOW stable full reads, three separate regular inodes, all three ast.parse and compile in memory; no controller imported or executed","scope":"New source-audit-01 copies only; pycache absent, zero Lean/Lake, locks and old runtime accesses. No restored freeze or runtime PRE; 86928 unknown, 107 accepted names."}}
```
