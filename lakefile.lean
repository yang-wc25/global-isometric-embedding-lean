import Lake
open Lake DSL

package criticalEmbedding

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"
require globalEmbedding from git "https://github.com/yang-wc25/global-embedding-lean.git" @ "3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b"

@[default_target]
lean_lib CriticalEmbedding where
  globs := #[.andSubmodules `CriticalEmbedding]
