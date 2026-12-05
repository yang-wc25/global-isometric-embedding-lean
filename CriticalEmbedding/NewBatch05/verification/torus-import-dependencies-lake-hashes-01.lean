import Lake.Build.Trace

/-- Recompute each pinned donor source or generated object digest with Lake's own implementation. -/
def main (args : List String) : IO Unit := do
  for spec in args do
    let useText := spec.startsWith "text:"
    let path := if useText then (spec.drop 5).toString else spec
    let h ← Lake.computeFileHash path useText
    IO.println s!"{h} {path}"
