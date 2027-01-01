import E8PConstants
import E8PConstants.PMAtoms.Periodic
import E8PConstants.PMAtoms.Nuclear
import E8PConstants.PMAtoms.Certified
import E8PConstants.PMAtoms.Shells
import E8PConstants.PMCosmology.Growth
import E8PConstants.Summary
import ParticleAction.Values
import ParticleConstants.Values
import E8PConstants.ParticleAction.TierLadderPredictions

open E8PConstants

private def usage : String :=
  "Usage: e8p            every report below, in order (values, audit, summary, growth, nuclear, shells, masses, periodic table)\n" ++
  "       e8p --values   the value list only (the other filters below also select one report)\n" ++
  "       e8p [--module=NAME] [--only=ID,...] [--json] [--latex] [--audit] [--digits N] [--periodic-table]\n" ++
  "  --module=NAME     only values owned by the named top-level module (e.g. ParticleConstants)\n" ++
  "  --only=IDS    comma-separated ids (e.g. --only=wolf_rho,omega_ratio)\n" ++
  "  --json        machine-readable report (schema pm.e8p.v2)\n" ++
  "  --latex       %<*tag>...%</tag> blocks for the manuscript\n" ++
  "  --audit       compare each value with its experimental reference (σ), with status glyphs and per-module χ²\n" ++
  "  --digits N    0..50 (default 18); more digits do not narrow the intervals\n" ++
  "  --periodic-table [N]  configuration, Hund multiplicity, E8 nuclear mass vs measured (default 20)\n" ++
  "  --nuclear       typed nuclear-graph diagnostic (H-3/He-3/He-4)\n" ++
  "  --growth        the growth law as one curve with no free number, beside the measured numbers\n" ++
  "  --shells        E8 Nilsson single-particle ladder, gaps and closures vs the magic numbers\n" ++
  "  --tier-ladder  Tier Ladder rows from ParticleConstants.Values\n" ++
  "  --ep-classes  EP classes: generations, visible classes and channels (exact counts)\n" ++
  "  --summary       one Markdown page: scoreboard, every comparison by agreeing digits, tensions\n" ++
  "  --masses        E8 nuclear ledger masses vs measured: residual and z in ledger-scatter units\n" ++
  "  --masses=Z,N    one nucleus, with what each number is (--certified[=Z,N] is an alias)\n" ++
  "  --derivation NAME [--depth N] [--flat]  the repository constants NAME is proved from, down to\n" ++
  "                  the substrate (NAME: a key id, a Lean name or a unique suffix; Derivation.lean)\n" ++
  ""

structure Opts where
  json : Bool := false
  latex : Bool := false
  audit : Bool := false
  periodic : Option Nat := none
  nuclear : Bool := false
  shells : Bool := false
  growth : Bool := false
  summary : Bool := false
  values : Bool := false
  certified : Bool := false
  certifiedNuc : Option (Nat × Nat) := none
  moduleFilter : Option String := none
  only : Option (List String) := none
  digits : Nat := 18

private def parseModule (s : String) : Except String String :=
  if keys.any (fun k => k.moduleName == s) then .ok s
  else .error s!"unknown module: {s}"

private def splitIds (s : String) : List String :=
  (s.splitOn ",").filter (fun x => x ≠ "")

private def parse : List String → Except String Opts
  | [] => .ok {}
  | "--json" :: rest => do let o ← parse rest; .ok { o with json := true }
  | "--latex" :: rest => do let o ← parse rest; .ok { o with latex := true }
  | "--audit" :: rest => do let o ← parse rest; .ok { o with audit := true }
  | "--nuclear" :: rest => do let o ← parse rest; .ok { o with nuclear := true }
  | "--shells" :: rest => do let o ← parse rest; .ok { o with shells := true }
  | "--growth" :: rest => do let o ← parse rest; .ok { o with growth := true }
  | "--summary" :: rest => do let o ← parse rest; .ok { o with summary := true }
  | "--values" :: rest => do let o ← parse rest; .ok { o with values := true }
  | "--certified" :: rest => do let o ← parse rest; .ok { o with certified := true }
  | "--masses" :: rest => do let o ← parse rest; .ok { o with certified := true }
  | "--periodic-table" :: n :: rest =>
      match n.toNat? with
      | some k =>
          if k ≤ 118 then do let o ← parse rest; .ok { o with periodic := some k }
          else .error "--periodic-table N must be 1..118"
      | none => do let o ← parse (n :: rest); .ok { o with periodic := some 20 }
  | ["--periodic-table"] => .ok { periodic := some 20 }
  | "--digits" :: n :: rest =>
      match n.toNat? with
      | some d => if d ≤ 50 then do let o ← parse rest; .ok { o with digits := d }
        else .error "--digits must be 0..50"
      | none => .error "--digits requires an integer 0..50"
  | "--module" :: n :: rest => do
      let p ← parseModule n
      let o ← parse rest; .ok { o with moduleFilter := some p }
  | "--only" :: ids :: rest => do
      let o ← parse rest; .ok { o with only := some (splitIds ids) }
  | s :: rest =>
      if s.startsWith "--module=" then do
        let p ← parseModule (s.drop 9).toString
        let o ← parse rest; .ok { o with moduleFilter := some p }
      else if s.startsWith "--only=" then do
        let o ← parse rest; .ok { o with only := some (splitIds (s.drop 7).toString) }
      else if s.startsWith "--certified=" || s.startsWith "--masses=" then
        match (s.drop (if s.startsWith "--masses=" then 9 else 12)).toString.splitOn "," with
        | [zs, ns] =>
            match zs.toNat?, ns.toNat? with
            | some z, some n => do let o ← parse rest; .ok { o with certifiedNuc := some (z, n) }
            | _, _ => .error "--masses=Z,N requires two integers"
        | _ => .error "--masses=Z,N requires two integers"
      else if s.startsWith "--periodic-table=" then
        match (s.drop 17).toString.toNat? with
        | some k =>
            if k ≤ 118 then do let o ← parse rest; .ok { o with periodic := some k }
            else .error "--periodic-table N must be 1..118"
        | none => .error "--periodic-table requires an integer 1..118"
      else .error s!"Unknown or incomplete option: {s}"

private def absRat (q : Rat) : Rat := if q ≥ 0 then q else -q

private def keysFor (o : Opts) : List Key :=
  let ks := match o.moduleFilter with
    | some p => keys.filter (fun k => Key.moduleName k = p)
    | none => keys
  match o.only with
  | some ids => ks.filter (fun k => ids.contains k.id)
  | none => ks

/-- The keys of one owning module, mass readouts first. -/
private def inSection (ks : List Key) (s : String) : List Key :=
  let g := ks.filter (fun k => k.moduleName = s)
  g.filter (fun k => k.moduleRank = 0) ++ g.filter (fun k => k.moduleRank ≠ 0)

private def sections (ks : List Key) : List String :=
  (ks.map Key.moduleName).eraseDups.mergeSort
    (fun a b => moduleOrder.idxOf a ≤ moduleOrder.idxOf b)

/-- Print the selected keys grouped by owning module, friendly detail per value. -/
private def printText (ks : List Key) (o : Opts) : IO Unit := do
  let out ← IO.getStdout
  if ks.isEmpty then
    out.putStrLn "e8p: no values match the filter."
    return
  out.putStrLn "e8p: proved enclosures of conditional model values, with experimental comparisons."
  out.putStrLn "Enclosures certify the expression. They do not measure model uncertainty. Experimental references are separate."
  out.putStrLn "The supplied input mₑ fixes the unit only. Z = geometric index, α = 1/Z, tₑ = ℏ/(mₑc²), q² = 515/516."
  out.putStrLn "Basis gives the premise name from SCOPE.md or the cited module. Omitted inputs mean no external numbers. Reused inputs correlate rows."
  let group (k : Key) : Nat :=
    if ["dimensionless","1"].contains k.unit then 0
    else if ["states","generations","m_e","m_e^-1","μ_N"].contains k.unit then 1
    else 2
  for (idx, title) in [(0, "Pure ratios and dimensionless quantities"),
      (1, "Counts and normalized quantities"), (2, "Physical units and conversions")] do
    let selected := ks.filter (fun k => group k == idx)
    unless selected.isEmpty do
      out.putStrLn s!"\n=== {title} ==="
      for s in sections selected do
        out.putStrLn s
        for k in inSection selected s do
          for line in detailLines k o.digits do out.putStrLn line
        out.putStrLn ""

private def printAudit (ks : List Key) (o : Opts) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn "e8p audit — model value (proved enclosure) vs experimental reference (display σ is exact rational)."
  out.putStrLn "glyph: ✓ |σ|≤1, ~ |σ|≤2, ! >2, · shown for context and not scored; intervals are proved enclosures of the model value, not its uncertainty.\n"
  let mut withRef : List Key := []
  for s in sections ks do
    let group := inSection ks s
    let groupRefs := group.filter (fun k => !(expRefs k).isEmpty)
    if groupRefs.isEmpty then continue
    out.putStrLn s
    for k in groupRefs do
      for line in auditBlocks k o.digits do out.putStrLn line
      withRef := k :: withRef
    out.putStrLn ""
  let sigs := scoredSigmas withRef
  let context := withRef.foldl (fun acc k => acc + ((expRefs k).filter (fun r => !scoredRef k r)).length) 0
  let n := sigs.length
  let within (t : Rat) := (sigs.filter (fun s => absRat s ≤ t)).length
  out.putStrLn s!"{n} comparisons over {withRef.length} values:"
  out.putStrLn s!"  |σ| ≤ 1: {within 1}   |σ| ≤ 2: {within 2}   |σ| ≤ 3: {within 3}"
  out.putStrLn s!"  {context} context references not scored (·): uncorrected intermediates, rows that repeat scored ones, the superseded Jarlskog proposal, the assigned `z_eq`, and readings that rest on an open identification. The reasons are at `scoredRef`."
  let noRef := ks.filter (fun k => (expRefs k).isEmpty)
  if !noRef.isEmpty then
    out.putStrLn s!"  {noRef.length} values have no experimental reference (proved intervals only)."
  out.putStrLn "\nχ² diagnostic by owning module (scored references only):"
  out.putStrLn "  χ² = Σ(pull²); reduced χ² = χ²/N; nominal dof = N, with no fitted parameters subtracted."
  out.putStrLn "  Correlated quantities and alternative measurements are counted separately; this is not an independent goodness-of-fit test."
  for line in auditScoreLines ks do out.putStrLn s!"  {line}"

/-- `--derivation` loads the library environment, which a compiled binary does not carry; it runs
`tools/e8p/Derivation.lean` through `lake env lean --run` from the repository root. -/
private def derivation (rest : List String) : IO UInt32 := do
  let root := (← IO.appDir) / ".." / ".." / ".."
  let child ← IO.Process.spawn {
    cmd := "lake", cwd := root.toString
    args := #["env", "lean", "--run", "tools/e8p/Derivation.lean"] ++ rest.toArray }
  child.wait

/-- The EP classes, read from `ParticleAction.Values`. These are exact counts
(theorems), not fitted values. The generation count is compared with data in the catalogue row
`light_generations`. -/
private def printEPClasses : IO Unit := do
  let out ← IO.getStdout
  let gens := Fintype.card E8Substrate.Generation
  let visible := ParticleAction.Values.visibleClasses.card
  let channels := ParticleAction.Values.visibleChannels.card
  out.putStrLn "EP classes (ParticleAction.Values). Exact counts; no measured input."
  out.putStrLn s!"  generations (nonzero glue keys)              {gens}  [generation_card]"
  out.putStrLn  "  weak x colour classes of the 16 channels     6"
  out.putStrLn s!"  visible classes (total singlet is invisible) {visible}  [visibleClasses_card, invisible_iff]"
  out.putStrLn s!"  visible channels per generation              {channels}  [visible_channels_card]"
  out.putStrLn "  Record-level six pillars: FC RowRecord (electron_record_six_pillars); masses: FC rows."
  out.putStrLn "  Compare: light_generations row (N_nu from the Z invisible width)."

/-- Plain `e8p`: every report, each under a heading, so one checked-in file holds everything. -/
private def printAll : IO Unit := do
  let out ← IO.getStdout
  let o : Opts := {}
  let head (t : String) : IO Unit := out.putStrLn s!"\n==================== {t} ====================\n"
  head "Values"; printText keys o
  head "Audit (e8p --audit)"; printAudit keys o
  head "Summary (e8p --summary)"; for l in Summary.summaryLines do out.putStrLn l
  head "Growth (e8p --growth)"; for l in Growth.growthTable do out.putStrLn l
  head "Nuclear graph (e8p --nuclear)"; for l in nuclearTable do out.putStrLn l
  head "Shells (e8p --shells)"; for l in Shells.shellsTable do out.putStrLn l
  head "Nuclear masses (e8p --masses)"; for l in certifiedTable 20 do out.putStrLn l
  head "Periodic table (e8p --periodic-table 20)"; for l in periodicTable 20 do out.putStrLn l

def main (args : List String) : IO UInt32 := do
  if let some a := args.head? then
    if a == "--derivation" then return ← derivation args.tail
    if a.startsWith "--derivation=" then
      return ← derivation ((a.drop 13).toString :: args.tail)
  if args == ["--tier-ladder"] then
    E8PConstants.TierLadderPredictions.report
    return 0
  if args == ["--ep-classes"] then
    printEPClasses
    return 0
  if args == ["--help"] || args == ["-h"] then
    (← IO.getStdout).putStr usage
    return 0
  if args.isEmpty then
    printAll
    return 0
  match parse args with
  | .error e =>
    (← IO.getStderr).putStrLn (e ++ "\n" ++ usage)
    return 2
  | .ok o =>
    let out ← IO.getStdout
    let ks := keysFor o
    if o.nuclear then
      for line in nuclearTable do out.putStrLn line
    else if o.summary then
      for line in Summary.summaryLines do out.putStrLn line
    else if o.growth then
      for line in Growth.growthTable do out.putStrLn line
    else if o.shells then
      for line in Shells.shellsTable do out.putStrLn line
    else if let some (z, n) := o.certifiedNuc then
      for line in certifiedNuclide z n do out.putStrLn line
    else if o.certified then
      for line in certifiedTable 20 do out.putStrLn line
    else if let some n := o.periodic then
      for line in periodicTable n do out.putStrLn line
    else if o.json then
      out.putStrLn ((reportJson o.digits o.moduleFilter ks).compress)
    else if o.latex then
      for k in ks do
        for line in latexRows k o.digits do out.putStrLn line
    else if o.audit then
      printAudit ks o
    else
      printText ks o
    return 0
