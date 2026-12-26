import SkewBraces
/-! Used by `scripts/agents.sh`. For every public declaration of the project, print its kind,
a hash of its statement (and of its value, unless it is a theorem), and any axiom that is not allowed. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut out : Array String := #[]
  for (m, i) in env.header.moduleNames.zipIdx do
    unless m.getRoot == `SkewBraces do continue
    out := out.push s!"MODULE {m}"
    for c in env.header.moduleData[i]!.constNames do
      let some info := env.find? c | continue
      let axs : Array Name ← liftCoreM (collectAxioms c)
      let bad := axs.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
      unless bad.isEmpty do out := out.push s!"AXIOM {c} {bad.toList}"
      if c.isInternalDetail || isPrivateName c then continue
      let value : UInt64 := match info with
        | .thmInfo _ => 0
        | _ => (info.value?.map (·.hash)).getD 0
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "def"
      out := out.push s!"DECL {c} {kind} {info.type.hash} {value}"
  IO.println ("\n".intercalate out.toList)
