import InputXVII
import ObserveXVII
open ReconXVI ReconXVII AuditXVII

private def resultText : Option (Nat × Int) → String
  | none => "X"
  | some (t,x) => s!"{t}:{x}"

-- Evaluate each implementation directly even for rejected traces.
private def compareThree : Driver.Process := fun v es t x a => do
  let concrete := run v es t x a
  let direct := execute a.size es t x
  let p := profile es
  let byProfile := decode p a.size t x
  unless concrete.map project == direct && direct == byProfile do
    throw (IO.userError s!"path mismatch {v} {repr es} {t} {x} {a.size}")
  return s!"{p.time},{p.net},{p.low},{p.high}|{resultText direct}|{resultText byProfile}|{Driver.render concrete}"

def main : IO Unit := Driver.drive compareThree
